"""Write an LF SHA-256 manifest of the Git index, excluding the manifest itself."""

import hashlib
from pathlib import Path, PurePosixPath
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    entries = subprocess.check_output(
        ["git", "ls-files", "-s", "-z"], cwd=ROOT
    ).split(b"\0")
    files = {}
    for row in entries:
        if not row:
            continue
        info, name = row.decode("utf-8").split("\t", 1)
        if name == "SHA256SUMS":
            continue
        mode, blob, stage = info.split()
        if stage != "0" or mode not in {"100644", "100755"}:
            raise SystemExit(f"Expected ordinary resolved index entry for {name!r}")
        path = PurePosixPath(name)
        if (name in files or path.is_absolute() or path.as_posix() != name
                or set(path.parts) & {".git", ".lake", "tmp", ".."}
                or any(c in name for c in "\r\n\t\\:")):
            raise SystemExit(f"Invalid index path {name!r}")
        files[name] = blob
    if not {"README.md", "LICENSE"} <= files.keys():
        raise SystemExit("Stage the repository files before preparing the manifest")
    lines = []
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for name, blob in sorted(files.items()):
            proc.stdin.write(f"{blob}\n".encode("ascii"))
            proc.stdin.flush()
            actual, kind, size = proc.stdout.readline().decode("ascii").split()
            if actual != blob or kind != "blob":
                raise ValueError(f"Unrecognized Git object for {name}")
            data = proc.stdout.read(int(size))
            if len(data) != int(size) or proc.stdout.read(1) != b"\n":
                raise ValueError(f"Bad Git object length for {name}")
            lines.append(f"{hashlib.sha256(data).hexdigest()}  {name}\n")
        proc.stdin.close()
    if proc.returncode:
        raise SystemExit("Cannot read staged blobs")
    (ROOT / "SHA256SUMS").write_text("".join(lines), encoding="utf-8", newline="\n")
    print(f"Wrote SHA256SUMS for {len(lines)} staged files.")


if __name__ == "__main__":
    main()
