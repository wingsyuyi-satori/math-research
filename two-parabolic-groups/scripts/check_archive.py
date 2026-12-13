"""Check the byte manifest of an extracted copy or of the versioned zip file."""

import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile


ROOT = Path(__file__).resolve().parents[2]
SUMS = "SHA256SUMS"


def parse(text):
    sums = {}
    for line in text.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise ValueError(f"Invalid record {line!r}")
        digest, name = match.groups()
        p = PurePosixPath(name)
        if (not p.parts or name in sums or name == SUMS or p.as_posix() != name
                or p.is_absolute() or "\\" in name or ":" in name
                or {"..", ".git", ".lake", "tmp"} & set(p.parts)):
            raise ValueError(f"Invalid or repeated filename {name!r}")
        sums[name] = digest
    if not sums or not {"LICENSE", "README.md", "two-parabolic-groups/Audit.lean",
                        "two-parabolic-groups/Statement.lean", "two-parabolic-groups/lean-toolchain",
                        ".github/workflows/verify.yml"} <= sums.keys():
        raise ValueError("Incomplete manifest")
    return sums


def check(sums, read):
    for name, expected in sums.items():
        if hashlib.sha256(read(name)).hexdigest() != expected:
            raise ValueError(f"SHA256 mismatch for {name}")
    print(f"Verified {len(sums)} files against {SUMS}.")


def check_local():
    sums = parse((ROOT / SUMS).read_text(encoding="utf-8"))

    def read(name):
        path = (ROOT / name).resolve(strict=True)
        if not path.is_relative_to(ROOT):
            raise ValueError(f"Unexpected path for {name}")
        return path.read_bytes()

    check(sums, read)


def check_archive(path):
    with zipfile.ZipFile(path) as z:
        names = [item.filename for item in z.infolist() if not item.is_dir()]
        if len(set(names)) != len(names):
            raise ValueError("Repeated archive member")
        prefix = "math-research/"
        manifest = z.read(prefix + SUMS)
        if manifest != (ROOT / SUMS).read_bytes():
            raise ValueError("ZIP and local manifests differ")
        sums = parse(manifest.decode("utf-8"))
        if set(names) != {prefix + name for name in (set(sums) | {SUMS})}:
            raise ValueError("ZIP members differ from the manifest")
        check(sums, lambda name: z.read(prefix + name))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?")
    options = parser.parse_args()
    try:
        if options.archive is None:
            check_local()
        else:
            check_archive(options.archive)
    except (OSError, KeyError, ValueError, zipfile.BadZipFile) as problem:
        sys.exit(str(problem))
