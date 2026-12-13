"""Check each ordinary or mirrored Lake dependency against the Git lock file."""

import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def git(folder, *args):
    return subprocess.check_output(
        ["git", "-C", str(folder), *args], text=True, encoding="utf-8"
    ).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path,
                        help="optional JSON file of local Lake path overrides")
    args = parser.parse_args()
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    deps = {p["name"]: p for p in lock["packages"]}
    if len(deps) != len(lock["packages"]):
        raise ValueError("Duplicate package names")
    if args.packages:
        pkgs = json.loads(args.packages.read_text(encoding="utf-8-sig"))["packages"]
        paths = {p["name"]: ROOT / p["dir"] for p in pkgs if p["type"] == "path"}
        if paths.keys() != deps.keys() or len(paths) != len(pkgs):
            raise ValueError("Expected exactly one local path for each locked package")
    else:
        paths = {name: ROOT / lock["packagesDir"] / name for name in deps}
    for name, dep in sorted(deps.items()):
        path = paths[name].resolve(strict=True)
        if git(path, "rev-parse", "--show-prefix"):
            raise ValueError(f"{name} is not the root of a checkout")
        commit = git(path, "rev-parse", "HEAD")
        if dep["type"] != "git" or commit != dep["rev"]:
            raise ValueError(f"Revision mismatch for {name}")
        if git(path, "status", "--porcelain=v1", "--untracked-files=no"):
            raise ValueError(f"Tracked changes in {name}")
        print(f"{name} {commit}")
    print(f"All {len(deps)} Git revisions match lake-manifest.json. Tracked files are clean.")


if __name__ == "__main__":
    main()
