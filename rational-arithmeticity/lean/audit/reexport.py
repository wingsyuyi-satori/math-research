#!/usr/bin/env python3
"""Regenerate and hash both Comparator streams after running verify.py.

Run from the project root with an unused output directory. Python 3.10+.
This script verifies the file digests. The kernel checks are a separate step.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

AUDIT = Path(__file__).resolve().parent
ROOT = AUDIT.parent
LIB = Path(".lake/build/lib/lean")
REV = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def digest(filename):
    h = hashlib.sha256()
    with filename.open("rb") as f:
        for part in iter(lambda: f.read(1024 * 1024), b""):
            h.update(part)
    return h.hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path, help="A new output directory for the comparison.")
    args = p.parse_args()
    dest = args.output.resolve()
    check(not dest.exists(), "Please specify a new directory to avoid overwriting any files.")
    check((ROOT / LIB / "Solution.olean").is_file(), "First run python verify.py")
    expected = json.loads((AUDIT / "exports.json").read_bytes())
    check(digest(AUDIT / "inputs.sha256") == expected["source_manifest_sha256"],
          "Changed source manifest")
    for row in (AUDIT / "inputs.sha256").read_text(encoding="utf-8").splitlines():
        h, name = row.split("  ", 1)
        source = ROOT / name
        check(source.resolve().is_relative_to(ROOT) and source.is_file() and not source.is_symlink(),
              "Unexpected input: " + name)
        raw = source.read_bytes().replace(b"\r\n", b"\n")
        check(hashlib.sha256(raw).hexdigest() == h, "Changed input: " + name)
    config = json.loads((ROOT / "comparator.json").read_bytes())
    targets = (AUDIT / "targets.txt").read_text(encoding="utf-8").splitlines()
    check(len(targets) == len(set(targets)) == 37 and targets[4:8] == config["theorem_names"],
          "Unexpected export roots")
    check(digest(AUDIT / "targets.txt") == expected["targets_sha256"], "Changed target list")
    check(digest(ROOT / "comparator.json") == expected["comparator_sha256"], "Changed policy")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    prefix = Path(subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=ROOT, env=env,
        encoding="utf-8").strip()).resolve()
    suffix = ".exe" if os.name == "nt" else ""
    lean = prefix / "bin" / ("lean" + suffix)
    exporter = prefix / "bin" / ("leanexport" + suffix)
    check(lean.is_file() and exporter.is_file(), "Lean 4.35.0 and leanexport are required")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, encoding="utf-8")
    check(REV in version and "4.35.0" in version, "Wrong Lean revision")
    print(version.strip(), flush=True)
    deps = []
    lock = json.loads((ROOT / "lake-manifest.json").read_bytes())
    for d in reversed(lock["packages"]):
        check(d["name"].isidentifier(), "Bad package name")
        package = ROOT / ".lake/packages" / d["name"]
        commit = subprocess.check_output(
            ["git", "-C", package, "rev-parse", "HEAD"], env=env, encoding="ascii").strip()
        check(commit == d["rev"], "Unexpected revision for " + d["name"])
        if (package / LIB).is_dir():
            deps.append(str((package / LIB).resolve()))
    dest.mkdir(parents=True)
    isolated = dest / "standalone"
    isolated.mkdir()
    for name in ["comparator.json", "lean-toolchain"]:
        shutil.copyfile(ROOT / name, dest / name)
    shutil.copyfile(ROOT / "Challenge.lean", isolated / "Challenge.lean")
    env["LEAN_PATH"] = os.pathsep.join(deps)
    subprocess.run([lean, "-R", isolated, "-o", "Challenge.olean", "Challenge.lean"],
                   cwd=isolated, env=env, check=True)
    matched = []
    for module, objects in [("Challenge", isolated), ("Solution", ROOT / LIB)]:
        stream = dest / (module + ".ndjson")
        env["LEAN_PATH"] = os.pathsep.join([str(objects), *deps])
        print("Exporting", module, flush=True)
        with stream.open("xb") as out:
            subprocess.run([exporter, module, "--", *targets], cwd=dest,
                           env=env, stdout=out, check=True)
        actual = digest(stream)
        print(actual, stream.name, flush=True)
        if actual == expected[module]["sha256"]:
            matched.append(module)
    check(len(matched) == 2,
          "A stream differs from the archived bytes. Inspect the build inputs and compare anew.")
    print("Both regenerated exports match the archived digests.")
    print("For statement comparison and proof replay run the command in audit/README.md.")


if __name__ == "__main__":
    main()
