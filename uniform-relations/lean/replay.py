"""Export CheckVolumeTwo and replay the same proof stream, using the collected edition checks.

Build first. Run this file in the Lean project with 'lake env python3 replay.py'.
The two flags --export-only and --replay split the work across CI jobs.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import verify

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".lake" / "verification"
LEAN_REV = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ALLOWED = verify.ALLOWED
TARGETS = set(verify.TARGETS)
require = verify.require


def inspect_export(path):
    """Identify the theorem records and axiom declarations in lean4export 3.1."""
    names = {0: ""}
    digest = hashlib.sha256()
    seen, axioms = set(), set()
    meta = None
    kinds = {"thm", "def", "inductive", "opaque", "quot", "axiom"}
    counts = Counter()
    with path.open("rb") as stream:
        for raw in stream:
            digest.update(raw)
            obj = json.loads(raw)
            for kind in obj.keys() & kinds:
                counts[kind] += 1
            if "in" in obj:
                part = obj.get("str", obj.get("num"))
                pre = names[part["pre"]]
                last = part["str"] if "str" in part else str(part["i"])
                names[obj["in"]] = (pre + "." if pre else "") + last
            elif "thm" in obj:
                seen.add(names[obj["thm"]["name"]])
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
            elif "meta" in obj:
                meta = obj["meta"]
    require(meta and meta["lean"]["githash"] == LEAN_REV, "Wrong Lean revision")
    require(meta["format"]["version"] == "3.1.0", "Unexpected export format")
    require(TARGETS <= seen, f"Missing theorems in export: {TARGETS - seen}")
    require(axioms == ALLOWED, f"Unexpected export axioms: {sorted(axioms)}")
    count = sum(counts.values())
    require(counts["quot"] == 4 and counts["axiom"] == 3, "Unexpected foundational records")
    require(counts["thm"] >= len(TARGETS), "Too few theorem declarations")
    print(f"Export contains {count} declarations. Counts: {dict(sorted(counts.items()))}")
    print(f"Export includes all {len(TARGETS)} targets and {sorted(axioms)}.")
    print(f"Export size is {path.stat().st_size} bytes. SHA256 {digest.hexdigest()}", flush=True)
    return digest.digest(), count


def check_digest(path, expected):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    require(digest.digest() == expected, "The export changed during replay")


CHECKERS = ("leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda_bin", "con-ron", "con-leche")


def replay(tool, env, *, export_only=False, existing=None, kernel=None, expected_hash=None):
    BUILD.mkdir(exist_ok=True, parents=True)
    # Each run owns its export and config, even when two audits run concurrently.
    folder = Path(tempfile.mkdtemp(prefix="run-", dir=BUILD))
    print(f"Audit directory: {folder.relative_to(ROOT).as_posix()}", flush=True)
    export = existing.resolve(strict=True) if existing else folder / "main.ndjson"
    cfg = folder / "nanoda.json"
    if not existing:
        with export.open("xb") as stream:
            subprocess.run([tool("leanexport"), "CheckVolumeTwo", "--", *sorted(TARGETS)],
                           cwd=ROOT, env=env, stdout=stream, check=True)
    fingerprint, count = inspect_export(export)
    if export_only:
        print(f"Proof file {export.relative_to(ROOT).as_posix()}", flush=True)
        return
    if existing:
        require(expected_hash == fingerprint.hex(), "Export does not match the build job's SHA256")
    cfg.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(export),
        "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
        "num_threads": 1, "nat_extension": True, "string_extension": True,
    }), encoding="utf-8")
    errors, checked = [], []
    for name, args in [
        ("leanchecker", ["--from-export", export]),
        ("leanchecker-paranoid", ["--from-export", export]),
        ("lean4lean", ["--import", export]),
        ("nanoda_bin", [cfg]),
        ("con-ron", [export]),
        ("con-leche", [export]),
    ]:
        if kernel and kernel != name:
            continue
        checked.append(name)
        print(f"Running {name} ...", flush=True)
        start = time.monotonic()
        check_digest(export, fingerprint)
        run = subprocess.run([tool(name), *args], cwd=ROOT, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check_digest(export, fingerprint)
        output = run.stdout.decode("utf-8", errors="replace")
        print(output, end="")
        if name in {"lean4lean", "con-ron", "con-leche"}:
            # lean4lean counts the four primitive quotient records as one.
            expected = count - 3 if name == "lean4lean" else count
            reported = re.findall(r"(?:checked|accepted)\s+(\d+)\s+declarations", output)
            require(reported == [str(expected)], f"Unexpected declaration count from {name}")
        print(f"{name} exit {run.returncode} after {time.monotonic()-start:.1f} s", flush=True)
        if run.returncode:
            errors.append(name)
    require(not errors, f"Failed replays: {errors}")
    require(checked == ([kernel] if kernel else list(CHECKERS)), "Missing replay result")
    if kernel:
        print(f"Replay passed for {kernel} on {fingerprint.hex()}.")
    else:
        print("All six replays passed on the same export.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--export-only", action="store_true", help="create the audited export for CI")
    mode.add_argument("--replay", type=Path, help="replay an audited export, without rebuilding")
    parser.add_argument("--checker", choices=CHECKERS, help="checker for --replay")
    parser.add_argument("--sha256", help="expected export digest for --replay")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env)
    folder = Path(prefix.decode("utf-8").strip()) / "bin"

    def tool(name):
        file = folder / (name + (".exe" if os.name == "nt" else ""))
        require(file.is_file(), f"Missing Lean tool {file}")
        return file

    version = subprocess.check_output([tool("lean"), "--version"], cwd=ROOT, env=env).decode()
    print(version, end="")
    require(LEAN_REV in version, "Use the toolchain pinned in lean-toolchain")
    require(len(TARGETS) == len(verify.TARGETS) == 241, "Expected 241 distinct theorems")
    require(ALLOWED == {"propext", "Classical.choice", "Quot.sound"}, "Bad axiom policy")
    review = (ROOT / "CheckVolumeTwo.lean").read_text(encoding="utf-8")
    for command in ["#check", "#print axioms"]:
        names = re.findall(r"^" + command + r" ([\w.]+)$", review, re.M)
        require(names == verify.TARGETS, f"Target list changed for {command}")
    if args.replay:
        require(args.checker and args.sha256, "--replay requires --checker and --sha256")
        replay(tool, env, existing=args.replay, kernel=args.checker, expected_hash=args.sha256)
        return
    require(not args.checker and not args.sha256, "--checker and --sha256 need --replay")
    verify.main()
    replay(tool, env, export_only=args.export_only)


if __name__ == "__main__":
    main()
