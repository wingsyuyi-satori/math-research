"""Run from lean/ with lake env python verify.py [--replay], after lake build."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "SignedNL.signed_nagell_ljunggren", "SignedNL.theorem_1_1",
    "SignedNL.theorem_1_2", "SignedNL.prime_of_small_multiplicity",
    "SignedNL.master", "SignedNL.constant_of_hypothesis",
    "SignedNL.no_cube", "SignedNL.no_fifth", "SignedNL.no_large_exp",
}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*cmd):
    env = dict(os.environ)
    if cmd[0] == "leanchecker":
        env["LEAN_NUM_THREADS"] = "1"
    proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = proc.stdout.decode("utf-8", errors="replace")
    if proc.returncode:
        sys.stderr.write(output)
        raise SystemExit(proc.returncode)
    return output


def sources():
    files = [Path("SignedNL.lean"), *sorted(Path("SignedNL").rglob("*.lean"))]
    modules = {".".join(f.with_suffix("").parts): f for f in files}
    seen, pending = set(), ["SignedNL"]
    imports = re.compile(r"^import (SignedNL(?:\.\w+)+)\s*$", re.M)
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        check(name in modules, f"Missing module {name}")
        seen.add(name)
        pending.extend(imports.findall(modules[name].read_text(encoding="utf-8")))
    check(seen == set(modules), f"Unimported modules {sorted(set(modules)-seen)}")
    # A source-level warning check, supplemental to the transitive axiom test.
    forbidden = re.compile(
        r"\b(sorry|sorryAx|admit|native_decide|implemented_by|unsafe|extern)\b"
        r"|^\s*(?:private\s+)?(?:axiom|opaque)\s", re.M)
    for file in [*files, Path("Audit.lean")]:
        match = forbidden.search(file.read_text(encoding="utf-8"))
        check(not match, f"Review source {file} near {match}")
    return seen


def audit(output, requested):
    checks = re.findall(r"'(SignedNL\.[^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    found = [name for name, _ in checks]
    check(REQUIRED <= set(requested), f"Missing endpoints {sorted(REQUIRED - set(requested))}")
    check(len(requested) == len(set(requested)), "Duplicate audit target")
    check(sorted(requested) == sorted(found), "Audit output and requested declarations differ")
    for name, values in checks:
        extra = {item.strip() for item in values.split(",") if item.strip()} - ALLOWED
        check(not extra, f"Unexpected axioms for {name} {sorted(extra)}")
        print(f"'{name}' depends on axioms: [{values}]")
    print(f"Transitive axiom audit passed for {len(found)} declarations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Replay the project in Lean's kernel")
    args = parser.parse_args()
    check(Path("SignedNL.lean").is_file(), "Start in the signed project's lean directory.")
    version = run("lean", "--version").strip()
    pin = Path("lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    check(f"version {pin}," in version, f"Expected Lean {pin}, found {version}")
    print(version)
    modules = sources()
    print(f"All {len(modules)-1} submodules are imported by SignedNL.")
    requested = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(encoding="utf-8"), re.M)
    audit(run("lean", "-DautoImplicit=false", "Audit.lean"), requested)
    if args.replay:
        print("Starting project replay.", flush=True)
        output = run("leanchecker", "--verbose", "SignedNL")
        replayed = re.findall(r"^replaying (\S+)", output, re.M)
        check(sorted(replayed) == sorted(modules),
              f"Replay module mismatch {sorted(set(replayed)^modules)}")
        print(f"Kernel replay passed for all {len(replayed)} modules including SignedNL.")
    print("The spectral and local input and the Bennett-Levin reduction remain hypotheses.")


if __name__ == "__main__":
    main()
