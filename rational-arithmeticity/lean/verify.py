#!/usr/bin/env python3
"""Dependency-free helper for a clean Lean build and strict axiom check.

Use Python 3.10 or later. Run "lake exe cache get" before the first build.
The recorded file digests make local edits visible. They do not authenticate
the publisher. Authoritative checks require Lean and an independent review
of the Challenge, the pinned toolchain and the dependencies.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "audit" / "inputs.sha256"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "PaperIV.Registry.pair_entrywise": ("TheoremA", "theoremA"),
    "PaperIV.Registry.pair_stabilizer": ("StabilizerTheorem", "stabilizer_theorem"),
    "PaperIV.Registry.dense_entrywise": ("TheoremB", "theoremB"),
    "PaperIV.Registry.dense_congruence": ("CongruenceTheorem", "congruence_theorem"),
}
# A lexical preflight for this fixed snapshot. Kernel checking is separate.
DENY = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|"
    r"implemented_by|extern|initialize|run_cmd|run_tac|axiomsCore)\b"
    r"|^\s*(?:(?:private|public|noncomputable|protected)\s+)*constants?\b"
    r"|^\s*(?:#eval|#compile|#run|syntax |macro |elab )", re.M
)
REPORT = re.compile(
    r"'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def audit_inputs():
    tracked = set()
    for row in MANIFEST.read_text(encoding="utf-8").splitlines():
        h, name = row.split("  ", 1)
        p = ROOT / name
        require(name not in tracked and p.is_file() and not p.is_symlink()
                and p.resolve().is_relative_to(ROOT), f"Unexpected path: {name}")
        data = p.read_bytes().replace(b"\r\n", b"\n")
        require(sha256(data).hexdigest() == h, f"Digest mismatch: {name}")
        tracked.add(name)
    mandatory = {"lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "formalization.yaml", "comparator.json", "Challenge.lean",
                 "Solution.lean", "Check.lean", "review/manuscript-statements.tex"}
    require(mandatory <= tracked and not (ROOT / "lakefile.lean").exists(),
            "Missing inputs or ambiguous Lake configuration")
    sources = {name for name in tracked if name.endswith(".lean")}
    require(len(sources) == 168, "Expected 168 Lean files")
    found = {p.relative_to(ROOT).as_posix() for base in ("src", "review")
             for p in (ROOT / base).rglob("*.lean")}
    found.update(p.name for p in ROOT.glob("*.lean"))
    require(found == sources, "Changed Lean source set")
    tools = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(tools == "leanprover/lean4:v4.35.0", "Unexpected Lean version")
    cfg = json.loads((ROOT / "comparator.json").read_bytes())
    require(cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution"
            and cfg["theorem_names"] == list(EXPECTED)
            and set(cfg["permitted_axioms"]) == AXIOMS
            and len(cfg["permitted_axioms"]) == 3 and len(cfg) == 4,
            "Unexpected Comparator configuration")
    local = {}
    for name in sorted(sources):
        path = Path(name)
        mod = path.with_suffix("").parts
        key = ".".join(mod[1:] if mod[0] in {"src", "review"} else mod)
        text = (ROOT / name).read_text(encoding="utf-8")
        require(text.startswith("module\n") and len(text.splitlines()) <= 10000,
                f"Invalid module header or length: {name}")
        imports = re.findall(r"^(?:public )?(?:meta )?import (?:all )?(\S+)", text, re.M)
        local[key] = {m for m in imports if not m.startswith("Mathlib.")}
        if key == "Challenge":
            require(not local[key] and len(imports) == 11 and text.count("by sorry") == 4,
                    "Check the standalone Challenge")
        else:
            code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
            require(not DENY.search(code), f"Review proof-side construct: {name}")
        if key in {"Challenge", "Solution"}:
            for target, (prop, proof) in EXPECTED.items():
                short = target.rsplit(".", 1)[-1]
                body = "by sorry" if key == "Challenge" else "PaperIV.Statement." + proof
                require(f"theorem {short} : {prop} := {body}" in text.splitlines(),
                        f"Incorrect declaration: {target} in {name}")
    reachable, work = set(), ["Solution"]
    while work:
        m = work.pop()
        if m in reachable:
            continue
        require(m in local, f"Unrecognized project import: {m}")
        reachable.add(m)
        work.extend(local[m])
    require(len(reachable) == 166 and set(local) - reachable == {"Challenge", "Check"},
            "Unexpected Solution import graph")
    targets = re.findall(r"^#print axioms (\S+)$",
                         (ROOT / "Check.lean").read_text(encoding="utf-8"), re.M)
    require(len(targets) == len(set(targets)) == 38 and set(EXPECTED) <= set(targets),
            "Incorrect audit target list")
    print(f"Verified {len(tracked)} input digests and 168 module headers.", flush=True)
    print("Solution reaches all 165 supporting modules and excludes Challenge.", flush=True)
    print("Lexical checks passed. The four deliberate holes occur on the Challenge side only.")
    return set(targets)


def audit_reports(text, targets):
    reports = REPORT.findall(text)
    names = {name for name, _ in reports}
    require(names == targets and len(reports) == len(targets), "Missing or duplicate reports")
    for name, raw in reports:
        actual = [q.strip() for q in raw.split(",") if q.strip()]
        require(len(actual) == 3 and set(actual) == AXIOMS,
                f"Unexpected axioms for {name}: {actual}")
    print("38/38 declarations use exactly propext, Classical.choice and Quot.sound.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true",
                        help="Check snapshot consistency only, without running Lean.")
    args = parser.parse_args()
    targets = audit_inputs()
    if args.source_only:
        print("Source checks only. Lean has not been run.")
        return
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    subprocess.run(["lake", "build", "Solution"], cwd=ROOT, env=env, check=True)
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Check.lean"],
                          cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    text = proc.stdout.decode("utf-8")
    print(text, end="")
    proc.check_returncode()
    audit_reports(text, targets)


if __name__ == "__main__":
    main()
