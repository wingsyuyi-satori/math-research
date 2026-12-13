"""Build and compare the four pairs, with optional replay by con-ron and NanoDa.

This is a local consistency check on a trusted checkout. The registry builds
an independent, protected Challenge and runs its own sandboxed verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
TOPICS = ("Freeness", "Laws", "Relators", "Arithmeticity")
# Keep the target closure in sync with Lean v4.35.0, Lake/CLI/Check.lean
# (builtinTargets, primitiveTargets and compareIt).
QUOT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
PRIMITIVES = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd",
    "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land",
    "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "String.ofList",
    "Char.ofNat", "List", "eagerReduce", "Nat", "String",
    "String.mk", "Char", "optParam", "autoParam", "semiOutParam",
    "outParam",
]


def run(argv, env, *, output=None):
    print("+", " ".join(map(str, argv)), flush=True)
    start = time.monotonic()
    subprocess.run(argv, cwd=ROOT, env=env, stdout=output, check=True)
    print(f"{argv[0]} exit 0 after {time.monotonic() - start:.1f} s", flush=True)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def compare(topic, env, args):
    config = Path("Palomar") / topic / "comparator.json"
    obj = json.loads((ROOT / config).read_bytes())
    if (set(obj) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
            or set(obj["permitted_axioms"]) != {"propext", "Quot.sound", "Classical.choice"}
            or obj["challenge_module"] != f"Palomar.{topic}.Challenge"
            or obj["solution_module"] != f"Palomar.{topic}.Solution"):
        raise SystemExit("Unexpected Comparator configuration")
    mods = [obj["challenge_module"], obj["solution_module"]]
    names = obj["theorem_names"]
    targets = QUOT + names + obj["permitted_axioms"] + PRIMITIVES
    print(f"Comparing {topic} ({len(names)} theorems)", flush=True)
    lake = ["lake"]
    if args.packages:
        lake.extend([f"--packages={args.packages}", "--no-cache"])
    if not args.built:
        run([*lake, "build", *("+" + m for m in mods)], env)
    work = ROOT / ".lake" / "comparisons"
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as scratch:
        subdir = Path(scratch).relative_to(ROOT)
        ch, sol = [subdir / (m + ".ndjson") for m in mods]
        for mod, path in zip(mods, (ch, sol)):
            with (ROOT / path).open("wb") as stream:
                run(["leanexport", mod, "--", *targets], env, output=stream)
        digests = [sha(ROOT / p) for p in (ch, sol)]
        for name, value in zip(("Challenge", "Solution"), digests):
            print(f"{topic} {name} SHA256 {value}", flush=True)
        # Only exported data from this trusted build is passed. The opt-in
        # below does not affect the public Palomar sandbox or its checks.
        cmd = ["lake", "comparator", "--config", config, "--challenge-from-export", ch,
               "--solution-from-export", sol]
        if args.trusted_local_exports:
            print("Trusted local export comparison without Linux isolation.", flush=True)
            cmd.append("--inadvisably-no-sandbox")
        run(cmd, env)
        if args.kernels:
            run(["con-ron", sol], env)
            cfg = subdir / "nanoda.json"
            (ROOT / cfg).write_text(json.dumps({
                "use_stdin": False, "export_file_path": str(ROOT / sol),
                "permitted_axioms": obj["permitted_axioms"],
                "unpermitted_axiom_hard_error": True,
                "num_threads": 1, "nat_extension": True, "string_extension": True,
            }), encoding="utf-8")
            run(["nanoda_bin", cfg], env)
        if digests != [sha(ROOT / p) for p in (ch, sol)]:
            raise SystemExit("An export changed during comparison")
        print(f"Passed {topic}: {', '.join(names)}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("topic", choices=(*TOPICS, "all"), default="all", nargs="?")
    p.add_argument("--kernels", action="store_true", help="also run con-ron and NanoDa")
    p.add_argument("--trusted-local-exports", action="store_true",
                   help="opt in to unisolated comparison for trusted local exports only")
    p.add_argument("--built", action="store_true", help="use an existing local build")
    p.add_argument("--packages", type=Path, help="optional Lake override file for local mirrors")
    args = p.parse_args()
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    # The v4.35.0 Lake CLI also looks up git and env with 'which' in
    # export-only mode. On Windows use the standard Git for Windows tools.
    if os.name == "nt" and args.trusted_local_exports:
        tools = Path(os.environ.get("ProgramFiles", r"C:\Program Files")) / "Git" / "usr" / "bin"
        if (tools / "which.exe").is_file():
            env["PATH"] += os.pathsep + str(tools)
    if not env.get("LEAN_PATH"):
        raise SystemExit("Use lake env python scripts/compare.py")
    for topic in TOPICS if args.topic == "all" else [args.topic]:
        compare(topic, env, args)


if __name__ == "__main__":
    main()
