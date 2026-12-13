"""Match the public statements with the audited theorems and re-typecheck them."""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]


def require(ok, detail):
    if not ok:
        raise SystemExit(detail)


def inspect(statement, audit):
    imports = re.findall(r"^(?:public\s+)?import\s+(\S+)", statement, re.M)
    require(imports and all(name.startswith("Mathlib.") for name in imports),
            "Statement.lean must import only mathlib modules")
    props = re.findall(r"^def (?:Statement\.)?(\w+) : Prop :=", statement, re.M)
    proofs = re.findall(r"^theorem (\w+) : Statement\.(\w+) :=", audit, re.M)
    targets = re.findall(r"^#print axioms Audit\.(\w+)$", audit, re.M)
    require(props and len(set(props)) == len(props), "Missing or repeated proposition")
    require(all(name == prop for name, prop in proofs), "Mismatched theorem name")
    require(Counter(props) == Counter(name for name, _ in proofs) == Counter(targets),
            "Statement, theorem and axiom-report lists disagree")
    return props


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true",
                        help="only compare names, without importing the built project")
    args = parser.parse_args()
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    for path in sorted((ROOT / "Palomar").glob("*/Solution.lean")):
        audit += "\n" + path.read_text(encoding="utf-8")
    names = inspect((ROOT / "Statement.lean").read_text(encoding="utf-8"), audit)
    print(f"Matched {len(names)} statements, proofs and axiom reports.", flush=True)
    if args.source_only:
        return
    # The source tests above just check the layout. In a fresh Lean process,
    # each proof must have its declared closed type without further arguments.
    source = "import Audit\nset_option autoImplicit false\n" + "".join(
        f"example : Statement.{n} := Audit.{n}\n" for n in names
    )
    subprocess.run(["lean", "--stdin"], input=source.encode("utf-8"),
                   cwd=ROOT, check=True)
    print(f"Lean accepted all {len(names)} direct applications with no parameters.")


if __name__ == "__main__":
    main()
