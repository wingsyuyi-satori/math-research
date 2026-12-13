"""Run every finite example check using the Python 3.10+ standard library."""

import ast
from pathlib import Path
import subprocess
import sys

from table13 import WITNESSES

ROOT = Path(__file__).resolve().parents[1]
TESTS = [
    ["parabolic.py"],
    ["angles.py"],
    ["examples.py"],
    ["table13.py"],
    ["depth.py"],
    ["six.py", "--search"],
    ["six_units.py"],
    ["atlas.py", "--search22"],
    ["smilga.py"],
    ["parametric.py"],
    ["membership.py"],
    ["squares.py"],
    ["five.py"],
    ["denominator.py", "--selftest"],
    ["sqrt2_index.py"],
    ["quadratic.py"],
    ["quantitative_alt.py", "--selftest"],
]


def match_lean_table():
    code = (ROOT / "LUPlus/Continuant/Table13.lean").read_text(encoding="utf-8")
    literal = code.split("def rows13", 1)[1].split(":=", 1)[1].split("def validRow", 1)[0]
    rows = ast.literal_eval(literal.strip())
    if rows != [(n, len(w), list(w)) for n, w in sorted(WITNESSES.items())]:
        raise ValueError("The Lean and Python witnesses disagree")
    print(f"Matched all {len(rows)} Lean and Python witnesses.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are active")
    print(f"Python {sys.version.split()[0]}", flush=True)
    match_lean_table()
    for script, *args in TESTS:
        print("\n$", "python", f"scripts/{script}", *args, flush=True)
        subprocess.run([sys.executable, "-X", "utf8", "-u", ROOT / "scripts" / script, *args],
                       check=True, cwd=ROOT)
    print(f"\nAll {len(TESTS)} example programs passed.")
