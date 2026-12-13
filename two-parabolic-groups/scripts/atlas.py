"""Check two finite certificate sets and optionally replay their searches.

No third-party libraries are needed. The default reads the lists in Atlas22.lean
and in data/atlas100.tsv.gz. Use --search22 and --search100 for reconstruction.
The six exceptional searches in the first set are separate (six.py --search).
"""
import argparse
import ast
from fractions import Fraction
import gzip
import json
from math import gcd
from pathlib import Path
import re

from six import continuant, product, require

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/atlas100.tsv.gz"
LEAN = ROOT / "LUPlus/Continuant/Atlas22.lean"


def inputs(lo, hi):
    for t in range(lo, hi + 1):
        for s in range(1, 4*t):
            if gcd(s, t) == 1:
                yield s, t


def scaled(s, t, word):
    """Return P(word), P(prefix) for P(v) = t^floor(len(v)/2) D(v)."""
    x, y = 1, 0
    for i, n in enumerate(word):
        x, y = n * (s if i % 2 else 1) * x + t*y, x
    return x, y


def check_zero(s, t, word):
    require(len(word) >= 3 and len(word) % 2 == 1, "incorrect zero length")
    require(all(type(n) is int and n for n in word), "invalid exponent")
    k = len(word) // 2
    value, u = scaled(s, t, word)
    require(value == 0, f"nonzero continuant for {s}/{t}")
    e = scaled(s, t, word[1:-1])[0]
    diagonal = abs(u) != t**k
    if t > 1:
        require(diagonal or e % (t**(k-1)), f"ordinary return for {s}/{t}")
    return diagonal


def lean_rows():
    # No evaluation of Lean code. Each data row is a literal tuple.
    for line in LEAN.read_text(encoding="utf-8").splitlines():
        if re.match(r"^  \(\d+, \d+, \[", line):
            yield ast.literal_eval(line.strip().removesuffix(",").removesuffix("]"))


def other_rows():
    with gzip.open(DATA, "rt", encoding="ascii") as stream:
        for line in stream:
            s, t, *word = map(int, line.split())
            yield s, t, word


def check22(replay):
    six = json.loads((ROOT / "scripts/six.json").read_text(encoding="utf-8"))
    fixed = {(r["s"], r["t"]): (r["zero"], r["relation"]) for r in six}
    count = digits = max_z = max_w = 0
    for (s, t), (a, b, z, w) in zip(inputs(1, 22), lean_rows(), strict=True):
        require((s, t) == (a, b), "input mismatch in Lean table")
        q = Fraction(s, t)
        check_zero(s, t, z)
        require(continuant(z, q) == product(z, q)[1] == 0, "bad rational zero")
        require(len(w) > 0 and len(w) % 2 == 0 and all(type(n) is int and n for n in w),
                "invalid relation digits")
        require(len(z) <= 51 and len(w) <= 100, "wrong bounds")
        require(product(w, q) == (1, 0, 0, 1), f"nonidentity at {q}")
        if (s, t) in fixed:
            require((z, w) == fixed[(s, t)], f"six.json mismatch at {q}")
        elif replay:
            found = search(s, t, "divisors", 128, 110)
            full = search(s, t, "pole", 128, 70) if t > 1 or s != 1 else (1, -3)*3
            require(found == tuple(z) and full == tuple(w), f"cannot reconstruct {q}")
        max_z, max_w = max(max_z, len(z)), max(max_w, len(w))
        digits += len(z) + len(w)
        count += 1
    require(count == 599, "wrong number of rows")
    print(f"t <= 22: {count} zero and identity pairs, {digits} digits, "
          f"largest lengths {max_z} and {max_w}.", flush=True)


def check100(replay):
    count = diagonals = maximum = 0
    longest = []
    for (s, t), (a, b, word) in zip(inputs(2, 100), other_rows(), strict=True):
        require((s, t) == (a, b), "input mismatch in compressed table")
        diagonals += check_zero(s, t, word)
        if len(word) > maximum:
            maximum = len(word)
            longest = []
        if len(word) == maximum:
            longest.append(f"{s}/{t}")
        if replay:
            found = search(s, t, "equal", 48, 360) or search(s, t, "equal", 96, 720, 1)
            require(found == tuple(word), f"cannot reconstruct {s}/{t}")
        count += 1
    require(count == 12172 and maximum <= 555, "wrong number of rows or bound")
    print(f"2 <= t <= 100: {count} triangular returns, {diagonals} with diagonal "
          f"other than +/-1, {count - diagonals} with fractional closing exponent "
          f"and unit sign. Maximum {maximum} at {', '.join(longest)}.", flush=True)


def divisors(t, k):
    result = [1]
    for p in range(2, t+1):
        n = 0
        while t % p == 0:
            t //= p
            n += 1
        if n:
            result = [i*p**j for i in result for j in range(k*n+1)]
        if t == 1:
            break
    return result


def prepend(state, n, i, s, t):
    """P on interior, tail, prefix and full list of length i, then prepend n."""
    a, b, c, d = state
    return c, d, t*a+(1 if i % 2 else s)*n*c, t*b+(s if i % 2 else 1)*n*d


def swap(state):
    a, b, c, d = state
    return a, c, b, d


def core(s, t):
    a, b, m = 0, 1, 1
    while b > a:
        a, b = t*b, s*(b-a)
        m += 1
    return max(m-2, 1)


def search(s, t, mode, width, limit, seed=None):
    """Bounded bidirectional beam search. It cannot certify minimality."""
    if seed is None:
        seed = core(s, t)
    word = tuple((-1)**i for i in range(seed))
    state = (0, 1, 1, 1)
    for i, n in enumerate(word[1:], 1):
        state = swap(prepend(swap(state), n, i, s, t))
    front = [(state, word)]
    for i in range(seed, limit):
        u = s if i % 2 else 1
        pairs = ()
        if i % 2 and mode != "pole":
            k = (i+1)//2
            a = t**k
            pairs = [(a, a)] if mode == "equal" else [
                (f, a*a//f) for e in divisors(t, 2*k) for f in (e, -e)
                if (f-a) % s == 0]
        best = {}
        for state, word in front:
            _, b, c, d = state
            if not d:
                if i % 2 and mode != "pole":
                    return word
                continue
            if mode == "pole":
                v, rem = divmod(t*(c-b), u*d)
                if v and not rem:
                    return (v,) + word + (-v,) + tuple(-x for x in word)
            for f, g in pairs:
                x, y = f-t*b, g-t*c
                if x and y and x % (s*d) == 0 and y % (s*d) == 0:
                    return (x//(s*d),) + word + (y//(s*d),)
            for right, curr in enumerate((state, swap(state))):
                h = (-t*curr[1])//(u*d)
                for n in (h, h+1):
                    if not n:
                        continue
                    p = prepend(curr, n, i, s, t)
                    key = abs(p[3]), max(abs(p[1]), abs(p[2]))
                    if key not in best:
                        best[key] = (swap(p), word+(n,)) if right else (p, (n,)+word)
        front = [best[x] for x in sorted(best)[:width]]
        if not front:
            break
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search22", action="store_true")
    parser.add_argument("--search100", action="store_true")
    args = parser.parse_args()
    check22(args.search22)
    check100(args.search100)
    if args.search22 or args.search100:
        print("Requested searches reproduced every certificate.")
