"""Exact certificates for six rational two-parabolic groups.

Run python scripts/six.py to verify six.json, using only the standard library.
Use --search to regenerate the lists and compare them to the certificates.
The search is a bounded heuristic. Only exact arithmetic is used throughout.
A digit list always starts at B=U(1) and alternates with A=L(s/t).
"""
import argparse
import json
from fractions import Fraction
from functools import lru_cache
from math import gcd
from pathlib import Path

PARAMS = ((51, 13), (67, 17), (74, 19), (75, 19), (83, 21), (87, 22))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def continuant(word, q):
    """D_j(q), evaluated without using the search state."""
    previous, current = Fraction(0), Fraction(1)
    for i, n in enumerate(word):
        previous, current = current, previous + n * (q if i % 2 else 1) * current
    return current


def product(word, q):
    """Entries of B^n1 A^n2 ... from right multiplication by each shear."""
    a, b, c, d = 1, 0, 0, 1
    for i, n in enumerate(word):
        if i % 2:
            a, c = a + n*q*b, c + n*q*d
        else:
            b, d = b + n*a, d + n*c
    return a, b, c, d


def verify(row):
    s, t = row["s"], row["t"]
    q = Fraction(s, t)
    z, r = row["zero"], row["relation"]
    require(all(isinstance(w, list) and w and
                all(type(n) is int and n for n in w) for w in (z, r)), "invalid digits")
    require(len(z) % 2 == 1 and len(r) % 2 == 0, "invalid parity")
    require(continuant(z, q) == 0, "continuant does not vanish")
    require(product(z, q)[1] == 0, "nonzero upper right entry")
    require(product(r, q) == (1, 0, 0, 1), "matrix is not the identity")
    require(continuant(r[:-1], q) == 0, "return test failed")
    require(continuant(r[:-2], q) == 1, "normalization test failed")
    require(continuant(r[1:-2], q) == -r[-1], "closing digit test failed")
    print(f"{s}/{t}: m <= {len(z)}, r <= {len(r)}, "
          f"closing digit {r[-1]}, all exact checks passed", flush=True)


def left(state, n, i, s, t):
    """Prepend n to a list of length i."""
    a, b, c, d = state
    if i % 2:
        return s*c, s*d, t*a + s*n*c, t*b + s*n*d
    return c, d, t*(a//s) + n*c, t*(b//s) + n*d


def reverse(state):
    a, b, c, d = state
    return a, c, b, d


@lru_cache(None)
def diagonal_pairs(k, s, t):
    """All signed divisor pairs f*g=t^(2k) with f congruent to t^k mod s."""
    divisors = [1]
    u = t
    for prime in range(2, t + 1):
        a = 0
        while u % prime == 0:
            u //= prime
            a += 1
        if a:
            divisors = [d*prime**j for d in divisors for j in range(2*k*a + 1)]
    target = t**k
    pairs = [(f, target**2//f) for d in divisors for f in (d, -d)
             if (f - target) % s == 0]
    return sorted(pairs, key=lambda p: max(abs(p[0]), abs(p[1])))


def search(s, t, core, width, radius, requested, depth=70):
    """Start with alternating unit digits, then enlarge on either side.

    For a word W of length i put P(W)=t^floor(i/2) D(W).
    In (a,b,c,d), d=P(W) and b,c are the P-values without the
    first and last digit respectively, times s for even i. The
    auxiliary a is used for both extensions. Reversal swaps b,c.
    """
    w = tuple((-1)**i for i in range(core))
    state = (0, 1, 1, w[0])
    for i, n in enumerate(w[1:], 1):
        state = reverse(left(reverse(state), n, i, s, t))
    frontier = [(state, w)]
    answer = {}
    for i in range(core, depth):
        pairs = diagonal_pairs((i+1)//2, s, t) if i % 2 else ()
        scale = t**(i//2)
        candidates = {}
        for state, word in frontier:
            _, b, c, d = state
            if not d:
                answer.setdefault("zero", word)
                continue
            step = s*d
            # Integral pole condition, valid for either parity.
            if "relation" not in answer and b != c and t*(c-b) % step == 0:
                n = t*(c-b)//step
                answer["relation"] = (n,) + word + (-n,) + tuple(-x for x in word)
            # Add one digit at each end of an odd list.
            if pairs and "zero" not in answer:
                tb = t*b
                for f, g in pairs:
                    l = f - tb
                    if l and l % step == 0:
                        r = g - t*c
                        if r and r % step == 0:
                            answer["zero"] = (l//step,) + word + (r//step,)
                            break
            if all(key in answer for key in requested):
                return answer
            for right, cur in enumerate((state, reverse(state))):
                h = (-t*cur[1])//step
                for n in range(h-radius+1, h+radius+1):
                    if n == 0:
                        continue
                    z = left(cur, n, i, s, t)
                    p = abs(z[3])
                    if not p:
                        answer.setdefault("zero", word+(n,) if right else (n,)+word)
                        continue
                    # New length i+1. For odd i, the last spare factor
                    # of t is deliberately not removed in the first key.
                    key = (p//gcd(p, scale), p, max(abs(z[1]), abs(z[2])))
                    if key not in candidates:
                        candidates[key] = ((reverse(z), word+(n,)) if right
                                           else (z, (n,)+word))
        frontier = [candidates[key] for key in sorted(candidates)[:width]]
        if not frontier:
            break
    return answer


def replay(row):
    jobs = {}
    for key in ("zero", "relation"):
        jobs.setdefault(tuple(row[key+"_config"]), []).append(key)
    for (width, radius), keys in jobs.items():
        found = search(row["s"], row["t"], row["core"], width, radius, keys)
        for key in keys:
            require(found.get(key) == tuple(row[key]), f"search mismatch for {key}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="also replay the search")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf-8"))
    require(tuple((d["s"], d["t"]) for d in data) == PARAMS, "wrong parameters")
    for row in data:
        verify(row)
        if args.search:
            replay(row)
    if args.search:
        print("All six searches reproduced the certificates.")


if __name__ == "__main__":
    main()
