"""Recheck the denominator-13 table and the six lower bounds, exactly.

Usage: python scripts/table13.py
Python 3.10+ and only the standard library are required. The script
verifies witnesses, then excludes every shorter relevant odd length
without imposing an exponent cutoff. Even lengths are excluded for
s > 1 by the rational root theorem, as in the accompanying text.
"""

import argparse
from fractions import Fraction
from math import gcd, isqrt


WITNESSES = {
    1: (-13, 1),
    2: (-6, 1, 78),
    3: (-4, 1, 52),
    4: (-3, 1, 39),
    5: (-213, -3, 1, -19, 5707),
    6: (-2, 1, 26),
    7: (-2, 1, -26),
    8: (-4, -2, 1, -5, -325),
    9: (39, -1, 1, 3, -13),
    10: (-1, -1, 1, -3, 130),
    11: (78, -1, 1, 6, -13),
    12: (-1, 1, 13),
    14: (-1, 1, -13),
    15: (13, -1, 1, -13, 1),
    16: (-52, -1, 1, -4, -13),
    17: (3, -1, 1, 29, 13),
    18: (-2, 3, -1, 1, -128, -5, -13),
    19: (-26, -1, 1, -2, -13),
    20: (26, -1, 1, -2, 13),
    21: (2, -1, 1, -6, 39),
    22: (117, 4, -1, 1, -2, 8, -26),
    23: (1976, 1, -1, 1, 2, -5, -91),
    24: (1, -1, 1, 3, -26),
    25: (-13, -1, 1, -1, -13),
    27: (13, -1, 1, -1, 13),
    28: (507, 1, -1, 1, -3, -1, 13273),
    29: (6227, 11, 1, -1, 1, -2, -4, -4, 1170),
    30: (-130, 1, -1, 1, -2, 3, 13),
    31: (1677, -18, 1, -1, 1, -2, 1, 156, -68),
    32: (34, -13, 1, 1, 1, -1, 1, -1, -3237),
    33: (13, -2, 8, 1, -1, 1, -1, -6, -52),
    34: (1, -1, 1, -1, -104),
    35: (299, 1, -1, 1, -1, 4, -52),
    36: (-2, 1, -1, 1, -1, -19, -104),
    37: (-65, -4, 1, -1, 1, -1, 2, -7, -13),
    38: (11336, 1, -1, 1, -1, 1, 2, -2, 1, -27, -13),
    40: (-1457, 1, -1, 1, -1, 1, -3, 1, -1, -1118, -2857),
    41: (-29198, 2, -1, 1, -1, 1, -1, 3, 104, 1, -54),
    42: (-13, -1, 1, -1, 1, -1, 1, 13, 94),
    43: (-33215, -513, 1, -1, 1, -1, 1, -1, 2, 2, -491, 7, 247),
    44: (108459, -97, 1, -1, 1, -1, 1, -1, 1, 2, 8541, 4, 36),
    45: (151347872, -8511, -1, 1, -1, 1, -1, 1, -1, 2, -5, 1, -214182, -2, -36686),
    46: (2877621, -1560, -9, 1, -1, 1, -1, 1, -1, 1, -1, 160, -15782, -2, -4030),
    47: (-175913855, 1, -1, 1, -1, 1, -1, 1, -1, 1, 14, -48, 2, 746, -13),
    48: (-13, 172, -19, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -3, -104, 191190, -13),
    49: (-60892, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -10, -7, -47973, -3, 67, -195),
}

# The stopping lengths below are included as lower bounds, not excluded.
LOWER = {
    (50, 13): 23,
    (51, 13): 31,
    (67, 17): 33,
    (74, 19): 27,
    (75, 19): 35,
    (83, 21): 37,
    (87, 22): 37,
}


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def evaluate(s, t, word):
    """D in the main text. Independently check Phi = q^(-floor(j/2)) D."""
    q = Fraction(s, t)
    d, prev = Fraction(1), Fraction(0)
    p, before = Fraction(1), Fraction(0)
    for j, n in enumerate(word, 1):
        require(isinstance(n, int) and n != 0, "invalid digit")
        d, prev = n * (q if j % 2 == 0 else 1) * d + prev, d
        p, before = n * p + before / q, p
        require(d == q ** (j // 2) * p, "recurrence mismatch")
    return d


def divisors_of_power(t, exponent):
    """All positive divisors of t**exponent. Factor only the small base."""
    divisors = [1]
    p = 2
    while t > 1:
        if p * p > t:
            p = t
        multiplicity = 0
        while t % p == 0:
            t //= p
            multiplicity += 1
        if multiplicity:
            divisors = [a * p**i for a in divisors
                        for i in range(multiplicity * exponent + 1)]
        p += 1
    return divisors


def endpoint_pairs(s, t, k):
    """Factor the outer two digits of a putative length 2*k+1 zero."""
    scale = s ** (k - 1)
    power = t ** (2 * k)
    residue = pow(t, k, s)
    for d in divisors_of_power(t, 2 * k):
        for e in (d, -d):
            if e % s == residue:
                yield scale * e, scale * (power // e)


def ratio_caps(s, t, k):
    """Pairs (numerator, denominator) bounding |x_i| through depth k."""
    caps = [(0, 1)]
    for _ in range(k):
        u, w = caps[-1]
        require(u < w, "a ratio cap needed by the proof is unavailable")
        f, g = t * w, s * (w - u)
        z = gcd(f, g)
        caps.append((f // z, g // z))
    return caps


def interval(x, X, y, Y, margin):
    """Integers in [min(x/X, y/Y) - margin, max(x/X, y/Y) + margin]."""
    if X < 0:
        x, X = -x, -X
    if Y < 0:
        y, Y = -y, -Y
    require(X > 0 and Y > 0, "undefined projection")
    if x * Y > y * X:
        x, X, y, Y = y, Y, x, X
    u, w = margin
    return -((u * X - x * w) // (X * w)), (y * w + u * Y) // (Y * w)


def size(bounds):
    lo, hi = bounds
    return max(0, hi - lo + 1 - int(lo <= 0 <= hi))


def exclude(s, t, k):
    """Exclude a terminal zero at length 2*k+1 by integer projection."""
    require(1 < s < 4 * t and gcd(s, t) == 1, "expected a reduced parameter")
    caps = ratio_caps(s, t, k)
    pairs = list(endpoint_pairs(s, t, k))
    require(pairs, "middle divisor missing")
    nodes = 0
    failure = f"unexpected zero at {s}/{t}, length at most {2*k+1}"

    def projected(a, b, A, B, C, D):
        # If the denominator has a pole on the other interval,
        # None means that this projection supplies no restriction.
        h, l = caps[b]
        if abs(D) * l <= abs(C) * h:
            return None
        return interval(-t * (B * l - A * h), s * (D * l - C * h),
                        -t * (B * l + A * h), s * (D * l + C * h), caps[a-1])

    def clipped(a, B, D, H, bounds):
        # |sD(n+x')+tB| <= H. Optionally intersect the full projection.
        lo, hi = interval(-t * B - H, s * D, -t * B + H, s * D, caps[a-1])
        if bounds is not None:
            lo, hi = max(lo, bounds[0]), min(hi, bounds[1])
        return lo, hi

    def one_arm(a, B, D):
        # B*x + D = 0. Strip the last digit using an exact rational target.
        nonlocal nodes
        nodes += 1
        if D == 0:
            # At positive length x cannot vanish. B and D cannot both
            # vanish because every substitution has nonzero determinant.
            require(B != 0, failure)
            return
        x, X = -t * B, s * D
        if a == 1:
            require(x == 0 or x % X, failure)
            return
        lo, hi = interval(x, X, x, X, caps[a-1])
        for n in range(lo, hi + 1):
            if n:
                one_arm(a - 1, X, n * X - x)

    def last_pair(A, B, C, D):
        # This also checks the scaling and residue used to generate pairs.
        H = s ** (k - 1)
        require(not any(entry % H for entry in (B, C, D)), "bad scaling")
        require(B // H % s == C // H % s == pow(t, k-1, s), "bad residues")
        require(t*t*(B*C - A*D) == (H * t**k)**2, "bad determinant")
        step = s * D
        for f, g in pairs:
            u, w = f - t * B, g - t * C
            if u and w and not u % step and not w % step:
                raise ArithmeticError(failure)

    def last_three(A, B, C, D):
        # One left and two right digits remain. Return False to use the
        # ordinary projections whenever the divisibility loop would be long.
        u, w = s*s*D, s*t*C
        G = gcd(u, w)
        U, V = u // G, w // G
        modulus = abs(U)
        if isqrt(max(abs(g - s*t*D) for _, g in pairs) // G) > 100000 * modulus:
            return False
        inv = pow(V, -1, modulus)
        for f, g in pairs:
            num = g - s*t*D
            if not num or num % G:
                continue
            W = num // G
            radius = isqrt(abs(W))
            # e = U*m + V, e*z = W. One factor has modulus <= radius.
            for small_e, shift in ((True, V), (False, inv * W)):
                first = (shift + radius) % modulus - radius
                for r in range(first, radius + 1, modulus):
                    if not r or W % r:
                        continue
                    e = r if small_e else W // r
                    require(not (e - V) % U, "bad progression")
                    m = (e - V) // U
                    if not m:
                        continue
                    x = f - t * (t * A + s * m * B)
                    if x and not x % (G * e):
                        raise ArithmeticError(failure)
        return True

    def visit(a, b, A, B, C, D):
        nonlocal nodes
        nodes += 1
        require(D != 0, failure)
        if a == b == 1:
            last_pair(A, B, C, D)
            return
        L = projected(a, b, A, B, C, D)
        R = projected(b, a, A, C, B, D)
        if (L is not None and not size(L)) or (R is not None and not size(R)):
            return
        options = []
        if L is not None:
            options.append((size(L), L, None))
        if R is not None:
            options.append((size(R), None, R))
        if a + b == 3 and all(cost >= 3 for cost, _, _ in options):
            covered = last_three(A, B, C, D) if a == 1 else last_three(A, C, B, D)
            if covered:
                return
        # Both ranges together give a third cover. They may overlap.
        if all(cost >= 4 for cost, _, _ in options):
            H = 1 + isqrt(t*t * abs(B*C - A*D))
            l = clipped(a, B, D, H, L)
            r = clipped(b, C, D, H, R)
            options.append((size(l) + size(r), l, r))
        _, L, R = min(options, key=lambda item: item[0])
        if L is not None:
            for n in range(L[0], L[1] + 1):
                if not n:
                    continue
                u, w = t * A + s*n*C, t * B + s*n*D
                if a == 1:
                    one_arm(b, u, w)
                else:
                    visit(a-1, b, s*C, s*D, u, w)
        if R is not None:
            for n in range(R[0], R[1] + 1):
                if not n:
                    continue
                u, w = t * A + s*n*B, t * C + s*n*D
                if b == 1:
                    one_arm(a, u, w)
                else:
                    visit(a, b-1, s*B, u, s*D, w)

    num, den = caps[k]
    for n in range(1, 2 * num // den + 1):
        visit(k, k, 0, 1, 1, n)
    return nodes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true", help="display nodes at each odd length")
    parser.add_argument("--witnesses-only", action="store_true", help="skip lower bound searches")
    args = parser.parse_args()
    require(set(WITNESSES) == {s for s in range(1, 50) if s % 13}, "missing numerator")
    for s, word in WITNESSES.items():
        require(evaluate(s, 13, word) == 0, f"failed witness at {s}/13")
    printed = (13, -2, 9, 1, -1, 1, -1, -6, -52)
    require(evaluate(33, 13, printed) == 4225, "unexpected value of printed sequence")
    print(f"Verified {len(WITNESSES)} explicit continuant zeros.", flush=True)
    if args.witnesses_only:
        return
    total = 0
    bounds = {(s, 13): len(word) for s, word in WITNESSES.items()}
    bounds.update(LOWER)
    for (s, t), stop in bounds.items():
        if s == 1:
            require(stop == 2, "expected degree two at 1/13")
            continue
        counts = [(d, exclude(s, t, d//2)) for d in range(3, stop, 2)]
        total += sum(c for _, c in counts)
        if args.detail or (s, t) in LOWER:
            sign = ">=" if (s, t) in LOWER else "="
            print(f"m({s}/{t}) {sign} {stop}", counts if args.detail else "", flush=True)
    print(f"All lower checks passed. Visited {total} projection nodes.")


if __name__ == "__main__":
    main()
