"""Compute explicit word-length and syllable bounds from the finite bound theorem in paper/quantitative.tex.

Run with Python 3.10+ and the standard library.
    python quantitative_alt.py 399999999 100000000 --block 64
    python quantitative_alt.py -997 1000000000 --asymptotic
    python quantitative_alt.py 39999 10000 --block 2 --full
    python quantitative_alt.py --selftest

The CLI reduces |s|/t before applying the formulas. A reported pair of
bounds refers to the same witness. Different cutoffs may use different words.
No greedy procedure, matrix membership test or small witness is promised.

The default block size 64 is convenient for examples. Use --asymptotic
for M=u^2+2 in the asymptotic estimates. Cost rises with the size of the numerator,
trial division of the denominator, the block size and the returned bounds.
All comparisons affecting the bounds are exact.
"""

import argparse
import sys
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt


def divup(a, b):
    return (a + b - 1) // b


def sqrtup(a):
    return 1 + isqrt(a - 1)


def logup(a):
    """Ceiling of log2(a) for a positive integer."""
    return (a - 1).bit_length()


def _log_unit_bounds(a, b, n):
    """Rational bounds on ln(a/b) for 1 <= a/b <= 2."""
    z = Fraction(a-b, a+b)
    z2 = z*z
    term = z
    low = Fraction(0)
    for j in range(n):
        low += term/(2*j+1)
        term *= z2
    # The tail is bounded by a geometric series.
    return 2*low, 2*(low + term/((2*n+1)*(1-z2)))


@lru_cache(maxsize=16)
def _ln2(n):
    return _log_unit_bounds(2, 1, n)


def _log_bounds(a, b, n):
    """Enclose ln(a/b) by rescaling into [1, 2]."""
    k = a.bit_length() - b.bit_length()
    if a < (b << k):
        k -= 1
    lo2, hi2 = _ln2(n)
    lo, hi = _log_unit_bounds(a, b << k, n)
    return lo + k*lo2, hi + k*hi2


def _equal_powers(a, b, p, c, d, q):
    h = gcd(p, q)
    p, q = p//h, q//h
    h = gcd(a, b)
    a, b = a//h, b//h
    h = gcd(c, d)
    c, d = c//h, d//h
    # For coprime p,q equality forces a=z**q and c=z**p with z >= 2.
    if q >= a.bit_length() or p >= c.bit_length():
        return False
    return pow(a, p) == pow(c, q) and pow(b, p) == pow(d, q)


def steps(a, b, c, d, m=1):
    """Least n with (a/b)**n >= (c/d)**m, using exact enclosures."""
    if not (a > b > 0 and c > d > 0 and m > 0):
        raise ValueError("Expected a/b > 1, c/d > 1 and m positive.")
    terms = 8
    while True:
        xlo, xhi = _log_bounds(a, b, terms)
        ylo, yhi = _log_bounds(c, d, terms)
        low, high = m*ylo/xhi, m*yhi/xlo
        n = divup(low.numerator, low.denominator)
        upper = divup(high.numerator, high.denominator)
        if n == upper:
            return n
        if n+1 == upper and _equal_powers(a, b, n, c, d, m):
            return n
        terms *= 2


def factors(t):
    a = 2
    while t > 1:
        if a*a > t:
            a = t
        e = 0
        while t % a == 0:
            t //= a
            e += 1
        if e:
            yield a, e
        a += 1 if a == 2 else 2


@lru_cache(maxsize=128)
def exact_local_gain(a, e, M):
    """W_{2M}(0) for a prime power a**e, in the exact local return count."""
    # Each level j is multiplied by a**j.
    data = [{0: 1}, {}, {}]
    for j in range(2*M):
        curr, nxt, nxt2 = data
        for h, w in curr.items():
            for r in range(min(h,e)+1):
                z = h+e-2*r
                if z <= e*(2*M-j-1):
                    nxt[z] = nxt.get(z,0)+w*(a if r == h else a-1)
            if h > e and h <= e*(2*M-j-2):
                nxt2[h] = nxt2.get(h,0)+w*a
        # States too high to fall to zero in the remaining steps were skipped.
        data = [nxt, nxt2, {}]
    return Fraction(data[0][0], a**(2*M))


def _base(s, D, M):
    lo, hi = 0, sqrtup(s)
    target = (s**M)*D.denominator
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**(2*M)*D.numerator >= target:
            hi = mid
        else:
            lo = mid
    return hi


def _finish(s, t, u, g, R0, z, R, V, eta):
    E = 8*(2*R0+u)
    h = sqrtup(divup(6400*t,4*t-s))
    n0 = 4*h*(1 << 23)*V*V
    I = steps(E+g,E,128*u*u*(h+1),1)
    J = steps(z,z-2,(2*u+1)*u+g,g*u)
    N = I+J
    assert g*2 >= u and g <= u and V >= max(2*R0+u,z,eta,9)
    assert I <= 217*(2*R0+u) and J <= 2*z and N <= 220*V
    assert N*eta <= (1 << 23)*V*V
    factor = pow(3,I) << (J+1)
    L = factor*(n0+4*N*u*(n0+2*eta)*((t+1)<<R))
    S = factor*(n0+8*N*u*(n0+2*eta))
    return I,J,logup(L),logup(S),L,S


def bounds_exact(s, t, M=64, y=Fraction(4,7)):
    """Length and syllable bounds from the finite bounds theorem."""
    if not (0 < s < 4*t and gcd(s,t) == 1):
        raise ValueError("Need reduced s/t in (0, 4).")
    if not (M >= 2 and isinstance(y,Fraction) and Fraction(1,2) <= y < 1):
        raise ValueError("Need M >= 2 and a rational y in [1/2, 1).")
    u, v = logup(t+1), logup(s)
    D, tau = Fraction(1), 1
    for a, e in factors(t):
        D *= exact_local_gain(a,e,M)
        tau *= e+1
    b = _base(s,D,M)
    g = max(divup(u,2),u-2*logup((v+1)*tau))
    R0 = 4*max(sqrtup(sqrtup(divup(s*s,t))),divup(b,v+1))
    z = divup((b+4*u+6)*y.denominator,y.numerator)
    R = max(R0, steps(4,1,y.denominator,y.denominator-y.numerator,z))
    return _finish(s,t,u,g,R0,z,R,M*(2*R+2)+u,M+1)


def _direct_matrix_gain(t, M):
    """Independent small test from the product F(x_1)...F(x_{2M}) mod t^M."""
    T = t**M
    data = {(1,0,0,1): 1}
    for _ in range(2*M):
        nxt = {}
        for (a,b,c,d), w in data.items():
            for x in range(T):
                z = ((a*x+b)%T,(a*t)%T,(c*x+d)%T,(c*t)%T)
                nxt[z] = nxt.get(z,0)+w
        data = nxt
    return Fraction(data.get((0,0,0,0),0),T**(2*M-1))


def selftest():
    if not __debug__:
        raise ValueError("Run --selftest without the Python -O flag.")
    for a,b,c,d,m in [(2,1,8,1,1),(4,1,2,1,17),(4,1,2,1,18),
                      (5,4,25,16,3),(81,16,9,4,130),(10001,10000,9,8,1),
                      (72,71,119,11,1),(243,211,543,512,9)]:
        n = steps(a,b,c,d,m)
        assert pow(a,n)*pow(d,m) >= pow(b,n)*pow(c,m)
        assert pow(a,n-1)*pow(d,m) < pow(b,n-1)*pow(c,m)
    for t,M in [(2,2),(3,2),(4,2),(2,3),(2,4),(3,3)]:
        gain = Fraction(1)
        for a,e in factors(t):
            gain *= exact_local_gain(a,e,M)
        assert gain == _direct_matrix_gain(t,M)
    for s,t in [(1,1),(2,1),(3,1),(1,2),(1,101),(5,101),(403,101)]:
        for row in (bounds_exact(s,t,2),
                    bounds_exact(s,t,3,Fraction(1,2)),
                    bounds_exact(s,t,4,Fraction(9,10))):
            _,_,ell,sig,L,S = row
            assert L >= S > 0
            assert 2**(ell-1) < L <= 2**ell
            assert 2**(sig-1) < S <= 2**sig
    assert bounds_exact(399999999,100000000,64)[:4] == (23289,993,38915,38007)
    assert bounds_exact(997,1000000000,64)[:4] == (320,157,907,741)
    print("Passed exact log, local matrix, gain, endpoint and sample checks.")


def cutoff(value):
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError("Expected a rational with nonzero denominator.") from exc


def main():
    if "--full" in sys.argv[1:] and hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("s",nargs="?",type=int,help="Signed nonzero numerator")
    parser.add_argument("t",nargs="?",type=int,help="Positive denominator")
    parser.add_argument("--block",type=int,default=64,metavar="M",
                        help="Block size for the local return count (default 64)")
    parser.add_argument("--asymptotic",action="store_true",
                        help="Use M=u^2+2 in the exact method")
    parser.add_argument("--y",type=cutoff,default=Fraction(4,7),
                        help="Rational cutoff parameter for exact (default 4/7)")
    parser.add_argument("--syllables",action="store_true",
                        help="Use y=u/(u+1) in the exact method")
    parser.add_argument("--full",action="store_true",help="Also print full decimal bounds")
    parser.add_argument("--selftest",action="store_true")
    args = parser.parse_args()
    if args.selftest:
        selftest()
        if args.s is None and args.t is None:
            return
    if args.s is None or args.t is None or not (0 < abs(args.s) < 4*args.t):
        parser.error("Expected integers s,t with 0 < |s| < 4t.")
    if args.block < 2 or not (Fraction(1,2) <= args.y < 1):
        parser.error("Need M >= 2 and 1/2 <= y < 1.")
    h = gcd(abs(args.s),args.t)
    s,t = abs(args.s)//h,args.t//h
    u = logup(t+1)
    M = u*u+2 if args.asymptotic else args.block
    y = Fraction(u,u+1) if args.syllables else args.y
    print(f"Reduced absolute parameter {s}/{t}")
    print("The bounds apply to one nonempty reduced relation.")

    def show(name, result):
        I,J,ell,sig,L,S = result
        print(f"{name}   I={I}   J={J}   length <= 2^{ell}   syllables <= 2^{sig}")
        if args.full:
            print(f"length <= {L}")
            print(f"syllables <= {S}")
            print(f"minimum Chebyshev degree <= {S-1}")

    show(f"exact(M={M},y={y})",bounds_exact(s,t,M,y))

if __name__ == "__main__":
    main()
