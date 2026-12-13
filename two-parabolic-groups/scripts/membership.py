"""Small independent checks of the rational membership arguments.

All matrix arithmetic and unit fraction tests are exact. The finite prime
range here illustrates the uniform proof, which is in paper/short-shift.tex.
"""

from fractions import Fraction as F
from math import gcd, isqrt


def multiply(a, b):
    x, y, z, w = a
    i, j, k, l = b
    return (x*i+y*k, x*j+y*l, z*i+w*k, z*j+w*l)


def upper(x):
    return (1, x, 0, 1)


def lower(x):
    return (1, 0, x, 1)


def alternating(q, ns):
    value = upper(0)
    for j, digit in enumerate(ns):
        assert digit
        value = multiply(value, upper(digit) if j % 2 else lower(q*digit))
    return value


def D(q, ns):
    a, b = 0, 1
    for j, digit in enumerate(ns):
        a, b = b, (q if j % 2 else 1)*digit*b+a
    return b


def signed_three_units(q):
    """Find q = 1/a + 1/b + 1/c, sorting by absolute denominator."""
    s, t = q.numerator, q.denominator
    for da in range(1, 3*t//s + 1):
        for a in (da, -da):
            u, v = a*s-t, a*t
            if not u:
                return (a, da, -da)
            for db in range(da, 2*abs(v)//abs(u) + 1):
                for b in (db, -db):
                    numerator = u*b-v
                    denominator = v*b
                    if numerator and denominator % numerator == 0:
                        c = denominator//numerator
                        if abs(c) >= db:
                            assert sum(F(1, k) for k in (a, b, c)) == q
                            return (a, b, c)
    return None


def check_squares():
    checked = 0
    for p in range(5, 1500, 2):
        if any(p % r == 0 for r in range(3, isqrt(p)+1, 2)):
            continue
        for n in (p, -p):
            q = F((n-1)**2, n*n)
            w = (-n, n, (n+1)//2, 1, -1, -n*n, (n+1)//2)
            assert alternating(q, w) == upper(F(1, n))
            assert (D(q, w), D(q, w[:-1]), D(q, w[1:-1])) == (0, 1, F(1, n))
            # Convert the normalized word to an exact prescribed inner value.
            v = w + (3,) + w + (-5,) + tuple(-d for d in reversed(w))
            assert D(q, v) == 0 and D(q, v[:-1]) == 1
            assert D(q, v[1:-1]) == F(1, n)-2
            m = abs(n-1)
            residue = 1
            for j in range(1, m+1):
                residue = residue*p % (m*m)
                assert (residue in (1, m*m-1)) == (j == m)
            if q != F(16, 25):
                assert signed_three_units(q) is None, (q, signed_three_units(q))
            checked += 1
    assert alternating(F(16, 25), (25, -1, 2, -5, 5)) == upper(F(2, 5))
    assert alternating(F(25, 36), (-1, 2, -3, 3))[3] == F(-1, 24)
    print(f"Square families verified at {checked} positive parameters with 5 <= p < 1500.")


def check_targets():
    count = 0
    for t in range(2, 101):
        for s in range(-4*t+1, 4*t):
            if gcd(s, t) != 1:
                continue
            # Solve the congruence independently of the Lean Bezout formula.
            c = (t+1)*pow(t-s, -1, t*t) % (t*t)
            d, n = divmod(1+s*c, t)
            a, l = divmod(c-1-d, t)
            assert not (n or l)
            target = (1+s*a, 1+d, s*(c-d), 1+s*c)
            g = multiply(multiply(lower(s*c), upper(1)), lower(-F(s, t)))
            assert target == multiply(upper(F(1, t)), g)
            assert target[0]*target[3] - target[1]*target[2] == 1
            count += 1
    assert count == 24344
    print(f"Integral target identities verified on {count} signed inputs.")


def check_change():
    count = 0
    for p in (2, 3, 5, 7):
        for r in (2, 3, 5, 7):
            if p == r:
                continue
            for s in range(1, 12):
                if gcd(s, r*p) != 1:
                    continue
                # k need only start at the order modulo r^2.
                k = 1
                while pow(p, k, r*r) != 1:
                    k += 1
                P = p**k
                b, X = 0, P-1
                while X % r == 0:
                    b, X = b+1, X//r
                while (r**(b+1)-1) % s:
                    b, k = b+1, k*r
                # Avoid materializing towers. Small tests use exact full integers.
                if k > 1800:
                    continue
                P = p**k
                X, rem = divmod(P-1, r**b)
                assert not rem and X % r
                t, y = p*r, r**(b+1)-1
                C, rem = divmod(y, s)
                assert not rem
                q, x = F(s, t), F(X, r)
                assert P == 1+x*(1+y)
                assert y/q == C*t and F(y, P)/q == F(C*t, P)
                assert -x*y/P/q == F(-X*C*(t//r), P)
                left = multiply(multiply(multiply(upper(x), lower(y)), upper(1)), lower(-x*y/P))
                assert left == multiply(lower(F(y, P)), upper(P))
                count += 1
    assert count >= 25
    print(f"Changed denominator primes in {count} exact matrix tests, including r = 2.")


if __name__ == "__main__":
    check_squares()
    check_targets()
    check_change()
