"""Exact finite checks and a bounded-divisor exclusion for square parameters.

The interval in check_odd_minima is exhaustive. The tests of word
identities illustrate the formulas at finite values of their indices.
All matrix arithmetic uses the Python standard library.
"""

from fractions import Fraction as F
from math import isqrt

from membership import D, alternating, lower, upper, multiply


def prime_powers(n):
    p = 3
    while p*p <= n:
        if n % p == 0:
            k = 0
            while n % p == 0:
                k += 1
                n //= p
            yield p, k
        p += 2
    if n > 1:
        yield n, 1


def ratios(factorization):
    """Enumerate coprime positive numerators and denominators for |u|."""
    pairs = [(1, 1)]
    for p, e in factorization:
        powers = [p**k for k in range(1, 4*e+1)]
        pairs = pairs + [(a*c, b) for a, b in pairs for c in powers] + [
            (a, b*c) for a, b in pairs for c in powers]
    return pairs


def small_diagonals():
    survivors = set()
    for n in range(7, 18000, 2):
        # Reversing the word takes u to 1/u.
        for x, y in ratios(prime_powers(n)):
            if x >= y:
                continue
            for m in (n-1, n+1):
                for z in (x, -x):
                    if (z-y) % (m*m) == 0:
                        value, rem = divmod(n**4*z, y)
                        assert rem == 0
                        survivors.add((n, m, value))
    return survivors


def prefixes(n, m, h):
    """Search all admissible prefixes (a,b,c,d) of a length-five zero."""
    t, s = n*n, m*m
    ell, rem = divmod(h-t*t, s)
    assert not rem and t+ell == -2*n-3
    q = F(s, t)
    assert (1+q)/(q-F(1, 2))**2 < 12
    # a*b = -1 or c*d = -1, interchanged by reversal.
    for a in (-1, 1):
        for d in range(-abs(t+ell), abs(t+ell)+1):
            if d == 0 or (t+ell) % d:
                continue
            c, rem = divmod((t+ell)//d-t*a, 2*n-1)
            if c and not rem:
                yield a, -a, c, d
    # Both orientations are tried, so we can bound the first factor.
    for b in range(-11, 12):
        for c in range(-11, 12):
            if not 0 < abs(b*c) <= 11:
                continue
            j, rhs = t+s*b*c, t*ell+h*b*c
            assert j and rhs
            bound = isqrt(abs(rhs))
            start = -bound + (t*c+bound) % abs(j)
            for u in range(start, bound+1, abs(j)):
                if not u or rhs % u:
                    continue
                a, rem = divmod(u-t*c, j)
                assert not rem
                d, rem = divmod(rhs//u-t*b, j)
                if not rem and a and d:
                    assert D(q, (a, b, c, d)) == F(h, t*t)
                    yield a, b, c, d


def check_odd_minima():
    possible = small_diagonals()
    assert possible == {(21, 20, 81), (183, 182, 729), (1641, 1640, 6561)}, possible
    for n, m, h in sorted(possible):
        candidates = list(prefixes(n, m, h))
        assert not candidates, (n, m, h, candidates)
    print("Odd N in [7, 18000): 8997 inputs, both M = N +/- 1.")
    print("Only three diagonal candidates of absolute value below one modulo M^2.")
    print("Excluded every prefix at N = 21, 183 and 1641 without digit truncation.")


def merge(*words):
    """Join adjacent lower blocks and retain zero placeholders."""
    word = []
    for part in words:
        assert len(part) % 2
        if word:
            word[-1] += part[0]
            word += part[1:]
        else:
            word = list(part)
    return tuple(word)


def check_value(q, word, x):
    g = upper(0)
    for i, exponent in enumerate(word):
        assert type(exponent) is int
        g = multiply(g, upper(exponent) if i % 2 else lower(exponent*q))
    assert g == upper(x), (q, word, x, g)


def limits(n, i):
    block, col = divmod(i, 4)
    if n % 2:
        return 8*block + [3, 7, 11, 15][col]
    return 14*block + [-1, 9, 13, 23][col]


def translations(n, upper_index):
    q = F((n-1)**2, n*n)
    if n % 2 == 0:
        v = (-n*n, 1, -1, -n//2, 2*n)
        first = merge(v, v)
    else:
        j = (n+1)//2
        first = (-n, n, j, 1, -1, -n*n, j)
    words = {1: first}
    for k in range(2, upper_index+1):
        if k % 4 == 0:
            i = k-3
            r = n*n+n+1
            h, rem = divmod(n**(i+3)-1, n**4-1)
            assert not rem
            a, b, c = h*(n+1), n*r, -h*n*(n*n+1)
            d, e, f = h*(n*n+1), r, -h*n*n*(n+1)
            words[k] = merge((-c, -b, -a), words[i], (d, e, f))
        else:
            i = k-1
            b = -1 if i % 2 else (-n if n % 2 else F(-1, n))
            scale = (n**(i+2) + F(n, b))/(n*n-1)
            assert scale.denominator == 1
            scale = int(scale)
            mid, rem = divmod(scale*(n+1), 2)
            assert not rem
            head = (-scale*n, -b, mid) if type(b) is int else merge(
                (-scale*n,), first, (mid,))
            words[k] = merge(head, words[i], (-scale, int(n*b), mid))
    for i, w in words.items():
        assert len(w) <= limits(n, i)
        check_value(q, w, F(1, n**i))
    return words


def check_short_words():
    for n in [*range(-15, -2), *range(4, 16)]:
        m, q = abs(n-1), F((n-1)**2, n*n)
        words = translations(n, 2*m)
        for k in (m, 2*m):
            v = n**k
            a, rem = divmod(1-v, m*m)
            assert not rem
            # The middle word starts and ends with lower blocks.
            middle = merge((a,), words[k-2], (-a*v,))
            assert len(middle) <= limits(n, k-2)
            g = upper(-n*n)
            for i, exponent in enumerate(middle):
                g = multiply(g, upper(exponent) if i % 2 else lower(exponent*q))
            assert g == (v, 0, 0, F(1, v))
            assert D(q, middle[:-1]) == F(1, v)
    assert alternating(F(4, 9), (18, 1, -1, -2, -9)) == upper(F(-1, 9))
    assert alternating(F(16, 9), (2, 1, -1, 1, 207))[2:] == (0, F(1, 81))
    assert D(F(4, 9), (-2, 1, 18)) == D(F(9, 16), (2, -1, 16)) == 0
    assert D(F(1, 4), (1, -4)) == 0
    print("All samples of the one-step and three-step formulas and exact diagonals passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check_odd_minima()
    check_short_words()
