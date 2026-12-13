"""Check the two finite computations for the quadratic examples in the paper.

Run with Python 3. No packages are needed. Interval endpoints are integers
in units of 10**(-16), rounded outwards. The continuants themselves are
evaluated exactly in Q[X]/(T X**2 - P X + C).
"""
if not __debug__:
    raise SystemExit("Use Python without -O to run the checks.")

S = 10**16


def configure(k):
    """Choose the quadratic and validate an enclosure of v = 1/q."""
    global V, U, M, T, P, C
    if k == 4:
        T, P, C = 10, 17, 1
        V = 6101330809702499
        M = [0, 62*S//100, 16*S//10, 51*S//10, 35*S]
    else:
        assert k == 5
        T, P, C = 10, 27, 8
        V = 4235157239902072
        M = [0, S//2, 3*S//4, 17*S//10, 51*S//10, 69*S]
    U = V + 1
    disc = P**2 - 4*T*C
    assert P*S - 2*C*U > 0
    assert (P*S - 2*C*V)**2 > disc*S*S > (P*S - 2*C*U)**2


def ceildiv(x, y):
    return -((-x)//y)


def divide(a, b):
    """Enclose v / [a,b] for an interval avoiding zero."""
    assert a*b > 0 and a <= b
    if a > 0:
        return S*V//b, ceildiv(S*U, a)
    return S*U//b, ceildiv(S*V, a)


def digits(j, lo, hi, cap=None):
    """Cover all j-digit strings with endpoint in [lo,hi]."""
    lo, hi = max(lo, -M[j]), min(hi, M[j])
    if lo > hi:
        return
    if not j:
        yield ()
        return
    if lo <= 0 <= hi:
        # A nonempty nonsingular endpoint is bounded away from zero
        # when all digits have modulus at most cap.
        assert cap is not None
        z = V*S//(cap*S + M[j-1])
        assert z > 0
        yield from digits(j, lo, -z, cap)
        yield from digits(j, z, hi, cap)
        return
    a, b = divide(lo, hi)
    yield from tails(j, a, b, cap)


def tails(j, a, b, cap=None):
    """Cover strings with n_j + x_(j-1) in [a,b]."""
    low = ceildiv(a-M[j-1], S)
    high = (b+M[j-1])//S
    if cap is not None:
        low, high = max(low, -cap), min(high, cap)
    for n in range(low, high+1):
        if n:
            for pre in digits(j-1, a-n*S, b-n*S, cap):
                yield pre + (n,)


def D(word):
    """Return a,b,c,d,s with D_k=(a+b q)/s and D_(k-1)=(c+d q)/s."""
    a, b, c, d, s = 1, 0, 0, 0, 1
    for j, n in enumerate(word, 1):
        if j % 2:
            a, b, c, d = n*a+c, n*b+d, a, b
        else:
            a, b, c, d, s = -C*n*b+T*c, n*(T*a+P*b)+T*d, T*a, T*b, T*s
    return a, b, c, d, s


def endpoint(word):
    a, b = 0, 0
    for n in word:
        a, b = divide(a+n*S, b+n*S)
    return a, b


def bounds(k):
    # First use ordinary forward substitution before trying pole bounds.
    a = U
    assert a <= M[1]
    for j in range(2, k-1):
        _, a = divide(S-a, S+a)
        assert a <= M[j]
    w = (5, -1, 1, -2) if k == 4 else (5, -1, 1, -1, 2)
    singular = {tuple(s*t for t in u) for s in (-1, 1) for u in (w, w[::-1])}
    # Cover all possible poles and |x_j| >= M_j. The call to tails here
    # only uses the already verified earlier bounds.
    for j in (k-1, k):
        h = ceildiv(S*U, M[j])
        strings = set(tails(j, -h, h))
        assert strings == (set() if j < k else singular)
        assert all(D(u)[:2] == (0, 0) for u in strings)
        print(f"j = {j}    large or singular candidates {len(strings)}, all singular")
    return singular


def check_singular(singular):
    """Check all ordered pairs by affine interpolation in the middle digit."""
    for left in singular:
        for right in singular:
            def values(n):
                w = left + (n,) + right[::-1]
                a, b, c, d, s = D(w)
                _, y, _, _, _ = D(w[1:-1])
                return (a, b, c-s, d), y

            # The first four entries encode D_terminal = 0, D_previous = 1.
            # The last entry must vanish for the closing exponent to be rational.
            test0, y0 = values(0)
            test1, y1 = values(1)
            assert test0 == test1
            if not any(test0):
                assert y0 != y1
                # The only possible n = y0/(y0-y1) is zero or nonintegral.
                assert y0 == 0 or y0 % (y0-y1) != 0


def check(k, j):
    total = 0
    records = []
    for n in range(1, 2*M[j]//S+1):
        for left in digits(j, -M[j], -(n*S//2), n):
            if D(left)[:2] == (0, 0):
                continue
            total += 1
            a, b = endpoint(left)
            for right in digits(j, -n*S-b, -n*S-a, n):
                assert D(right)[:2] != (0, 0)
                w = left + (n,) + right[::-1]
                x, y, c, d, s = D(w)
                assert (x, y) == (0, 0)
                normalized = c == s and d == 0
                if normalized:
                    x, y, _, _, s = D(w[1:-1])
                    assert y != 0  # The closing exponent would be irrational.
                records.append((n, left, right, normalized))
    if k == 4:
        assert j == 4 and total == 273
        assert records == [
            (10, (1, -1, 1, 1), (10, -1, 1, -2), False),
            (34, (-1, -1, 1, -1), (-1, 1, -10, 1), False),
        ]
    else:
        v2, v5 = (2, -1, 1, -1), (5, -1, 1, -1)
        expected = [(7, v2, v5, False), (10, v2, v2, True)]
        assert total == (21 if j == 4 else 314)
        assert records == (expected if j == 4 else [])
    print(f"j = {j}    first halves {total}, candidate pairs {len(records)}")


if __name__ == "__main__":
    for length in (4, 5):
        configure(length)
        print(f"Quadratic {T} q^2 - {P} q + {C}")
        check_singular(bounds(length))
        for j in range(4, length+1):
            check(length, j)
    print("Passed. No candidate yields a closing word.")
