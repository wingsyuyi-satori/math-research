"""Exact, small certificates for the section on runs and midpoint bounds.

Run with Python 3.10 or later. Only the standard library is required.
All cutoffs follow from bounds for ratios of adjacent continuants.
No a priori bound on the sizes of integer exponents is assumed.
"""

from fractions import Fraction as F
from math import ceil, floor


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def continuants(q, word):
    """Return D_0 through D_k in the convention of the paper."""
    a, b = F(0), F(1)
    result = [b]
    for j, n in enumerate(word, 1):
        require(isinstance(n, int) and n, "expected nonzero integer exponents")
        a, b = b, n * (1 if j % 2 else q) * b + a
        result.append(b)
    return tuple(result)


def check_matrix(q, word, exponent):
    """Multiply B^n1 A^n2 ... B^nk directly and compare with L(q e)."""
    require(len(word) % 2, "odd length required")
    a, b, c, d = 1, 0, 0, 1
    for i, n in enumerate(word):
        if i % 2:
            a, c = a + n * q * b, c + n * q * d
        else:
            b, d = b + n * a, d + n * c
    require((a, b, c, d) == (1, 0, q * exponent, 1), "matrix mismatch")
    require(continuants(q, word)[-2:] == (1, 0), "normalization failed")
    require(continuants(q, word[1:-1])[-1] == exponent, "wrong return exponent")


def largest_prime(n):
    require(n >= 2, "a nonintegral parameter is required")
    p = 2
    while p * p <= n:
        if n % p:
            p += 1
        else:
            n //= p
    return n


def prefix_bounds(q):
    """f^j(0) through the first j with f^j(0) >= 1. Then N = j + 1."""
    require(1 < q < 4 and q.denominator > 1, "outside the table's range")
    caps = [F(0)]
    while caps[-1] < 1:
        caps.append(1 / (q * (1 - caps[-1])))
    return caps


def integers(low, high):
    for n in range(ceil(low), floor(high) + 1):
        if n:
            yield n


def large_arms(v, caps, threshold):
    """All arms of length len(caps) with final x >= threshold.

    Earlier ratios have absolute value bounded by caps[j]. The inner
    generator returns (word, x_j, Phi_j), with Phi_j as defined in the text.
    """
    def visit(j, low, high):
        low, high = max(low, -caps[j]), min(high, caps[j])
        if low > high:
            return
        if j == 0:
            yield (), F(0), F(1)
            return
        require(not low <= 0 <= high, "unexpected shorter high arm")
        left, right = v / high, v / low
        cap = caps[j - 1]
        for n in integers(left - cap, right + cap):
            for word, x, value in visit(j - 1, left - n, right - n):
                yield word + (n,), v / (n + x), value * (n + x)

    cap = caps[-1]
    for n in integers(-cap, cap + v / threshold):
        for word, x, value in visit(len(caps) - 1, -n, v / threshold - n):
            require(n + x > 0, "zero continuant in an arm")
            yield word + (n,), v / (n + x), value * (n + x)


def mirrors(v, caps, value, ratio):
    """Recover every second arm, returned in reverse order."""
    def visit(j, curr, prev):
        if j == 1:
            if prev == 1 and curr and curr.denominator == 1:
                yield (int(curr),)
            return
        require(prev != 0, "unexpected zero denominator")
        center, cap = curr / prev, caps[j - 1]
        for n in integers(center - cap, center + cap):
            before = (curr - n * prev) / v
            if not before or v.denominator ** ((j - 2) // 2) % before.denominator:
                continue
            for tail in visit(j - 1, prev, before):
                yield (n,) + tail

    yield from visit(len(caps), value, value * ratio / v)


def first_high(q, last_k):
    """Check every h = k + 1 through the first k with |x_k| >= p/2."""
    p, v = largest_prime(q.denominator), 1 / q
    threshold = F(p, 2)
    initial = prefix_bounds(q)
    caps = [x for x in initial if x < threshold]
    while len(caps) <= last_k:
        large = list(large_arms(v, caps, threshold))
        if large:
            break
        caps.append(threshold)
    else:
        raise ArithmeticError("no high arm by the stated row")
    k = len(caps)
    bound = max(x for _, x, _ in large)
    successes = set()
    for a, x, value in large:
        for j in integers((x - bound) / p, (x + bound) / p):
            y = j * p - x
            if not y:
                continue
            for rev_b in mirrors(v, caps, (-1) ** k * value, y):
                word = a + (-j * p,) + rev_b
                require(continuants(q, word)[-2:] == (1, 0), "gluing failure")
                e = continuants(q, word[1:-1])[-1]
                if e and e.denominator == 1:
                    check_matrix(q, word, e)
                    successes.add(word + (-int(e),))
    return k, len(large), successes


def short_zeros(q, arm_length):
    """Exclude a zero at length 2*arm_length + 1.

    Solve A*x*y + B*x + C*y + D = 0 by integer projection. The two
    arguments are ratios coming from arms with at most four entries.
    """
    v = 1 / q
    caps = prefix_bounds(q)
    require(0 < arm_length < len(caps) - 1, "prefix bound out of range")
    nodes = 0

    def projected(a, radius, A, B, C, D):
        if a == 0 or abs(C) * radius >= abs(D):
            return None
        ends = [-v * (A * y + B) / (C * y + D) for y in (-radius, radius)]
        return ceil(min(ends) - caps[a - 1]), floor(max(ends) + caps[a - 1])

    def visit(a, b, A, B, C, D):
        nonlocal nodes
        nodes += 1
        require(D != 0, "zero found in a central block")
        if a == b == 0:
            return
        left = projected(a, caps[b], A, B, C, D)
        right = projected(b, caps[a], A, C, B, D)
        if left is None and right is None:
            # Either |x| >= radius, or restrict x to [-radius, radius].
            radius = abs(D) / (2 * abs(B))
            limit = floor(v / radius + caps[a - 1])
            left = -limit, limit
            right = projected(b, radius, A, C, B, D)
            require(right is not None, "projection failure")
        elif left and right:
            if left[1] - left[0] < right[1] - right[0]:
                right = None
            else:
                left = None
        if left:
            for n in integers(*left):
                visit(a - 1, b, C, D, v * A + n * C, v * B + n * D)
        if right:
            for n in integers(*right):
                visit(a, b - 1, B, v * A + n * B, D, v * C + n * D)

    for n in range(1, floor(2 * caps[arm_length]) + 1):
        visit(arm_length, arm_length, F(0), F(1), F(1), F(n))
    return nodes


# (q, N, lower bound from the sine test, first high k, number of high
# positive arms, lower bound after exact gluing)
ROWS = [
    (F(51, 13), 22, 46, 24, 7, 52),
    (F(67, 17), 25, 52, 26, 3, 56),
    (F(74, 19), 19, 40, 20, 15, 44),
    (F(75, 19), 27, 56, 27, 1, 58),
    (F(83, 21), 28, 58, 29, 3, 62),
    (F(87, 22), 29, 60, 29, 1, 62),
    (F(41, 13), 6, 14, 7, 3, 16),
    (F(5, 2), 4, 8, 3, 1, 10),
]


def main():
    q = F(41, 13)
    short = (-29198, 2, -1, 1, -1, 1, -1, 3, 104, 1, -54)
    check_matrix(q, short, F(-1, 169))
    require(continuants(q, short) ==
            (1, -29198, -184171, 154973, 304590, -149617, -167279,
             17662, F(-2201, 13), 54, 1, 0), "wrong continuant sequence")
    check_matrix(q, (3, -1, 1, -1, 1, -1, 2, 182, -3, 1, -1, 1, -1, 1, -2), 182)
    check_matrix(F(5, 2), (2, -1, 1, -1, 2), F(1, 2))
    check_matrix(F(5, 2), (-2, 1, -1, 1, -4, 1, -1, 1, -2), -1)
    counts = [short_zeros(q, length) for length in (3, 4)]
    require(counts == [10, 6141], f"unexpected search counts {counts}")
    print(f"41/13 has no zero at length 7 or 9. Node counts {counts}.")
    print("    q    p   N  sine   k  high   r_lower")
    for q, expected_N, sine, first, count, lower in ROWS:
        p, caps = largest_prime(q.denominator), prefix_bounds(q)
        N = len(caps)
        test = 2 * (N if 2 * caps[-1] >= p else N + 1)
        k, high, hits = first_high(q, first)
        result = 2 * (k + 1 + int(not hits))
        require((N, test, k, high, result) == (expected_N, sine, first, count, lower),
                f"table mismatch for {q}: {(N, test, k, high, result)}")
        print(f"{str(q):>5}   {p:2}  {N:2}   {test:2}   {k:2}   {high:2}       {result:2}")
    print("All exact continuant, matrix and exclusion checks passed.")


if __name__ == "__main__":
    main()
