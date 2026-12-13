"""Finite exclusions for the asymmetric branches at odd |n| >= 18000.

The exact integer tests match LUPlus/Squares/SumCheck.lean and
LUPlus/Squares/AsymFinite.lean. The bounds are proved in the manuscript
and in Lean. No search over the original five digits is used here.
"""


def sum_coefficients(j, k):
    """Quadratic coefficients in the order used in the sum-one proof."""
    a = (j**2 - 10*j - 9*k + 25)**2
    b = (6*j**4 - 56*j**3 + 68*j**2 + 520*j - 1050
         + (2*j**3 + 22*j**2 + 14*j + 282)*k - (6*j + 312)*k**2)
    c = (9*j**4 + 12*j**3 - 122*j**2 - 84*j + 441
         + (-10*j**3 - 44*j**2 - 90*j + 112)*k
         + (j**2 + 36*j + 200)*k**2 - 4*k**3)
    return a, b, c


def zero_sum():
    """Check both finite ranges of LU.Squares.excludeSum with integers."""
    middle = outer = 0
    for j in range(-19, 20, 2):
        for k in range(-199, 200, 2):
            a, b, c = sum_coefficients(j, k)
            if 10**6 * abs(c) <= 1000 * abs(b) + a:
                raise ArithmeticError(("dominance", j, k))
            middle += 1

    moduli = (3, 5, 7, 11, 13, 16, 23, 29)
    for j in range(-87, 88, 2):
        if abs(j) < 13:
            continue
        k = ((j - 2)**2 + 3) // 4
        a, b, c = sum_coefficients(j, k)
        if not any(all((a + b*u + c*u*u) % q for u in range(q)) for q in moduli):
            raise ArithmeticError(("modular obstruction", j, k))
        outer += 1

    if (middle, outer) != (4000, 76):
        raise ArithmeticError(("range", middle, outer))
    print(f"Sum-one branch verified for {middle} middle pairs and {outer} outer pairs.")


def small_j():
    for j in range(-19, 20):
        for r in range(-27, 28):
            L = -8 * (j + 1) - (r + 6)**2 - 40
            if abs((r + 13) * j + 10) > abs(j) + 2 or L % 4:
                continue
            if abs(j*j*L - 64*j - 16) < j*j:
                raise ArithmeticError((j, r, L))


def cubic():
    for A in range(14, 67):
        c3 = A * (3 * A - 128)
        c2 = -16*A*A + 314*A + 12160
        c1 = 1904*A - 70973
        c0 = -1856*A + 63648
        if A == 43:
            if any((c3*x**3 + c2*x*x + c1*x + c0) % 3 == 0 for x in range(3)):
                raise ArithmeticError(A)
        elif abs(c3)*60**3 <= abs(c2)*60**2 + abs(c1)*60 + abs(c0):
            raise ArithmeticError(A)


if __name__ == "__main__":
    zero_sum()
    small_j()
    cubic()
    print("Verified all 39 x 55 pairs and 53 cubic coefficients.")
