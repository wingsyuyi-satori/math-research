"""Integer-pair checks for the quadratic conjugate construction.

Coefficients are in the order Z[s] on the basis (1, s), with s^2 = D.
Products are verified as matrices, without floating point arithmetic.
"""
ROWS = [
    (2, (1, 1), "L", -2, (1, 1), (-3, 2)),
    (3, (1, 1), "L", -1, (1, 1), (-2, 1)),
    (5, (1, 1, 1), "U", -2, (5, 2), (-9, 4)),
    (6, (1, 1, 1), "U", -1, (6, 2), (-5, 2)),
    (7, (1, 1, 1, 1), "L", -10, (8, 3), (127, -48)),
    (8, (-1, -1, 1, 1, 1, 1, 1), "U", 2, (96, 34), (577, -204)),
    (10, (-1, 1, 1, 1, 1, 1, 1), "U", 2, (-120, -38), (721, -228)),
    (11, (-1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1), "U", 178, (1320, 398), (79201, -23880)),
]

ONE = (1, 0)
ZERO = (0, 0)
IDENTITY = (ONE, ZERO, ZERO, ONE)


def add(u, v):
    return u[0] + v[0], u[1] + v[1]


def neg(u):
    return -u[0], -u[1]


def bar(u):
    return u[0], -u[1]


def inverse(w):
    a, b, c, d = w
    return d, neg(b), neg(c), a


def upper(u):
    return ONE, u, ZERO, ONE


def lower(u):
    return ONE, ZERO, u, ONE


def check(D, word, typ, j, pivot, unit):
    def mul(u, v):
        return u[0]*v[0] + D*u[1]*v[1], u[0]*v[1] + u[1]*v[0]

    def mm(A, B):
        return tuple(add(mul(A[i], B[k]), mul(A[i+1], B[k+2]))
                     for i in (0, 2) for k in (0, 1))

    def require(ok):
        if not ok:
            raise ArithmeticError(f"Failed quadratic identity at D={D}")

    W = IDENTITY
    for i, n in enumerate(reversed(word)):
        require(n != 0)
        step = upper((n, 0)) if i % 2 else lower((0, n))
        W = mm(step, W)
    a, b, c, d = map(bar, W)
    if typ == "L":
        require(pivot == W[0])
        V = mm(lower((0, j)), (a, b, c, d))
    else:
        require(typ == "U" and pivot == W[2])
        V = mm(upper((j, 0)), (a, neg(b), neg(c), d))
    require(pivot != ZERO)
    G = mm(inverse(W), V)
    require(mm(G, inverse(G)) == IDENTITY)
    require(G[2] == ZERO and G[0] == unit)
    square = mul(unit, unit)
    require(square[1] != 0 and mul(unit, bar(unit)) == ONE)
    require(mm(mm(G, upper(ONE)), inverse(G)) == upper(square))
    print(f"D={D:2}  pivot={pivot}  lambda={unit}  lambda^2={square}")


if __name__ == "__main__":
    if [row[0] for row in ROWS] != [2, 3, 5, 6, 7, 8, 10, 11]:
        raise ValueError("Wrong set of radicands")
    for row in ROWS:
        check(*row)
