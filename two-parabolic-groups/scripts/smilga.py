"""Exact Laurent-polynomial checks for the identities in smilga.tex.

Run with Python 3 and no dependencies.  The first variable may have negative
powers.  All calculations use rational coefficients and independent symbols.
The group-theoretic lifting argument and integrality conditions are in the text.
"""

from fractions import Fraction


class Poly:
    """A finite sum of x^i y^j, represented by its nonzero coefficients."""

    def __init__(self, data):
        if not isinstance(data, dict):
            data = {(0, 0): data}
        self.terms = {k: Fraction(v) for k, v in data.items() if v}

    def __add__(self, other):
        out = self.terms.copy()
        for ij, v in as_poly(other).terms.items():
            out[ij] = out.get(ij, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({ij: -v for ij, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        rhs = as_poly(other)
        for (i, j), a in self.terms.items():
            for (k, l), b in rhs.terms.items():
                key = (i + k, j + l)
                out[key] = out.get(key, 0) + a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, power):
        if power < 0:
            ((i, j), c), = self.terms.items()
            return Poly({(i * power, j * power): c ** power})
        result = Poly(1)
        for _ in range(power):
            result = result * self
        return result


def as_poly(a):
    return a if isinstance(a, Poly) else Poly(a)


def check(lhs, rhs, name):
    if isinstance(lhs, tuple):
        if len(lhs) != 4 or len(rhs) != 4:
            raise ValueError(name)
        for i in range(4):
            check(lhs[i], rhs[i], f"{name} entry {i}")
    else:
        diff = as_poly(lhs) - rhs
        if diff.terms:
            raise ArithmeticError(f"{name} has residual {diff.terms}")


def U(x):
    return 1, x, 0, 1


def L(x):
    return 1, 0, x, 1


def product(*factors):
    a, b, c, d = 1, 0, 0, 1
    for e, f, g, h in factors:
        a, b, c, d = a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h
    return a, b, c, d


X, Y = Poly({(1, 0): 1}), Poly({(0, 1): 1})


def squares():
    n, half = X, Fraction(1, 2)
    q = (n - 1)**2 * n**-2

    def A(exp):
        return L(exp * q)

    even = product(A(-n**2), U(1), A(-1), U(-n * half), A(2*n))
    check(even, U(n**-1 * half), "even square")
    j = (n + 1) * half
    odd = product(A(-n), U(n), A(j), U(1), A(-1), U(-n**2), A(j))
    check(odd, U(n**-1), "odd square")


def alternating():
    q = X
    pell = q**2 - 4*q + 2
    fib = q**2 - 3*q + 1
    # Columns are m, c_m/q, numerator and denominator of M_m.
    rows = [(2, q-2, 1, q-2),
            (4, (q-2)*pell, q-3, pell),
            (5, -(q**2 - 5*q + 5)*fib, q-2, fib)]
    for m, ratio, top, bottom in rows:
        a, b, c, d = product(*([L(-q), U(1)]*(m-1) + [L(-q)]))
        check(a, d, f"W{m} diagonal")
        check(a*d - b*c, 1, f"W{m} determinant")
        check(c, q*ratio, f"W{m} lower entry")
        check((1-a)*bottom, c*top, f"W{m} shift")
        check(b*bottom**2, c*top**2 - 2*top*bottom, f"W{m} upper entry")


def recurrences():
    def fib(u, v):
        return (u+v)**2 - 3*(u+v)*u + u**2

    def pell(h, p):
        return h**2 - 2*p**2

    check(fib(0, 1), 1, "Fibonacci initial value")
    check(fib(Y, X+Y), -fib(X, Y), "Fibonacci step")
    check(pell(1, 0), 1, "Pell initial value")
    check(pell(X+2*Y, X+Y), -pell(X, Y), "Pell step")
    q = 2 + Y*X**-1
    check((q**2 - 4*q + 2)*X**2, pell(Y, X), "Pell ratio")


def reciprocal():
    t, p = X, Y
    h = t - 2*p
    eps = h**2 - 2*p**2
    q = 2*p*t**-1
    factor = q**2 - 4*q + 2
    check(factor, 2*eps*t**-2, "reciprocal Pell factor")
    check(2*eps*(q-3), factor*t*(2*p-3*t), "twice the shift")
    check(q*(q-2)*factor, -8*eps*p*(h+p)*t**-4, "reciprocal c4")
    check(t**4-eps**2, 4*p*(2*h+3*p)*(h+p)**2, "divisibility factor")
    check(product(U(2*X), U(-X), L(Y), U(-X)),
          product(U(X), L(Y), U(-X)), "translated unipotent")
    v = t**4
    diag = product(L(v-1), U(1), L(v**-1-1), U(-v))
    check(diag, (v**-1, 0, 0, v), "diagonal factorization")
    check(product(diag, U(1), (v, 0, 0, v**-1)), U(v**-2), "translation")


if __name__ == "__main__":
    for test in (squares, alternating, recurrences, reciprocal):
        test()
        print(f"{test.__name__} OK")
