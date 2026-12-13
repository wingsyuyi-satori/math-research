"""Symbolic checks for parametric.tex, using only the Python standard library.

The identities hold in a polynomial ring.  All denominators are cleared
before comparison.  The small integer test at the end exercises the parity
branches independently.  No finite search is used to prove an identity.
"""

from fractions import Fraction
from math import gcd


class P:
    """Sparse polynomial over the integers. A sorted string denotes a monomial."""

    def __init__(self, value):
        if isinstance(value, str):
            value = {value: 1}
        if isinstance(value, int):
            value = {"": value}
        self.terms = {k: v for k, v in value.items() if v}

    def __add__(self, other):
        out = self.terms.copy()
        for m, c in poly(other).terms.items():
            out[m] = out.get(m, 0) + c
        return P(out)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        rhs = poly(other)
        for m, c in self.terms.items():
            for n, d in rhs.terms.items():
                key = "".join(sorted(m + n))
                out[key] = out.get(key, 0) + c*d
        return P(out)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        if exponent < 0:
            raise ValueError("clear the denominator first")
        result = P(1)
        for _ in range(exponent):
            result = result * self
        return result


def poly(value):
    return value if isinstance(value, P) else P(value)


def check(lhs, rhs, name):
    if isinstance(lhs, tuple):
        if len(lhs) != 4 or len(rhs) != 4:
            raise ValueError(name)
        for i in range(4):
            check(lhs[i], rhs[i], f"{name} entry {i}")
    else:
        residual = poly(lhs) - rhs
        if residual.terms:
            raise ArithmeticError(f"{name}: {residual.terms}")


def product(*matrices):
    a, b, c, d = 1, 0, 0, 1
    for e, f, g, h in matrices:
        a, b, c, d = a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h
    return a, b, c, d


def U(z, scale=1):
    return scale, z, 0, scale


def L(z, scale=1):
    return scale, 0, z, scale


def columns():
    a, c, d, j, k = map(P, "acdjk")
    f = a+c-d
    # All allowed parameters arise with rational k=b/(df).
    b, e = d*f*k, a*c*k
    check(a+c, d+f, "sum")
    check(a*b*c, d*e*f, "product")
    den = a*b*c*d*j
    num = b*c*(a-d) - j*d*(a+c)
    y = den*(a+c)+a*b*c*num
    check(j*y, den*(e*f-b*c), "first column")
    check((d*e-a*b)*den*c*f, -j*a*d*y, "translation")
    # Each of the following matrices is scaled by den^2.
    h = product(U(j), L(a*num, den), U(b), L(c*num, den))
    g = product(L(d*num, den), U(e), L(f*num, den))
    check(product(h, U(-j*a*d, c*f)), product(g, U(0, c*f)), "word")
    # Cancel the auxiliary k from the general difference q-q_0.
    check((num*a*d*j-den*(a-d))*a*d*c*f*k,
          -(a+c)*den*a*d*j, "one-step limit")


def palindrome():
    q, r, s = map(P, "qrs")
    g = product(L(-q), U(r), L(-q))
    w = product(g, U(s), g)
    form = 2-2*(r+s)*q+r*s*q**2
    lower = q*(r*q-2)*form
    minus_shift = 2*r+s-r*s*q
    check(product(w, U(0, form**2)),
          product(U(minus_shift, form), L(lower), U(minus_shift, form)),
          "palindrome with denominator cleared")
    check(product(U(-minus_shift, form), U(2*minus_shift, form),
                  U(-minus_shift, form)), U(0, form**3), "undo translation")
    v = P("v")
    check(product(L(v-1), U(1), L(1-v, v), U(-v)),
          (1, 0, 0, v**2), "diagonal")


def pell():
    t, u, r, s, w, x = map(P, "turswx")

    def form(z, y):
        return 2*y**2-2*(r+s)*y*z+r*s*z**2

    check((r*s*x-(r+s)*t)**2,
          (r**2+s**2)*t**2+r*s*form(x, t), "completed square")
    eps = t**2-2*(r+s)*t*u+2*r*s*u**2
    check(form(2*u, t), 2*eps, "half shift")
    check((2*u)*(2*r*u-2*t)*form(2*u, t), 8*eps*u*(r*u-t), "lower entry")
    check(t**4-eps**2, 4*u*(r*u-t)*((r+s)*t-r*s*u)*(s*u-t),
          "divisibility identity")
    for sign in (-1, 1):
        check(form(2*u, (r+s)*u+sign*w), 2*(w**2-(r**2+s**2)*u**2),
              "Pell substitution")


def buyalos():
    q, x, t, k, y = map(P, "qxtky")
    # With y=k^(2l+2), the second geometric sum after multiplication
    # by k^(s-2)(k+1) is (k-1)(k+1)(y-1)/((k^2-1)y).
    check((k-1)*(k+1)*(y-1), (k**2-1)*(y-1), "geometric sum")
    J = 1+2*q-q**2
    word = product(L(-q), U(-1), L(q), U(-1), L(q))
    check(word[0], 1-3*q+q**2, "Pell top")
    check(word[2], q*J, "Pell lower")
    check(word[3], 1+q-q**2, "Pell bottom")
    check(product(U(3-q, J), word, U(q-1, J)),
          L(q*J**3, J**2), "Pell unipotent")

    def norm(u, v):
        return v**2+2*u*v-u**2

    check(norm(2*x+t, x), -norm(x, t), "Pell and half-companion step")
    check(norm(1, 0), -1, "Pell initial")
    check(norm(1, 1), 2, "half-companion initial")


def parity_examples():
    seen = set()
    for r in range(1, 8):
        for s in range(1, 8):
            if r % 2 == 0 and s % 2:
                continue
            for t in range(2, 15):
                for x in range(1, 4*t):
                    E = 2*t*t-2*(r+s)*t*x+r*s*x*x
                    if abs(E) not in (1, 2):
                        continue
                    q = Fraction(x, t)
                    ratio = Fraction(E*(r*x-2*t), t**3)
                    shift = Fraction(-t*((2*r+s)*t-r*s*x), E)
                    if gcd(x, t) != 1 or ratio.denominator == 1:
                        raise ArithmeticError("reduction or nonintegrality")
                    g = product(L(-q), U(r), L(-q))
                    w = product(g, U(s), g)
                    if w != product(U(-shift), L(q*ratio), U(-shift)):
                        raise ArithmeticError("specialized palindrome")
                    seen.add((E, shift.denominator))
                    if shift.denominator != 1:
                        v = t**4
                        if (shift.denominator != 2 or (r*s*t) % 2 != 1
                                or ((v-1)/(q*ratio)).denominator != 1
                                or ((Fraction(1, v)-1)/(q*ratio)).denominator != 1):
                            raise ArithmeticError("half shift")
    if not {(-2, 2), (2, 2), (1, 1), (-1, 1), (2, 1), (-2, 1)} <= seen:
        raise ArithmeticError(f"incomplete sign checks: {seen}")


if __name__ == "__main__":
    for routine in (columns, palindrome, pell, parity_examples, buyalos):
        routine()
        print(f"{routine.__name__} OK")
