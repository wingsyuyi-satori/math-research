"""Check the sharp-angle words in SL(2) exactly, for m=2,...,24.

Only integer polynomial arithmetic is used.  For s=2*cos(pi/m), U_j
denotes the Chebyshev polynomial of the second kind evaluated at s/2.
If m=2h, then U_h-U_{h-2}=2*cos(h*pi/m)=0.  If m=2h+1,
U_h-U_{h-1}=cos(m*pi/(2m))/cos(pi/(2m))=0.  We verify all entries
modulo the corresponding monic polynomial, without root approximation.
The lower bounds for the minima are arguments in the paper.
"""

from itertools import groupby, zip_longest


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


ZERO, ONE, X = (), (1,), (0, 1)
ID = ONE, ZERO, ZERO, ONE


def neg(p):
    return tuple(-a for a in p)


def add(p, q):
    return trim(a + b for a, b in zip_longest(p, q, fillvalue=0))


def mul(p, q):
    if not p or not q:
        return ()
    z = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                z[i+j] += a*b
    return trim(z)


def modulus(m, s):
    u = [ZERO, ONE]
    for _ in range(m // 2):
        u.append(add(mul(s, u[-1]), neg(u[-2])))
    p = add(u[-1], neg(u[-2 if m % 2 else -3]))
    if abs(p[-1]) != 1:
        raise AssertionError("expected unit leading coefficient")
    return p if p[-1] == 1 else neg(p)


def rem(p, f):
    while len(p) >= len(f):
        p = add(p, (0,)*(len(p)-len(f)) + tuple(-p[-1]*a for a in f))
    return p


def inverse(u):
    a, b, c, d = u
    if add(mul(a, d), neg(mul(b, c))) != ONE:
        raise AssertionError("non-unit determinant")
    return d, neg(b), neg(c), a


def value(word, A, B, f):
    lookup = dict(a=A, A=inverse(A), b=B, B=inverse(B))
    a, b, c, d = ID

    def dot(a, b, e, g):
        return rem(add(mul(a, e), mul(b, g)), f)

    for letter in word:
        e, h, g, j = lookup[letter]
        a, b, c, d = (dot(a, b, e, g), dot(a, b, h, j),
                      dot(c, d, e, g), dot(c, d, h, j))
    return a, b, c, d


def cyclic(word):
    z = []
    for a in word:
        if z and z[-1] == a.swapcase():
            z.pop()
        else:
            z.append(a)
    while len(z) > 1 and z[0] == z[-1].swapcase():
        z = z[1:-1]
    for i, a in enumerate(z):
        if a.lower() != z[i-1].lower():
            return "".join(z[i:] + z[:i])
    return "".join(z)


def check(m, imaginary):
    if imaginary:
        # Here the indeterminate X is q, hence X^2 = -s-2.
        s = (-2, 0, -1)
        A, B = (ONE, ZERO, X, ONE), (ONE, ONE, ZERO, ONE)
        block, shift = "abAB", "bABa"
        counts = (4*m, 4*m) if m % 2 else (8*m-4, 8*m-2)
    else:
        # Put X=s.  This pair is conjugate to the Yaari deformation
        # at lambda=1-s/2, using the diagonal matrix diag(1/2,1).
        s = X
        A, B = ((3, -1), ONE, (2, -1), ONE), (ONE, ZERO, (4,), ONE)
        block, shift = "aB", "Ba"
        counts = (2*m, 2*m) if m % 2 else (4*m-2, 4*m)
    f = modulus(m, s)
    p = block*m
    sign = ID if m % 2 else tuple(map(neg, ID))
    if value(p, A, B, f) != sign:
        raise AssertionError((m, imaginary, "wrong sign"))
    w = cyclic(p if m % 2 else p + shift*m)
    actual = len(list(groupby(w.lower()))), len(w)
    if actual != counts or value(w, A, B, f) != ID:
        raise AssertionError((m, imaginary, actual, counts))


if __name__ == "__main__":
    for m in range(2, 25):
        for imaginary in (False, True):
            check(m, imaginary)
    print("Both angle families passed for m=2,...,24: signs, SL words and lengths.")
