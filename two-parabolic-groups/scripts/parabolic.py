"""Exact freeness and projective closure tests with a rational parabolic generator.

Run without arguments for the regression tests, or pass eight entries of A,B
in row order. Prefix negative fractions by a standalone -- argument.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product


def mul(a, b):
    x, y, z, t = a
    u, v, w, r = b
    return x*u+y*w, x*v+y*r, z*u+t*w, z*v+t*r


def det(a):
    return a[0]*a[3]-a[1]*a[2]


def trace(a):
    return a[0]+a[3]


def scale(s, a):
    return tuple(s*x for x in a)


def inverse(a):
    return scale(Q(1)/det(a), (a[3], -a[1], -a[2], a[0]))


def upper(x):
    return 1, x, 0, 1


def lower(x):
    return 1, 0, x, 1


def classify(a, b):
    """Return a decision about marked freeness and its rational comparison data."""
    a, b = tuple(map(Q, a)), tuple(map(Q, b))
    if not det(a) or not det(b):
        raise ValueError("both matrices must be invertible")
    if trace(b)**2 != 4*det(b):
        raise ValueError("the second matrix must have a repeated eigenvalue")
    y = scale(2/trace(b), b)
    t = trace(a)
    d = trace(mul(a, y))-t
    h = abs(d)
    if not h:
        if y == upper(0):
            mode, topology = "scalar second generator", "untested (not parabolic)"
        else:
            # In rational affine coordinates, the first multiplier is +/-1
            # exactly when its trace vanishes or its two eigenvalues agree.
            mode = "common fixed point"
            finite_step = not t or t*t == 4*det(a)
            topology = "discrete" if finite_step else "nondiscrete affine"
        return False, dict(case=mode, step=d, projective=topology)
    r = t % h
    size = abs(det(a))
    v, w, delta = r*r/size, (h-r)**2/size, r*(h-r)/size

    def allowed(x):
        return x in (0, 1, 2, 3) or x >= 4

    if det(a) > 0:
        lhs = min(r, h-r)**2
        mode = "positive determinant"
        discrete = allowed(v) and allowed(w)
        ambient = "PSL(2,R)"
    else:
        lhs = r*(h-r)
        mode = "negative determinant"
        if not r:
            discrete = allowed(w)
        else:
            discrete = delta >= 4 or delta in (2, 3) or v == w == 1
        ambient = "PGL(2,R)"
    rhs = 4*size
    topology = "discrete" if discrete else f"dense in {ambient}"
    return lhs >= rhs, dict(case=mode, trace=t, step=d, residue=r, lhs=lhs,
                             rhs=rhs, v=v, w=w, delta=delta, projective=topology)


def selftest():
    # Rational two-shear and hyperbolic deformation specializations.
    if not __debug__:
        raise SystemExit("run without -O so all checks are enabled")
    for k, n in product(range(-25, 26), range(1, 8)):
        q = Q(k, n)
        assert classify(lower(q), upper(1))[0] == (abs(q) >= 4)
        assert classify(mul(upper(2), lower(q)), lower(2))[0] == (q % 2 == 0)
        if q:
            result = classify(lower(q), upper(1))[1]["projective"]
            assert (result == "discrete") == (q.denominator == 1 or abs(q) >= 4)
        result = classify(mul(upper(2), lower(q)), lower(2))[1]["projective"]
        assert (result == "discrete") == ((2*q).denominator == 1)
    # Both signs and both sides of tangency, including non-square determinants.
    data = [
        ((1, 1, 1, 0), upper(4), False),
        ((1, 1, 1, 0), upper(5), True),
        ((2, 1, 1, 0), upper(4), True),
        ((3, -2, 1, 0), upper(6), True),
        ((3, -2, 1, 0), upper(5), False),
        ((2, 2, 1, 0), upper(6), True),
        ((2, 2, 1, 0), upper(5), False),
        ((1, 0, 0, -1), upper(11), False),
        (upper(5), upper(1), False),
        (lower(8), upper(0), False),
    ]
    changes = [upper(0), (3, 2, 1, 1), (2, 1, -3, 4), (1, 0, 2, -1)]
    for a, b, expected in data:
        for g in changes:
            def transform(x):
                return mul(mul(g, x), inverse(g))
            for s, j in product([Q(-1, 7), Q(3, 2)], range(-3, 4)):
                x = mul(a, upper(j*b[1]))
                value, _ = classify(transform(scale(s, x)), transform(scale(-3, b)))
                assert value == expected
    # Closure test, with finite and infinite elliptics, a reflection,
    # both affine cases, and nonsquare determinants of both signs.
    for a, b, expected in [
        ((1, -1, 1, 0), upper(3), "discrete"),
        ((1, -1, 1, 0), upper(Q(5, 2)), "dense in PSL(2,R)"),
        ((2, -2, 1, 0), upper(4), "discrete"),
        ((3, -3, 1, 0), upper(3), "discrete"),
        ((1, 1, 1, 0), upper(2), "discrete"),
        ((2, 1, 1, 0), upper(Q(5, 2)), "dense in PGL(2,R)"),
        ((1, 1, 1, 0), upper(3), "discrete"),
        ((1, 1, 1, 0), upper(4), "discrete"),
        ((3, 2, 1, 0), upper(5), "discrete"),
        ((0, 3, 1, 0), upper(3), "discrete"),
        ((0, 3, 1, 0), upper(2), "dense in PGL(2,R)"),
        ((2, 0, 0, 1), upper(2), "nondiscrete affine"),
        ((-1, 1, 0, 1), upper(2), "discrete"),
    ]:
        for g in changes:
            x = mul(mul(g, a), inverse(g))
            y = mul(mul(g, b), inverse(g))
            for j in range(-3, 4):
                z = mul(mul(g, mul(a, upper(j*b[1]))), inverse(g))
                assert classify(scale(-2, z), scale(3, y))[1]["projective"] == expected
            assert classify(x, y)[1]["projective"] == expected
    for a, b in [(upper(1), (2, 0, 0, 1)), ((0, 0, 1, 1), lower(2))]:
        try:
            classify(a, b)
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    print("One-parabolic freeness and closure tests passed for both determinant signs.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("entries", nargs="*", type=Q, metavar="rational")
    args = parser.parse_args()
    if not args.entries:
        selftest()
    elif len(args.entries) != 8:
        parser.error("expected four row-major entries for each of A and B")
    else:
        try:
            free, detail = classify(args.entries[:4], args.entries[4:])
        except ValueError as exc:
            parser.error(str(exc))
        print("FREE PAIR" if free else "RELATION")
        for key, value in detail.items():
            print(key, "=", value)
