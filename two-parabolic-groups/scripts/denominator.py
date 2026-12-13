"""Certificates for the denominator and prime-avoidance theorems.

Python 3.10+, standard library. Polynomial coefficients are in ascending order.
    python denominator.py --example sqrt2
    python denominator.py --poly=-1,-1,1 --multiple 3 --json
    python denominator.py --example sqrt2 --avoid 2
    python denominator.py --example cubic --json | python denominator.py --verify -
    python denominator.py --selftest

The input is a nonconstant squarefree integer polynomial with nonzero constant
term. Irreducibility need not be trusted. Identities are checked modulo the
whole polynomial, hence at every root. The index bound uses its discriminant.
An L block with exponent e means L(e*alpha/k), a U block means U(e).
The checker verifies exact matrix and ring hypotheses. The final arithmetic
group assertions use the theorems cited in paper/arithmetic.tex.
Prime avoidance is intended for small examples. Orders and coefficient
denominators may grow very rapidly.
"""

import argparse
import json
import sys
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path


EXAMPLES = {
    "sqrt2": [-2, 0, 1], "i": [1, 0, 1],
    "cubic": [-2, 0, 0, 1], "golden": [-1, -1, 1],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


# Polynomials in increasing order, with () representing zero.
def poly(values):
    p = list(map(Q, values))
    while p and not p[-1]:
        p.pop()
    return tuple(p)


ONE, X = poly([1]), poly([0, 1])


def add(a, b):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] += x
    return poly(c)


def scale(a, c):
    return poly(x * c for x in a)


def mul(a, b):
    c = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x * y
    return poly(c)


def divide(a, b):
    q = [0] * (len(a) - len(b) + 1)
    while len(a) >= len(b):
        i = len(a) - len(b)
        q[i] = a[-1] / b[-1]
        a = add(a, (0,) * i + scale(b, -q[i]))
    return poly(q), a


def resultant(a, b):
    if not b:
        return Q(0)
    n, m = len(a)-1, len(b)-1
    if m == 0:
        return b[0] ** n
    _, r = divide(a, b)
    return (-1)**(n*m) * b[-1]**(n-len(r)+1) * resultant(b, r)


def model(coeffs):
    """For leading coefficient q > 0, beta=q*alpha satisfies monic g."""
    require(type(coeffs) is list and len(coeffs) >= 2 and
            all(type(v) is int for v in coeffs) and coeffs[0] and coeffs[-1],
            "expected integer coefficients with nonzero endpoints")
    f = poly(coeffs)
    f = scale(f, Q(1 if f[-1] > 0 else -1, gcd(*coeffs)))
    d, q = len(f)-1, int(f[-1])
    g = poly([f[i]*q**(d-i-1) for i in range(d)] + [1])
    deriv = poly(i*g[i] for i in range(1, d+1))
    disc = (-1)**(d*(d-1)//2) * resultant(g, deriv)
    require(disc and disc.denominator == 1, "polynomial must be squarefree")
    return f, q, g, int(disc)


def shear_factors(top, bottom):
    """Apply the ordinary Euclidean algorithm to bottom(u^2)/u, top(u^2)."""
    n = len(bottom)-1
    a = poly(v for x in top for v in (x, 0))
    c = poly(v for x in bottom[1:] for v in (0, x))
    factors = []
    for i in range(2*n-1):
        if not a or not c:
            return None
        if i % 2 == 0:
            quotient, c = divide(c, a)
        else:
            quotient, a = divide(a, c)
        if len(quotient) != 2 or quotient[0]:
            return None
        factors.append(quotient[1])
    return factors if a == ONE and not c else None


def generic_factors(f):
    n = len(f)-1
    bottom = add(ONE, scale(f, -1/f[0]))
    # The product of the leading Hankel determinants has degree at most
    # 1+...+(2n-1). A larger grid contains a point of nonvanishing.
    bound = n*(2*n-1) + 1
    for tail in product(range(1, bound+1), repeat=n-1):
        factors = shear_factors(poly([1, *tail]), bottom)
        if factors:
            return factors
    raise ArithmeticError("no regular Euclidean expansion found")


def scaled_word(factors, lower, upper):
    word = []
    for i, a in enumerate(factors):
        e = a * (upper if i % 2 else lower)
        require(e.denominator == 1, "nonintegral exponent")
        word.append(["U" if i % 2 else "L", int(e)])
    return word


def full_certificate(coeffs, multiple):
    f, q, _, disc = model(coeffs)
    factors = generic_factors(f)
    D = lcm(*(a.denominator for a in factors[::2]))
    T = lcm(6*D, q, abs(disc), *(a.denominator for a in factors[1::2]))
    t = T * multiple
    return dict(mode="full", f=coeffs, disc=disc, M=D*T, k=D*t, t=t,
                words=[scaled_word(factors, D, t)])


def prime_divisors(value):
    x, p, primes = abs(value), 2, set()
    while p*p <= x:
        if x % p == 0:
            primes.add(p)
            while x % p == 0:
                x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        primes.add(x)
    return primes


def avoid_certificate(coeffs, multiple, primes, max_degree):
    _, q, g, disc = model(coeffs)
    d = len(g)-1
    require(all(p >= 2 and prime_divisors(p) == {p} for p in primes),
            "expected primes for --avoid")
    Q0 = prod({2, *primes} | prime_divisors(int(g[0])))
    # It suffices that X*g divides C_N modulo Q0. A common matrix order
    # is one way to guarantee this, but a smaller N can suffice as well.
    old_c, c, old_a, a = (), X, ONE, ONE
    for n in range(1, max_degree+1):
        if n > d+1:
            quotient, rem = divide(c, g)
            if not any(x % Q0 for x in (*rem, quotient[0])):
                break
        factor = poly([2, -1])
        old_c, c = c, add(mul(factor, c), scale(old_c, -1))
        old_a, a = a, add(mul(factor, a), scale(old_a, -1))
    else:
        raise ValueError("avoidance example exceeds --max-degree")
    # Centering the residues and perturbing the last d coefficients keeps
    # the examples small. The consecutive powers beta^(n-d),...,beta^(n-1)
    # form a basis since beta is nonzero.
    def center(x):
        return (x + Q0//2) % Q0 - Q0//2

    h = poly([-Q0, *(center(x) for x in quotient[1:-1]), quotient[-1]])
    s = int(g[0])*Q0
    bottom = add(mul(g, h), poly([s]))
    a = poly([1, *(center(x) for x in a[1:])])
    tops = [a] + [add(a, poly([0]*j + [Q0])) for j in range(n-d, n)]
    rows = [shear_factors(top, bottom) for top in tops]
    require(all(rows), "unexpected degree drop in avoidance construction")
    D = lcm(*(x.denominator for row in rows for x in row[::2]))
    B = lcm(D, *(x.denominator for row in rows for x in row[1::2]))
    require(gcd(B, s) == 1, "unexpected bad denominator")
    t = B * pow(B, -1, s*s)
    if t == 1:
        t += B*s*s
    words = [scaled_word(row, D*q*multiple, t) for row in rows]
    scalar = 2*(1-Q(1, t*t))*Q(t, s)
    direct = [scale(divide(top, g)[1], scalar) for top in tops]
    H = common_level(g, disc, direct)
    return dict(mode="avoid", f=coeffs, disc=disc, M=D*t, k=D*t*multiple, H=H,
                t=t, s=s, N=n, avoid=sorted(primes), words=words)


# Independent replay in the quotient Q[X]/(f). A matrix is (a,b,c,d).
I = (ONE, (), (), ONE)
W = ((), ONE, scale(ONE, -1), ())


def U(a):
    return ONE, a, (), ONE


def inverse(g):
    a, b, c, d = g
    return d, scale(b, -1), scale(c, -1), a


def reflect(g):
    a, b, c, d = g
    return a, scale(b, -1), scale(c, -1), d


class Replay:
    def __init__(self, f):
        self.f = f

    def times(self, g, *rest):
        for h in rest:
            g = tuple(divide(add(mul(g[i], h[j]), mul(g[i+1], h[j+2])),
                             self.f)[1] for i in (0, 2) for j in (0, 1))
        return g

    def unipotent_power(self, g, n):
        delta = tuple(add(x, scale(y, -1)) for x, y in zip(g, I))
        require(self.times(delta, delta) == ((),)*4, "expected square-zero part")
        return tuple(add(y, scale(x, n)) for x, y in zip(delta, I))

    def read_word(self, word, k):
        g = I
        for side, exponent in word:
            require(side in ("L", "U") and type(exponent) is int,
                    "expected L/U and an integer exponent")
            h = U(poly([exponent])) if side == "U" else (
                ONE, (), scale(X, Q(exponent, k)), ONE)
            g = self.times(g, h)
        require(self.times(g, inverse(g)) == I, "word determinant")
        return g

    def full(self, word, k, t):
        g = self.read_word(word, k)
        require(g[2] == poly([Q(1, t)]), "lower left entry differs from 1/t")
        x = scale(g[0], t)
        C = self.times(g, U(ONE), inverse(g))

        def shifted_w(v):
            u = U(poly([v]))
            return self.times(u, self.unipotent_power(C, t*t//v), u)

        Wx = shifted_w(1)
        h2 = self.times(shifted_w(2), inverse(Wx))
        ht = self.times(shifted_w(t), inverse(Wx))
        shift = self.times(h2, inverse(reflect(h2)))
        require(shift == U(scale(x, -6)), "reflection identity")
        ux = self.unipotent_power(self.times(inverse(ht), shift, ht), -t*t//6)
        require(ux == U(x), "recovery of U(x)")
        require(self.times(inverse(ux), Wx, ux) == W, "Weyl element")

    def avoid(self, word, k, t, s):
        g = self.read_word(word, k)
        require(g[2] == poly([Q(s, t)]), "lower left entry differs from s/t")
        C = self.times(g, U(ONE), inverse(g))
        e = (t-1)//(s*s)
        h = self.times(self.unipotent_power(C, -e*t*t), U(ONE),
                       self.unipotent_power(C, e*t), U(poly([-t])))
        require(h[0] == poly([Q(1, t)]) and h[2] == () and
                h[3] == poly([t]), "upper triangular lift")
        shift = self.times(h, inverse(reflect(h)))
        y = scale(g[0], 2*(1-Q(1, t*t))*Q(t, s))
        require(shift == U(y), "translation parameter")
        return y


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v and len(v) in pivots:
            v = add(v, scale(pivots[len(v)], -v[-1]))
        if v:
            pivots[len(v)] = scale(v, 1/v[-1])
    return len(pivots)


def common_level(g, disc, translations):
    """Vectors use the beta power basis. Return a uniform congruence level.

    Choose d independent translations, allowing the original U(1). If P
    has these rows and D clears P^(-1), integer row combinations contain
    D times every coordinate. This remains valid after evaluation at any
    root of a reducible squarefree g. D need not be optimal.
    """
    d = len(g)-1
    basis = []
    for row in (ONE, *translations):
        if rank([*basis, row]) > len(basis):
            basis.append(row)
        if len(basis) == d:
            break
    require(len(basis) == d and all(len(row) <= d for row in basis),
            "power-basis rank failure")
    aug = [list(row) + [Q(0)]*(d-len(row)) +
           [Q(int(i == j)) for j in range(d)] for i, row in enumerate(basis)]
    for i in range(d):
        pivot = next(j for j in range(i, d) if aug[j][i])
        aug[i], aug[pivot] = aug[pivot], aug[i]
        aug[i] = [x/aug[i][i] for x in aug[i]]
        for j in range(d):
            if j != i:
                aug[j] = [y-aug[j][i]*x for x, y in zip(aug[i], aug[j])]
    D = lcm(*(v.denominator for row in aug for v in row[d:]))
    # Check D * P^(-1) * P = D * I over the integers and rationals.
    for i in range(d):
        vec = ()
        for row, scalar in zip(basis, aug[i][d:]):
            power = D*scalar
            require(power.denominator == 1, "incomplete clearing")
            vec = add(vec, scale(row, int(power)))
        require(vec == poly([0]*i + [D]), "power-basis combination")
    return (D*int(g[0])*disc)**2


def verify(cert):
    """Replay the provided blocks directly, without rerunning the search."""
    f, q, g, disc = model(cert["f"])
    require(cert["disc"] == disc, "discriminant mismatch")
    M, k, t, words = (cert[x] for x in ("M", "k", "t", "words"))
    require(all(type(x) is int and x > 0 for x in (M, k, t))
            and k % M == 0 and t > 1, "invalid integer parameters")
    run = Replay(f)
    if cert["mode"] == "full":
        # Every root beta of g is integral. Its minimal polynomial has
        # discriminant dividing disc(g), a multiple of [O_K:Z[beta]]^2.
        # Inverting disc(g) and q therefore recovers the localized integers.
        mult = k//M
        require(len(words) == 1 and t % mult == 0 and k % t == 0,
                "incompatible base denominator")
        D, T = k//t, t//mult
        require(T % lcm(6*D, q, abs(disc)) == 0, "missing ring denominators")
        require(all(side != "U" or e % mult == 0 for side, e in words[0]),
                "word cannot be scaled back to the base multiple")
        run.full(words[0], k, t)
        if mult > 1:
            base = [[side, e//mult if side == "U" else e]
                    for side, e in words[0]]
            run.full(base, M, T)
        return "1/t, U(x), W and localized integer ring verified"

    require(cert["mode"] == "avoid", "unknown certificate mode")
    s = cert["s"]
    require(type(s) is int and s != 0 and (t-1) % (s*s) == 0,
            "missing congruence for the diagonal")
    require(M % t == 0 and t % (M//t) == 0 and gcd(t, int(g[0])) == 1,
            "denominator primes do not match")
    require(all(type(p) is int and p > 1 and gcd(M, p) == 1
                for p in cert["avoid"]), "forbidden factor of M")
    # The same blocks must come from U(1),L(beta/M) with beta=q*alpha.
    require(all(side != "L" or e % (q*(k//M)) == 0
                for row in words for side, e in row), "missing lower power")
    require(len(words) == len(f) and type(cert["N"]) is int and
            all(len(w) == 2*cert["N"]-1 for w in words), "wrong word count or degree")
    translations = [run.avoid(row, k, t, s) for row in words]
    require(rank(translations) == len(f)-1, "translations do not span")
    # Replay was performed in the alpha basis. Convert to beta=q*alpha.
    rows = [poly(v/q**j for j, v in enumerate(row)) for row in translations]
    H = common_level(g, disc, rows)
    require(type(cert["H"]) is int and cert["H"] == H, "level mismatch")
    return ("s/t, diagonal lifts, translation rank and prime avoidance verified. "
            f"Uniform level H = {H}. Index bound H^{3*(len(g)-1)}.")


def selftest():
    cases = {**EXAMPLES, "nonmonic": [-3, 0, 2], "negative": [2, 0, -1],
             "squarefree product": [-1, 0, 1], "linear": [-5, 1]}
    for name, f in cases.items():
        for multiple in (1, 3):
            cert = full_certificate(f, multiple)
            verify(json.loads(json.dumps(cert)))
        print(f"PASS {name}: M={cert['M']}")
    for example in ("sqrt2", "i"):
        cert = avoid_certificate(EXAMPLES[example], 1, {2}, 12)
        verify(cert)
        print(f"PASS avoid {example}: M={cert['M']}, N={cert['N']}")
    for name, f in [("nonmonic", [-1, 0, 2]),
                    ("squarefree product", [-1, 0, 1])]:
        cert = avoid_certificate(f, 3, {2}, 12)
        verify(json.loads(json.dumps(cert)))
        print(f"PASS avoid {name}: M={cert['M']}, H={cert['H']}")
    bad = avoid_certificate(EXAMPLES["sqrt2"], 1, {2}, 12)
    require(bad["H"] == 21233664, "unexpected sqrt2 level")
    bad["H"] += 1
    try:
        verify(bad)
    except ValueError:
        pass
    else:
        raise ArithmeticError("wrong level accepted")
    for mutation in ("block", "ring", "repeated root"):
        bad = full_certificate(EXAMPLES["sqrt2"], 1)
        if mutation == "block":
            bad["words"][0][0][1] += 1
        elif mutation == "ring":
            bad["t"] = 1
        else:
            bad["f"] = [1, -2, 1]
        try:
            verify(bad)
        except ValueError:
            continue
        raise ArithmeticError("invalid certificate accepted")
    print("PASS invalid certificates rejected")


def integer_list(s):
    return [int(x) for x in s.split(",")]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--poly", type=integer_list, help="constant term first, e.g. --poly=-2,0,1")
    mode.add_argument("--example", choices=EXAMPLES)
    mode.add_argument("--verify", metavar="FILE", help="check a JSON certificate, or - for stdin")
    mode.add_argument("--selftest", action="store_true")
    parser.add_argument("--multiple", type=int, default=1, help="k/M, or k/b for --avoid")
    parser.add_argument("--avoid", type=integer_list, metavar="P,Q", help="finite-index variant")
    parser.add_argument("--max-degree", type=int, default=32, help="search limit for --avoid")
    parser.add_argument("--json", action="store_true", help="emit a replayable certificate")
    args = parser.parse_args()
    if args.selftest:
        selftest()
        return
    if args.verify is not None:
        raw = sys.stdin.read() if args.verify == "-" else Path(args.verify).read_text(encoding="utf-8-sig")
        cert = json.loads(raw)
    else:
        require(args.multiple > 0, "positive multiple required")
        f = args.poly if args.poly is not None else EXAMPLES[args.example]
        if args.avoid is None:
            cert = full_certificate(f, args.multiple)
        else:
            cert = avoid_certificate(f, args.multiple, set(args.avoid), args.max_degree)
    status = verify(cert)
    if args.json:
        print(json.dumps(cert, indent=2))
    else:
        for key, value in cert.items():
            if key != "words":
                print(f"{key} = {value}")
        for j, row in enumerate(cert["words"]):
            print(f"word {j} = " + " ".join(f"{s}({e})" for s, e in row))
        print("PASS", status)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, ArithmeticError, OSError) as exc:
        sys.exit(f"ERROR: {exc}")
