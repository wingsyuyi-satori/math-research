"""Verify the elementary powers and Bezout identities for the six certificates."""
from fractions import Fraction as F
import json
from math import gcd, lcm
from pathlib import Path
from six import PARAMS, continuant, product, require

ENTRIES = {
    (51, 13): (F(1,13**4), F(-267,13**15)),
    (67, 17): (F(1), F(-1712,17**15)),
    (74, 19): (F(1), F(1,19**13)),
    (75, 19): (F(1), F(1,19**17)),
    (83, 21): (F(3,7**9), F(-3158,3**18 * 7**14)),
    (87, 22): (F(11**8,2**4), F(-23,2**13 * 11**17)),
}


def coefficients(x, y, t):
    """Return integers i,j such that i*x + j*y = 1/t."""
    k = lcm(x.denominator, y.denominator, t)
    a, b = int(k*x), int(k*y)
    g = gcd(a, b)
    require((k//t) % g == 0, "unreachable power")
    m = abs(b//g)
    i = (k//t//g) * pow(a//g, -1, m) % m
    j = (k//t - a*i)//b
    require(i*x + j*y == F(1,t), "Bezout check failed")
    return i, j


def main():
    rows = json.loads(Path(__file__).with_name("six.json").read_text(encoding="utf-8"))
    require(tuple((row["s"], row["t"]) for row in rows) == PARAMS, "wrong parameters")
    for row in rows:
        s, t, w = row["s"], row["t"], row["zero"]
        q = F(s,t)
        u, e = ENTRIES[s,t]
        require(product(w, q) == (u, 0, q*e, 1/u), "wrong triangular matrix")
        require(continuant(w[1:-1], q) == e, "wrong inner continuant")
        x,y = (F(1), e) if u == 1 else (u**2, u**-2)
        i,j = coefficients(x,y,t)
        print(f"{s}/{t}: ({i})*({x}) + ({j})*({y}) = 1/{t}")


if __name__ == "__main__":
    main()
