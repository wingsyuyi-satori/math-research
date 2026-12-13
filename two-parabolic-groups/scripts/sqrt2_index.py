"""Exact local checks for every denominator of sqrt(2), using Python 3.10+.

A matrix is eight integers, with successive pairs the coefficients
of 1 and sqrt(2) in each entry in row order. Upper- and lowercase
letters in a word stand for a generator and its inverse. The script
uses the arithmetic lemmas of the paper to interpret finite images.
"""

I = (1, 0, 0, 0, 0, 0, 1, 0)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def times(a, b):
    def dot(i, j):
        return (
            a[i]*b[j] + 2*a[i+1]*b[j+1] + a[i+2]*b[j+4] + 2*a[i+3]*b[j+5],
            a[i]*b[j+1] + a[i+1]*b[j] + a[i+2]*b[j+5] + a[i+3]*b[j+4],
        )
    return sum((dot(i, j) for i in (0, 4) for j in (0, 2)), ())


def inverse(g):
    return g[6:] + tuple(-x for x in g[2:6]) + g[:2]


def reduce(g, modulus):
    return tuple(x % modulus for x in g)


U = (1, 0, 1, 0, 0, 0, 1, 0)
L = (1, 0, 0, 0, 0, 1, 1, 0)


def word(s):
    g = I
    table = {"U": U, "L": L, "u": inverse(U), "l": inverse(L)}
    for letter in s:
        g = times(g, table[letter])
    require(times(g, inverse(g)) == I, "determinant")
    return g


def finite_image(modulus):
    seen = {I}
    counts = [1]
    while True:
        old = seen
        seen = seen | {reduce(times(x, t), modulus) for x in old for t in (U, L)}
        counts.append(len(seen))
        if seen == old:
            break
    return counts


def vector(g, p, j):
    m = p**j
    require(reduce(g, m) == I, "matrix does not lie in the expected layer")
    delta = tuple(((a-b)//m) % p for a, b in zip(g, I))
    require((delta[0]+delta[6]) % p == (delta[1]+delta[7]) % p == 0,
            "linearized trace")
    return delta[:6]


def layer_rank(p, j):
    """Schreier generators for the kernel of the image modulo p^j.

    Until the rank is full, enumerate representatives modulo p^j and
    store lifts modulo p^(j+1). Reaching full rank proves the lower
    bound immediately. A smaller rank requires exhausting the edges.
    """
    m = p**j
    lifts = {I: I}
    pending = [I]
    pivots = {}
    for current in pending:
        for t in U, L:
            h = reduce(times(lifts[current], t), p*m)
            base = reduce(h, m)
            if base not in lifts:
                lifts[base] = h
                pending.append(base)
                continue
            v = vector(times(h, inverse(lifts[base])), p, j)
            for i in range(6):
                if not v[i]:
                    continue
                if i not in pivots:
                    pivots[i] = tuple(x*pow(v[i], -1, p) % p for x in v)
                    break
                v = tuple((a-v[i]*b) % p for a, b in zip(v, pivots[i]))
            if len(pivots) == 6:
                return 6
    return len(pivots)


def main():
    g = times(inverse(word("LUL")), word("lUl"))
    require(g == (-3, 2, 0, 2, 0, 0, -3, -2), "upper triangular product")
    require(times(times(g, U), inverse(g)) == (1, 0, 17, -12, 0, 0, 1, 0),
            "translation")
    require(reduce(word("UL"*4), 4) == reduce(tuple(-x for x in I), 4),
            "fourth power")
    require(word("UL"*4)[4:6] == (24, 16), "lower left entry")
    require(vector(word("LULUUluluu"), 2, 2) == (1, 0, 1, 1, 0, 0), "mod 8")
    require(vector(word("LUUUULuulluu"), 2, 3) == (0, 0, 0, 1, 1, 0), "mod 16")
    indices = {}
    for p, order, ambient, ranks in [(2, 8, 48, [5, 5, 6]), (3, 120, 720, [6])]:
        counts = finite_image(p)
        require(counts[-1] == order, "finite image order")
        actual = [layer_rank(p, j+1) for j in range(len(ranks))]
        require(actual == ranks, "layer dimensions")
        indices[p] = (ambient//order)*p**sum(6-r for r in actual)
        print(f"p={p} image sizes {counts}, ranks {actual}, index {indices[p]}")
    require(indices == {2: 24, 3: 6}, "local indices")
    print("PASS for local data at 2 and 3")


if __name__ == "__main__":
    main()
