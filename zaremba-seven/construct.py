"""Return a distinct numerator for a specified exponent and zero-based index.

Examples: python construct.py 47 0
          python construct.py 146 7
There are 4*2**j indices, where j is the 2-adic valuation of n.
The file witnesses.json is the only data dependency. No search is performed.
"""
import argparse
import json
from pathlib import Path

ROWS = {row["odd_or_two"]: row for row in
        json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
        if not row.get("example")}

def parameters(n):
    if n <= 0:
        raise ValueError("the exponent must be positive")
    scale = n & (-n)
    c, j = n // scale, scale.bit_length() - 1
    if c != 1 and c not in ROWS:
        raise ValueError("the odd part of the exponent is not in the certificate table")
    return c, j, 3 if c == 1 else ROWS[c]["K"]

def numerator(n, rank=0):
    """Return (numerator, denominator, quotient bound) at the given rank."""
    c, j, K = parameters(n)
    if not 0 <= rank < (4 << j):
        raise ValueError("rank must be in [0, 4*2**j)")
    if n == 1:
        return [2, 3, 4, 5][rank], 7, K
    if n == 2:
        return [13, 15, 18, 19, 30, 31, 34, 36][rank], 49, K

    index, complement = divmod(rank, 2)
    if c == 1:
        starts = [863, 881, 883, 909, 927, 930, 932, 992]
        q, depth = 7**4, j-2
    else:
        row = ROWS[c]
        # h is the denominator immediately before q, hence the reversed numerator.
        h, q = 0, 1
        for d in row["digits"]:
            h, q = q, int(d)*q + h
        starts = [h, int(row["p"])]
        depth = j
    p = starts[index >> depth]
    for bit in reversed(range(depth)):
        sign = 1 if (index >> bit) & 1 else -1
        p, q = p*q + sign, q*q
    return q-p if complement else p, q, K

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("rank", type=int, nargs="?", default=0)
    args = parser.parse_args()
    try:
        p, q, K = numerator(args.n, args.rank)
    except ValueError as exc:
        parser.error(str(exc))
    print("n", args.n, "rank", args.rank, "K", K)
    try:
        print("p", str(p))
        print("q", str(q))
    except ValueError:
        # Respect the Python interpreter's default decimal-string size limit.
        print("p hexadecimal", hex(p))
        print("q hexadecimal", hex(q))

if __name__ == "__main__":
    main()
