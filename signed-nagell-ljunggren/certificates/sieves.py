"""Finite obstructions in length five. No input files or dependencies."""
from math import gcd, isqrt, prod
from itertools import product

MODULI = (150,161,41,209,211,31,241,61,197)
AUX = {
    0: (11,31,41,61,71,101,151,181,191,241,251,271,281,401,421,431,661,751,811),
    -1: (11,31,41,61,71,101,131,151,191,241,251,271,311,401,431,491,601,701,761),
}

def check(b,msg="failed certificate"):
    if not b:
        raise ArithmeticError(str(msg))

def R(x):
    return x**4 + x**3 + x*x + x + 1

def large_exponents():
    # No primality, parity or base congruence restrictions on y, q.
    bound=2**84
    candidates=[]
    for q in range(7,84):
        y=2
        while (v:=y**q)<bound:
            candidates.append((y,q,v))
            y+=1
    print("Initial candidates y >= 2, q >= 7, y^q < 2^84:",len(candidates))
    check(len(candidates)==7350)
    for m,expected in zip(MODULI,(830,372,182,99,49,24,10,4,0),strict=True):
        possible={R(x)%m for x in range(m)}
        candidates=[t for t in candidates if t[2]%m in possible]
        check(len(candidates)==expected,(m,len(candidates),expected))
        print(f"  modulo {m:3d}   remaining {len(candidates):4d}")
    check(not candidates,candidates[:10])

def mul(a,b):
    # Modulo 5 and the fifth cyclotomic polynomial, in the power basis.
    c=[0]*5
    for i,j in product(range(4),repeat=2):
        c[(i+j)%5]+=a[i]*b[j]
    return tuple((x-c[4])%5 for x in c[:4])

def units():
    z=(0,1,0,0)
    phi=(0,0,4,4)
    v=(1,0,0,0)
    hit=set()
    for i in range(5):
        for j in range(5):
            for a,c in product(range(5),range(1,5)):
                if mul((c,0,0,0),v)==(a,4,0,0):
                    hit.add((a,i,j,c))
            v=mul(v,phi)
        # phi^5 is scalar but need not be 1. Reset to z^(i+1).
        v=(1,0,0,0)
        for _ in range(i+1):
            v=mul(v,z)
    check(hit=={(0,1,0,4),(4,3,1,1)},hit)
    print("Solutions (x mod 5, i, j, scalar) in the unit test:",sorted(hit))

def diagonal():
    for a,mods in AUX.items():
        M=1
        for l in mods:
            check(l>1 and gcd(l,M)==1 and all(l%d for d in range(2,isqrt(l)+1)),l)
            roots=[r for r in range(l) if R(r)%l==0]
            check(len(roots)==4,(l,roots))
            fifth={pow(z,5,l) for z in range(l)}
            allowed=set(range(l))
            for r in roots:
                allowed &= {(r+(a-r)*t)%l for t in fifth}
            check(allowed=={a%l},(a,l,roots,sorted(allowed)))
            M*=l
        print(f"  a = {a:2d}, {len(mods)} primes, product {M}")
        check(M>2**141)
    print("Each product exceeds 2^141.")

if __name__=="__main__":
    large_exponents()
    units()
    diagonal()
    print("All finite checks passed.")
