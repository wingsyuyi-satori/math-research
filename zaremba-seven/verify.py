"""Check literal continued fractions by ordinary Euclidean division.

Uses Python 3.10+, witnesses.json, and construct.py. No search is required.
Seven.Family.iterate handles arbitrary j, independently of these samples.
"""
import json
import math
from pathlib import Path

def require(ok, label):
    if not ok:
        raise ValueError(label)

def quotients(p,q):
    require(0 < p < q and math.gcd(p,q)==1, (p,q))
    w=[]
    while p:
        a,r=divmod(q,p)
        w.append(a)
        q,p=p,r
    require(q==1 and w[-1]>=2,"canonical tail")
    return w

def fraction(w):
    # Evaluate [0; w[0],...,w[-1]] from right to left.
    a,b=0,1
    for d in w[::-1]:
        a,b=b,d*b+a
    return a,b

def fold(w):
    d=w[-1]
    return w[:-1]+[d+1,d-1]+w[:-1][::-1]

def check_witness(r):
    n,p,K=int(r["odd_or_two"]),int(r["p"]),int(r["K"])
    q=7**n
    w=quotients(p,q)
    require(w==list(map(int,r["digits"])),("quotients",n))
    require(fraction(w)==(p,q),("reverse evaluation",n))
    require(len(w)>=2 and max(w)<=K and 1<w[0]<K and 1<w[-1]<K,("endpoints",n))
    k,s,t=(int(r[f]) for f in ("source_exponent","seed_numerator","twist"))
    if t:
        u=quotients(s,7**k)
        require(2*k<n and t%7 and 0<t<7**(n-2*k),("twist",n))
        require(p==s*7**(n-k)+(-1)**len(u)*t,("origin",n))
        require(w[:len(u)]==u,("prefix",n))
        prev=1 if len(u)==1 else fraction(u[:-1])[1]
        A=7**(n-k)-prev*t
        B=(7**k)*t
        require((B,A)==fraction(w[len(u):]), ("tail",n))
    else:
        require((n,p)==(k,s),"direct entry")
    reverse_p,reverse_q=fraction(w[::-1])
    require(reverse_q==q and reverse_p!=p, ("distinct reversal",n))
    require(quotients(reverse_p,q)==w[::-1],("reverse digits",n))
    for j in (1,2,3):
        w=fold(w)
        a,b=fraction(w)
        require(b==7**(n*2**j) and w==quotients(a,b),("fold",n,j))
        require(1<w[0]<K and 1<w[-1]<K and max(w)<=K, ("fold ends",n,j))
    return n,K

def main():
    rows=json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
    require(quotients(2,7)==[3,2],"exponent 1")
    table={}
    samples=0
    for r in rows:
        n,K=check_witness(r)
        if r.get("example"):
            require(n==47 and r["p"]=="1648575596350208335034150743036771087395","47 example")
            print("47 sample",r["p"],"digits",len(r["digits"]),"ends",r["digits"][0],r["digits"][-1])
            samples+=1
            continue
        require(n not in table and (n==2 or (n>=3 and n%2==1)),"unique seed")
        table[n]=K
    require(samples==1 and table.get(2)==3,"ledger")
    for K in [3,4,5]:
        T=max(n for n,k in table.items() if k<=K)
        require(all(table.get(i,999)<=K for i in range(3,T+1,2)),("missing seed",K))
        print(f"K={K}   odd part <= {T}   consecutive exponents 1..{T+1}")
    print(len(table),"seed rows plus",samples,"separate example")
    print("All entries passed Euclidean, reverse, and three-fold checks.")

    from construct import numerator
    count=0
    for c in range(1,74,2):
        K=3 if c<=39 else 4 if c<=53 else 5
        for j in range(4):
            n=c*2**j
            seen=set()
            for rank in range(4*2**j):
                p,q,k=numerator(n,rank)
                require(k==K and q==7**n and max(quotients(p,q))<=K,("output",n,rank))
                require(p not in seen,("collision",n,rank))
                seen.add(p)
                count+=1
            require(all(q-p in seen for p in seen),("complements",n))
    for n,rank in [(0,0),(-1,0),(75,0),(1,-1),(47,4),(146,8)]:
        try:
            numerator(n,rank)
        except ValueError:
            continue
        raise AssertionError(("invalid request accepted",n,rank))
    print(count,"distinct indexed outputs verified across 37 odd parts and 4 levels")
    print("Out-of-range controls passed.")

    # The theorem in Seven.Lift.seven_lift is independent of this example.
    # Here a=1..6, all six signs and t=0..6 give every proper lift at n=65.
    q=7**65
    heights={}
    for a in range(1,7):
        for signs in range(64):
            p,v=a,7
            for step in range(6):
                p,v=p*v+(1 if (signs>>step)&1 else -1),v*v
            require(7*v==q,"wrong level")
            for t in range(7):
                x=p+t*v
                require(x not in heights,("repeated lifted numerator",x))
                heights[x]=max(quotients(x,q))
    require(len(heights)==2688 and min(heights.values())==27,"65 cross-check")
    print("n=65:",len(heights),"prescribed lifts, smallest observed H =",min(heights.values()))
    print("Minimum attained at",min(heights,key=heights.get))

if __name__=='__main__':
    main()
