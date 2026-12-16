"""Rational certificates for the two spectral profiles.

Run with CPython 3.11+ and no external packages.  All decisions use integers
or Fractions.  Decimal approximations in the report are for orientation only.
"""
from fractions import Fraction as F
from functools import cache
from dataclasses import dataclass
from decimal import Decimal, getcontext
from math import prod

getcontext().prec = 32
def check(cond, msg="invalid certificate"):
    if not cond:
        raise ArithmeticError(str(msg))

def fmt(x):
    return format(Decimal(x.numerator)/Decimal(x.denominator), ".12f")

@dataclass(frozen=True)
class I:
    lo: F
    hi: F
    def __post_init__(self):
        check(self.lo <= self.hi, self)
    def __add__(self, x):
        if isinstance(x,I):
            return I(self.lo+x.lo, self.hi+x.hi)
        return I(self.lo+x, self.hi+x)
    __radd__ = __add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,x):
        return self + (-x)
    def __rsub__(self,x):
        return x + (-self)
    def __mul__(self,x):
        check(isinstance(x,(int,F)))
        if x < 0:
            return I(self.hi*x,self.lo*x)
        return I(self.lo*x,self.hi*x)
    __rmul__=__mul__
    def __truediv__(self,x):
        return self * (F(1)/x)
    def show(self):
        return fmt(self.lo)+" (width < 1e-11)" if self.hi-self.lo<F('1e-11') else f"[{fmt(self.lo)}, {fmt(self.hi)}]"

@cache
def log_unit(t):
    check(1<=t<=2)
    z=(t-1)/(t+1)
    n=16
    lo=sum(2*z**(2*j+1)/(2*j+1) for j in range(n))
    return I(lo,lo+2*z**(2*n+1)/((2*n+1)*(1-z*z)))

@cache
def log(t):
    t=F(t)
    check(t>0)
    k=0
    while t>2:
        t/=2
        k+=1
    while t<1:
        t*=2
        k-=1
    return log_unit(t)+k*log_unit(F(2))

def tl(t):
    return t*log(t) if t else I(F(0),F(0))

# The lower bound on gamma + log(2 pi) is the only analytic numerical
# input here. It is Eq. (Euler constant estimate) of the cited Beal paper.
GAMMA_LO=F('2.41509272')
S0=log(2)/2-log(3)/4
S1=S0+log(3)/2

@dataclass(frozen=True)
class Profile:
    cells:tuple
    def __post_init__(self):
        check(self.cells[0][0]==1 and self.cells[-1][1]<=5)
        check(all(1<=l<h<=5 and k in (1,2) for l,h,k in self.cells))
        check(all(a[1]==b[0] for a,b in zip(self.cells,self.cells[1:])))
    def R(self,j=None):
        return sum((F(1)/l-F(1)/h)*(k if j is None else int(k==j)) for l,h,k in self.cells)
    def fee(self):
        cells=[(F(1)/h,F(1)/l,k) for l,h,k in reversed(self.cells)]
        H=J=C=I(F(0),F(0))
        for l,h,k in cells:
            H+=k*k*(tl(h)-tl(l)-tl(h-l)-(h-l)*GAMMA_LO)/2
            for L,U,j in cells:
                J+=k*j*(tl(h+U)-tl(h+L)-tl(l+U)+tl(l+L))/4
                if L>=h:
                    H-=k*j*(tl(U-l)-tl(L-l)-tl(U-h)+tl(L-h))/2
                # z_high = p^a z_low. Integrate length in 1/z_high.
                for powp,p in ((2,2),(3,3),(4,2)):
                    C+=max(F(0),min(h,U/powp)-max(l,L/powp))*k*j*log(p)
        print("  C, D+, contacts", *(fmt(t.hi) for t in (H,J,C)))
        return (H+J+C)/(2*self.R())
    def gain(self,short,w,d):
        # For contact c = 1 and lower derivative d. Rescale by c.
        w,d=F(w),F(d)
        check(w>0 and d<=1)
        out=-(S0 if short else S1)*w
        for L,U,k in self.cells:
            # In increasing order of x=wz, (lower cut, upper cut, slope, intercept)
            if k==1:
                parts=((0,1,F(1,2),0),(1,w*U,-F(1,2),1))
            else:
                parts=((0,d,1,0),(d,2-d,0,d),(2-d,w*U,-1,2))
            span=F(0)
            for lo,hi,r,s in parts:
                l=max(L,F(lo)/w)
                h=min(U,F(hi)/w)
                if h<=l:
                    continue
                span+=h-l
                check(isinstance(l,F) and isinstance(h,F))
                out+=r*w*log(h/l)+s*(1/l-1/h)
            check(span==U-L)
        return out/self.R()

X=Profile(((F(1),F(4),2),))
P=Profile(((F(1),F(9,5),1),(F(9,5),F(21,5),2),(F(21,5),F(22,5),1)))


def main():
    check(log(2).lo>F('.69314') and log(2).hi<F('.69315'))
    check(log(3).hi<F('1.09862'))
    check(log(10000).lo>F('9.21'))
    print("Profile X")
    check(X.R()==F(3,2))
    fx=X.fee()
    gx=(X.gain(True,F(136,300),F(2,3))+X.gain(False,F(104,300),F(2,3)))/2
    print("  fee bound",fmt(fx.hi),"mean",gx.show())
    check(fx.hi < F('-.31891') and gx.lo > F('.20018'))
    # Costs at 2 and 3 from the paired zero-weight bounds on X.
    # For 3, ell=1/2 normally; in the exceptional branch ell=7/6 and e=1/3.
    def loss3(el):
        return F(5,18)*el+max(F(0),(2*el-1)/9)
    check(loss3(F(1,2))==F(5,36)==loss3(F(7,6))-F(1,3))
    Cx=F('-.31891')+F(1,6)*log(2)+F(7,18)*log(3)
    g=F('.20018')
    check(Cx.hi<F('.224'))
    check((6*g-F(7,6))*F('9.21')>Cx.hi+F('.0001'))
    print("  constant",fmt(Cx.hi),"slope at 7",fmt(6*g-F(7,6)))
    print("Profile P")
    fp=P.fee()
    W=P.R(2)/P.R()
    print("  R",P.R(),"W",W,"fee bound",fmt(fp.hi))
    print("  exact W upper comparison",fmt(W))
    check(P.R()==F(1511,1386) and W==F(440,1511))
    check(W<F('.2912'))
    check((fp+log(3)/4).hi<F('.0192'))
    targets={2:F('.142'),5:F('.2084'),7:F('.2148')}
    for q,t in targets.items():
        a=P.gain(True,F('.395'),1-F(1,q))
        b=P.gain(False,F('.300'),1-F(1,q))
        print("  m >=",q,"short",fmt(a.lo),"long",fmt(b.lo),"mean",fmt((a+b).lo/2))
        check((a+b).lo/2 > t)
    rate=P.gain(True,F('.57'),0)/2
    print("  first order",rate.show())
    r=F('.0528')
    check(rate.lo>r)
    w=F('.2912')
    L2=w+r
    L3=w/2
    # 2: order at least 3. 3: order at least 4. Use c >= m/2.
    check(targets[2]/2>=r)
    check(2*r<=L2)
    check((F(1,2)-w/2)/2 >= 2*r)
    check(F(1,4)>=3*r)
    check((w*(F(7,6)+F(1,2))-F(1,3))/2 +r <= L3)
    check(w*F(2,3)-w/6 <= L3)
    Cp=F('.0192')+L2*log(2)+L3*log(3)
    # For u >= 10000, n >= 5, arch <= 1/(2u), |log(1+/-1/u)| <= 1/(u-1).
    err=F(1,20000)+F(1,4)*(F(1,9999)+F(1,10000**5-1))
    check(err<F('.0001') and Cp.hi+err<F('.418'))
    print("  total constant (including error)",fmt(Cp.hi+err))
    for q,ex in ((5,140),(7,21)):
        slope=4*targets[q]+r-F(5,6)-w/6
        check(slope*F('.69314')*ex>F('.418'))
        check(F('.418') < slope*{5:F('92.206'),7:F('13.872')}[q])
        print("  q >=",q,"slope",slope,"upper log",fmt(F('.418')/slope),"<",ex,"log 2")
    print("All rational comparisons passed.")

if __name__=='__main__':
    main()
