"""Integer certificates for distinct odd covering systems. Python 3.10+.

Run with: python verify.py
All upper bounds are represented by integers in units of 1/W.
See proof.md for the comparison and the definitions of the cases.
"""
from bisect import bisect_left
from math import isqrt
from fractions import Fraction as Q

W = 10**32
N = 200000
H = 400000

def ceil_div(a, b):
    return -(-a // b)

def primes(n):
    ok = bytearray([1]) * (n+1)
    for p in range(2, isqrt(n)+1):
        if ok[p]:
            ok[p*p::p] = bytes(1 + (n-p*p)//p)
    return [p for p in range(2, n+1) if ok[p]]

PR = primes(N)
B = len(PR)-1
# e < 2.72 and exp(0.3) > 1.345
assert B > 17000 and 272**10*1000 < 17000*1345*100**10
# Rosser tail, ell=97/10, beta=15, C0=32/27
C = ceil_div(W*32*1000, 27*B**2*97**2*(194-120))

# All 7-smooth integers up to H.
X = [1]
for factor in (2, 3, 5, 7):
    for u in X:  # also visit the entries appended in this loop
        if u*factor <= H:
            X.append(u*factor)
X.sort()
assert len(X)==len(set(X))
index = {x:i for i,x in enumerate(X)}
children = [[index.get(x*d,-1) for d in range(2,11)] for x in X]

# Each pair gives the upper end of a range and the integer k for that range.
TABLE = [
    (3,1),(5,1),(7,2),(11,2),(13,3),(19,4),(23,6),(31,8),(43,12),
    (53,16),(67,18),(83,24),(113,32),(127,40),(157,48),(223,64),
    (233,72),(239,80),(293,96),(307,120),(419,128),(449,144),
    (457,160),(577,192),(587,216),(787,256),(859,288),(863,320),
    (1103,384),(1117,432),(1123,480),(1493,512),(1637,576),(1667,640),
    (2131,768),(2153,864),(2161,960),(2843,1024),(3163,1152),
    (3209,1280),(3217,1296),(4099,1536),(4153,1728),(4157,1792),
    (4177,1920),(5443,2048),(6053,2304),(6151,2560),(6163,2592),
    (6173,2880),(7879,3072),(7993,3456)]
def threshold(p):
    if p > 7993:
        return (p-1)*(355 if p<100000 else 300)//1000
    return next(k for v,k in TABLE if p<=v)

def polynomial(a,c,x):
    return x*(a+c*x*x)

def envelope(p,z,w,a,c):
    # c_p=z/w.  The old global bound is (a*x+c*x^3)/W.
    t=p-1
    return (a+ceil_div((a+W)*z,w*t),
            c+ceil_div(c*z*(7*t*t+12*t+6),w*t**3))

def moments(p,d,a,c):
    # Numerators of coefficients for E[polynomial(a,c,x*(d+Y))].
    # Pr(Y >= j) = p^(-j).
    t=p-1
    return ((d*t+1)*t*t*a,
            ((d*t)**3+(3*d*d+3*d+1)*t*t+(6*d+6)*t+6)*c,
            t**3)

def stage(F,p,excluded=(),cap=None,k=None,branch=False,baseline=None):
    """p >= 5. branch means the comparison exponent of 3 is positive.
    Some cases have different stage loads according to this single bit.
    baseline is the bound at the genuine all-ones vector of the suffix.
    """
    if cap==0:
        return F
    f,a,c=F
    t=p-1
    unit=Q(1,t) if cap is None else Q(p**cap-1,t*p**cap)
    sub=Q(int(p in excluded),p)+Q(int(p*p in excluded),p*p)
    extra=Q(int(branch and 3*p in excluded),p)
    if k is None:
        k=threshold(p)
    # delta = k*unit - sub - possible discount for a multiple of 3.
    delta=k*unit-sub-(Q(1,p) if k>=2 and 3*p in excluded else 0)
    assert 0<=delta<=Q(t,p) and unit>=sub
    z=unit.denominator*sub.denominator*extra.denominator*delta.denominator
    w=int(z*(1-delta))
    U,S=int(unit*z),int((sub+extra)*z)
    r=max(0,W-(f[0] if baseline is None else baseline))
    end=(cap+1 if cap else 10)
    assert 2<=end<=10
    length=next((j for j in range(2,end) if p**j>10**14),end)
    e1,e3,ed=moments(p,length+1,a,c)
    y=[]
    for x,xx,ff in zip(X,children,f):
        if cap and length==end:
            ii=xx[length-2]
            v=f[ii] if ii>=0 else polynomial(a,c,x*length)
            start=length-3
        else:
            v=ceil_div(x*(e1+x*x*e3),ed)
            start=length-2
        for j in range(start,-1,-1):
            ii=xx[j]
            h=f[ii] if ii>=0 else polynomial(a,c,x*(j+2))
            v=h+ceil_div(v-h,p)
        # v bounds E[G(x*(2+Y))], with Y capped at cap-1 when needed.
        g=z-max(0,x*U-S)
        vc=ff+ceil_div((v-ff)*z,p*w)
        if g<=w:
            val=vc+ceil_div(r*(w-g),w)
        else:
            val=max(ff+ceil_div((v-ff)*z,p*g),vc-r*(g-w)//g)
        y.append(val)
    aa,cc=envelope(p,z,w,a,c)
    # Enforce a lower floor in the comparison FUNCTION, for the next R.
    # A branch with T3>0 uses the SAME floor as the ordinary branch.
    floor=y[0] if not branch else None
    if floor is not None:
        assert floor <= aa+cc
        assert min(y)>=floor
    return y,aa,cc

def common():
    F=([C*x**3 for x in X],0,C)
    for p in reversed(PR):
        if p<73:
            break
        F=stage(F,p)
    return F

def initial(F0,F1,excluded,cap=None):
    # First sample the 3-coordinate uniformly outside the pure powers.
    # All other prime exponents are still unrestricted here.
    u=Q(1,2) if cap is None else Q(3**cap-1,2*3**cap)
    for d in (3,9,27):
        if d in excluded and (cap is None or d<=3**cap):
            u-=Q(1,d)
    assert 0<=u<=Q(1,2)
    f,a,c=F1
    def value(d):
        # Monotonicity, rounding up to the next grid point.
        return f[bisect_left(X,d)]
    if cap:
        v=value(cap+1)
        start=cap
    else:
        e1,e3,ed=moments(3,31,a,c)
        v=ceil_div(e1+e3,ed)
        start=30
    for j in range(start,1,-1):
        v=ceil_div(2*value(j)+v,3)
    ff=F0[0][0]
    return ff+ceil_div((v-ff)*u.denominator,3*(u.denominator-u.numerator))

def case(G,excluded,mask=0,cap=0,params=None):
    params=params or {}
    excluded=set(excluded)
    assert excluded <= set(PR[1:bisect_left(PR,73)]) | {9,15,21,25,27,33}
    assert mask!=3 or cap>=1
    F=J=G
    for p in reversed(PR[2:bisect_left(PR,73)]):
        b=cap if p==mask else None
        lower=F[0][0]
        both=F is J and 3*p not in excluded
        F=stage(F,p,excluded,b,params.get(p))
        if both:
            J=F
        else:
            y,a,c=stage(J,p,excluded,b,params.get(p),True,lower)
            assert F[0][0]<=a+c
            J=([max(F[0][0],v) for v in y],a,c)
    return initial(F,J,excluded,cap if mask==3 else None)

def report(label,out):
    # Round up to eight decimals for output; compare integers directly.
    print(label.ljust(29), '  ', ceil_div(out*10**8,W), '/ 100000000',flush=True)
    assert out<W

def suite(G):
    for m,q in [(5,11),(7,19),(9,37)]:
        absent=list(range(3,m,2))
        for p in PR[2:bisect_left(PR,q+1)]:
            report(f'm>={m}, missing prime {p}',case(G,absent,p))
        powers={5:[(3,1)],7:[(3,2),(5,1)],9:[(3,3),(5,1),(7,1)]}
        for p,cap in powers[m]:
            report(f'm>={m}, v_{p} <= {cap}',case(G,absent,p,cap))
    report('m>=9, missing modulus 15',case(G,[3,5,7,15]))
    for m,M,pars in [(3,35,{7:2,11:3}),(5,17,{}),(7,15,{}),(9,17,{})]:
        excluded=[d for d in range(3,M,2) if d!=m]
        report(f'm={m}, second >= {M}',case(G,excluded,params=pars))

if __name__=='__main__':
    print('Grid, primes, scaled tail coefficient',len(X),B+1,C,flush=True)
    suite(common())
