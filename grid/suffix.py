"""Integer certificates for distinct odd covering systems. Python 3.10+.

Run with python check.py
All upper bounds are represented by integers in units of 1/W.
See README.md for the comparison and the definitions of the cases.
"""
from bisect import bisect_left
from math import isqrt


W = 10**32
N = 1000000
H = 1000000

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
# e < 2.72
assert B > 78000 and 272**11 < 78000*100**11
# Rosser tail, ell=11, beta=15, C0=32/27
C = ceil_div(W*32, 27*B**2*11**2*(22-12))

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
        return (p-1)*(355 if p<100000 else 278)//1000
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

def stage(F,p,k=None):
    f,a,c=F
    z=p-1
    if k is None:k=threshold(p)
    w=z-k
    assert 0 < w <= z <= p*w
    r=max(0,W-f[0])
    length=next((j for j in range(2,10) if p**j>10**14),10)
    e1,e3,ed=moments(p,length+1,a,c)
    y=[]
    for x,xx,ff in zip(X,children,f):
        v=ceil_div(x*(e1+x*x*e3),ed)
        for j in range(length-2,-1,-1):
            ii=xx[j]
            h=f[ii] if ii>=0 else polynomial(a,c,x*(j+2))
            v=h+ceil_div(v-h,p)
        g=z-x
        vc=ff+ceil_div((v-ff)*z,p*w)
        if g<=w:
            val=vc+ceil_div(r*(w-g),w)
        else:
            val=max(ff+ceil_div((v-ff)*z,p*g),vc-r*(g-w)//g)
        y.append(val)
    aa,cc=envelope(p,z,w,a,c)
    # Inflate the comparison functional by taking its maximum with y[0]/W.
    assert y[0]<=aa+cc and y[0]==min(y)
    return y,aa,cc

def common():
    F=([C*x**3 for x in X],0,C)
    for i,p in enumerate(reversed(PR)):
        if i%10000==0:print(i,p,flush=True)
        if p<127:
            break
        F=stage(F,p)
    return F


def generate(future,drop=0):
    f,a,c=future
    for p in reversed(PR[bisect_left(PR,37):bisect_left(PR,127)]):
        if p!=drop:f,a,c=stage((f,a,c),p)
    return close_grid(f,a,c)

def finite(ks):
    assert len(ks)>10
    f=([0]*len(X),0,0)
    for p,k in reversed(list(zip(PR[1:],ks))):
        if p>=37:f=stage(f,p,k)
    return close_grid(*f)

def close_grid(f,a,c):
    # Convex majorant of grid values
    assert X[-1]==H
    f[-1]=max(f[-1],polynomial(a,c,H))
    slope=0
    for i in range(1,len(X)):
        dx=X[i]-X[i-1]
        slope=max(slope,ceil_div(f[i]-f[i-1],dx))
        f[i]=f[i-1]+slope*dx
    assert slope>=0 and f[-1]<=H*slope and f[1]>=2*f[0]
    # Bound the convex extension for x>=H by (a+slope)*x + c*x^3.
    return f,a+slope,c
