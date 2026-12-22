"""Exclusion by finite prime-power heights. Python standard library only."""
from fractions import Fraction as F
from itertools import product
from math import prod, lcm

W=10**24
P=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]
K=[1,1,2,4,4,8,8,12,16,16,16,16,24,24,24,24,32,36,40,40,40,40]

def up(a,b):
    return -(-a//b)

def sigma(p,h):
    m=p**h
    return m,(m-1)//(p-1)

def scalar(h,k):
    # Affine tail above the last active hinge.
    a,b,f=0,0,[0]
    for i in reversed(range(len(h))):
        p,j,t=P[i],h[i],k[i]
        m,s=sigma(p,j);d=m-s*t
        if not (0<d<=m<=p*d):return 10*W
        def val(y):
            return f[y] if y<len(f) else a*y+b
        r=max(0,W-val(1))
        na=a+up((a+r)*s,d)
        nb=b-r*t*s//d
        nf=[0]
        for x in range(1,max(t,len(f))):
            u=s*x*a
            z=x
            for v in range(1,j+1):
                if z>=len(f):break
                u+=(val(z+x)-val(z)-a*x)*p**(j-v)
                z+=x
            vc=val(x)+up(u,d)
            if x>=t:
                out=vc+up(r*s*(x-t),d)
            else:
                y=m-s*x
                out=max(val(x)+up(u,y),vc-r*(y-d)//y)
            nf.append(out)
        if len(nf)>1:
            assert na*len(nf)+nb>=nf[1] and min(nf[1:])==nf[1]
        a,b,f=na,nb,nf
    return f[1] if len(f)>1 else a+b

def first(h):
    a0=10*W;best=None
    for k13,k19 in product((4,5,6),(8,9)):
        k=K.copy()
        k[4]=k13;k[6]=k19
        v=scalar(h,k)
        if v<a0:
            a0=v;best=k[:len(h)]
            if v<W:break
    return a0,best

def profiles(bound):
    nscalar=0
    maxloss=0
    fail=[]
    def visit(x,i,n):
        nonlocal nscalar,maxloss
        b=x.copy()
        start=None
        for j in range(i,len(x)):
            m=n
            while m*P[j]<=bound:
                b[j]+=1;m*=P[j]
                if start is None:start=j
        y,k=first(b)
        if y<W:
            nscalar+=1;maxloss=max(maxloss,y)
        elif start is None:
            fail.append((tuple(b),tuple(k)))
        else:
            t=start
            for a in range(x[t],b[t]+1):
                x1=x.copy();x1[t]=a
                visit(x1,t+1,n)
                n*=P[t]
    assert prod(P)>bound
    for r in range(1,len(P)+1):
        n=prod(P[:r])
        if n>bound:break
        visit([1]*r,0,n)
    print('Scalar certificates:',nscalar,'largest upper bound',maxloss,'/',W,'remaining',len(fail),flush=True)
    def dominates(a,b):
        return a!=b and len(a)>=len(b) and all(x>=y for x,y in zip(a,b))
    return sorted((h,k) for h,k in fail if not any(dominates(j,h) for j,_ in fail))

def ceiling(x):
    return up(x.numerator,x.denominator)

def transition(p,h,k,diag,mult,H):
    m,s=sigma(p,h)
    d=m-s*k
    if not 0<d<=m<=p*d:raise ValueError('inadmissible parameter')
    c=F(m,d);R=1-diag[1]
    if R<=0:raise ValueError('nonpositive normalizer')
    def D(x):
        return diag[x] if x<=H else diag[H]+mult*(x-H)
    def B(x,e=0):
        last=D(x)
        u=F(0)
        for v in range(1,h+1):
            y=(v+1)*x+(max(0,v-e+1) if e else 0)
            delta=D(y)
            u+=(delta-last)/p**v
            last=delta
        return u
    if c*B(k)>=R:raise ValueError('clipping boundary')
    new=[0]+[D(x)+F(m,max(d,m-x*s))*B(x)+R*max(0,F(s*(x-k),d)) for x in range(1,H+1)]
    return new,mult+(mult+R)*F(s,d),B

def prices(h,k,start=1):
    # Exact diagonal, upward rounding of each price.
    assert len(h)==len(k) and min(k)>0
    H=max(k)
    diag=[F(0)]*(H+1);mult=F(0)
    pr=[]
    for i in range(len(h)-1,start-1,-1):
        p,t,j=P[i],h[i],k[i]
        m,s=sigma(p,t);d=m-s*j
        R=1-diag[1]
        diag,mult,B=transition(p,t,j,diag,mult,H)
        rows=[]
        for e in range(t+1):
            extra=(p**(t-e)-1)//(p-1)
            moves=[]
            for z in range(1,H+1):
                den=max(d,m-s*z-extra)
                coefs=[]
                if e==0:coefs.append((z-1,den-m//p))
                for v in range(max(1,e),t+1):
                    weight=1 if v==t else (p-1)*p**(t-v-1)
                    coefs.append((min(H,(v+1)*z+v-e)-1,weight))
                moves.append((den,coefs))
            for old in pr:
                rows.append(tuple(up(sum(old[a]*b for a,b in co),den) for den,co in moves))
            if e:
                v=[]
                for z in range(1,H+1):
                    if z>=j:delta=R*F(m,d*p**e)
                    else:
                        den=m-s*z-extra
                        delta=(F(m,den-p**(t-e))-F(m,den))*B(z,e)
                    assert delta>=0
                    v.append(ceiling(delta*W))
                rows.append(tuple(v))
        pr=rows
    assert len(pr)==prod(t+1 for t in h[start:])-1
    assert all(sum(r[z] for r in pr)>=W*((diag[z+2] if z+2<=H else diag[H]+mult)-diag[z+1]) for z in range(H))
    if diag[1]>=1:raise ValueError('diagonal exceeds one')
    factor=1/(1-diag[1])
    return [tuple(up(v*factor.numerator,factor.denominator) for v in row) for row in pr]

def priceplans(h,ks):
    matrices=[prices(h,k) for k in ks]
    return [[tuple(v[min(z,len(v)-1)] for z in range(h[0])) for v in cols] for cols in zip(*matrices)]

def pricecheck(A,pricesets,weights,h):
    assert len(A)==len(weights)
    assert all(len(z)==len(pricesets[0]) and min(z)>=0 for z in weights)
    den=lcm(*(F(x).denominator for x in A),3**max(0,h-2))
    widths=[int(x*den) for x in A]
    target=sum(x*sum(v) for x,v in zip(widths,weights))
    assert len(A)==2 and min(widths)>=den
    if target<=0:raise ValueError('zero weights')
    value=0
    for pp in pricesets:
        m,n=[[sum(a*b for a,b in zip(w,layer)) for layer in zip(*pp)] for w in weights]
        dp=[widths[1]*n[0],widths[0]*m[0]]
        for j in range(1,h):
            L=den//3**(j-1)
            dp=[dp[0]+L*n[j]]+[max(dp[r-1]+L*m[r-1],dp[r]+L*n[j-r]) for r in range(1,j+1)]+[dp[-1]+L*m[j]]
        value+=max(dp)
    return F(value,target*W)

def period(h):
    return prod(p**j for p,j in zip(P,h))


W1=((195,34,35),(90,0,110))
W2=((220,0,0),(200,0,0))
def initial(h,k):
    assert h[0]>=3 and len(h)>=3 and k[1:3]==(1,2)
    S=F(9,2)+F(1,2*3**(h[0]-2))
    ks=[k,(1,1,3)+k[3:],(1,2,2)+k[3:]]
    mp=priceplans(h,ks)
    tests=[]
    for weights,a,b in [(W1,S-3,F(7,4)),(W2,F(7,4),F(2))]:
        for t in (a,b):
            tests.append(pricecheck([t,S-t],mp,weights,h[0]))
    return max(tests)

