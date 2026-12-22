from suffix import W,PR,X,H,ceil_div as up,bisect_left,moments,envelope,threshold

from fractions import Fraction as F

T=55000
def get(suffix):
    raw,A,C=suffix
    def inter(x):
        j=bisect_left(X,x)
        if X[j]==x:return raw[j]
        assert (raw[j]-raw[j-1])%(X[j]-X[j-1])==0
        return raw[j-1]+(raw[j]-raw[j-1])//(X[j]-X[j-1])*(x-X[j-1])
    G=[0]+[inter(x) for x in range(1,T+1)]
    # For x>=H, D(x)<=A*x+C*x^3; absorb A into the cubic.
    C+=up(A,H*H)
    # D(x)/x increases since we interpolate from zero at x=0.
    A=max(up(y,x)-C*(X[i-1] if i else 0)**2 for i,(x,y) in enumerate(zip(X,raw)))
    assert raw[1]>=2*raw[0] and A>0
    return G,G,A,C
def prog(f,p,ks,sub):
    lo,hi,A,C=f
    den=p*(p-1)
    w=den-p*ks+sub*(p-1)
    assert p-1<=w<=den
    RL=max(0,W-hi[1]);RU=max(0,W-lo[1])
    gl=[0];gu=[0]
    coef=[moments(p,j,A,C) for j in range(32)]
    for x in range(1,T+1):
        j=min(28,T//x)
        a,c,d=coef[j+1]
        v=up(x*(a+x*x*c),d)
        t=lo[x*j]
        for i in range(j,1,-1):
            xx=x*i
            v=hi[xx]+up(v-hi[xx],p)
            t=lo[xx]+(t-lo[xx])//p
        h=hi[x];l=lo[x]
        y=h+up((v-h)*(p-1),w)
        z=l+((t-l)*(p-1))//w
        if x>=ks:
            gl.append(z+RL*(x-ks)*p//w)
            gu.append(y+up(RU*(x-ks)*p,w))
        else:
            b=(ks-x)*p;g=w+b
            gl.append(max(l+(t-l)*(p-1)//g,z-up(RU*b,g)))
            gu.append(max(h+up((v-h)*(p-1),g),y-RL*b//g))
    return gl,gu,*envelope(p,den,w,A,C)
def coeff(lo,hi):
    return [lo[2]-hi[1]]+[lo[j+1]-2*hi[j]+lo[j-1] for j in range(2,len(lo)-1)]
def vk(p,sub,k,u):
    c=min(F(k,p-1),u)
    return 1/(1-c+F(sub,p))
def guard(p,sub,k,Fut):
    lo,hi,A,C=Fut
    u,v,w=moments(p,30,A,C)
    upper=up(k*(u+k*k*v),w)
    for j in range(29,1,-1):
        upper=hi[k*j]+up(upper-hi[k*j],p)
    B=F(upper-lo[k],p)
    assert hi[1]<W and B*vk(p,sub,k,F(k,p-1))<W-hi[1]
def pprices(p,sub,k,e,Fut,d):
    lo,hi,A,C=Fut
    pe=p**e
    c=vk(p,sub,k,F(k,p-1))
    RL,RU=W-hi[1],W-lo[1]
    lo1=[0];hi1=[0]
    for z in range(1,k):
        a=(z+F(1,pe))/(p-1)
        delta=vk(p,sub,k,a+F(1,pe))-vk(p,sub,k,a)
        # Sum through v=28 and bound the rest using polynomial moments.
        def nu(j):return z*(j+1)+max(j-e+1,0)
        tl,tu=lo[nu(28)],hi[nu(28)]
        for j in range(27,0,-1):
            tl=lo[nu(j)]+(tl-lo[nu(j)])//p
            tu=hi[nu(j)]+up(tu-hi[nu(j)],p)
        u,v,w=moments(p,30,A,C)
        extra=up((z+1)*(u+(z+1)**2*v),w*p**29)
        ll=delta*F(tl-hi[z],p);uu=delta*(F(tu-lo[z],p)+extra)
        lo1.append(ll.numerator//ll.denominator)
        hi1.append(up(uu.numerator,uu.denominator))
    L=c*RL/pe;U=c*RU/pe
    lo1.append(L.numerator//L.denominator)
    hi1.append(up(U.numerator,U.denominator))
    return [max(0,lo1[i]-hi1[i-1]) for i in range(1,k+1)]+[0]*(d-k)
def kernels(p,sub,k,e,d):
    # sparse columns of the nonnegative map from hinge coefficients to hinge coefficients
    out=[]
    for h in range(1,d+1):
        col=[]
        last=0
        for z in range(1,d+1):
            if e==0 and z>=h:a=F(1)
            else:
                v=max(1,e,(h+e)//(z+1))
                a=vk(p,sub,k,(z+F(1,p**e))/(p-1))/p**v
            assert a>=last
            if a>last:
                delta=a-last
                col.append((z-1,delta.numerator,delta.denominator))
            last=a
            if z>=max(k,h):break
        out.append(col)
    return out
def dot(v,K):
    res=[0]*len(v)
    for a,col in zip(v,K):
        if a:
            for j,n,d in col:res[j]+=a*n//d
    return res

def square(f,p,k,d):
    # p-adic exponent at most one. This version requires the singleton to be admitted.
    lo,hi,A,C=f
    w=p-k
    assert w>=1 and k>=1
    RL=W-hi[1]
    RU=W-lo[1]
    assert hi[2*k]-lo[k] < w*RL
    gl=[0]
    gu=[0]
    for x in range(1,T+1):
        vl=lo[min(T,2*x)]
        vu=hi[2*x] if 2*x<=T else 2*x*(A+C*4*x*x)
        lb=lo[x]
        ub=hi[x]
        if x>=k:
            gl.append(lb+(vl-lb+RL*(x-k))//w)
            gu.append(ub+up(vu-ub+RU*(x-k),w))
        else:
            gl.append(max(lb+(vl-lb)//(p-x),lb+(vl-lb)//w-up(RU*(k-x),p-x)))
            gu.append(max(ub+up(vu-ub,p-x),ub+up(vu-ub,w)-RL*(k-x)//(p-x)))
    # Pure p: B=(F(2z+1)-F(z))/p before p is filled.
    L0=[0];H0=[0]
    for z in range(1,k):
        den=(p-z-1)*(p-z)
        L0.append((lo[2*z+1]-hi[z])//den)
        H0.append(up(hi[2*z+1]-lo[z],den))
    L0.append(RL//w);H0.append(up(RU,w))
    bp=[max(0,L0[i]-H0[i-1]) for i in range(1,k+1)]+[0]*(d-k)
    def makeK(e):
        mat=[]
        for j in range(1,d+1):
            a=0;r=[]
            for z in range(1,d+1):
                if e==0 and z>=j:v=F(1)
                elif 2*z+1-e>=j:v=F(1,p-min(k,z+1-e))
                else:v=0
                assert v>=a
                if v>a:
                    x=v-a
                    r.append((z-1,x.numerator,x.denominator))
                a=v
            mat.append(r)
        return mat
    return (gl,gu,*envelope(p,p,w,A,C)),[bp],[makeK(e) for e in range(2)]

def compute(suffix,opt,limit=40,eclip=4,dust=10**23,verbose=False):
    qmax=31
    F0=get(suffix)
    L=limit
    ks=opt.get('params',{7:1})
    miss=opt.get('miss',0)
    A=[]
    for j,x in enumerate(coeff(F0[0],F0[1])[:L]):
        assert x>=0
        if x:A.append([0]*j+[x]+[0]*(L-j-1))
    for p in reversed(PR[3:bisect_left(PR,qmax+1)]):
        if p==miss:continue
        sub=int(p<opt.get('minimum',9) or p in opt.get('excluded',()))
        k=ks.get(p,threshold(p))
        if p==opt.get("square"):
            assert sub==0
            F0,pp,maps=square(F0,p,k,L)
        else:
            guard(p,sub,k,F0)
            pp=[pprices(p,sub,k,e,F0,L) for e in range(1,eclip+1)]
            maps=[kernels(p,sub,k,e,L) for e in range(eclip+1)]
            F0=prog(F0,p,k,sub)
        A1=pp[:]
        for Ker in maps:
            for v in A:
                r=dot(v,Ker)
                if sum(a>>j for j,a in enumerate(r))>=dust:A1.append(r)
        A=A1
        if verbose:print(p,len(A),F0[0][1]/W,F0[1][1]/W,(F0[1][20]-F0[0][20])/W,flush=True)
    L0,H0=F0[:2]
    upper=coeff(H0,L0)
    for z in A:
        for j,x in enumerate(z): upper[j]-=x
    assert min(upper)>=0
    return dict(b=H0[1],a=A,remainder=upper[:255],envelope=F0[2:],opt=opt,diag=H0[:1201],low=L0[:1201])
