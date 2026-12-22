"""Replay the 3 by 5 grid certificates. No input data other than
the adjacent programs, integer weights and ray vectors are needed.
Use python check.py. Keep assertions enabled.
"""
from pathlib import Path
from itertools import product
import subprocess, os, sys, tempfile
from options import plans
from suffix import generate,common,finite
from fractions import Fraction as Q
from suffix import W,moments,ceil_div
from costs import compute
here=Path(__file__).resolve().parent
D=16
def tables(z,tag):
    a=z['a']
    denom=W-z['b']
    assert denom>0
    singled=Q(0)
    if tag=='m921':
        assert all(x==0 for x in a[0][1:])
        singled=Q(a[0][0],denom)
        a=a[1:]
    r=z['remainder'][:D]
    rows=[]
    share={'m749':'m7','m9121':'m9','m9169':'m9','m9125':'m9','m9243':'m9',
           'm9p61':'m9','tf5_24':'m5','tf7_64':'m7'}
    directions=here/f'rays_{share.get(tag,tag)}.txt'
    dr=[list(map(int,line.split())) for line in directions.read_text().splitlines()]
    for ray in dr:
        assert len(ray)==D and min(ray)>=0 and max(ray)>0
    ii=[[(j,n) for j,n in enumerate(ray) if n] for ray in dr]
    totals=[0]*len(dr)
    # Pre-allocate some ray multiples for the two tests with extra omitted primes.
    # Counts in the file are hints. Clamp each at the exact available budget.
    if tag in ('m913','m91719'):
        for line in (here/f'splits_{tag}.txt').read_text().splitlines():
            j,i,s=map(int,line.split())
            assert 0<=j<len(a) and 0<=i<len(dr) and s>=0
            cost=a[j]
            u=min(s*denom//10**22,min(cost[k]//n for k,n in ii[i]))
            totals[i]+=u
            for k,n in ii[i]:
                cost[k]-=n*u
                assert cost[k]>=0
    for price in a:
        for i,pair in enumerate(ii):
            t=min(price[j]//n for j,n in pair)
            if t:
                totals[i]+=t
                for j,n in pair:price[j]-=t*n
        for j in range(D):r[j]+=price[j]
    for ray,t in zip(dr,totals):
        if t:rows.append([x*t for x in ray])
    rows+=[[t if i==j else 0 for j in range(D)]for i,t in enumerate(r)]
    def to_values(vec):
        return [ceil_div(sum(t*max(0,h-j-1) for j,t in enumerate(vec))*10**11,denom) for h in range(256)]
    return singled,[to_values(row) for row in rows],denom

def boundtails(z):
    lo,hi=z['low'],z['diag']
    denom=W-z['b']
    # The slopes of the first D hinges sum to D_7(17)-D_7(16).
    cost=Q(hi[D+1]-lo[D],denom)
    shell=15*cost*(Q(1,3**16*5)*Q(35,2)*Q(9,4)+Q(1,3*5**12)*Q(5,2)*Q(53,4))
    # Full uniform bound on the part consisting of higher hinges.
    tail=Q(0)
    for i,j in product(range(1,41),range(1,31)):
        t=i*j
        if t>D+1:
            gap=hi[t]-lo[D+1]-(t-D-1)*(lo[D+1]-hi[D])
            assert gap>=0
            tail+=Q(8*gap,denom*3**i*5**j)
    A,C=z['envelope']
    def moment(p,d):
        a,c,b=moments(p,d,1,1)
        return Q(a,b),Q(c,b)
    def overflow(a,b):
        u,v=moment(3,a)
        h,k=moment(5,b)
        return (A*u*h+C*v*k)/(3**(a-1)*5**(b-1)*denom)
    tail+=overflow(41,1)+overflow(1,31)
    print('tails (units 10^-10)',ceil_div(shell.numerator*10**10,shell.denominator),
          ceil_div(tail.numerator*10**10,tail.denominator),flush=True)
    return shell+tail

def linearcost(x,y,w):
    # Exact sums over all higher strips. Every nonempty width is >=1/27, every height >=1/25.
    assert all(t==0 or Q(1,27)<=t<=Q(1,3) for t in x)
    assert all(Q(1,25)<=t<=Q(1,5) for t in y)
    pos=[Q(int(t>0),18) for t in x]
    row2=[min(t,Q(1,9)) for t in x]
    col2=[Q(1,20)]*15
    def val(u,v):
        return [a*b*c for a,b,c in zip(w,u,v)]
    def row(u):return max(sum(u[i:i+5]) for i in (0,5,10))
    def col(u):return max(sum(u[j::5]) for j in range(5))
    ans=row(val(row2,y))+row(val(pos,y))
    ans+=col(val(x,y))+col(val(x,col2))
    for u,v in product([x,row2,pos],[y,col2]):
        ans+=max(val(u,v))
    return ans


def geometries(single,tag):
    # Read the proposed dual weights, but generate all required indices here.
    wdata={}
    for line in (here/f'w_{tag}.txt').read_text().splitlines():
        cols=list(map(int,line.split()))
        key=tuple(cols[:7])
        assert len(cols)==22 and key not in wdata
        wdata[key]=cols[7:]
    ncol=4 if plans[tag]['minimum']==5 else 5
    omit27=(tag=='m9')
    for g,r,c in product(range(2),range(1 if omit27 else 3),range(2)):
        head=g,r,c
        if head+(-1,)*4 in wdata:
            pairs=[(-1,-1)]
        else:
            # The stabilizer of columns 0,c permutes the other columns.
            pairs=[(i,j) for i in range(3) for j in range(c+2) if (i,j)!=(g,0)]
        for l,k in pairs:
            if head+(l,k,-1,-1) in wdata:
                marks=[(-1,-1)]
            else:
                # Only 0,c,k have already been distinguished.
                assert l>=0
                marks=[(i,j) for i in range(3) for j in range(min(ncol,max(c,k)+2)) if (i,j)!=(g,0)]
            for f,q in marks:
                key=g,r,c,l,k,f,q
                weights=wdata.pop(key)
                assert min(weights)>=0 and max(weights)<=10**6
                w=[Q(v,10**6) for v in weights]
                budget=Q(1,8)-Q(1,15)-(Q(1,45) if l>=0 else 0)-(Q(1,75) if f>=0 else 0)
                if tag=='m9125':budget-=Q(1,200)
                if tag=='m9243':budget-=Q(1,648)
                for a,b in product(range(3),range(1 if tag=='m9125' else ncol)):
                    X=[];Y=[]
                    for i,j in product(range(3),range(5)):
                        t=(36 if i==0 else 54)-6*(i==r and not omit27)-(2 if tag=='m9243' else 3)*(i==a)-18*((i,j)==(l,k))
                        X.append(t if (i,j)!=(g,0) else 0)
                        u=100-20*(j==c)-5*(j==b and tag!='m9125')-20*((i,j)==(f,q))
                        Y.append(u if j<ncol else 0)
                    x=[Q(t,162) for t in X]
                    y=[Q(t,500) for t in Y]
                    live=sum(u*v*d for u,v,d in zip(x,y,w))-budget
                    credit=live-(single*linearcost(x,y,w) if single else 0)
                    yield (key,a,b),credit,X+Y+weights
    assert not wdata

def verify(z,tag,exe):
    tail=boundtails(z)
    single,rows,denom=tables(z,tag)
    cases=list(geometries(single,tag))
    def formatrow(r):return ' '.join(map(str,r))
    text=formatrow([len(cases),len(rows),3 if tag=='m9243' else 99,1 if tag=='m9125' else 99])+'\n'+'\n'.join(map(formatrow,rows+[v for key,u,v in cases]))+'\n'
    print(tag,'checking',len(cases),'geometries and',len(rows),'prices',flush=True)
    result=subprocess.run([str(exe)],input=text,text=True,capture_output=True,check=True)
    lines=result.stdout.strip().splitlines()
    assert len(lines)==len(cases)
    worst={}
    for ((key,a,b),cred,_),line in zip(cases,lines):
        v=list(map(int,line.split()))
        assert len(v)==len(rows) and min(v)>=0
        margin=cred-tail-Q(sum(v),10**13)
        worst[key]=min(worst.get(key,(Q(10),0,0)),(margin,a,b))
    v,key,a,b=min((v,key,a,b) for key,(v,a,b) in worst.items())
    print(tag,'minimum margin (units 10^-9)',v*10**9//1,'at',key,a,b,flush=True)
    assert all(v>0 for v,a,b in worst.values())

def build(target):
    cxx=os.environ.get('CXX','g++')
    flags=['-std=c++17','-O3']
    if os.name=='nt':flags.append('-static')
    if not os.environ.get('NO_OMP'):flags.append('-fopenmp')
    subprocess.run([cxx,*flags,str(here/'shape.cpp'),'-o',str(target)],check=True)

def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    os.environ.setdefault('OMP_NUM_THREADS','8')
    tags=sys.argv[1:] or list(plans)
    assert all(tag in plans for tag in tags)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/('shape.exe' if os.name=='nt' else 'shape')
        build(exe)
        future=common() if any('count' not in plans[t] for t in tags) else None
        suffix=generate(future) if future is not None else None
        for tag in tags:
            drop=plans[tag].get('drop',0)
            if 'count' in plans[tag]:
                ks=list(map(int,(here/f'k_{tag}.txt').read_text().split()))
                assert len(ks)==plans[tag]['count']
                part=finite(ks)
            else:
                part=generate(future,drop) if drop else suffix
            z=compute(part,plans[tag],dust=(2 if drop else 1)*10**23)
            verify(z,tag,exe)
    print('All requested checks passed.',flush=True)

if __name__=='__main__':
    main()
