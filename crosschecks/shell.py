"""Recompute four test functions by direct rational enumeration."""
from itertools import product
if not __debug__: raise RuntimeError('Keep assertions enabled')
from fractions import Fraction
from math import prod
from pathlib import Path
import subprocess,tempfile,sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'period'))
import geometry,check,heights
def integer_reference(a,b,x,y,w,V,sz):
    sx,sy=3**a,5**b
    slopes=lambda i,j,c,d:sum(xi*yi*ww*V[1+(t//4==i)+(t%4==j)+(t==c)+(t//4==r)*u+(t%4==k)*v+(t==z)*d] for t,(xi,yi,ww)in enumerate(zip(xx,yy,w)))
    scale=prod(range(1,(a+1)*(b+1)+1))
    allp=list(product(range(2),range(4),range(8)))
    optimum=0
    for i,j,c in allp:
        A=[0]*len(allp)
        for u,v in product(range(a),range(b)):
            xx=[min(q,sx//3**(u+1))-min(q,sx//3**(u+2)) for q in x]
            yy=[min(q,sy//5**(v+1))-min(q,sy//5**(v+2)) for q in y]
            d=(u+1)*(v+1)-1
            opts=[]
            for r,k,z in allp:
                opts.append(slopes(i,j,c,d))
            # Enumerate the eight cases according to which shared placements apply.
            for bits in product([0,1],repeat=3):
                ways=scale
                for idx,n in enumerate([u,v,d if u else 0]):
                    assert not n or ways%n==0 or scale%n==0
                    if n:ways=ways*(1 if bits[idx] else n-1)
                    elif bits[idx]:ways=0
                den=max(u,1)*max(v,1)*(d if u else 1)
                if ways==0:continue
                best={}
                def key(p):return tuple(t if used else -1 for used,t in zip(bits,p))
                for p,h in zip(allp,opts):best[key(p)]=max(best.get(key(p),0),h)
                for idx,p in enumerate(allp):
                    assert (ways*sz)%den==0
                    A[idx]+=ways*sz//den*best[key(p)]
        optimum=max(optimum,max(A))
    return Fraction(optimum,scale*sz*sx*sy*10**6*10**13)
a,b=5,3
x,y,f=geometry.surfaces(a,b,(1,1,1))[3]
w=next(w for loc,w in check.witnesses()[(5,3,2,2,1,1,1,1,1,1,1)].items() if loc==(1,1,1))
with tempfile.TemporaryDirectory() as d:
    import os
    exe=Path(d).resolve()/('test.exe' if os.name=='nt' else 'test')
    check.build(exe)
    for t in (1,2,3,7):
        v=[max(0,i-t)*10**13 for i in range((a+1)*(b+1)+1)]
        n=integer_reference(a,b,x,y,w,v,prod(range(1,30))**2)
        s=check.asline([a,b,1,1])+check.asline(v)+check.asline(x+y+w)
        m=Fraction(int(subprocess.check_output([str(exe)],input=s,text=True).strip()),10**14)
        print(t,n,m,float(m-n),flush=True)
        assert 0<=m-n<Fraction(1,10**10)
