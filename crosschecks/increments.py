"""Compare incremental prices with direct evaluation of the full functional on small boxes."""
import sys,itertools as it
if not __debug__: raise RuntimeError('Keep assertions enabled')
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'period'))
import heights as h

def test(H,K,start):
    @lru_cache(None)
    def divs(j):return tuple(sorted([t for t in it.product(*(range(r+1) for r in H[j:])) if any(t)],reverse=True))
    @lru_cache(None)
    def fld(j,z):
        if j==len(H):return Q(0)
        p=h.P[j];cap=H[j]
        weights=dict(zip(divs(j),z))
        a=sum(Q(weights[(e,)+(0,)*(len(H)-j-1)],p**e) for e in range(1,cap+1))
        sig=sum(Q(1,p**e) for e in range(1,cap+1))
        d=sig*K[j]; c=1/(1-d);kap=1/(1-min(a,d))
        m=divs(j+1)
        R=max(Q(0),1-fld(j+1,(1,)*len(m)))
        cost=[fld(j+1,tuple(sum(weights[(e,)+t] for e in range(v+1)) for t in m))for v in range(cap+1)]
        def V(t):
            return (1-t/p)*cost[0]+sum(t*(Q(1,p**r)-(Q(1,p**(r+1))if r<cap else 0))*cost[r] for r in range(1,cap+1))
        return R*max(Q(0),1-c+c*a)+max(V(kap),V(c)-(1-kap/c)*R)

    reference=h.prices(H,K,start=start)
    # The arithmetic routine outputs e=0 before e=1, ... for each prime,
    # but charges the paths in descending exponent order.
    row_labels=[]
    for j in range(len(H)-1,start-1,-1):
        elements=[]
        for e in range(H[j]+1):
            elements.extend([(e,)+u for u in row_labels])
            if e:elements.append((e,)+(0,)*(len(H)-j-1))
        row_labels=elements
    assert len(row_labels)==len(set(row_labels))==len(reference)
    by_label=dict(zip(row_labels,reference))
    reference=[by_label[u]for u in divs(start)]
    # Check all the partial vectors along selected filling paths.
    n=len(reference);D1=fld(start,(1,)*n)
    eps=0
    for z in range(1,max(K)+5):
        prev=fld(start,(z,)*n)
        for i,v in enumerate(reference):
            cur=fld(start,(z+1,)*(i+1)+(z,)*(n-1-i))
            error=Q(v[min(len(v),z)-1],h.W)-(cur-prev)/(1-D1)
            assert error>=0,(i,prev,cur,error)
            eps=max(eps,error);prev=cur
    print(H,K,start,'entries',n*(max(K)+4),'largest excess',float(eps),flush=True)
for x in [
 ((3,2,2,1),(1,1,2,4),1),
 ((3,3,1,2,1),(1,2,2,4,4),1),
 ((4,2,1,2,2,1),(1,1,3,4,5,8),2),
 ((3,2,2,1,1,2),(1,1,2,4,6,8),1)]:
    test(*x)
