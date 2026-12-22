"""Cross-check the search partition without using the pruning recursion to list heights."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'period'))
import heights as h
from math import prod
M=10**18
# Collect intervals of covered exponent boxes at nodes where a scalar test passes.
boxes=[]
if not __debug__: raise RuntimeError('Keep assertions enabled')
original=h.first
def watch(p):
    v,k=original(p)
    if v<h.W:boxes.append((tuple(p),tuple(k)))
    return v,k
h.first=watch
left=h.profiles(M)
uncaught=set()
for H,K in left:
    uncaught.add(H)
print('boxes, non-scalar',len(boxes),len(uncaught),flush=True)
# Generate all tuples directly by increasing support and last index.
# For each tuple check whether a scalar box or a maximal remaining tuple dominates it.
R=sorted([x for x,k in boxes]+list(uncaught), key=lambda t:sum(t), reverse=True)
lookup={}
for i,H in enumerate(R):
    for j,e in enumerate(H):
        for u in range(1,e+1):
            lookup[(j,u)]=lookup.get((j,u),0)|(1<<i)
tot=0
freq=[]
def enum(x,left,candidates):
    global tot
    j=len(x)
    if x:
        tot+=1
        assert candidates!=0,x
        freq[j-1]+=1
    if j==len(h.P):return
    p=h.P[j];ex=0
    while left>=p:
        left//=p;ex+=1
        enum(x+(ex,),left,candidates&lookup.get((j,ex),0))
freq=[0]*len(h.P)
enum((),M,(1<<len(R))-1)
print('All compressed tuples covered',tot,'counts by support',freq)
