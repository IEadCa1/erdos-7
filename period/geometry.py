# A position is a flattened cell (row*4+column), a row for a pure 3-power,
# or a column for a pure 5-power. Always charge the class 15 before the others.
from itertools import product

def order(a,b):
    labels=[]
    for d,i,j in [(15,1,1),(27,3,0),(25,0,2),(45,2,1),(75,1,2),
                  (135,3,1),(125,0,3),(81,4,0),(375,1,3),(405,4,1),
                  (243,5,0),(625,0,4),(1215,5,1)]:
        if i<=a and j<=b:labels.append(d)
    return labels

def children(a,b,loc):
    labels=order(a,b)
    if not loc:return [0,1]
    k=max([0]+[v%4 for d,v in zip(labels,loc) if d not in (15,27,81,243)])
    cols=list(range(min(4,k+2)))
    d=labels[len(loc)]
    if d in (27,81,243):return [0,1]
    if d in (25,125,625):return cols
    return [r*4+c for r in range(2) for c in cols if r*4+c!=loc[0]*4]

def surfaces(a,b,loc):
    labels=order(a,b)
    mx,my=3**a,5**b
    x=[2*mx//9]*4+[3*mx//9]*4
    y=[my//5]*8
    extra_x=sum(mx//3**i for i in range(3,a+1))
    extra_y=sum(my//5**i for i in range(2,b+1))
    budget=(mx-1)*(my-1)//8
    for p,s in zip(labels,loc):
        if p in (27,81,243):
            cut=mx//p
            extra_x-=cut
            for j in range(4*s,4*s+4):x[j]-=cut
        elif p in (25,125,625):
            cut=my//p
            extra_y-=cut
            for j in (s,s+4):y[j]-=cut
        else:
            budget-=mx*my//p
            if p==15:x[s*4]=0
            elif p%25==0:y[s]-=my*3//p
            else:x[s]-=mx*5//p
    assert min(budget,extra_x,extra_y)>=0
    all_x=[[max(0,t-extra_x*(i//4==r))for i,t in enumerate(x)]for r in range(2 if extra_x else 1)]
    all_y=[[t-extra_y*(i%4==c)for i,t in enumerate(y)]for c in range(4 if extra_y else 1)]
    for sides,N,p,j in [(all_x,mx,3,a),(all_y,my,5,b)]:
        for z in zip(*sides):
            assert min(z)>=0 and not any(min(z)<N//p**k<max(z) for k in range(1,j+1)),(loc,p,z)
    return [(u,v,budget)for u,v in product(all_x,all_y)]
