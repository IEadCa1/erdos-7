"""Verify the finite period exclusion, with no third party Python packages."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
from heights import W, up, profiles, initial, prices, period
from geometry import surfaces, children, order

HERE=Path(__file__).resolve().parent
CAP=10**18
MASS_SCALE=10**6
PRICE_SCALE=10**13
INTEGRAL_SCALE=10**14

def witnesses():
    rows=iter((HERE/'weights.txt').read_text().splitlines())
    result={}
    for line in rows:
        a=list(map(int,line.split()))
        h=tuple(a[:-2])
        assert a[-2]==0 and h not in result and a[-1]>0
        tests={}
        for j in range(a[-1]):
            data=list(map(int,next(rows).split()))
            assert len(data)==data[0]+9
            key=tuple(data[1:-8])
            assert key not in tests and 0<=min(data[-8:])<=max(data[-8:])<=MASS_SCALE
            tests[key]=data[-8:]
        result[h]=tests
    return result

def ordered(h,tests):
    a,b=h[:2]
    depth=len(order(a,b))
    def visit(path):
        if path in tests:
            yield path,tests.pop(path)
        else:
            assert len(path)<depth,(h,path)
            options=children(a,b,path)
            assert options
            for q in options:yield from visit(path+(q,))
    yield from visit(())
    assert not tests

def asline(row):
    return ' '.join(map(str,row))+'\n'

def integral(proc,h,k,tests):
    a,b=h[:2]
    dx,dy=3**a,5**b
    K=(a+1)*(b+1)
    each=prices(h,k,start=2)
    cost=[]
    for steps in each:
        row=[0,0]
        accum=0
        for j in range(1,K):
            accum+=steps[min(j,len(steps))-1]
            row.append(up(accum*PRICE_SCALE,W))
        assert 0<=row[-1]<=100*PRICE_SCALE
        cost.append(asline(row))
    domains=[]
    lower=[]
    paths=[]
    for path,wt in ordered(h,tests):
        for x,y,budget in surfaces(a,b,path):
            num=sum(r*c*w for r,c,w in zip(x,y,wt))-budget*MASS_SCALE
            assert num>0
            lower.append(F(num,dx*dy*MASS_SCALE))
            domains.append(asline(x+y+wt))
            paths.append(path)
    proc.stdin.write(asline([a,b,len(domains),len(each)]))
    proc.stdin.writelines(cost)
    proc.stdin.writelines(domains)
    proc.stdin.flush()
    upper=list(map(int,proc.stdout.readline().split()))
    assert len(upper)==len(domains) and min(upper)>=0
    ratios=[F(t,INTEGRAL_SCALE)/mass for t,mass in zip(upper,lower)]
    j=max(range(len(upper)),key=ratios.__getitem__)
    return ratios[j],paths[j],len(domains)

def primary(pair):
    h,k=pair
    return initial(h,k)

def build(exe):
    flags=['-std=c++17','-O3']
    if os.name=='nt':flags.append('-static')
    if not os.environ.get('NO_OMP'):flags.append('-fopenmp')
    subprocess.run([os.environ.get('CXX','g++'),*flags,str(HERE/'shell.cpp'),'-o',str(exe)],check=True)

def run():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    simple=sys.argv[1:]==['--short']
    if sys.argv[1:] and not simple:raise RuntimeError('Optional argument: --short')
    pairs=profiles(10**16 if simple else CAP)
    tests={} if simple else witnesses()
    remaining=[(h,k) for h,k in pairs if h not in tests]
    special=[(h,k) for h,k in pairs if h in tests]
    assert len(special)==len(tests)
    print('Maximal profiles',len(pairs),'two branches',len(remaining),'grid',len(special),flush=True)
    n=max(1,int(os.environ.get('HEIGHT_WORKERS','4')))
    with ProcessPoolExecutor(max_workers=n) as pool:
        vals=list(pool.map(primary,remaining,chunksize=4))
    worst=max(vals)
    print('Two branches: maximum upper bound in units of 10^-12:',up(worst.numerator*10**12,worst.denominator),flush=True)
    assert worst<1
    if simple:
        print('PASS Q > 10^16')
        return
    os.environ.setdefault('OMP_NUM_THREADS','6')
    jobs=0;longest=(F(0),(),())
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/('shell.exe' if os.name=='nt' else 'shell')
        build(exe)
        with subprocess.Popen([str(exe)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
            try:
                for i,(h,k) in enumerate(special):
                    value,path,n0=integral(proc,h,k,tests.pop(h))
                    jobs+=n0
                    longest=max(longest,(value,h,path))
                    assert value<1,(i,period(h),h,k,path,value)
                    if i%5==0 or i==len(special)-1:
                        print(i+1,'/',len(special),'grid profiles,',jobs,'vertices',flush=True)
            finally:
                proc.stdin.close()
            assert proc.wait()==0
    assert not tests
    x,h,path=longest
    print('Grid: maximum upper bound in units of 10^-12:',up(x.numerator*10**12,x.denominator),h,path)
    print('PASS Q > 10^18')

if __name__=='__main__':
    run()
