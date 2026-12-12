"""Compare independent methods, reconstruct all support worst starts, verify selected weighted minima."""
from functools import lru_cache
from fractions import Fraction as F
import csv,math
from pathlib import Path
def rows(path):
    with open(path) as f:return list(csv.DictReader(f))
@lru_cache(None)
def law(n):
    # n geometric letters folded by prepending instead of appending.
    m=3**n
    sm=2*n+5
    from collections import Counter
    dist=Counter({(0,0):1})
    for j in range(n):
        nxt=Counter()
        for (z,s),cnt in dist.items():
            for a in range(1,sm-s-(n-j-1)+1):
                nxt[((1+3*z)*pow(2,-a,m))%m,s+a]+=cnt
        dist=nxt
    rho=Counter()
    for (z,s),cnt in dist.items():rho[z]+=cnt*m<<(sm-s)
    return {z:v for z,v in rho.items() if 2*v>=1<<sm}
def root(k,n,i):
    m=3**(k+n+1)
    return ((4*pow(64,i,m))%m-1)//3
def feasible(x,k,n,lo,hi):
    rho=law(n)
    def go(y,l,d):
        if l==0:return d>=lo and y%base in rho
        if y%3==0:return False
        for a in range(2 if y%3==1 else 1,hi-d-l+2,2):
            if go(((y<<a)-1)//3,l-1,d+a):return True
        return False
    base=3**n
    return go(x,k,0)
def exact(x,k,n,lo,hi,cap):
    rho=law(n)
    base=3**n
    def go(y,l,d):
        if l==0:
            if d<lo or (x-cap)<<d>y*3**k:return 0
            return rho.get(y%base,0)<<(hi-d)
        if y%3==0:return 0
        return sum(go(((y<<a)-1)//3,l-1,d+a) for a in range(2 if y%3==1 else 1,hi-d-l+2,2))
    return F(go(x,k,0)*3**k,1<<(hi+2*n+5))
dct={}
def fields(d):
    return tuple(map(int,[d[s] for s in ['k','N','lo','hi']]))
def add(d):
    k,n,lo,hi=fields(d)
    u=int(d['required_hi'])
    assert lo<=u<64 and (int(d['zeros'])==0)==(hi>=u)
    P=3**(k+n-1)
    assert P==int(d['period'])
    l,i=int(d['longest']),int(d['index'])
    if l:
        for j in range(i-1,i+l+1):
            assert feasible(root(k,n,j%P),k,n,lo,hi)==(j==i-1 or j==i+l)
    dct[k,n,lo,hi]=d
for d in rows('support.csv'):add(d)
ref=Path('../R72_review/cross.txt').read_text().splitlines()
cross=matches=checks=0
for d in rows('results.csv')+rows('extra.csv'):
    k,n,lo,hi=fields(d)
    if (k,n,lo,hi) in dct:
        matches+=1
        assert all(d[s]==dct[k,n,lo,hi][s] for s in ('zeros','longest','period'))
    if k==10 and hi==24 and lo in (20,21) and d['cap']=='16':
        header=f'N q k cap e-range period {n} 1 10 16 {lo} 24 '
        z=next(i for i,line in enumerate(ref) if line.startswith(header))
        assert d['zeros']==ref[z+1].split()[-1]
        for line in ref[z+2:z+9]:
            a=line.split()
            assert math.isclose(float(a[4]),float(d['m'+a[1]]),rel_tol=1e-10)
            assert a[-1]==d['i'+a[1]]
        cross+=1
    if k in (8,10,12,14,15) and n==2 and lo==2*k and hi==lo+4:
        for L in (1,2,4,8):
            i=int(d['i'+str(L)])
            val=sum(exact(root(k,n,i+j),k,n,lo,hi,int(d['cap'])) for j in range(L))/L
            assert math.isclose(val,float(d['m'+str(L)]),rel_tol=1e-10)
            checks+=1
print('support rows',len(dct),'positive-length zero runs checked',sum(int(d['longest'])>0 for d in dct.values()))
print('matched weighted scans',matches,'prior cross-checks',cross,'window witnesses',checks)
