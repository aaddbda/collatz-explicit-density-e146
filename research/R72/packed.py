"""Exact packing test at depth k=5Q on a small, non-exhaustive set of odd units."""
from collections import Counter
from fractions import Fraction as F
from itertools import islice,count
from functools import lru_cache

@lru_cache(None)
def offsets(n,D):
    if not n:return ((0,0),)
    return tuple((d+a,(u<<a)+3**(n-1)) for d,u in offsets(n-1,D-1)
                 for a in range(1,D-d+1))

def run(n,q):
    Q=n+q
    k=5*Q
    M,m=3**Q,3**n
    h=3**k
    lo=(h*M-1).bit_length()
    hi=2*k+4
    smax=2*n+5
    base=1<<smax
    rho=Counter()
    for s,z in offsets(n,smax):
        rho[z*pow(2,-s,m)%m]+=m<<(smax-s)
    C=16
    histcap=(hi-lo+1)*(C+1)
    roots=list(islice((i for i in count(1,2) if i%3),48))
    values=[]
    for x in roots:
        bucket=Counter()
        def visit(j,y,d):
            if j==k:
                if d>=lo:bucket[d,y%M]+=1
                return
            if y%3==0:return
            for a in range(2 if y%3==1 else 1,hi-d-(k-j-1)+1,2):
                z=(y<<a)//3
                if ((x-C)<<(d+a))>z*3**(j+1):continue
                visit(j+1,z,d+a)
        visit(0,x,0)
        wg=Counter()
        for (e,y),ct in bucket.items():
            assert h*M*ct<=(C+1)<<e
            wg[y]+=ct*h<<(hi-e)
        assert all(M*v<=histcap<<hi for v in wg.values())
        mass=sum(v*rho[y%m] for y,v in wg.items() if 2*rho[y%m]>=base)
        p2=sum(rho[y%m]**2 for y in wg)
        assert mass*base*M<=2*histcap*p2*(1<<hi)
        # Weighted Cauchy certificate using only paths with rho>=1/2.
        collision=sum(v*v for y,v in wg.items() if 2*rho[y%m]>=base)
        assert mass**2<=p2*collision
        values.append((F(mass,base<<hi),F(p2,M*base**2),
                       F(mass**2,M*base**2*max(1,collision)),x))
    print('N q k totals roots',n,q,k,(lo,hi),len(roots),'zero mass',sum(v[0]==0 for v in values))
    for i,label in enumerate(['T','P2','Cauchy']):
        a=sorted((v[i],v[-1]) for v in values)
        print(label,'minimum',float(a[0][0]),'at',a[0][1],'upper median',float(a[len(a)//2][0]))
if __name__=='__main__':
    for n in [2,3,4]:run(n,1)
