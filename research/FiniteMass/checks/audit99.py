"""Check R99 identities on reduced parameters. DFTs are diagnostic only."""
import sys,cmath
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from functools import cache
if not __debug__:raise RuntimeError('assertions required')
import audit98 as a

@cache
def roots(n):
    return [cmath.exp(2j*cmath.pi*i/n) for i in range(n)]
def check(x,b,n,k):
    bands=F(0)
    last=[F(1)]
    err=0.
    for s in range(1,k+3):
        m=3**s
        counts=a.law(x,b,n,s)
        z=sum(counts.values())
        p=[F(counts[i],z) for i in range(m)]
        assert [sum(p[i::m//3]) for i in range(m//3)]==last
        e=m*sum(t*t for t in p)-m//3*sum(t*t for t in last)
        # Direct positive-character Fourier transform at every unit frequency.
        R=roots(m)
        terms=[(j,float(v)) for j,v in enumerate(p) if v]
        spec=sum(abs(sum(R[(l*j)%m]*v for j,v in terms))**2 for l in range(m) if l%3)
        err=max(err,abs(spec-float(e)))
        assert err<1e-10 and e>=0
        bands+=e
        last=p
    assert bands==sum((m*v-1)**2 for v in p)/m
    out=a.route(x,b,n,k)
    Z=sum(out.values())
    raw=[F(out[i],Z) for i in range(3**k)]
    assert raw==[9*p[a.logs(m)[4+27*i]] for i in range(3**k)]
    assert sum((3**k*t-1)**2 for t in raw)/3**k<=9*bands
    return err
for a.I,a.J,a.M in [(1,3,9),(2,9,18),(4,12,27)]:
    cases=list(product([0,1,8,9,26,27,80,243,10000],[2,4],[2,3,5],[1,2,3]))
    worst=max(check(*t) for t in cases)
    print('widths',a.I,a.J,a.M,'cases',len(cases),'exact projection, conditioning and energy passed. DFT error < 1e-10')
