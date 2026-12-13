"""Exact small-scale check of the remaining comparison, no floating point FFT."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
if not __debug__: raise RuntimeError("assertions required")
I,J,M=3,6,9
@cache
def tri(m):
    return Counter(a+b for a,b in product(range(m),repeat=2))
@cache
def logs(q):
    return {pow(4,i,3*q):i for i in range(q)}
def anchor(x):
    a,=[j for j in range(1,10) if pow(4,j,27)*(1+3*x)%27==4]
    return a
def route(x,b,n,h):
    # Block-conditioned route in the original integer coordinates.
    p=Counter()
    for i,c in tri(I).items():
        p[(4**(anchor(x)+9*i)*(1+3*x)-4)//27%3**(h+n+1)]+=c
    for step in range(n):
        q,m=(9,M) if step==n-1 else (3,J)
        t,f=(1,4) if step else ((1,16) if b==2 else (3,32))
        out=Counter()
        for v,c in p.items():
            y=1+3*(t+f*v)
            for a,d in product(range(m//q),range(m)):
                start=q*a+d
                j,=[i for i in range(start,start+q) if pow(4,i,3*q)*y%(3*q)==4]
                out[(4**j*y-4)//(3*q)%3**(h if q==9 else h+n-step)]+=c
        p=out
    return p
def law(x,b,n,s):
    # R98 integer weights. The last mod-9 filter is omitted.
    w=(4**anchor(x)*(1+3*x)-4)//27
    A,B=(16*(4+27*w),28) if b==2 else (32*(4+27*w),38)
    q=3**(s+n-1)
    p=Counter()
    for i,c in tri(I).items():
        v=logs(q)[(A*4**(9*i)-B)//9%(3*q)]
        for j,d in tri(J if n>1 else M).items():p[(v+j)%q]+=c*d
    for step in range(1,n):
        q//=3
        out=Counter()
        for v,c in p.items():
            if v%3!=1:continue
            a=logs(q)[((16*pow(4,v-1,9*q)-4)%(9*q))//3]
            for j,d in tri(J if step<n-1 else M).items():out[(a+j)%q]+=3*c*d
        p=out
    assert sum(p.values())==I**2*J**(2*(n-1))*M**2
    return p
def energy(p,q):
    return F(q*sum(v*v for v in p.values()),sum(p.values())**2)-1
def test(x,b,n,h):
    last=Counter({0:I**2*J**(2*(n-1))*M**2})
    total=0
    for s in range(1,h+3):
        q=3**s
        p=law(x,b,n,s)
        coarse=Counter()
        for i,c in p.items():coarse[i%(q//3)]+=c
        assert coarse==last
        band=energy(p,q)-energy(last,q//3)
        assert band>=0 and (s>2 or band==0)
        if 3*I<=q and J<=q and 3*M<=q:
            assert band<=F(2*q,3*M)*F(3**(n*(s-1)+n*(n-1)//2+2*(n-1)),(I*J**(n-1))**2)
        total+=band
        last=p
    actual=route(x,b,n,h)
    for v in range(3**h):
        assert p[logs(q)[4+27*v]]==3**(n-1)*actual[v]
    assert energy(actual,3**h)<=9*total
    return total>0
cases=list(product(range(27),(2,4),(1,2,3,4),(2,3)))
print('cases',len(cases),'nonzero energy',sum(test(*a) for a in cases))
a=5*3**212
j=17*3**213
m=3**215
total=0
for k in range(215,410):
    d=F(3**(k+18),a*a)
    for i in reversed(range(k,k+18)):d*=F(3**(i+2),j*j)
    bound=F(2*3**k,m)*d
    assert bound==F(2*3**80,25*17**36*3**(20*(409-k)))
    total+=bound
assert 9*total<F(54,10**8)
print('bands',195,'sum',float(total),'times nine',float(9*total))
