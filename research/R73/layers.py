"""Measure contributions at the same starts under both upper cutoffs."""
from verify import rows,root,law
import math,csv
from fractions import Fraction as F
rho=law(2)
def layers(x,k,lo):
    # Independent recursive path enumeration, final costs sorted by exponent.
    counts=[0]*(3*k+1)
    def go(y,d,j):
        if not j:
            if d>=lo: counts[d]+=rho.get(y%9,0)
            return
        if y%3:
            for a in range(2 if y%3==1 else 1,3*k-d-j+2,2):
                go(((y<<a)-1)//3,d+a,j-1)
    go(x,0,k)
    return [F(c*3**k,512<<e) for e,c in enumerate(counts)]
print('k,chosen_at,window,index,through_sqrt,through_3k,extra_fraction,peak_e,peak_fraction,e90')
for a,b in zip(rows('wide.csv'),rows('massdp.csv')):
    k=int(a['k']);lo=int(a['lo']);hi=int(a['hi'])
    for tag,r,s,p in [('sqrt',a,'m','i'),('3k',b,'min','idx')]:
        for L in [1,2]:
            i=int(r[p+str(L)])
            v=[sum(t)/L for t in zip(*(layers(root(k,2,i+j),k,lo) for j in range(L)))]
            total=sum(v); part=sum(v[:hi+1])
            assert math.isclose(float(total if tag=='3k' else part),float(r[s+str(L)]),rel_tol=1e-10)
            e90=next(e for e in range(len(v)) if 10*sum(v[:e+1])>=9*total)
            print(k,tag,L,i,float(part),float(total),float(1-part/total),v.index(max(v)),float(max(v)/total),e90,sep=',')
