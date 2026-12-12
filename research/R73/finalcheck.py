from verify import *
from math import comb
from pathlib import Path
dps=rows('massdp.csv')
ref=list(csv.DictReader(open('reference.csv'),fieldnames=list(rows('results.csv')[0])))
for a,b in zip(dps,ref):
    for s in ['mean','median','p01','p99','period']:
        assert math.isclose(float(a[s]),float(b[s]),rel_tol=1e-10)
    for L in ['1','2','64','1024']:
        assert math.isclose(float(a['min'+L]),float(b['m'+L]),rel_tol=1e-10)
        assert a['idx'+L]==b['i'+L]
assert len(ref)==3 and len(dps)==7
for a in dps+rows('wide.csv'):
    k,lo,hi=map(int,[a['k'],a['lo'],a['hi']])
    assert lo==(3**(k+3)-1).bit_length()
    raw=sum(F(comb(e-j-1,k-2),1<<e) for e in range(lo,hi+1) for j in range(2,e-k+2,2))
    assert math.isclose(float(3*raw*sum(law(2).values())/(9*512)),float(a['mean']),rel_tol=1e-10)
    if 'min1' in a:
        for l in (1,2):
            i=int(a['idx'+str(l)])
            x=sum(exact(root(k,2,i+s),k,2,lo,hi,2**24) for s in range(l))/l
            assert math.isclose(x,float(a['min'+str(l)]),rel_tol=1e-10)
print('cross-algorithm full rows 3, theoretical means 14, broad-window witnesses 14')
print('unique weighted settings',len(set(fields(a)+(int(a['cap']),) for a in rows('results.csv')+rows('extra.csv')+rows('wide.csv'))|{(int(a['k']),2,int(a['lo']),int(a['hi']),2**24) for a in dps}))
