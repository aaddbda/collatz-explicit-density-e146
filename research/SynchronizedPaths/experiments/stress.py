"""Contiguous launch inputs, independent common-clock selection, raw counts."""
import csv
from collections import Counter
from roots import entries
if not __debug__:raise RuntimeError
def walk(z,n):
    layer=[(1+3*z,0)]
    for _ in range(n):
        layer=[((y*4**b-1)//3,t+b) for y,t in layer for b in range(1,10) if y*4**b%9==4]
    return [(t,(y-1)//3) for y,t in layer]
n=8
with open('stress.csv','w') as out:
    writer=csv.writer(out)
    writer.writerow('x m s D raw within cross rawK ratio gain union best'.split())
    for i in range(243):
        x=1+6*i
        _,A=entries(x,29)
        paths=[walk(z,n) for z in A]
        H=Counter(t for B in paths for t,v in B if 3*n<=t<=11*n//2)
        s=min(H,key=lambda t:(-H[t],t))
        raw=H[s]
        for d in (8,10,12,14):
            q=3**d
            P=[Counter(v%q for t,v in B if t==s) for B in paths]
            U=Counter()
            for g in P: U.update(g)
            diag=sum(c*c for g in P for c in g.values())
            C=sum(c*c for c in U.values())
            pair=raw**2-sum(g.total()**2 for g in P)
            best=max(map(len,P))
            writer.writerow([x,len(A),s,d,raw,diag,C-diag,q*C/raw**2,q*(C-diag)/pair if pair else '',len(U)/best,len(U),best])
rows=list(csv.DictReader(open("stress.csv")))
for d in (8,10,12,14):
    R=[v for v in rows if int(v['D'])==d]
    assert len(R)==243
    print('D',d,'min m',min(int(v['m']) for v in R),'max m',max(int(v['m']) for v in R),'multi',sum(bool(v['ratio']) for v in R))
    for key in ('rawK','ratio','gain'):
        a=[(float(v[key]),int(v['x'])) for v in R if v[key]]
        print(key,'min,median,max (value,x)',min(a),sorted(a)[len(a)//2],max(a))
