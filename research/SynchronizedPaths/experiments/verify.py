"""Second implementation: enumerate by recursive division on actual integers.
Checks the projected statistics and the necessary collision strip."""
import csv
from collections import defaultdict,Counter
from itertools import groupby
from pathlib import Path
from roots import entries
if not __debug__: raise RuntimeError
D=2**167
n=(159*D+999)//1000+250
assert 6*n<D and 11*n<2*D
assert 2**11<3**7 and 3**250>2**396 and 16*(6*n)<2**172
assert 11*D+11*n<2**171
assert (2**350-66195)//4*3+66195+2**171<2**350
print("D",D,"n",n,"6n",6*n,"D-6n",D-6*n)
def rec(y,n,s=0):
    if n==0:
        yield s,(y-1)//3
        return
    for b in range(1,10):
        if y*4**b%9==4:
            yield from rec((y*4**b-1)//3,n-1,s+b)
def check():
    tests=strips=0
    for (x,n),rows in groupby(csv.DictReader(open('data.csv')),lambda r:(int(r['x']),int(r['n']))):
        rows=list(rows)
        k,A=entries(x,31)
        s=int(rows[0]['s'])
        assert s*2<=11*n
        H=Counter()
        outs=[]
        for z in A:
            B=[]
            for t,v in rec(1+3*z,n):
                H[t]+=1
                if t==s:
                    r=4**s*(1+3*z)-3**n*(1+3*v)
                    assert 0<r<4**s
                    B.append(v)
            outs.append(B)
        assert s==min(H,key=lambda t:(-H[t],t))
        assert sum(H.values())==len(A)*3**n and 16*6*n*H[s]>=sum(H.values())
        for row in rows:
            d=int(row['D']); q=3**d
            groups=defaultdict(set)
            for i,B in enumerate(outs):
                for v in B: groups[v%q].add(i)
            sizes=[len(set(v%q for v in B)) for B in outs]
            N=sum(sizes)
            C=sum(len(g)**2 for g in groups.values())
            assert (H[s],N,C,len(groups),max(sizes),C-N,N*N-sum(a*a for a in sizes))==tuple(int(row[t]) for t in ('paths','N','C','union','best','cross','pairs'))
            if 4**s<=3**(d+n+1):assert N==H[s]
            period=3**(d+n)
            for i,z in enumerate(A):
                for j,w in enumerate(A[:i]):
                    r=(4**s*(z-w))%period
                    if 3*min(r,period-r)>=4**s:
                        strips+=1
                        assert not set(v%q for v in outs[i]).intersection(v%q for v in outs[j])
            tests+=1
    assert tests==432
    print('verified cells',tests,'excluded unordered pair instances',strips)
check()
