"""Upper bound from the rotation condition alone in its injective range."""
import csv
from experiment import fixed
from roots import entries
from itertools import groupby
for (x,n),rows in groupby(csv.DictReader(open('data.csv')),lambda r:(int(r['x']),int(r['n']))):
    rows=list(rows)
    s=int(rows[0]['s'])
    assert 3*n<=s and 2*s<=11*n
    if n>6: continue
    k,A=entries(x,31)
    B=[list(fixed(z,n,s)) for z in A]
    m=sum(map(len,B))
    d=1
    while 3**(n+d)<4**s:d+=1
    L=(3*3**(d+n)+4**s-1)//4**s
    G=m
    for i,z in enumerate(A):
        for j,w in enumerate(A[:i]):
            r=4**s*(z-w)%3**(n+d)
            if 3*min(r,3**(n+d)-r)<4**s:
                G+=2*min(len(B[i]),len(B[j]))
    assert G*L*3**n>=m*m
    outputs=[v%3**d for b in B for v in b]
    from collections import Counter
    C=sum(t*t for t in Counter(outputs).values())
    assert all(len(set(v%3**d for v in b))==len(b) for b in B)
    assert C<=G
    print(x,n,s,d,len(A),m,G,C)
