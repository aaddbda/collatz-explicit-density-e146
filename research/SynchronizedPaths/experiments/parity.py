"""A necessary 2-adic condition on the integer wrap count, not on residues alone."""
from roots import entries
from experiment import fixed
from collections import defaultdict
import csv
def val(k):
    k=abs(k)
    assert k
    return (k&-k).bit_length()-1
out=open("parity.csv","w")
writer=csv.writer(out)
writer.writerow("x n s D pairs near evenVal real collisions G H C".split())
for row in csv.DictReader(open('data.csv')):
    if int(row['D'])!=31: continue
    x,n,s=map(int,(row['x'],row['n'],row['s']))
    if n>6:continue
    _,A=entries(x,31)
    B=[list(fixed(z,n,s)) for z in A]
    d=1
    while 3**(n+d)<4**s:d+=1
    Q=3**d
    g=h=c=sum(map(len,B))
    tests=near=even=real=collisions=0
    for i,z in enumerate(A):
        for j,w in enumerate(A[:i]):
            tests+=1
            left={v%Q:v for v in B[i]}
            right={v%Q:v for v in B[j]}
            assert len(left)==len(B[i]) and len(right)==len(B[j])
            overlap=left.keys()&right.keys()
            if overlap:real+=1
            collisions+=len(overlap)
            c+=2*len(overlap)
            T=3**n*Q
            k=(4**s*(z-w)+T//2)//T
            if 3*abs(4**s*(z-w)-T*k)>=4**s or k==0:
                assert not overlap
                continue
            near+=1
            g+=2*min(len(left),len(right))
            assert k<4**s
            if val(k)<2 or val(k)%2:
                assert not overlap
                continue
            even+=1
            h+=2*min(len(left),len(right))
            for v in overlap:assert left[v]-right[v]==Q*k
    writer.writerow([x,n,s,d,tests,near,even,real,collisions,g,h,c])
out.close()
rows=list(csv.DictReader(open('parity.csv')))
for k in 'pairs near evenVal real collisions G H C'.split():
    print(k,sum(int(r[k]) for r in rows))
# Independently check all nonzero wrap differences at more congested projections.
for n in (4,6,8):
    count=0
    hist=defaultdict(int)
    for r in csv.DictReader(open('data.csv')):
        if int(r['D'])!=8 or int(r['n'])!=n:continue
        x,s=int(r['x']),int(r['s'])
        _,A=entries(x,31)
        Q=3**8
        bins=defaultdict(list)
        for z in A:
            for v in fixed(z,n,s):
                for w in bins[v%Q]:
                    k=(v-w)//Q
                    assert k and abs(k)<4**s
                    t=val(k)
                    assert t>=2 and t%2==0
                    hist[t]+=1
                    count+=1
                bins[v%Q].append(v)
    print('n',n,'pairs',count,'v2',sorted(hist.items()))
