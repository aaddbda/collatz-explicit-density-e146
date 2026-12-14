"""Actual R114 first-stage leaves. Keep integer witnesses until the last projection."""
import csv
from collections import defaultdict, Counter
from roots import entries
from pathlib import Path
def extend(y):
    a={1:1,4:3,7:2}[y%9]
    for b in (a,a+3,a+6):
        yield (y*4**b-1)//3,b

def peak(A,n):
    # first pass on multiplicities only, no information from output collisions
    counts=Counter()
    for z in A:
        layer=[(1+3*z,0)]
        for _ in range(n):
            layer=[(w,s+b) for y,s in layer for w,b in extend(y)]
        counts.update(s for y,s in layer)
    assert sum(counts.values())==len(A)*3**n
    return min(counts,key=lambda s:(-counts[s],s)),max(counts.values())

def fixed(z,n,s):
    if not n:
        if s==0: yield z
        return
    for y,b in extend(1+3*z):
        if n-1<=s-b<=9*(n-1):
            yield from fixed((y-1)//3,n-1,s-b)

def measure(A,n,s,total,Ds):
    outs=[list(fixed(z,n,s)) for z in A]
    assert sum(map(len,outs))==total
    assert len(set(v for B in outs for v in B))==total
    for D in Ds:
        q=3**D
        seen=Counter()
        single=within=best=0
        rand=0
        for B in outs:
            P=set(v%q for v in B)
            single+=len(P)
            best=max(best,len(P))
            within+=len(P)**2
            seen.update(P)
        C=sum(c*c for c in seen.values())
        cross=C-single
        rand=single**2-within
        yield [D,len(set(z%q for z in A)),single,best,len(seen),cross,C,rand, q*cross/rand if rand else '',q*C/single**2,len(seen)/best,max(seen.values())]
if __name__=='__main__':
    with Path('data.csv').open('w') as file:
        w=csv.writer(file)
        w.writerow('x D0 j E adj m span n s paths D roots N best union cross C pairs rho K gain maxMult'.split())
        for x in range(1,73,6):
            D0=31
            k,A=entries(x,D0)
            for n in (4,6,8,10):
                s,M=peak(A,n)
                for row in measure(A,n,s,M,[6,8,10,12,14,16,20,25,31]):
                    w.writerow([x,D0,*k,len(A),max(A)-min(A),n,s,M,*row])
            print(x,k,len(A),flush=True)
            file.flush()
