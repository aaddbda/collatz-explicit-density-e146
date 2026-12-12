"""Exact integer tests, all positive odd unit root classes mod 3^(N+q+k).
Word law truncated at total s<=2N+5, prefix budget <=b and depth 0..k.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import sys

def run(N,q,k,b):
    m,T=3**N,3**q
    M=m*T
    S=2*N+5
    H=1<<S
    # Integer numerator 2^s beta and exact count.
    @lru_cache(None)
    def words(n,d):
        if not n:return ((0,0),)
        return tuple((s+a,(z<<a)+3**(n-1)) for s,z in words(n-1,d-1)
                     for a in range(1,d-s+1))
    A=[0]*M
    g=[[0]*M for _ in range(T)]
    coarse=[0]*m
    slices=Counter()
    for s,z in words(N,S):
        inv=pow(2,-s,M)
        h=1<<(S-s)
        coarse[z*inv%m]+=h
        slices[s,z*inv%M]+=h
        for a in range(T):g[a][(z+m*a)*inv%M]+=h
    for y in range(M): A[y]=coarse[y%m]
    # A/(H*T) is the flat mass; each g/(H) is the shifted mass.
    J2=sum(max(0,T*slices[s,y]-sum(slices[s,v] for v in range(y%m,M,m)))
           for s,y in list(slices))
    D=max(sum(abs(T*v-z) for v,z in zip(row,A))//2 for row in g)
    R=max(sum((T*v-z)**2 for v,z in zip(row,A)) for row in g)
    assert D<=J2
    # Legal prefix words indexed by their required start mod 3^j.
    by=[{} for _ in range(k+1)]
    for j in range(k+1):
        for e,z in words(j,b):
            by[j].setdefault(z*pow(2,-e,3**j)%3**j,[]).append((e,z))
    count=0
    missing=[]
    passes=[0]*5
    mins=[None]*4
    for x in range(1,M*3**k):
        if x%3==0: continue
        count+=1
        w=Counter()
        for j in range(k+1):
            for e,z in by[j].get(x%3**j,()):
                y=((x<<e)-z)//3**j%M
                w[y]+=3**j<<(b-e)
        p=sum(A[y] for y in w)
        p2=sum(A[y]**2 for y in w)
        overlap=sum(A[y]*v for y,v in w.items())
        coll=sum(v*v for v in w.values())
        assert overlap**2<=coll*p2
        hits=all(any(row[y] for y in w) for row in g)
        if not hits:missing.append((x,[a for a,row in enumerate(g) if not any(row[y] for y in w)]))
        flags=[p>J2,p>D,p2>R,overlap**2>coll*R,hits]
        assert hits or not any(flags[:4])
        for i,f in enumerate(flags):passes[i]+=f
        for i,(num,den) in enumerate([(p,H*T),(p2*M,(H*T)**2),
                                      (overlap**2*M,coll*(H*T)**2),(len(w),M)]):
            if mins[i] is None or num*mins[i][1]<mins[i][0]*den:mins[i]=(num,den,x)
    print(f'N={N} q={q} k={k} b={b} roots={count} J/2={J2/(H*T):.6f} TV={D/(H*T):.6f} R={M*R/(H*T)**2:.6f}')
    if missing: print("missing root classes and targets:",missing)
    print('passes joint shifted squared geometric actual:',*passes)
    print('minima P P2 geometric support (value@root):',*(f'{n/d:.7g}@{x}' for n,d,x in mins),flush=True)

if __name__=='__main__':
    if len(sys.argv)>1:run(*map(int,sys.argv[1:]))
    else:
        for n,q in [(2,1),(3,1),(4,1),(4,2),(5,1)]:
            for b in (8,12,16):run(n,q,3,b)
