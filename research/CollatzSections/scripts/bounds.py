"""Independent integer checks for the fixed-depth obstruction and the schedules."""
from math import comb
from fractions import Fraction as F

def lower(m, d):
    lo, hi = d-1, 3**m+d
    while hi-lo>1:
        q = (lo+hi)//2
        if comb(q,d) >= 3**m:
            hi = q
        else:
            lo = q
    assert comb(hi-1,d)<3**m<=comb(hi,d)
    return 2*hi-d

def check_small():
    # For each depth, count distinct actual endpoints under every cap up to 20.
    tests=0
    for t in range(1,28):
        layer = {(t,0)}
        for d in range(8):
            for b in range(21):
                ys = {y for y,e in layer if e<=b}
                assert len(ys)<=comb((b+d)//2,d)
                tests+=1
            layer = {((x*2**a-1)//3,e+a) for x,e in layer for a in range(1,21-e)
                     if (x*2**a-1)%3==0}
    print('small parity checks',tests)

def start(k):
    return 132358+2*(3**k+10*3**(2*k))

def added(k,n):
    return 132358+2*(3**k+3**(k+n+1))

def schedule(k,pairs):
    m=3*k+1
    value=start(k)
    for u,n in pairs:
        assert u>=3 and 0<=n<u and 2*u+2<=m
        m=2*u+n
        value+=added(u,n)
    return m,value

def fast(D,b):
    assert b>=1 and b+10<=D
    target=2*D-6-b
    if target<=3*(D//2)+1:
        j,total=1,start(D//2)
    else:
        j,total=fast(D-1,2*b)
        k,n=D-5-b,4+b
        assert k>=3 and 0<=n<k and 2*k+2==2*(D-1)-6-2*b and 2*k+n==target
        j+=1
        total+=added(k,n)
    assert b*2**j<=2*(D-10) and total<=24*3**D
    return j,total

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    check_small()
    for m in range(15,2001):
        D=(m+8)//2
        j,total=fast(D,1)
        assert 2*D-7>=m and 2**j<=m and total**2<=1944**2*3**m
    print('uniform schedules',15,2000)
    for k,pairs in [(108,[(161,58)]),(107,[(160,54),(186,30),(200,16),(207,10),
                                            (211,6),(213,4),(214,4),(215,3)])]:
        m,c=schedule(k,pairs)
        d=2+2*len(pairs)
        assert (m,d) in [(380,4),(433,18)]
        assert lower(m,d)<=c<=2**350
        print('m,d,necessary budget,construction fraction',m,d,lower(m,d),float(F(c,2**350)))
    assert c+2**329*start(3)<=2**350
    print('extended fraction',float(F(c+2**329*start(3),2**350)))
