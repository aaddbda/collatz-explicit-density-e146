"""Exact finite arithmetic and a small prefix collision check. No routing assertion."""
from math import comb
from fractions import Fraction as F
from collections import Counter
q=(1668728*101**9853+100**9853-1)//100**9853
H=(2**350-66195)//4
assert 2**162<q<2**163 and H<2**348
assert q*2**186 > H and q*2**185 < H
# (35), (36) with constants >=1. For A=1 the common threshold needs D>80.
# exp(1) < 68/25 by bounding the remainder after 5 terms.
assert sum(F(1,[1,1,2,6,24,120][i]) for i in range(6))+F(7,6*720)<F(68,25)
assert F(68,25)**160+1<10**70
assert 48*80==3840 and 2**350<2**3840
assert 2**350<10**110
print('q',q,'H',H)
# p=511/512. Prove 3^p/(2^(1+p)-1) < 4095/4096 by rational enclosure.
def root(a):
    lo,hi=0,4*10**12
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**512 <= a**511 * 10**(12*512): lo=mid
        else: hi=mid
    return F(lo,10**12), F(hi,10**12)
ratio=root(3)[1]/(2*root(2)[0]-1)
assert ratio<F(4095,4096)
print('moment ratio upper bound',float(ratio))
# 2^24 <= Q <= 2^350, r=floor(17Q/20), Dr,Ds <=129 sqrt(Q)
assert F(17,10)-F(2,2**24)-F(64,2**12)>F(8,5)
assert 2**8>3**5
assert 512*3*8192*129**2<2**38
assert 2*(4*F(1,2**512)+F(1,2**499))<F(1,2**497)
# Numeric test scale; a local estimate, not the full block induction.
N=2**336
Q=N+q
assert Q<2**337 and 10*N>=9*Q and 4*N+66195<2**350
assert 2**19*2**169*F(1,2**390)+F(1,2**497)<F(1,2**201)
# Even optimistic normalized discount (10 K / ell)^A is too large at ell=Q-r.
ell=Q-17*Q//20
assert 10*q*2**168>ell
assert 168*21193<357*10000
print('test depth',N,'suffix depth',ell)
# Prefix beta=sum 3^(i-1)/2^S_i. Fixed d, distinct integer numerators.
cases=words=0
for level in range(1,8):
    M=3**level
    for r in range(1,level+1):
        for d in range(max(r,(M-1).bit_length()),17):
            nums=set()
            def rec(i,left,num):
                if i==r:
                    assert left==0 and num not in nums
                    nums.add(num)
                    return
                for a in ([left] if i==r-1 else range(1,left-(r-i-1)+1)):
                    rec(i+1,left-a,(num<<a)+3**i)
            rec(0,d,0)
            assert len(nums)==comb(d-1,r-1)
            counts=Counter((max(0,(v-1).bit_length()-d),v%M) for v in nums)
            for (j,z),cnt in counts.items():
                assert M*cnt <= (2**j+1)*2**d
            cases+=1
            words+=len(nums)
print('collision check: parameter triples',cases,'words',words)
