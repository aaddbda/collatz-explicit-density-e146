"""Screenshot review. Integer counts and rational inequalities only."""
from math import comb
from fractions import Fraction as F

tests=0
for d in range(4):
    equal=zero=0
    for t in range(1,60):
        costs={}
        def visit(x, left, cost):
            if not left:
                costs[x]=min(cost,costs.get(x,26))
                return
            for a in range(1,27-left-cost):
                y,r=divmod((x<<a)-1,3)
                if not r:
                    visit(y,left-1,cost+a)
        visit(t,d,0)
        for B in range(26):
            count=sum(v<=B for v in costs.values())
            cap=comb((B+d)//2,d)
            assert count<=cap
            equal+=count==cap
            zero+=count==cap==0
            tests+=1
    print("depth, equality, zero equality, positive equality:",d,equal,zero,equal-zero)
print("cases:",tests)
mean=3**8*(F(617014680840434,2**62)-F(1,20000000))*(F(199,200)-F(1,2**592))
mu=F(8731,10000)
theta=F(6,7)+F(1,2**28)
assert mean>mu+F(5,10**6)
print("mean bound, margin:",float(mean), float(mean-mu))
q=(1668728*101**9853+100**9853-1)//100**9853
H=(2**350-66195)//4
assert q>=308 and H<2**348
assert 4*2**185*(q+1)+66195<=2**350
assert (H+1)*2**113*4000 < 3**300
assert mu-theta-F(1,64)>F(1,4000)
for t in range(1,500):
    if t%3:
        for h in range(6):
            for coefficient in (3,4):
                a0=66190+coefficient*h
                assert sum(pow(2,a,9)*t%9==4 for a in range(a0,a0+6))==1
print("prefix and variable-depth arithmetic passed. No routing assertion tested.")
