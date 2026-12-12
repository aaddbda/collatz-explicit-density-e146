"""Exercise the shift criterion with exact finite word measures. No asymptotic extrapolation."""
from collections import Counter
from fractions import Fraction as F
for n in [3,5,7,9]:
    base=3**n
    M=3*base
    max_s=2*n+5
    counts=Counter({(0,0):1})
    for i in range(n):
        nxt=Counter()
        for (d,z),w in counts.items():
            for s in range(d+1,max_s-(n-i-1)+1):
                nxt[s,(z+3**i*pow(2,-s,M))%M]+=w
        counts=nxt
    # Scale mass by 2^max_s and errors by an additional factor 3.
    coarse=Counter()
    for (s,z),v in counts.items():
        coarse[s,z%base]+=v
    error=mass=0
    for (s,z),v in coarse.items():
        mass+=v<<(max_s-s)
        error+=sum(abs(3*counts[s,z+b*base]-v) for b in range(3))<<(max_s-s)
    J=F(error,3<<max_s)
    # x=1. Select all unit endpoints in the one-edge traversal, then remove
    # the heaviest natural residue fiber to give nonconstant prefix density.
    weights=Counter()
    for (s,z),v in coarse.items():
        weights[z]+=v<<(max_s-s)
    ban=max(weights,key=weights.get)
    support={((pow(2,2*a,3*M)-1)//3)%M for a in range(1,M+1)}
    support={y for y in support if y%3 and y%base!=ban}
    assert len(support)==2*base-3
    eta_over_lambda=F(mass-weights[ban],1<<max_s)
    reachable={((y-z)//base*pow(2,s,3))%3 for s,z in counts for y in
               (z%base+k*base for k in range(3)) if y in support}
    assert eta_over_lambda>J/2 and len(reachable)==3
    print(n,'eta/Lambda',round(float(eta_over_lambda),6),'J',round(float(J),6),'full J',eta_over_lambda>J,'half J',eta_over_lambda>J/2,'reached',sorted(reachable))
