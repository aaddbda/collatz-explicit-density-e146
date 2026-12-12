"""Construct two bounded exponent pairs landing in any requested class mod 3^(3k+1)."""
from functools import cache
from random import Random

import argparse
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--k", type=int, default=109)
k = parser.parse_args().k if __name__ == "__main__" else 109
if k < 3:
    parser.error("k must be at least 3")
M = 3**(3*k+1)
H = 3**k
D = H//3
K = H**2//3
P = 9*H
B = 2**350

def seed_exp(t):
    assert t%3 != 0
    return 66178 if t%3==1 else 66179

def inverse_mod(t,e,m):
    u=(pow(2,e,3*m)*t)%(3*m)
    assert u%3==1
    return (u-1)//3

@cache
def log_tables(m):
    # 4 generates the units congruent to 1 mod 3 in Z/(3m).
    place=1
    tables=[]
    while place<m:
        radix=min(243,m//place)
        small=3*place*radix
        step=pow(4,place,3*m)
        v=1
        lookup={}
        for digit in range(radix):
            lookup[v%small]=digit,pow(v,-1,3*m)
            v=v*step%(3*m)
        assert len(lookup)==radix
        tables.append((place,small,lookup))
        place*=radix
    return tables

def phase(t,r,m):
    value=(3*r+1)*pow(pow(2,seed_exp(t),3*m)*t,-1,3*m)%(3*m)
    index=0
    for place,small,lookup in log_tables(m):
        digit,undo=lookup[value%small]
        index+=place*digit
        value=value*undo%(3*m)
    assert value==1 and inverse_mod(t,seed_exp(t)+2*index,m)==r
    return index

N=3*M
A=pow(4,H,N)
T=pow(4,D,N)
C=(pow(4,H,3*N)-1)//3
L=(pow(4,K,N)-1)//H**2
assert N==9*H**3 and K*P==M and P*D==9*K
assert C%H==0 and (T-1)%H==0 and (A-1)%H==0
X=C//H*pow((T-A)//H,-1,H)%H
assert X%3 and ((T-A)*X-C)%H**2==0
limit = 132358+2*(H+10*H**2)
assert limit == 132358+2*(H+P*H+3*K)
assert k > 109 or limit < B

def witnesses(t, r):
    """Return the two exponent pairs. Never materialize 2**a."""
    v = phase(t, X, H)
    x = inverse_mod(t, seed_exp(t)+2*v, N)
    u = phase(x, r, M)
    c, d = C//H, (T-1)//H
    assert (3*c*x+c-d*x) % H == 0
    e = (3*c*x+c-d*x)//H
    alpha = 3*c*(3*c*x+c)-d*d*x

    def residual(j, z):
        return (2*j*e+j*(j-1)*alpha-j*(j-1)*(j-2)*D*d**3*x
                -2*L*x*z*(1+j*H*d))

    pairs = []
    for root in range(3):
        if (2*alpha*root + 2*e-alpha) % 3 == 0:
            continue
        digit = residual(root, 0)*pow(2*L*x, -1, 3) % 3
        delta = (u-P*D-K*digit) % (3*K)
        z = ((u-P*D-delta)//K) % P
        j, m = root, 3
        assert residual(j, z) % m == 0
        while m < P:
            hits = [k for k in (j, j+m, j+2*m) if residual(k, z) % (3*m) == 0]
            j, = hits
            m *= 3
        w = delta+(P-j)*D
        a = seed_exp(t)+2*(v+j*H)
        mid = inverse_mod(t, a, N)
        b = seed_exp(mid)+2*w
        assert mid == x*pow(4, j*D+K*z, N) % N
        assert 66180 <= a+b < limit and inverse_mod(mid, b, M) == r
        assert (pow(2, a+b, 9*M)*t-pow(2, b, 9*M)-3-9*r) % (9*M) == 0
        pairs.append((a, b))
    assert len(pairs) == 2 and pairs[0][0] != pairs[1][0]
    return pairs

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    from fractions import Fraction as F
    from hashlib import sha256
    from json import dumps
    assert 66179 + 2*(3**220-1) <= B
    assert B + 66179 + 2*6561 < 3**221
    assert 6561*(F(617014680840434, 2**62)-F(1,20000000))*(F(199,200)-F(1,2**592)) > F(8731,10000)
    assert 344*9853**2*100*F(101,100)**4927 < 2**113
    assert F(8731,10000)-F(6,7)-F(1,2**28)-F(2**113,3**212) > F(1,64)
    assert max(5+2**352+B,212+3*B) <= 2**353
    gap = F(8731,10000)-F(6,7)-F(1,2**28)-F(1,64)
    assert F(2**113,3**79) < gap < F(2**113,3**78)
    tower = 2**353
    max3 = min(tower-5-2**352,(tower-212)//3)
    max_exact = min(tower-5-2**352,11*(tower-212)//25)
    assert B < 66179+2*(3**221-1) <= max3 < max_exact < 66179+2*(3**222-1)
    print("k =", k, "endpoint digits =", 3*k+1)
    rng = Random(6501)
    ts = [1,2,4,3*M-1,9*M+1]+[3*rng.randrange(9*M)+rng.choice([1,2]) for _ in range(30)]
    rs = [0,1,6275,M-1]+[rng.randrange(M) for _ in range(8)]
    pairs = [witnesses(t,r) for t in ts for r in rs]
    print(len(pairs), "instances, two paths per instance")
    print("SHA256 of compact JSON exponent pairs", sha256(dumps(pairs,separators=(',',':')).encode()).hexdigest())
    print("t=1, residue 6275, exponents", witnesses(1,6275))
