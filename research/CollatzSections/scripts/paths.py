"""Produce inverse exponent lists using only modular arithmetic. Python 3.10+."""
from hashlib import sha256
from random import Random
import json
import sections as base

B = 2**350
FOUR = (108, (161, 58))
DEEP = (107, (160,54), (186,30), (200,16), (207,10),
        (211,6), (213,4), (214,4), (215,3))

def endpoint(t, exps, m):
    # Reverse one odd edge at a time. Retain one extra ternary digit per division.
    mod = 3**(m+len(exps))
    t %= mod
    for a in exps:
        assert a > 0 and t%3
        u = (pow(2,a,mod)*t-1)%mod
        assert u%3 == 0
        t = u//3
        mod //= 3
    return t

def verify(t, exps, m, r):
    # Independently check the affine equation with all denominators cleared.
    mod = 3**(m+len(exps))
    val = r % (3**m)
    e = 0
    for a in reversed(exps):
        val = (3*val+pow(2,e,mod))%mod
        e += a
    assert (pow(2,e,mod)*t-val)%mod == 0
    assert endpoint(t,exps,m) == r%3**m

def initial(k,t,r):
    # Reuse the two-edge solver at a different scale, restoring its default afterward.
    H = 3**k
    D,K,P = H//3,H**2//3,9*H
    M = K*P
    N = 3*M
    A,T = pow(4,H,N),pow(4,D,N)
    C = (pow(4,H,3*N)-1)//3
    L = (pow(4,K,N)-1)//H**2
    X = C//H*pow((T-A)//H,-1,H)%H
    limit = 132358+2*(H+10*H**2)
    vals = locals()
    keys = 'H D K P M N A T C L X limit'.split()
    old = {key:getattr(base,key) for key in keys}
    try:
        for key in keys:
            setattr(base,key,vals[key])
        return list(base.witnesses(t,r%M)[0])
    finally:
        for key in keys:
            setattr(base,key,old[key])

def level(schedule):
    return 3*schedule[0]+1 if len(schedule)==1 else 2*schedule[-1][0]+schedule[-1][1]

def cap(schedule):
    h = 3**schedule[0]
    return 132358+2*(h+10*h*h)+sum(132358+2*(3**k+3**(k+n+1)) for k,n in schedule[1:])

def fast_schedule(m):
    d,b = (m+8)//2,1
    pairs = []
    while 2*d-6-b > 3*(d//2)+1:
        pairs.append((d-5-b,4+b))
        d,b = d-1,2*b
    schedule = (d//2,*reversed(pairs))
    assert level(schedule)>=m and 2**len(schedule)<=m
    assert cap(schedule)<=24*3**((m+8)//2)
    return schedule

def construct(t,r,schedule):
    m = level(schedule)
    M = 3**m
    r %= M
    if len(schedule)==1:
        return initial(schedule[0],t,r)
    k,n = schedule[-1]
    assert 3<=k and n+1<=k and 2*k+2<=level(schedule[:-1])
    H,P = 3**k,3**(n+1)
    D = H//3
    c = (pow(4,H,9*H**2)-1)//(3*H)
    d = (pow(4,D,3*H**2)-1)//H
    x = c*pow(d-3*c,-1,3*H)%(3*H)
    u = base.phase(x,r,M)
    if u < P*D:
        u += M
    delta = (u-P*D)%H
    X = pow(4,u-P*D-delta,3*H**2)*x%(3*H**2)
    R = (3*X+1)*pow(2,-66178,9*H**2)%(9*H**2)
    prefix = construct(t,R,schedule[:-1])
    s = endpoint(t,prefix,m+2)
    assert s%(9*H**2)==R
    def pair(i):
        return [66178+2*i*H,base.seed_exp(x)+2*(delta+(P-i)*D)]
    i = 0
    assert endpoint(s,pair(0),2*k)==r%H**2
    for j in range(n):
        hits = [a for a in (i,i+3**(j+1),i+2*3**(j+1))
                if endpoint(s,pair(a),2*k+1+j)==r%3**(2*k+1+j)]
        i, = hits
    out = prefix+pair(i)
    assert sum(out)<=cap(schedule)
    verify(t,out,m,r)
    return out

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Checks require assertions')
    rng = Random(6801)
    for m,schedule in [(380,FOUR),(433,DEEP)]+[(m,fast_schedule(m)) for m in [15,31,63,128,255,512]]:
        samples = [(1,0),(2,1),(4,6275),(3**(m+1)-1,3**m-1)]
        samples += [(3*rng.randrange(3**m)+rng.choice([1,2]),rng.randrange(3**m)) for _ in range(4)]
        traces = []
        for t,r in samples:
            exps=construct(t,r,schedule)
            verify(t,exps,m,r)
            traces.append(exps)
        print(m,len(exps),len(traces),sha256(json.dumps(traces).encode()).hexdigest())
    assert cap(FOUR)<=B and cap(DEEP)+2**329*cap((3,))<=B
