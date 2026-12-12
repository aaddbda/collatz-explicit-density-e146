"""Exhaust a reduced packed model including every circular interval start."""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'R72'))
from packed import offsets
def run(N,lo,q=1,k=10,cap=16):
    Q=N+q
    base,h=3**N,3**k
    period=h*base//3
    hi=2*k+4
    # Cross both prefix windows. lo=20 need not meet the packing cutoff at N=2.
    smax=2*N+5
    rho=Counter()
    for s,z in offsets(N,smax):rho[z*pow(2,-s,base)%base]+=base<<(smax-s)
    mass=[0]*period
    def visit(j,e,u):
        if j==k:
            if e<lo:return
            inv=pow(2,-e,base*h)
            for y,v in rho.items():
                if 2*v>=1<<smax:
                    x=((u+h*y)*inv)%(base*h)
                    assert x%3==1
                    mass[x//3]+=v*h<<(hi-e)
            return
        for a in range(2 if not j else 1,hi-e-(k-j-1)+1,2 if not j else 1):
            z=(u<<a)+3**j
            if z<=cap<<(e+a):visit(j+1,e+a,z)
    visit(0,0,0)
    # Independent forward check of all zero classes and periodic spot samples.
    def forward(j,y,d):
        if j==k:
            v=rho[y%base]
            return v*h<<(hi-d) if d>=lo and 2*v>=1<<smax else 0
        val=0
        for a in range(1,hi-d-(k-j-1)+1):
            z,rem=divmod((y<<a)-1,3)
            if not rem and ((root-cap)<<(d+a))<=3**(j+1)*z:
                val+=forward(j+1,z,d+a)
        return val
    for i,val in enumerate(mass):
        if not val or i%7919==0:
            root=3*i+1
            assert forward(0,root,0)==val
    scale=1<<(hi+smax)
    x=1
    cycle=[]
    for _ in range(period):
        cycle.append(mass[x//3])
        x=(64*x+21)%(base*h)
    assert x==1 and sorted(cycle)==sorted(mass)
    print('N q k cap e-range period',N,q,k,cap,lo,hi,period)
    print('mean',sum(cycle)/period/scale,'zeros',cycle.count(0))
    for L in [1,2,4,8,16,32,64]:
        a=cycle+cycle[:L]
        s=sum(a[:L])
        best=(s,0)
        for j in range(1,period):
            s+=a[j+L-1]-a[j-1]
            best=min(best,(s,j))
        print('window',L,'minimum average',best[0]/(L*scale),'first index',best[1])
if __name__=='__main__':
    for n in [1,2,3]:
        for lo in [20,21]:
            run(n,lo)
