"""Check every relevant input lift for k=3 using direct row enumeration."""
from functools import lru_cache

def sigma(x):
    assert x%3
    return 66178 if x%3==1 else 66179

@lru_cache(None)
def power(a,m):
    return pow(2,a,m)

def check(n):
    H,h=27,9
    P=3**(n+1)
    M=H**2*3**n
    c=(4**H-1)//(3*H)
    d=(4**h-1)//H
    x=c*pow(d-3*c,-1,3*H)%(3*H)
    Rmod=9*H**2
    inv=pow(2,-66178,Rmod)
    count=peak=0
    residues=set()
    for u in range(P*h,P*h+M):
        r=(power(sigma(x)+2*u,3*M)*x%(3*M)-1)//3
        residues.add(r)
        delta=(u-P*h)%H
        R=inv*(3*pow(4,u-P*h-delta,Rmod)*x+1)%Rmod
        assert R%3==1
        # For two inverse edges the input need only be known modulo 9M.
        for lift in range(3**n):
            t=R+Rmod*lift
            hits=[]
            for i in range(0,P,3):
                a=66178+2*i*H
                b=sigma(x)+2*(delta+(P-i)*h)
                if (power(a+b,9*M)*t-power(b,9*M)-3-9*r)%(9*M)==0:
                    hits.append((a,b))
            (a,b),=hits
            assert (power(a,3)*t-1)%3==0
            assert a+b<=132358+2*(H+P*H)
            peak=max(peak,a+b)
            count+=1
    assert len(residues)==M
    print(n,len(residues),3**n,count,peak,132358+2*(H+P*H))
    return count

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print('n residues lifts cases peak bound')
    print('total',sum(check(n) for n in range(3)))
