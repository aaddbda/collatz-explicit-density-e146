from verify import *
from collections import Counter
from math import comb
packing={(k,n):v for (k,n,l,h),v in dct.items() if l==(3**(k+n+1)-1).bit_length() and h==2*k+8}
assert len(packing)==39
mins=[]
with open('packing.csv','w') as f:
 print('k,N,lo,period,required_hi,excess,one_path_bound',file=f)
 for (k,n),v in sorted(packing.items()):
    b=int(v['required_hi'])
    assert b<=2*k+8 and v['zeros']=='0' and 3**k*2**13>2**(b+1)
    mins.append((F(3**k,2**(b+1)),k,n))
    print(k,n,v['lo'],v['period'],b,b-2*k,float(mins[-1][0]),sep=',',file=f)
print('packing required excess',sorted(Counter(int(v['required_hi'])-2*k for (k,n),v in packing.items()).items()))
print('smallest single-path bound',min(mins))
for ex in [2,3,4,5,6,8]:
 a=[v for (k,n,l,h),v in dct.items() if h==2*k+ex and l==(3**(k+n+1)-1).bit_length()]
 print('packing excess, feasible cases, no zeros, longest run',ex,len(a),sum(v['zeros']=='0' for v in a),max(int(v['longest']) for v in a))
for i in [13726,13727]:
 x=root(8,3,i)
 print('root',x,'first cost >=20',next(h for h in range(20,25) if feasible(x,8,3,20,h)))
with open('trend.csv','w') as f:
 print('k,N,lo,hi,zeros_pct,mean,m2,m64,m1024,m2_relative,m64_relative,m1024_relative,median_relative,p01_relative,p99_relative,unfiltered_mean',file=f)
 for v in rows('results.csv')+rows('extra.csv'):
    k,n,lo,hi=fields(v)
    if n!=2 or lo!=2*k or not ((hi==lo+4 and v['cap']=='16') or hi==lo+6):continue
    # Exact mean on x=1 mod 3 without prefix cap using negative binomial weights.
    raw=sum(F(comb(e-a-1,k-2),1<<e) for e in range(lo,hi+1) for a in range(2,e-k+2,2))
    expect=3*raw*sum(law(n).values())/(3**n*(1<<(2*n+5)))
    mu=float(v['mean'])
    assert mu<=float(expect)+1e-11
    if v['cap']!='16': assert math.isclose(mu,float(expect),rel_tol=1e-10)
    print(k,n,lo,hi,int(v['zeros'])/int(v['period'])*100,mu,v['m2'],v['m64'],v['m1024'],*[float(v[a])/mu for a in ['m2','m64','m1024','median','p01','p99']],float(expect),sep=',',file=f)
