from collections import Counter
import csv,math,functools,itertools
def rows(file):
 with open(file) as f:
  for row in csv.DictReader(f):
   yield [list(map(int,v.split())) if key.startswith('hist') else int(v) for key,v in row.items()]
@functools.cache
def rho(n):
 b=3**n;s=2*n+5;z=Counter()
 # Enumerate all partial sums of positive letters, no polynomial recurrence.
 for t in itertools.combinations(range(1,s+1),n):
  y=sum(3**i*pow(2,-d,b) for i,d in enumerate(t))%b
  z[y]+=b<<(s-t[-1])
 return {y:v for y,v in z.items() if 2*v>=2**s}
@functools.lru_cache(50000)
def raw(n,k,i,hi):
 m=3**(k+n);x=(4*pow(64,i,3*m)%(3*m)-1)//3
 a=[0]*(hi+1);b=3**n;law=rho(n)
 def go(y,left,e):
  if not left:
   a[e]+=law.get(y%b,0);return
  if y%3==0:return
  for j in range(2 if y%3==1 else 1,hi-e-left+2,2):go(((y<<j)-1)//3,left-1,e+j)
 go(x,k,0)
 return [v*3**k<<(hi-j) for j,v in enumerate(a)]
def cost(n,k,i,lo,hi,r):
 a=raw(n,k,i,hi);s=0
 for e in range(lo,hi+1):
  s+=a[e]
  if s>=1<<(hi+2*n+5-r):return e
 return hi+1
data={};band={};cnt=0
for n in range(1,6):
 for _,k,lo,hi,P,r,L,c,i,miss,bad,h in rows(f'N{n}.csv'):
  assert P==3**(n+k-1) and lo==(9*P-1).bit_length() and hi==3*k
  assert sum(h)==P and miss==h[-1] and c==(-1 if miss else lo+max(j for j,z in enumerate(h) if z))
  rad=math.isqrt(2*k-1)+1
  assert bad==sum(v for j,v in enumerate(h) if j+lo>2*k+rad)
  data[n,k,r,L]=(c,i,bad)
  if (n,k)==(1,8):
   v=[cost(n,k,t,lo,hi,r) for t in range(P)]
   v+=v[:L];w=[min(v[t:t+L]) for t in range(P)]
   assert h==[w.count(j) for j in range(lo,hi+2)] and i==w.index(max(w))
  if n==2 and L<=2 and r in [5,7,13]:
   assert min(cost(n,k,i+t,lo,hi,r) for t in range(L))==(hi+1 if c<0 else c)
   cnt+=1
 for _,k,lo,hi,P,r,m,L,i,miss,hit in rows(f'band{n}.csv'):
  assert miss+hit==P and (L<0)==(hit==0)
  band[n,k,r,m]=(L,i)
  if m==-1:
   assert miss==data[n,k,r,1][2]
   for l in (1,2,8,64):assert (0<L<=l)==(data[n,k,r,l][2]==0)
  if (n,k)==(1,8):
   good=[j for j in range(P) if cost(n,k,j,lo,hi,r)<=hi]
   assert hit==len(good)
   if good:assert L==max(y-x for x,y in zip(good,good[1:]+[good[0]+P]))
  if n==2 and r==5 and L>0:
   assert all(cost(n,k,i+j,lo,hi,r)>hi for j in range(L-1))
   assert cost(n,k,i+L-1,lo,hi,r)<=hi
assert len(data)==980 and len(band)==735
print('cost rows',len(data),'band rows',len(band),'full direct checks N=1 k=8, cost witnesses',cnt)
with open('track.csv','w') as f:
 print('k,source,index,pack,sqrt_hi,at_2k_only,to_sqrt,to_3k,cost_1_32',file=f)
 for k in range(8,16):
  lo=(3**(k+3)-1).bit_length();hi=2*k+math.isqrt(2*k-1)+1
  for tag,i in [('current',data[2,k,5,1][1]),('fixed_index',529244),('R73wide',1375127)]:
   a=raw(2,k,i,3*k);den=2**(3*k+9)
   print(k,tag,i,lo,hi,a[2*k]/den,sum(a[lo:hi+1])/den,sum(a[lo:])/den,cost(2,k,i,lo,3*k,5),sep=',',file=f)
for n,k,i in [(3,12,2411281),(2,15,2)]:
 lo=(3**(k+n+1)-1).bit_length();hi=2*k+math.isqrt(2*k-1)+1
 a=[sum(raw(n,k,i+j,hi)[lo:]) for j in range(3)]
 den=2**(hi+2*n+5)
 print('witness',n,k,i,a,'denominator',den)
 assert (a[0]*32<den and a[1]*32<den<=32*a[2]) if n==3 else a[0]*32<den<=a[1]*32
for r in (5,7,13):
 for l in (1,2,8):
  t=[(k,data[2,k,r,l][0]-2*k) for k in range(8,16)]
  errs=[]
  for power in (0,0.5,1):
   c=sum(d*k**power for k,d in t)/sum(k**(2*power) for k,d in t)
   errs.append(round((sum((d-c*k**power)**2 for k,d in t)/len(t))**0.5,3))
  print('N=2 r L',r,l,'RMSE constant sqrt linear',*errs)
