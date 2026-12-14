# Re-read the Lean certificate independently of plan.py and generate.py.
from pathlib import Path
import re,sys
# Run from the FirstEntries directory
from search import cube
s=Path('sources/R127/Sweep127.lean').read_text()
gs={}
for D,m,h,t in re.findall(r'g(\d+) : CubeGain (\d+) 8 (\d+) (\d+)',s):
 D,m,h,t=map(int,(D,m,h,t))
 assert D==m+91 and cube(m,h,t)
 gs[D]=(h,t)
C=187*180+107*2542
R=36+13*180
X=25049085
assert (C,R)==(305654,2376)
count=0
for r,chunk in enumerate(s.split('private theorem phase')[1:],1):
 phases=re.findall(r'have h\d+ : Lower ([\d ]+) := lower_\w+ \(D:=(\d+)\)',chunk)
 for index,(data,D) in enumerate(phases):
  n,b,p,T,x,i,v=map(int,data.split())
  D=int(D);h,t=gs[D]
  assert n==2400+R+13*b<=12000 and x==X and i==p-index and p+2<=b
  j=i+int(i<p);m=b-j-1
  assert 183<=D<=648 and 1<=m<100 and 317*(n-13*j-1)<=200*(m*D+238)
  assert T>=278*i+123*int(i<p)+63+D*(m+1)
  a=(D-91)*t;d=D*(h+t)
  if i==p:
   left=50*(d-a); right=50*a*(x-155*65536)-d*65536
  else:
   left=50*(143*(d-a)+1790*a);right=143*50*a*x+50*1790*a*w-143*d*65536
  assert left*v<=right<left*(v+1)
  w=v;count+=1
 assert i==0
 X+=v;R+=13*b;C+=T
 print(r,R,C,X)
assert r==9 and (X,R,C)==(127891454,9591,436682)
assert 17050*65536+X-304023*4096==2046
assert 3**2400<=2**3804
height=C+3804+1578
K=height+322073;L=height+266-17050
assert K==764137 and L==425280 and 764453-K==425596-L==316
margin=861*(C-2*R+9591)-70500000-416*699592
assert margin>=0
print(len(gs),'cubes',count,'options','clock margin x1000',margin,'K',K,'L',L)
rs=Path('sources/R127/Reverse127.lean').read_text()
for i,chunk in enumerate(s.split('private theorem phase')[1:],1):
 line=rs.split(f'def r{i} : List Rule := [')[1].split(']')[0]
 opts=[int(D) for D in re.findall(r'lower_\w+ \(D:=(\d+)\)',chunk)]
 assert line==', '.join(f'rule {D} {gs[D][0]} {gs[D][1]} '+('true' if j==0 else 'false') for j,D in reversed(list(enumerate(opts))))
print('Reverse and forward rules agree')
assert 6*345001<=2**21
assert (3**11990)**16<=5**16*2**304023
assert 304023*4096-17050*65536==127889408
assert 25049085-25048701==384
print('single digit cost OK, scaled slack',X-127889408)
