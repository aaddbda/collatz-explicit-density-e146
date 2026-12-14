from math import comb,ceil
from functools import lru_cache
@lru_cache(None)
def cube(m,s,t):
 B=2**m
 x,c,y,d=1,m,sum(comb(m,i) for i in range(9)),comb(m,9)
 for i in range(1,m+1):
  z=B if (s+t)*(B-y)<=s*(B-x) and (s+t)*(B-y-d)<=s*(B-x-c) else max(x,min(x+c,(2*s*max(0,c*y-d*x)+t*d)//(2*t*d) if d else 0))
  if not z or any((s*u+t*z)**(s+t)*B**t>((s+t)*v)**(s+t)*z**t for u,v in [(x,y),(x+c,y+d)]):return False
  x,c,y,d=x+c,c*(m-i)//(i+1),y+d,d*max(0,m-i-8)//(i+9)
 return True
