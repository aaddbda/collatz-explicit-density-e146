"""Forward evaluation of each inverse edge, independent of the offset counts."""
from functools import lru_cache
from collections import Counter
from ast import literal_eval

@lru_cache(None)
def reach(x,j,b):
    if j==0:return 1<<(x%9)
    result=0
    for a in range(1,b-j+2):
        y,t=divmod((x<<a)-1,3)
        if not t:result|=reach(y%(3**(j+1)),j-1,b-a)
    return result

@lru_cache(None)
def pre(x,k,b):
    result=reach(x%729,4,13)
    if k==0:return result
    for a in range(1,b+1):
        y,t=divmod((x<<a)-1,3)
        if not t:result|=pre(y%3**(k+5),k-1,b-a)
        if result==511:break
    return result
missing=[]
totals=Counter()
for x in range(1,3**9):
    if x%3==0:continue
    z=pre(x,3,8)
    if z!=511:missing.append((x,[a for a in range(9) if not z>>a&1]))
    totals[next(b for b in range(13) if pre(x,3,b)==511)]+=1
with open('exhaust.txt') as f:
    expected=literal_eval(next(line for line in f if line.startswith('missing')).split(': ',1)[1])
assert missing==expected
print('missing classes confirmed',len(missing))
print('minimum sufficient prefix cost distribution',sorted(totals.items()))
