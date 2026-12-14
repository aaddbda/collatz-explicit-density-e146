"""Exact checks. Only the displayed decimals are rounded."""
from fractions import Fraction as F
q=F(219,220)
def tail(j):
    return 220*(j+231)*q**j/12
for j in [2659,3023]:
    cap=F(291,1000) if j==2659 else F(1,16)
    assert tail(j-1)>cap>=tail(j)
    assert tail(j)-tail(j+1)==(j+12)*q**j/12
    h=(3**(j-1)).bit_length()-(j-1)
    assert 3**(j-1)<=2**(h+j-1) and 3**j>2**(h+j)
    print('cap',cap,'depth',j,'h',h,'mass upper',float(tail(j)))
assert 3**2658<=2**(1555+2658)
assert 220*(2659+231)*219**2659*1000<=291*12*220**2659
assert 6*(690000//2+1)<=2**(17071-17050)<6*690001
assert 1555+2<1558 and 345000+2<=6*2**16
# log 2 = 2 atanh(1/3), positive series with geometric remainder
t=F(1,3)
u=2*sum(t**(2*k+1)/(2*k+1) for k in range(12))+2*t**25/(25*(1-t*t))
V=F(285,10000)*690000-19067*u
cost=1+20000*(F(291,1000)+F(2**17071*690001*1558,2**17106))
assert V-cost>F(2,1)
print('root lower',float(V),'charge',float(cost),'slack lower',float(V-cost))
height=436682+3804+1555+16+7
assert height==442064 and height+322073==764137 and height+266-17050==425280
