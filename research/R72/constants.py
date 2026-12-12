"""Finite R72 gate arithmetic. Does not verify probabilistic input lemmas."""
from math import isqrt
from fractions import Fraction as F
q=(1668728*101**9853+100**9853-1)//100**9853
N=1<<336
Q=N+q
r=17*Q//20
k=5*Q
H=(2**350-66195)//4
A=F(21193,10000)
D=1260064847115131240228229351654462380561780602
assert D<2**150
assert 2**162<q<2**163 and Q<2**337
# Smallest modulus depth in the shifted transform, largest stopping deficit.
Jmin=(N+1-r)//2
Rmax=(q+1)//2
L=max(D,8*(Rmax+1))
assert L<2**165 and 2*Jmin-7>2**332
assert 166*A>351
assert F(317,400)<F(7,8) and F(1,2)+F(1,2048)<F(7,8)
assert 129*512*3*8192<2**32
assert 16+85-351==-250
assert 2*(1<<203)*F(1,1<<500)<F(1,1<<295)
# Real beta moment and tails
p=F(511,512)
assert 24*p>23 and F(4095,2**23)<F(1,1024)
# Prefix total window; 3^5 < 2^8 suffices for 3^(6Q) <= 2^e.
def ceilroot(n):return isqrt(n-1)+1
width=64*ceilroot(k)
assert 5*(2*k-width)>8*(k+Q)
assert (2*width+1)*(2**24+1)<2**203
assert 2*k+width+2*N+64*ceilroot(Q)<=H
assert 10*(2*r-64*ceilroot(Q))>=16*Q
assert (2*64*ceilroot(Q)+1)**2<=129**2*Q
print('Jmin bits',Jmin.bit_length(),'L bits',L.bit_length())
print('exponent',float(166*A),'histogram bits',((2*width+1)*(2**24+1)).bit_length())
print('budget fraction',float(F(2*k+width+2*N+64*ceilroot(Q),H)))
print('suffix squared error <2^-500, gate 2^-295, conditional on stopped descent')
cost=2*k+width+2*N+64*ceilroot(Q)
assert cost+6*(2**345-1)<H
assert 2**16*2**85*F(1,2**351)==F(1,2**250)
assert F(1,2**295)/2**203==F(1,2**498)
