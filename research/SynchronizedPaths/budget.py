"""Check the arithmetic for the conditional combination, independently of Lean."""
if not __debug__:
    raise RuntimeError('assertions required')
Q = 99652
P = 3**(Q-1)
assert 2400 + 2402 == 4802 <= Q and 26083328 == 398 * 65536
# Both unit fibres together, subtract the lifting and routing exceptions.
assert 2*(2**398-1)*2**30 - 2*2**398 > 2**428
L = P.bit_length()-1
r = 5791673 + 2402
E = 3752023969 + 313304
B = E + 6 - ((3**r).bit_length()-1)
assert E-2*r >= 10
assert 70500*1000 + 416*(r+1) <= 861*(E-2*r)
for u in (1,2,4,5,7,8):
    a, = [i for i in range(1,7) if 2**i*u%9==4]
    assert ((2**a*u-1)//3)%3 == 1
print('floor(log2(P))', L)
print('receiver height exponent', B)
print('cutoff exponent', B+399922)
print('candidate denominator exponent', B+266-L)
