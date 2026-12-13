"""Reconstruct the earlier grid and certify margins with integer and rational arithmetic."""
from fractions import Fraction as F
from pathlib import Path
from math import log2
import re

if not __debug__:
    raise RuntimeError("enable assertions")
root = Path(__file__).resolve().parents[1]
grid = [831795663773338018729127293739771583]
while grid[-1] > 2**88:
    grid.append(9 * grid[-1] // 10)
grid.reverse()
assert len(grid) == 208
g = grid[24]
h = g - 410
D = g + 20
n, rem = divmod(2**167 - D, 2)
assert n > 0 and rem == 0
for filename, pattern, value in [
    ("Mass", r"\| 0 => (\d{20,})", g),
    ("Joint93", r"def high : ℕ := (\d+)", h),
    ("Certificate", r"def D₀ : ℕ := (\d+)", D),
]:
    assert int(re.search(pattern, (root / (filename + ".lean")).read_text())[1]) == value
ratio = F((D + 2*n)**53, 2**4000 * D**53)
assert F(21753,10000) < ratio < F(21754,10000)
print("g, h, D, n", g, h, D, n)
print("Depth ratio %.9f, log2 ratio %.9f" % (float(ratio), log2(ratio)))
r = F(1, 3**20)
energy = 9 * F(2*3**80, 25*17**36) * (1-r**195)/(1-r)
cap = F(54,10**8)
projected = (33678 * F(531,1000) - 17000**2 * cap) / 34000
failure = 2 * F(84000**2, 2**50) / F(38,100)**2
for label, result, threshold, sign in [
    ("energy", energy, cap, -1),
    ("projected", projected, F(521,1000), 1),
    ("failure", failure, F(1,10000), -1),
]:
    slack = sign * (result - threshold) / threshold
    assert slack > 0
    print(label, "%.12g margin %.6f%%" % (result, 100*slack))
