"""Check the two unit-residue certificates using only Python integer arithmetic."""
from array import array
from fractions import Fraction
from pathlib import Path
import sys

MODULUS = 3**13
D = 10**6
LOW = 1333077
HIGH = 1333635


def check_vector(filename, lower):
    data = array("Q")
    data.frombytes(Path(filename).read_bytes())
    assert data.itemsize == 8 and len(data) == 2 * MODULUS // 3
    if sys.byteorder != "little":
        data.byteswap()
    assert 0 < min(data) and max(data) < 4 * min(data)

    def get(t):
        t %= MODULUS
        assert t % 3 != 0
        return data[2 * (t // 3) + t % 3 - 1]

    extremum = min if lower else max
    rate = LOW if lower else HIGH
    count = 0
    for t in range(1, MODULUS):
        if t % 3 == 0:
            continue
        value = get(2 * t)
        if t % 9 in (2, 8):
            value += extremum(get((2 * (t + j * MODULUS) - 1) // 3) for j in range(3))
        delta = D * value - rate * get(t)
        assert (delta >= 0 if lower else delta <= 0), (filename, t, delta)
        count += 1
    assert count == len(data)
    print(f"PASS {filename} at {count} unit residues, rate {rate}/{D}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_vector("v100.bin", True)
    check_vector("v-100.bin", False)
    lower, upper = Fraction(LOW, D), Fraction(HIGH, D)
    target, eps = Fraction(4, 3), Fraction(1, 1000)
    assert upper > 1 and 4 * upper / (upper - 1) < 16
    assert 0 < target - eps < lower
    assert upper < target + eps
    assert (lower / (target - eps)) ** 6000 > 4
    assert ((target + eps) / upper) ** 6000 > 16
    print("PASS exact endpoint comparisons at depth 6000")


if __name__ == "__main__":
    main()
