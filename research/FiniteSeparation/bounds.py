"""Enumerate the numerical relaxation of shifted_delta. All arithmetic is integral."""
def cap(M):
    best = None
    for e in range(M+1):
        for other in range(M+1):
            for s in range(2*e+1):
                rhs = 4**e + 9**e
                cost = 100*4**s
                if cost > rhs:
                    continue
                allowed = 2*max(0, s + other - e)
                while cost*3 <= rhs:
                    cost *= 3
                    allowed += 1
                if best is None or allowed > best:
                    best = allowed
    return best


if __name__ == '__main__':
    values = [cap(m) for m in range(1, 7)]
    if values != [None, None, 2, 6, 8, 12]:
        raise ValueError(values)
    for m, limit in enumerate(values, 1):
        print(f'M = {m}, relaxation cap = {limit}')
