"""Exact integer interval check for finite supports, requiring only Python 3.

G(u) is the future bound after the previous coordinates contribute u
possible divisor vectors. Each integer stored represents its value divided
by SCALE. The suffix is exactly A*u+B on u >= H. Rounding is always outward.
"""
from math import isqrt
from itertools import count, islice

SCALE = 10**32
K = {
    5: [1, 1, 2, 3, 4, 6, 6, 8, 12, 12, 16, 16, 16, 20, 24, 24, 32, 32, 32, 36, 48],
    7: [1, 1, 2, 2, 4, 4, 6, 8, 8, 9, 12, 16, 16, 16, 18, 24, 24, 24, 24, 32,
        32, 32, 32, 40, 48, 48, 48, 48, 48, 60, 64, 64, 64, 64, 72, 72, 72, 80,
        96, 96, 96, 96, 96, 96, 96, 108, 128, 128],
    9: [1, 1, 2, 2, 4, 4, 6, 6, 8, 8, 12, 12, 12, 16, 16, 18, 20, 24, 24, 24,
        24, 32, 32, 32, 36, 36, 36, 40, 48, 48, 48, 48, 48, 60, 64, 64, 64, 64,
        64, 64, 72, 72, 72, 72, 80, 96, 96, 96, 96, 96, 96, 96, 96, 96, 108, 120,
        128, 128, 128, 128, 128, 128, 128, 128, 128, 144, 144, 144, 144, 144, 160,
        160, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192,
        192, 216, 216, 224, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 288,
        288, 288, 288, 288, 288, 288, 288, 288, 288, 288, 320, 320, 320, 384, 384,
        384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384]
}


def primes(n, omit7=False):
    return list(islice((p for p in count(3, 2)
                        if not (omit7 and p == 7)
                        and all(p % d for d in range(3, isqrt(p) + 1, 2))), n))


def run(minimum, omit7=False):
    thresholds = K[minimum]
    pp = primes(len(thresholds), omit7)
    H = max(thresholds)
    zero = (0, 0, [0]*H)
    low = high = zero

    def step(old, sign, r, r_other):
        def divide(x, y):
            return sign*((sign*x)//y)

        a, b, g = old
        # a' = a + (a+r)*p/D, b' = b - r*k*p/D
        aa = a + divide((a+r)*p, D)
        bb = b + divide(-r_other*k*p, D)
        gg = [0]*H
        for u in range(1, H):
            # t = E[G((2+Y)u)] with Pr(Y>=d)=p^(-d) for d>=0.
            j = max(2, (H+u-1)//u)
            t = a*j*u + b + divide(a*u, p-1)
            for v in range(j-1, 1, -1):
                t = divide((p-1)*g[v*u]+t, p)
            # V_c = G(u) + (p-1)*(t-G(u))/D
            vc = g[u]+divide((p-1)*(t-g[u]), D)
            if u >= k:
                gg[u] = vc + divide(r*p*(u-k), D)
            else:
                E = D+p*(k-u)
                vk = g[u]+divide((p-1)*(t-g[u]), E)
                # V_c - (1-kappa/c)*R = V_c - p*(k-u)*R/E
                gg[u] = max(vk, vc+divide(-p*(k-u)*r_other, E))
        return aa, bb, gg

    for p, k in reversed(list(zip(pp, thresholds))):
        # c=p(p-1)/D. Pure prime modulus p is missing if p < minimum.
        D = p*(p-1-k) + (p-1 if p < minimum else 0)
        assert p-1 <= D <= p*(p-1)
        rl = max(0, SCALE-high[2][1])
        rh = max(0, SCALE-low[2][1])
        low, high = step(low, 1, rl, rh), step(high, -1, rh, rl)
        assert low[0] <= high[0] and low[1] <= high[1]
        assert all(x <= y for x, y in zip(low[2], high[2]))
    L, U = low[2][1], high[2][1]
    print(minimum, len(pp), pp[-1], 'omit 7' if omit7 else 'normal', L, U, SCALE)
    assert U < SCALE


if __name__ == '__main__':
    for m in (5, 7, 9):
        run(m)
    run(9, True)
