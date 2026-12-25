from fractions import Fraction as F
from tables import W, ceil


def moment(p, k, n):
    # sum_{v>n} (p-1)/p^v (v+1)^k
    a = n + 2
    t = F(1, p - 1)
    if k == 1:
        val = a + t
    else:
        assert k == 3
        val = a**3 + (3 * a * a + 3 * a + 1) * t + 6 * (a + 1) * t * t + 6 * t**3
    return val / p**n


def fees(lo, hi, unit, cut=12):
    assert hi(1) < W
    n = 22
    f = [F(0) for _ in range(4)]
    for v in range(n + 1):
        for u in range(n + 1):
            d = (1 + v) * (1 + u)
            if d <= cut:
                continue
            kind = int(v > 0) + 2 * int(u > 0)
            a = F(6, 7**v) if v else 1
            b = F(10, 11**u) if u else 1
            f[kind] += a * b * d * F(hi(6 * d) - lo(1), (6 * d - 1) * (W - hi(1)))
    for k, C in [(1, 6 * hi.a), (3, 432 * hi.b)]:
        coef = F(C, 5 * (W - hi(1)))
        t = moment(7, k, n)
        s = moment(11, k, n)
        f[1] += coef * t
        f[2] += coef * s
        f[3] += coef * (t * moment(11, k, 0) + s * moment(7, k, 0))
    return [ceil(unit * x.numerator, x.denominator) for x in f]
