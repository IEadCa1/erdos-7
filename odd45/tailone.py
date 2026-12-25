"""Single permitted positive exponent, carried through the price kernels."""

from tables import W, S, H, ceil, hinges, values
from fractions import Fraction as F


def convert(D, table, p=11, k=3):
    lo, hi = table
    assert 1 <= k < p - 1
    assert hi(1) < W

    def dn(x):
        return W * (lo(x) - hi(1)) // (W - lo(1)) if x > 1 else 0

    def up(x):
        return ceil(W * (hi(x) - lo(1)), W - hi(1)) if x > 1 else 0

    assert up(2 * k) - dn(k) < W * (p - k)

    def one(f, sgn):
        def div(x, y):
            return sgn * ((sgn * x) // y)

        def get(x):
            e = p - min(k, x)
            v = f(x)
            diff = f(2 * x) - v
            return (
                v
                + max(div(diff, e), div(diff, p - k) + div(-W * max(0, k - x), e))
                + div(W * max(0, x - k), p - k)
            )

        return get

    l, h = one(dn, 1), one(up, -1)
    assert 0 <= l(1) <= h(1) < W
    # Input D includes upper-rounded remainders. Discard them all here.
    rem = [0] + [ceil(v * S, W - h(1)) for u, v in hinges(l, h, H)]
    out = {}
    for n, K in D.items():
        if isinstance(n, tuple) and n[0] == "R":
            continue
        a = [0] + [K[j + 1] - K[j] for j in range(1, H - 1)]
        a += [a[-1]] * (2 * H)
        for e in [0, 1]:
            Q = {}
            prev, den = 0, 1
            for x in range(1, H):
                t = p - min(k, x + 1 - e)
                u = a[2 * x] if e else (t - 1) * a[x] + a[2 * x + 1]
                diff = u * den - t * prev
                assert diff >= 0
                v = diff * W // (t * den * (W - l(1)))
                if v:
                    rem[x] -= v
                    Q[x] = v
                prev, den = u, t
            if Q:
                name = (n[0], n[1] * p**e) if isinstance(n, tuple) else n * p**e
                assert name not in out
                out[name] = Q
    price = {}
    last = 0
    for x in range(1, k + 1):
        if x == k:
            a = W // (p - k)
            b = ceil(W, p - k)
        else:
            den = (p - x) * (p - x - 1)
            a = (dn(2 * x + 1) - up(x)) // den
            b = ceil(up(2 * x + 1) - dn(x), den)
        v = max(0, a - last) * S // (W - l(1))
        if v:
            price[x] = v
            rem[x] -= v
        last = b
    assert p not in out
    out[p] = price
    assert min(rem) >= 0
    for j, v in enumerate(rem):
        if v:
            out["R", j] = {j: v}
    # H(x) <= G(x)+(G(2x)+x)/(p-k), G(x) <= (Ax+2Cx^3)/(1-D1).
    A = F(hi.a, W - hi(1))
    C = F(2 * hi.b, W - hi(1))
    A = (A + (2 * A + 1) / (p - k)) * F(W, W - h(1))
    C = (C + 8 * C / (p - k)) * F(W, W - h(1))
    j = 13
    t = F(1, 6)
    bound = (
        A * 6 * (j + t)
        + C * 216 * (j**3 + (3 * j**2 + 3 * j + 1) * t + (6 * j + 6) * t * t + 6 * t**3)
    ) / 7**11
    tail = ceil(bound.numerator * S, bound.denominator)
    return {n: values(v) for n, v in out.items()}, tail
