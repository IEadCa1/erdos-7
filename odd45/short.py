"""Standalone exact-rational short proof. Run with python3 -B short.py.

The diagonal is represented by one common (unrounded) denominator W.
The rows of the mask calculation are individual residues modulo 9.
"""

if not __debug__:
    raise RuntimeError("Use Python without -O")
from math import isqrt, lcm
from itertools import count, islice, product

K31 = (
    1,
    1,
    2,
    3,
    4,
    6,
    6,
    8,
    12,
    12,
    12,
    16,
    16,
    18,
    24,
    24,
    24,
    32,
    32,
    32,
    36,
    36,
    48,
    48,
    48,
    48,
    48,
    48,
    64,
    64,
    72,
)
K48 = (
    1,
    1,
    2,
    2,
    4,
    4,
    6,
    8,
    8,
    9,
    12,
    16,
    16,
    16,
    18,
    24,
    24,
    24,
    24,
    32,
    32,
    32,
    32,
    40,
    48,
    48,
    48,
    48,
    48,
    60,
    64,
    64,
    64,
    64,
    72,
    72,
    72,
    80,
    96,
    96,
    96,
    96,
    96,
    96,
    96,
    108,
    128,
    128,
)
K51 = (
    1,
    1,
    2,
    3,
    4,
    6,
    6,
    8,
    8,
    12,
    12,
    12,
    16,
    16,
    18,
    24,
    24,
    24,
    24,
    24,
    32,
    32,
    36,
    48,
    48,
    48,
    48,
    48,
    48,
    48,
    64,
    64,
    64,
    64,
    72,
    72,
    72,
    96,
    96,
    96,
    96,
    96,
    96,
    96,
    96,
    96,
    128,
    128,
    128,
    128,
    128,
)


def primes(n):
    return list(
        islice((p for p in count(3, 2) if all(p % d for d in range(3, isqrt(p) + 1, 2))), n)
    )


def exact(ks, skip=2, pp=None):
    if pp is None:
        pp = primes(len(ks))
    h = max(7, *ks)
    g = [0] * (h + 1)
    a = d = 0
    W = 1
    for p, k in list(zip(pp, ks))[skip:][::-1]:
        t = p - 1
        b = t - k
        assert 1 <= k < t and b >= 1
        r = max(0, W - g[1])
        l = lcm(*range(b, t + 1))
        M = t * p**h * l
        # All old values are scaled by W. At x>=h the numerator is a*x+d.
        # M contains every new denominator needed by this stage.
        gg = [0] * (h + 1)
        for x in range(1, h + 1):
            j = max(2, (h + x - 1) // x)
            z = (a * j * x + d) * t + a * x
            y = t
            for v in reversed(range(2, j)):
                z += y * t * g[v * x]
                y *= p
            # z/y = E G((2+Y)x)
            assert M % (y * p * b) == 0
            D = (z - y * g[x]) * t
            zc = g[x] * M + (M // (y * p * b)) * D
            if x >= k:
                gg[x] = zc + (M // b) * r * (x - k)
            else:
                E = t - x
                assert M % (y * p * E) == 0
                gg[x] = max(g[x] * M + (M // (y * p * E)) * D, zc - (M // E) * r * (k - x))
        g = gg
        a, d = a * M + (a + r) * (M // b), d * M - k * r * (M // b)
        W *= M
        assert g[h] == a * h + d and 0 <= g[1] < W
        assert 0 <= g[2] - g[1] and all(
            g[j] + g[j + 2] >= 2 * g[j + 1] for j in range(1, h - 1)
        )
    return g, W, a, d


def old(g, W, m):
    # multiply by 4 for p=5
    f = [0] + [3 * g[x] + g[2 * x] + (x - 1) * (W - g[1]) for x in range(1, 4)]
    n = 5 if m == 3 else 8
    return (n - 3) * f[1] + 2 * f[2] + f[3], 4 * n * W


def geometry(h, i, c):
    return [
        (int(j >= 2), j, l)
        for j in range(5)
        for l in range(4)
        if (int(j >= 2), l) != (h, 0) and (j, l) != (i, c)
    ]


def generate(X):
    for a, b, d, (u, v), k in product(
        range(2), range(5), range(4), sorted({(r, l) for r, j, l in X}), range(len(X))
    ):
        yield tuple(
            1 + (a == r) + (b == j) + (d == l) + ((u, v) == (r, l)) + (k == t)
            for t, (r, j, l) in enumerate(X)
        )


def mass(X, w):
    S = sum(w)
    y = [S, 0, 0, 0, 0, 0, 0, 0]
    for z in generate(X):
        cost = [0] * 7
        for j, t in zip(z, w):
            cost[j] += t
        F = 0
        for k in range(5, 0, -1):
            cost[k] += cost[k + 1]
            F += cost[k + 1]
            y[k] = max(y[k], F)
    y[0] += y[1]
    q = [y[i - 1] - 2 * y[i] + y[i + 1] for i in range(1, 7)]
    assert min(q) >= 0 and sum(q) == S
    return q


def upper(n, d, p=12):
    q, r = divmod(-(-n * 10**p // d), 10**p)
    return f"{q}.{r:0{p}d}"


def check():
    for ks, m in ((K31, 3), (K48, 5)):
        g, W, *_ = exact(ks)
        a, b = old(g, W, m)
        print("scalar", len(ks), "minimum", m, upper(a, b))
        assert a < b
    g, W, *_ = exact(K51)
    print("51 primes through", primes(51)[-1], "denominator bits", W.bit_length())
    print("D(1)...D(6)", *[upper(v, W) for v in g[1:7]])
    bounds = [24998, 323781, 1241121, 2602567, 4307088, 6101842]
    assert all(g[j] * 10**6 < b * W for j, b in enumerate(bounds, 1))
    for h, i, c in [(0, 0, 1), (0, 2, 0), (0, 2, 1), (1, 0, 0), (1, 0, 1), (1, 2, 1)]:
        X = geometry(h, i, c)
        if h == 0:
            w = [(4 - r) if i == 0 else (3 - r) for r, j, l in X]
        elif i == 0:
            w = [9] * 4 + [6] * 3 + [7] * 9 if c == 0 else [5] * 5 + [3] * 2 + [4] * 9
        else:
            w = [1] * 16
        q = mass(X, w)
        top = sum(a * b for a, b in zip(q, g[1:]))
        den = sum(q) * W
        rounded = sum(a * b for a, b in zip(q, bounds))
        print(
            "shape",
            (h, i, c),
            "masses",
            q,
            upper(top, den),
            "rounded gap",
            10**6 * sum(q) - rounded,
        )
        assert rounded < sum(q) * 10**6 and top < den
    print("PASS: at least 50 primes greater than 5 for the capped class")


if __name__ == "__main__":
    check()
