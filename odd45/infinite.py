"""Arbitrarily many primes. Integer bounds with exact chord interpolation."""

from math import isqrt, prod
from bisect import bisect_left
from tables import W, S, H, ceil, prices, values

# Trial parameters are adapted from the threshold table in IEadCa1/erdos-7/verify.py
ENDS = (
    3,
    5,
    7,
    11,
    13,
    19,
    23,
    31,
    43,
    53,
    67,
    83,
    113,
    127,
    157,
    223,
    233,
    239,
    293,
    307,
    419,
    449,
    457,
    577,
    587,
    787,
    859,
    863,
    1103,
    1117,
    1123,
    1493,
    1637,
    1667,
    2131,
    2153,
    2161,
    2843,
    3209,
    3217,
    4099,
    4153,
    4157,
    4177,
    5443,
    6053,
    6163,
    6173,
    7879,
    7993,
)
KS = (
    1,
    1,
    2,
    2,
    3,
    4,
    6,
    8,
    12,
    16,
    18,
    24,
    32,
    40,
    48,
    64,
    72,
    80,
    96,
    120,
    128,
    144,
    160,
    192,
    216,
    256,
    288,
    320,
    384,
    432,
    480,
    512,
    576,
    640,
    768,
    864,
    960,
    1024,
    1152,
    1280,
    1296,
    1536,
    1728,
    1792,
    1920,
    2048,
    2304,
    2560,
    2880,
    3072,
    3456,
)


def key(p):
    if p > 7993:
        return (p - 1) * (355 if p < 100000 else 300) // 1000
    return KS[bisect_left(ENDS, p)]


def wheel(N):
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    assert N >= 50000 and 6 * prod(p - 1 for p in small) < prod(small)
    assert 9 * (7 * N * N + 12 * N + 6) <= 64 * N * N
    # exp(a) <= 1/(1-a)
    assert 4 * (N - 32 * 513 // 3) >= 3 * N + 4 * 513 and (32 * 513) % 3 == 0
    return ceil(2 * W, N * N)


def primes_to(N):
    yes = bytearray([1]) * (N + 1)
    for p in range(2, isqrt(N) + 1):
        if yes[p]:
            yes[p * p :: p] = bytes(1 + (N - p * p) // p)
    return [p for p in range(3, N + 1, 2) if yes[p]]


def tail_start(N):
    # A polynomial pass between the sampling grid and the wheel bound.
    B = 8000000
    assert 23 < N <= B
    c = wheel(B)
    # c=3/2 in the comparison, so g(a)<=2 a^3
    for p in reversed(primes_to(B)):
        if p <= N:
            break
        t = p - 1
        c += ceil(3 * (7 * t * t + 12 * t + 6) * c + 4 * W, 2 * t * t * t)
    return c


class Bound:
    def __init__(self, grid, g, a, b, lo):
        self.grid = grid
        self.g = g
        self.a = a
        self.b = b
        self.lo = lo

    def __call__(self, x):
        j = bisect_left(self.grid, x)
        if j >= len(self.grid):
            return 0 if self.lo else (self.a + x * x * self.b) * x
        if self.grid[j] == x:
            return self.g[j]
        lo = self.grid[j - 1]
        hi = self.grid[j]
        num = self.g[j - 1] * (hi - x) + self.g[j] * (x - lo)
        return num // (hi - lo) if self.lo else ceil(num, hi - lo)


class Mesh:
    def __init__(self, N=320000, knot=48, lg=48):
        assert 16 <= knot <= 256 and (knot + 1) ** 3 <= 2 * knot**3
        self.N = N
        self.pp = primes_to(N)
        self.x = list(range(1, knot))
        j = 1
        while j * knot < 2**lg:
            self.x.extend(i * j for i in range(knot, 2 * knot))
            j *= 2
        self.x.append(j * knot)
        assert self.x[:H] == list(range(1, H + 1))
        self.num = (knot + 1) ** 3
        self.den = knot**3
        self.look = []
        for x in self.x:
            cand = []
            for d in range(2, 30):
                t = d * x
                i = bisect_left(self.x, t)
                if i == len(self.x):
                    break
                a, b = self.x[i - 1], self.x[i]
                cand.append((i, t - a, b - a))
            self.look.append(cand)

    def step(self, lo, hi, p, k):
        t = p - 1
        b = t - k
        assert 0 < k < t
        U = hi.a
        C = hi.b
        r = self.num
        s = self.den
        # A,C majorize all nodes and all x larger than the grid.
        Anew = U + ceil(U + W, b)
        Cnew = C + ceil(
            C * (r * p * (7 * t * t + 12 * t + 6) + (r - s) * t**3), s * b * t * t * p
        )
        # Geometric tail from multiplier d+Y.
        depth = 2
        while depth < 30 and p ** (depth - 2) < 10**20:
            depth += 1
        tail = []
        for j in range(depth + 1):
            a = (j * t + 1) * U
            c = r * C * ((j * t) ** 3 + (3 * j * j + 3 * j + 1) * t * t + (6 * j + 6) * t + 6)
            tail.append((a * s * t * t, c))
        denom = t**3 * s
        low = []
        high = []
        L = lo.g
        F = hi.g
        R = W - hi.g[0]
        Q = W - lo.g[0]
        assert 0 < R <= Q <= W
        for x, checks, f, g in zip(self.x, self.look, L, F):
            d = min(depth, len(checks) + 2)
            a, c = tail[d]
            v = ceil(x * (a + c * x * x), denom)
            u = 0
            for i in range(d - 3, -1, -1):
                j, l, h = checks[i]
                if l == h:
                    V = F[j]
                    Y = L[j]
                else:
                    V = ceil((h - l) * F[j - 1] + l * F[j], h)
                    Y = ((h - l) * L[j - 1] + l * L[j]) // h
                u = Y + (u - Y) // p
                v = V + ceil(v - V, p)
            y = f + t * (u - f) // (p * b)
            z = g + ceil(t * (v - g), p * b)
            if x >= k:
                y += R * (x - k) // b
                z += ceil(Q * (x - k), b)
            else:
                y = max(f + t * (u - f) // (p * (t - x)), y + Q * (x - k) // (t - x))
                z = max(g + ceil(t * (v - g), p * (t - x)), z + ceil(R * (x - k), t - x))
            assert 0 <= y <= z
            low.append(y)
            high.append(z)
        return (Bound(self.x, low, Anew, Cnew, True), Bound(self.x, high, Anew, Cnew, False))

    def initial(self, first=73):
        c = tail_start(self.N)
        F = [c * x**3 for x in self.x]
        lo = Bound(self.x, F, 0, c, True)
        hi = Bound(self.x, F, 0, c, False)
        for p in self.pp[::-1]:
            if p < first:
                break
            lo, hi = self.step(lo, hi, p, key(p))
        return lo, hi

    def small(self, init, omit=0, first=73, km=None, base=3):
        pp = [p for p in self.pp if p < first and p != omit]
        assert omit < first
        km = km or {}
        ks = [km.get(p, key(p)) for p in pp]
        tab = {len(pp): init}
        for j in reversed(range(base, len(pp))):
            tab[j] = self.step(*tab[j + 1], pp[j], ks[j])
        return pp, ks, tab


def costinf(mesh, init, omit=0, base=3, km=None, drop=10**26, cut=11):
    pp, k, T = mesh.small(init, omit, km=km, base=base)
    out, rem = prices(k, pp, T, base=base, cut=cut, drop=drop)
    for r, b in enumerate(rem):
        if b:
            out[("R", r)] = {r: b}
    lo, hi = T[base]
    p = 7
    v = 11
    t = p - 1
    j = v + 2
    B = (j * t + 1) * 6 * hi.a
    C = (
        hi.b
        * 216
        * mesh.num
        * ((j * t) ** 3 + (3 * j * j + 3 * j + 1) * t * t + (6 * j + 6) * t + 6)
    )
    tail = ceil((B * t * t * mesh.den + C) * S, (W - hi(1)) * p**v * t**3 * mesh.den)
    return {n: values(V) for n, V in out.items()}, tail, T
