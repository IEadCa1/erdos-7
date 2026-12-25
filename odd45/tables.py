"""Integer interval arithmetic for the diagonal and nonnegative price kernels."""

from math import isqrt
from itertools import islice, count

W = 10**32
S = 10**17
H = 72


def ceil(a, b):
    return -(-a // b)


def primes(n):
    return list(
        islice((p for p in count(3, 2) if all(p % d for d in range(3, isqrt(p) + 1, 2))), n)
    )


class Diagonal:
    def __init__(self, g, a, b):
        self.g, self.a, self.b = g, a, b

    def __call__(self, x):
        return self.g[x] if x < len(self.g) else self.a * x + self.b


def advance(p, k, lo, hi):
    t = p - 1
    b = t - k
    assert 0 < k < t

    def one(f, other, sgn):
        def div(x, y):
            return sgn * ((sgn * x) // y)

        r = max(0, W - other(1))
        rr = max(0, W - f(1))
        a = f.a + div(f.a + r, b)
        c = f.b + div(-k * rr, b)
        H0 = len(f.g)
        g = [0] * H0
        for x in range(1, H0):
            j = max(2, ceil(H0, x))
            # E f((j+Y)x) for P(Y>=v)=p^{-v}
            z = f(j * x) + div(f.a * x, t)
            for i in range(j - 1, 1, -1):
                z = div(t * f(i * x) + z, p)
            V = f(x) + div(t * (z - f(x)), p * b)
            if x >= k:
                g[x] = V + div((x - k) * r, b)
            else:
                g[x] = max(
                    f(x) + div(t * (z - f(x)), p * (t - x)), V + div((x - k) * rr, t - x)
                )
        return Diagonal(g, a, c)

    return one(lo, hi, 1), one(hi, lo, -1)


def suffix(ks, base=3, pp=None):
    pp = primes(len(ks)) if pp is None else pp
    assert len(pp) == len(ks)
    lo = hi = Diagonal([0] * max(H + 1, max(ks) + 1), 0, 0)
    tab = {len(ks): (lo, hi)}
    for j in range(len(ks) - 1, base - 1, -1):
        lo, hi = advance(pp[j], ks[j], lo, hi)
        assert 0 <= lo(1) <= hi(1) < W and lo.a <= hi.a and lo.b <= hi.b
        assert all(x <= y for x, y in zip(lo.g, hi.g))
        tab[j] = (lo, hi)
    return pp, tab


def hinges(lo, hi, top):
    # 1 <= j < top. At j = 1 the hinge mass is the first forward difference.
    for j in range(1, top):
        if j == 1:
            yield max(0, lo(2) - hi(1)), hi(2) - lo(1)
        else:
            yield max(0, lo(j + 1) + lo(j - 1) - 2 * hi(j)), hi(j + 1) + hi(j - 1) - 2 * lo(j)


def increment(p, k, x, e, lo, hi):
    # alpha=(x+p**(-e))/(p-1). gamma=1/(1-alpha)
    q = p**e
    t = p - 1

    def N(v):
        return (v + 1) * x + max(0, v - e + 1)

    if x >= k:
        return (W - hi(1)) * t // (q * (t - k)), ceil((W - lo(1)) * t, q * (t - k))
    den = (t - x) * q - 1
    assert den > t
    # gamma(alpha+1/q)-gamma(alpha) = t^2 q / (den * (den-t)).
    # B = sum_{v>=1} p^{-v} [D(N_v)-D(N_{v-1})].
    # For a finite support the slope is at most hi.a/W. With the
    # infinite-prime grid we use a linear plus cubic envelope instead.
    a = 0
    depth = 1
    while p**depth < W:
        depth += 1
    b = tail_b(hi, p, x + 1, depth)
    for v in range(depth, 0, -1):
        a = (a + lo(N(v)) - hi(N(v - 1))) // p
        b = ceil(b + hi(N(v)) - lo(N(v - 1)), p)
    return max(0, a * t * t * q // (den * (den - t))), ceil(b * t * t * q, den * (den - t))


def tail_b(hi, p, x, d):
    # Bound the scaled omitted increments. For the grid, drop each
    # subtrahend and majorize sum_{u>=1} p^(-u) D((d+u+1)x).
    t = p - 1
    if not hasattr(hi, "grid"):
        return ceil(hi.a * x, t)
    a = hi.a
    j = d + 2
    # gamma=(1+1/knot)^3 < 2.
    b = 2 * hi.b
    return ceil(
        a * x * (j * t + 1) * t * t
        + b * x**3 * ((j * t) ** 3 + (3 * j * j + 3 * j + 1) * t * t + (6 * j + 6) * t + 6),
        t**4,
    )


def guard(p, k, lo, hi):
    # c B_p(k) < 1-D(1).
    t = p - 1
    b = tail_b(hi, p, k, 28)
    for v in range(28, 0, -1):
        b = ceil(b + hi((v + 1) * k) - lo(v * k), p)
    assert b * t < (W - hi(1)) * (t - k), (p, k)


def kernel(p, k, e, top):
    # The column belonging to hinge r is first written as an increment,
    # then differenced. Each returned entry is a nonnegative fraction.
    t = p - 1
    q = p**e
    cols = [None]
    for r in range(1, top):
        u, d = 0, 1
        col = []
        for x in range(1, top):
            if e == 0 and x >= r:
                num, den = 1, 1
            else:
                j = max(1, e, (r + e) // (x + 1))
                num = t * q
                den = max((t - k) * q, (t - x) * q - 1) * p**j
            delta = num * d - u * den
            assert delta >= 0
            if delta:
                col.append((x, delta, den * d))
            u, d = num, den
        cols.append(col)
    return cols


def prices(ks, pp, tab, base=3, cut=11, top=H, emin=4, drop=10**25, knots=52, debug=False):
    """Return b-vectors of retained parts and the residual upper bounds.
    Keys are actual integer cofactors, or (suffix hinge, small part).
    A suffix hinge is dispersed at fixed proportions over the unknown
    suffix cofactors. The same proportions apply after all positive maps.
    """
    assert base <= cut <= len(ks) and 2 <= top <= H
    pools = {
        (r, 1): {r: l}
        for r, (l, h) in enumerate(hinges(*tab[cut], top), 1)
        if l > 0 and r <= knots
    }
    for i in range(cut - 1, base - 1, -1):
        p, k = pp[i], ks[i]
        lo, hi = tab[i + 1]
        guard(p, k, lo, hi)
        fresh = {}
        for e in range(emin + 1):
            q = p**e
            if e:
                a = 0
                v = {}
                for x in range(1, min(k, top - 1) + 1):
                    b, c = increment(p, k, x, e, lo, hi)
                    if b > a:
                        v[x] = b - a
                    a = c
                if v:
                    fresh[q] = v
            K = kernel(p, k, e, top)
            for n, vec in pools.items():
                if e and sum(vec.values()) * (p - 1) < drop * (p - 1 - k) * q:
                    continue
                out = {}
                for j, v in vec.items():
                    for x, y, d in K[j]:
                        u = y * v // d
                        if u:
                            out[x] = out.get(x, 0) + u
                if sum(out.values()) >= drop:
                    name = (n[0], n[1] * q) if isinstance(n, tuple) else n * q
                    assert name not in fresh
                    fresh[name] = out
        pools = fresh
        if debug:
            print("split", p, len(pools), flush=True)
    # Rescale b vectors as a fraction of 1-D(1). Each column rounded down.
    lo, hi = tab[base]
    rem = [0] + [ceil(b * S, W - hi(1)) for a, b in hinges(lo, hi, top)]
    out = {}
    for n, V in pools.items():
        a = {}
        for j, v in V.items():
            h = v * S // (W - lo(1))
            if h:
                a[j] = h
                rem[j] -= h
        if a:
            out[n] = a
    assert min(rem) >= 0
    return out, rem


def values(V, top=H):
    # weighted sum of the hinges at 1..top
    out = [0, 0]
    s = 0
    for j in range(1, top):
        s += V.get(j, 0)
        out.append(out[-1] + s)
    return out


def normalized(ks, cut=11, pp=None, base=3, top=H, **args):
    pp, tab = suffix(ks, base, pp)
    out, rem = prices(ks, pp, tab, base, cut, top=top, **args)
    for j, t in enumerate(rem):
        if t:
            out[("R", j)] = {j: t}
    lo, hi = tab[base]
    slope = ceil(hi.a * S, W - hi(1))
    return {n: values(v, top) for n, v in out.items()}, slope


def high_tail(p, vmax, slope):
    # `slope` times E[6(1+V) 1_{V>vmax} | V>=1]
    return ceil(6 * ((vmax + 2) * (p - 1) + 1) * slope, (p - 1) * p**vmax)
