"""Independent rational spot checks for the common obstruction.

Rebuild the tail once. On selected schedules, use literal rational
expectations, forward differences, and the actual 39 rows instead of
the precomputed integer linear forms. This is supplementary to limits.py.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product

import audit
import check
import limits as L


def geom(p, depth):
    return [
        (j, F(p if j == depth else p - 1, p ** (j - 1))) for j in range(2, depth + 1)
    ]


def slope_check(grid, old, p, k):
    rule = geom(p, L.depth(p))
    t = p - 1
    out = grid.step(grid.feed(old, p), p, k)
    A = grid.evaluate(old, grid.x[-1])

    def val(x):
        if x >= len(A):
            return A[-1] + old[-1] * (x + 1 - len(A))
        return A[x]

    @lru_cache(None)
    def rise(x):
        return (sum(w * val(j * x) for j, w in rule) - val(x)) / p

    c = F(t, t - k)
    cap = max(F(1, p), F(t - k - 1, t))

    def eta(x, r=c):
        return 1 / max(1 - F(x, t), 1 / r)

    def loss(x, r=c):
        return max(0, 1 - r * (1 - F(x, t)))

    def original(x, r):
        a = rise(x)
        return val(x) + L.W * loss(x, r) + r * a - (r - eta(x, r)) * min(a, L.W / r)

    h = eta(1) * rise(1)
    for i, x in enumerate(grid.x):
        a, b = rise(x), rise(x + 1)
        core = (
            (loss(x + 1) - loss(x)) * L.W
            + val(x + 1)
            - val(x)
            + eta(x + 1) * (b - a)
            + (eta(x + 1) - eta(x)) * min(a, L.W * cap)
        )
        assert out[i] == core * L.W // (L.W - h)
        assert core <= original(x + 1, c) - original(x, c)
    # A non-integral interpolation, checked at every node.
    if k < t - 1:
        r = F(t, t - k - 1)
        g = grid.step(grid.feed(old, p), p, k + 1)
        q = (2 * c + r) / 3
        base = original(1, q)
        assert base < L.W
        for x, a, b in zip(grid.x, out, g):
            assert (2 * a + b) * (L.W - base) <= 3 * L.W * (
                original(x + 1, q) - original(x, q)
            )
    return out


def verify_one(grid, s, cfg, rows):
    for p, k in zip((23, 19, 17, 13), reversed(cfg)):
        s = slope_check(grid, s, p, k)
    G = [F(x, L.W) for x in grid.evaluate(s, 252)]
    terms = {(i, j): {} for i, j in product(range(7), range(6))}
    # Joint distributions of sitewise (Y,X), never separated.
    target = F(L.RATIO, L.UNIT)
    for site, (z, t) in enumerate(zip(L.Z, L.T)):
        av = [[0, 0], [0, 0]]
        for a, b in terms:
            mass = (F(6, 7**a) if a else 1) * (F(10, 11**b) if b else 1)
            av[int(a > 0)][int(b > 0)] += (
                mass
                * sum(w * G[(1 + b) * (Y[site] + a * X[site])] for w, Y, X, *v in rows)
                / L.MASS
            )
        d7 = [
            F(sum(w * max(0, A[site] - d) for w, Y, X, A, B, C in rows), 6 * L.MASS)
            for d in range(7)
        ]
        d11 = [
            F(sum(w * max(0, B[site] - e) for w, Y, X, A, B, C in rows), 10 * L.MASS)
            for e in range(7)
        ]
        cr = [
            F(77 * sum(w * max(C[site], b) for w, Y, X, A, B, C in rows), 60 * L.MASS)
            for b in range(7)
        ]
        for a, b, q in product(range(7), repeat=3):
            y = 7 - z - F(a, 6)
            x = 11 - t - F(b, 10)
            v = (
                ((x - 1) * (y - 1) - F(77 * q, 60)) * av[0][0]
                + (x - 1) * av[1][0]
                + (y - 1) * av[0][1]
                + av[1][1]
            )
            assert v + x * d7[a] + y * d11[b] + cr[q] >= target * x * y
    # An exact single-coordinate comparison at the critical site.
    U = [0] + [sum(w * G[j * x] for j, w in geom(11, 6)) for x in range(1, 43)]
    assert U[1] <= 1
    base = F(10, 99) * U[1]
    for site in (3, 6):
        z, t = L.Z[site], L.T[site]
        for r0 in [22, 26, 33, 100]:
            c = F(110, 110 - r0)
            amounts = []
            for a in range(7):

                def gamma(X, Y, B, C):
                    r = F(10 * t + B, 11) + a * C
                    x = Y + a * X
                    g = max(0, 1 - c * (1 - r / 10))
                    e = 1 / max(1 - r / 10, 1 / c)
                    return G[x] + g + e * (U[x] - G[x]) / 11

                amounts.append(
                    sum(
                        w * gamma(X[site], Y[site], B[site], C[site])
                        for w, Y, X, A, B, C in rows
                    )
                    / L.MASS
                )
            for d in range(7):
                y = 7 - z - F(d, 6)
                over = F(
                    sum(w * max(0, A[site] - d) for w, Y, X, A, B, C in rows),
                    6 * L.MASS,
                )
                v = (y - 1) * amounts[0] + sum(
                    F(6, 7**a) * amounts[a] for a in range(1, 7)
                )
                assert v + over * (1 - base) >= target * y
    print("Exact rational check", cfg, "PASS", flush=True)


def main():
    _, rows = L.distributions()
    shape = check.geometry("n170")[3]
    actual = audit.raw(audit.crt_sites("n170", *shape))
    assert (
        L.Z in actual
        and L.T in actual
        and all(v in actual for _, *cols in rows for v in cols)
    )
    grid, s = L.base()
    for cfg in [(4, 4, 4, 8), (3, 4, 6, 6), (4, 4, 6, 6)]:
        verify_one(grid, s, cfg, rows)


if __name__ == "__main__":
    main()
