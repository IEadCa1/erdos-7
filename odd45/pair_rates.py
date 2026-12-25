"""Projection on 7,11 simultaneously, auxiliary integer prices."""

from collections import defaultdict
from math import lcm
from tables import S, ceil

U = 10**10
ORDERS = ((3, 2, 1, 0), (0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1))


def horizons(maxd, cap=0):
    for a in range(3 if cap else maxd):
        for b in range(maxd // (a + 1)):
            d = (a + 1) * (b + 1)
            mask = (a > 0) + 2 * (b > 0)
            z = (7 if cap and a == 2 else 6 if a else 1) * (10 if b else 1)
            yield a, b, d, mask, z, 7**a * 11**b


def packets(D, slope, K=12, r=4, depth=1, cap=0):
    """power pair (e,f) uses a joint table, or split by the original hinges outside depth."""
    assert r == 4 and K == 12 and depth == 1
    L = 7 ** (K - 1) * 11 ** (K - 1) * lcm(*range(1, K + 1))
    Ksum = list(map(sum, zip(*D.values())))
    b = [Ksum[2]] + [Ksum[j + 1] + Ksum[j - 1] - 2 * Ksum[j] for j in range(2, K * 6)]
    assert min(b) >= 0 and Ksum[1] == 0 and len(Ksum) == 6 * K + 1
    single = [[max(0, i - j) * a for i in range(K * 6 + 1)] for j, a in enumerate(b, 1) if a]
    const = [0] * 4
    assert cap in (0, 2)
    p7 = L * 15 // 7 if cap else L * 13 // 6
    total = [L, p7, L * 21 // 10, p7 * 21 // 10]
    # A common denominator clears both conditional geometric laws and the group sizes.
    assert L % 60 == 0
    bins = defaultdict(lambda: defaultdict(list))
    for a, h, d, mask, num, den in horizons(K, cap):
        assert L % den == 0
        coef = (L // den) * num
        const[mask] += coef * Ksum[d]
        total[mask] -= coef * d
        sizes = [1, a, h, a * h]
        for o, order in enumerate(ORDERS[:r]):
            first = 0
            for group in order:
                size = sizes[group]
                if not size:
                    continue
                assert coef % size == 0
                for e in range(1, a + 1) if group & 1 else [0]:
                    for f in range(1, h + 1) if group & 2 else [0]:
                        bins[e, f][mask * r + o].append((d, first, size, coef // size))
                first += size
            assert first == d
    assert min(total) >= 0

    def up(x):
        assert x >= 0
        return ceil(U * x, S * L)

    rows = []
    for (e, f), parts in sorted(bins.items()):
        # identical coefficient maps in different orders may be joined
        groups = defaultdict(list)
        for col, terms in parts.items():
            groups[tuple(terms)].append(col)
        forms = []
        for terms, cols in groups.items():
            coeff = []
            for j in range(1, 6):
                coeff.append([(j * d + x + sz, j * d + x, c) for d, x, sz, c in terms])
            forms.append((cols, coeff))
        bank = []
        for C in D.values() if max(e, f) <= depth else single:
            line = tuple(
                up(sum((C[i] - C[j]) * z for i, j, z in terms))
                for cols, group in forms
                for terms in group
            )
            if any(line):
                bank.append(line)
        if bank:
            rows.append(([c for c, t in forms], bank))
    return [up(x) for x in const], [up(x * slope) for x in total], rows


def writepkt(name, pkt, r, cap=0):
    c, t, rows = pkt
    with open(name, "w") as f:
        print(U, r, len(rows), cap, file=f)
        print(*c, *t, file=f)
        for forms, bank in rows:
            print(len(forms), len(bank), file=f)
            for cols in forms:
                print(len(cols), *cols, file=f)
            for v in bank:
                print(*v, file=f)
