"""Integer group prices for three coordinates. Mask bits are 7,11,13 in this order."""

from collections import defaultdict
from itertools import product
from math import lcm, prod
from fractions import Fraction as F
from tables import W, S, ceil
from pair_tail import moment

P = (7, 11, 13)
U = 10**9
BOUND = 12


def bits(v):
    return sum((a > 0) << i for i, a in enumerate(v))


def level(v):
    return prod(x + 1 for x in v)


def horizons(B=BOUND):
    for v in product(range(B), repeat=3):
        d = level(v)
        if d <= B:
            yield v, d


def columns(v):
    return product(*(range(x + 1) for x in v))


def actual_groups(v):
    result = [[] for _ in range(8)]
    for e in columns(v):
        result[bits(e)].append(e)
    return result


def moments(hi, lo, n=19):
    # An upper for each of the 6 diagonal samples, per active subset.
    # Sum the near region on the table, and pay for all large depths via a union bound.
    fees = [[F(0) for x in range(6)] for _ in range(8)]
    assert 0 <= lo(1) <= hi(1) < W
    for v in product(range(n + 1), repeat=3):
        d = level(v)
        if d <= BOUND:
            continue
        b = bits(v)
        w = prod(F(p - 1, p**a) for p, a in zip(P, v) if a)
        for x in range(1, 7):
            fees[b][x - 1] += w * F(hi(x * d) - lo(1), W - hi(1))
    for b in range(1, 8):
        ps = [p for i, p in enumerate(P) if b & (1 << i)]
        for k, C in ((1, hi.a), (3, 2 * hi.b)):
            e = sum(prod(moment(p, k, n if p == r else 0) for p in ps) for r in ps)
            for x in range(1, 7):
                fees[b][x - 1] += F(C * x**k, W - hi(1)) * e
    return [[ceil(y.numerator * U, y.denominator) for y in row] for row in fees]


def build(D, orders=tuple(range(8)), height=1):
    # D[n][t] is the normalized retained price K_n(t) scaled by S.
    L = prod(p ** (BOUND - 1) for p in P) * lcm(*range(1, BOUND + 1))
    ds = list(D.values())
    K = list(map(sum, zip(*ds)))
    beta = [K[2]] + [K[j + 1] + K[j - 1] - 2 * K[j] for j in range(2, 6 * BOUND)]
    assert len(K) == 6 * BOUND + 1 and min(beta) >= 0 and K[1] == 0
    simple = [[max(0, i - r) * c for i in range(len(K))] for r, c in enumerate(beta, 1) if c]
    budget = [0] * 8
    rules = defaultdict(lambda: defaultdict(list))
    for v, d in horizons():
        w = L
        for a, p in zip(v, P):
            if a:
                assert w % p**a == 0
                w = w // p**a * (p - 1)
        b = bits(v)
        budget[b] += w * K[d]
        G = actual_groups(v)
        for oi, o in enumerate(orders):
            j = 0
            for i in range(8):
                group = G[i ^ o]
                m = len(group)
                if not m:
                    continue
                assert w % m == 0
                for ef in group:
                    rules[ef][b * len(orders) + oi].append((d, j, m, w // m))
                j += m
            assert j == d

    def up(x):
        return ceil(U * x, S * L)

    banks = []
    for e, A in sorted(rules.items()):
        formats = defaultdict(list)
        for col, terms in A.items():
            formats[tuple(terms)].append(col)
        groups = []
        template = []
        for terms, cols in formats.items():
            groups.append(cols)
            for j in range(1, 6):
                template.append([(d * j + i + m, d * j + i, w) for d, i, m, w in terms])
        src = ds if max(e) <= height else simple
        lines = []
        for V in src:
            z = tuple(up(sum((V[a] - V[b]) * t for a, b, t in coeff)) for coeff in template)
            if any(z):
                lines.append(z)
        if lines:
            banks.append((groups, lines))
    return [up(x) for x in budget], banks


def write(path, const, banks, fees, norders=8):
    with open(path, "w") as fh:
        print(U, norders, len(banks), file=fh)
        print(*const, file=fh)
        for v in fees:
            print(*v, file=fh)
        for groups, rows in banks:
            print(len(groups), len(rows), file=fh)
            for g in groups:
                print(len(g), *g, file=fh)
            for row in rows:
                print(*row, file=fh)
