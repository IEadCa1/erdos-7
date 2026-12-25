"""A dual certificate for a fixed family of comparisons, not for the covering problem.
The test uses lower numbers, does not charge the high tail and needs only Python.
"""

from collections import defaultdict
from itertools import product

import check
import tables
import spectrum
import domain

U = 10**11
S = tables.S
W = tables.W
T = 10**8
XID = 3
Z = tuple(map(int, "2234334113113113"))
BREAKS = (0, 2, 3, 4, 5, 6, 7, 8)
if not __debug__:
    raise RuntimeError("Assertions required")


def floor_cost(K):
    # Lower computation independent of the final upper rounding.
    base = spectrum.curvature([K[j + 1] - K[j] for j in range(1, 6)])
    direct = [0] * 10
    rest = [0] * 10
    c = 0
    other = []
    for v in range(11, 0, -1):
        d = v + 1
        c += 6 * K[d] // 7**v
        for a, idx in [(v, 0), (0, 5)]:
            t = [K[d * j + a + 1] - K[d * j + a] for j in range(1, 6)]
            y = [K[d * (j + 1)] - K[d * j] - t[j - 1] for j in range(1, 6)]
            for i, (x, b) in enumerate(zip(spectrum.curvature(t), spectrum.curvature(y)), idx):
                assert x >= 0 and b >= 0
                direct[i] += 6 * x // 7**v
                rest[i] += 6 * b // (v * 7**v)
        other.append([x * U // S for x in rest])
    return [x * U // S for x in base + direct], other, c


def lower():
    k = list(map(int, (check.DATA / "k105.txt").read_text().split()))
    assert len(k) == 105
    pp, tab = tables.suffix(k)
    kept, _ = tables.prices(k, pp, tab, cut=check.CUT, drop=check.DROP)
    lo, hi = tab[3]
    r = [0] + [v * S // (W - lo(1)) for v, _ in tables.hinges(lo, hi, tables.H)]
    for V in kept.values():
        for j, x in V.items():
            r[j] -= x
    vv = list(kept.values()) + [{j: x} for j, x in enumerate(r) if x > 0]
    top = 0
    main = []
    others = []
    for V in vv:
        a, b, c = floor_cost(tables.values(V))
        top += c
        main.append(a)
        others.extend(b)
    return top * U // S, spectrum.simplify(main), spectrum.simplify(others)


def group_rows(packet):
    c, main, others = packet
    d = defaultdict(lambda: [0] * 15)
    for v in main + [[0] * 5 + u for u in others]:
        priority = [4 * x for x in v[:5]] + v[5:]
        key = tuple(sorted(range(15), key=lambda j: -priority[j])[:2])
        for j, x in enumerate(v):
            d[key][j] += x
    return c, [d[k] for k in sorted(d)]


def phi(a, x):
    return sum(v * max(0, x - j) for j, v in enumerate(a, 1))


def check_lower():
    c, groups = group_rows(lower())
    label, X = check.geometry("n105")[XID]
    A = set(domain.actions(X))
    assert label == (1, 0, 0) and Z in A
    data = defaultdict(list)
    for line in (check.DATA / "dual.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        i, k, x, p = line.split()
        x = tuple(map(int, x))
        assert x in A and int(p) > 0
        data[int(i), int(k)].append((x, int(p)))
    den = 8 * 42 * T * U
    worst = 2 * den
    for i, (a, b) in enumerate(zip(BREAKS, BREAKS[1:])):
        D = [data.pop((i, j)) for j in range(-1, len(groups))]
        assert all(sum(p for _, p in t) == T for t in D)
        # Affine on each theta interval and each unit interval of the shift.
        for s, z in enumerate(Z):
            base = 0
            last = 0
            first = 0
            for v, Q in zip(groups, D[1:]):
                for x, p in Q:
                    base += p * phi(v[:5], x[s])
                    last += p * phi(v[5:10], x[s])
                    first += p * phi(v[10:], x[s])
            for shift, h in product(range(7), (a, b)):
                overflow = sum(p * max(0, x[s] - shift) for x, p in D[0])
                nom = 8 * (
                    (6 * z + shift) * U * T
                    + 6 * c * T
                    + overflow * U
                    + (6 * (6 - z) - shift) * base
                )
                nom += 6 * (h * last + (8 - h) * first)
                assert nom > den
                worst = min(worst, nom)
    assert not data
    print("PASS uniform-order obstruction", len(groups), "groups", len(BREAKS) - 1, "intervals")
    print("Lower ratio", worst, "/", den, "at least", worst * 10**9 // den, "/ 1000000000")
    return worst, den


if __name__ == "__main__":
    check_lower()
