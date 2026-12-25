"""Costs for the two orders of adding a first tower.
Rows encode nonnegative hinge coefficients. All final rounding is upward.
"""

from tables import ceil, high_tail, H, S
from math import gcd
from collections import Counter

UNIT = 10**11


def simplify(rows):
    # Merge proportional nonnegative vectors exactly.
    out = Counter()
    for row in rows:
        g = gcd(*row)
        if g:
            out[tuple(x // g for x in row)] += g
    return sorted(([x * g for x in row] for row, g in out.items()), key=sum, reverse=True)


def curvature(a):
    return [a[0]] + [x - y for x, y in zip(a[1:], a)]


def up(x):
    assert x >= 0
    return ceil(x * UNIT, S)


def charge(p, K, V):
    # A cap of 1 or 2 puts the remaining mass at v=V. Otherwise use the first
    # V terms of (p-1)/p**v, with the entire omitted tail paid separately.
    # K is a convex price at 1..6(V+1), K(1)=0.
    # 0 is the lift-free column, 1,...,v are the other columns.
    # The zero column is added last (+) or first (-) in every unit layer.
    gain = [0] * 10
    other = [0] * 10
    constant = 0
    extra = []
    for v in range(V, 0, -1):
        den = p**v
        num = p if V <= 2 and v == V else p - 1
        c = v + 1
        constant += ceil(num * K[c], den)
        for off, h in ((v, 0), (0, 5)):
            prev = rest = 0
            for j in range(1, 6):
                a = j * c
                t = K[a + off + 1] - K[a + off]
                u = K[a + c] - K[a] - t
                assert t >= prev and u >= rest
                gain[h + j - 1] += ceil(num * (t - prev), den)
                other[h + j - 1] += ceil(num * (u - rest), v * den)
                prev, rest = t, u
        extra.append([up(a) for a in other])
    base = curvature([K[j + 1] - K[j] for j in range(1, 6)])
    return [up(a) for a in base + gain], extra, constant


def packet(D, slope, p=7, V=11):
    assert (V + 1) * 6 <= H and V in (1, 2, 11) and (V == 11 or slope == 0)
    main = []
    other = []
    top = high_tail(p, V, slope)
    for n, K in D.items():
        a, b, c = charge(p, K, V)
        top += c
        main.append(a)
        other.extend(b)
    return up(top), simplify(main), simplify(other)


def dump(name, pkt):
    C, A, B = pkt
    with open(name, "w") as f:
        print(UNIT, C, len(A), len(B), file=f)
        for bank in (A, B):
            for t in bank:
                print(*t, file=f)
