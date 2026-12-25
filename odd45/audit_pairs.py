"""Repeat the closest one-prime and two-prime comparisons without C++.
All masks are constructed from actual CRT residues. Option --exact also
recomputes the two finite diagonals with common integer denominators.
"""

from functools import lru_cache
from itertools import accumulate
from fractions import Fraction as F
import sys

import audit
import check
import tables
import spectrum
import short
import pair_rates
import pair_tail
import infinite

NEAR = {
    "no21": (
        0,
        "24113111211121113",
        "12112222422243435",
        230999964362600884,
        231000000000000000,
        231917527880220956,
    ),
    "c220": (
        3,
        "2244335112112112",
        "1212232252242242",
        269494818562833337,
        269495100000000000,
        270480883192507440,
    ),
    "n128": (
        3,
        "2343344112112112",
        "1211121353342242",
        230999831031043013,
        231000000000000000,
        231889066461407311,
    ),
    "gap37": (
        4,
        "2243334113113113",
        "1311121353242242",
        231004196592424619,
        231004200000000000,
        231812036333485950,
    ),
}
WORST = {
    "c220": (
        3,
        "2234334113113113",
        "1211121242252353",
        281790206575676240,
        281896760000000000,
    ),
    "n128": (
        3,
        "2234334113113113",
        "1211121242252353",
        390497157859771790,
        390723920000000000,
    ),
    "gap37": (
        3,
        "2234334113113113",
        "1211121242252353",
        390965987914077068,
        391992080000000000,
    ),
}


def entry(case, pair):
    mode = WORST if pair else NEAR
    j, z, t, *numbers = mode[case]
    labels = check.geometry(case)
    points = audit.crt_sites(case, *labels[j])
    acts = audit.raw(points)
    seen = []
    f = check.DATA / (case + ("pairs" if pair else "") + ".txt")
    for raw in f.read_text().splitlines():
        if raw.startswith("#") or not raw.strip():
            continue
        fields = raw.split()
        if int(fields[0]) != j or fields[1] != z or (pair and fields[2] != t):
            continue
        seen.append(list(map(int, fields[3 if pair else 2 :])))
    assert len(seen) == 1
    z = tuple(map(int, z))
    t = tuple(map(int, t))
    assert (
        z in (audit.raw(points, omit3=True) if case == "no21" else acts) and t in acts
    )
    return z, t, seen[0], acts, numbers


def first(case, D, packet):
    z, t, v, A, (expected, den, base) = entry(case, False)
    scale = 7 if case in ("c220", "c350") else 6
    n = len(z)
    a = v[:n]
    b = v[n : 2 * n]
    W = [x + y for x, y in zip(a, b)]
    q = v[2 * n :] or [2 * x for x in W]
    r = [scale * (6 - x) * y - d for x, y, d in zip(z, W, q)]
    c, main, other = packet
    top = sum(scale * x * y + d for x, y, d in zip(z, W, q))
    top += max(sum(max(x * h - u, 0) for x, h, u in zip(W, j, q)) for j in A)
    top = top * spectrum.UNIT + scale * sum(W) * c
    rows = audit.direct_rows([r, [scale * x for x in a], [scale * x for x in b]], A)
    top += audit.support(rows, main) + audit.support({x[5:] for x in rows}, other)
    assert top == base and den == 7 * scale * sum(W) * spectrum.UNIT
    # Recover the conversion to a fixed 11-placement by double summation.
    bill = spectrum.charge(7, D[11], 2 if case in ("c220", "c350") else 11)[0]
    vals = []
    for i in range(3):
        d = bill[5 * i : 5 * (i + 1)]
        vals.append([0, 0, *accumulate(accumulate(d))])

    def evaluate(u):
        return sum(
            r[j] * vals[0][x] + scale * a[j] * vals[1][x] + scale * b[j] * vals[2][x]
            for j, x in enumerate(u)
        )

    cost = top - max(map(evaluate, A)) + evaluate(t)
    assert cost == expected < den
    print(case, "fixed 11-placement", cost, den, "strict slack", den - cost, flush=True)


def second(case, pkt):
    z, t, w, A, (expected, den) = entry(case, True)
    n = len(z)
    assert len(w) == 4 * n
    cap = case == "c220"
    d, e, cross, zscale = (7, 1, 44, 35) if cap else (3, 4, 77, 60)
    g = [(47 if cap else 20) - d * x for x in z]
    h = [54 - 5 * y for y in t]
    W = [sum(w[j::n]) for j in range(n)]
    assert den == pair_rates.U * e * sum(a * b * k for a, b, k in zip(g, h, W))
    c, tail, banks = pkt

    def maxim(weights, f):
        return max(sum(v * f(x) for v, x in zip(weights, row)) for row in A)

    exact = cross * maxim(W, lambda x: x)
    exact += (1 if cap else 2) * maxim(
        [v * m for v, m in zip(W, h)], lambda x: max(0, x - 2)
    )
    exact += (F(1, 2) if cap else 2) * maxim(
        [v * m for v, m in zip(W, g)], lambda x: max(0, x - 2)
    )
    total = pair_rates.U * exact
    masks = []
    for i in range(4):
        factors = []
        for a, b, v in zip(g, h, W):
            sizes = (F(a, d) - 1, F(b, 5) - 1)
            coeff = zscale
            if not i & 1:
                coeff *= sizes[0]
            if not i & 2:
                coeff *= sizes[1]
            if not i:
                coeff -= cross
            assert int(coeff) == coeff
            factors.append(int(coeff))
        val = [a * b for a, b in zip(factors, W)]
        total += sum(val) * c[i] + maxim(val, lambda x: x) * tail[i]
        for order in range(4):
            masks.append(
                [a * b for a, b in zip(factors, w[order * n : (order + 1) * n])]
            )

    @lru_cache(None)
    def group(summary):
        weights = [
            [sum(masks[k][j] for k in block) for j in range(n)] for block in summary
        ]
        return audit.direct_rows(weights, A)

    for parts, prices in banks:
        # The main worker uses amounts per increment and a 40-choice direct
        # formula. Here use all actual placements and nonnegative hinge masses.
        rows = group(tuple(tuple(s) for s in parts))
        diffs = [
            tuple(v - (p[j - 1] if j % 5 else 0) for j, v in enumerate(p))
            for p in prices
        ]
        total += audit.support(rows, diffs)
    assert total == expected < den, (total, expected, den)
    print(case, "product region", total, den, "strict slack", den - total, flush=True)


def exact(k):
    p, tab = tables.suffix(k)
    pexact = list(p)
    if "--gmp" in sys.argv:
        from gmpy2 import mpz

        pexact = list(map(mpz, p))
    for i in (3, 4):
        g, W, a, b = short.exact(k, skip=i, pp=pexact)
        lo, hi = tab[i]
        assert all(lo(j) * W <= g[j] * tables.W <= hi(j) * W for j in range(1, len(g)))
        assert (
            lo.a * W <= a * tables.W <= hi.a * W
            and lo.b * W <= b * tables.W <= hi.b * W
        )
        print(
            "Exact rational comparison for",
            p[i],
            "through",
            p[-1],
            "bits",
            W.bit_length(),
            flush=True,
        )


def finite():
    k = list(map(int, (check.DATA / "k128.txt").read_text().split()))
    if "--exact" in sys.argv:
        exact(k)
    D, s = tables.normalized(k, cut=check.CUT, drop=check.DROP)
    first("n128", D, spectrum.packet(D, s))
    E, b = tables.normalized(k, base=4, cut=check.CUT, drop=check.DROP)
    second("n128", pair_rates.packets(E, b))


def height_two():
    k = list(map(int, (check.DATA / "k220.txt").read_text().split()))
    if "--exact" in sys.argv:
        exact(k)
    D, _ = tables.normalized(k, cut=check.CUT, drop=check.DROP)
    first("c220", D, spectrum.packet(D, 0, V=2))
    E, b = tables.normalized(k, base=4, cut=check.CUT, drop=check.DROP)
    second("c220", pair_rates.packets(E, b, cap=2))


def no37():
    mesh = infinite.Mesh()
    init = mesh.initial()
    data = check.unrestricted(mesh, init, 37)
    first("gap37", data[0], check.makepacket(data))
    D, _, tab = infinite.costinf(
        mesh, init, omit=37, base=4, km={11: 3, 13: 4}, cut=check.CUT, drop=check.DROP
    )
    c, _, banks = pair_rates.packets(D, 0)
    fees = pair_tail.fees(*tab[4], pair_rates.U)
    second("gap37", (c, fees, banks))


if __name__ == "__main__":
    finite()
    height_two()
    if "--long" in sys.argv:
        no37()
    print("PASS")
