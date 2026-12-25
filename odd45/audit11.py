"""Cross-check the closest rows for the 11-adic restriction without C++.

This repeats the support optimization on literal residues, generates the
group coefficients by sorting individual columns, and computes the credits
with fractions. It shares the large-prime diagonal and the ray input.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import accumulate, product
from math import ceil, lcm, prod

import audit
import audit_pairs
import check
import infinite
import pair_check
import rayproof
import tailone
from block_rates import PAIR, TRIPLE
from tables import W, S

NAME = "square11"
ONE = (
    3,
    "2343344121121121",
    "3233323223112112",
    230987388515092828,
    230987400000000000,
    235345600110431513,
)
TWO = (
    4,
    "2233434113113113",
    "1111211422422633",
    "5343223112112112",
    49329155742634110,
    49329160000000000,
)
THREE = (
    3,
    "2234334113113113",
    "1131112233233344",
    "2111211422533522",
    671383658190364147,
    671479184000000000,
)


def curves(mesh, init):
    D, _, tab = infinite.costinf(mesh, init, base=4, cut=11, drop=10**26, km={13: 4})
    E, tl = tailone.convert(D, tab[4])
    lo, hi = tab[4]

    def profile(x):
        def q(y):
            return F(hi(y) - lo(1), W - hi(1)) if y > 1 else F(0)

        z = q(x)
        d = (q(2 * x) - z) / 11
        c = F(11, 8)
        a = F(x, 11)
        inv = min(c, F(11, 11 - x)) if x < 3 else c
        return max(0, 1 - c * (1 - a)) + z + c * d - (c - inv) * min(d, 1 / c)

    def lower1():
        return F(lo(2) - hi(1), 10 * (W - lo(1)))

    assert all(
        sum(K[x] for K in E.values()) >= S * (profile(x) - lower1()) / (1 - profile(1))
        for x in range(2, 73)
    )
    print(
        "The normalized diagonal covers the rational upper estimates at all 72 nodes",
        flush=True,
    )
    # Check the positive step kernels by direct differences for every hinge.
    for r in range(1, 72):

        def delta(j):
            return int(j >= r)

        for e in (0, 1):
            prev = 0
            for x in range(1, 72):
                g = F(1, 11 - min(3, x + 1 - e))
                v = (
                    (1 - g) * delta(x) + g * delta(2 * x + 1)
                    if e == 0
                    else g * delta(2 * x)
                )
                assert prev <= v
                prev = v
    print("Height-one hinge kernels passed", flush=True)
    audit_pairs.NEAR[NAME] = ONE
    audit_pairs.first(NAME, E, check.makepacket((E, tl)))


def groups(P, values):
    """Start with all individual columns and sort them in each order."""
    m = len(P.primes)
    r = len(P.orders)
    rules = defaultdict(lambda: defaultdict(list))
    base = [F(0) for j in range(1 << m)]
    for vv in product(*[range(h + 1) if h else range(12) for h in P.heights]):
        wd = prod(
            F(1, p ** (v - 1)) if v == h else F(p - 1, p**v)
            for p, h, v in zip(P.primes, P.heights, vv)
            if v
        )
        mask = sum(2**i for i, x in enumerate(vv) if x)
        d = prod(x + 1 for x in vv)
        if d > 12:
            continue
        base[mask] += wd * sum(K[d] for K in values.values())
        cols = list(product(*(range(x + 1) for x in vv)))
        for o, order in enumerate(P.orders):

            def opt(e):
                return order.index(sum(2**j for j, x in enumerate(e) if x))

            arranged = sorted(cols, key=opt)
            for e in arranged:
                loc = [j for j, v in enumerate(arranged) if opt(v) == opt(e)]
                count = len(loc)
                rules[e][mask * r + o].append((d, loc[0], loc[-1] + 1, F(wd, count)))
    return [ceil(x * P.unit / S) for x in base], rules


def compare(P, mesh, init, name0=NAME, sample=None):
    pair = len(P.primes) == 2
    case = sample or (TWO if pair else THREE)
    i, z, t, u, num, den = case
    shape = check.geometry(name0)[i]
    A = sorted(audit.raw(audit.crt_sites(name0, *shape)))
    Z, T, U = [tuple(map(int, x)) for x in (z, t, u)]
    assert all(x in A for x in (Z, T, U) if x)
    cols = list(zip(*A))
    n = len(Z)

    def score(bill):
        return max(map(sum, zip(*(map(v.__getitem__, q) for v, q in zip(bill, cols)))))

    needle = [str(i), z, t] if pair else [str(i), z, t, u]
    name = name0 + ("pairs" if pair else "triples") + ".txt"
    for line in pair_check.read_lines(check.DATA / name):
        if line.startswith(" ".join(needle) + " "):
            w = list(map(int, line.split()[len(needle) :]))
            break
    else:
        raise KeyError(needle)
    sz = len(P.primes)
    m = 1 << sz
    assert len(w) == m * n
    codes = [Z, T] if pair else [Z, T, U]
    weights = [sum(w[j::n]) for j in range(n)]
    factors = [[0] * n for _ in range(m)]
    holes = [[0] * n for _ in range(m)]
    goal = 0
    sig = [
        sum(F(1, p**j) for j in range(h)) if h else F(p, p - 1)
        for p, h in zip(P.primes, P.heights)
    ]
    unit = prod(x.denominator for x in sig)
    for j, y in enumerate(weights):
        if not y:
            continue
        L = [F(p - v[j]) - 2 * (q - 1) for p, v, q in zip(P.primes, codes, sig)]
        vol = prod(L)
        goal += y * P.unit * unit * vol
        for k in range(1, m):
            sub = [r for r in range(sz) if (k >> r) & 1]
            if len(sub) > 1:
                val = prod(sig[r] / L[r] for r in sub)
            else:
                r = sub[0]
                val = (sig[r] - 1) / L[r]
            amount = val * y * vol * unit
            assert amount.denominator == 1
            holes[k][j] = int(amount)
        for k in range(m):
            rate = prod(1 / L[r] if (k >> r) & 1 else 1 - 1 / L[r] for r in range(sz))
            credit = sum(
                prod(sig[r] / (L[r] - 1) for r in range(sz) if (s >> r) & 1)
                for s in range(1, m)
                if s.bit_count() > 1 and not (s & k)
            )
            amount = rate * (1 - credit) * vol * unit
            assert amount >= 0 and amount.denominator == 1
            factors[k][j] = int(amount)
    assert goal == den
    total = 0
    for k in range(1, m):
        floor = 2 if k.bit_count() == 1 else 0
        total += P.unit * score(
            [[l * max(0, x - floor) for x in range(7)] for l in holes[k]]
        )
    base = 2 + sz
    if sample is None:
        D, _, tab = infinite.costinf(
            mesh, init, base=base, cut=11, drop=10**26, km={13: 4, 17: 5, 19: 5}
        )
        label = "ec228.xz" if pair else "ec3_228.xz"
    else:
        import tables
        from verify_deep import thresholds

        ks = thresholds(name0)
        ks[4:7] = [3, 5, 5]
        p, tab = tables.suffix(ks, base=base)
        D, _ = tables.normalized(ks, base=base, cut=11, drop=10**26)
        label = f"{name0}r{sz}.xz"
    D = rayproof.factorize(D, check.DATA / label, 13 if pair else 17)
    const, R = groups(P, D)
    tails = P.tail(*tab[base])
    for k in range(m):
        y = [a * b for a, b in zip(factors[k], weights)]
        total += sum(y) * const[k]
        H = [
            max(sum(a * max(0, x - j) for a, x in zip(y, q)) for q in A)
            for j in range(8)
        ]
        total += sum(
            (H[j - 1] - 2 * H[j] + H[j + 1]) * tails[k][j - 1] for j in range(1, 7)
        )
    full = list(map(sum, zip(*D.values())))
    split = []
    for j in range(1, 72):
        b = full[j + 1] - 2 * full[j] + full[j - 1]
        assert b >= 0
        if b:
            split.append([b * max(0, x - j) for x in range(73)])
    for e, ops in R.items():
        rows = D.items() if max(e) <= 1 else enumerate(split)
        summary = defaultdict(list)
        for col, terms in ops.items():
            summary[tuple(terms)].append(col)
        multipliers = []
        per = []
        for terms, cs in summary.items():
            multipliers.append(
                [
                    sum(factors[k // m][j] * w[(k % m) * n + j] for k in cs)
                    for j in range(n)
                ]
            )
            common = lcm(*(q.denominator for _, _, _, q in terms))
            per.append(
                ([(d, a, b, int(q * common)) for d, a, b, q in terms], common * S)
            )
        for label, K in rows:
            bill = [[0] * 7 for _ in range(n)]
            for g, (clauses, h) in zip(multipliers, per):
                rates = [
                    -(
                        -sum(
                            (K[j * d + b] - K[j * d + a]) * q for d, a, b, q in clauses
                        )
                        * P.unit
                        // h
                    )
                    for j in range(1, 6)
                ]
                for x, v in enumerate(accumulate(rates), 2):
                    for j, y in enumerate(g):
                        bill[j][x] += v * y
            if pair and U and label == 13 and not any(e):
                total += sum(b[x] for b, x in zip(bill, U))
            else:
                total += score(bill)
    assert total == num < den, (total, num, den)
    print("Direct comparison", P.primes, num, den, "slack", den - num, flush=True)


if __name__ == "__main__":
    mesh = infinite.Mesh()
    init = mesh.initial()
    curves(mesh, init)
    for spec in (PAIR, TRIPLE):
        compare(spec, mesh, init)
    print("PASS")
