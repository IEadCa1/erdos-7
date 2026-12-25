"""Extra checks independent of the C++ worker and the symmetry generators.
Default: raw CRT masks and group orbits, finite arithmetic, one tight witness.
Use --long to re-evaluate the tightest row of each unbounded test as well.
"""

from itertools import permutations, product
from fractions import Fraction as F
import sys

import check
import domain
import infinite
import short
import spectrum
import tables

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

# These keys select only supplementary cross-checks, never the main proof.
TIGHT = {
    "n105": (3, "2234334113113113", 230898676702341194, 231000000000000000),
    "no7": (0, "01000211221123223", 229786915054147758, 231000000000000000),
    "no9": (0, "14113113222322233334", 230132792646702864, 231008400000000000),
    "no15": (0, "1121112322342234334", 230539816262972602, 230991600000000000),
    "cap7": (5, "1112111224224435", 224469312022858464, 230991600000000000),
    "gap31": (0, "11311232323233434", 229734711122259500, 231004200000000000),
}


def crt_sites(case, label, X):
    # Residues 2 mod 3 and 4 mod 5 are killed. Unless missing, 9 kills 6.
    lifts = [0, 3, 6, 1, 4, 7] if case == "no9" else [0, 3, 1, 4, 7]
    r, i, c = label
    codes = [a for a in range(45) if a % 3 != 2 and a % 5 != 4]
    if case != "no9":
        codes = [a for a in codes if a % 9 != 6]
    if case != "no15":
        codes = [a for a in codes if not (a % 3 == r and a % 5 == 0)]
    codes = [a for a in codes if not (a % 9 == lifts[i] and a % 5 == c)]
    lookup = {(a % 9, a % 5): a for a in codes}
    assert len(codes) == len(X)
    return [lookup[lifts[j], d] for t, j, d in X]


def raw(codes, empty_base=False, omit3=False):
    # Work with actual residues, without a row/column mask construction.
    L = []
    for d in (3, 5, 9, 15, 45):
        if omit3 and d == 3:
            continue
        options = {tuple(int(n % d == a) for n in codes) for a in range(d)}
        options.discard((0,) * len(codes))
        L.append(options)
    return {tuple(sum(T) + int(not empty_base) for T in zip(*masks)) for masks in product(*L)}


def restore(codes, selected, label):
    # Enumerate full permutations fixing all marks instead of doing a BFS.
    block, leaf, c = label
    excluded = {c}
    if block >= 0:
        excluded.add(0)
    columns = sorted(set(range(4)) - excluded)
    holes = [0, 3, 6, 1, 4, 7] if len({n % 9 for n in codes}) == 6 else [0, 3, 1, 4, 7]
    rows = [[a for a in holes if a % 3 == r and a != holes[leaf]] for r in range(2)]
    I = {(a % 9, a % 5): i for i, a in enumerate(codes)}
    got = set()
    for c0, c1, d in product(
        permutations(rows[0]), permutations(rows[1]), permutations(columns)
    ):
        rmap = dict(zip(rows[0] + rows[1], c0 + c1))
        cmap = dict(zip(columns, d))
        idx = [I[rmap.get(a % 9, a % 9), cmap.get(a % 5, a % 5)] for a in codes]
        got.update(tuple(z[i] for i in idx) for z in selected)
    return got


def geometry():
    masks = nodes = 0
    for case in (*check.CASES, "no21", "square11", "n170", "c350"):
        shapes = check.geometry(case)
        bychart = [[] for _ in shapes]
        for i, j, z, *_ in check.witnesses(case, shapes):
            bychart[i].append(z)
        for i, (label, X) in enumerate(shapes):
            codes = crt_sites(case, label, X)
            A = raw(codes)
            assert A == set(domain.actions(X))
            B = (
                raw(codes, True)
                if case == "no7"
                else raw(codes, omit3=True)
                if case == "no21"
                else A
            )
            assert restore(codes, bychart[i], label) == B
            masks += len(B)
            nodes += len(bychart[i])
    print(
        "CRT and direct permutation check passed",
        masks,
        "effective load vectors",
        nodes,
        "representatives",
        flush=True,
    )


def scalar():
    K = list(map(int, (check.DATA / "k105.txt").read_text().split()))
    pp, T = tables.suffix(K)
    h, W, a, b = short.exact(K, skip=3)
    lo, hi = T[3]
    assert len(h) == max(K) + 1
    for x, y in enumerate(h[1:], 1):
        assert lo(x) * W <= tables.W * y <= hi(x) * W
    for y, f, g in ((a, lo.a, hi.a), (b, lo.b, hi.b)):
        assert f * W <= y * tables.W <= g * W
    print("Exact common denominator check passed", W.bit_length(), "bits", flush=True)


def kernels():
    # Verify the step-function kernel formula by a direct sum to the
    # first saturated point. Beyond it the geometric tail is exact.
    for p, k in ((11, 3), (13, 4), (17, 4), (31, 8)):
        t = p - 1
        for e in range(5):
            table = tables.kernel(p, k, e, 73)
            for r in (1, 2, 3, 7, 12, 19, 38, 72):
                M = {x: F(a, b) for x, a, b in table[r]}
                y = F(0)
                for z in range(1, 73):
                    y += M.get(z, 0)
                    eta = 1 / (1 - min(F(k, t), F(z * p**e + 1, t * p**e)))
                    a = (1 - eta / p) * int(z >= r and e == 0)
                    v = max(1, e)
                    while (v + 1) * z + v - e < r:
                        v += 1
                    # Explicitly sum after testing the argument, then add the tail.
                    for j in range(max(1, e), v + 3):
                        if (j + 1) * z + j - e >= r:
                            a += eta * F(t, p ** (j + 1))
                    a += eta * F(1, p ** (v + 3))
                    assert y == a
    print("Step kernels agree with geometric sums", flush=True)


def columns():
    # Exhaustive: actual 0-column first/last and tied remaining columns.
    # Test all pure basis hinges and all input loads, up to 3 extra columns.
    for v in (1, 2, 3):
        d = v + 1
        for h in range(1, d * 6):

            def K(z):
                return max(z - h, 0)

            for off in (0, v):
                L = [0, 0]
                R = [0, 0]
                for j in range(1, 6):
                    l = K(d * j + off + 1) - K(d * j + off)
                    L.append(L[-1] + l)
                    R.append(R[-1] + K(d * (j + 1)) - K(d * j) - l)
                for z in product(range(1, 7), repeat=d):
                    lhs = v * K(sum(z))
                    rhs = v * (K(d) + L[z[0]]) + sum(R[x] for x in z[1:])
                    assert lhs <= rhs
                    if min(z) == max(z):
                        assert lhs == rhs
    print("Two orders, exhaustive hinge check through four columns passed", flush=True)


def direct_rows(weights, A):
    # Different histogram construction: directly evaluate all hinges.
    rows = {
        tuple(
            sum(x * max(v - i, 0) for x, v in zip(w, z)) for w in weights for i in range(1, 6)
        )
        for z in A
    }
    kept = []
    for u in sorted(rows, key=sum, reverse=True):
        if not any(all(x <= y for x, y in zip(u, r)) for r in kept):
            kept.append(u)
    return kept


def support(rows, prices):
    # Integer dot products via coefficient extraction. All other
    # coefficients are bounded by sum(price)*max(entry), hence no carry.
    mx = max(map(max, rows))
    B = 1 << 88
    n = len(next(iter(rows)))
    shift = (n - 1) * 88
    pack = [sum(x << (i * 88) for i, x in enumerate(row)) for row in rows]
    total = 0
    for p in prices:
        assert len(p) == n and min(p) >= 0 and sum(p) * mx < B
        k = sum(x << (i * 88) for i, x in enumerate(reversed(p)))
        total += max(((f * k) >> shift) & (B - 1) for f in pack)
    return total


def tight(case, packet):
    i, code, top, den = TIGHT[case]
    charts = check.geometry(case)
    hits = [
        row
        for row in check.witnesses(case, charts)
        if row[0] == i and "".join(map(str, row[2])) == code
    ]
    assert len(hits) == 1
    _, _, z, a, b, q = hits[0]
    W = [x + y for x, y in zip(a, b)]
    R = [6 * (6 - t) * v - r for t, v, r in zip(z, W, q)]
    A = raw(crt_sites(case, *charts[i]))
    c, main, other = packet
    total = sum(6 * t * v + r for t, v, r in zip(z, W, q))
    if case != "cap7":
        total += max(sum(max(0, v * k - r) for k, v, r in zip(L, W, q)) for L in A)
    total = total * spectrum.UNIT + 6 * sum(W) * c
    rows = direct_rows([R, [6 * x for x in a], [6 * x for x in b]], A)
    total += support(rows, main)
    total += support({v[5:] for v in rows}, other)
    assert total == top and 42 * sum(W) * spectrum.UNIT == den and total < den
    print(case, "Python integer support check", top, den, flush=True)


if __name__ == "__main__":
    geometry()
    kernels()
    columns()
    scalar()
    tight("n105", check.finite())
    if "--long" in sys.argv:
        mesh = infinite.Mesh()
        init = mesh.initial()
        data = check.unrestricted(mesh, init)
        pkt = check.makepacket(data)
        for c in ("no7", "no9", "no15"):
            tight(c, pkt)
        tight("cap7", check.makepacket(data, True))
        tight("gap31", check.makepacket(check.unrestricted(mesh, init, 31)))
    print("PASS")
