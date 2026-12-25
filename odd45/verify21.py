"""Three-coordinate test for the absence of modulus 21. Run with python3 -B verify21.py."""

from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

import check
import domain
import infinite
import pair_check
import pair_rates
import pair_tail
import spectrum
import triple_rates


def first(exe, path, mesh, init, charts):
    data = check.unrestricted(mesh, init, 0)
    price = spectrum.charge(7, data[0][11], 11)[0]
    rows, totals = check.verify(exe, path, "no21", check.makepacket(data), allow_pairs=True)
    return pair_check.refine(charts, rows, totals, price)


def factor13(G):
    """Return just the n=13 row for the (0,0) exponent pair.
    The constant is not part of the maximum over locations.
    """
    a, _, rows = pair_rates.packets({13: G}, 0)
    groups, bank = rows[0]
    assert len(bank) == 1
    c = bank[0]
    out = [None] * 16
    for j, group in enumerate(groups):
        for i in group:
            assert out[i] is None
            out[i] = c[5 * j : 5 * j + 5]
    assert all(v is not None for v in out)
    return out


def column13(z, t, weights, pieces):
    n = len(z)
    table = []
    for i in range(n):
        g = 20 - 3 * z[i]
        h = 54 - 5 * t[i]
        masks = (4 * (g - 3) * (h - 5) - 77, 12 * (h - 5), 20 * (g - 3), 60)
        if sum(weights[i::n]):
            assert min(masks) >= 0
        cost = [0, 0]
        for j in range(5):
            cost.append(
                cost[-1]
                + sum(
                    weights[o * n + i] * masks[m] * pieces[4 * m + o][j]
                    for o in range(4)
                    for m in range(4)
                )
            )
        table.append(cost)
    return table


def refine_again(charts, rows, results, pieces):
    need = set()
    num = 0
    den = 1
    partial = 0
    left = 0
    assert len(rows) == len(results)
    sets = [list(domain.actions(X)) for label, X in charts]
    for (i, z, t, W, d), (score, j, bound) in zip(rows, results):
        if bound < d:
            if bound * den > num * d:
                num, den = bound, d
            continue
        partial += 1
        label, X = charts[i]
        candidates = sets[i]
        prices = column13(z, t, W, pieces)
        vals = [sum(row[a] for row, a in zip(prices, u)) for u in candidates]
        highest = max(vals)
        assert 0 <= highest <= bound
        stab = [
            p
            for p in pair_check.permutations(label, X)
            if pair_check.interchange(p, z) == z and pair_check.interchange(p, t) == t
        ]
        assert stab
        for u, v in zip(candidates, vals):
            actual = bound - highest + v
            if actual < d:
                if actual * den > num * d:
                    num, den = actual, d
                continue
            left += 1
            need.add((i, z, t, min(pair_check.interchange(p, u) for p in stab)))
    print(
        "Second pass",
        len(rows),
        "orbits;",
        partial,
        "require Z_13;",
        left,
        "remaining placements;",
        len(need),
        "triple orbits; largest closed ratio",
        check.upper(F(num, den)),
        flush=True,
    )
    return need


def second(exe, path, mesh, init, charts, need):
    rows = pair_check.pairs(charts, need, "no21")
    D, _, T = infinite.costinf(
        mesh, init, base=4, km={11: 3, 13: 4}, cut=check.CUT, drop=check.DROP
    )
    c, _, banks = pair_rates.packets(D, 0)
    tail = pair_tail.fees(*T[4], pair_rates.U)
    scores = pair_check.support(
        exe, path, charts, rows, (c, tail, banks), case="no21", allow_third=True
    )
    return refine_again(charts, rows, scores, factor13(D[13]))


def read_triples(charts, required):
    need = required.copy()
    out = []
    for line in pair_check.read_lines(check.DATA / "no21triples.txt"):
        if not line.strip() or line.startswith("#"):
            continue
        a, b, c, d, *v = line.split()
        i = int(a)
        z, t, u = (tuple(map(int, x)) for x in (b, c, d))
        need.remove((i, z, t, u))
        n = len(charts[i][1])
        weights = list(map(int, v))
        assert len(weights) == 8 * n and min(weights) >= 0 and 0 < sum(weights) <= 50000
        den = 0
        for j in range(n):
            w = sum(weights[j::n])
            if not w:
                continue
            numer = 1
            ratios = []
            for p, s in zip(triple_rates.P, (z[j], t[j], u[j])):
                L = (p - 1) * (p - s) - 2
                assert L > p - 1
                ratios.append(F(p, L - p + 1))
                numer *= L
            x, y, r = ratios
            assert x * y + y * r + r * x + x * y * r <= 1
            den += w * numer
        out.append((i, z, t, u, weights, den * triple_rates.U))
    assert not need
    return out


def third(exe, path, mesh, init, charts, need):
    rows = read_triples(charts, need)
    D, _, T = infinite.costinf(
        mesh, init, base=5, km={11: 3, 13: 4}, cut=check.CUT, drop=check.DROP
    )
    c, banks = triple_rates.build(D)
    lo, hi = T[5]
    tail = triple_rates.moments(hi, lo)
    triple_rates.write(path, c, banks, tail)
    with open(path, "a") as f:
        for label, X in charts:
            print(len(X), file=f)
            for s in X:
                print(*s, file=f)
        print(len(rows), file=f)
        for j, (i, z, t, u, w, den) in enumerate(rows):
            print(i, j, *z, *t, *u, *w, file=f)
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "6")
    with open(path) as f:
        proc = subprocess.run(
            [str(exe)], stdin=f, capture_output=True, text=True, check=True, env=env
        )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(rows)
    answers = []
    for j, (line, (i, z, t, u, w, den)) in enumerate(zip(lines, rows)):
        h, k, num, y = map(int, line.split())
        assert (i, j, den) == (h, k, y)
        assert 0 <= num < den, (i, j, num, den)
        answers.append((F(num, den), j, num))
    v, k, num = max(answers)
    i, z, t, u, w, den = rows[k]
    print(
        "PASS no21",
        len(answers),
        "triple orbits",
        check.upper(v),
        f"{num}/{den}",
        "shape",
        i,
        *("".join(map(str, x)) for x in (z, t, u)),
        flush=True,
    )


def run(shared=None):
    charts = check.geometry("no21")
    assert len(charts) == 6
    if shared is None:
        mesh = infinite.Mesh()
        print("Rebuilding the unrestricted prime grid", flush=True)
        init = mesh.initial()
    else:
        mesh, init = shared
    with TemporaryDirectory(prefix="odd45-21-") as td:
        path = Path(td) / "data"
        need = first(check.build(td), path, mesh, init, charts)
        more = second(check.build(td, "pair_support"), path, mesh, init, charts, need)
        third(check.build(td, "triple_support"), path, mesh, init, charts, more)


if __name__ == "__main__":
    run()
