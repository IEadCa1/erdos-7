"""Branch on Z_11 only when the first test leaves a possible configuration."""

from functools import lru_cache
from fractions import Fraction as F
import os
import lzma
import subprocess

import check
import domain
import pair_rates
import spectrum
import tables


@lru_cache(None)
def permutations(label, X):
    # Static grid automorphisms. The stabilizer used below fixes Z_7 exactly.
    unit = tuple(range(len(X)))
    group = {unit}
    todo = [unit]
    actions = list(domain.generators(X, label))
    while todo:
        f = todo.pop()
        for g in actions:
            h = tuple(f[i] for i in g)
            if h not in group:
                group.add(h)
                todo.append(h)
    return sorted(group)


def interchange(f, z):
    return tuple(z[i] for i in f)


def explicit11(Z, z, a, b, q, price, scale=6):
    # This exact summand is removed from the independent maxima and
    # replaced by the score of the particular candidate for Z_11.
    costs = []
    for t, x, y, delta in zip(z, a, b, q):
        h = scale * (6 - t) * (x + y) - delta
        d = [
            h * price[j] + scale * x * price[5 + j] + scale * y * price[10 + j]
            for j in range(5)
        ]
        costs.append([sum((s - j - 1) * d[j] for j in range(max(0, s - 1))) for s in range(7)])
    return [sum(x[t] for x, t in zip(costs, v)) for v in Z]


def refine(charts, rows, totals, price, scale=6):
    need = set()
    nopen = nraw = 0
    Z = [list(domain.actions(X)) for _, X in charts]
    best_num, best_den = 0, 1
    for row, (_, i, j, top, den) in zip(rows, totals):
        assert (i, j) == row[:2]
        if top < den:
            if top * best_den > best_num * den:
                best_num, best_den = top, den
            continue
        nopen += 1
        label, X = charts[i]
        _, _, z, a, b, q = row
        score = explicit11(Z[i], z, a, b, q, price, scale)
        high = max(score)
        assert 0 <= high <= top
        stab = [g for g in permutations(label, X) if interchange(g, z) == z]
        assert stab
        for t, c in zip(Z[i], score):
            amount = top - high + c
            if amount < den:
                if amount * best_den > best_num * den:
                    best_num, best_den = amount, den
                continue
            nraw += 1
            canonical = min(interchange(g, t) for g in stab)
            need.add((i, z, canonical))
    print(
        "First pass",
        len(rows),
        "orbits;",
        nopen,
        "require Z_11;",
        nraw,
        "remaining placements;",
        len(need),
        "paired orbits; largest closed ratio",
        check.upper(F(best_num, best_den)),
        flush=True,
    )
    return need


def read_lines(path):
    if path.is_file():
        with path.open("rt", encoding="utf-8") as f:
            yield from f
    else:
        source = path.with_name(path.name + ".xz")
        if not source.is_file():
            # The repository keeps three large tables inside the original ZIP.
            from restore import member

            source = member(source)
        with lzma.open(source, "rt", encoding="utf-8") as f:
            yield from f


def pairs(charts, need, case="n128"):
    left = need.copy()
    out = []
    lines = read_lines(check.DATA / (case + "pairs.txt"))
    for line in lines:
        if not line.strip() or line.startswith("#"):
            continue
        idx, z, t, *vals = line.split()
        i = int(idx)
        z = tuple(map(int, z))
        t = tuple(map(int, t))
        left.remove((i, z, t))
        s = len(charts[i][1])
        w = list(map(int, vals))
        assert len(z) == len(t) == s and len(w) == 4 * s and min(w) >= 0 and 0 < sum(w) <= 50000
        den = 0
        for j in range(s):
            wt = sum(w[j::s])
            q, d, u, tax = (47, 7, 1, 44) if case == "c220" else (20, 3, 4, 77)
            g = q - d * z[j]
            h = 54 - 5 * t[j]
            assert not wt or (g >= d and h >= 5 and u * (g - d) * (h - 5) >= tax)
            den += u * g * h * wt
        out.append((i, z, t, w, pair_rates.U * den))
    assert not left, ("unverified pairs", len(left))
    return out


def support(exe, path, charts, rows, pkt, detail=False, case="n128", allow_third=False):
    pair_rates.writepkt(path, pkt, 4, 2 if case == "c220" else 0)
    with open(path, "a") as f:
        assert len(charts) == 6
        for label, X in charts:
            print(len(X), file=f)
            for site in X:
                print(*site, file=f)
        print(len(rows), file=f)
        for j, (i, z, t, w, den) in enumerate(rows):
            print(i, j, *z, *t, *w, file=f)
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "6")
    with open(path) as f:
        r = subprocess.run(
            [str(exe)], stdin=f, text=True, capture_output=True, check=True, env=env
        )
    answers = r.stdout.splitlines()
    assert len(answers) == len(rows)
    scores = []
    for j, (s, row) in enumerate(zip(answers, rows)):
        i, k, top, den = map(int, s.split())
        assert (i, k, den) == (row[0], j, row[-1])
        assert top >= 0 and (top < den or allow_third), (i, j, top, den)
        scores.append((F(top, den), j, top))
    if allow_third:
        return scores
    score, j, top = max(scores)
    i, z, t, w, den = rows[j]
    if detail:
        for l in sorted(set(row[0] for row in rows)):
            g = [q for q, j, v in scores if rows[j][0] == l]
            print(f"  shape {l}  {len(g)} paired rows  {check.upper(max(g))}")
    print(
        f"PASS {case:6}  {len(rows)} paired orbits   {check.upper(score)}   "
        f"{top}/{den}   shape {i}   z={''.join(map(str, z))}  t={''.join(map(str, t))}",
        flush=True,
    )
    return score


def run(exe, worker, path, detail=False, case="n128"):
    cap = 2 if case == "c220" else 0
    V = 2 if cap else 11
    n = 220 if cap else 128
    k = list(map(int, (check.DATA / f"k{n}.txt").read_text().split()))
    assert len(k) == n
    pp = tables.primes(len(k))
    assert pp[:5] == [3, 5, 7, 11, 13]
    print("Finite support", len(k), "last prime", pp[-1], flush=True)
    charts = check.geometry(case)
    D, s = tables.normalized(k, cut=check.CUT, drop=check.DROP)
    packet = spectrum.packet(D, 0 if cap else s, V=V)
    main11 = spectrum.charge(7, D[11], V)[0]
    rows, totals = check.verify(exe, path, case, packet, allow_pairs=True)
    need = refine(charts, rows, totals, main11, 7 if cap else 6)
    W = pairs(charts, need, case)
    E, slope = tables.normalized(k, base=4, cut=check.CUT, drop=check.DROP)
    return support(worker, path, charts, W, pair_rates.packets(E, slope, cap=cap), detail, case)


def unbounded(exe, worker, path, detail, mesh, init):
    import infinite
    import pair_tail

    case = "gap37"
    charts = check.geometry(case)
    data = check.unrestricted(mesh, init, 37)
    main11 = spectrum.charge(7, data[0][11], 11)[0]
    rows, totals = check.verify(exe, path, case, check.makepacket(data), allow_pairs=True)
    need = refine(charts, rows, totals, main11)
    witnesses = pairs(charts, need, case)
    D, _, tab = infinite.costinf(
        mesh, init, omit=37, base=4, km={11: 3, 13: 4}, cut=check.CUT, drop=check.DROP
    )
    const, _, banks = pair_rates.packets(D, 0)
    fees = pair_tail.fees(*tab[4], pair_rates.U)
    return support(worker, path, charts, witnesses, (const, fees, banks), detail, case)
