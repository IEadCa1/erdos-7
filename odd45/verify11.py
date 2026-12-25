"""Prove the 11-adic restriction using a finite-height comparison and exact compression.

Run python3 -B verify11.py. The proof requires no saved diagonal or LP solver.
"""

from fractions import Fraction as F
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

import check
import infinite
import pair_check
import spectrum
from block_rates import PAIR, TRIPLE
from rayproof import factorize
from tailone import convert

NAME = "square11"
BATCH = 20000


def initial(exe, path, mesh, bound, charts):
    # The threshold schedule here need not coincide with the schedules
    # used in the product tests. The later stages start afresh.
    D, _, tab = infinite.costinf(
        mesh, bound, base=4, cut=check.CUT, drop=check.DROP, km={13: 4}
    )
    D, tail = convert(D, tab[4], p=11, k=3)
    price = spectrum.charge(7, D[11], 11)[0]
    rows, scores = check.verify(
        exe, path, NAME, check.makepacket((D, tail)), allow_pairs=True
    )
    return pair_check.refine(charts, rows, scores, price)


def tables(P, mesh, bound):
    pos, cofactor, label = (4, 13, "ec228.xz") if P is PAIR else (5, 17, "ec3_228.xz")
    D, _, tab = infinite.costinf(
        mesh, bound, base=pos, cut=check.CUT, drop=check.DROP, km={13: 4, 17: 5, 19: 5}
    )
    short = factorize(D, check.DATA / label, cofactor)
    print(
        "Nonnegative decomposition",
        len(D),
        "to",
        len(short),
        "convex prices",
        flush=True,
    )
    fees = P.tail(*tab[pos])
    return short, P.assemble(short), fees


def column(price, P=PAIR):
    # Remove only the original 13 row with exponents (0,0).
    _, banks = P.assemble({13: price})
    groups, rows = banks[0]
    assert len(rows) == 1
    A = [None] * 16
    for j, cols in enumerate(groups):
        for k in cols:
            assert A[k] is None
            A[k] = rows[0][j * 5 : j * 5 + 5]
    assert all(x is not None for x in A)
    return A


def read(P, charts, need, name=NAME):
    rank = len(P.primes)
    end = "pairs" if rank == 2 else "triples"
    for line in pair_check.read_lines(check.DATA / f"{name}{end}.txt"):
        if not line.strip() or line.startswith("#"):
            continue
        row = line.split()
        i = int(row[0])
        assert 0 <= i < len(charts)
        codes = tuple(tuple(map(int, s)) for s in row[1 : rank + 1])
        key = (i, *codes)
        need.remove(key)
        n = len(charts[i][1])
        assert all(len(z) == n and 1 <= min(z) <= max(z) <= 6 for z in codes)
        w = list(map(int, row[rank + 1 :]))
        assert len(w) == len(P.orders) * n and min(w) >= 0 and 0 < sum(w) <= 50000
        v = 0
        for s, ds in enumerate(zip(*codes)):
            x = sum(w[s::n])
            if not x:
                continue
            vol, _ = P.factors(ds)
            v += vol * x
        assert v > 0
        yield key, w, P.unit * v
    assert not need, ("cases without certificates", len(need))


def supplied(exe, path, header, charts, rows, literal=False):
    # Bound the number of weight rows carried into one worker run.
    with path.open("wb") as f:
        f.write(header)
    with path.open("a") as f:
        for _, X in charts:
            print(len(X), file=f)
            for x in X:
                print(*x, file=f)
            if literal:
                import domain

                A = list(domain.actions(X))
                print(len(A), file=f)
                for a in A:
                    print(*a, file=f)
        print(len(rows), file=f)
        for j, ((i, *codes), w, den) in enumerate(rows):
            print(i, j, *(x for u in codes for x in u), *w, file=f)
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "6")
    with path.open() as f:
        result = subprocess.run(
            [str(exe)], stdin=f, capture_output=True, text=True, env=env, check=True
        )
    answers = result.stdout.splitlines()
    assert len(answers) == len(rows)
    for j, (line, (key, w, den)) in enumerate(zip(answers, rows)):
        i, k, a, b = map(int, line.split())
        assert (i, k, b) == (key[0], j, den) and a >= 0
        yield a


def conditioned(chart, indices, key, W, pieces, P=PAIR):
    i, z, t = key
    n = len(z)
    table = []
    for j, v in enumerate(zip(z, t)):
        prices = [0, 0]
        if sum(W[j::n]):
            _, masks = P.factors(v)
            for u in range(5):
                prices.append(
                    prices[-1]
                    + sum(
                        masks[m] * W[o * n + j] * pieces[m * 4 + o][u]
                        for m in range(4)
                        for o in range(4)
                    )
                )
        else:
            prices = [0] * 7
        table.append(prices)
    stab = [
        p
        for p in pair_check.permutations(*chart)
        if pair_check.interchange(p, z) == z and pair_check.interchange(p, t) == t
    ]
    assert stab
    return [sum(p[x] for p, x in zip(table, u)) for u in indices], stab


def display(key):
    return " ".join([str(key[0])] + ["".join(map(str, x)) for x in key[1:]])


def stage(exe, path, mesh, bound, charts, P, need, name=NAME, make=tables):
    import domain

    D, pkt, fees = make(P, mesh, bound)
    P.write(path, pkt, fees)
    data = path.read_bytes()
    if len(P.primes) == 2:
        choices = [list(domain.actions(X)) for label, X in charts]
        prices = column(D[13], P)
    todo = read(P, charts, need, name)
    n = all_n = len(need)
    assert all_n > 0
    num, den = 0, 1
    closest = None
    remaining = set()
    deep = raw = 0
    while rows := list(islice(todo, BATCH)):
        for a, (key, w, b) in zip(supplied(exe, path, data, charts, rows), rows):
            n -= 1
            if a < b:
                if a * den > num * b:
                    num, den, closest = a, b, key
                continue
            assert len(P.primes) == 2, ("inequality not strict", a, b, key)
            deep += 1
            i = key[0]
            ids = choices[i]
            scores, perms = conditioned(charts[i], ids, key, w, prices, P)
            best = max(scores)
            assert 0 <= best <= a
            for u, c in zip(ids, scores):
                v = a - best + c
                if v < b:
                    if v * den > num * b:
                        num, den, closest = v, b, (*key, u)
                else:
                    raw += 1
                    remaining.add(
                        (*key, min(pair_check.interchange(p, u) for p in perms))
                    )
        print("Verified", all_n - n, "of", all_n, "rows", flush=True)
    assert n == 0 and not need and num < den and closest is not None
    print(
        "Rank",
        len(P.primes),
        "rows",
        all_n,
        "further splits",
        deep,
        "remaining placements",
        raw,
        "orbits",
        len(remaining),
        flush=True,
    )
    print(
        "Largest closed ratio",
        check.upper(F(num, den)),
        f"{num}/{den}",
        "shape and loads",
        display(closest),
        flush=True,
    )
    return remaining


def execute(mesh, bound, directory):
    charts = check.geometry(NAME)
    path = Path(directory) / "block.input"
    first = check.build(directory)
    pairset = initial(first, path, mesh, bound, charts)
    exe = check.build(directory, "block_support")
    triples = stage(exe, path, mesh, bound, charts, PAIR, pairset)
    assert triples
    final = stage(exe, path, mesh, bound, charts, TRIPLE, triples)
    assert not final
    print("PASS: 121 divides the period under the two exponent caps.", flush=True)


def main():
    print("Rebuilding the unrestricted large-prime grid", flush=True)
    mesh = infinite.Mesh()
    bound = mesh.initial()
    with TemporaryDirectory(prefix="odd45-h11-") as folder:
        execute(mesh, bound, folder)


if __name__ == "__main__":
    main()
