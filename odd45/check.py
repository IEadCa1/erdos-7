"""Rebuild the comparison from its mathematical parameters and check every witness.
Only Python's standard library and a C++17 compiler with __int128 are required.
No optimization packages or persisted numerical results enter the calculation.
"""

import argparse
from fractions import Fraction as F
from math import prod
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import domain
import infinite
import spectrum
import tables

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")

HERE = Path(__file__).resolve().parent
DATA = HERE / "cert"
CASES = ("c220", "n128", "n105", "no7", "no9", "no15", "cap7", "gap31", "gap37")
MODE = {"no9": 9, "no15": 15}
CUT = 11
DROP = 10**26


def build(directory, stem="support", literal=False):
    requested = os.environ.get("CXX")
    names = [requested] if requested else ["g++-16", "g++-15", "g++", "clang++", "c++"]
    exe = Path(directory) / stem
    for name in names:
        compiler = shutil.which(name)
        if not compiler:
            continue
        for parallel in [False] if os.getenv("NO_OMP") == "1" else [True, False]:
            cmd = [compiler, "-std=c++17", "-O3"]
            if literal:
                cmd.append("-DODD45_LITERAL")
            if parallel:
                cmd.append("-fopenmp")
            cmd += [str(HERE / (stem + ".cpp")), "-o", str(exe)]
            run = subprocess.run(cmd, stderr=subprocess.PIPE, text=True)
            if run.returncode == 0:
                print("Compiler", compiler, "OpenMP", parallel, flush=True)
                return exe
            if not parallel:
                print(run.stderr)
    raise RuntimeError("No working C++17 compiler with __int128")


def finite():
    k = list(map(int, (DATA / "k105.txt").read_text().split()))
    assert len(k) == 105
    p = tables.primes(len(k))
    assert p[:4] == [3, 5, 7, 11]
    print("Finite support", len(p), "last prime", p[-1], flush=True)
    D, slope = tables.normalized(k, cut=CUT, drop=DROP)
    return spectrum.packet(D, slope)


def unrestricted(mesh, init, omit=0):
    assert omit in (0, 31, 37)
    return infinite.costinf(
        mesh, init, omit=omit, km={11: 3, 13: 4}, cut=CUT, drop=DROP
    )[:2]


def makepacket(data, cap=False):
    D, tail = data
    b, main, rest = spectrum.packet(D, 0, V=1 if cap else 11)
    return b + (0 if cap else spectrum.up(tail)), main, rest


def geometry(case):
    return list(domain.charts(MODE.get(case)))


def witnesses(case, charts):
    # The certificate is not allowed to decide which cases to consider.
    cap = case == "cap7"
    scale = 7 if case in ("c220", "c350") else 6
    missing = {"no7": 1, "no21": 3}.get(case)
    needed = set()
    for i, (label, X) in enumerate(charts):
        for z in domain.orbits(X, label, missing):
            needed.add((i, z))
    lines = (DATA / (case + ".txt")).read_text().splitlines()
    out = []
    for line in lines:
        if line.startswith("#") or not line.strip():
            continue
        i, code, *items = line.split()
        i = int(i)
        z = tuple(map(int, code))
        assert (i, z) in needed
        needed.remove((i, z))
        n = len(charts[i][1])
        assert n == len(z) and len(items) in (2 * n, 3 * n)
        v = list(map(int, items))
        a, b, q = v[:n], v[n : 2 * n], v[2 * n :]
        w = [x + y for x, y in zip(a, b)]
        if not q:
            q = [(0 if cap else 2) * x for x in w]
        assert min(a + b) >= 0 and 0 < sum(w) <= 150000
        assert all(0 <= u <= min(6, scale * (6 - t)) * x for t, x, u in zip(z, w, q))
        assert not cap or sum(q) == 0
        out.append((i, len(out), z, a, b, q))
    assert not needed, ("unverified orbits", len(needed))
    return out


def upper(x, places=12):
    v = tables.ceil(x.numerator * 10**places, x.denominator)
    a, b = divmod(v, 10**places)
    return f"{a}.{b:0{places}d}"


def write_input(stream, case, charts, rows):
    print(
        len(charts), 2 if case in ("c220", "c350") else int(case == "cap7"), file=stream
    )
    for label, X in charts:
        actions = list(domain.actions(X))
        assert len(set(actions)) == len(actions)
        print(len(X), len(actions), file=stream)
        for mask in actions:
            print(*mask, file=stream)
    print(len(rows), file=stream)
    for i, j, z, a, b, q in rows:
        print(i, j, *z, *a, *b, *q, file=stream)


def verify(exe, path, case, packet, detail=False, allow_pairs=False):
    charts = geometry(case)
    rows = witnesses(case, charts)
    spectrum.dump(path, packet)
    with open(path, "a") as f:
        write_input(f, case, charts, rows)
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "6")
    with open(path, "r") as f:
        r = subprocess.run(
            [str(exe)], stdin=f, capture_output=True, check=True, text=True, env=env
        )
    lines = r.stdout.splitlines()
    assert len(lines) == len(rows)
    maxima = []
    for line, row in zip(lines, rows):
        i, j, top, den, nf, ng = map(int, line.split())
        u, v, z, a, b, q = row
        assert (i, j) == (u, v) and nf >= 1 and ng >= 1
        assert den == (49 if case in ("c220", "c350") else 42) * spectrum.UNIT * (
            sum(a) + sum(b)
        )
        assert top >= 0 and (top < den or allow_pairs), (case, i, j, top, den)
        maxima.append((F(top, den), i, j, top, den))
    if allow_pairs:
        return rows, maxima
    worst, i, j, top, den = max(maxima)
    if detail:
        for idx, (label, X) in enumerate(charts):
            group = [t[0] for t in maxima if t[1] == idx]
            print(
                f"  {label}   {len(X)} sites   {len(group)} orbits   {upper(max(group))}"
            )
    print(
        f"PASS {case:6}  {len(rows):4} orbits   {upper(worst)}   "
        f"{top}/{den}   shape {i}   z={''.join(map(str, rows[j][2]))}",
        flush=True,
    )
    return worst


def period_bound():
    # If the exponent of 7 is 2, the stronger prime count applies.
    # Otherwise it is at least 3, as established by cap7.
    n = 3 * 7**2 * prod(tables.primes(129))
    m = 3 * 7 * prod(tables.primes(221))
    assert m > n and n > 3887 * 10**302 and m > 1747 * 10**579
    print("Intermediate Q lower bound (both branches)", n)
    print("Intermediate Q lower bound (v7=2)", m)


def run(cases, detail=False, shared=None):
    assert cases and set(cases) <= set(CASES)
    with tempfile.TemporaryDirectory(prefix="odd45-") as td:
        exe = build(td)
        path = Path(td) / "support.in"
        if "n105" in cases:
            verify(exe, path, "n105", finite(), detail)
        if any(v in cases for v in ("c220", "n128", "gap37")):
            import pair_check

            worker = build(td, "pair_support")
        if "n128" in cases:
            pair_check.run(exe, worker, path, detail)
        if "c220" in cases:
            pair_check.run(exe, worker, path, detail, case="c220")
        if any(c not in ("n105", "n128", "c220") for c in cases):
            mesh = infinite.Mesh() if shared is None else shared[0]
            print(
                "Unbounded support; grid cutoff",
                mesh.N,
                "nodes",
                len(mesh.x),
                flush=True,
            )
            init = mesh.initial() if shared is None else shared[1]
            if "gap37" in cases:
                pair_check.unbounded(exe, worker, path, detail, mesh, init)
            for group in ((0, ["no7", "no9", "no15", "cap7"]), (31, ["gap31"])):
                omit, labels = group
                selected = [c for c in labels if c in cases]
                if not selected:
                    continue
                data = unrestricted(mesh, init, omit)
                ordinary = (
                    makepacket(data) if any(c != "cap7" for c in selected) else None
                )
                for c in selected:
                    p = makepacket(data, True) if c == "cap7" else ordinary
                    verify(exe, path, c, p, detail)
    if set(cases) == set(CASES):
        period_bound()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "cases", nargs="*", help="space-separated selection from " + ", ".join(CASES)
    )
    parser.add_argument(
        "--detail", action="store_true", help="also report each geometry"
    )
    args = parser.parse_args()
    run(args.cases or CASES, args.detail)
