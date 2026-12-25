"""Independent Python verification of the forward implications in forward.md.

The C++ worker supplies candidate vectors. This checker uses literal CRT
residues, a different hinge formula, and Python integers to substitute each
candidate into the sufficient inequalities, without replaying its derivation.
Default: the short case and two paths ending at 1019. Use --all to check
every leaf. This version intentionally favors transparency over speed.
"""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import isqrt
from subprocess import check_output
from tempfile import TemporaryDirectory

import audit
import check
from forward import COMMON, HINGES

U = 10**13
D = 10**18
assert D % U == 0

# Only these prefixes are split. Every child must be checked.
INTERIOR = {
    (0,),
    (1,),
    (2,),
    (3,),
    (0, 1),
    (0, 2),
    (1, 1),
    (2, 1),
    (2, 2),
    (3, 1),
    (3, 2),
    (0, 2, 2),
    (0, 2, 3),
    (2, 1, 3),
    (2, 2, 2),
    (2, 2, 3),
    (3, 2, 2),
    (3, 2, 3),
    (2, 2, 3, 4),
    (3, 2, 2, 4),
    (3, 2, 3, 4),
}
PRIMES = [p for p in range(7, 1020) if all(p % q for q in range(2, isqrt(p) + 1))]
assert len(PRIMES) == 168 and PRIMES[97] == 547


def literal():
    # Write 45 as 9 x 5. Remove one class for each of 3, 5, 9, 15 and 45.
    codes = [
        x
        for x in range(45)
        if x % 3 != 2 and x % 5 != 4 and x % 9 != 6 and x % 15 != 10 and x != 0
    ]
    codes.sort(key=lambda a: ([0, 3, 1, 4, 7].index(a % 9), a % 5))
    assert len(codes) == 16
    possible = audit.raw(codes)

    def moments(spec):
        w = spec.split()
        masses = [int(a) for a in w[::2]]
        assert len(w) == 2 * len(masses) and min(masses) > 0
        pay = [[Fraction() for _ in range(5)] for _ in codes]
        for k, digits in zip(masses, w[1::2]):
            orbit = audit.restore(codes, [tuple(map(int, digits))], (1, 0, 0))
            assert orbit and orbit <= possible
            # Uniform averaging over the distinct elements of each orbit.
            for site, row in enumerate(pay):
                for i in range(5):
                    row[i] += Fraction(
                        k * sum(max(0, v[site] - (i + 1)) for v in orbit),
                        sum(masses) * len(orbit),
                    )
        return pay

    short = tuple(int(U * min(r[i] for r in moments(f))) for i, f in enumerate(HINGES))
    rows = []
    for law in moments(COMMON):
        h = tuple(int(v * U * 1000 / 1001) for v in law)
        if h not in rows:
            rows.append(h)
    assert len(rows) == 4
    return short, rows


def grid(last):
    # Every positive integer through 95, then every second integer, etc.
    x = list(range(1, 96))
    while x[-1] < last:
        step = x[-1] // 95 * 2
        x.extend(range(48 * step, 96 * step, step))
    return x


def hinge(p, x, j, powers):
    # Sum p^{-v} [h_j((v+1)x)-h_j(vx)] from v=1. After at most
    # one partial step the increment is x at every higher depth.
    t = p - 1
    if x > j:
        return D * x // t
    q, rem = divmod(j, x)
    if q >= len(powers):
        return 0
    return D * ((x - rem) * t + x) // (t * powers[q])


def validate(p, x, H, Y, selected):
    t = p - 1
    # All integer endpoints, or one explicitly selected endpoint.
    keys = [selected] if selected else range(1, t)
    groups = {}
    for k in keys:
        groups.setdefault(bisect_left(x, k), []).append(k)
    bands = []
    for r, run in groups.items():
        a = run[0]
        b = run[-1]
        den = U * (t - a) - H[r]
        if den > 0:
            bands.append((r, t - a, t - b - 1, den))
    if not Y:
        assert not bands
        return
    assert bands and len(H) == len(Y) == len(x)
    assert min(Y) >= 0 and Y == sorted(Y, reverse=True)
    powers = [1]
    while powers[-1] < D * (x[-1] + 3) * 2:
        powers.append(powers[-1] * p)
    # Reduced w is the measure on slope indices. H is its list of tail sums.
    w = [a - b for a, b in zip(H, H[1:] + [0])]
    assert min(w) >= 0
    stop = max(r for r, *_ in bands)
    lam = [w[i] * t // ((t - v) * (t - v - 1)) for i, v in enumerate(x[:stop])]
    total = [0]
    for v in lam:
        total.append(total[-1] + v)
    for col, y in enumerate(Y):
        if not y:
            break
        j = x[col]
        B = [hinge(p, v, j, powers) for v in x]
        d = [c * max(0, hinge(p, v + 1, j, powers) - b - 1) for c, v, b in zip(w, x, B)]
        assert B == sorted(B)
        # Split the coefficient of Delta B into its unsaturated prefix and
        # its saturated suffix. All lower values use precision D = 10^18.
        main = [H[col] * D + U * t * B[0] // (t - 1)]
        tail = [sum(d)]
        clipped = [0]
        for i in range(stop):
            main.append(main[-1] + d[i] * t // (t - x[i] - 1))
            tail.append(tail[-1] - d[i])
            clipped.append(clipped[-1] + lam[i] * B[i])
        for r, div, end, den in bands:
            cap = max(D * y // (p * U), D * y * end // (t * U))
            cut = bisect_right(B, cap, 0, r)
            bonus = clipped[cut] + cap * (total[r] - total[cut])
            # Check the final inequality at y directly. The two heuristic
            # iterations performed by the generator do not enter this test.
            assert den * D * y <= U * (div * (main[r] + bonus) + tail[r] * t), (
                p,
                col,
                r,
            )


def path(spec):
    exe, last, source, prefix = spec
    raw = [7, last, 48, 2, len(prefix), len(source), *prefix, *source]
    data = " ".join(map(str, raw)) + "\n"
    trace = check_output([exe, "--trace"], input=data, text=True)
    lines = trace.splitlines()
    x = grid(last)
    H = list(source) + [0] * (len(x) - len(source))
    for i, line in enumerate(lines[:-1]):
        p, *Y = map(int, line.split())
        assert p == PRIMES[i] and p <= last and H
        validate(p, x, H, Y, prefix[i] if i < len(prefix) else None)
        H = Y
    assert not H and len(lines) >= 2
    return len(lines) - 1


def leaves():
    seen = set()
    queue = [(i,) for i in range(4)]
    while queue:
        current = queue.pop()
        if current in INTERIOR:
            seen.add(current)
            for k in range(1, PRIMES[len(current) - 1] - 1):
                queue.append((*current, k))
        else:
            yield current
    assert seen == INTERIOR


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    short, rows = literal()
    branches = list(leaves())
    assert len(branches) == len(set(branches)) == 188
    if not args.all:
        branches = [(1, 1, 2), (2, 2, 3, 3)]
    with TemporaryDirectory(prefix="check-forward-") as td:
        worker = check.build(td, "adjoint")
        n = path((worker, 547, short, ()))
        print("PASS separate hinges", n, "transfers", flush=True)
        cases = [(worker, 1019, rows[i], key) for i, *key in branches]
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            counts = []
            for i, steps in enumerate(pool.map(path, cases), 1):
                counts.append(steps)
                if i % 10 == 0:
                    print("checked", i, "leaves", sum(counts), "transfers", flush=True)
        print("PASS", len(counts), "common-law leaves", sum(counts), "transfers")


if __name__ == "__main__":
    main()
