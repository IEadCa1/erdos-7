"""Forward obstruction, valid for all real parameters at all suffix primes.

The short test is for the five independent hinges. The second test uses
one common random placement for every cofactor. No diagonal or suffix
threshold file, floating arithmetic, or saved branching tree is needed.
See forward.md. Run python3 -B forward.py or add --short for the first test.
"""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import permutations, product
import os
import subprocess
from tempfile import TemporaryDirectory

import check
import domain
from short import primes

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")

UNIT = 10**13
# One distribution for each hinge, and a separate common distribution.
HINGES = (
    "12 1123223233233233 10 1222223233233233 1 2331112233233233 13 3442223122122122",
    "11 1131112233233344 5 2234334113113113 6 2333334113113113 4 3442223113113113",
    "36 1121112224224345 20 2244335112112112 5 2253335112112112 10 3452224112112112",
    "9 1121112224225335 1 2226333111111111 6 2253335112112112",
    "9 1121112224224336 1 2226333111111111 3 2243336112112112 3 3362224112112112",
)
COMMON = (
    "255 1121112224224336 16 2226333111111111 130 2244335112112112 "
    "4 2253335112112112 95 3362224112112112"
)
TARGET = Fraction(1001, 1000)


def initial(common=COMMON):
    key, sites = list(domain.charts())[3]
    assert key == (1, 0, 0) and len(sites) == 16
    allowed = set(domain.actions(sites))
    group = []
    for rows, columns in product(permutations((2, 3, 4)), permutations((1, 2, 3))):
        row = (0, 1, *rows)
        col = (0, *columns)
        perm = tuple(sites.index((h, row[a], col[b])) for h, a, b in sites)
        assert sorted(perm) == list(range(16))
        group.append(perm)
    assert len(set(group)) == 36

    def expected(record, j):
        raw = record.split()
        assert len(raw) % 2 == 0
        total = 0
        m = [0] * 16
        for mass, vector in zip(raw[::2], raw[1::2]):
            v = tuple(map(int, vector))
            k = int(mass)
            assert k > 0
            for perm in group:
                trial = tuple(v[x] for x in perm)
                assert trial in allowed
                total += k
                for s, x in enumerate(trial):
                    m[s] += k * max(0, x - j)
        return [Fraction(v, total) for v in m]

    lower = [min(expected(law, j)) for j, law in enumerate(HINGES, 1)]
    assert lower == [
        Fraction(47, 36),
        Fraction(8, 13),
        Fraction(20, 71),
        Fraction(1, 8),
        Fraction(1, 16),
    ]
    rows = list(zip(*(expected(common, j) for j in range(1, 6))))
    distinct = list(dict.fromkeys(rows))
    assert [rows.count(r) for r in distinct] == [3, 1, 3, 9]
    assert sum(map(int, common.split()[::2])) > 0
    return lower, distinct


def scale(row, threshold=1):
    return tuple(int(UNIT * x / threshold) for x in row)


def query(exe, maximum, width, H, prefix=(), p=7, repeats=2):
    values = (p, maximum, width, repeats, len(prefix), len(H), *prefix, *H)
    line = " ".join(map(str, values)) + "\n"
    out = subprocess.check_output([exe], text=True, input=line)
    stop, count, *final = map(int, out.split())
    assert (stop > 0) == (not final)
    return stop, count, final


def main(exe, short=False, common=COMMON):
    pp = primes(170)
    assert pp[99] == 547 and pp[169] == 1019
    lower, rows = initial(common)
    print("Hinge floors", *map(str, lower), flush=True)
    stop, count, _ = query(exe, 547, 48, scale(lower))
    print("Hinge obstruction", stop, count, flush=True)
    assert stop > 0 and pp[count + 1] == stop <= 547
    if short:
        return

    initial_rows = [scale(r, TARGET) for r in rows]
    for i, row in enumerate(rows):
        print("Orbit", i, "hinge expectations", *map(str, row))
    pending = [(i, ()) for i in range(len(rows))]
    leaves = []
    threads = max(1, min(6, int(os.environ.get("OMP_NUM_THREADS", "4"))))

    if os.getenv("NO_OMP") == "1":
        threads = 1

    def visit(key):
        i, prefix = key
        last, n, _ = query(exe, 1019, 48, initial_rows[i], prefix)
        assert 1 <= n <= 168
        if last:
            assert pp[n + 1] == last
        else:
            assert n == 168
        return i, prefix, last

    with ThreadPoolExecutor(max_workers=threads) as pool:
        depth = 0
        while pending:
            assert depth <= 7
            answers = list(pool.map(visit, pending))
            pending = []
            nodes = 0
            for i, prefix, p in answers:
                assert len(prefix) == depth
                if p:
                    leaves.append((p, i, prefix))
                else:
                    nodes += 1
                    # If the common lower test is inconclusive, branch on
                    # every admissible endpoint at the first unfixed prime.
                    pending.extend(
                        (i, (*prefix, k)) for k in range(1, pp[2 + depth] - 1)
                    )
            print(
                "Prefix length",
                depth,
                "tests",
                len(answers),
                "divided",
                nodes,
                "children",
                len(pending),
                flush=True,
            )
            depth += 1
    print("Closed leaves", len(leaves), "last", max(leaves), flush=True)
    print("PASS common law, all 168 parameters, normalized lower ratio", TARGET)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--short", action="store_true")
    with TemporaryDirectory(prefix="odd45-forward-") as td:
        main(check.build(td, "adjoint"), parser.parse_args().short)
