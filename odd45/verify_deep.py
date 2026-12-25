"""Three-coordinate finite-prime certificates. Run with Python assertions on."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

import check
import pair_check
import spectrum
import tables
import verify11
from block_rates import Product, ORDERS
from rayproof import factorize

CASES = {"n170": (170, 0), "c350": (350, 2)}


def thresholds(case):
    n, _ = CASES[case]
    ks = list(map(int, (check.DATA / f"k{n}.txt").read_text().split()))
    assert len(ks) == n
    return ks


def model(case, d):
    _, cap = CASES[case]
    if d == 2:
        return Product((7, 11), (cap, 0), ORDERS, 10**10)
    assert d == 3
    return Product(
        (7, 11, 13), (cap, 0, 0), [[i ^ o for i in range(8)] for o in range(8)], 10**9
    )


def first(case, ks):
    _, cap = CASES[case]
    V = 2 if cap else 11
    G, s = tables.normalized(ks, cut=check.CUT, drop=check.DROP)
    return G, spectrum.packet(G, 0 if cap else s, V=V)


def costs(P, case, ks):
    rank = len(P.primes)
    pos = rank + 2
    q = tables.primes(len(ks))
    replacement = {13: 3, 17: 5, 19: 5}
    k = [replacement.get(p, v) for p, v in zip(q, ks)]
    pp, tab = tables.suffix(k, base=pos)
    D, _ = tables.normalized(k, base=pos, cut=check.CUT, drop=check.DROP)
    short = factorize(D, check.DATA / f"{case}r{rank}.xz", pp[pos])
    print(
        "Nonnegative decomposition",
        len(D),
        "to",
        len(short),
        "convex prices",
        flush=True,
    )
    return short, P.assemble(short), P.tail(*tab[pos])


def main_case(case, exe, worker, path):
    n, cap = CASES[case]
    ks = thresholds(case)
    ps = tables.primes(n)
    print(
        case,
        "height at 7",
        cap or "unlimited",
        "number of primes",
        n,
        "last prime",
        ps[-1],
        flush=True,
    )
    assert ps[:5] == [3, 5, 7, 11, 13]
    charts = check.geometry(case)
    G, packet = first(case, ks)
    price = spectrum.charge(7, G[11], 2 if cap else 11)[0]
    rows, scores = check.verify(exe, path, case, packet, allow_pairs=True)
    need = pair_check.refine(charts, rows, scores, price, 7 if cap else 6)
    for rank in [2, 3]:
        assert need
        need = verify11.stage(
            worker,
            path,
            case,
            ks,
            charts,
            model(case, rank),
            need,
            name=case,
            make=costs,
        )
    assert not need
    print("PASS", case, "at least", n - 1, "prime divisors greater than 5", flush=True)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("cases", nargs="*", help="n170, c350, or both by default")
    args = ap.parse_args()
    cases = args.cases or list(CASES)
    assert all(c in CASES for c in cases)
    with TemporaryDirectory(prefix="odd45-finite-") as td:
        exe = check.build(td)
        worker = check.build(td, "block_support")
        for case in cases:
            main_case(case, exe, worker, Path(td) / "current.in")


if __name__ == "__main__":
    main()
