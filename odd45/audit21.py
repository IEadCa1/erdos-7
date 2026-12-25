"""Check three tight rows for the missing-21 branch, using literal mod-45 masks."""

from fractions import Fraction as F
from pathlib import Path
import tempfile
import subprocess
from math import prod

import audit
import audit_pairs
import check
import infinite
import pair_check
import pair_rates
import pair_tail
import triple_rates


def literal_tables(f, charts):
    for label, X in charts:
        print(len(X), file=f)
        for s in X:
            print(*s, file=f)
        A = audit.raw(audit.crt_sites("no21", label, X))
        print(len(A), file=f)
        for a in A:
            print(*a, file=f)


def case_line(name, needle):
    for line in pair_check.read_lines(check.DATA / name):
        fields = line.split()
        if fields[: len(needle)] == needle:
            return list(map(int, fields[len(needle) :]))
    raise LookupError(needle)


def fixed_pure13(K, z, t, weights, X, codes):
    # Direct, rational reconstruction of the first (e,f)=(0,0) term.
    # Enumerate the rectangular set of columns for each order.
    n = len(z)
    v = [[[F(0) for _ in range(5)] for _ in range(4)] for _ in range(4)]
    for r in range(1, 13):
        for s in range(1, 13):
            d = r * s
            if d > 12:
                continue
            a = F(6, 7 ** (r - 1)) if r > 1 else 1
            b = F(10, 11 ** (s - 1)) if s > 1 else 1
            hit = int(r > 1) + 2 * int(s > 1)
            for o, order in enumerate(pair_rates.ORDERS):
                seq = [(j, k) for j in range(r) for k in range(s)]
                seq.sort(key=lambda y: order.index(int(y[0] > 0) + 2 * int(y[1] > 0)))
                off = seq.index((0, 0))
                for j in range(1, 6):
                    v[o][hit][j - 1] += (
                        F((K[j * d + off + 1] - K[j * d + off]) * pair_rates.U, pair_rates.S)
                        * a
                        * b
                    )
    from math import ceil

    c = []
    for i, (x, y) in enumerate(zip(z, t)):
        L = F(20 - 3 * x, 3)
        M = F(54 - 5 * y, 5)
        factors = [60 * (L - 1) * (M - 1) - 77, 60 * (M - 1), 60 * (L - 1), F(60)]
        sub = [0, 0]
        for j in range(5):
            sub.append(
                sub[-1]
                + sum(
                    ceil(v[o][k][j]) * factors[k] * weights[o * n + i]
                    for k in range(4)
                    for o in range(4)
                )
            )
        c.append(sub)

    def value(mask):
        return sum(a[x] for a, x in zip(c, mask))

    A = audit.raw(codes)
    assert X in A
    return max(value(row) for row in A) - value(X)


def audit_row(td, mesh, init, degree):
    shapes = check.geometry("no21")
    if degree == 2:
        needle = ["3", "1122233113113113", "1211121242252353"]
        expected = (443424149921616041, 439763240000000000)
        name = "no21pairs.txt"
    else:
        needle = ["3", "1123223113113113", "1211121242252353", "6332422211211211"]
        expected = (3058484066530528734, 3077788240000000000)
        name = "no21triples.txt"
    w = case_line(name, needle)
    X = shapes[3][1]
    n = len(X)
    Z = [tuple(map(int, a)) for a in needle[1:]]
    assert len(w) == n * 2**degree
    codes = audit.crt_sites("no21", *shapes[3])
    assert Z[0] in audit.raw(codes, omit3=True)
    assert all(q in audit.raw(codes) for q in Z[1:])
    p = Path(td) / "literal.in"
    D, _, tab = infinite.costinf(
        mesh, init, base=degree + 2, km={11: 3, 13: 4}, cut=check.CUT, drop=check.DROP
    )
    denom = 0
    if degree == 2:
        c, _, banks = pair_rates.packets(D, 0)
        fees = pair_tail.fees(*tab[4], pair_rates.U)
        pair_rates.writepkt(p, (c, fees, banks), 4)
        exe = check.build(td, "pair_support", True)
        scale = 60 * pair_rates.U
    else:
        c, banks = triple_rates.build(D)
        fees = triple_rates.moments(tab[5][1], tab[5][0])
        triple_rates.write(p, c, banks, fees)
        exe = check.build(td, "triple_support", True)
        scale = 720 * triple_rates.U
    for j in range(n):
        denom += (
            scale
            * sum(w[j::n])
            * prod(F(prime - z[j]) - F(2, prime - 1) for prime, z in zip((7, 11, 13), Z))
        )
    with p.open("a") as f:
        literal_tables(f, shapes)
        print(1, file=f)
        print(3, 0, *(x for row in Z for x in row), *w, file=f)
    with p.open() as f:
        data = subprocess.check_output([str(exe)], stdin=f, text=True)
    i, j, x, y = map(int, data.split())
    assert i == 3 and j == 0 and (x, y) == expected and y == denom
    if degree == 2:
        reduction = fixed_pure13(
            D[13], Z[0], Z[1], w, tuple(map(int, "2112322422422522")), codes
        )
        assert reduction.denominator == 1
        x -= int(reduction)
        assert x == 439762949516514593
    assert x < y
    print("no21", degree, x, y, "slack", y - x, flush=True)


if __name__ == "__main__":
    mesh = infinite.Mesh()
    init = mesh.initial()
    data = check.unrestricted(mesh, init)
    audit_pairs.first("no21", data[0], check.makepacket(data))
    with tempfile.TemporaryDirectory(prefix="literal-odd45-") as td:
        for d in (2, 3):
            audit_row(td, mesh, init, d)
    print("PASS")
