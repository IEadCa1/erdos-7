"""Regenerate the integer witnesses for Odd45.three_mem. Lean checks the resulting data.
The initial threshold schedule follows IEadCa1/erdos-7, verify.py.
Use --write only to replace GridProof.lean and Segment0.lean."""

from pathlib import Path
from math import isqrt
from bisect import bisect_left
import sys

base = Path(__file__).resolve().parent
STOP = 323400
LOW = 6400
UNIT = 10**21
H = 4096
STRIDE = 13
WIDTH = 104
CUT = 500


def factors(n):
    D = [0] * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if D[p]:
            continue
        for q in range(p * p, n + 1, p):
            if not D[q]:
                D[q] = p
    return D


def up(n, d):
    return n // d + 1


def middle():
    D = factors(STOP)
    z = up(6 * UNIT, (STOP - 2310) ** 2)
    initial = z
    parts = []
    for b in range(STOP // 2, LOW // 2, -CUT):
        a = max(LOW // 2, b - CUT)
        data = 0
        prev = z
        for j in reversed(range(a, b)):
            t = 2 * j
            d = D[t + 1]
            assert d < 1024
            data += d << (10 * (b - 1 - j))
            if d == 0:
                z += up(3 * (7 * t * t + 12 * t + 6) * z + 4 * UNIT, 2 * t**3)
        parts.append((a, b, prev, z, data))
    return initial, z, parts


def combine(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return "(join " + combine(names[:mid]) + " " + combine(names[mid:]) + ")"


def top(name):
    return f"module\n\npublic import Odd45.Unlimited.{name}\n\n@[expose] public section\n\nset_option autoImplicit false\nnamespace Odd45.Unlimited\n"


def save(name, body):
    s = body + "\nend Odd45.Unlimited\n"
    file = base / (name + ".lean")
    if "--write" in sys.argv:
        file.write_text(s)
    else:
        if file.read_text() != s:
            raise RuntimeError("Different data: " + file.name)
        print("MATCH", file.name)


def write_mid(prefix, parts, batch):
    for j in range(0, len(parts), batch):
        rows = parts[j : j + batch]
        name = prefix + str(j // batch)
        s = (
            top("Middle")
            + "\nset_option maxHeartbeats 25000000\nset_option maxRecDepth 12000\n"
        )
        ids = []
        for i, (a, b, x, y, data) in enumerate(rows):
            k = f"part{j + i:04d}"
            ids.append(k)
            s += f"\nprivate theorem {k} : bridge {a} {b} {x} {y} :=\n  certify 0x{data:x} (by decide +kernel)\n"
        s += f"\ntheorem {name} : bridge {rows[-1][0]} {rows[0][1]} {rows[0][2]} {rows[-1][3]} :=\n  {combine(ids)}\n"
        save(name, s)


# Integer construction of untrusted candidates for the sparse grid.

ENDS = (
    3,
    5,
    7,
    11,
    13,
    19,
    23,
    31,
    43,
    53,
    67,
    83,
    113,
    127,
    157,
    223,
    233,
    239,
    293,
    307,
    419,
    449,
    457,
    577,
    587,
    787,
    859,
    863,
    1103,
    1117,
    1123,
    1493,
    1637,
    1667,
    2131,
    2153,
    2161,
    2843,
    3209,
    3217,
    4099,
    4153,
    4157,
    4177,
    5443,
    6053,
    6163,
    6173,
    7879,
    7993,
)
KS = (
    1,
    1,
    2,
    2,
    3,
    4,
    6,
    8,
    12,
    16,
    18,
    24,
    32,
    40,
    48,
    64,
    72,
    80,
    96,
    120,
    128,
    144,
    160,
    192,
    216,
    256,
    288,
    320,
    384,
    432,
    480,
    512,
    576,
    640,
    768,
    864,
    960,
    1024,
    1152,
    1280,
    1296,
    1536,
    1728,
    1792,
    1920,
    2048,
    2304,
    2560,
    2880,
    3072,
    3456,
)
S = {
    2**a * 3**b: a + STRIDE * b for b in range(8) for a in range(13) if 2**a * 3**b <= H
}


def ceil(n, d):
    return -(-n // d)


def sparse(z):
    D = factors(LOW)
    A, C, G = 0, z, {x: z * x**3 for x in S}
    yield LOW + 1, 0, (A, C, G)
    for p in reversed(range(7, LOW + 1)):
        if D[p]:
            continue
        k = KS[bisect_left(ENDS, p)]
        t = p - 1
        b = t - k
        assert 0 < b and t <= p * b

        def value(x):
            y = up(
                A * x * (5 * t + 1) * t * t
                + C * x**3 * (125 * t**3 + 91 * t * t + 36 * t + 6),
                t**3,
            )
            for d in [4, 3, 2]:
                j = x * d
                w = G[j] if j <= H else A * j + C * j**3
                y = up(t * w + y, p)
            e = b + max(0, k - x)
            m = max(0, x - k) * UNIT * p * e + G[x] * p * e * b
            numer = max(
                m + (y - G[x]) * t * b, m + (y - G[x]) * t * e + UNIT * b * p * (b - e)
            )
            return ceil(numer, p * e * b)

        G = {x: value(x) for x in S}
        A += ceil(A + UNIT, b)
        C += ceil(C * (7 * t * t + 12 * t + 6), b * t * t)
        yield p, k, (A, C, G)


def rep(row):
    A, C, G = row
    assert all(0 <= v < 2**WIDTH for v in G.values())
    k = sum(G[x] << (i * WIDTH) for x, i in S.items())
    return f"⟨{A},{C},0x{k:x}⟩"


def write_grid(rows, batch=80):
    D = factors(LOW)

    def proof(p, b):
        assert all(1 < D[q] < 256 for q in range(p + 1, b))
        return sum(D[q] << (8 * (q - p - 1)) for q in range(p + 1, b))

    s = top("VerifyWithFactors")
    s += "\nset_option maxHeartbeats 15000000\nset_option maxRecDepth 12000\n"
    s += f"\ndef firstTable : Data := {rep(rows[0][2])}\n"
    ids = []
    last = "firstTable"
    for a in range(0, len(rows) - 1, batch):
        b = min(a + batch, len(rows) - 1)
        n = rows[a][0] - 1
        m = rows[b][0] - 1 if b < len(rows) - 1 else 5
        name = "chunk" + str(a // batch)
        ids.append(name)
        cur = "level" + str(a // batch) if b < len(rows) - 1 else "finalTable"
        s += f"\ndef {cur} : Data := {rep(rows[b][2])}\n"
        s += (
            f"private def {name}Data : List Item := [\n"
            + ",\n".join(
                f"  ⟨{p},{k},{proof(p, rows[a + j][0])},{rep(r) if a + j + 1 < b else cur}⟩"
                for j, (p, k, r) in enumerate(rows[a + 1 : b + 1])
            )
            + "]\n\n"
        )
        s += f"private theorem {name} : window {n} {m} {last} {cur} :=\n  rows_ok (l:={name}Data) (by decide +kernel)\n"
        last = cur
    s += f"\ntheorem allRows : window {LOW} 5 firstTable finalTable :=\n  {combine(ids).replace('join ', 'append_window ')}\n"
    save("GridProof", s)


if __name__ == "__main__":
    a, z, parts = middle()
    rows = list(sparse(z))
    x = rows[-1][2][2]
    score = 4 * UNIT + 15 * x[1] + 11 * x[2] + 3 * x[3] + 2 * x[4] + x[6]
    print("start", a, z, "p rows", len(rows) - 1, "nodes", len(S))
    print([x[i] for i in [1, 2, 3, 4, 6]], score, 32 * UNIT, score / (32 * UNIT))
    assert score < 32 * UNIT
    write_mid("Segment", parts, 400)
    write_grid(rows)
