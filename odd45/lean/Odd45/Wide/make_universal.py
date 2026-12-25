"""Regenerate the universal divisibility table for Odd45.fortyfive_dvd.
Default mode compares to the published source. Pass --write to replace
Band.lean, Inner.lean and PrimeSet.lean. Initial thresholds follow IEadCa1/erdos-7 verify.py.
The proof kernel verifies all candidate values."""

from pathlib import Path
from math import isqrt
from bisect import bisect_left
import sys

base = Path(__file__).resolve().parent
STOP = 1732500
LOW = 35000
UNIT = 10**21
H = 16384
STRIDE = 15
WIDTH = 108
CUT = 500
TAIL = 170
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
SPECIAL = {13: 4, 23: 8, 59: 16, 61: 16}
S = {
    2**a * 3**b: a + STRIDE * b for b in range(9) for a in range(15) if 2**a * 3**b <= H
}


def key(p):
    if p > 7993:
        return (p - 1) * 355 // 1000
    return SPECIAL.get(p, KS[bisect_left(ENDS, p)])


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


def ceil(n, d):
    return -(-n // d)


def middle():
    D = factors(STOP)
    z = up(6 * UNIT, (STOP - 2310) ** 2)
    initial = z
    parts = []
    added = 0
    for b in range(STOP // 2, LOW // 2, -CUT):
        a = max(LOW // 2, b - CUT)
        data = 0
        prev = z
        for j in reversed(range(a, b)):
            t = 2 * j
            d = D[t + 1]
            # Keep rather than discard any odd integer for which
            # a proper factor does not fit in ten bits.
            if d >= 1024:
                d = 0
                added += 1
            data += d << (10 * (b - 1 - j))
            if d == 0:
                z += up(3 * (7 * t * t + 12 * t + 6) * z + 4 * UNIT, 2 * t**3)
        parts.append((a, b, prev, z, data))
    print("extra composite coordinates", added)
    return initial, z, parts


def combine(names, op):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return (
        "(" + op + " " + combine(names[:mid], op) + " " + combine(names[mid:], op) + ")"
    )


def top(*mods):
    return (
        "module\n\n"
        + "".join(f"public import Odd45.Wide.{n}\n" for n in mods)
        + "\n@[expose] public section\n\nset_option autoImplicit false\nnamespace Odd45.Wide\nopen Odd45.Unlimited\n"
    )


def save(name, body):
    s = body + "\nend Odd45.Wide\n"
    file = base / (name + ".lean")
    if "--write" in sys.argv:
        file.write_text(s)
    elif file.read_text() != s:
        raise ValueError("Mismatch " + file.name)
    else:
        print("MATCH", file.name)


def write_mid(parts):
    s = (
        top("Outer")
        + "\nset_option maxHeartbeats 25000000\nset_option maxRecDepth 12000\n"
    )
    ids = []
    for i, (a, b, x, y, data) in enumerate(parts):
        k = f"block{i:04d}"
        ids.append(k)
        s += f"\nprivate theorem {k} : bridge {a} {b} {x} {y} :=\n  certify 0x{data:x} (by decide +kernel)\n"
    s += f"\ntheorem segment : bridge {parts[-1][0]} {parts[0][1]} {parts[0][2]} {parts[-1][3]} :=\n  {combine(ids, 'join')}\n"
    save("Band", s)


def future(row, p, x):
    A, C, G = row
    t = p - 1
    j = 9 if p < 7 else 7 if p < TAIL else 4
    y = up(
        A * x * (j * t + 1) * t * t
        + C
        * x**3
        * ((j * t) ** 3 + (3 * j * j + 3 * j + 1) * t * t + (6 * j + 6) * t + 6),
        t**3,
    )

    def value(k):
        v = k * x
        return G[v] if v <= H else A * v + C * v**3

    for i in range(j - 1, 1, -1):
        v = value(i) if i not in [5, 7] else up(value(i - 1) + value(i + 1), 2)
        y = up(t * v + y, p)
    return y


def sparse(z, omit=0):
    D = factors(LOW)
    A, C, G = 0, z, {x: z * x**3 for x in S}
    yield LOW + 1, 0, (A, C, G)
    for p in reversed(range(7, LOW + 1)):
        if D[p] or p == omit:
            continue
        k = key(p)
        t = p - 1
        b = t - k
        assert 0 < b and t <= p * b

        def value(x):
            y = future((A, C, G), p, x)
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


def write_grid(rows, batch=48):
    D = factors(LOW)

    def proof(p, b):
        assert all(1 < D[q] < 256 for q in range(p + 1, b))
        return sum(D[q] << (8 * (q - p - 1)) for q in range(p + 1, b))

    s = top("RowProof")
    s += "\nset_option maxHeartbeats 25000000\nset_option maxRecDepth 15000\n"
    s += f"\ndef startGrid : Data := {rep(rows[0][2])}\n"
    ids = []
    last = "startGrid"
    for a in range(0, len(rows) - 1, batch):
        b = min(a + batch, len(rows) - 1)
        n = rows[a][0] - 1
        m = rows[b][0] - 1 if b < len(rows) - 1 else 5
        name = "piece" + str(a // batch)
        ids.append(name)
        cur = "table" + str(a // batch) if b < len(rows) - 1 else "endGrid"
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
    s += f"\ntheorem allSmall : window {LOW} 5 startGrid endGrid :=\n  {combine(ids, 'append_window')}\n"
    assert rows[-6][0] == 23 and len(rows) == 3730
    s += f"\ndef grid22 : Data := {rep(rows[-6][2])}\n"
    s += "private theorem warm : window 156 22 table76 grid22 :=\n  rows_ok (l:=piece77Data.take 28) (by decide +kernel)\n"
    s += f"\ntheorem until22 : window {LOW} 22 startGrid grid22 :=\n  {combine(ids[:-1] + ['warm'], 'append_window')}\n"
    save("Inner", s)


def gapcalc(z):
    D = factors(200)

    def proof(p, b):
        assert all(1 < D[q] < 256 for q in range(p + 1, b))
        return sum(D[q] << (8 * (q - p - 1)) for q in range(p + 1, b))

    s = (
        top("Avoid")
        + "\nopen Odd45.Small Odd45.Gap\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 12000\n"
    )

    def wds(l, r, t):
        lines = []
        for i, (p, k, data) in enumerate(l):
            m = proof(p, r)
            v = rep(data) if i + 1 < len(l) else t
            lines.append(f"  ⟨{p},{k},{m},{v}⟩")
            r = p
        return "[\n" + ",\n".join(lines) + "]"

    for prime in [7, 11, 13, 17, 19]:
        L = list(sparse(z, prime))
        assert L[-5][0] == 23
        pre = [g for g in L[-4:] if g[0] > prime]
        aft = [g for g in L[-4:] if g[0] < prime]
        m = pre[-1][0] - 1 if pre else 22
        pivot = f"gapInput{prime}" if pre else "grid22"
        if pre:
            s += f"\nprivate def {pivot} : Data := {rep(pre[-1][2])}\n"
        name = f"no{prime}" if aft else pivot
        if aft:
            s += f"\nprivate def {name} : Data := {rep(aft[-1][2])}\n"
        ss = wds(pre, 23, pivot)
        rt = wds(aft, prime, name)
        s += f"""
private theorem first{prime} : window 22 {m} grid22 {pivot} :=
  rows_ok (l:={ss}) (by decide +kernel)

private theorem last{prime} : window {prime - 1} 5 {pivot} {name} :=
  rows_ok (l:={rt}) (by decide +kernel)

theorem required{prime} {{N : ℕ}} (h : Profile N) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) : {prime} ∣ N :=
  must_include h a hc first{prime} (by decide +kernel) last{prime} (by decide +kernel)
"""
        w = L[-1][2][2]
        scores = []
        for Q in [
            [12, 26, 10, 4, 0, 4],
            [12, 16, 6, 3, 0, 3],
            [33, 47, 20, 8, 0, 9],
            [19, 27, 11, 5, 0, 5],
            [5, 6, 2, 2, 0, 1],
        ]:
            scores.append(
                ceil(
                    sum(w.get(j, w[6]) * k for j, k in enumerate(Q, 1)) * 10**9,
                    sum(Q) * UNIT,
                )
            )
        assert max(scores) < 10**9
        print("gap", prime, len(pre), len(aft), max(scores))
    save("PrimeSet", s)


if __name__ == "__main__":
    start, z, parts = middle()
    rows = list(sparse(z))
    r = rows[-1][2]
    x = r[2]
    print("initial", start, z, "rows", len(rows) - 1, "size", len(S))
    for label, num, den in [
        ("no 5", x[1] + 2 * future(r, 3, 1), 3 * UNIT),
        (
            "no 9",
            11 * (x[1] + x[2]) + 4 * (future(r, 5, 1) + future(r, 5, 2)) + 5 * UNIT,
            30 * UNIT,
        ),
        (
            "no 3",
            4 * UNIT + 15 * x[1] + 11 * x[2] + 3 * x[3] + 2 * x[4] + x[6],
            32 * UNIT,
        ),
    ]:
        print(label, num, den, num / den)
        assert num < den
    write_mid(parts)
    write_grid(rows)

    gapcalc(z)
