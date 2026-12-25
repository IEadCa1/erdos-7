"""Standalone integer tables for 45 | Q and, under v3<=2, v5<=1, 3 in D.
No certificate files, external packages or exponent cutoffs. See fortyfive.md.
"""

from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")
B = 1732500
N = 35000
H = 16384
W = 10**21
# A threshold schedule adapted from IEadCa1/erdos-7, verify.py.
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
    4,
    4,
    8,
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


def key(p):
    if p in (59, 61):
        return 16
    for m, k in zip(ENDS, KS):
        if p <= m:
            return k
    return 355 * (p - 1) // 1000


def ceil(a, b):
    return -(-a // b)


def candidates():
    # This implementation sieves all primes, including large odd semiprimes.
    ok = bytearray([1]) * (B + 1)
    for p in range(2, isqrt(B) + 1):
        if ok[p]:
            ok[p * p :: p] = bytes(1 + (B - p * p) // p)
    return [p for p in range(7, B + 1, 2) if ok[p]]


def grid():
    assert B % 2310 == 0 and B - 2310 >= 1000
    assert sum(gcd(n, 2310) == 1 for n in range(2310)) == 480
    primes = candidates()
    A = 0
    C = ceil(6 * W, (B - 2310) ** 2)
    while primes[-1] > N:
        t = primes.pop() - 1
        C += ceil(4 * W + 3 * (7 * t * t + 12 * t + 6) * C, 2 * t**3)
    nodes = sorted(2**a * 3**b for a in range(15) for b in range(9) if 2**a * 3**b <= H)
    assert len(nodes) == 74
    G = {x: C * x**3 for x in nodes}

    def read(y):
        return G[y] if y <= H else A * y + C * y**3

    def average(p, x):
        t = p - 1
        d = 4 if p >= 170 else 7 if p >= 7 else 9
        u = ceil(
            A * x * (d * t + 1) * t * t
            + C
            * x**3
            * ((d * t) ** 3 + (3 * d * d + 3 * d + 1) * t * t + (6 * d + 6) * t + 6),
            t**3,
        )
        for j in range(d - 1, 1, -1):
            if j in (5, 7):
                z = ceil(read((j - 1) * x) + read((j + 1) * x), 2)
            else:
                z = read(j * x)
            u = ceil(t * z + u, p)
        return u

    for p in reversed(primes):
        t = p - 1
        k = key(p)
        b = t - k
        assert 0 < k < t and t <= p * b
        T = {}
        for x in nodes:
            v = average(p, x) - G[x]
            e = t - min(x, k)
            u = ceil(t * v, p * e)
            w = ceil(t * v * e - W * max(k - x, 0) * p * b, p * b * e)
            T[x] = G[x] + ceil(W * max(x - k, 0), b) + max(u, w)
        G = T
        A += ceil(A + W, b)
        C += ceil(C * (7 * t * t + 12 * t + 6), b * t * t)
    return G, average


def main():
    G, T = grid()

    def compare(label, a, b):
        print(label, a, "<", b, "gap", b - a)
        assert 0 <= a < b

    compare("5 absent from prime support", G[1] + 2 * T(3, 1), 3 * W)
    compare(
        "9 does not divide Q",
        11 * (G[1] + G[2]) + 4 * (T(5, 1) + T(5, 2)) + 5 * W,
        30 * W,
    )
    compare(
        "modulus 3 absent under the caps",
        4 * W + 15 * G[1] + 11 * G[2] + 3 * G[3] + 2 * G[4] + G[6],
        32 * W,
    )
    print("PASS")


if __name__ == "__main__":
    main()
