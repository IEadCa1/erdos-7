"""Certify all finite diagonal intervals against single-step rational maps.

Use successive exact increments and one affine-tail sum. This proof of
containment keeps the rational denominator local to one transition.
No arbitrary-precision libraries are required beyond Python integers.
"""

from fractions import Fraction
from itertools import count
from math import isqrt

import check
import tables


def odd_primes(n):
    # Eratosthenes sieve, independent of the trial division in tables.py.
    maximum = 3000
    flags = bytearray([1]) * (maximum + 1)
    for divisor in range(2, isqrt(maximum) + 1):
        if flags[divisor]:
            for j in range(divisor * divisor, maximum + 1, divisor):
                flags[j] = 0
    odd = [i for i in range(3, maximum + 1, 2) if flags[i]]
    assert len(odd) >= n
    return odd[:n]


def average(f, p, x, exponent=0):
    # B = sum p^(-v) [f(s_v)-f(s_(v-1))]. Here s_0=x and
    # s_v=(v+1)x in the ordinary diagonal. For a pure price with
    # exponent e>0, it also includes max(v-e+1,0).
    def value(y):
        return f.g[y] if y < len(f.g) else f.a * y + f.b

    def position(v):
        return x * (v + 1) + (max(0, v + 1 - exponent) if exponent else 0)

    edge = next(v for v in count() if v >= exponent and position(v) >= len(f.g))
    num = f.a * (x + int(exponent > 0))
    den = p - 1
    after = value(position(edge))
    for v in range(edge, 0, -1):
        before = value(position(v - 1))
        num += den * (after - before)
        den *= p
        after = before
    return num, den


def require(delta, lower):
    assert delta >= 0 if lower else delta <= 0


def verify_row(src, dst, p, k):
    t = p - 1
    b = t - k
    assert 0 < k < t and all(f.g[1] < tables.W for f in src)
    for i, (f, out) in enumerate(zip(src, dst)):
        assert len(f.g) == len(out.g) and k < len(out.g)
        low = i == 0
        credit = tables.W - src[1 - i].g[1]
        reverse = tables.W - f.g[1]
        require((b + 1) * f.a + credit - b * out.a, low)
        require(b * (f.b - out.b) - k * reverse, low)
        for x in range(1, len(out.g)):
            v, d = average(f, p, x)
            # Both arguments are monotone in the input f. For a fixed x
            # the slope times B is added to the initial price f(x).
            margin = (f.g[x] - out.g[x]) * d
            if x >= k:
                require(b * margin + t * v + (x - k) * credit * d, low)
            else:
                a = (t - x) * margin + t * v
                alt = (b * margin + t * v) * (t - x) - b * (k - x) * reverse * d
                require(max(a * b, alt), low)
    return len(dst[0].g) - 1


def pure(src, p, k):
    # Independently sum the guard and pure-power increments, with the
    # negative coefficient of the first value taken at the opposite bound.
    t = p - 1
    c = Fraction(t, t - k)

    def amount(f, other, x, exponent):
        base = Fraction(*average(f, p, x, exponent))
        return base + Fraction(f.g[x] - other.g[x], p)

    lo, hi = src
    assert c * amount(hi, lo, k, 0) < tables.W - hi.g[1]
    checked = 0
    for e in range(1, 5):
        q = Fraction(1, p**e)
        for x in range(1, k + 1):
            if x == k:
                values = [c * q * (tables.W - f.g[1]) for f in (hi, lo)]
            else:
                position = (x + q) / t
                delta = 1 / (1 - position - q) - 1 / (1 - position)
                values = [delta * amount(f, g, x, e) for f, g in ((lo, hi), (hi, lo))]
            left, right = tables.increment(p, k, x, e, lo, hi)
            assert left <= max(0, values[0]) <= values[1] <= right
            checked += 1
    return checked


def audit(n, other):
    primes = odd_primes(n)
    original = list(map(int, (check.DATA / f"k{n}.txt").read_text().split()))
    assert len(original) == n
    base = 4 if other else 3
    changes = {13: 3, 17: 5, 19: 5} if other else {}
    k = [changes.get(p, y) for p, y in zip(primes, original)]
    pp, T = tables.suffix(k, base=base)
    assert pp == primes
    for f in T[n]:
        assert f.a == f.b == 0 and not any(f.g)
    count_cells = count_pure = 0
    for j in range(n - 1, base - 1, -1):
        count_cells += verify_row(T[j + 1], T[j], pp[j], k[j])
        if j < check.CUT:
            count_pure += pure(T[j + 1], pp[j], k[j])
    print(
        n,
        "from",
        primes[base],
        "through",
        primes[-1],
        "nodes",
        count_cells,
        "pure increments",
        count_pure,
        flush=True,
    )
    return count_cells, count_pure


def main():
    results = [audit(n, False) for n in (105, 128, 170, 220, 350)]
    results.extend(audit(n, True) for n in (170, 350))
    print("PASS local rational checks", *map(sum, zip(*results)))


if __name__ == "__main__":
    main()
