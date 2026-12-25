"""Product estimates for finite and unrestricted heights.
A positive height retains that many powers. A zero means arbitrary height.
The same code covers the square-11 and finite prime tests.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import lcm, prod

from pair_rates import ORDERS
from pair_tail import moment
from tables import W, S, H, ceil

CUT = 12


class Product:
    def __init__(self, primes, heights, orders, scale):
        self.primes = tuple(primes)
        self.heights = tuple(heights)
        self.orders = tuple(orders)
        self.unit = scale
        self.masks = 1 << len(primes)
        assert 2 <= len(primes) == len(heights) <= 3
        assert all(p >= 7 for p in primes) and all(h >= 0 for h in heights)
        assert all(sorted(o) == list(range(self.masks)) for o in orders)
        assert (CUT * 6) == H
        self.mu = [self.reserve(p, h) for p, h in zip(primes, heights)]
        self.r = [q.numerator for q in self.mu]
        self.d = [q.denominator for q in self.mu]
        # Bounds used by the unsigned worker.
        assert all(x <= 64 for x in (*self.r, *self.d)) and max(primes) <= 64

    @staticmethod
    def reserve(p, h):
        return F(1, p - 1) if h == 0 else (1 - F(1, p ** (h - 1))) / (p - 1)

    @staticmethod
    def mask(v):
        return sum((x > 0) << i for i, x in enumerate(v))

    def positive(self, i, v):
        p, h = self.primes[i], self.heights[i]
        if not v:
            return F(1)
        assert not h or v <= h
        return F(p if h == v else p - 1, p**v)

    def horizons(self, bound):
        axes = [range(min(bound, h) + 1 if h else bound + 1) for h in self.heights]
        for v in product(*axes):
            yield (
                v,
                prod(x + 1 for x in v),
                self.mask(v),
                prod(self.positive(i, x) for i, x in enumerate(v)),
            )

    def factors(self, z):
        g = [b * (p - x) - 2 * r for b, p, x, r in zip(self.d, self.primes, z, self.r)]
        v = [a - b for a, b in zip(g, self.d)]
        assert min(v) >= 0
        out = []
        for active in range(self.masks):
            val = prod(d if (active >> j) & 1 else v[j] for j, d in enumerate(self.d))
            for mask in range(1, self.masks):
                if mask & active or mask.bit_count() < 2:
                    continue
                val -= prod(
                    d
                    if (active >> j) & 1
                    else d + self.r[j]
                    if (mask >> j) & 1
                    else v[j]
                    for j, d in enumerate(self.d)
                )
            assert 0 <= val
            out.append(val)
        return prod(g), out

    def beyond_moment(self, i, k, n):
        p, h = self.primes[i], self.heights[i]
        return (
            moment(p, k, n)
            if not h
            else sum(self.positive(i, v) * (v + 1) ** k for v in range(n + 1, h + 1))
        )

    def tail(self, lo, hi):
        """Exact secants for two coordinates, six test points for three."""
        pair = len(self.primes) == 2
        bound = 22 if pair else 19
        fees = [[F(0) for _ in range(6)] for m in range(self.masks)]
        assert 0 <= lo(1) <= hi(1) < W
        for v, d, m, prob in self.horizons(bound):
            if d <= CUT:
                continue
            if pair:
                fees[m][0] += prob * d * F(hi(6 * d) - lo(1), (6 * d - 1) * (W - hi(1)))
            else:
                for j in range(1, 7):
                    fees[m][j - 1] += prob * F(hi(j * d) - lo(1), W - hi(1))
        for m in range(1, self.masks):
            I = [j for j in range(len(self.primes)) if (m >> j) & 1]
            for k, a in ((1, hi.a), (3, 2 * hi.b if hasattr(hi, "grid") else 0)):
                extra = sum(
                    prod(self.beyond_moment(i, k, bound if i == j else 0) for i in I)
                    for j in I
                )
                if pair:
                    fees[m][0] += F(a * 6**k, 5 * (W - hi(1))) * extra
                else:
                    for j in range(1, 7):
                        fees[m][j - 1] += F(a * j**k, W - hi(1)) * extra
        rounded = [
            [ceil(self.unit * q.numerator, q.denominator) for q in row] for row in fees
        ]
        if pair:
            return [[row[0] * j for j in range(1, 7)] for row in rounded]
        return rounded

    def assemble(self, D):
        """Represent a support function by its five nondecreasing increments."""
        L = prod(p ** (CUT - 1) for p in self.primes) * lcm(*range(1, CUT + 1))
        K = [sum(a) for a in zip(*D.values())]
        assert len(K) == H + 1 and K[1] == 0
        b = [K[2]] + [K[j + 1] + K[j - 1] - 2 * K[j] for j in range(2, H)]
        assert min(b) >= 0
        simple = [
            [max(0, i - j) * a for i in range(H + 1)] for j, a in enumerate(b, 1) if a
        ]
        base = [0] * self.masks
        rules = defaultdict(lambda: defaultdict(list))
        for v, d, m, prob in self.horizons(CUT - 1):
            if d > CUT:
                continue
            assert L % prob.denominator == 0
            weight = L * prob.numerator // prob.denominator
            base[m] += weight * K[d]
            grouped = [[] for _ in range(self.masks)]
            for e in product(*(range(a + 1) for a in v)):
                grouped[self.mask(e)].append(e)
            for o, order in enumerate(self.orders):
                used = 0
                for label in order:
                    group = grouped[label]
                    if not group:
                        continue
                    size = len(group)
                    assert weight % size == 0
                    for e in group:
                        rules[e][m * len(self.orders) + o].append(
                            (d, used, size, weight // size)
                        )
                    used += size
                assert used == d

        def up(x):
            assert x >= 0
            return ceil(self.unit * x, S * L)

        banks = []
        for e, ops in sorted(rules.items()):
            forms = defaultdict(list)
            for col, terms in ops.items():
                forms[tuple(terms)].append(col)
            templates = []
            for terms in forms:
                for x in range(1, 6):
                    templates.append(
                        [(d * x + a + u, d * x + a, c) for d, a, u, c in terms]
                    )
            vals = []
            for A in D.values() if max(e) <= 1 else simple:
                row = tuple(
                    up(sum(c * (A[t] - A[j]) for t, j, c in part)) for part in templates
                )
                if any(row):
                    vals.append(row)
            if vals:
                banks.append((list(forms.values()), vals))
        return [up(x) for x in base], banks

    def write(self, path, packet, tail):
        const, banks = packet
        with open(path, "w") as f:
            print(len(self.primes), len(self.orders), self.unit, len(banks), file=f)
            for p, d, r in zip(self.primes, self.d, self.r):
                print(p, d, r, file=f)
            print(*const, file=f)
            for row in tail:
                print(*row, file=f)
            for groups, bank in banks:
                print(len(groups), len(bank), file=f)
                for g in groups:
                    print(len(g), *g, file=f)
                for row in bank:
                    print(*row, file=f)


PAIR = Product((7, 11), (0, 1), ORDERS, 10**10)
TRIPLE = Product(
    (7, 11, 13), (0, 1, 0), [[i ^ o for i in range(8)] for o in range(8)], 10**9
)
