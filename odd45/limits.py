"""An obstruction before any separable pricing of the suffix.
Exact lower bounds. This program does not construct an integer cover.
Run python3 -B limits.py. Only Python's standard library is used.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from collections import defaultdict
from itertools import product
from pathlib import Path

from domain import actions, charts
from infinite import key, primes_to

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
N = 100000
W = 10**18
MASS = 10**9
Z = tuple(map(int, "2234334113113113"))
T = tuple(map(int, "1211121363242242"))
V7, V11 = 6, 5
FAMILY = Path(__file__).with_name("cert") / "shared.txt"


def nodes():
    u = set(range(1, 48))
    step = 1
    while 48 * step < N // 2:
        u.update(i * step for i in range(48, 96))
        step *= 2
    u.update(key(p) for p in primes_to(7993))
    return sorted(u)


def depth(p):
    return (
        3
        if p >= 2000
        else 4
        if p >= 500
        else 5
        if p >= 200
        else 7
        if p >= 80
        else 10
        if p >= 25
        else 11
    )


class Mesh:
    """Lower steps for the forward differences, starting at x=1."""

    def __init__(self, x):
        self.x = x
        assert x[0] == 1 and all(b > a for a, b in zip(x, x[1:]))
        self.gaps = [b - a for a, b in zip(x, x[1:])]
        self.stencils = []
        for j in range(2, 12):
            line = []
            for a in x:
                for y in (j * a, j * (a + 1)):
                    i = bisect_right(x, y) - 1
                    line.append((i, y - x[i]))
            self.stencils.append(line)

    def prefix(self, s):
        g = [0]
        for a, b in zip(s, self.gaps):
            g.append(g[-1] + a * b)
        return g

    def feed(self, s, p):
        # Return p times the geometric denominator and the integer numerator
        # of (p-1) (T(x)-G(x)) at the two ends of every unit step.
        g = self.prefix(s)
        t = p - 1
        hold = [c for a, b in zip(g, s) for c in (a, a + b)]
        d = depth(p)
        U = [g[i] + b * s[i] for i, b in self.stencils[d - 2]]
        q = 1
        for j in range(d - 1, 1, -1):
            coeff = t * q
            U = [
                a + coeff * (g[i] + b * s[i])
                for a, (i, b) in zip(U, self.stencils[j - 2])
            ]
            q *= p
        return p * q, hold, [t * (a - q * b) for a, b in zip(U, hold)]

    def step(self, feed, p, k):
        # Lower transfer with a concave numerator on forward differences.
        den, y, v = feed
        t = p - 1
        b = t - k
        assert 1 <= k < t
        divisor = W * den * (t - 1) - v[0]
        assert divisor > 0
        out = []
        for i, x in enumerate(self.x):
            d = y[2 * i + 1] - y[2 * i]
            flex = v[2 * i]
            c = v[2 * i + 1] - flex
            if x >= k:
                R = b
                add = c + den * W
            else:
                R = (t - x) * (t - x - 1)
                cap = den * W * (b - 1) if b > 1 else (den * W * t) // p
                add = (t - x) * c + min(flex, cap)
            a = ((den * d * R + add) * W * (t - 1)) // (divisor * R)
            assert a >= 0 and (not out or a >= out[-1])
            out.append(a)
        return out

    def evaluate(self, s, hi):
        g = self.prefix(s)
        ret = [0]
        for y in range(1, hi + 1):
            i = bisect_right(self.x, y) - 1
            ret.append(g[i] + s[i] * (y - self.x[i]))
        return ret


def base():
    M = Mesh(nodes())
    s = [0] * len(M.x)
    pp = primes_to(N)
    for p in reversed(pp):
        if p > 23:
            s = M.step(M.feed(s, p), p, key(p))
    from infinite import Mesh as UpperMesh

    assert set(M.x) <= set(UpperMesh().x)
    assert pp[4:8] == [13, 17, 19, 23] and pp[-1] == 99991 and len(pp) == 9591
    print("Odd primes", len(pp), "largest", pp[-1], "slope nodes", len(s), flush=True)
    return M, s


def distributions():
    label, X = list(charts())[3]
    assert label == (1, 0, 0)
    A = set(actions(X))
    assert len(X) == 16 and Z in A and T in A
    joint = []
    for line in FAMILY.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        mass, *codes = line.split()
        rows = [tuple(map(int, x)) for x in codes]
        assert len(rows) == 5 and all(v in A for v in rows) and int(mass) > 0
        joint.append((int(mass), *rows))
    assert sum(u[0] for u in joint) == MASS
    P = [[(m, y, x) for m, y, x, *rest in joint]]
    P.extend([[(row[0], row[k]) for row in joint] for k in (3, 4, 5)])
    return P, joint


def regional(P):
    D = MASS * 7**V7 * 11**V11
    for i, (z, t) in enumerate(zip(Z, T)):
        # The two vectors Y and X are used consistently for ALL suffix
        # cofactors, respectively when the 7 exponent is zero or positive.
        forms = [defaultdict(int) for _ in range(4)]
        for a, b in product(range(V7 + 1), range(V11 + 1)):
            h = int(a > 0) + 2 * int(b > 0)
            coef = (6 if a else 1) * 7 ** (V7 - a) * (10 if b else 1) * 11 ** (V11 - b)
            for w, Y, X in P[0]:
                forms[h][(b + 1) * (Y[i] + a * X[i])] += w * coef
        pure7 = [sum(w * max(0, q[i] - d) for w, q in P[1]) for d in range(7)]
        pure11 = [sum(w * max(0, q[i] - d) for w, q in P[2]) for d in range(7)]
        cross = [sum(w * max(q[i], d) for w, q in P[3]) for d in range(7)]
        planes = []
        for d, e, beta in product(range(7), repeat=3):
            g = 6 * (7 - z) - d
            h = 10 * (11 - t) - e
            assert g > 6 and h > 10
            fee = (h * pure7[d] + g * pure11[e] + 77 * cross[beta]) * (D // MASS) * W
            planes.append(
                (
                    (g - 6) * (h - 10) - 77 * beta,
                    6 * (h - 10),
                    10 * (g - 6),
                    fee,
                    D * W * g * h,
                )
            )
        yield D * W, [tuple(h.items()) for h in forms], planes


def lead_forms(rows):
    # Linear *lower* branch at 11, after exposing the 7-coordinate.
    # Scale all nonnegative coefficients down to integers at scale W.
    from fractions import Fraction as Q

    def terms(i, k, lower, upper):
        D = defaultdict(Q)
        for a in range(lower, upper + 1):
            c = Q(36, 7**a) if a else 1
            for m, Y, X, A, B, C in rows:
                y = Y[i] + a * X[i]
                r = 10 * T[i] + B[i] + 11 * a * C[i]
                q = Q(10, 110 - min(k, r))
                weight = c * Q(m, MASS)
                D[0] += weight * Q(max(0, r - k), (110 - k))
                D[y] += weight * (1 - q)
                for j in range(2, 7):
                    D[j * y] += weight * q * Q(10 if j < 6 else 11, 11 ** (j - 1))
        assert min(D.values()) >= 0 and max(D) <= 6 * (1 + V7) * (1 + V11)
        return [(j, int(a * W)) for j, a in D.items() if int(a * W)]

    for i, z in enumerate(Z):
        d7 = [
            (6 * (7 - z) - d, sum(w * max(0, q[i] - d) for w, Y, X, q, B, C in rows))
            for d in range(7)
        ]
        keys = set(range(11, 100, 11)) | {100}
        for _, Y, X, A, B, C in rows:
            for a in range(7):
                v = 10 * T[i] + B[i] + 11 * a * C[i]
                if 11 <= v <= 100:
                    keys.add(v)
        for k in sorted(keys):
            yield i, k, terms(i, k, 0, 0), terms(i, k, 1, V7), d7


def cap_at_one(v):
    # Truncated geometric mean at multiplier 2 for the 11 coordinate.
    # The rescaled curve on the single-coordinate test satisfies T(1)<=1.
    numerator = v[6]
    den = 1
    for j in range(5, 1, -1):
        numerator += 10 * den * v[j]
        den *= 11
    if numerator <= den * W:
        return v, -(-10 * numerator // (99 * den))
    return [(x * den * W) // numerator for x in v], -(-10 * W // 99)


RATIO = 10008
UNIT = 10000


def passes_single(x, h, forms):
    # Index 0 stores the constant term of an affine form.
    x[0] = W
    for _, _, A, B, tests in forms:
        a = sum(v * x[j] for j, v in A) // W
        b = sum(v * x[j] for j, v in B) // W
        for L, p in tests:
            if (MASS * ((L - 6) * a + b) + p * (W - h)) * UNIT < L * W * MASS * RATIO:
                return False
    return True


def passes_pair(v, regs):
    # Check the same lower polynomial at all 343 vertices per site.
    # The baseline coefficient only has to be nonnegative at an
    # admissible point where the true comparison is invoked.
    for _, forms, options in regs:
        a, b, c, d = [sum(v[j] * w for j, w in f) for f in forms]
        for x, y, z, h, den in options:
            if (x * a + y * b + z * c + 60 * d + h) * UNIT < RATIO * den:
                return False
    return True


def certify(G, regs, lead):
    # The common lower vectors are only evaluated in affine forms.
    # They are not reused as diagonals at earlier primes.
    k = len(G)
    v = list(map(min, zip(*(x[1] for x in G))))
    if passes_pair(v, regs):
        hl = list(map(min, zip(*(x[2] for x in G))))
        h = max(x[3] for x in G)
        if passes_single(hl, h, lead):
            return 1, k
    assert k > 1, ("failed", G[0][0])

    # Splitting is for running time alone. Both halves are always checked.
    def span(a):
        return (max(e[1][a] for e in G) - v[a]) * W // max(W // 32, v[a])

    j = max([2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 48], key=span)
    G.sort(key=lambda e: e[1][j])
    a, b = certify(G[: k // 2], regs, lead)
    x, y = certify(G[k // 2 :], regs, lead)
    assert b + y == k
    return a + x, k


def family(ck, m, f23):
    f19 = m.feed(m.step(f23, 23, ck), 19)
    for k19 in range(1, 18):
        f17 = m.feed(m.step(f19, 19, k19), 17)
        for k17 in range(1, 16):
            f13 = m.feed(m.step(f17, 17, k17), 13)
            for k13 in range(1, 12):
                u = m.step(f13, 13, k13)
                v = m.evaluate(u, 6 * (1 + V7) * (1 + V11))
                x, h = cap_at_one(v)
                yield ((k13, k17, k19, ck), v, x, h)


def main(direct=False, short=False):
    P, rows = distributions()
    regs = list(regional(P))
    lead = list(lead_forms(rows))
    m, s = base()
    f23 = m.feed(s, 23)
    blocks = count = 0
    print("Joint atoms", len(rows), "mass", MASS, "forms at 11", len(lead), flush=True)
    for ck in [6] if short else range(1, 22):
        states = list(family(ck, m, f23))
        assert len(states) == 2805
        if direct:
            for row in states:
                assert certify([row], regs, lead) == (1, 1)
            blocks += len(states)
        else:
            a, k = certify(states, regs, lead)
            assert k == len(states)
            blocks += a
        count += len(states)
        print("k23", ck, "endpoints checked", count, "blocks", blocks, flush=True)
    assert count == (2805 if short else 58905)
    print(
        "PASS two exposure tests with the same distribution at ratio", RATIO, "/", UNIT
    )


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument(
        "--direct", action="store_true", help="check every endpoint table separately"
    )
    a.add_argument("--short", action="store_true", help="only k23=6")
    opt = a.parse_args()
    main(opt.direct, opt.short)
