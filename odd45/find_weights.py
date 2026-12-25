"""Find a fresh three-coordinate integer certificate for one chosen branch.

This optional research tool uses NumPy and SciPy. It reads the threshold
schedule and the certified nonnegative price decomposition, never the saved
site weights. The final check uses all integer prices and the C++ worker.

Example: python3 -B find_weights.py n170
An optional --row takes a chart number and three load strings.
"""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

import check
import domain
import verify11
import verify_deep

EXAMPLES = {
    "n170": (3, "2234334113113113", "1211121242252353", "6332422211211211"),
    "c350": (3, "2234334113113113", "1211121363242242", "3632242121121121"),
}


def coefficients(P, digits):
    # Normalize a unit of LP weight by the mass on the left-hand side.
    n = len(digits[0])
    m = P.masks
    mass = np.zeros(n)
    active = np.zeros((m, n))
    payments = np.zeros((m, n))
    for s, z in enumerate(zip(*digits)):
        g = [b * (p - x) - 2 * r for b, p, x, r in zip(P.d, P.primes, z, P.r)]
        if any(a <= b for a, b in zip(g, P.d)):
            continue
        if (
            sum(
                np.prod(
                    [
                        (P.r[i] + P.d[i]) / (g[i] - P.d[i])
                        for i in range(len(g))
                        if u >> i & 1
                    ]
                )
                for u in range(1, m)
                if u.bit_count() >= 2
            )
            > 1 + 1.0e-12
        ):
            continue
        v, l = P.factors(z)
        mass[s] = v
        active[:, s] = np.array(l) / v
        for u in range(1, m):
            t = 1.0
            for i, b in enumerate(g):
                if u >> i & 1:
                    t *= (P.r[i] if u.bit_count() == 1 else P.r[i] + P.d[i]) / b
            payments[u, s] = t
    assert mass.sum() > 0
    return mass, active, payments


def tensors(P, pkt, fees, digits):
    # U[j,o,s,x] is the price on row j for order o, site s and load x+1.
    # The search uses these as floating point numbers only.
    mass, F, fees0 = coefficients(P, digits)
    const, banks = pkt
    r = len(P.orders)
    n = len(mass)
    buf = []
    borders = []
    for groups, raw in banks:
        z = np.array(raw, dtype=float).reshape(len(raw), len(groups), 5) / P.unit
        z = np.concatenate(
            (np.zeros((len(raw), len(groups), 1)), z.cumsum(axis=2)), axis=2
        )
        q = np.zeros((len(raw), P.masks * r, 6))
        for j, cols in enumerate(groups):
            q[:, cols, :] = z[:, j : j + 1, :]
        buf.append(
            np.einsum(
                "lomx,ms->losx",
                q.reshape(-1, P.masks, r, 6).transpose(0, 2, 1, 3),
                F,
                optimize=True,
            )
        )
        borders.append(len(raw))
    # The tail is affine in the five hinge maxima. Rounding can produce
    # tiny negative differences. Drop them for the proposal only.
    extra = [(np.array(const) / P.unit @ F)[:, None] * np.ones(6)]
    for u in range(1, P.masks):
        cutoff = 2 if u.bit_count() == 1 else 0
        extra.append(fees0[u, :, None] * np.maximum(0, np.arange(1, 7) - cutoff))
        a = np.array(fees[u], dtype=float) / P.unit
        extra[0] += a[0] * F[u, :, None]
        for j, b in enumerate(np.diff(a, n=2, prepend=a[0]), 1):
            if b > 0:
                extra.append(b * F[u, :, None] * np.maximum(0, np.arange(1, 7) - j))
    buf.append(np.broadcast_to(np.array(extra)[:, None, :, :], (len(extra), r, n, 6)))
    cost = np.ascontiguousarray(np.concatenate(buf))
    return mass, cost, np.cumsum(borders), len(extra)


def grouped_planes(U, borders, extra):
    # A group has one epigraph variable. Different prices in it still use
    # their own maximizing masks. Only the resulting linear cuts are added.
    heavy = U[:-extra].sum((1, 2, 3)).argsort()[::-1][:24]
    groups = np.searchsorted(borders, np.arange(len(U) - extra), side="right")
    groups[heavy] = len(borders) + np.arange(len(heavy))
    groups = np.r_[groups, groups.max() + 1 + np.arange(extra)]
    return csr_matrix(
        (np.ones(len(U)), (groups, np.arange(len(U)))), shape=(groups.max() + 1, len(U))
    )


def best_response(U, w, A, features):
    # Maximize separately on all the actual masks. Chunking avoids storing
    # a large price-by-mask array. No coordinate permutations are needed.
    scores = np.einsum("rs,jrsx->jsx", w, U).reshape(len(U), -1)
    answers = []
    for start in range(0, len(U), 384):
        block = scores[start : start + 384] @ features
        answers.append(block.argmax(axis=1))
    ix = A[np.concatenate(answers)]
    return np.take_along_axis(U, ix[:, None, :, None], axis=3)[..., 0]


def find(U, mask, mass, groups, iters=80):
    valid = np.broadcast_to(mass > 0, U.shape[1:3])
    w = valid.astype(float)
    w /= w.sum()
    features = np.ascontiguousarray(np.eye(6)[mask].reshape(len(mask), -1).T)
    m = groups.shape[0]
    n = valid.sum()
    constraints = None
    cost = np.r_[np.zeros(n), np.ones(m)]
    equality = np.r_[np.ones(n), np.zeros(m)][None, :]
    trial = w.copy()
    best = 10
    low = 0.0
    bound = np.zeros(m)
    for step in range(iters):
        g = groups @ best_response(U, w, mask, features)[:, valid]
        parts = g @ w[valid]
        value = sum(parts)
        if value < best:
            trial = w.copy()
            best = value
        if step % 10 == 0:
            print("pass", step, "candidate", round(best, 8), flush=True)
        if best < 0.9993 or best - low < 1.0e-7:
            break
        use = np.flatnonzero(parts > bound + 1.0e-8)
        if not len(use):
            break
        add = csr_matrix(np.c_[g[use], -np.eye(m)[use]])
        constraints = add if constraints is None else vstack((constraints, add))
        fit = linprog(
            cost,
            A_ub=constraints,
            b_ub=np.zeros(constraints.shape[0]),
            A_eq=equality,
            b_eq=[1],
            method="highs",
            options={"primal_feasibility_tolerance": 1.0e-9},
        )
        if not fit.success:
            raise RuntimeError(fit.message)
        w[valid] = np.maximum(0, fit.x[:n])
        w /= w.sum()
        bound = fit.x[n:]
        low = fit.fun
    return trial


def solve(case, example):
    idx, *text = example
    idx = int(idx)
    charts = check.geometry(case)
    assert 0 <= idx < len(charts)
    allowed = sorted(domain.actions(charts[idx][1]))
    digits = [tuple(map(int, s)) for s in text]
    assert len(digits) == 3 and all(x in allowed for x in digits)
    model = verify_deep.model(case, 3)
    _, pkt, fees = verify_deep.costs(model, case, verify_deep.thresholds(case))
    mass, U, end, extra = tensors(model, pkt, fees, digits)
    groups = grouped_planes(U, end, extra)
    proposal = find(U, np.array(allowed) - 1, mass, groups)
    raw = proposal / np.where(mass > 0, mass, 1.0)
    raw /= raw.sum()
    key = idx, *digits
    with TemporaryDirectory(prefix="find-odd45-") as td:
        exe = check.build(td, "block_support")
        path = Path(td) / "probe"
        model.write(path, pkt, fees)
        header = path.read_bytes()
        rows = []
        for budget in [22000, 30000, 36000, 42000]:
            w = np.rint(raw * budget).astype(int).ravel().tolist()
            den = model.unit * sum(
                int(x) * sum(w[s :: len(mass)]) for s, x in enumerate(mass)
            )
            assert 0 < sum(w) <= 50000
            rows.append((key, w, den))
        # The exact bank, including the original rounded tail, decides.
        for a, (_, w, b) in zip(
            verify11.supplied(exe, path, header, charts, rows), rows
        ):
            if a < b:
                print("PASS fresh integer certificate", a, b, "gap", b - a)
                print(verify11.display(key), *w)
                return
    raise RuntimeError(
        "No strict certificate for these parameters. This says nothing about existence."
    )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("case", choices=EXAMPLES, nargs="?", default="n170")
    ap.add_argument("--row", nargs=4, metavar=("SHAPE", "Z7", "Z11", "Z13"))
    args = ap.parse_args()
    solve(args.case, args.row or EXAMPLES[args.case])
