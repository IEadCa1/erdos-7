"""Optional search for a common-law obstruction, starting from the geometry.

Requires NumPy and SciPy. No existing probability or price file is read.
The cutting planes are heuristic. The final test starts again at 7 and
checks all endpoint families using integer arithmetic.
"""

from itertools import product
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from scipy.optimize import linprog

import check
import domain
import infinite
import limits

# Search parameters only. The proof uses the full prime list through 1019.
END, WIDTH = 103, 28
PROBES = tuple(product((1, 2), (2, 3), (3, 4)))


def actions():
    h, X = list(domain.charts())[3]
    allowed = np.array(sorted(set(domain.actions(X))), dtype=int)
    group = {tuple(range(len(X)))}
    while True:
        new = {tuple(g[j] for j in v) for g in domain.generators(X, h) for v in group}
        if new <= group:
            break
        group.update(new)
    orbits = sorted({tuple(sorted({g[i] for g in group})) for i in range(len(X))})
    values = np.maximum(allowed[:, :, None] - np.arange(1, 6), 0)
    matrix = np.stack([values[:, o, :].mean(axis=1) for o in orbits], axis=1)
    # Equal vectors of orbit averages have identical effects on the search.
    _, keep = np.unique(matrix.reshape(len(allowed), -1), axis=0, return_index=True)
    print("Candidates after averaging", len(keep), "site orbits", len(orbits))
    return allowed[keep], matrix[keep]


def objective():
    # Heuristic continuation for the omitted tail in the short search.
    # Pair the outgoing demand with the increments of a convex price.
    grid = limits.Mesh(limits.nodes())
    slopes = [0] * len(grid.x)
    for p in reversed(infinite.primes_to(30000)):
        if p <= END:
            break
        slopes = grid.step(grid.feed(slopes, p), p, infinite.key(p))
    x = list(range(1, WIDTH))
    step = 1
    while x[-1] < END:
        x.extend(i * step for i in range(WIDTH, 2 * WIDTH))
        step *= 2
    v = grid.evaluate(slopes, x[-1] + 1)
    y = np.array([(v[i + 1] - v[i]) / limits.W for i in x])
    return np.diff(y, prepend=0.0)


def maximin(V, b, extra=None):
    # Maximize r subject to V q + b >= r and q on the simplex.
    m, n = V.shape
    lhs = np.c_[-V, np.ones(m)]
    if extra is not None:
        M, z, radius = extra
        cut = np.c_[M, np.zeros(len(M))]
        lhs = np.vstack([lhs, cut, -cut])
        b = np.r_[b, z + radius, -z + radius]
    res = linprog(
        np.r_[np.zeros(n), -1.0],
        A_ub=lhs,
        b_ub=b,
        A_eq=np.r_[np.ones(n), 0.0][None],
        b_eq=[1],
        method="highs",
        options={
            "primal_feasibility_tolerance": 1e-9,
            "dual_feasibility_tolerance": 1e-9,
        },
    )
    if not res.success:
        raise ArithmeticError(res.message)
    return np.maximum(0, res.x[:-1])


def iterate(pipe, matrices, score, iters=8):
    n, r, _ = matrices.shape
    # A rough convex price to avoid a degenerate initial distribution.
    v = np.array([0.0, 0.4, 1.5, 3.1, 5.2, 7.4])
    init = np.r_[v[1], np.diff(v, n=2)]
    q = maximin(np.einsum("nri,i->rn", matrices, init), np.zeros(r))
    spread = matrices.reshape(n, -1).T
    best = -1

    def value(rows, prefix):
        values = []
        for row in rows:
            x = np.maximum(0, np.floor(row * 10**13)).astype(np.int64)
            print(
                7,
                END,
                WIDTH,
                2,
                len(prefix),
                5,
                *prefix,
                *x,
                file=pipe.stdin,
                flush=True,
            )
            stop, _, *result = map(int, pipe.stdout.readline().split())
            values.append(1000 if stop else (np.array(result) / 10**13) @ score)
        return np.array(values)

    for step in range(iters):
        z = np.einsum("n,nri->ri", q, matrices)
        response = []
        gradients = []
        for prefix in PROBES:
            current = value(z, prefix)
            response.extend(current)
            grad = np.empty_like(z)
            for j in range(5):
                delta = 5e-6
                h = np.full(r, delta)
                if j:
                    h[z[:, j] + delta > z[:, j - 1]] *= -1
                new = z.copy()
                new[:, j] += h
                assert np.min(new) >= 0 and (np.diff(new, axis=1) <= 1e-12).all()
                grad[:, j] = (value(new, prefix) - current) / h
            gradients.append(grad)
        a = np.array(response)
        if a.min() > best:
            best, answer = a.min(), q.copy()
        print("Iteration", step, "search score", round(best, 7), flush=True)
        V = np.einsum("nri,kri->krn", matrices, gradients).reshape(-1, n)
        radius = 0.04 * 0.76**step
        q = maximin(V, a - V @ q, (spread, z.ravel(), radius))
    return answer


def integer_law(A, q, mass=500):
    real = q * mass / q.sum()
    weights = np.floor(real).astype(int)
    take = np.argsort(weights - real)[: mass - int(weights.sum())]
    weights[take] += 1
    assert weights.sum() == mass and min(weights) >= 0
    return " ".join(f"{w} " + "".join(map(str, v)) for w, v in zip(weights, A) if w)


def main():
    A, matrices = actions()
    with TemporaryDirectory(prefix="discover-forward-") as td:
        exe = check.build(td, "adjoint")
        with subprocess.Popen(
            [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1
        ) as proc:
            try:
                q = iterate(proc, matrices, objective())
            finally:
                proc.stdin.close()
                proc.wait()
        assert proc.returncode == 0
        law = integer_law(A, q)
        print("New integer law", law, flush=True)
        # Use the newly generated distribution in the complete verifier.
        import forward

        forward.main(exe, common=law)


if __name__ == "__main__":
    main()
