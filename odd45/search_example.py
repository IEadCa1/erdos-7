"""Optional discovery example. Requires NumPy + SciPy, not used by check.py.
Find weights from scratch for the same difficult row as obstruction.py.
The LP is a search heuristic. Only the final, ungrouped integer test counts.
"""

from collections import defaultdict
from pathlib import Path
import os
import subprocess
import tempfile

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

import check
import domain
import obstruction
import spectrum

Z = np.array(obstruction.Z, dtype=int)
SHAPE = obstruction.XID


def groups(packet, how_many):
    # Grouping reduces the value of a sum of independent maxima.
    # Use this relaxation only to discover weights.
    _, main, other = packet
    bank = defaultdict(lambda: [0] * 15)
    for v in main + [[0] * 5 + u for u in other]:
        priority = [4 * x for x in v[:5]] + v[5:]
        key = tuple(sorted(range(15), key=lambda i: -priority[i])[:how_many])
        for j, x in enumerate(v):
            bank[key][j] += x
    return np.array([bank[k] for k in sorted(bank)], float) / spectrum.UNIT


def find(data, packet, vertices, iterations=60):
    n = len(Z)
    h = np.maximum(vertices[:, :, None] - np.arange(1, 6), 0).astype(float)
    payoff = np.vstack([data, np.zeros(15)])
    m = len(payoff)
    # Last epigraph variable is for the higher pure-power overflow.
    cost = np.r_[np.tile(6 * Z + 2, 2), np.ones(m)] / 42
    equal = csr_matrix(np.r_[np.ones(2 * n), np.zeros(m)][None, :])
    x = np.full(2 * n, 1 / (2 * n))
    best = 10
    eye = np.eye(m)
    seen = set()
    constraints = None
    R = 6 * (6 - Z) - 2
    assert np.min(R) >= 0
    for turn in range(iterations):
        a, b = x[:n], x[n:]
        w = a + b
        score = (
            np.hstack([np.einsum("isk,s->ik", h, u) for u in [w * R, 6 * a, 6 * b]]) @ payoff.T
        )
        score[:, -1] = h[:, :, 1] @ w
        val = (np.dot(w, 6 * Z + 2) + score.max(0).sum() + 6 * packet[0] / spectrum.UNIT) / 42
        if val < best:
            best = val
            candidate = x.copy()
        rows = []
        for j, i in enumerate(score.argmax(0)):
            if (j, i) in seen:
                continue
            seen.add((j, i))
            if j == m - 1:
                v = np.tile(h[i, :, 1], 2)
            else:
                f, g, k = payoff[j].reshape(3, 5)
                v0 = R * (h[i] @ f)
                v = np.r_[v0 + 6 * (h[i] @ g), v0 + 6 * (h[i] @ k)]
            rows.append(np.r_[v, -eye[j]])
        if not rows:
            break
        part = csr_matrix(rows)
        constraints = part if constraints is None else vstack((constraints, part), format="csr")
        fit = linprog(
            cost,
            A_ub=constraints,
            b_ub=np.zeros(constraints.shape[0]),
            A_eq=equal,
            b_eq=[1],
            method="highs",
        )
        if not fit.success:
            raise RuntimeError(fit.message)
        if best - (fit.fun + packet[0] / (7 * spectrum.UNIT)) < 2e-8:
            break
        x = fit.x[: 2 * n]
    print("Relaxation", m - 1, "price groups", len(seen), "cuts", f"{best:.9f}")
    return candidate


def integer_score(exe, folder, packet, charts, x):
    # Re-evaluate every ungrouped price. This is a one-row check only.
    a, b = np.rint(x.reshape(2, -1) * 55000).astype(int).tolist()
    q = [2 * (s + t) for s, t in zip(a, b)]
    record = SHAPE, 0, Z.tolist(), a, b, q
    path = folder / "candidate.in"
    spectrum.dump(path, packet)
    with open(path, "a") as f:
        check.write_input(f, "n105", charts, [record])
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    with open(path) as f:
        r = subprocess.run(
            [str(exe)], stdin=f, check=True, text=True, capture_output=True, env=env
        )
    i, j, top, den, *_ = map(int, r.stdout.split())
    assert i == SHAPE and j == 0 and den == 42 * spectrum.UNIT * (sum(a) + sum(b))
    print("Ungrouped integers", top, den)
    if top >= den:
        return False
    print("One valid row, without reading the saved weights")
    print(i, "".join(map(str, Z)), *a, *b)
    return True


def main():
    packet = check.finite()
    charts = check.geometry("n105")
    V = np.array(list(domain.actions(charts[SHAPE][1])))
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        exe = check.build(folder)
        for k in (2, 3, 4):
            x = find(groups(packet, k), packet, V)
            if integer_score(exe, folder, packet, charts, x):
                return
    raise SystemExit(
        "No row found on this run; the verified table is independent of this optional search."
    )


if __name__ == "__main__":
    main()
