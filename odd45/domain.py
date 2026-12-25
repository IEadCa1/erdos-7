"""Geometry of the 3,5 fibres and the six independent placements."""

from itertools import product


def charts(omit=None):
    rows = [0, 0, 1, 1, 1]
    if omit == 3:
        rows.extend([2] * 3)
    if omit == 9:
        rows = [0, 0, 0, 1, 1, 1]
    width = 5 if omit == 5 else 4
    if omit == 15:
        blocks = [-1]
    elif omit == 9:
        blocks = [0]
    else:
        blocks = [0, 1]
    for h in blocks:
        candidates = [rows.index(r) for r in sorted(set(rows))]
        if omit == 3 and h == 0:
            candidates.remove(5)
        holes = [(-1, -1)] if omit == 45 else product(candidates, range(1 if omit == 15 else 2))
        for i, c in holes:
            if i >= 0 and (rows[i], c) == (h, 0):
                continue
            X = tuple(
                (r, j, l)
                for j, r in enumerate(rows)
                for l in range(width)
                if (r, l) != (h, 0) and (j, l) != (i, c)
            )
            yield (h, i, c), X


def actions(X, minus=None):
    G = sorted({r for r, j, c in X})
    I = sorted({j for r, j, c in X})
    C = sorted({c for r, j, c in X})
    B = sorted({(r, c) for r, j, c in X})
    choices = [G, I, C, B, range(len(X))]
    for k, u in enumerate([3, 9, 5, 15, 45]):
        if u == minus:
            choices[k] = [-1]
    for a, b, d, e, f in product(*choices):
        yield tuple(
            int(minus != 1) + (a == r) + (b == j) + (d == l) + (e == (r, l)) + (f == i)
            for i, (r, j, l) in enumerate(X)
        )


def generators(X, label):
    h, leaf, col = label
    for r in sorted({r for r, j, c in X}):
        J = sorted({i for t, i, c in X if r == t and i != leaf})
        for j in J[1:]:
            yield tuple(X.index((t, {J[0]: j, j: J[0]}.get(i, i), c)) for t, i, c in X)
    L = sorted({l for r, j, l in X if l != col and (h < 0 or l != 0)})
    for c in L[1:]:
        yield tuple(X.index((t, i, {L[0]: c, c: L[0]}.get(l, l))) for t, i, l in X)


def orbits(X, label, minus=None):
    dirs = list(generators(X, label))
    A = set(actions(X, minus))
    found = []
    while A:
        seed = A.pop()
        seen = {seed}
        todo = [seed]
        while todo:
            z = todo.pop()
            for g in dirs:
                a = tuple(z[j] for j in g)
                if a in seen:
                    continue
                A.remove(a)
                seen.add(a)
                todo.append(a)
        found.append(min(seen))
    return sorted(found)


def canonical(X, label, z):
    dirs = list(generators(X, label))
    z = tuple(z)
    seen = {z}
    todo = [z]
    while todo:
        u = todo.pop()
        for g in dirs:
            a = tuple(u[j] for j in g)
            if a not in seen:
                seen.add(a)
                todo.append(a)
    return min(seen)
