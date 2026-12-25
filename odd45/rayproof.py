"""Verify an integer nonnegative decomposition of a price table.

Input rows K[1..72] include a zero at 1. Preserve the chosen pure cofactor.
The guarantee uses no clustering or prior bound on the error of the fit.
"""

import lzma
from tables import H, values


def key(n):
    if isinstance(n, int):
        return str(n)
    i, j = n
    return f"{i}_{j}"


def unpack(row):
    assert len(row) == H + 1 and row[0] == row[1] == 0
    v = [row[2]] + [row[j + 1] - 2 * row[j] + row[j - 1] for j in range(2, H)]
    assert min(v) >= 0
    return v


def parse_terms(line, limit):
    terms = {}
    for item in line:
        k, v = map(int, item.split("/"))
        assert 1 <= k <= limit and k not in terms and v > 0
        terms[k] = v
    return terms


def factorize(D, path, fixed):
    assert fixed in D
    for v in D.values():
        unpack(v)
    table = {key(n): unpack(v) for n, v in D.items() if n != fixed}
    assert len(table) == len(D) - 1
    with lzma.open(path, "rt", encoding="ascii") as stream:
        size = int(next(stream))
        assert 1 <= size <= 5000
        rays = [parse_terms(next(stream).split(), H - 1) for _ in range(size)]
        q = [0] * size
        left = [0] * (H - 1)
        for line in stream:
            label, *pairs = line.split()
            v = table.pop(label)
            for i, t in parse_terms(pairs, size).items():
                for j, c in rays[i - 1].items():
                    v[j - 1] -= c * t
                q[i - 1] += t
            assert min(v) >= 0
            for j, t in enumerate(v):
                left[j] += t
        assert not table
    result = {fixed: D[fixed]}
    for i, (r, t) in enumerate(zip(rays, q)):
        if t:
            result["ray", i] = values({j: c * t for j, c in r.items()})
    for j, c in enumerate(left, 1):
        if c:
            result["remainder", j] = values({j: c})
    assert list(map(sum, zip(*result.values()))) == list(map(sum, zip(*D.values())))
    return result
