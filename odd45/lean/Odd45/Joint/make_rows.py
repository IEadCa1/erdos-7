"""Generate untrusted candidates for the Lean kernel. No third-party packages."""

from pathlib import Path
import sys
from math import isqrt
from itertools import count, islice

LIMIT = 192
SCALE = 10**10
WIDTH = 48
folder = Path(__file__).parent


def odd_primes(n):
    return list(
        islice(
            (p for p in count(3, 2) if all(p % j for j in range(3, isqrt(p) + 1, 2))), n
        )
    )


def up(x, y):
    return x // y + 1


def step(grid, slope, p, k, short):
    n, d = (p + 1, p * p) if short else (1, p - 1)
    b = d - n * k
    assert b > 0 and p * b >= d

    def old(i):
        return grid[i] if i <= LIMIT else grid[LIMIT] + slope * (i - LIMIT)

    def value(x):
        if short:
            t = up((p - 1) * old(2 * x) + old(3 * x), p)
        else:
            t = up(slope * x * (10 * (p - 1) + 1), p - 1)
            for j in range(9, 1, -1):
                t = up((p - 1) * old(j * x) + t, p)
        e = b + n * max(0, k - x)
        cost = n * max(0, x - k) * SCALE * p * e
        y = grid[x] * p * e * b + cost
        v = max(
            y + t * d * b - grid[x] * d * b,
            y + t * d * e + SCALE * b * b * p - grid[x] * d * e - SCALE * b * e * p,
        )
        return -(-v // (p * e * b))

    return [value(i) for i in range(LIMIT + 1)], slope - (-n * (slope + SCALE) // b)


def create(N):
    k = list(map(int, (folder / f"k{N}.txt").read_text().split()))
    ps = odd_primes(N)[2:]
    assert len(ps) == len(k)
    grid, slope = [0] * (LIMIT + 1), 0
    output = []
    for p, t in reversed(list(zip(ps, k))):
        short = N == 61 and p == 7
        grid, slope = step(grid, slope, p, t, short)
        assert all(0 <= q < 2**WIDTH for q in grid)
        packed = sum(a << (WIDTH * i) for i, a in enumerate(grid))
        output.append(f"  (⟨⟨{p},{t}⟩,{str(short).lower()}⟩,⟨{slope},0x{packed:x}⟩)")
    print("support size", N, "numerators at 1..6", grid[1:7])
    head = "module\n\npublic import Odd45.Joint.Chain\n\n@[expose] public section\nset_option autoImplicit false\nnamespace Odd45.Joint\n"
    head += "\n/- Data only. 48 bits per node, little-endian by node index. -/\n"
    body = f"def cert{N} : Chain := [\n" + ",\n".join(output[::-1]) + "]\n"
    proof = f"""
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem passes{N} : CoversAll cert{N} := by decide +kernel
end Odd45.Joint
"""
    file = folder / f"Cert{N}.lean"
    expected = (head + body + proof).rstrip() + "\n"
    if "--write" in sys.argv:
        file.write_text(expected)
    else:
        if file.read_text() != expected:
            raise RuntimeError("Different data: " + file.name)
        print("MATCH", file.name)


if __name__ == "__main__":
    for n in [51, 61]:
        create(n)
