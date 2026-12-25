"""Run every main integer comparison and compute the resulting period bounds.
No previously computed diagonal is loaded. The large-prime mesh is built once.
"""

from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import check
import forward
import infinite
import limits
import obstruction
import short
import tables
import universal
import verify11
import verify21
import verify_deep


def periods():
    # v3=2, v5=1 and v11>=2. For v7>=3 there are at least 171 primes.
    # If v7=2, there are at least 351. The prime lists already include
    # 3, 5, 7 and 11 once each.
    p = tables.primes(351)
    assert p[:4] == [3, 5, 7, 11] and p[170] == 1021 and p[350] == 2377
    first = 3 * 7**2 * 11 * prod(p[:171])
    second = 3 * 7 * 11 * prod(p)
    assert second > first > 1684 * 10**427
    assert second > 1544 * 10**1005
    print("Final lower bound on Q", first, flush=True)
    print("Final lower bound on Q if v7=2", second, flush=True)


def main():
    print("Independent short computations", flush=True)
    short.check()
    universal.main()
    obstruction.check_lower()
    print("Synchronized obstruction", flush=True)
    limits.main()
    print("Forward test with all real parameters", flush=True)
    with TemporaryDirectory(prefix="odd45-forward-") as td:
        forward.main(check.build(td, "adjoint"))
    print("Finite prime counts", flush=True)
    with TemporaryDirectory(prefix="odd45-all-") as td:
        exe = check.build(td)
        worker = check.build(td, "block_support")
        for case in verify_deep.CASES:
            verify_deep.main_case(case, exe, worker, Path(td) / "finite.in")
    print("Rebuilding the unrestricted prime grid", flush=True)
    mesh = infinite.Mesh()
    shared = (mesh, mesh.initial())
    check.run(check.CASES, detail=True, shared=shared)
    print("Modulus 21", flush=True)
    verify21.run(shared)
    print("Second power of 11", flush=True)
    with TemporaryDirectory(prefix="odd45-all-") as td:
        verify11.execute(*shared, td)
    periods()
    print("PASS all primary integer tests", flush=True)


if __name__ == "__main__":
    main()
