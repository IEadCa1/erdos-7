"""Recompute the elementary integer consequences of the grid exclusions."""
from math import prod
from suffix import PR
cases = [
    (5, 25, 13, 3, 38),
    (7, 65, 23, 3**2*5*7, 132),
    (9, 301, 61, 3**4*5**2*7*11*13, 845),
]
for m,count,last,extra,exp in cases:
    known = prod(p for p in PR if 3<=p<=last)*extra
    minimum = prod(PR[1:count+1])*extra
    assert 10**exp < minimum < 10**(exp+1)
    print(f"m >= {m}    forced divisor = {known}    omega >= {count}    "
          f"largest prime >= {PR[count]}    Q > 10^{exp}")
