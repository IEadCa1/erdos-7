"""Independent integer and literal-placement checks on the tight finite rows."""

from argparse import ArgumentParser
import audit11
import audit_pairs
import verify_deep

ONE = {
    "n170": (
        3,
        "3443233112112112",
        "2233344122122122",
        230991598518356548,
        230991600000000000,
        233578041329928394,
    ),
    "c350": (
        0,
        "23113222322233334",
        "14113333422232223",
        269499998483225732,
        269500000000000000,
        271038815555160731,
    ),
}
TWO = {
    "n170": (
        3,
        "2243334113113113",
        "2211121242242353",
        "2423353121122121",
        456017116087513088,
        456017120000000000,
    ),
    "c350": (
        3,
        "3352223113113113",
        "1211121242242363",
        "2111211422422633",
        548817217945271268,
        548817260000000000,
    ),
}
THREE = {
    "n170": (
        3,
        "2234334113113113",
        "1211131242242353",
        "3542242121121121",
        6032238056773316148,
        6032722624000000000,
    ),
    "c350": (
        3,
        "1121112224225335",
        "2523353121121121",
        "2244335112112112",
        7266974947602316596,
        7267157104000000000,
    ),
}


def run(case):
    print("Checking", case, flush=True)
    ks = verify_deep.thresholds(case)
    audit_pairs.NEAR[case] = ONE[case]
    D, pkt = verify_deep.first(case, ks)
    audit_pairs.first(case, D, pkt)
    for d, rows in ((2, TWO), (3, THREE)):
        audit11.compare(verify_deep.model(case, d), None, None, case, rows[case])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("cases", nargs="*")
    for case in p.parse_args().cases or ONE:
        run(case)
    print("PASS")
