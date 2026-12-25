"""Replay the exported proof objects without downloading mathlib.
Python >= 3.10 and the Lean toolchain specified in lean-toolchain suffice.
Run from any directory. No generated file is kept in the source tree.
"""

import argparse
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CORE = (
    "fbdc2043dd7ddb697f75ff226faf44de4152e4e616f8d005899aea187e523d45",
    (
        "omega_ge_40",
        "omega_ge_52",
        "omega_ge_62",
        "Joint.many_large_primes",
        "price_bound",
        "compare",
        "Stage.stage_dcx",
        "rebate",
        "transfer_bound",
        "three_mem",
        "Unlimited.period_needs_three",
        "fortyfive_dvd",
        "capped_profile",
        "primes_through_19",
        "Forward.clipped_increment",
        "Forward.adjoint_step",
        "Forward.forward_stage",
    ),
)
EXPORTS = {"Odd45": CORE}


def inspect(path, digest, requested):
    # Inspect public declaration names and reject additional axiom declarations.
    # This only checks the inventory. The kernel checks the actual proofs.
    names = {0: ""}
    axioms = set()
    theorems = set()
    with path.open("rb") as stream:
        if json.loads(next(stream))["meta"]["lean"]["version"] != "4.37.1":
            raise ValueError("unexpected Lean export version")
        for line in stream:
            if not (b'"in":' in line or b'"thm":' in line or b'"axiom":' in line):
                continue
            item = json.loads(line)
            if "in" in item:
                node = item.get("str", item.get("num"))
                prefix = names[node["pre"]]
                part = str(node.get("str", node.get("i")))
                names[item["in"]] = f"{prefix}.{part}" if prefix else part
            if "axiom" in item:
                axioms.add(names[item["axiom"]["name"]])
            if "thm" in item:
                theorems.add(names[item["thm"]["name"]])
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"unexpected axioms {sorted(axioms)}")
    missing = {"Odd45." + name for name in requested} - theorems
    if missing:
        raise ValueError(f"missing theorems {sorted(missing)}")
    print("sha256", digest)
    print("axioms", ", ".join(sorted(axioms)))
    print("theorems", ", ".join("Odd45." + name for name in requested), flush=True)


def run(name, prefix, kernels):
    digest, requested = EXPORTS[name]
    with TemporaryDirectory(prefix="odd45-") as tmp:
        path = Path(tmp) / (name + ".jsonl")
        h = hashlib.sha256()
        export = ROOT / "verified" / (name + ".jsonl.xz")
        if not export.is_file():
            # The Git checkout can read the original proof from the Lean ZIP.
            import sys

            sys.path.insert(0, str(ROOT.parent))
            from restore import member

            export = member(export)
        with (
            lzma.open(export, "rb") as src,
            path.open("wb") as f,
        ):
            while data := src.read(1 << 20):
                h.update(data)
                f.write(data)
        if h.hexdigest() != digest:
            raise ValueError("the proof export has changed")
        inspect(path, digest, requested)
        for program, flag in kernels:
            print("checking with", program, flush=True)
            subprocess.run([prefix / "bin" / program, flag, path], check=True, cwd=tmp)
            print("PASS", program, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--kernel", choices=["both", "standard", "lean4lean"], default="both"
    )
    ap.add_argument("--prefix", type=Path, help="installed Lean 4.37.1 directory")
    opts = ap.parse_args()
    prefix = opts.prefix
    if prefix is None:
        prefix = Path(
            subprocess.check_output(
                ["lean", "--print-prefix"], text=True, cwd=ROOT
            ).strip()
        )
    kernels = []
    if opts.kernel != "lean4lean":
        kernels.append(("leanchecker", "--from-export"))
    if opts.kernel != "standard":
        kernels.append(("lean4lean", "--import"))
    for name in EXPORTS:
        run(name, prefix.resolve(), kernels)


if __name__ == "__main__":
    main()
