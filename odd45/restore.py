"""Verify and join the original Odd45 ZIP volumes using only Python 3.10+.

Default: restore the five large inputs under odd45/. Use --lean for the
two Lean inputs only. Use --archives to produce the original ZIPs instead
or --check to validate the volumes without writing. No network access.
"""

import argparse
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT / "archive" / "odd45"
FULL = "Erdos7-odd45.zip"
LEAN = "Erdos7-Lean.zip"
ZIP_SHA = {
    FULL: "9dc2f1ee2e81403b43414e67e689d5306d90ab230346ccf60956634ece104487",
    LEAN: "24087a9aa16d8d68126cee5256beaf51c6fa6ec3a8afd5565ec4fcee277650bb",
}
FILES = (
    "odd45/lean/Odd45/Wide/Inner.lean",
    "odd45/lean/verified/Odd45.jsonl.xz",
    "odd45/cert/n170pairs.txt.xz",
    "odd45/cert/c350pairs.txt.xz",
    "odd45/cert/square11pairs.txt.xz",
)


def manifest():
    return json.loads((DIR / "manifest.json").read_text(encoding="utf-8"))


def validate(data, digest, name):
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {name}")


def joined(name):
    info = manifest()["archives"][name]
    stream = BytesIO()
    for i, (size, digest) in enumerate(info["parts"], 1):
        part = DIR / f"{name}.{i:03d}"
        data = part.read_bytes()
        if len(data) != size:
            raise ValueError(f"Wrong volume length for {part.name}")
        validate(data, digest, part.name)
        stream.write(data)
    if stream.tell() != info["length"]:
        raise ValueError(f"Wrong length for {name}")
    validate(stream.getbuffer(), ZIP_SHA[name], name)
    stream.seek(0)
    return stream


def read_input(archive, name, rel):
    if rel not in FILES:
        raise FileNotFoundError(rel)
    key = rel.removeprefix("odd45/") if name == LEAN else rel
    data = archive.read(key)
    validate(data, manifest()["restore"][rel], rel)
    return data


def member(path):
    """An in-memory input for the Python verifiers in a fresh checkout."""
    rel = Path(path).resolve().relative_to(ROOT).as_posix()
    name = LEAN if rel in FILES[:2] else FULL
    with joined(name) as stream, ZipFile(stream) as archive:
        return BytesIO(read_input(archive, name, rel))


def write_new(path, data, digest):
    if path.resolve() != path or path.is_symlink():
        raise ValueError(f"Unexpected symlink at {path}")
    if path.exists():
        validate(path.read_bytes(), digest, path.name)
        print("Already verified", path.relative_to(ROOT))
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        f.write(data)
    try:
        validate(tmp.read_bytes(), digest, path.name)
        # A competing process cannot cause a preexisting file to be replaced.
        try:
            os.link(tmp, path)
        except FileExistsError:
            validate(path.read_bytes(), digest, path.name)
        except OSError:
            # Some file systems have no hard links. 'xb' still prevents overwrite.
            with path.open("xb") as dest:
                dest.write(data)
        validate(path.read_bytes(), digest, path.name)
    finally:
        tmp.unlink(missing_ok=True)
    print("Verified", path.relative_to(ROOT))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="only use the Lean ZIP")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="verify ZIPs without writing")
    group.add_argument("--archives", action="store_true", help="write ZIPs instead of inputs")
    args = parser.parse_args()
    if args.check or args.archives:
        for name in ([LEAN] if args.lean else [LEAN, FULL]):
            with joined(name) as stream, ZipFile(stream) as archive:
                if archive.testzip() is not None:
                    raise ValueError(f"Invalid ZIP entry in {name}")
                print("SHA-256", name, ZIP_SHA[name], len(archive.namelist()), "files")
                if args.archives:
                    write_new(DIR / name, stream.getbuffer(), ZIP_SHA[name])
        return
    name = LEAN if args.lean else FULL
    with joined(name) as stream, ZipFile(stream) as archive:
        for rel in (FILES[:2] if args.lean else FILES):
            write_new(ROOT / rel, read_input(archive, name, rel), manifest()["restore"][rel])


if __name__ == "__main__":
    main()
