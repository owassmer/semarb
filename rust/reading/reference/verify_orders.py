"""Check each order production's byte witnesses, not its interpretation.

Usage: verify_orders.py ARCHIVE TEXT_LAYERS
"""

import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys


READER = Path(__file__).resolve().parents[1]


def checked(raw, expected, name):
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"digest mismatch: {name}")
    return raw


def verify(row, archive, layers):
    relative = Path(row["path"])
    if relative.is_absolute() or ".." in relative.parts:
        raise ValueError("expected an archive-relative path")
    if relative.parts[0] == "rows":
        root = READER.parents[1]
    elif relative.suffix == ".txt":
        root = layers
    else:
        root = archive
    raw = checked((root / relative).read_bytes(), row["sha256"], relative)
    if relative.suffix == ".gz":
        raw = gzip.decompress(raw)
    if raw.startswith(b"%PDF-"):
        raw = subprocess.run(["pdftotext", "-layout", "-", "-"], input=raw,
                             stdout=subprocess.PIPE, check=True).stdout
    if row["pointer"]:
        value = json.loads(raw)
        for index in row["pointer"]:
            value = value[index]
        raw = value.encode("utf-8")
    checked(raw, row["layer"], row["pointer"])
    end = 0
    for start, text in row["sites"]:
        if start < end or start > len(raw) or not raw.startswith(text.encode(), start):
            raise ValueError(f"quote mismatch: {relative} at {start}")
        end = start + len(text.encode())
    if not row["sites"]:
        raise ValueError("empty production")


if __name__ == "__main__":
    archive, layers = map(Path, sys.argv[1:])
    rows = list(map(json.loads, (READER / "src/rules/ordinal.jsonl").read_bytes().splitlines()))
    if not rows:
        raise ValueError("missing order witnesses")
    for row in rows:
        verify(row, archive, layers)
    print(f"{len(rows)} productions, {sum(len(r['sites']) for r in rows)} quotes, "
          f"{len({r['sha256'] for r in rows})} archive objects")
