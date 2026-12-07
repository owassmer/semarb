"""SHA-256 and length of each file named, read in 8 MB chunks so memory stays flat. Read-only.

usage: python sha256_stream.py FILE [FILE ...]
"""
import hashlib
import sys
from pathlib import Path

for name in sys.argv[1:]:
    digest = hashlib.sha256()
    length = 0
    with Path(name).open("rb") as handle:
        while chunk := handle.read(8 << 20):
            digest.update(chunk)
            length += len(chunk)
    print(f"{digest.hexdigest()}  {length:,} bytes  {name}")
