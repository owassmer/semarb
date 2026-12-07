"""Decompress each .zst file in a stream and print the length and SHA-256 of its bytes. Writes nothing.

usage: python zstd_verify.py FILE.zst [FILE.zst ...]

Uses the same decompressor settings as zstd_pack.py (a 128 MB window).
"""
import hashlib
import sys
from pathlib import Path

import zstandard

for name in sys.argv[1:]:
    digest = hashlib.sha256()
    length = 0
    with Path(name).open("rb") as raw:
        reader = zstandard.ZstdDecompressor(max_window_size=1 << 27).stream_reader(raw)
        while chunk := reader.read(8 << 20):
            digest.update(chunk)
            length += len(chunk)
    print(f"{digest.hexdigest()}  {length:,} bytes decompressed  {name}")
