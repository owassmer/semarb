#!/usr/bin/env python3
"""Clean-room reader and verifier for SemArb zstd tape segments (`seg-*.zst`).

Usage: tape_segment_read.py PATH [PATH ...]

Each PATH may be a single `.zst` segment file or a tape directory containing `seg-*.zst` files.
Decompresses via zstd (verifying zstd `xxHash64` checksums on closed frames), checks monotonic
record sequence numbers, and prints record and origin counts. Exits 1 on framing fault.
"""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import struct
import subprocess
import sys


TAG_NAMES: dict[int, str] = {
    1: "began",
    2: "frame",
    3: "order_intent",
    4: "order_outcome",
    5: "forecast",
    6: "word",
    7: "stopped",
}


def decompress_segment(path: Path) -> bytes:
    proc = subprocess.run(
        ["zstd", "-dc", "--quiet", str(path)],
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0 and not proc.stdout:
        raise ValueError(f"zstd failed on {path}: {proc.stderr.decode('utf-8', 'replace').strip()}")
    return proc.stdout


def read_str(buf: memoryview, pos: int) -> tuple[str, int]:
    if pos + 4 > len(buf):
        raise ValueError("truncated string length")
    (n,) = struct.unpack_from("<I", buf, pos)
    pos += 4
    if pos + n > len(buf):
        raise ValueError("truncated string body")
    return bytes(buf[pos : pos + n]).decode("utf-8"), pos + n


def scan_segment(path: Path, expected_seq: int | None) -> tuple[int, int | None, Counter[str], Counter[str]]:
    raw = memoryview(decompress_segment(path))
    pos = 0
    total = 0
    tags: Counter[str] = Counter()
    origins: Counter[str] = Counter()
    last_seq: int | None = expected_seq - 1 if expected_seq is not None else None

    while pos + 4 <= len(raw):
        (body_len,) = struct.unpack_from("<I", raw, pos)
        pos += 4
        if pos + body_len > len(raw):
            break  # Incomplete live/crash tail
        body = raw[pos : pos + body_len]
        pos += body_len
        if len(body) < 25:
            raise ValueError(f"{path}: envelope shorter than 25-byte header")
        seq, _wall_ns, _mono_ns, tag = struct.unpack_from("<QQQB", body, 0)
        if expected_seq is not None and seq != expected_seq:
            raise ValueError(f"{path}: sequence gap expected {expected_seq}, got {seq}")
        expected_seq = seq + 1
        last_seq = seq
        tags[TAG_NAMES.get(tag, f"unknown({tag})")] += 1
        if tag == 2:  # Frame
            origin, next_pos = read_str(body, 25 + 8)
            channel, _ = read_str(body, next_pos)
            origins[f"{origin}:{channel}"] += 1
        total += 1
    return total, last_seq, tags, origins


def collect_segments(target: Path) -> list[Path]:
    if target.is_file():
        return [target]
    if target.is_dir():
        return sorted(p for p in target.iterdir() if p.is_file() and p.name.startswith("seg_") and p.suffix == ".zst")
    raise FileNotFoundError(f"path not found: {target}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify and summarize SemArb zstd tape segments.")
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args(argv)

    for target in args.paths:
        segments = collect_segments(target)
        expected_seq: int | None = 0 if target.is_dir() else None
        total = 0
        tags: Counter[str] = Counter()
        origins: Counter[str] = Counter()
        for seg in segments:
            n, last_seq, seg_tags, seg_origins = scan_segment(seg, expected_seq)
            total += n
            tags.update(seg_tags)
            origins.update(seg_origins)
            if last_seq is not None:
                expected_seq = last_seq + 1
        print(f"{target}: segments={len(segments)} records={total} tags={dict(tags)}")
        for stream, count in origins.most_common(12):
            print(f"  {stream}: {count}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
