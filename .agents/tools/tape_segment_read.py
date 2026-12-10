#!/usr/bin/env python3
"""Clean-room reader and verifier for SemArb zstd tape segments (`seg_DDDDDDDD.zst`).

Usage: tape_segment_read.py PATH [PATH ...]

Each PATH may be a single `.zst` segment file or a tape directory containing `seg_DDDDDDDD.zst`
files. Decompresses via zstd (strictly verifying `xxHash64` checksums on every closed segment),
decodes and validates all 7 record layouts, checks contiguous monotonic record sequence numbers,
and prints record and origin counts. Exits 1 on any framing, tag, or checksum fault.
"""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import struct
import subprocess


TAG_NAMES: dict[int, str] = {
    1: "began",
    2: "frame",
    3: "order_intent",
    4: "order_outcome",
    5: "forecast",
    6: "word",
    7: "stopped",
}


def is_segment_filename(name: str) -> bool:
    return (
        len(name) == 16
        and name.startswith("seg_")
        and name.endswith(".zst")
        and name[4:12].isascii()
        and name[4:12].isdecimal()
    )


def decompress_segment(path: Path, *, allow_live_tail: bool) -> bytes:
    proc = subprocess.run(
        ["zstd", "-dc", "--quiet", str(path)],
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", "replace").strip()
        if not allow_live_tail or not proc.stdout:
            raise ValueError(f"zstd failed on {path}: {err}")
        err_low = err.lower()
        if "checksum" in err_low or "corrupt" in err_low or "does not match" in err_low:
            raise ValueError(f"zstd checksum/corruption error on {path}: {err}")
    return proc.stdout


def read_bytes(buf: memoryview, pos: int) -> tuple[bytes, int]:
    if pos + 4 > len(buf):
        raise ValueError("truncated byte length")
    (n,) = struct.unpack_from("<I", buf, pos)
    pos += 4
    if pos + n > len(buf):
        raise ValueError("truncated byte body")
    return bytes(buf[pos : pos + n]), pos + n


def read_str(buf: memoryview, pos: int) -> tuple[str, int]:
    raw, next_pos = read_bytes(buf, pos)
    try:
        return raw.decode("utf-8"), next_pos
    except UnicodeDecodeError as exc:
        raise ValueError(f"invalid utf-8 string: {exc}") from exc


def read_u8(buf: memoryview, pos: int) -> tuple[int, int]:
    if pos + 1 > len(buf):
        raise ValueError("truncated u8")
    return buf[pos], pos + 1


def read_u16(buf: memoryview, pos: int) -> tuple[int, int]:
    if pos + 2 > len(buf):
        raise ValueError("truncated u16")
    return struct.unpack_from("<H", buf, pos)[0], pos + 2


def read_u32(buf: memoryview, pos: int) -> tuple[int, int]:
    if pos + 4 > len(buf):
        raise ValueError("truncated u32")
    return struct.unpack_from("<I", buf, pos)[0], pos + 4


def read_u64(buf: memoryview, pos: int) -> tuple[int, int]:
    if pos + 8 > len(buf):
        raise ValueError("truncated u64")
    return struct.unpack_from("<Q", buf, pos)[0], pos + 8


def validate_record_body(tag: int, body: memoryview) -> str | None:
    pos = 25
    stream_label: str | None = None
    if tag == 1:  # Began
        _, pos = read_u64(body, pos)
        _, pos = read_str(body, pos)
        if pos + 32 > len(body):
            raise ValueError("truncated Began sha256")
        pos += 32
    elif tag == 2:  # Frame
        _, pos = read_u64(body, pos)
        origin, pos = read_str(body, pos)
        channel, pos = read_str(body, pos)
        _, pos = read_str(body, pos)  # account
        direction, pos = read_u8(body, pos)
        if direction not in (0, 1):
            raise ValueError(f"invalid Frame direction {direction}")
        _, pos = read_u16(body, pos)  # kind
        _, pos = read_bytes(body, pos)  # payload
        stream_label = f"{origin}:{channel}"
    elif tag == 3:  # OrderIntent
        for _ in range(6):  # client_order_id, origin, account, asset, worst_debit, worst_loss
            _, pos = read_str(body, pos)
        _, pos = read_u64(body, pos)  # deadline_monotonic_ns
        _, pos = read_bytes(body, pos)  # payload
    elif tag == 4:  # OrderOutcome
        for _ in range(3):  # client_order_id, origin, account
            _, pos = read_str(body, pos)
        status, pos = read_u8(body, pos)
        if status not in (0, 1, 2, 3):
            raise ValueError(f"invalid OrderOutcome status {status}")
        _, pos = read_str(body, pos)  # detail
    elif tag == 5:  # Forecast
        _, pos = read_u64(body, pos)  # cut
        _, pos = read_u64(body, pos)  # model_training_cut
        _, pos = read_str(body, pos)  # listing_registry
        _, pos = read_str(body, pos)  # listing_code
        count, pos = read_u32(body, pos)
        for _ in range(count):
            _, pos = read_str(body, pos)
        if pos + 32 > len(body):
            raise ValueError("truncated Forecast weights_sha256")
        pos += 32
    elif tag == 6:  # Word
        for _ in range(5):  # said, at, given_in, bound_asset, bound_loss
            _, pos = read_str(body, pos)
        count, pos = read_u32(body, pos)
        for _ in range(count):
            _, pos = read_str(body, pos)
    elif tag == 7:  # Stopped
        _, pos = read_str(body, pos)
    else:
        raise ValueError(f"unknown record tag {tag}")

    if pos != len(body):
        raise ValueError(f"trailing {len(body) - pos} bytes in tag {tag} record")
    return stream_label


def scan_segment(
    path: Path,
    expected_seq: int | None,
    *,
    allow_live_tail: bool,
) -> tuple[int, int | None, Counter[str], Counter[str]]:
    raw = memoryview(decompress_segment(path, allow_live_tail=allow_live_tail))
    pos = 0
    total = 0
    tags: Counter[str] = Counter()
    origins: Counter[str] = Counter()
    last_seq: int | None = expected_seq - 1 if expected_seq is not None else None

    while pos < len(raw):
        if pos + 4 > len(raw):
            if allow_live_tail:
                break
            raise ValueError(f"{path}: truncated length prefix in closed segment")
        (body_len,) = struct.unpack_from("<I", raw, pos)
        pos += 4
        if pos + body_len > len(raw):
            if allow_live_tail:
                break
            raise ValueError(f"{path}: truncated record body in closed segment")
        body = raw[pos : pos + body_len]
        pos += body_len
        if len(body) < 25:
            raise ValueError(f"{path}: envelope shorter than 25-byte header")
        seq, _wall_ns, _mono_ns, tag = struct.unpack_from("<QQQB", body, 0)
        if expected_seq is not None and seq != expected_seq:
            raise ValueError(f"{path}: sequence gap expected {expected_seq}, got {seq}")
        expected_seq = seq + 1
        last_seq = seq
        if tag not in TAG_NAMES:
            raise ValueError(f"{path}: unknown record tag {tag}")
        stream_label = validate_record_body(tag, body)
        tags[TAG_NAMES[tag]] += 1
        if stream_label is not None:
            origins[stream_label] += 1
        total += 1
    return total, last_seq, tags, origins


def collect_segments(target: Path) -> list[Path]:
    if target.is_file():
        return [target]
    if target.is_dir():
        return sorted(p for p in target.iterdir() if p.is_file() and is_segment_filename(p.name))
    raise FileNotFoundError(f"path not found: {target}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify and summarize SemArb zstd tape segments.")
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args(argv)

    for target in args.paths:
        segments = collect_segments(target)
        starts_at_zero = bool(
            target.is_dir() and segments and segments[0].name == "seg_00000000.zst"
        )
        expected_seq: int | None = 0 if starts_at_zero else None
        total = 0
        tags: Counter[str] = Counter()
        origins: Counter[str] = Counter()
        for idx, seg in enumerate(segments):
            is_last = idx == len(segments) - 1
            n, last_seq, seg_tags, seg_origins = scan_segment(
                seg, expected_seq, allow_live_tail=is_last
            )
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
