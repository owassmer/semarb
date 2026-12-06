"""Where the record tape under a directory is dark: the spans in which a channel received nothing.

Usage: record_tape_gaps.py DIR [--since-ns WALL_NS] [--held SECONDS] [--sampled SECONDS]

Read-only. For each channel held open, every span longer than --held seconds (default 15) between
two consecutive records, with its length on the wall clock and on the host's monotonic clock. The
two clocks agree while the host runs; a span much longer on the wall clock than on the monotonic
clock is one the host slept through. For the sampled book channel the spans are between the desk's
own `leg-books:closed` records, and --sampled (default 180) is the threshold. Each channel closes
with its span, its dark time, and the share of the span it covers. --since-ns leaves out records
received before that wall instant, so one run of the recorder is read on its own.
"""

from __future__ import annotations

import io
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import zstandard


def argument(name: str, default: float) -> float:
    return float(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def main() -> None:
    directory = Path(sys.argv[1])
    since = int(argument("--since-ns", 0))
    held, sampled = argument("--held", 15.0), argument("--sampled", 180.0)
    last: dict[str, tuple[int, int]] = {}
    first: dict[str, int] = {}
    count: dict[str, int] = {}
    gaps: dict[str, list[tuple[int, float, float]]] = {}
    for segment in sorted(directory.glob("records-*.jsonl.zst")):
        with open(segment, "rb") as handle:
            reader = io.TextIOWrapper(
                zstandard.ZstdDecompressor().stream_reader(handle, read_across_frames=True), encoding="utf-8",
            )
            lines = iter(reader)
            while True:
                try:
                    record = json.loads(next(lines))
                except StopIteration:
                    break
                except (json.JSONDecodeError, zstandard.ZstdError):
                    break  # the writer was mid-block: the tape is readable up to its last flush
                if isinstance(record, dict):
                    continue
                wall, monotonic, origin, channel, _ = record
                if wall < since:
                    continue
                if origin == "desk":
                    if not channel.endswith("leg-books:closed"):
                        continue
                    key, threshold = "desk/leg-books:closed (one a sample)", sampled
                elif channel.endswith("leg-books"):
                    continue
                else:
                    key, threshold = f"{origin}/{channel}", held
                count[key] = count.get(key, 0) + 1
                first.setdefault(key, wall)
                if key in last:
                    on_wall = (wall - last[key][0]) / 1e9
                    if on_wall > threshold:
                        gaps.setdefault(key, []).append((last[key][0], on_wall, (monotonic - last[key][1]) / 1e9))
                last[key] = (wall, monotonic)
    stamp = lambda ns: datetime.fromtimestamp(ns / 1e9, tz=timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
    for key in sorted(count):
        span = (last[key][0] - first[key]) / 1e9
        dark = sum(on_wall for _, on_wall, _ in gaps.get(key, []))
        asleep = sum(on_wall - on_monotonic for _, on_wall, on_monotonic in gaps.get(key, []))
        print(
            f"{key}: {count[key]} records, {stamp(first[key])} to {stamp(last[key][0])} UTC, "
            f"{span / 3600:.2f} h; {len(gaps.get(key, []))} dark spans, {dark / 60:.1f} min in all, "
            f"{asleep / 60:.1f} min of it with the host's monotonic clock stopped; covered {100 * (1 - dark / span) if span else 0:.1f}%"
        )
        for began, on_wall, on_monotonic in gaps.get(key, []):
            print(f"   from {stamp(began)}: {on_wall:8.1f} s on the wall clock, {on_monotonic:8.1f} s on the monotonic clock")


if __name__ == "__main__":
    main()
