"""Read the record tape under a directory: how many records each channel holds, over what span, and one of each.

Usage: record_tape_read.py DIR [--show N] [--desk N] [--desk-kind TEXT] [--distinct CHANNEL KEY.PATH]

Read-only. Decompresses every segment (each is a zstd stream of JSON lines, as
semarb/live/record_tape.py writes them) and prints, for each origin and channel, the number of
records, their raw bytes, the first and last receipt instants, and the first N characters of the
first record (default 300). The last N records the desk wrote (connections, requests sent, closes,
disconnections; default 12) are printed, each up to 400 characters, with the count of each kind. With --distinct, each frame of the channel whose name ends with CHANNEL is parsed
as JSON and the distinct values at KEY.PATH are counted.
"""

from __future__ import annotations

import io
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import zstandard


def main() -> None:
    directory = Path(sys.argv[1])
    show = int(sys.argv[sys.argv.index("--show") + 1]) if "--show" in sys.argv else 300
    distinct_channel, distinct_path = (
        (sys.argv[sys.argv.index("--distinct") + 1], sys.argv[sys.argv.index("--distinct") + 2].split("."))
        if "--distinct" in sys.argv else (None, [])
    )
    distinct: dict[str, int] = {}
    stats: dict[str, list] = {}
    desk: list[tuple[int, str, str]] = []
    on_disk = 0
    for segment in sorted(directory.glob("records-*.jsonl.zst")):
        on_disk += segment.stat().st_size
        with open(segment, "rb") as handle:
            reader = io.TextIOWrapper(zstandard.ZstdDecompressor().stream_reader(handle, read_across_frames=True), encoding="utf-8")
            lines = iter(reader)
            while True:
                try:
                    record = json.loads(next(lines))
                except StopIteration:
                    break
                except (json.JSONDecodeError, zstandard.ZstdError):
                    break  # the writer is mid-block: the tape is readable up to its last flush
                if isinstance(record, dict):
                    continue
                wall, _, origin, channel, text = record
                size = len(text.encode("utf-8")) if isinstance(text, str) else len(text["base64"]) * 3 // 4
                if origin == "desk":
                    desk.append((wall, channel, text))
                    continue
                if distinct_channel and channel.endswith(distinct_channel) and isinstance(text, str):
                    value = json.loads(text)
                    for key in distinct_path:
                        value = value.get(key) if isinstance(value, dict) else None
                    distinct[str(value)] = distinct.get(str(value), 0) + 1
                entry = stats.setdefault(f"{origin}/{channel}", [0, 0, wall, wall, text])
                entry[0] += 1
                entry[1] += size
                entry[3] = wall
    stamp = lambda ns: datetime.fromtimestamp(ns / 1e9, tz=timezone.utc).strftime("%Y-%m-%d %H:%M:%S.%f")[:-3]
    print(f"{directory}: {on_disk / 1e6:.2f} MB on disk")
    for key, (count, size, first, last, sample) in sorted(stats.items()):
        seconds = max((last - first) / 1e9, 1e-9)
        print(f"{key}: {count} records, {size / 1e6:.2f} MB raw, {stamp(first)} to {stamp(last)} UTC, {count / seconds:.1f} a second")
        print(f"   first: {json.dumps(sample, ensure_ascii=False)[:show]}")
    last = int(sys.argv[sys.argv.index("--desk") + 1]) if "--desk" in sys.argv else 12
    kinds: dict[str, int] = {}
    for _, channel, _ in desk:
        kinds[channel] = kinds.get(channel, 0) + 1
    print(f"the desk wrote {len(desk)} records: {kinds}")
    if "--desk-kind" in sys.argv:
        wanted = sys.argv[sys.argv.index("--desk-kind") + 1]
        desk = [record for record in desk if wanted in record[1]]
    for wall, channel, text in desk[-last:] if last else ():
        print(f"desk {stamp(wall)} {channel}: {text[:400]}")
    if distinct_channel:
        ranked = sorted(distinct.items(), key=lambda item: -item[1])
        print(f"{len(distinct)} distinct values at {'.'.join(distinct_path)} in {distinct_channel}; the most frequent:")
        for value, count in ranked[:8]:
            print(f"   {count:8d}  {value}")


if __name__ == "__main__":
    main()
