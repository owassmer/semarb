"""The kinds of frame a channel of the record tape holds: how many of each, and one of each whole.

Usage: record_tape_shapes.py DIR CHANNEL [--show N] [--since-ns WALL_NS]

Read-only. Each frame of the channel whose name ends with CHANNEL is parsed as JSON. Its kind is
the path of keys from the top, for as long as the object has at most three keys and exactly one of
its values is an object, so a frame `{"requestId": ..., "rfqEvent": {"rfqCreated": {"rfq": {...}}}}`
is of kind `rfqEvent.rfqCreated.rfq`. For each kind: the count, the first and last receipt
instants, the keys of the object the path ends at, and the first frame whole, up to N characters
(default 2500).
"""

from __future__ import annotations

import io
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import zstandard


def kind_of(frame) -> tuple[str, object]:
    path = []
    value = frame
    while isinstance(value, dict) and len(value) <= 3 and len(path) < 4:
        inner = [key for key, held in value.items() if isinstance(held, dict)]
        if len(inner) != 1:
            break
        path.append(inner[0])
        value = value[inner[0]]
    if not path and isinstance(value, dict):
        path = ["{" + ",".join(sorted(value)) + "}"]
    return ".".join(path) or type(frame).__name__, value


def main() -> None:
    directory, channel = Path(sys.argv[1]), sys.argv[2]
    show = int(sys.argv[sys.argv.index("--show") + 1]) if "--show" in sys.argv else 2500
    since = int(sys.argv[sys.argv.index("--since-ns") + 1]) if "--since-ns" in sys.argv else 0
    kinds: dict[str, list] = {}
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
                wall, _, origin, name, text = record
                if origin == "desk" or wall < since or not name.endswith(channel) or not isinstance(text, str):
                    continue
                try:
                    frame = json.loads(text)
                except ValueError:
                    frame = text
                kind, inner = kind_of(frame)
                entry = kinds.setdefault(kind, [0, wall, wall, set(), text])
                entry[0] += 1
                entry[2] = wall
                if isinstance(inner, dict):
                    entry[3].update(inner)
    stamp = lambda ns: datetime.fromtimestamp(ns / 1e9, tz=timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
    print(f"{directory}, channel ending {channel!r}: {sum(e[0] for e in kinds.values())} frames of {len(kinds)} kinds")
    for kind, (count, first, last, keys, sample) in sorted(kinds.items(), key=lambda item: -item[1][0]):
        print(f"\n{kind}: {count} frames, {stamp(first)} to {stamp(last)} UTC")
        print(f"   keys: {sorted(keys)}")
        print(f"   first: {sample[:show]}")


if __name__ == "__main__":
    main()
