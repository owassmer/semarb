"""Print, for each segment of a record tape, the line `desk tape check` prints, from Python's own reading.

Usage: record_tape_digest.py PATH [OTHER]

PATH is one segment or a directory of them. For each, in name order: the process that wrote it,
its number of records and of availability markers, whether its zstd frame ended (closed) or its
bytes ran out inside the frame (open), and a SHA-256 over every record, in order, of
`wall_ns "\n" monotonic_ns "\n" origin "\n" channel "\n" byte_length "\n" bytes`. A segment is one
frame: bytes after the frame's end are a fault.

With OTHER, a file of another reader's lines of the same form, each segment's line is followed by
whether OTHER has the same line for it, and the last line counts the segments that agree.

Read-only. The segments are streamed; nothing is written.
"""

from __future__ import annotations

import base64
import hashlib
import json
import sys
from pathlib import Path

import zstandard


def line_of(path: Path) -> str:
    decoder = zstandard.ZstdDecompressor().decompressobj()
    digest = hashlib.sha256()
    pid = None
    records = markers = 0
    pending = b""
    with path.open("rb") as raw:
        while not decoder.eof:
            chunk = raw.read(1 << 20)
            if not chunk:
                break
            *lines, pending = (pending + decoder.decompress(chunk)).split(b"\n")
            for line in lines:
                entry = json.loads(line)
                if pid is None:
                    pid = entry["host_pid"]
                elif isinstance(entry, dict):
                    markers += 1
                else:
                    wall, monotonic, origin, channel, text = entry
                    frame = base64.b64decode(text["base64"]) if isinstance(text, dict) else text.encode("utf-8")
                    digest.update(f"{wall}\n{monotonic}\n{origin}\n{channel}\n{len(frame)}\n".encode("utf-8"))
                    digest.update(frame)
                    records += 1
            if decoder.eof and (decoder.unused_data or raw.read(1)):
                return "fault: bytes follow the frame's end"
    if decoder.eof and pending:
        raise SystemExit(f"{path}: a closed frame ends inside a line")
    if pid is None:
        return "no line yet  open"
    end = "closed" if decoder.eof else "open"
    return f"pid {pid}  records {records}  markers {markers}  {end}  sha256 {digest.hexdigest()}"


def main() -> None:
    path = Path(sys.argv[1])
    segments = sorted(path.glob("*.jsonl.zst")) if path.is_dir() else [path]
    other = None
    if len(sys.argv) > 2:
        other = {}
        for line in Path(sys.argv[2]).read_text(encoding="utf-8").splitlines():
            name, separator, rest = line.partition("  ")
            if separator and name.endswith(".jsonl.zst"):
                other[name] = rest
    same = 0
    for segment in segments:
        found = line_of(segment)
        if other is None:
            print(f"{segment.name}  {found}")
        elif other.get(segment.name) == found:
            same += 1
            print(f"{segment.name}  {found}  same")
        else:
            print(f"{segment.name}  {found}  DIFFERS: the other reader has {other.get(segment.name)!r}")
    if other is not None:
        print(f"{len(segments)} segments, {same} the same in both readers, {len(segments) - same} not")


if __name__ == "__main__":
    main()
