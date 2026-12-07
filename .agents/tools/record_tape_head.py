"""Cut the head of a record-tape segment into a small segment, closed or left open.

Usage: record_tape_head.py SEGMENT OUT LINES [open]

Reads the first LINES lines of SEGMENT (the header is line 1) and writes them to OUT as one zstd
frame with the recorder's own parameters. With `open`, half of the next line follows and the frame
is flushed but not ended, as a segment is while its writer is mid-block.

It prints what a reader of OUT must find: the number of records and availability markers, the
records per origin and channel, and a SHA-256 over every record, in order, of
`wall_ns "\n" monotonic_ns "\n" origin "\n" channel "\n" byte_length "\n" bytes`.
"""

from __future__ import annotations

import base64
import hashlib
import io
import json
import sys
from pathlib import Path

import zstandard


def main() -> None:
    source, out, count = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3])
    left_open = len(sys.argv) > 4 and sys.argv[4] == "open"
    lines: list[bytes] = []
    with source.open("rb") as raw:
        reader = io.BufferedReader(zstandard.ZstdDecompressor().stream_reader(raw), 1 << 20)
        while len(lines) < count + 1:
            line = reader.readline()
            if not line.endswith(b"\n"):
                raise SystemExit(f"{source} has only {len(lines)} whole lines")
            lines.append(line)
    kept, following = lines[:count], lines[count]

    parameters = zstandard.ZstdCompressionParameters.from_level(3, window_log=25, enable_ldm=True, write_checksum=True)
    with out.open("wb") as file:
        writer = zstandard.ZstdCompressor(compression_params=parameters).stream_writer(file, closefd=False)
        writer.write(b"".join(kept))
        if left_open:
            writer.write(following[: len(following) // 2])
            writer.flush(zstandard.FLUSH_BLOCK)
        else:
            writer.flush(zstandard.FLUSH_FRAME)
        file.flush()

    digest = hashlib.sha256()
    records = markers = 0
    by_channel: dict[str, int] = {}
    for line in kept[1:]:
        entry = json.loads(line)
        if isinstance(entry, dict):
            markers += 1
            continue
        wall, monotonic, origin, channel, text = entry
        frame = base64.b64decode(text["base64"]) if isinstance(text, dict) else text.encode("utf-8")
        digest.update(f"{wall}\n{monotonic}\n{origin}\n{channel}\n{len(frame)}\n".encode("utf-8"))
        digest.update(frame)
        records += 1
        key = f"{origin}/{channel}"
        by_channel[key] = by_channel.get(key, 0) + 1
    print(f"{out}: {out.stat().st_size} bytes, {'open' if left_open else 'closed'}")
    print(f"header: {kept[0].decode('utf-8').strip()}")
    print(f"records {records}, markers {markers}, partial line bytes {len(following) // 2 if left_open else 0}")
    for key in sorted(by_channel):
        print(f"  {by_channel[key]:6d}  {key}")
    print(f"sha256 {digest.hexdigest()}")


if __name__ == "__main__":
    main()
