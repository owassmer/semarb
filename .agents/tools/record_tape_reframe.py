"""Write a segment whose lines lie in several zstd frames as one frame, its lines unchanged.

Usage: record_tape_reframe.py SEGMENT OUT

A record-tape segment is one zstd frame of JSON lines. A segment whose writer ended a frame at
every flush holds the same lines in several frames. This reads every frame of SEGMENT in order
and writes their bytes to OUT as one frame, with the recorder's parameters at level 3.

It prints the number of frames read, then the length and SHA-256 of the decompressed bytes it
read and of OUT decompressed again. It exits 1 unless the two are equal. SEGMENT is not changed.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import zstandard


def main() -> None:
    source, out = Path(sys.argv[1]), Path(sys.argv[2])
    if out.exists():
        raise SystemExit(f"{out} exists")
    parameters = zstandard.ZstdCompressionParameters.from_level(3, window_log=25, enable_ldm=True, write_checksum=True)
    read = hashlib.sha256()
    length = frames = 0
    with source.open("rb") as raw, out.open("wb") as file:
        writer = zstandard.ZstdCompressor(compression_params=parameters).stream_writer(file, closefd=False)
        decoder = zstandard.ZstdDecompressor().decompressobj()
        while True:
            chunk = raw.read(1 << 20)
            if not chunk:
                break
            while chunk:
                data = decoder.decompress(chunk)
                read.update(data)
                length += len(data)
                writer.write(data)
                chunk = b""
                if decoder.eof:
                    frames += 1
                    chunk = decoder.unused_data
                    decoder = zstandard.ZstdDecompressor().decompressobj()
        if not decoder.eof and frames == 0:
            raise SystemExit(f"{source}: no frame ended")
        writer.flush(zstandard.FLUSH_FRAME)
        file.flush()

    written = hashlib.sha256()
    written_length = 0
    with out.open("rb") as raw:
        reader = zstandard.ZstdDecompressor().stream_reader(raw)
        while True:
            data = reader.read(1 << 20)
            if not data:
                break
            written.update(data)
            written_length += len(data)
    print(f"{source}: {frames} frames, {source.stat().st_size} bytes")
    print(f"read     {length} bytes  sha256 {read.hexdigest()}")
    print(f"written  {written_length} bytes  sha256 {written.hexdigest()}  ({out}, {out.stat().st_size} bytes, one frame)")
    if (length, read.digest()) != (written_length, written.digest()):
        raise SystemExit("the lines differ")


if __name__ == "__main__":
    main()
