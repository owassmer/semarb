"""Write a segment whose lines lie in several zstd frames as one frame, its lines unchanged.

Usage: record_tape_reframe.py SEGMENT OUT

A record-tape segment is one zstd frame of JSON lines. A segment whose writer ended a frame at
every flush holds the same lines in several frames. This reads every frame of SEGMENT in order
and writes their bytes to OUT as one frame, with the recorder's parameters at level 3.

It prints the number of frames read, then the length and SHA-256 of the decompressed bytes it
read and of OUT decompressed again. It exits 1 unless the two are equal. Every byte of SEGMENT must
belong to a whole frame: bytes after the last frame's end that do not complete a frame (a frame
cut short, or bytes that are no frame) are a fault. On any fault OUT is removed, so a file at OUT
always holds every line of SEGMENT. SEGMENT is not changed.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import zstandard


class Fault(Exception):
    """SEGMENT's bytes are not whole frames; the message says where."""


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    source, out = Path(sys.argv[1]), Path(sys.argv[2])
    if out.exists():
        raise SystemExit(f"{out} exists")
    done = False
    try:
        reframe(source, out)
        done = True
    except (Fault, zstandard.ZstdError) as exc:
        raise SystemExit(f"{source}: {exc}; nothing written") from None
    finally:
        if not done:
            out.unlink(missing_ok=True)


def reframe(source: Path, out: Path) -> None:
    parameters = zstandard.ZstdCompressionParameters.from_level(3, window_log=25, enable_ldm=True, write_checksum=True)
    read = hashlib.sha256()
    length = frames = 0
    with source.open("rb") as raw, out.open("wb") as file:
        writer = zstandard.ZstdCompressor(compression_params=parameters).stream_writer(file, closefd=False)
        decoder = zstandard.ZstdDecompressor().decompressobj()
        fed = 0  # bytes given to the frame being read, which has not ended yet
        while True:
            chunk = raw.read(1 << 20)
            if not chunk:
                break
            while chunk:
                fed += len(chunk)
                data = decoder.decompress(chunk)
                read.update(data)
                length += len(data)
                writer.write(data)
                chunk = b""
                if decoder.eof:
                    frames += 1
                    chunk = decoder.unused_data
                    decoder = zstandard.ZstdDecompressor().decompressobj()
                    fed = 0
        if frames == 0:
            raise Fault("no frame ended")
        if fed:
            raise Fault(f"{fed} bytes after frame {frames} do not complete a frame")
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
        raise Fault("the lines written differ from the lines read")


if __name__ == "__main__":
    main()
