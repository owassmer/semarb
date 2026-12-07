"""Store files compressed in place, or restore them, without loss.

Usage: zstd_pack.py pack FILE [FILE ...]
       zstd_pack.py unpack FILE.zst [FILE.zst ...]

pack writes FILE.zst (zstd level 9, a 128 MB window), reads it back, and removes FILE only when
the bytes read back have the length and SHA-256 of the bytes read from FILE. unpack does the
reverse and keeps FILE.zst. Both stop, removing what they were writing, if the volume's free
space falls below 1.2 GB while they write, and neither overwrites a file that exists.

It prints each file's size before and after and the SHA-256 of its uncompressed bytes. A GB is
10^9 bytes (disk_read.py).
"""

from __future__ import annotations

import hashlib
import shutil
import sys
from pathlib import Path

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_read import GB, gb  # noqa: E402

FLOOR = 12 * GB // 10
CHUNK = 8 << 20


def copy(source, sink, out: Path) -> tuple[int, str]:
    """Copy a stream to a sink, and return the length and SHA-256 of what was read."""
    digest = hashlib.sha256()
    length = 0
    while True:
        data = source.read(CHUNK)
        if not data:
            return length, digest.hexdigest()
        digest.update(data)
        length += len(data)
        if sink is not None:
            sink.write(data)
            if shutil.disk_usage(out.parent).free < FLOOR:
                raise OSError(f"free space fell below {gb(FLOOR, 1)}")


def pack(path: Path) -> None:
    out = path.with_name(path.name + ".zst")
    if out.exists():
        raise SystemExit(f"{out} exists")
    parameters = zstandard.ZstdCompressionParameters.from_level(9, window_log=27, enable_ldm=True, write_checksum=True)
    try:
        with path.open("rb") as raw, out.open("wb") as file:
            writer = zstandard.ZstdCompressor(compression_params=parameters).stream_writer(file, closefd=False)
            read = copy(raw, writer, out)
            writer.flush(zstandard.FLUSH_FRAME)
        with out.open("rb") as raw:
            back = copy(zstandard.ZstdDecompressor(max_window_size=1 << 27).stream_reader(raw), None, out)
    except BaseException:
        out.unlink(missing_ok=True)
        raise
    if back != read:
        out.unlink()
        raise SystemExit(f"{path}: read back {back}, wrote {read}")
    before = path.stat().st_size
    path.unlink()
    print(f"{path}: {before} bytes -> {out.stat().st_size} bytes ({before / out.stat().st_size:.2f}x), sha256 {read[1]}")


def unpack(path: Path) -> None:
    if path.suffix != ".zst":
        raise SystemExit(f"{path} is not a .zst file")
    out = path.with_suffix("")
    if out.exists():
        raise SystemExit(f"{out} exists")
    try:
        with path.open("rb") as raw, out.open("wb") as file:
            read = copy(zstandard.ZstdDecompressor(max_window_size=1 << 27).stream_reader(raw), file, out)
    except BaseException:
        out.unlink(missing_ok=True)
        raise
    print(f"{path}: {path.stat().st_size} bytes -> {out}, {read[0]} bytes, sha256 {read[1]}")


def main() -> None:
    if len(sys.argv) < 3 or sys.argv[1] not in ("pack", "unpack"):
        raise SystemExit(__doc__)
    act = {"pack": pack, "unpack": unpack}[sys.argv[1]]
    for name in sys.argv[2:]:
        act(Path(name))
        print(f"  free now: {gb(shutil.disk_usage(Path(name).parent).free)}", flush=True)


if __name__ == "__main__":
    main()
