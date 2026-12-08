#!/usr/bin/env python3
"""Clean-room reader and verifier for semtape segment files (layout 2).

Usage: tape_segment_read.py PATH [PATH ...]

A PATH that is a file is read as one segment. A PATH that is a directory is read as a tape: its
segments are the files named as segments are named (twenty digits, a period, `tape`), in the order
of the record each is named for, and each must continue from the last mark of the one before it, by
number and by digest, from record 0. It exits 1 where any segment has a fault or the chain breaks.
Written from the layout stated at the head of rust/tape/src/segment.rs, apart from the Rust reader,
so that the two are two routes to the same tape.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import hashlib
import io
from pathlib import Path
import struct
import sys
from typing import BinaryIO

SEGMENT_MAGIC = b"semtape\n"
SEGMENT_LAYOUT = 2
MAX_HEADER_LENGTH = 1 << 24
MAX_ITEM_LENGTH = 1 << 28
MAX_ZSTD_WINDOW_LOG = 27
MAX_ZSTD_WINDOW_SIZE = 1 << MAX_ZSTD_WINDOW_LOG
ZSTD_MAGIC = b"\x28\xb5\x2f\xfd"
ZERO_DIGEST = bytes(32)
MASK64 = (1 << 64) - 1
READ_CHUNK_SIZE = 65536

RECORD_KIND_NAMES: dict[int, str] = {
    1: "began",
    2: "stopped",
    3: "opened",
    4: "received",
    5: "sent",
    6: "ended",
    7: "stated",
}


class SegmentFault(Exception):
    """Raised when a segment violates the tape segment format."""


@dataclass
class SegmentReport:
    path: str
    status: str  # "closed", "open", "unwritten", "fault"
    first_record: int | None = None
    # The digest of the cut the segment continues from, as its header states it, once a mark has
    # matched.
    first_digest: bytes | None = None
    header_next_unsealed: int | None = None
    record_counts: dict[int, int] = field(
        default_factory=lambda: {tag: 0 for tag in range(1, 8)}
    )
    marks: int = 0
    last_mark_next: int | None = None
    last_mark_digest: bytes | None = None
    uncommitted_records: int = 0
    uncommitted_trailing_bytes: int = 0
    fault: str | None = None


def unzigzag(z: int) -> int:
    """Undo 64-bit zigzag encoding: (z >> 1) xor (0 - (z and 1)) mod 2^64."""
    return ((z >> 1) ^ (-(z & 1) & MASK64)) & MASK64


def decode_varint_prefix(
    buf: bytes | bytearray | memoryview, pos: int, end: int
) -> tuple[str, int | str, int]:
    """Decode a canonical unsigned LEB128 varint (< 2^64) from buf[pos:end].

    Returns:
      ("ok", value, new_pos)
      ("incomplete", "", pos)
      ("fault", reason, pos)
    """
    value = 0
    cur = pos
    for i in range(10):
        if cur >= end:
            return ("incomplete", "", pos)
        b = buf[cur]
        cur += 1
        if i == 9:
            if b != 0x01:
                return (
                    "fault",
                    f"invalid 10th varint byte 0x{b:02x} (must be 0x01 with no 11th byte)",
                    pos,
                )
            value |= 1 << 63
            return ("ok", value, cur)
        if (b & 0x80) == 0:
            if i > 0 and b == 0x00:
                return ("fault", "non-canonical varint ending in 0x00", pos)
            value |= b << (7 * i)
            return ("ok", value, cur)
        value |= (b & 0x7F) << (7 * i)
    return ("fault", "varint exceeded 10 bytes", pos)


class _Cursor:
    """Bounds-checked cursor over a complete header or item slice."""

    __slots__ = ("buf", "pos", "end")

    def __init__(self, buf: bytes | bytearray | memoryview) -> None:
        self.buf = buf
        self.pos = 0
        self.end = len(buf)

    @property
    def remaining(self) -> int:
        return self.end - self.pos

    def read_byte(self, label: str) -> int:
        if self.pos >= self.end:
            raise SegmentFault(f"unexpected end of bytes while reading {label}")
        b = self.buf[self.pos]
        self.pos += 1
        return b

    def read_bytes(self, n: int, label: str) -> bytes:
        if n > self.end - self.pos:
            raise SegmentFault(
                f"unexpected end of bytes while reading {label} (need {n}, have {self.end - self.pos})"
            )
        out = bytes(self.buf[self.pos : self.pos + n])
        self.pos += n
        return out

    def read_digest(self, label: str) -> bytes:
        return self.read_bytes(32, label)

    def read_varint(self, label: str) -> int:
        state, val, new_pos = decode_varint_prefix(self.buf, self.pos, self.end)
        if state == "ok":
            self.pos = new_pos
            assert isinstance(val, int)
            return val
        if state == "incomplete":
            raise SegmentFault(f"unexpected end of bytes while reading varint {label}")
        raise SegmentFault(f"malformed varint {label}: {val}")

    def read_string(self, label: str) -> str:
        length = self.read_varint(f"{label} length")
        if length > self.end - self.pos:
            raise SegmentFault(
                f"string {label} length {length} exceeds remaining {self.end - self.pos} byte(s)"
            )
        raw = bytes(self.buf[self.pos : self.pos + length])
        self.pos += length
        try:
            return raw.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            raise SegmentFault(f"invalid UTF-8 in string {label}: {exc}") from exc

    def expect_end(self, context: str) -> None:
        if self.pos != self.end:
            raise SegmentFault(
                f"trailing {self.end - self.pos} byte(s) at end of {context}"
            )


def _parse_run(cur: _Cursor) -> None:
    # run := process (varint), monotonic-clock, host, boot (strings), binary (digest)
    cur.read_varint("run.process")
    cur.read_string("run.monotonic-clock")
    cur.read_string("run.host")
    cur.read_string("run.boot")
    cur.read_digest("run.binary")


def _parse_stream(cur: _Cursor) -> int:
    # stream := the run's name (varint), origin, channel, transport, endpoint (strings)
    run_name = cur.read_varint("stream.run")
    cur.read_string("stream.origin")
    cur.read_string("stream.channel")
    cur.read_string("stream.transport")
    cur.read_string("stream.endpoint")
    return run_name


def _parse_frame(cur: _Cursor) -> None:
    # kind (byte), then the frame's bytes: the rest of the item, which may be none.
    # Note: the specification does not enumerate valid values for frame.kind, so any byte is accepted.
    cur.read_byte("frame.kind")
    cur.pos = cur.end


def _parse_header(header_bytes: bytes) -> tuple[int, bytes]:
    cur = _Cursor(header_bytes)
    next_rec = cur.read_varint("header.next")
    digest = cur.read_digest("header.digest")
    if next_rec == 0 and digest != ZERO_DIGEST:
        raise SegmentFault("header next is 0 but digest is not 32 zero bytes")

    n_runs = cur.read_varint("header.runs count")
    if n_runs > cur.remaining:
        raise SegmentFault(
            f"header runs count {n_runs} exceeds remaining {cur.remaining} header byte(s)"
        )
    live_runs: set[int] = set()
    prev_run: int | None = None
    for idx in range(n_runs):
        run_name = cur.read_varint(f"header.runs[{idx}].name")
        if run_name >= next_rec:
            raise SegmentFault(
                f"header run name {run_name} is not below header next {next_rec}"
            )
        if prev_run is not None and run_name <= prev_run:
            raise SegmentFault(
                f"header runs not strictly ascending ({run_name} after {prev_run})"
            )
        prev_run = run_name
        _parse_run(cur)
        live_runs.add(run_name)

    n_streams = cur.read_varint("header.streams count")
    if n_streams > cur.remaining:
        raise SegmentFault(
            f"header streams count {n_streams} exceeds remaining {cur.remaining} header byte(s)"
        )
    prev_stream: int | None = None
    for idx in range(n_streams):
        stream_name = cur.read_varint(f"header.streams[{idx}].name")
        if stream_name >= next_rec:
            raise SegmentFault(
                f"header stream name {stream_name} is not below header next {next_rec}"
            )
        if prev_stream is not None and stream_name <= prev_stream:
            raise SegmentFault(
                f"header streams not strictly ascending ({stream_name} after {prev_stream})"
            )
        prev_stream = stream_name
        stream_run = _parse_stream(cur)
        if stream_run not in live_runs:
            raise SegmentFault(
                f"header stream {stream_name} references run {stream_run} not in header runs"
            )

    cur.expect_end("header")
    return next_rec, digest


class _SingleFrameZstdDecoder:
    """Incremental single-frame zstd decoder enforcing window <= 2^27 and no dictionary."""

    def __init__(self) -> None:
        self._error_types: tuple[type[BaseException], ...]
        try:
            import zstandard as zstd  # type: ignore[import-not-found]
        except ImportError:
            try:
                from compression import zstd as std_zstd  # type: ignore[import-not-found]
            except ImportError as exc:
                raise RuntimeError(
                    "No zstd library available: install 'zstandard' (e.g. run with .venv/bin/python) "
                    "or use Python 3.14+ with compression.zstd"
                ) from exc
            self._impl = std_zstd.ZstdDecompressor(
                options={std_zstd.DecompressionParameter.window_log_max: MAX_ZSTD_WINDOW_LOG}
            )
            self._error_types = (std_zstd.ZstdError,)
        else:
            self._impl = zstd.ZstdDecompressor(
                max_window_size=MAX_ZSTD_WINDOW_SIZE
            ).decompressobj()
            self._error_types = (zstd.ZstdError,)

    def decompress(self, chunk: bytes) -> bytes:
        try:
            return self._impl.decompress(chunk)
        except self._error_types as exc:
            raise SegmentFault(f"zstd decompression error: {exc}") from exc

    @property
    def eof(self) -> bool:
        return bool(self._impl.eof)

    @property
    def unused_data(self) -> bytes:
        return self._impl.unused_data


def _read_exact_up_to(fh: BinaryIO, n: int) -> bytes:
    chunks: list[bytes] = []
    remaining = n
    while remaining > 0:
        part = fh.read(remaining)
        if not part:
            break
        chunks.append(part)
        remaining -= len(part)
    return b"".join(chunks)


def read_segment_stream(fh: BinaryIO, path_label: str = "<stream>") -> SegmentReport:
    """Read and verify a single tape segment from a binary stream."""
    report = SegmentReport(path=path_label, status="unwritten")

    # 1. Fixed prefix: magic (8) + layout (4) + header-length (4) = 16 bytes
    prefix = _read_exact_up_to(fh, 16)
    if len(prefix) == 0:
        report.status = "unwritten"
        return report

    magic_len = min(len(prefix), len(SEGMENT_MAGIC))
    if prefix[:magic_len] != SEGMENT_MAGIC[:magic_len]:
        report.status = "fault"
        report.fault = f"invalid magic {prefix[:magic_len]!r} (expected {SEGMENT_MAGIC!r})"
        return report
    if len(prefix) < 12:
        report.status = "unwritten"
        return report

    layout = struct.unpack_from("<I", prefix, 8)[0]
    if layout != SEGMENT_LAYOUT:
        report.status = "fault"
        report.fault = f"unsupported layout {layout} (expected {SEGMENT_LAYOUT})"
        return report
    if len(prefix) < 16:
        report.status = "unwritten"
        return report

    header_length = struct.unpack_from("<I", prefix, 12)[0]
    if header_length > MAX_HEADER_LENGTH:
        report.status = "fault"
        report.fault = (
            f"header-length {header_length} exceeds maximum {MAX_HEADER_LENGTH}"
        )
        return report

    # 2. Header bytes
    header_bytes = _read_exact_up_to(fh, header_length)
    if len(header_bytes) < header_length:
        report.status = "unwritten"
        return report

    try:
        header_next, header_digest = _parse_header(header_bytes)
    except SegmentFault as exc:
        report.status = "fault"
        report.fault = f"header fault: {exc}"
        return report

    report.header_next_unsealed = header_next

    # H = SHA-256 of everything before the body (magic through header)
    header_sha256 = hashlib.sha256(prefix + header_bytes).digest()

    # 3. Body: one zstd frame starting with 0x28 0xB5 0x2F 0xFD
    first_chunk = fh.read(READ_CHUNK_SIZE)
    if not first_chunk:
        # Header complete, 0 bytes of body written yet.
        report.status = "open"
        return report

    # Ensure we have up to 4 bytes before verifying the zstd frame magic
    if len(first_chunk) < 4:
        first_chunk += _read_exact_up_to(fh, 4 - len(first_chunk))
        if first_chunk != ZSTD_MAGIC[: len(first_chunk)]:
            report.status = "fault"
            report.fault = (
                f"body does not begin with zstd frame magic {ZSTD_MAGIC.hex()} "
                f"(got {first_chunk.hex()})"
            )
            return report
        if len(first_chunk) < 4:
            report.status = "open"
            return report
    elif first_chunk[:4] != ZSTD_MAGIC:
        report.status = "fault"
        report.fault = (
            f"body does not begin with zstd frame magic {ZSTD_MAGIC.hex()} "
            f"(got {first_chunk[:4].hex()})"
        )
        return report

    decoder = _SingleFrameZstdDecoder()

    # Running verification state across the body
    running_next = header_next
    running_digest = header_digest
    prev_wall = 0
    prev_monotonic = 0
    pending_counts = {tag: 0 for tag in range(1, 8)}
    pending_records = 0

    buf = bytearray()

    def process_item(item_view: memoryview) -> None:
        nonlocal running_next, running_digest, prev_wall, prev_monotonic, pending_records
        cur = _Cursor(item_view)
        tag = cur.read_byte("item.tag")

        if tag == 0:
            # mark := 0 next written-wall written-monotonic digest seal
            mark_next = cur.read_varint("mark.next")
            cur.read_varint("mark.written-wall")
            cur.read_varint("mark.written-monotonic")
            mark_digest = cur.read_digest("mark.digest")
            m_end = cur.pos
            mark_seal = cur.read_digest("mark.seal")
            cur.expect_end("mark")

            if mark_next != running_next:
                raise SegmentFault(
                    f"mark next mismatch: mark has {mark_next}, expected {running_next}"
                )
            if mark_digest != running_digest:
                raise SegmentFault(
                    f"mark digest mismatch at next={mark_next}: "
                    f"mark has {mark_digest.hex()}, expected {running_digest.hex()}"
                )
            h_seal = hashlib.sha256()
            h_seal.update(header_sha256)
            with item_view[:m_end] as m_view:
                h_seal.update(m_view)
            expected_seal = h_seal.digest()
            if mark_seal != expected_seal:
                raise SegmentFault(
                    f"mark seal mismatch at next={mark_next}: "
                    f"mark has {mark_seal.hex()}, expected {expected_seal.hex()}"
                )

            # Mark matched: commit header (on first mark), pending records, and this mark
            if report.first_record is None:
                report.first_record = header_next
                report.first_digest = header_digest
            for k in range(1, 8):
                report.record_counts[k] += pending_counts[k]
                pending_counts[k] = 0
            pending_records = 0
            report.marks += 1
            report.last_mark_next = mark_next
            report.last_mark_digest = mark_digest
            return

        if 1 <= tag <= 7:
            if running_next > MASK64:
                raise SegmentFault("record number exceeds u64 range")
            z_wall = cur.read_varint("record.wall")
            z_mono = cur.read_varint("record.monotonic")
            fields_start = cur.pos

            a = unzigzag(z_wall)
            b = unzigzag(z_mono)
            wall = (prev_wall + a) & MASK64
            monotonic = (prev_monotonic + a + b) & MASK64

            if tag == 1:
                _parse_run(cur)
                cur.expect_end("began record")
            elif tag == 2:
                cur.read_varint("stopped.stopped_run")
                cur.read_varint("stopped.reporter_run")
                cur.expect_end("stopped record")
            elif tag == 3:
                _parse_stream(cur)
                cur.expect_end("opened record")
            elif tag == 4:
                cur.read_varint("received.stream")
                _parse_frame(cur)
            elif tag == 5:
                cur.read_varint("sent.stream")
                _parse_frame(cur)
            elif tag == 6:
                cur.read_varint("ended.stream")
                reason = cur.read_byte("ended.reason")
                if reason in (0, 1):
                    pass
                elif reason == 2:
                    cur.read_string("ended.error")
                else:
                    raise SegmentFault(f"invalid ended discriminant {reason}")
                cur.expect_end("ended record")
            elif tag == 7:
                cur.read_varint("stated.run")
                cur.read_string("stated.channel")
                cur.pos = cur.end

            # Advance cut digest: D(n+1) = SHA-256(D(n) || tag || wall_u64 || monotonic_u64 || fields)
            h_cut = hashlib.sha256()
            h_cut.update(running_digest)
            h_cut.update(struct.pack("<BQQ", tag, wall, monotonic))
            with item_view[fields_start:] as fields_view:
                h_cut.update(fields_view)
            running_digest = h_cut.digest()

            prev_wall = wall
            prev_monotonic = monotonic
            running_next += 1
            pending_counts[tag] += 1
            pending_records += 1
            return

        raise SegmentFault(f"invalid item tag {tag}")

    def drain_items() -> None:
        offset = 0
        total_len = len(buf)
        with memoryview(buf) as mv:
            while offset < total_len:
                state, item_len, payload_start = decode_varint_prefix(
                    mv, offset, total_len
                )
                if state == "fault":
                    raise SegmentFault(f"malformed item length varint: {item_len}")
                if state == "incomplete":
                    break
                assert isinstance(item_len, int)
                if item_len < 1 or item_len > MAX_ITEM_LENGTH:
                    raise SegmentFault(
                        f"item length {item_len} out of range 1..{MAX_ITEM_LENGTH}"
                    )
                if payload_start < total_len:
                    first_tag = mv[payload_start]
                    if first_tag > 7:
                        raise SegmentFault(f"invalid item tag {first_tag}")
                item_end = payload_start + item_len
                if item_end > total_len:
                    break
                with mv[payload_start:item_end] as item_view:
                    process_item(item_view)
                offset = item_end
        if offset > 0:
            del buf[:offset]

    chunk: bytes | None = first_chunk
    try:
        while chunk:
            decompressed = decoder.decompress(chunk)
            if decompressed:
                buf.extend(decompressed)
                drain_items()

            if decoder.eof:
                if len(buf) > 0:
                    raise SegmentFault(
                        f"truncated item at end of zstd frame ({len(buf)} leftover byte(s))"
                    )
                if report.marks == 0:
                    raise SegmentFault("zstd frame ended with no mark")
                if pending_records > 0:
                    raise SegmentFault(
                        f"zstd frame ended with {pending_records} record(s) after last mark"
                    )
                if decoder.unused_data:
                    raise SegmentFault(
                        f"trailing {len(decoder.unused_data)} byte(s) after end of zstd frame"
                    )
                if fh.read(1):
                    raise SegmentFault("trailing bytes after end of zstd frame")
                report.status = "closed"
                return report

            chunk = fh.read(READ_CHUNK_SIZE)
    except SegmentFault as exc:
        report.status = "fault"
        report.fault = str(exc)
        report.uncommitted_records = pending_records
        report.uncommitted_trailing_bytes = len(buf)
        return report

    # File ended before zstd frame completed: open segment.
    report.status = "open"
    report.uncommitted_records = pending_records
    report.uncommitted_trailing_bytes = len(buf)
    return report


def read_segment_bytes(data: bytes, path_label: str = "<memory>") -> SegmentReport:
    return read_segment_stream(io.BytesIO(data), path_label=path_label)


def read_segment_file(path: Path) -> SegmentReport:
    with path.open("rb") as fh:
        return read_segment_stream(fh, path_label=str(path))


def format_report(report: SegmentReport) -> str:
    if report.status == "closed":
        status_str = "ended after a mark"
    elif report.status == "open":
        if report.marks == 0:
            status_str = "bytes ran out (open; no mark matched, header unsealed)"
        else:
            status_str = "bytes ran out (open)"
    elif report.status == "unwritten":
        status_str = "bytes ran out before header end (unwritten)"
    else:
        status_str = f"FAULT: {report.fault}"

    if report.first_record is not None:
        first_record_str = str(report.first_record)
    elif report.header_next_unsealed is not None:
        first_record_str = f"none (unsealed header next={report.header_next_unsealed})"
    else:
        first_record_str = "none"

    total_records = sum(report.record_counts.values())
    counts_parts = [f"total={total_records}"] + [
        f"{RECORD_KIND_NAMES[tag]}={report.record_counts[tag]}" for tag in range(1, 8)
    ]

    if report.last_mark_next is not None and report.last_mark_digest is not None:
        last_mark_str = (
            f"next={report.last_mark_next} digest={report.last_mark_digest.hex()}"
        )
    else:
        last_mark_str = "none"

    lines = [
        report.path,
        f"  ending: {status_str}",
        f"  first_record: {first_record_str}",
        f"  records: {' '.join(counts_parts)}",
        f"  marks: {report.marks}",
        f"  last_mark: {last_mark_str}",
    ]
    if report.status == "open" and (
        report.uncommitted_records > 0 or report.uncommitted_trailing_bytes > 0
    ):
        lines.append(
            f"  uncommitted_after_last_mark: records={report.uncommitted_records} "
            f"trailing_bytes={report.uncommitted_trailing_bytes}"
        )
    return "\n".join(lines)


def _segment_number(name: str) -> int | None:
    """The record a segment's file is named for: twenty decimal digits, a period, and `tape`.

    None for a name that is not a segment's: a file not named as a segment is named is not one.
    """
    stem, _, extension = name.partition(".")
    if extension != "tape" or len(stem) != 20 or any(c not in "0123456789" for c in stem):
        return None
    return int(stem)


def _tape_segments(directory: Path) -> list[tuple[int, Path]]:
    """The segments of a tape's directory, in the order of the record each is named for."""
    found = []
    for entry in directory.iterdir():
        number = _segment_number(entry.name)
        if number is not None and entry.is_file():
            found.append((number, entry))
    return sorted(found)


def _chain_fault(previous: SegmentReport | None, number: int, report: SegmentReport) -> str | None:
    """Why a segment does not continue the tape where the segment before it stopped, if it does not.

    A segment continues from the last mark of the one before it, by number and by digest: a writer
    that stopped without closing is continued from its last mark.
    """
    if report.first_record is None:
        return None
    if report.first_record != number:
        return f"named for record {number}, and its header continues from record {report.first_record}"
    if previous is None:
        if number != 0:
            return f"the tape's first segment begins at record {number}"
        return None
    if (previous.last_mark_next, previous.last_mark_digest) != (report.first_record, report.first_digest):
        return f"does not continue from the segment before it, which stopped at record {previous.last_mark_next}"
    return None


def _read_reported(path: Path) -> SegmentReport | None:
    try:
        report = read_segment_file(path)
    except OSError as exc:
        print(f"{path}\n  ending: FAULT: I/O error: {exc}", file=sys.stderr)
        return None
    print(format_report(report))
    return report


def _check_tape(directory: Path) -> bool:
    """Read every segment of a tape's directory and check that each continues the one before it.

    True where every segment reads without a fault and the chain holds.
    """
    segments = _tape_segments(directory)
    held = True
    previous: SegmentReport | None = None
    for index, (number, path) in enumerate(segments):
        report = _read_reported(path)
        if report is None:
            return False
        if report.status == "fault":
            held = False
        fault = _chain_fault(previous, number, report)
        if report.first_record is None and index + 1 < len(segments):
            fault = "it gives no record, and a later segment follows it"
        if fault is not None:
            print(f"  chain: FAULT: {fault}")
            held = False
        if report.first_record is not None:
            previous = report
    if held:
        through = previous.last_mark_next if previous is not None else 0
        print(f"{directory}: {len(segments)} segments; the chain holds through record {through}")
    else:
        print(f"{directory}: {len(segments)} segments; the chain does not hold")
    return held


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Read and verify semtape segment file(s), or a tape's directory as one chain."
    )
    parser.add_argument(
        "paths",
        nargs="+",
        help="Segment file(s), or the directory of a tape",
    )
    args = parser.parse_args(argv)

    had_fault = False
    for raw in args.paths:
        p = Path(raw)
        if p.is_dir():
            had_fault = not _check_tape(p) or had_fault
        elif p.is_file():
            report = _read_reported(p)
            had_fault = report is None or report.status == "fault" or had_fault
        else:
            print(f"error: no file or directory: {raw}", file=sys.stderr)
            had_fault = True

    return 1 if had_fault else 0


if __name__ == "__main__":
    raise SystemExit(main())
