"""Print, for each segment of a record tape, the line `desk tape check` prints, from Python's own reading.

Usage: record_tape_digest.py [--closed] PATH [OTHER]

PATH is one segment or a directory of them. In a directory the segments are the files named
`records-<digits>.jsonl.zst`, read in the order of the instant the digits give; anything else there
is no segment. A segment is one zstd frame of JSON lines, each ended by a newline. For each segment it prints

    NAME  pid P  records R  markers M  END  sha256 HEX  keeps K1,K2

END is `closed` when the frame ended and `open` when the bytes ran out inside it; an open segment is
read to its last whole line. The keys of the header's keep rules follow in ascending order of their
UTF-8 bytes, or `keeps -` for none. A segment that cannot be read prints `NAME  fault: WHY`, and the
program then exits 1. The start of a segment being written, before its first line, prints
`NAME  no line yet  open`. With --closed only closed segments and faults are printed: the lines two
readers compare.

What a segment must be. Its first line is the header, an object with exactly the keys `record_tape`
(1), `fields` (the five field names in order), `host_pid` (an unsigned 64-bit integer),
`wall_clock` and `monotonic_clock` (the two strings semarb/live/record_tape.py writes), and
optionally `keeps` (an object of strings). Every later line is a record, `[received_wall_ns,
received_monotonic_ns, origin, channel, frame]`, where the frame is a string (a text frame) or
`{"base64": TEXT}` (a binary frame), or an availability marker, an object with exactly
`available_wall_ns` and `available_monotonic_ns`. Every instant is an unsigned 64-bit integer
written as a JSON integer: "-0", a fraction or an exponent is a fault. Every string must have
UTF-8 (an escaped lone surrogate has none). Base64 is the standard alphabet with padding, and the
text must be the one encoding of its bytes. A key written twice in one object (keys compared after
their escapes are decoded, so "a" and "\\u0061" are one key) is a fault. Any line outside this,
bytes after the frame's end, or a closed frame ending inside a line or holding no line, is a fault
of the segment.

The digest: SHA-256 over the header, then every line after it in file order. Every length and
integer is 8 bytes little-endian unsigned (u64).
  header:  host_pid; the number of keep rules; for each rule in ascending order of its key's
           UTF-8 bytes, the key's length and bytes, then the rule's length and bytes
  record:  0x52; received_wall_ns; received_monotonic_ns; origin's length and UTF-8; channel's
           length and UTF-8; 0x54 for a text frame or 0x42 for a binary one; the frame's length
           and bytes (a text frame's UTF-8, a binary frame's decoded bytes)
  marker:  0x41; available_wall_ns; available_monotonic_ns

With OTHER, a file of another reader's lines of the same form, each closed segment's line is
followed by whether OTHER has the same line for it. A fault on either side, a segment open in either
reader's reading, and a segment OTHER has no line for (one closed after OTHER was written) are
outside the comparison and said so. The last line counts the segments compared and those that agree.

Read-only. The segments are streamed; nothing is written.
"""

from __future__ import annotations

import base64
import binascii
import hashlib
import json
import struct
import sys
from pathlib import Path

import zstandard

FIELDS = ["received_wall_ns", "received_monotonic_ns", "origin", "channel", "text"]
WALL_CLOCK = "unix nanoseconds, time.time_ns"
MONOTONIC_CLOCK = "nanoseconds of this host's monotonic clock, time.monotonic_ns"
HEADER_KEYS = {"record_tape", "fields", "host_pid", "wall_clock", "monotonic_clock"}
MARKER_KEYS = {"available_wall_ns", "available_monotonic_ns"}
ZSTD_MAGIC = b"\x28\xb5\x2f\xfd"
U64 = 1 << 64


def segment_timestamp(name: str) -> int | None:
    prefix, suffix = "records-", ".jsonl.zst"
    if not (name.startswith(prefix) and name.endswith(suffix)):
        return None
    digits = name[len(prefix) : -len(suffix)]
    return int(digits) if digits.isascii() and digits.isdigit() else None


class Fault(Exception):
    """The segment is not a record-tape segment; the message says where and why."""


class NotInteger:
    """A JSON number token that is not a non-negative integer: "-0", "-3", "1.5", "1e9"."""

    def __init__(self, token: str) -> None:
        self.token = token


def _constant(token: str):
    raise ValueError(f"{token} is not JSON")


def _object(number: int):
    """An object's pairs as a dict, refusing a key written twice."""
    def build(pairs: list) -> dict:
        out = {}
        for key, value in pairs:
            if key in out:
                raise Fault(f"line {number}: the key {key!r} is written twice in one object")
            out[key] = value
        return out
    return build


def parse(line: bytes, number: int):
    try:
        text = line.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise Fault(f"line {number} is not UTF-8: {exc}") from None
    try:
        return json.loads(
            text,
            parse_int=lambda token: NotInteger(token) if token.startswith("-") else int(token),
            parse_float=NotInteger,
            parse_constant=_constant,
            object_pairs_hook=_object(number),
        )
    except ValueError as exc:
        raise Fault(f"line {number} is not JSON: {exc}") from None


def u64(value, what: str, number: int) -> bytes:
    if type(value) is not int or not 0 <= value < U64:
        shown = value.token if isinstance(value, NotInteger) else repr(value)
        raise Fault(f"line {number}: {what} is {shown}, not an unsigned 64-bit integer")
    return struct.pack("<Q", value)


def utf8(value, what: str, number: int) -> bytes:
    if type(value) is not str:
        raise Fault(f"line {number}: {what} is not a string")
    try:
        return value.encode("utf-8")
    except UnicodeEncodeError:
        raise Fault(f"line {number}: {what} holds a lone surrogate, which has no UTF-8") from None


def sized(data: bytes) -> bytes:
    return struct.pack("<Q", len(data)) + data


def header_bytes(entry, number: int) -> tuple[int, list[str], bytes]:
    if type(entry) is not dict:
        raise Fault(f"line {number}: the header is not an object")
    keys = set(entry)
    if not HEADER_KEYS <= keys or keys - HEADER_KEYS - {"keeps"}:
        raise Fault(f"line {number}: the header's keys are {sorted(keys)}")
    if type(entry["record_tape"]) is not int or entry["record_tape"] != 1:
        raise Fault(f"line {number}: record_tape is {entry['record_tape']!r}, not 1")
    if entry["fields"] != FIELDS:
        raise Fault(f"line {number}: fields are {entry['fields']!r}")
    if entry["wall_clock"] != WALL_CLOCK or entry["monotonic_clock"] != MONOTONIC_CLOCK:
        raise Fault(f"line {number}: the clocks are {entry['wall_clock']!r} and {entry['monotonic_clock']!r}")
    pid = entry["host_pid"]
    data = u64(pid, "host_pid", number)
    keeps = entry.get("keeps", {})
    if type(keeps) is not dict:
        raise Fault(f"line {number}: keeps is not an object")
    rules = sorted(((utf8(key, "a keep key", number), utf8(rule, f"the keep rule of {key!r}", number))
                    for key, rule in keeps.items()), key=lambda pair: pair[0])
    data += struct.pack("<Q", len(rules))
    for key, rule in rules:
        data += sized(key) + sized(rule)
    return pid, [key.decode("utf-8") for key, _ in rules], data


def record_bytes(entry, number: int) -> tuple[str, bytes]:
    """('record' or 'marker', the line's bytes in the digest)."""
    if type(entry) is dict:
        if set(entry) != MARKER_KEYS:
            raise Fault(f"line {number}: an object that is no marker, keys {sorted(entry)}")
        return "marker", (b"\x41" + u64(entry["available_wall_ns"], "available_wall_ns", number)
                          + u64(entry["available_monotonic_ns"], "available_monotonic_ns", number))
    if type(entry) is not list or len(entry) != 5:
        raise Fault(f"line {number}: neither a record of five fields nor a marker")
    wall, monotonic, origin, channel, frame = entry
    data = (b"\x52" + u64(wall, "received_wall_ns", number) + u64(monotonic, "received_monotonic_ns", number)
            + sized(utf8(origin, "origin", number)) + sized(utf8(channel, "channel", number)))
    if type(frame) is str:
        return "record", data + b"\x54" + sized(utf8(frame, "the text frame", number))
    if type(frame) is dict and set(frame) == {"base64"} and type(frame["base64"]) is str:
        text = frame["base64"]
        try:
            raw = base64.b64decode(text, validate=True)
        except (binascii.Error, ValueError):
            raise Fault(f"line {number}: the binary frame is not base64") from None
        if base64.b64encode(raw).decode("ascii") != text:
            raise Fault(f"line {number}: the binary frame's base64 is not the one encoding of its bytes")
        return "record", data + b"\x42" + sized(raw)
    raise Fault(f"line {number}: the frame is neither a string nor {{\"base64\": TEXT}}")


def line_of(path: Path) -> str:
    """The segment's line after its name; raises Fault."""
    with path.open("rb") as raw:
        start = raw.read(4)
        if len(start) < 4:
            if ZSTD_MAGIC.startswith(start):
                return "no line yet  open"
            raise Fault(f"{len(start)} bytes that do not begin a zstd frame")
        raw.seek(0)
        decoder = zstandard.ZstdDecompressor().decompressobj()
        digest = hashlib.sha256()
        pid, keys = None, []
        records = markers = 0
        number = 0
        pending = b""
        try:
            while not decoder.eof:
                chunk = raw.read(1 << 20)
                if not chunk:
                    break
                *lines, pending = (pending + decoder.decompress(chunk)).split(b"\n")
                for line in lines:
                    number += 1
                    entry = parse(line, number)
                    if pid is None:
                        pid, keys, data = header_bytes(entry, number)
                    else:
                        kind, data = record_bytes(entry, number)
                        if kind == "record":
                            records += 1
                        else:
                            markers += 1
                    digest.update(data)
                if decoder.eof and (decoder.unused_data or raw.read(1)):
                    raise Fault("bytes follow the frame's end")
        except zstandard.ZstdError as exc:
            raise Fault(f"not a zstd frame: {exc}") from None
    if decoder.eof and pending:
        raise Fault("the frame ends inside a line")
    if pid is None:
        if decoder.eof:
            raise Fault("the frame ended with no line")
        return "no line yet  open"
    end = "closed" if decoder.eof else "open"
    kept = ",".join(keys) if keys else "-"
    return f"pid {pid}  records {records}  markers {markers}  {end}  sha256 {digest.hexdigest()}  keeps {kept}"


def main() -> None:
    args = sys.argv[1:]
    closed_only = "--closed" in args
    args = [arg for arg in args if arg != "--closed"]
    if not 1 <= len(args) <= 2:
        raise SystemExit(__doc__)
    path = Path(args[0])
    if path.is_dir():
        numbered = [
            (ts, p)
            for p in path.iterdir()
            if p.is_file() and (ts := segment_timestamp(p.name)) is not None
        ]
        numbered.sort(key=lambda pair: pair[0])
        segments = [p for _, p in numbered]
    else:
        segments = [path]
    other = None
    if len(args) > 1:
        other = {}
        for line in Path(args[1]).read_text(encoding="utf-8").splitlines():
            name, separator, rest = line.partition("  ")
            if separator:
                other[name] = rest
    faults = same = compared = absent = 0
    for segment in segments:
        try:
            found = line_of(segment)
        except Fault as exc:
            found = f"fault: {exc}"
            faults += 1
        if closed_only and "  closed  " not in f"  {found}  " and not found.startswith("fault"):
            continue
        if other is None:
            print(f"{segment.name}  {found}")
            continue
        theirs = other.get(segment.name)
        if theirs is None and not found.startswith("fault"):
            absent += 1
            print(f"{segment.name}  {found}  not in the other reader's file, outside the comparison")
        elif found.startswith("fault") or (theirs or "").startswith("fault"):
            print(f"{segment.name}  {found}  outside the comparison: the other reader has {theirs!r}")
        elif " closed " not in f" {found} " or " closed " not in f" {theirs} ":
            print(f"{segment.name}  {found}  open in one reader's reading, outside the comparison: the other has {theirs!r}")
        elif theirs == found:
            same += 1
            compared += 1
            print(f"{segment.name}  {found}  same")
        else:
            compared += 1
            print(f"{segment.name}  {found}  DIFFERS: the other reader has {theirs!r}")
    if other is not None:
        print(f"{compared} closed segments compared, {same} the same in both readers, {compared - same} not; "
              f"{absent} not in the other reader's file")
    if faults:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
