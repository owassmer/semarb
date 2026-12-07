"""The agent tools under .agents/tools, held to what each says it does.

Each test runs a tool as its own process, or loads it by path, on bytes made here. The cases are the
defects the shared review of 01c98dd verified (reviews/main-files-01c98dd.md, finding 6), and the
records digest by which two readers of a JSON-lines segment are compared, written out below byte by
byte from its statement.
"""

from __future__ import annotations

import base64
import hashlib
import importlib.util
import json
import os
import struct
import subprocess
import sys
from pathlib import Path

import pytest
import zstandard

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".agents" / "tools"

FIELDS = ["received_wall_ns", "received_monotonic_ns", "origin", "channel", "text"]
HEADER = {
    "record_tape": 1, "fields": FIELDS, "host_pid": 7,
    "wall_clock": "unix nanoseconds, time.time_ns",
    "monotonic_clock": "nanoseconds of this host's monotonic clock, time.monotonic_ns",
}
MARKER = {"available_wall_ns": 30, "available_monotonic_ns": 31}


def run_tool(name: str, *args: object) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(TOOLS / name), *map(str, args)], capture_output=True, text=True, timeout=300,
    )


def load(name: str):
    spec = importlib.util.spec_from_file_location(name.removesuffix(".py"), TOOLS / name)
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(TOOLS))
    try:
        spec.loader.exec_module(module)
    finally:
        sys.path.remove(str(TOOLS))
    return module


def lines_bytes(entries: list) -> bytes:
    return b"".join((json.dumps(entry, ensure_ascii=False) + "\n").encode("utf-8") for entry in entries)


def closed(data: bytes) -> bytes:
    return zstandard.ZstdCompressor().compress(data)


def opened(data: bytes) -> bytes:
    """Bytes of a frame whose writer has flushed a block and not ended the frame."""
    writer = zstandard.ZstdCompressor().compressobj()
    return writer.compress(data) + writer.flush(zstandard.COMPRESSOBJ_FLUSH_BLOCK)


def u64(n: int) -> bytes:
    return struct.pack("<Q", n)


def sized(data: bytes) -> bytes:
    return u64(len(data)) + data


def statement_digest(header: dict, entries: list) -> str:
    """SHA-256 as the statement gives it: the header, then each record or marker in file order.

    A record is (wall, monotonic, origin, channel, frame) with frame a str or bytes; a marker is a
    dict. Written from the statement, independently of the tool.
    """
    digest = hashlib.sha256()
    keeps = sorted((key.encode("utf-8"), rule.encode("utf-8")) for key, rule in header.get("keeps", {}).items())
    digest.update(u64(header["host_pid"]) + u64(len(keeps)))
    for key, rule in keeps:
        digest.update(sized(key) + sized(rule))
    for entry in entries:
        if isinstance(entry, dict):
            digest.update(b"\x41" + u64(entry["available_wall_ns"]) + u64(entry["available_monotonic_ns"]))
            continue
        wall, monotonic, origin, channel, frame = entry
        text = isinstance(frame, str)
        digest.update(b"\x52" + u64(wall) + u64(monotonic))
        digest.update(sized(origin.encode("utf-8")) + sized(channel.encode("utf-8")))
        digest.update((b"\x54" if text else b"\x42") + sized(frame.encode("utf-8") if text else frame))
    return digest.hexdigest()


def on_tape(entry):
    if isinstance(entry, dict) or isinstance(entry[4], str):
        return entry
    return entry[:4] + [{"base64": base64.b64encode(entry[4]).decode("ascii")}]


def digest_line(tmp_path: Path, name: str, data: bytes, *flags: str) -> subprocess.CompletedProcess:
    path = tmp_path / name
    path.write_bytes(data)
    return run_tool("record_tape_digest.py", *flags, path)


def sha_of(done: subprocess.CompletedProcess) -> str:
    return done.stdout.split("sha256 ")[1].split()[0]


# record_tape_digest.py: what a segment's bytes say, and the faults it reports.

def test_digest_is_the_stated_bytes(tmp_path: Path) -> None:
    entries = [[1, 2, "polymarket-us", "ws/private:rfq", "{\"é\": 1}"], MARKER, [3, 4, "desk", "x:sent", b"\x00\xffbin"], MARKER]
    done = digest_line(tmp_path, "a.jsonl.zst", closed(lines_bytes([HEADER, *map(on_tape, entries)])))
    assert done.returncode == 0, done.stdout + done.stderr
    expected = f"a.jsonl.zst  pid 7  records 2  markers 2  closed  sha256 {statement_digest(HEADER, entries)}  keeps -"
    assert done.stdout.strip() == expected


def test_digest_tells_a_text_frame_from_the_same_bytes_binary(tmp_path: Path) -> None:
    text = digest_line(tmp_path, "t.jsonl.zst", closed(lines_bytes([HEADER, [1, 2, "o", "c", "abc"]])))
    binary = digest_line(tmp_path, "b.jsonl.zst", closed(lines_bytes([HEADER, on_tape([1, 2, "o", "c", b"abc"])])))
    assert sha_of(text) != sha_of(binary)


def test_digest_tells_where_origin_ends_and_channel_begins(tmp_path: Path) -> None:
    one = digest_line(tmp_path, "1.jsonl.zst", closed(lines_bytes([HEADER, [1, 2, "a\nb", "c", "f"]])))
    two = digest_line(tmp_path, "2.jsonl.zst", closed(lines_bytes([HEADER, [1, 2, "a", "b\nc", "f"]])))
    assert sha_of(one) != sha_of(two)


def test_digest_covers_the_markers(tmp_path: Path) -> None:
    one = digest_line(tmp_path, "1.jsonl.zst", closed(lines_bytes([HEADER, [1, 2, "o", "c", "f"], MARKER])))
    later = dict(MARKER, available_wall_ns=32)
    two = digest_line(tmp_path, "2.jsonl.zst", closed(lines_bytes([HEADER, [1, 2, "o", "c", "f"], later])))
    assert sha_of(one) != sha_of(two)


def test_digest_covers_the_keep_rules_in_the_order_of_their_keys(tmp_path: Path) -> None:
    keeps = {"polymarket-us/ws/private:rfq": "{\"one_in\": 4}", "kalshi/ws/v2:multivariate_market_lifecycle": "{\"one_in\": 20}"}
    header = dict(HEADER, keeps=keeps)
    done = digest_line(tmp_path, "k.jsonl.zst", closed(lines_bytes([header])))
    assert done.returncode == 0, done.stdout + done.stderr
    assert done.stdout.strip().endswith(
        f"sha256 {statement_digest(header, [])}  keeps kalshi/ws/v2:multivariate_market_lifecycle,polymarket-us/ws/private:rfq"
    )
    reordered = dict(HEADER, keeps=dict(reversed(list(keeps.items()))))
    assert sha_of(digest_line(tmp_path, "r.jsonl.zst", closed(lines_bytes([reordered])))) == sha_of(done)
    changed = dict(HEADER, keeps=dict(keeps, **{"polymarket-us/ws/private:rfq": "{\"one_in\": 5}"}))
    assert sha_of(digest_line(tmp_path, "c.jsonl.zst", closed(lines_bytes([changed])))) != sha_of(done)


def test_digest_takes_instants_across_the_whole_unsigned_range(tmp_path: Path) -> None:
    entries = [[2**63, 2**64 - 1, "o", "c", "f"]]
    done = digest_line(tmp_path, "u.jsonl.zst", closed(lines_bytes([HEADER, *entries])))
    assert done.returncode == 0, done.stdout + done.stderr
    assert sha_of(done) == statement_digest(HEADER, entries)


HEADER_LINE = json.dumps(HEADER)


@pytest.mark.parametrize(
    "data",
    [
        (HEADER_LINE[:-1] + ', "host_pid": 8}\n').encode(),
        (HEADER_LINE[:-1] + ', "keeps": {"k": "a", "k": "b"}}\n').encode(),
        (HEADER_LINE + '\n{"available_wall_ns": 1, "available_wall_ns": 30, "available_monotonic_ns": 31}\n').encode(),
        (HEADER_LINE + '\n{"available_wall_ns": 1, "available_wall\\u005fns": 30, "available_monotonic_ns": 31}\n').encode(),
        (HEADER_LINE + '\n[1, 2, "o", "c", {"base64": "AA==", "base64": "AA=="}]\n').encode(),
    ],
    ids=["header", "keeps", "marker", "marker-escaped-key", "base64-object"],
)
def test_digest_reports_a_key_written_twice_as_a_fault(tmp_path: Path, data: bytes) -> None:
    done = digest_line(tmp_path, "d.jsonl.zst", closed(data))
    assert_fault(done, "d.jsonl.zst")
    assert "written twice" in done.stdout


def test_digest_reads_an_escaped_surrogate_pair_as_one_character(tmp_path: Path) -> None:
    done = digest_line(tmp_path, "p.jsonl.zst", closed(lines_bytes([HEADER]) + b'[1, 2, "\\ud83d\\ude00", "c", "f"]\n'))
    assert done.returncode == 0, done.stdout + done.stderr
    assert sha_of(done) == statement_digest(HEADER, [[1, 2, "\U0001F600", "c", "f"]])


def test_digest_reads_an_open_segment_to_its_last_whole_line(tmp_path: Path) -> None:
    entries = [[1, 2, "o", "c", "f"], MARKER]
    data = lines_bytes([HEADER, *entries]) + b'[3, 4, "o", "c", "unfinish'
    done = digest_line(tmp_path, "o.jsonl.zst", opened(data))
    assert done.returncode == 0, done.stdout + done.stderr
    assert f"records 1  markers 1  open  sha256 {statement_digest(HEADER, entries)}  keeps -" in done.stdout


def test_digest_with_closed_leaves_out_open_segments(tmp_path: Path) -> None:
    (tmp_path / "records-1.jsonl.zst").write_bytes(closed(lines_bytes([HEADER])))
    (tmp_path / "records-2.jsonl.zst").write_bytes(opened(lines_bytes([HEADER])))
    done = run_tool("record_tape_digest.py", "--closed", tmp_path)
    assert done.returncode == 0, done.stdout + done.stderr
    assert [line.split("  ")[0] for line in done.stdout.splitlines()] == ["records-1.jsonl.zst"]


def test_digest_reads_the_segments_desk_reads_in_the_order_of_their_instants(tmp_path: Path) -> None:
    for name in ("records-10.jsonl.zst", "records-9.jsonl.zst", "other.jsonl.zst", "records-x.jsonl.zst"):
        (tmp_path / name).write_bytes(closed(lines_bytes([HEADER])))
    (tmp_path / "records-11.jsonl.zst.d").mkdir()
    done = run_tool("record_tape_digest.py", tmp_path)
    assert done.returncode == 0, done.stdout + done.stderr
    assert [line.split("  ")[0] for line in done.stdout.splitlines()] == ["records-9.jsonl.zst", "records-10.jsonl.zst"]


def test_digest_leaves_a_segment_open_in_the_other_reading_outside_the_comparison(tmp_path: Path) -> None:
    (tmp_path / "records-1.jsonl.zst").write_bytes(closed(lines_bytes([HEADER])))
    ours = run_tool("record_tape_digest.py", tmp_path).stdout.splitlines()[0]
    theirs = tmp_path.parent / f"{tmp_path.name}-theirs.txt"
    theirs.write_text(ours.replace("  closed  ", "  open  ") + "\n", encoding="utf-8")
    done = run_tool("record_tape_digest.py", "--closed", tmp_path, theirs)
    lines = done.stdout.splitlines()
    assert "open in one reader's reading, outside the comparison" in lines[0]
    assert lines[1].startswith("0 closed segments compared")


def test_digest_compares_with_another_readers_lines(tmp_path: Path) -> None:
    segments = tmp_path / "segments"
    segments.mkdir()
    for name in ("1", "2", "3"):
        (segments / f"records-{name}.jsonl.zst").write_bytes(closed(lines_bytes([HEADER, [1, 2, "o", name, "f"]])))
    ours = run_tool("record_tape_digest.py", "--closed", segments).stdout.splitlines()
    theirs = tmp_path / "theirs.txt"
    theirs.write_text(ours[0] + "\n" + ours[1].replace("sha256 ", "sha256 0") + "\n", encoding="utf-8")
    done = run_tool("record_tape_digest.py", "--closed", segments, theirs)
    lines = done.stdout.splitlines()
    assert lines[0].endswith("  same")
    assert "  DIFFERS: " in lines[1]
    assert lines[2].endswith("not in the other reader's file, outside the comparison")
    assert lines[3] == "2 closed segments compared, 1 the same in both readers, 1 not; 1 not in the other reader's file"


@pytest.mark.parametrize("data", [b"", b"\x28", b"\x28\xb5\x2f"], ids=["empty", "one-magic-byte", "three-magic-bytes"])
def test_digest_reads_the_start_of_a_segment_being_written_as_open(tmp_path: Path, data: bytes) -> None:
    done = digest_line(tmp_path, "s.jsonl.zst", data)
    assert done.returncode == 0, done.stdout + done.stderr
    assert "no line yet  open" in done.stdout


def assert_fault(done: subprocess.CompletedProcess, name: str) -> None:
    assert done.returncode == 1
    assert done.stdout.startswith(f"{name}  fault: ")
    assert "Traceback" not in done.stderr


@pytest.mark.parametrize(
    "data",
    [closed(b""), b"X", b"XXXX", b"\x28\xb5\x2f\xfdXXXXXXXX"],
    ids=["closed-empty-frame", "one-byte-not-zstd", "four-bytes-not-zstd", "zstd-magic-then-garbage"],
)
def test_digest_reports_bytes_that_are_no_segment_as_a_fault(tmp_path: Path, data: bytes) -> None:
    assert_fault(digest_line(tmp_path, "g.jsonl.zst", data), "g.jsonl.zst")


@pytest.mark.parametrize(
    "header",
    [
        dict(HEADER, record_tape=2),
        dict(HEADER, record_tape=True),
        {key: value for key, value in HEADER.items() if key != "fields"},
        dict(HEADER, fields=list(reversed(FIELDS))),
        dict(HEADER, host_pid="7"),
        dict(HEADER, host_pid=True),
        dict(HEADER, host_pid=-7),
        dict(HEADER, wall_clock="unix microseconds"),
        dict(HEADER, monotonic_clock="time.perf_counter_ns"),
        dict(HEADER, keeps=["not", "a", "map"]),
        dict(HEADER, keeps={"k": 1}),
        dict(HEADER, unknown_key=1),
        [HEADER],
    ],
    ids=[
        "version", "version-bool", "no-fields", "fields-order", "pid-text", "pid-bool", "pid-negative",
        "wall-clock", "monotonic-clock", "keeps-list", "keeps-value", "unknown-key", "not-an-object",
    ],
)
def test_digest_reports_a_header_outside_the_schema_as_a_fault(tmp_path: Path, header) -> None:
    done = digest_line(tmp_path, "h.jsonl.zst", closed(lines_bytes([header, [1, 2, "o", "c", "f"]])))
    assert_fault(done, "h.jsonl.zst")


@pytest.mark.parametrize(
    "line",
    [
        b"not json\n",
        b"\n",
        b'[1, 2, "o", "c"]\n',
        b'[1, 2, "o", "c", "f", 6]\n',
        b'["1", 2, "o", "c", "f"]\n',
        b'[1, 2, 3, "c", "f"]\n',
        b'[1, 2, "o", "c", {"base64": "!!"}]\n',
        b'[1, 2, "o", "c", {"base64": "Zh=="}]\n',
        b'[1, 2, "o", "c", {"base64": "Zg"}]\n',
        b'[1, 2, "o", "c", {"base64": "AA==", "x": 1}]\n',
        b'[-1, 2, "o", "c", "f"]\n',
        b'[-0, 2, "o", "c", "f"]\n',
        b'[1.5, 2, "o", "c", "f"]\n',
        b'[1e3, 2, "o", "c", "f"]\n',
        b'[NaN, 2, "o", "c", "f"]\n',
        b'[18446744073709551616, 2, "o", "c", "f"]\n',
        b'[1, 2, "\\ud800", "c", "f"]\n',
        b'[1, 2, "o", "c", "\\udc00"]\n',
        b'{"available_wall_ns": 1}\n',
        b'{"available_wall_ns": 1, "available_monotonic_ns": 2, "x": 3}\n',
        b'{"available_wall_ns": -1, "available_monotonic_ns": 2}\n',
        b'"text"\n',
        b'[1, 2, "o", "c", "\xff"]\n',
    ],
    ids=[
        "not-json", "empty-line", "four-fields", "six-fields", "wall-text", "origin-number", "base64-invalid",
        "base64-trailing-bits", "base64-unpadded", "binary-extra-key", "negative-instant", "minus-zero",
        "fraction", "exponent", "nan", "instant-2-to-the-64", "lone-surrogate-origin", "lone-surrogate-frame",
        "marker-short", "marker-extra-key", "marker-negative", "string-line", "not-utf8",
    ],
)
def test_digest_reports_a_line_outside_the_schema_as_a_fault(tmp_path: Path, line: bytes) -> None:
    done = digest_line(tmp_path, "l.jsonl.zst", closed(lines_bytes([HEADER]) + line))
    assert_fault(done, "l.jsonl.zst")


def test_digest_reports_a_closed_frame_ending_inside_a_line_as_a_fault(tmp_path: Path) -> None:
    done = digest_line(tmp_path, "c.jsonl.zst", closed(lines_bytes([HEADER]) + b'[1, 2, "o", "c", "f"]'))
    assert_fault(done, "c.jsonl.zst")


def test_digest_reports_bytes_after_the_frame_as_a_fault(tmp_path: Path) -> None:
    done = digest_line(tmp_path, "t.jsonl.zst", closed(lines_bytes([HEADER])) + closed(lines_bytes([MARKER])))
    assert_fault(done, "t.jsonl.zst")


# record_tape_reframe.py: every byte of the input belongs to a whole frame, or nothing is written.

def frames_input(tmp_path: Path, data: bytes) -> tuple[Path, Path]:
    source = tmp_path / "in.jsonl.zst"
    source.write_bytes(data)
    return source, tmp_path / "out.jsonl.zst"


def test_reframe_joins_whole_frames(tmp_path: Path) -> None:
    source, out = frames_input(tmp_path, closed(b"one\n") + closed(b"two\n"))
    done = run_tool("record_tape_reframe.py", source, out)
    assert done.returncode == 0, done.stderr
    decoder = zstandard.ZstdDecompressor().decompressobj()
    assert decoder.decompress(out.read_bytes()) == b"one\ntwo\n"
    assert decoder.eof and not decoder.unused_data


@pytest.mark.parametrize("tail", ["half-frame", "garbage"])
def test_reframe_refuses_bytes_after_the_last_whole_frame_and_writes_nothing(tmp_path: Path, tail: str) -> None:
    second = closed(b"two\n" * 50)
    trailing = second[: len(second) // 2] if tail == "half-frame" else b"XXXXXXXX"
    source, out = frames_input(tmp_path, closed(b"one\n") + trailing)
    done = run_tool("record_tape_reframe.py", source, out)
    assert done.returncode != 0
    assert not out.exists()
    assert "Traceback" not in done.stderr


# zstd_pack.py and record_roles.py: called without what they need, they say how to call them.

@pytest.mark.parametrize("tool", ["zstd_pack.py", "record_roles.py", "disk_free.py"])
def test_tool_without_arguments_prints_its_usage(tool: str) -> None:
    done = run_tool(tool)
    assert done.returncode == 1
    assert "Usage" in done.stderr
    assert "Traceback" not in done.stderr


# The disk tools: one unit, du's reading taken from its standard output, a rate from two samples.

DISK_TOOLS = ["apfs_rate.py", "disk_holders.py", "growing_files.py", "recent_bytes.py", "tree_owner.py", "zstd_pack.py", "disk_free.py"]


@pytest.mark.parametrize("tool", DISK_TOOLS)
def test_disk_tool_prints_bytes_in_the_one_unit(tool: str) -> None:
    source = (TOOLS / tool).read_text(encoding="utf-8")
    assert "from disk_read import" in source
    for divisor in ("1 << 30", "1024**3", "1024 ** 3", "2**30", "1e9", "1e6"):
        assert divisor not in source, f"{tool} divides by {divisor}"


def test_apfs_rate_refuses_one_sample() -> None:
    done = run_tool("apfs_rate.py", "1", "0")
    assert done.returncode == 1
    assert "two samples" in done.stderr
    assert "Traceback" not in done.stderr


@pytest.mark.skipif(os.geteuid() == 0, reason="root reads a directory its mode forbids")
def test_apfs_rate_reads_dus_total_when_du_cannot_read_everything(tmp_path: Path) -> None:
    (tmp_path / "data").write_bytes(b"x" * 300_000)
    locked = tmp_path / "locked"
    locked.mkdir()
    (locked / "inside").write_bytes(b"y")
    locked.chmod(0)
    try:
        rate = load("apfs_rate.py")
        rate.UPDATE_DIRECTORIES = (str(tmp_path),)
        size = rate.sizes()[str(tmp_path)]
        size = size[0] if isinstance(size, tuple) else size
        assert size >= 300_000
    finally:
        locked.chmod(0o700)
