"""Freeze archive roles by physical source row before fitting.

The first population has an issuer-published historical boundary. Every
other origin is an external transfer test. Use one byte per occurrence,
including unresolved declarations. Original pages are always re-opened
by the native learner. No price, grade, inferred rule or fitted text is
exported here.

python cohorts.py PAGES CUTOFF_JSON_GZ REPEATS_JSONL OUT
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from contextlib import ExitStack
from datetime import datetime
import gzip
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import zlib

from revisions import load


def instant(value):
    if not value:
        return None
    dt = datetime.fromisoformat(value)
    if dt.tzinfo is None:
        raise ValueError("timestamp lacks zone")
    return dt


def assign(row, before):
    start = instant(row.get("created_time"))
    end = instant(row.get("settlement_ts"))
    if not start or not end or end < start:
        return "U"
    if end < before:
        return "F"
    if start >= before:
        return "L"
    return "C"


def signature(row):
    # Two archive-only bookkeeping fields change in the overlap. Neither is
    # a declaration or a target. Compare everything else, including the fix,
    # side orientation and complete governing text, before using a repeat.
    doc = {k: v for k, v in row.items() if k not in ("open_interest_fp", "updated_time")}
    return hashlib.sha256(json.dumps(doc, sort_keys=True).encode()).digest()


class Groups:
    """Hash partitions the work. Only equality of the full name joins rows."""

    def __init__(self, stack, folder, name):
        self.paths = [folder / f"{name}-{j}.gz" for j in range(64)]
        self.out = [stack.enter_context(gzip.open(p, "xb", compresslevel=1)) for p in self.paths]

    def put(self, name, index):
        raw = name.encode()
        if not raw or b"\n" in raw or b"\t" in raw or b"\r" in raw:
            raise ValueError("malformed group key")
        self.out[zlib.crc32(raw) % len(self.out)].write(raw + b"\t%d\n" % index)

    def rows(self):
        for path in self.paths:
            groups = defaultdict(list)
            with gzip.open(path, "rb") as src:
                for line in src:
                    name, offset = line.split(b"\t")
                    groups[name].append(int(offset))
            yield from groups.items()
            path.unlink()


def records(pages):
    counts, offsets = Counter(), Counter()
    totals = None
    with pages.open() as src:
        for line in src:
            if totals is not None:
                raise ValueError("records follow terminal totals")
            page = json.loads(line)
            if "totals" in page:
                totals = page["totals"]
                continue
            tier = page["stream"]
            if offsets[tier] != page["page"]:
                raise ValueError(f"page discontinuity in {tier}")
            packed = Path(page["path"]).read_bytes()
            if hashlib.sha256(packed).hexdigest() != page["packed_sha256"]:
                raise ValueError(f"page digest changed in {tier} at {offsets[tier]}")
            raw = gzip.decompress(packed)
            page["roles"] = ""
            page["bytes"] = len(raw)
            page["sha256"] = hashlib.sha256(raw).hexdigest()
            rows = json.loads(raw, parse_float=str)["markets"]
            if len(rows) != page["count"]:
                raise ValueError(f"page length changed in {tier} at {offsets[tier]}")
            counts[tier] += len(rows)
            offsets[tier] += 1
            yield page, rows
    if not totals or totals != dict(counts):
        raise ValueError("incomplete archiving population")


def reconcile(groups, roles, metadata):
    """Reopen every additional repeated identity at its original positions.

    An identical publisher record carries one label. A disagreement withdraws
    all positions, even when the two records report the same final amount.
    """
    starts = []
    at = 0
    for page in metadata:
        starts.append(at)
        at += page["count"]
    appearances = defaultdict(list)
    for group in groups:
        for pos in group:
            page = bisect_right(starts, pos) - 1
            appearances[page].append((pos, group[0]))
    originals = {}
    for page, occurrences in sorted(appearances.items()):
        rows = load(metadata[page])
        for pos, first in occurrences:
            fingerprint = hashlib.sha256(repr(rows[pos - starts[page]]).encode()).digest()
            if pos == first:
                originals[first] = fingerprint
            elif originals[first] == fingerprint:
                roles[pos] = ord("D")
            else:
                roles[first] = ord("R")
    for group in groups:
        if roles[group[0]] == ord("R"):
            for pos in group:
                roles[pos] = ord("R")


def freeze(pages, cutoff, repeats, out):
    boundary = json.loads(gzip.decompress(cutoff.read_bytes()))["market_settled_ts"]
    before = instant(boundary)
    if before is None:
        raise ValueError("missing published tier boundary")
    roles = bytearray()
    overlaps, metadata = {}, []
    with repeats.open() as f:
        for line in f:
            item = json.loads(line)
            key = item["code"]
            if key in overlaps:
                raise ValueError("repeated overlap registration")
            overlaps[key] = (len(item["locations"]), None, None)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        with ExitStack() as stack:
            names = Groups(stack, Path(tmp), "listing")
            events = Groups(stack, Path(tmp), "event")
            for page, rows in records(pages):
                origin = page["origin"]
                metadata.append(page)
                for row in rows:
                    name = row[page["key"]]
                    if not name or "\0" in name or "\0" in origin:
                        raise ValueError("invalid archive identity")
                    at = len(roles)
                    names.put(origin + "\0" + name, at)
                    if origin != "kalshi":
                        roles.append(ord("E"))
                        continue
                    role = assign(row, before)
                    event = row.get("event_ticker")
                    if event:
                        events.put(event, at)
                    else:
                        role = "U"
                    if name in overlaps:
                        count, first, prior = overlaps[name]
                        current = signature(row)
                        if first is None:
                            first, prior = at, current
                        elif current == prior:
                            role = "D"
                        else:
                            roles[first] = ord("R")
                            role = "R"
                        overlaps[name] = (count - 1, first, prior)
                    roles.append(ord(role))
                if len(metadata) % 1000 == 0:
                    print(len(metadata), len(roles), flush=True)
        if any(n != 0 for n, _, _ in overlaps.values()):
            raise ValueError("overlap count mismatch")
        del overlaps
        additional = [
            group for _, group in names.rows()
            if len(group) > 1 and sum(roles[i] != ord("D") for i in group) > 1
        ]
        reconcile(additional, roles, metadata)
        groups = Counter()
        for _, group in events.rows():
            parts = {roles[i] for i in group} - {ord("D")}
            if len(parts) > 1:
                for i in group:
                    if roles[i] in b"FL":
                        roles[i] = ord("C")
                groups["spanning"] += 1
            elif parts:
                groups[chr(parts.pop())] += 1
    totals = Counter()
    at = 0
    with out.open("x") as dst:
        for page in metadata:
            end = at + page["count"]
            assignment = roles[at:end].decode("ascii")
            totals.update(assignment)
            print(json.dumps(dict(page, roles=assignment), separators=(",", ":")), file=dst)
            at = end
        if at != len(roles):
            raise ValueError("misaligned source population")
        summary = dict(totals=totals, event_groups=groups, boundary=boundary,
                       pages_sha256=hashlib.sha256(pages.read_bytes()).hexdigest(),
                       cutoff_sha256=hashlib.sha256(cutoff.read_bytes()).hexdigest(),
                       repeats_sha256=hashlib.sha256(repeats.read_bytes()).hexdigest())
        print(json.dumps(summary), file=dst)
    return summary


if __name__ == "__main__":
    print(json.dumps(freeze(*map(Path, sys.argv[1:])), indent=2))
