"""Synthetic Ashburn inputs for offline browser tests, built from probe controls.

From the repository root:
    python3 -m workstation.checks.snapshot > /tmp/desk.json
    python3 -m workstation --snapshot /tmp/desk.json

`--serve` is for browser_session.cjs. Only stdin advances the test stream.
"""

import argparse
from copy import deepcopy
import json
from pathlib import Path
from random import Random
import sys
import threading
import time

from workstation.__main__ import server
from workstation.checks.test_probe import sample_raw_frame
from workstation.observer import Session
from workstation.probe import normalize_probe_frame


def frame(case):
    raw = sample_raw_frame()
    raw["host"] = "synthetic-test"
    raw["mandate"]["said"] = "Browser test only"
    if case == "empty":
        return {k: raw[k] for k in ("schema", "at", "host")}
    rng = Random(42)
    raw["telemetry"] = history(raw, rng)
    if case == "single":
        for points in raw["telemetry"].values():
            points[:] = points[-1:]
        raw["telemetry"]["catalogHistory"][0]["rate"] = None
        raw["telemetry"]["tapeHistory"][0]["mbMin"] = None
        return raw

    # Use actual origin identifiers, including non-venue sources and long names.
    rows = Path(__file__).resolve().parents[2] / "rows"
    origins = set(raw["sources"]["public"])
    for folder in (rows / "sources", rows / "evidence/fixtures/sources"):
        for source in folder.glob("*.json"):
            origins.add(json.loads(source.read_bytes())["origin"])
    raw["sources"]["public"] = sorted(origins)

    last = raw["decisions"].pop()
    last["decision"]["system_one"]["census"].update(
        constructions=1516, determinations=580, trials=360, explained_constructions=291
    )
    last["decision"]["refusals"].update(
        {"missing_listing_terms": 4984, "missing_venue_terms (kalshi)": 1654}
    )
    # A second authorization on the same column has a different outcome.
    # A lookup by column alone would assign one reply to both orders.
    auth = last["decision"]["authorizations"][0]
    last["decision"]["authorizations"].append(
        dict(auth, client_order_id="second-order", request_sha256="e" * 64)
    )
    last["sent"].append({"id": "second-order", "reply": {"Ok": "submitted"}})
    # Keep the probe control's refused order on the last cut only.
    for n in reversed(range(35)):
        row = deepcopy(last)
        d = row["decision"]
        d["cut"] -= n * 1200
        d["at_ns"] = str(raw["catalog"]["stamp_ns"] - n * 13_000_000_000)
        if n:
            d.update(acts=[], orders=[], authorizations=[], tier=None)
            d["economics"].update(selected=[], entries_by_venue={}, new_reserve_usd="0")
            d["columns_total"] -= rng.randint(0, 60_000)
            row["timing"].update(
                columns=d["columns_total"], searches=d["columns_total"] / 9000
            )
            row["sent"] = []
        raw["decisions"].append(row)

    reward = raw["state"]["rewards"][0]
    raw["state"]["rewards"] = [
        dict(
            reward,
            origin=origin,
            buy=buy,
            octave=octave,
            retained=rng.randint(1000, 3_000_000),
            windows=rng.randint(4, 300),
        )
        for origin in ("kalshi", "polymarket-us")
        for buy in (True, False)
        for octave in range(8)
    ]
    return raw


def history(raw, rng):
    """Collector-shaped series including missing initial rates and unequal scales."""
    catalog, tape, ring = [], [], []
    cat = raw["catalog"]
    receipt = cat["receipt"]
    lag = round((cat["folded_ns"] - cat["stamp_ns"]) / 1e9, 2)
    seq = raw["ring"]["next"]
    for n in range(72):
        rate = rng.randint(10_000, 25_000)
        catalog.append(
            dict(
                at=cat["folded_ns"] // 1_000_000 - 13_000 * n,
                receipt=receipt,
                lagSec=round(lag - 6 * n + (rng.randrange(11) if n else 0), 2),
                rate=rate if n < 71 else None,
            )
        )
        receipt -= 13 * rate
        events = (
            rng.randrange(15_000, 40_000, 2) if n else raw["ring"]["events_per_sec"]
        )
        ring.append(
            dict(
                at=raw["at"] - 2500 * n,
                next=seq,
                evSec=events,
                cpuPct=rng.randrange(25, 60) if n else raw["host_metrics"]["cpu_pct"],
                mbSec=round(events / 1200, 2)
                if n
                else round(raw["ring"]["bytes_per_sec"] / 2**20, 2),
            )
        )
        seq -= round(events * 2.5)
    cum = 0
    segments = raw["release"]["tape_stats"]["segments"]
    for n in range(segments):
        size = rng.randrange(10, 30)
        cum += size
        tape.append(
            dict(
                at=raw["at"] - 30_000 * (segments - n),
                seg=n + 1,
                mbMin=size * 2 if n else None,
                cumMb=cum,
            )
        )
    return dict(catalogHistory=catalog[::-1], ringHistory=ring[::-1], tapeHistory=tape)


def serve(raw):
    """Replay overlapping decision windows and orders through the read-only server."""
    session = Session()
    decisions = raw["decisions"]
    audit = raw["audit"]
    # The first record is old on purpose. Reviewing it is a pause, not a stale source.
    raw["at"] = 0

    def advance():
        i = session.serial
        age_ms = (120_000, 1000)[i] if i < 2 else 0
        raw["at"] = max(raw["at"] + 1, time.time_ns() // 1_000_000 - age_ms)
        raw["decisions"] = decisions[i : i + 24]
        if len(raw["decisions"]) < 24:
            raise ValueError("end of test stream")
        # Refusals are sorted by count. The same array slot refers to a
        # different reason on each side of a poll.
        if i % 2:
            raw["decisions"][-1]["decision"]["refusals"]["missing_listing_terms"] = (
                20000
            )
        raw["audit"] = [
            dict(a, client_order_id=f"test-{i + 1}-{a['origin']}") for a in audit
        ]
        session.publish("synthetic-test", normalize_probe_frame(raw))

    for _ in range(3):
        advance()
    http, url = server(session)
    with http:
        worker = threading.Thread(target=http.serve_forever, daemon=True)
        worker.start()
        try:
            print(url, flush=True)
            for command in sys.stdin:
                if command.strip() == "advance":
                    advance()
                elif command.strip() == "disconnect":
                    session.status("Probe disconnected")
                else:
                    raise ValueError("unexpected test command")
        finally:
            http.shutdown()
            worker.join()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "case",
        nargs="?",
        default="full",
        choices=["full", "single", "empty", "invalid"],
    )
    parser.add_argument("--serve", action="store_true")
    args = parser.parse_args()
    if args.serve:
        if args.case != "full":
            parser.error("--serve requires the full test fixture")
        serve(frame(args.case))
    else:
        value = (
            {"schema": 1, "at": 0}
            if args.case == "invalid"
            else normalize_probe_frame(frame(args.case), balances=True)
        )
        print(json.dumps(value, allow_nan=False))
