"""Read-only observer of local supervised desks and live Ashburn (probe-2) production."""

from __future__ import annotations

import gzip
import json
from pathlib import Path
import subprocess
import threading
import time
from collections import OrderedDict

from .policy import PolicyLog
from .probe import (
    DEFAULT_HOST,
    DEFAULT_INTERVAL,
    DEFAULT_PROJECT,
    DEFAULT_ZONE,
    normalize_probe_frame,
    stream_probe,
)
from .projection import project
from .supervised import active_source, execution, verify

ERRORS = (
    ValueError,
    KeyError,
    IndexError,
    TypeError,
    OverflowError,
    AttributeError,
    OSError,
    subprocess.SubprocessError,
)


class Session:
    """Immutable projections. History is a bounded review cache, not a ledger."""

    def __init__(self, budget=32 * 1024 * 1024):
        self.lock = threading.Lock()
        self.budget = budget
        self.records = OrderedDict()
        self.bytes = 0
        self.serial = 0
        self.phase = "Connecting"
        self.run = None
        self.last_cut = None
        self.last_mode = None
        self.started = time.time_ns() // 1_000_000

    def status(self, phase):
        with self.lock:
            self.phase = phase

    def publish(self, name, value):
        body = gzip.compress(
            json.dumps(value, allow_nan=False, separators=(",", ":")).encode(),
            compresslevel=1,
            mtime=0,
        )
        mode = value.get("mode", "local")
        with self.lock:
            cut = int(value["cut"])
            if mode != "ashburn" and self.run == name and self.last_cut is not None:
                if cut < self.last_cut:
                    raise ValueError("reversed desk stream")
                if cut == self.last_cut:
                    if (
                        self.records[self.serial][0]["digest"] != value["digest"]
                        or self.records[self.serial][1] != body
                    ):
                        raise ValueError("changed identity at equal cut")
                    self.phase = "Following"
                    return
            elif mode == "ashburn" and self.run == name and self.serial:
                prev_meta, prev_body = self.records[self.serial]
                if prev_meta["digest"] == value["digest"] and prev_body == body:
                    self.phase = "Following"
                    return
            self.run, self.last_cut, self.last_mode = name, cut, mode
            self.serial += 1
            meta = dict(
                id=self.serial,
                mode=mode,
                run=name,
                at=value["at"],
                digest=value["digest"],
                cut=value["cut"],
                resources=value["resourceCount"],
                candidates=value["candidates"],
                selected=len(value["orders"]) + value["selectedDeclarations"],
                admitted=value["admitted"],
            )
            if mode == "ashburn":
                ring = value.get("ring") or {}
                meta["eventsPerSec"] = ring.get("eventsPerSec")
                meta["alerts"] = len(value.get("alerts") or [])
                meta["criticalAlerts"] = sum(
                    1 for a in (value.get("alerts") or []) if a.get("severity") == "critical"
                )
            self.records[self.serial] = (meta, body)
            self.bytes += len(body)
            # Retain a full latest decision even when larger than the review budget.
            while len(self.records) > 1 and self.bytes > self.budget:
                self.bytes -= len(self.records.popitem(last=False)[1][1])
            self.phase = "Following"

    def index(self, after=0):
        with self.lock:
            return dict(
                phase=self.phase,
                mode=self.last_mode or "connecting",
                session=str(self.started),
                newest=self.serial,
                oldest=next(iter(self.records), 0),
                now=time.time_ns() // 1_000_000,
                items=[meta for k, (meta, _) in self.records.items() if k > after],
            )

    def get(self, seq):
        with self.lock:
            return self.records.get(seq, (None, None))[1]


def follow_one(source, session, stop, balances, current):
    verify(source)
    policy = PolicyLog(source)
    samples = []

    def refresh(cancel):
        try:
            history = execution(source, balances, cancel)
        except ERRORS:
            history = None
        samples.append(history)

    refresh(stop)
    if stop.is_set() or source != current():
        return
    with subprocess.Popen(
        source.shadow(),
        env=source.env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
    ) as process:
        done = threading.Event()

        def watch():
            while not done.wait(1):
                try:
                    if not stop.is_set() and source == current():
                        continue
                except ERRORS:
                    pass
                session.status("Source changed")
                process.terminate()
                if not done.wait(2) and process.poll() is None:
                    process.kill()
                return

        def audit():
            while not done.wait(15):
                try:
                    if not stop.is_set() and len(samples) == 1 and current() == source:
                        refresh(done)
                except ERRORS:
                    return

        reviewer = threading.Thread(target=audit, daemon=True)
        reviewer.start()
        watcher = threading.Thread(target=watch, daemon=True)
        watcher.start()
        try:
            for line in process.stdout:
                value = project(line, balances)
                if stop.is_set() or current() != source:
                    return
                # No lookahead: a later journal or policy cannot explain this cut.
                cut = int(value["cut"])
                while len(samples) > 1 and (
                    samples[1] is None or int(samples[1]["cut"]) <= cut
                ):
                    samples.pop(0)
                history = samples[0]
                value["execution"] = (
                    history if history and int(history["cut"]) <= cut else None
                )
                value["dispatch"] = source.dispatch
                try:
                    result = policy.read()
                except ERRORS:
                    result = None
                value["selector"] = (
                    result if result and int(result["cut"]) <= cut else None
                )
                session.publish(source.name, value)
        finally:
            done.set()
            process.terminate()
            watcher.join()
            reviewer.join()
            try:
                process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                process.kill()


def load_snapshot(session: Session, path: Path, *, balances: bool = False) -> None:
    """Load an offline raw or normalized telemetry snapshot into Session."""
    raw = json.loads(path.read_bytes())
    if isinstance(raw, dict) and raw.get("mode") == "ashburn":
        if not balances:
            raw = dict(raw)
            raw["balances"] = False
            if isinstance(raw.get("bankroll"), dict):
                raw["bankroll"] = dict(raw["bankroll"], usdFundable=None)
            raw["pools"] = [dict(p, funds=None) for p in raw.get("pools") or []]
            raw["decisions"] = [dict(d, cash=None) for d in raw.get("decisions") or []]
        payload = raw
    elif isinstance(raw, dict) and raw.get("schema") == 1:
        payload = normalize_probe_frame(raw, balances=balances)
    else:
        raise ValueError("unrecognized snapshot format")
    tape = (payload.get("release", {}).get("tape") or path.stem).rsplit("/", 1)[-1]
    rel = (payload.get("release", {}).get("current") or "snapshot")[:8]
    session.publish(f"{tape}:{rel}", payload)


def observe(
    session,
    stop,
    *,
    balances=False,
    current=active_source,
    source_mode="local",
    host=DEFAULT_HOST,
    project_id=DEFAULT_PROJECT,
    zone=DEFAULT_ZONE,
    ssh_target=None,
    interval=DEFAULT_INTERVAL,
    snapshot: Path | None = None,
):
    """Observe local supervised desk, live Ashburn probe-2, or an offline snapshot."""
    if snapshot is not None:
        try:
            load_snapshot(session, snapshot, balances=balances)
            session.status("Snapshot")
        except ERRORS:
            session.status("Invalid snapshot")
        stop.wait()
        return

    while not stop.is_set():
        try:
            if source_mode == "probe-2":
                stream_probe(
                    session,
                    stop,
                    balances=balances,
                    host=host,
                    project=project_id,
                    zone=zone,
                    ssh_target=ssh_target,
                    interval=interval,
                )
                session.status("Probe disconnected")
            else:
                local = current()
                if local is not None:
                    session.status("Synchronizing")
                    follow_one(local, session, stop, balances, current)
                    session.status("Disconnected")
                elif source_mode == "auto":
                    stream_probe(
                        session,
                        stop,
                        balances=balances,
                        host=host,
                        project=project_id,
                        zone=zone,
                        ssh_target=ssh_target,
                        interval=interval,
                    )
                    session.status("Probe disconnected")
                else:
                    session.status("Supervisor unavailable")
        except (
            ValueError,
            KeyError,
            IndexError,
            TypeError,
            OverflowError,
            AttributeError,
        ):
            session.status("Rejected projection")
        except (OSError, subprocess.SubprocessError):
            session.status("Reader unavailable")
        stop.wait(3)
