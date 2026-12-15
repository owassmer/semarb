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
    project_probe_snapshot,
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

    @staticmethod
    def _encode(value):
        return gzip.compress(
            json.dumps(value, allow_nan=False, separators=(",", ":")).encode(),
            compresslevel=1,
            mtime=0,
        )

    def publish(self, name, value, *, phase="Following"):
        body = self._encode(value)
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
                    self.phase = phase
                    return
            elif mode == "ashburn" and self.run == name and self.serial:
                prev_meta, prev_body = self.records[self.serial]
                if prev_meta["digest"] == value["digest"] and prev_body == body:
                    self.phase = phase
                    return
            meta = dict(
                id=self.serial + 1,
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
            self.run, self.last_cut, self.last_mode = name, cut, mode
            self.serial += 1
            self.records[self.serial] = (meta, body)
            self.bytes += len(body)
            # Retain a full latest decision even when larger than the review budget.
            while len(self.records) > 1 and self.bytes > self.budget:
                self.bytes -= len(self.records.popitem(last=False)[1][1])
            self.phase = phase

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

    def export(self, seq):
        """Mask a copy of one immutable Ashburn sample outside the publication lock."""
        body = self.get(seq)
        if body is None:
            return None
        payload = json.loads(gzip.decompress(body))
        if payload.get("mode") != "ashburn":
            return None
        return self._encode(project_probe_snapshot(payload))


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


def _validate_snapshot(s):
    """Check the shape consumed by all workspaces before publishing any history."""

    def require(row, **fields):
        if not isinstance(row, dict) or any(type(row.get(k)) is not t for k, t in fields.items()):
            raise ValueError("invalid snapshot record")

    def observation(row):
        require(row, at=int)
        if not 0 < row["at"] <= 8_640_000_000_000_000:  # ECMAScript Date range
            raise ValueError("invalid snapshot time")

    def numbers(row, *keys):
        require(row)
        if any(row.get(k) is not None and type(row[k]) not in (int, float) for k in keys):
            raise ValueError("invalid snapshot measurement")

    observation(s)
    require(s, cut=str, balances=bool, admitted=bool, orders=list)
    require(s, resourceCount=int, candidates=int, selectedDeclarations=int)
    require(s, release=dict, pipeline=dict, bankroll=dict, hostMetrics=dict, logs=dict, telemetry=dict)
    require(s, units=list, feeds=list, alerts=list, pools=list, decisions=list, audit=list)
    if not s["cut"].isascii() or not s["cut"].isdecimal():
        raise ValueError("invalid snapshot cut")
    require(s["bankroll"], poolsTotal=int, poolsConserved=int, poolsFundable=int)
    if s.get("ring") is not None:
        numbers(s["ring"], "next", "eventsPerSec", "bytesPerSec")
    if s.get("mandate") is not None:
        require(s["mandate"], acting=list)
    require(s["release"], threadCpus=list)
    for binding in s["release"]["threadCpus"]:
        require(binding, cpus=list, role=str)
    metrics = s["hostMetrics"]
    numbers(metrics, "cpu_pct", "mem_total_bytes", "mem_avail_bytes")
    if "ncpu" in metrics:
        require(metrics, ncpu=int)
    if metrics.get("loadavg") is not None:
        require(metrics, loadavg=list)
    for row in s["units"]:
        require(row, id=str, short=str, active=str, sub=str)
        numbers(row, "pcpu", "rssBytes")
    for row in s["feeds"]:
        require(row, origin=str, role=str)
    for row in s["alerts"]:
        require(row, severity=str, code=str, title=str, subtitle=str, metric=str)
    for row in s["pools"]:
        require(row, id=int, account=str, asset=str, origin=str, conserved=bool, fundable=bool)
    for row in s["audit"]:
        require(row, clientOrderId=str, origin=str, verdict=str)
    for d in s["decisions"]:
        observation(d)
        require(d, cut=int, timing=dict, economics=dict, columnsTotal=int, scopes=int)
        require(d, acts=list, sent=list, authorizations=list, refusals=list)
        numbers(d["timing"], *d["timing"])
        for row in d["authorizations"]:
            require(row)
        for row in d["sent"]:
            require(row, id=str, ok=bool, reply=str)
        for row in d["refusals"]:
            require(row, reason=str, count=int, bucket=str)
        require(d["economics"], selected=list)
        for selection in d["economics"]["selected"]:
            require(selection, legs=list)
            for leg in selection["legs"]:
                require(leg, origin=str, listing=str)
    if s.get("state") is not None:
        require(s["state"], rewards=list, pendingOrders=list)
        for row in s["state"]["pendingOrders"]:
            require(row, origin=str, clientOrderId=str, listing=str)
        for row in s["state"]["rewards"]:
            require(row, origin=str)
    for lines in s["logs"].values():
        if not isinstance(lines, list) or not all(isinstance(line, str) for line in lines):
            raise ValueError("invalid snapshot log")
    for key in ("catalogHistory", "ringHistory", "tapeHistory"):
        points = s["telemetry"].get(key, [])
        if not isinstance(points, list):
            raise ValueError("invalid snapshot history")
        for point in points:
            observation(point)
            numbers(point, "lagSec", "rate", "mbMin", "cumMb", "evSec", "cpuPct")


def load_snapshot(session: Session, path: Path, *, balances: bool = False) -> None:
    """Load an offline raw or normalized telemetry snapshot into Session."""
    raw = json.loads(path.read_bytes())
    if isinstance(raw, dict) and raw.get("mode") == "ashburn":
        payload = project_probe_snapshot(raw, balances=balances)
    elif isinstance(raw, dict) and raw.get("schema") == 1:
        payload = normalize_probe_frame(raw, balances=balances)
    else:
        raise ValueError("unrecognized snapshot format")
    _validate_snapshot(payload)
    tape = (payload.get("release", {}).get("tape") or path.stem).rsplit("/", 1)[-1]
    rel = (payload.get("release", {}).get("current") or "snapshot")[:8]
    session.publish(f"{tape}:{rel}", payload, phase="Snapshot")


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
        except (*ERRORS, RecursionError):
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
