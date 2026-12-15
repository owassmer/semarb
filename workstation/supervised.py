"""Resolve the running supervisor, not the latest build, log or tape directory."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from .projection import document, require

ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Source:
    desk: Path
    tape: Path
    pid: int
    supervisor: int
    selector: int
    dispatch: bool
    manifest: str
    sources: str | None = None

    @property
    def name(self):
        return f"{self.desk.parent.name}:{self.pid}:{self.selector}"

    @property
    def env(self):
        return {
            "PATH": os.defpath,
            "SEMARB_SOURCES_DIR": str(self.desk.parent / "rows/sources"),
        }

    def shadow(self):
        return [self.desk, "shadow", self.tape, "--economic-output", "/dev/stdout"]


def ps(*args):
    result = subprocess.run(
        ["/bin/ps", *args], capture_output=True, text=True, timeout=3
    )
    return result.stdout.strip().splitlines()


def active_source(root=ROOT):
    releases = root / "data/live-desk"
    parents = {}
    for line in ps("-axo", "pid=,ppid=,comm="):
        fields = line.split(None, 2)
        if len(fields) != 3:
            continue
        pid, parent, path = fields
        executable = Path(path)
        if executable.parent.parent == releases and executable.name in (
            "capture",
            "desk",
        ):
            parents.setdefault((parent, executable.parent), []).append(
                (int(pid), executable.name)
            )
    found = []
    for (parent, release), children in parents.items():
        captures = [pid for pid, role in children if role == "capture"]
        if len(captures) != 1:
            continue
        # Inspect only the supervisor and its desk children. Other observers
        # using this exact binary must not become the selected live process.
        args = " ".join(ps("-ww", "-p", parent, "-o", "command=")).split()
        scripts = {str(root / ".agents/tools/live_desk.py"), str(release / "live_desk.py")}
        positions = [i for i, arg in enumerate(args) if arg in scripts]
        if len(positions) != 1 or "--release-sha256" not in args:
            continue
        pos = positions[0]
        if Path(args[pos + 1]).resolve() != release:
            continue
        tape = Path(args[pos + 2]).resolve()
        if not all((tape / name).is_socket() for name in ("live", "decisions")):
            continue
        for pid, role in children:
            if role != "desk":
                continue
            cmd = " ".join(ps("-ww", "-p", str(pid), "-o", "command=")).split()
            if cmd[:4] != [str(release / "desk"), "decide", str(tape), "--live"]:
                continue
            found.append(
                Source(
                    release / "desk",
                    tape,
                    captures[0],
                    int(parent),
                    pid,
                    "--dispatch" in cmd,
                    args[args.index("--release-sha256") + 1],
                    args[args.index("--sources-sha256") + 1] if "--sources-sha256" in args else None,
                )
            )
    if len(found) > 1:
        raise ValueError("multiple supervised desks")
    return found[0] if found else None


@lru_cache(maxsize=4)
def checked(source, manifest_stat, desk_stat):
    manifest = (source.desk.parent / "binaries.sha256").read_bytes()
    require(hashlib.sha256(manifest).hexdigest() == source.manifest)
    expected = [
        line.split("  ")[0]
        for line in manifest.decode().splitlines()
        if line.endswith("  desk")
    ]
    require(expected == [hashlib.sha256(source.desk.read_bytes()).hexdigest()])


def verify(source):
    checked(source, (source.desk.parent / "binaries.sha256").stat(), source.desk.stat())


def journal(summary, raw, balances=False):
    """Only the desk's own recovered paths, never sums of postings or snapshots."""
    require(hashlib.sha256(raw).hexdigest() == summary["sha256"])
    record = json.loads(raw, object_pairs_hook=document)
    require(record["schema"] == 1 and record["cut"] == summary["cut"] > 0)
    fields = "decisions intents write_attempts native_orders trades release_episodes retractions accounts_with_conflicts order_ids_without_state".split()
    require(all(type(summary[k]) is int and summary[k] >= 0 for k in fields))
    require(
        len(record["decisions"]) == summary["decisions"]
        and len(record["capital_releases"]) == summary["release_episodes"]
    )
    accounts = []
    for a in record["accounts"]:
        require(type(a["conservation"]) is bool)
        accounts.append(
            dict(
                conserved=a["conservation"],
                postings=len(a["postings"]),
                orders=len(a["orders"]),
                settlements=len(a["settlements"]),
            )
        )
    paths = [
        dict(
            decision=str(p["decision"]),
            elapsed=str(p["elapsed_ns"]),
            net=p["net"] if balances and p["retracted_at"] is None else None,
            retracted=p["retracted_at"] is not None,
        )
        for p in record["realized_paths"]
    ]
    # A terminal order is not a cash release. Keep the kernel's exact boundary
    # for every right-censored instruction, without exposing client keys.
    pending = Counter()
    for client in record["clients"]:
        state = client["recovery"]
        if isinstance(state, dict) and "Censored" in state:
            require(state["Censored"]["through"] == record["cut"])
            pending[state["Censored"]["boundary"]] += 1
    releases = [
        dict(
            at=str(r["at"]),
            inventory=str(r["inventory"]),
            available=str(r["available"]),
            clients=len(r["clients"]),
            retracted=str(r["retracted_at"]) if r["retracted_at"] is not None else None,
            net=r["net"] if balances and r["retracted_at"] is None else None,
        )
        for r in record["capital_releases"]
    ]
    require(sum(r["retracted"] is not None for r in releases) == summary["retractions"])
    return dict(
        cut=str(record["cut"]),
        digest=summary["sha256"],
        accounts=accounts,
        paths=paths,
        pending=dict(pending),
        releases=releases,
        **{k: summary[k] for k in fields},
    )


def execution(source, balances=False, stop=None):
    verify(source)
    with tempfile.TemporaryDirectory(prefix="semarb-review-") as directory:
        path = Path(directory) / "receipt"
        cmd = [source.desk, "execution", source.tape, "--out", path]
        with subprocess.Popen(
            cmd,
            env=source.env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        ) as process:
            start = time.monotonic()
            try:
                while True:
                    if stop is not None and stop.is_set():
                        return None
                    try:
                        raw, _ = process.communicate(timeout=0.25)
                        break
                    except subprocess.TimeoutExpired:
                        if time.monotonic() - start > 30:
                            raise
                if process.returncode:
                    raise subprocess.CalledProcessError(process.returncode, cmd)
                return journal(
                    json.loads(raw, object_pairs_hook=document),
                    path.read_bytes(),
                    balances,
                )
            finally:
                if process.poll() is None:
                    process.kill()
