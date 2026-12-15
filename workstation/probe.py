"""Read-only telemetry collector and normalizer for live Ashburn (probe-2) SemArb desks.

Zero files installed or written on the remote host. Zero tape locks. Zero order or
transfer authority. All private account identifiers are hashed to 8-char SHA-256
prefixes before leaving this boundary; balances are redacted unless balances=True.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import struct
import subprocess
import threading
import time
from typing import Any

Row = dict[str, Any]

DEFAULT_HOST = "probe-2"
DEFAULT_PROJECT = "semarb-desk-1211"
DEFAULT_ZONE = "us-east4-a"
DEFAULT_INTERVAL = 2.5

SEMRING_MAGIC = b"SEMRING2"
SEMRING_HEADER_BYTES = 88

# Self-contained read-only collector streamed over stdin to `sudo python3 -u -`.
# Runs at nice(19), maintains incremental byte offsets on append-only logs, never
# opens .zst segments, never acquires locks, and exits cleanly on SIGPIPE/EOF.
REMOTE_COLLECTOR = r'''
import json, mmap, os, re, signal, struct, subprocess, sys, time
from collections import Counter, deque
from pathlib import Path

try:
    os.nice(19)
except OSError:
    pass

signal.signal(signal.SIGPIPE, signal.SIG_DFL)

INTERVAL = max(1.0, float(sys.argv[1]) if len(sys.argv) > 1 else 2.5)
OP = Path("/data/operating")

def read_text(path):
    try:
        return Path(path).read_text("utf-8", errors="replace")
    except OSError:
        return ""

def read_json(path):
    try:
        return json.loads(Path(path).read_bytes())
    except (OSError, ValueError):
        return None

def parse_env(path):
    out = {}
    for line in read_text(path).splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        if any(w in k.upper() for w in ("SECRET", "KEY", "TOKEN", "PASS")):
            continue
        out[k.strip()] = v.strip()
    return out

def read_ring_header(path):
    if not path or not os.path.exists(path):
        return None
    try:
        with open(path, "rb") as f:
            for _ in range(8):
                f.seek(0)
                h1 = f.read(88)
                if len(h1) < 88 or h1[:8] != b"SEMRING2":
                    return None
                cap, writer, lock1, head, nxt, wake, tail, tail_seq, front, preamble = struct.unpack("<10Q", h1[8:88])
                if lock1 & 1:
                    time.sleep(0.0005)
                    continue
                f.seek(24)
                lock2 = struct.unpack("<Q", f.read(8))[0]
                if lock1 == lock2:
                    return {
                        "path": path,
                        "capacity": cap,
                        "writer_ns": writer,
                        "head": head,
                        "next": nxt,
                        "wake": wake & 0xFFFFFFFF,
                        "tail": tail,
                        "tail_seq": tail_seq,
                        "front": front,
                        "preamble": preamble,
                    }
    except OSError:
        return None
    return None

class Tailer:
    def __init__(self, path):
        self.path = Path(path)
        self.ino = None
        self.offset = 0
        self.partial = b""

    def read_lines(self):
        try:
            st = self.path.stat()
        except OSError:
            return [], False
        reset = False
        if self.ino != st.st_ino or st.st_size < self.offset:
            self.ino = st.st_ino
            self.offset = 0
            self.partial = b""
            reset = True
        if st.st_size == self.offset:
            return [], reset
        lines = []
        try:
            with self.path.open("rb") as f:
                f.seek(self.offset)
                chunk = f.read()
                self.offset = f.tell()
        except OSError:
            return [], reset
        data = self.partial + chunk
        raw_lines = data.splitlines(keepends=True)
        self.partial = b""
        for line in raw_lines:
            if line.endswith(b"\n"):
                lines.append(line.decode("utf-8", errors="replace").rstrip("\r\n"))
            else:
                self.partial = line
        return lines, reset

t_decisions = Tailer(OP / "desk-decisions.jsonl")
t_capture_err = Tailer(OP / "capture.err")
t_capture_log = Tailer(OP / "capture.log")
t_desk_err = Tailer(OP / "desk.err")
t_catalog_log = Tailer(OP / "catalog.log")
t_catalog_err = Tailer(OP / "catalog.err")
t_recorder_log = Tailer(OP / "recorder.log")
t_audit_log = Tailer(OP / "order-audit.log")
t_checkpoint_err = Tailer(OP / "checkpoint.err")
t_checkpoint_log = Tailer(OP / "checkpoint.log")

decisions = deque(maxlen=120)
pools = {}
deferred_pins = Counter()
audit_rows = deque(maxlen=120)
logs = {
    "desk": deque(maxlen=40),
    "capture": deque(maxlen=50),
    "catalog": deque(maxlen=25),
    "recorder": deque(maxlen=25),
    "checkpoint": deque(maxlen=25),
    "audit": deque(maxlen=30),
}
catalog_state = {"receipt": None, "stamp_ns": None, "folded_ns": None}
catalog_series = []
ring_series = deque(maxlen=90)
recorder_state = {"last_ledger": None, "last_segment": None, "archived_count": 0}
capture_meta = {"first_envelope_sha256": None, "release": None, "tape": None, "ops_store": None, "folded_ms": None}
state_cache = {"mtime": None, "ino": None, "data": None}
prev_cpu = None
prev_ring = None
last_tape = None

RE_CATALOG = re.compile(r"carried at receipt (\d+), whose record is stamped (\d+) ns and was folded at (\d+) ns")
RE_PIN = re.compile(r"reactive pin ([a-z0-9_-]+) ")
RE_CAPTURE_REL = re.compile(r"capture release=([0-9a-f]+) tape=(\S+)")
RE_FIRST_ENV = re.compile(r"first envelope sha256 ([0-9a-f]{64})")
RE_FOLD_MS = re.compile(r"folded in (\d+) ms")

def compact_decision(obj):
    # Strip raw 32-byte arrays to hex strings to keep transport lean and exact.
    def conv(x):
        if isinstance(x, list) and len(x) == 32 and all(type(v) is int and 0 <= v <= 255 for v in x):
            return bytes(x).hex()
        if isinstance(x, list):
            return [conv(v) for v in x]
        if isinstance(x, dict):
            return {k: conv(v) for k, v in x.items()}
        return x
    return conv(obj)

def decode_listing_pair(pair):
    if isinstance(pair, list) and len(pair) == 2:
        try:
            reg = bytes(pair[0]).decode("utf-8", errors="replace")
            code = bytes(pair[1]).decode("utf-8", errors="replace")
            return {"registry": reg, "code": code}
        except Exception:
            pass
    return {"registry": "", "code": str(pair)}

def read_state_file():
    p = OP / "desk-decisions.state.json"
    try:
        st = p.stat()
    except OSError:
        return None
    if state_cache["mtime"] == st.st_mtime_ns and state_cache["ino"] == st.st_ino:
        return state_cache["data"]
    raw = read_json(p)
    if not isinstance(raw, dict):
        return None
    src = raw.get("source") or {}
    if isinstance(src, dict):
        src = {
            k: (bytes(v).hex() if isinstance(v, list) and len(v) == 32 else v)
            for k, v in src.items()
        }
    rewards = []
    for item in raw.get("rewards") or []:
        if isinstance(item, list) and len(item) == 2 and isinstance(item[0], dict) and isinstance(item[1], dict):
            rewards.append({**item[0], **item[1]})
    slv = raw.get("sleeves") or {}
    pending = []
    if isinstance(slv, dict):
        for cid, info in (slv.get("pending_orders") or {}).items():
            if not isinstance(info, dict):
                continue
            lp = decode_listing_pair(info.get("listing"))
            acct = str(info.get("account") or "")
            import hashlib as _hl
            acct_hash = _hl.sha256(acct.encode()).hexdigest()[:8] if acct else ""
            pending.append({
                "client_order_id": info.get("client_order_id") or cid,
                "origin": info.get("origin"),
                "account_sha256_prefix": acct_hash,
                "registry": lp["registry"],
                "listing": lp["code"],
                "sleeve": info.get("sleeve"),
                "is_buy": info.get("is_buy"),
                "is_short_leg": info.get("is_short_leg"),
                "remaining_qty": info.get("remaining_qty"),
                "limit": info.get("limit"),
                "predicted_return": info.get("predicted_return"),
            })
        halted_map = slv.get("sleeves") or {}
    else:
        halted_map = {}
    parsed = {
        "schema": raw.get("schema"),
        "source": src,
        "digest": raw.get("digest"),
        "fills_count": len(raw.get("fills") or []),
        "rewards": rewards,
        "sleeves": halted_map,
        "pending_orders": pending,
    }
    state_cache.update(mtime=st.st_mtime_ns, ino=st.st_ino, data=parsed)
    return parsed

def read_systemd():
    try:
        out = subprocess.check_output(
            ["systemctl", "list-units", "semarb*", "--all", "--no-pager", "--plain", "--no-legend"],
            text=True, timeout=3, stderr=subprocess.DEVNULL
        )
        names = []
        for line in out.splitlines():
            parts = line.split()
            if len(parts) < 3:
                continue
            uid, _load, active = parts[0], parts[1], parts[2]
            if uid.startswith("semarb-recorder@") and active == "inactive":
                continue
            names.append(uid)
    except Exception:
        return []
    if not names:
        return []
    props = "Id,Description,Type,Result,LoadState,ActiveState,SubState,NRestarts,ExecMainPID,MemoryCurrent,MemoryMax,CPUUsageNSec,OOMScoreAdjust,AllowedCPUs,ActiveEnterTimestampMonotonic"
    try:
        raw = subprocess.check_output(
            ["systemctl", "show", *names, f"--property={props}", "--no-pager"],
            text=True, timeout=3, stderr=subprocess.DEVNULL
        )
    except Exception:
        return []
    units = []
    cur = {}
    for line in raw.splitlines():
        if not line.strip():
            if cur:
                units.append(cur)
                cur = {}
            continue
        if "=" in line:
            k, v = line.split("=", 1)
            cur[k] = v
    if cur:
        units.append(cur)
    return units

def read_procs():
    procs = {}
    try:
        out = subprocess.check_output(
            ["ps", "-eo", "pid=,pcpu=,pmem=,rss=,etimes=,comm="],
            text=True, timeout=2, stderr=subprocess.DEVNULL
        )
        for line in out.splitlines():
            parts = line.split(None, 5)
            if len(parts) < 6:
                continue
            pid = int(parts[0])
            procs[pid] = {
                "pid": pid,
                "pcpu": float(parts[1]),
                "pmem": float(parts[2]),
                "rss_kb": int(parts[3]),
                "etimes": int(parts[4]),
                "comm": parts[5].strip(),
            }
    except Exception:
        pass
    return procs

def read_host_metrics():
    global prev_cpu
    cpu_pct = None
    ncpu = os.cpu_count() or 1
    try:
        parts = read_text("/proc/stat").splitlines()[0].split()[1:]
        vals = [int(x) for x in parts[:8]]
        idle = vals[3] + vals[4]
        total = sum(vals)
        if prev_cpu is not None:
            dt = total - prev_cpu[0]
            di = idle - prev_cpu[1]
            if dt > 0:
                cpu_pct = round(100.0 * (dt - di) / dt, 1)
        prev_cpu = (total, idle)
    except Exception:
        pass
    mem = {}
    for line in read_text("/proc/meminfo").splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            toks = v.strip().split()
            if toks and toks[0].isdigit():
                mem[k] = int(toks[0]) * 1024
    load = None
    try:
        load = [round(x, 2) for x in os.getloadavg()]
    except OSError:
        pass
    disks = {}
    for label, p in [("data", "/data"), ("root", "/")]:
        try:
            sv = os.statvfs(p)
            total = sv.f_blocks * sv.f_frsize
            avail = sv.f_bavail * sv.f_frsize
            disks[label] = {"total_bytes": total, "avail_bytes": avail, "used_bytes": total - avail}
        except OSError:
            pass
    return {
        "ncpu": ncpu,
        "cpu_pct": cpu_pct,
        "loadavg": load,
        "mem_total_bytes": mem.get("MemTotal"),
        "mem_avail_bytes": mem.get("MemAvailable"),
        "disks": disks,
    }

def resolve_link(path):
    try:
        return os.path.basename(os.path.realpath(path))
    except OSError:
        return None

def step():
    global prev_ring, last_tape
    now_ms = time.time_ns() // 1_000_000
    env = parse_env(OP / "config/capture.env")
    cur_tape = env.get("SEMARB_TAPE", "")
    if last_tape is not None and cur_tape and cur_tape != last_tape:
        deferred_pins.clear()
    if cur_tape:
        last_tape = cur_tape
    sources = read_json(OP / "config/sources.json")
    mandate = read_json(OP / "config/mandate.json")

    lines, reset = t_decisions.read_lines()
    if reset:
        decisions.clear()
    for line in lines:
        if not line.strip():
            continue
        try:
            decisions.append(compact_decision(json.loads(line)))
        except ValueError:
            pass

    lines, reset = t_capture_err.read_lines()
    if reset:
        pools.clear()
        deferred_pins.clear()
        logs["capture"].clear()
    for line in lines:
        if "capture: pool " in line:
            try:
                j = json.loads(line.split("capture: pool ", 1)[1])
                key = f"{j.get('origin','')}|{j.get('account_sha256_prefix','')}|{j.get('asset','')}"
                pools[key] = j
            except ValueError:
                pass
        elif "reactive pin " in line and "deferred:" in line:
            m = RE_PIN.search(line)
            deferred_pins[m.group(1) if m else "unknown"] += 1
        elif line.strip():
            logs["capture"].append(line[:320])

    lines, reset = t_capture_log.read_lines()
    if reset:
        capture_meta.update(first_envelope_sha256=None, release=None, tape=None, ops_store=None, folded_ms=None)
    for line in lines:
        m = RE_CAPTURE_REL.search(line)
        if m:
            capture_meta["release"] = m.group(1)
            capture_meta["tape"] = m.group(2)
        m = RE_FIRST_ENV.search(line)
        if m:
            capture_meta["first_envelope_sha256"] = m.group(1)
        m = RE_FOLD_MS.search(line)
        if m:
            capture_meta["folded_ms"] = int(m.group(1))

    lines, reset = t_desk_err.read_lines()
    if reset:
        logs["desk"].clear()
    for line in lines:
        if line.strip():
            logs["desk"].append(line[:320])

    lines, reset = t_catalog_log.read_lines()
    if reset:
        logs["catalog"].clear()
        catalog_series.clear()
        catalog_state.update(receipt=None, stamp_ns=None, folded_ns=None)
    for line in lines:
        m = RE_CATALOG.search(line)
        if m:
            rec_n = int(m.group(1))
            st_ns = int(m.group(2))
            fd_ns = int(m.group(3))
            lag_s = round(max(0.0, (fd_ns - st_ns) / 1e9), 2)
            rate = None
            if catalog_state["receipt"] is not None and catalog_state["folded_ns"] is not None:
                dt = (fd_ns - catalog_state["folded_ns"]) / 1e9
                dr = rec_n - catalog_state["receipt"]
                if dt > 0.05 and dr >= 0:
                    rate = round(dr / dt, 1)
            catalog_state["receipt"] = rec_n
            catalog_state["stamp_ns"] = st_ns
            catalog_state["folded_ns"] = fd_ns
            catalog_series.append({"receipt": rec_n, "at": fd_ns // 1_000_000, "lagSec": lag_s, "rate": rate})
        if line.strip():
            logs["catalog"].append(line[:260])

    lines, _ = t_catalog_err.read_lines()
    for line in lines:
        if line.strip():
            logs["catalog"].append("ERR: " + line[:260])

    lines, reset = t_recorder_log.read_lines()
    if reset:
        logs["recorder"].clear()
        recorder_state.update(last_ledger=None, last_segment=None, archived_count=0)
    for line in lines:
        if line.startswith("archived "):
            fname = line.split(None, 1)[1].strip()
            recorder_state["archived_count"] += 1
            if fname.startswith("ledger_"):
                recorder_state["last_ledger"] = fname
            elif fname.startswith("seg_"):
                recorder_state["last_segment"] = fname
        if line.strip():
            logs["recorder"].append(line[:220])

    lines, reset = t_audit_log.read_lines()
    if reset:
        audit_rows.clear()
        logs["audit"].clear()
    for line in lines:
        if not line.strip():
            continue
        try:
            j = json.loads(line)
            import hashlib as _hl
            acct = str(j.get("account") or "")
            j["account_sha256_prefix"] = _hl.sha256(acct.encode()).hexdigest()[:8] if acct else ""
            j.pop("account", None)
            audit_rows.append(j)
            logs["audit"].append(json.dumps(j, separators=(",", ":"))[:260])
        except ValueError:
            pass

    lines, reset = t_checkpoint_err.read_lines()
    if reset:
        logs["checkpoint"].clear()
    for line in lines:
        if line.strip():
            logs["checkpoint"].append("ERR: " + line[:260])
    lines, _ = t_checkpoint_log.read_lines()
    for line in lines:
        if line.strip():
            logs["checkpoint"].append(line[:260])

    ring = read_ring_header(env.get("SEMARB_RING", ""))
    ring_rate = {"events_per_sec": None, "bytes_per_sec": None}
    if ring is not None:
        now_mono = time.monotonic()
        if prev_ring is not None and prev_ring["writer_ns"] == ring["writer_ns"]:
            dt = now_mono - prev_ring["t"]
            if dt > 0.2:
                dn = ring["next"] - prev_ring["next"]
                db = ring["head"] - prev_ring["head"]
                if dn >= 0:
                    ring_rate["events_per_sec"] = round(dn / dt, 1)
                if db >= 0:
                    ring_rate["bytes_per_sec"] = round(db / dt, 1)
        prev_ring = {"t": now_mono, "writer_ns": ring["writer_ns"], "next": ring["next"], "head": ring["head"]}
        ring.update(ring_rate)

    units = read_systemd()
    procs = read_procs()
    for u in units:
        pid = int(u.get("ExecMainPID") or 0)
        if pid and pid in procs:
            u["proc"] = procs[pid]

    tape_dir = env.get("SEMARB_TAPE", "")
    tape_stats = {"ledgers": 0, "segments": 0, "bytes": 0}
    seg_points = []
    if tape_dir and os.path.isdir(tape_dir):
        try:
            for entry in os.scandir(tape_dir):
                if entry.name.startswith("ledger_") and entry.name.endswith(".zst"):
                    st = entry.stat()
                    tape_stats["ledgers"] += 1
                    tape_stats["bytes"] += st.st_size
                elif entry.name.startswith("seg_") and entry.name.endswith(".zst"):
                    st = entry.stat()
                    tape_stats["segments"] += 1
                    tape_stats["bytes"] += st.st_size
                    seg_points.append((int(st.st_mtime * 1000), st.st_size))
        except OSError:
            pass

    seg_points.sort()
    tape_series = []
    cum = 0
    for i, (t_ms, sz) in enumerate(seg_points):
        cum += sz
        mb_min = None
        if i > 0:
            dt_m = (t_ms - seg_points[i - 1][0]) / 60000.0
            if dt_m > 0.05:
                mb_min = round((sz / (1024 * 1024)) / dt_m, 1)
        tape_series.append({"at": t_ms, "mbMin": mb_min, "cumMb": round(cum / (1024 * 1024), 1), "seg": i + 1})

    def downsample(arr, limit=72):
        n = len(arr)
        if n <= limit:
            return arr
        step_f = (n - 1) / (limit - 1)
        return [arr[round(i * step_f)] for i in range(limit)]

    hm_now = read_host_metrics()
    if ring is not None:
        ring_series.append({
            "at": now_ms,
            "next": ring["next"],
            "evSec": ring.get("events_per_sec"),
            "mbSec": round(ring["bytes_per_sec"] / (1024 * 1024), 2) if ring.get("bytes_per_sec") is not None else None,
            "cpuPct": hm_now.get("cpu_pct"),
        })

    frame = {
        "schema": 1,
        "at": now_ms,
        "host": os.uname().nodename,
        "release": {
            "current": resolve_link("/opt/semarb/current"),
            "decide": resolve_link("/opt/semarb/decide"),
            "release_sha256": env.get("SEMARB_RELEASE_SHA256"),
            "sources_sha256": env.get("SEMARB_SOURCES_SHA256"),
            "tape": tape_dir,
            "disk_floor_bytes": int(env["SEMARB_DISK_FLOOR_BYTES"]) if env.get("SEMARB_DISK_FLOOR_BYTES", "").isdigit() else None,
            "ops_carry": int(env["SEMARB_OPS_CARRY"]) if env.get("SEMARB_OPS_CARRY", "").isdigit() else None,
            "thread_cpus": env.get("SEMARB_THREAD_CPUS", ""),
            "mandate_configured": bool(env.get("SEMARB_MANDATE_ARGS")),
            "capture_meta": capture_meta,
            "tape_stats": tape_stats,
        },
        "mandate": mandate,
        "sources": sources,
        "ring": ring,
        "catalog": catalog_state,
        "recorder": recorder_state,
        "units": units,
        "host_metrics": hm_now,
        "pools": list(pools.values()),
        "deferred_pins": dict(deferred_pins),
        "decisions": list(decisions),
        "state": read_state_file(),
        "audit": list(audit_rows),
        "logs": {k: list(v) for k, v in logs.items()},
        "telemetry": {
            "catalogHistory": downsample(catalog_series, 72),
            "tapeHistory": downsample(tape_series, 56),
            "ringHistory": list(ring_series),
        },
    }
    sys.stdout.write(json.dumps(frame, separators=(",", ":"), allow_nan=False) + "\n")
    sys.stdout.flush()

# Prime initial CPU & ring baselines briefly so frame #1 carries live CPU% and ev/s.
read_host_metrics()
_init_env = parse_env(OP / "config/capture.env")
_init_ring = read_ring_header(_init_env.get("SEMARB_RING", ""))
if _init_ring is not None:
    prev_ring = {"t": time.monotonic(), "writer_ns": _init_ring["writer_ns"], "next": _init_ring["next"], "head": _init_ring["head"]}
time.sleep(0.22)

while True:
    t0 = time.monotonic()
    try:
        step()
    except BrokenPipeError:
        break
    except Exception as exc:
        sys.stderr.write(f"collector error: {exc}\n")
        sys.stderr.flush()
    rem = INTERVAL - (time.monotonic() - t0)
    if rem > 0:
        time.sleep(rem)
'''


def parse_semring2_header(raw: bytes) -> Row:
    """Parse an 88-byte SEMRING2 header, verifying magic and even seqlock."""
    if not isinstance(raw, (bytes, bytearray)) or len(raw) < SEMRING_HEADER_BYTES:
        raise ValueError("truncated SEMRING2 header")
    if raw[:8] != SEMRING_MAGIC:
        raise ValueError("invalid SEMRING2 magic")
    cap, writer, lock, head, nxt, wake, tail, tail_seq, front, preamble = struct.unpack(
        "<10Q", raw[8:88]
    )
    if lock & 1:
        raise ValueError("torn SEMRING2 seqlock")
    if cap < 4096 or cap % 8 != 0:
        raise ValueError("invalid SEMRING2 capacity")
    return dict(
        capacity=cap,
        writer_ns=writer,
        lock=lock,
        head=head,
        next=nxt,
        wake=wake & 0xFFFFFFFF,
        tail=tail,
        tail_seq=tail_seq,
        front=front,
        preamble=preamble,
    )


def hash_account_prefix(value: str | None) -> str:
    if not value:
        return ""
    return hashlib.sha256(str(value).encode("utf-8")).hexdigest()[:8]


def classify_refusal(reason: str) -> str:
    """Separate economic rejections from missing inputs and software/runtime blocks.

    Aligned with AGENTS.md & DECISION_ENGINE.md operating priority: never conflate an
    economic hold with a missing pool/term input or a software/runtime block.
    """
    low = reason.lower()
    if any(
        tok in low
        for tok in (
            "no funded pool",
            "no listing declaration",
            "missing_listing_terms",
            "missing_venue_terms",
            "no taker fee formula",
            "no identified fixing",
            "no full book",
            "resolves no price tick",
            "stated terms are no program",
            "nothing displayed",
            "not open for trading",
            "no authoritative route",
            "no fill law speaks",
            "no order of this kind has been labelled",
            "snapshot does not count",
        )
    ):
        return "input"
    if any(
        tok in low
        for tok in (
            "deadline_expired",
            "timeout",
            "budget",
            "compatible store",
            "error",
            "revoked",
            "failed",
            "refused:",
        )
    ):
        return "block"
    return "economic"


def _parse_rational(value: Any) -> Fraction | None:
    if not isinstance(value, str):
        return None
    text = value.strip()
    if not text:
        return None
    try:
        if "/" in text:
            n_s, d_s = text.split("/", 1)
            return Fraction(int(n_s), int(d_s))
        return Fraction(int(text), 1)
    except (ValueError, ZeroDivisionError):
        return None


def _format_fraction(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def parse_thread_cpus(spec: str) -> list[Row]:
    """Parse capture's SEMARB_THREAD_CPUS affinity string into structured core bindings."""
    out: list[Row] = []
    if not spec:
        return out
    for part in spec.split(";"):
        part = part.strip()
        if "=" not in part:
            continue
        role, cpu_str = part.split("=", 1)
        cpus: list[int] = []
        for token in cpu_str.split(","):
            token = token.strip()
            if "-" in token:
                a_s, b_s = token.split("-", 1)
                if a_s.isdigit() and b_s.isdigit():
                    cpus.extend(range(int(a_s), int(b_s) + 1))
            elif token.isdigit():
                cpus.append(int(token))
        out.append({"role": role.strip(), "spec": cpu_str.strip(), "cpus": sorted(set(cpus))})
    return out


def _feed_role(origin: str, signed_origins: set[str], broker_origin: str | None) -> str:
    if origin == broker_origin:
        return "Broker"
    if origin in signed_origins:
        return "Executable"
    if origin == "cloudflare_ntp":
        return "Clock"
    if origin in {"cftc", "cme", "ludlow", "nws", "twc", "bls", "sec"}:
        return "Primary"
    return "Observable"


def humanize_cause(cause: Any, fallback: str = "") -> str:
    """Turn structured Rust diagnostic causes into clean, exact human-readable summaries."""
    if isinstance(cause, dict):
        if "no_opening" in cause:
            unp = cause["no_opening"]
            n = len(unp.get("unplaced") or []) if isinstance(unp, dict) else 0
            return f"Missing inception opening statement ({n} unplaced)"
        if "statements_since_custody" in cause:
            return f"{cause['statements_since_custody']} statements since custody"
        parts = [f"{k.replace('_', ' ')}: {v}" for k, v in cause.items()]
        return "; ".join(parts)
    if isinstance(cause, str) and cause.strip():
        return cause.strip()
    if fallback:
        return fallback.replace("invalid:", "").replace("_", " ")
    return ""


def _extract_last_error(lines: list[str]) -> str | None:
    for line in reversed(lines):
        low = line.lower()
        if any(w in low for w in ("error", "no compatible store", "failed", "err", "refused", "blocked", "panic")):
            return line
    return lines[-1] if lines else None


_BALANCE_FIELDS = {"cash", "funds", "usdfundable", "usd_fundable", "usd fundable", "balance"}
_ACCOUNT_FIELDS = {"account", "account_id", "accountid", "account id", "account_sha256_prefix"}
_ACCOUNT_ROWS = {("pools",), ("audit",), ("state", "pendingOrders")}


def _protect(value: Any, balances: bool, path=()) -> Any:
    if isinstance(value, list):
        return [_protect(item, balances, path) for item in value]
    if isinstance(value, dict):
        clean = {}
        for key, item in value.items():
            field = key.casefold()
            if not balances and field in _BALANCE_FIELDS:
                clean[key] = None
            elif field in _ACCOUNT_FIELDS:
                # The normalizer already hashed these columns. Other account
                # fields, including ones in embedded JSON, are raw identifiers.
                prefix = key == "account_sha256_prefix" or (key == "account" and path in _ACCOUNT_ROWS)
                valid = (
                    isinstance(item, str)
                    and len(item) == 8
                    and all(c in "0123456789abcdef" for c in item)
                )
                clean[key if prefix else "account_sha256_prefix"] = (
                    item if prefix and valid else hash_account_prefix(item)
                )
            else:
                clean[key] = _protect(item, balances, (*path, key))
        return clean
    # Logs and diagnostics may themselves be serialized records. This must
    # also cover copies in alert subtitles and feed warnings, including partial lines.
    if isinstance(value, str) and (":" in value or "=" in value):
        if value.lstrip().startswith(("{", "[")):
            try:
                decoded = json.loads(value)
            except ValueError:
                pass
            else:
                clean = _protect(decoded, balances, ("log",))
                if clean == decoded:
                    return value
                return json.dumps(clean, separators=(",", ":"), allow_nan=False)
        fields = _ACCOUNT_FIELDS if balances else _ACCOUNT_FIELDS | _BALANCE_FIELDS
        text = value.casefold()
        for key in fields:
            if key in text and any(
                part.lstrip("\"' \t").startswith((":", "=")) for part in text.split(key)[1:]
            ):
                return "[private fields omitted]"
    return value


def normalize_probe_frame(raw: Row, *, balances: bool = False) -> Row:
    """Validate, enrich, classify, and enforce privacy boundaries on a probe-2 telemetry frame."""
    if not isinstance(raw, dict) or raw.get("schema") != 1:
        raise ValueError("invalid probe telemetry frame")
    at = int(raw["at"])
    if at <= 0:
        raise ValueError("invalid probe timestamp")

    ring = raw.get("ring")
    ring_next = int(ring["next"]) if isinstance(ring, dict) and ring.get("next") is not None else 0
    ring_tail = int(ring["tail_seq"]) if isinstance(ring, dict) and ring.get("tail_seq") is not None else 0

    release = raw.get("release") or {}
    mandate = raw.get("mandate") or {}
    sources_doc = raw.get("sources") or {}
    units_raw = raw.get("units") or []
    pools_raw = raw.get("pools") or []
    decisions_raw = raw.get("decisions") or []
    audit_raw = raw.get("audit") or []
    state_raw = raw.get("state") or None
    logs_raw = raw.get("logs") or {}
    catalog = raw.get("catalog") or {}
    recorder = raw.get("recorder") or {}
    deferred_pins = raw.get("deferred_pins") or {}
    host_metrics = raw.get("host_metrics") or {}

    # 1. Normalize pools with strict exact-rational bankroll roll-up & privacy redaction.
    usd_fundable_sum = Fraction(0, 1)
    usd_fundable_count = 0
    pools_clean: list[Row] = []
    for idx, p in enumerate(
        sorted(
            pools_raw,
            key=lambda x: (
                str(x.get("origin") or ""),
                0 if x.get("asset") == "USD" else 1,
                str(x.get("asset") or ""),
                str(x.get("account_sha256_prefix") or ""),
            ),
        ),
        1,
    ):
        now_obj = p.get("now") or {}
        fig_obj = p.get("figures") or {}
        funding_fig = fig_obj.get("funding") if isinstance(fig_obj, dict) else None
        raw_funds = funding_fig.get("funds") if isinstance(funding_fig, dict) else None
        cons = now_obj.get("conservation")
        cons_label = (
            cons
            if isinstance(cons, str)
            else (
                "rejected:" + str(cons.get("rejected"))
                if isinstance(cons, dict) and "rejected" in cons
                else str(cons or "unknown")
            )
        )
        fundable = bool(now_obj.get("fundable"))
        funding_state = now_obj.get("funding")
        if isinstance(funding_state, dict):
            funding_label = ", ".join(f"{k}:{v}" for k, v in funding_state.items())
        else:
            funding_label = str(funding_state or "")
        cause = now_obj.get("cause") or fig_obj.get("cause")
        cause_str = json.dumps(cause, sort_keys=True) if isinstance(cause, dict) else (str(cause) if cause else "")
        cause_human = humanize_cause(cause, funding_label if not fundable else "")

        if fundable and cons_label == "established" and p.get("asset") == "USD":
            frac = _parse_rational(raw_funds)
            if frac is not None:
                usd_fundable_sum += frac
                usd_fundable_count += 1

        acct_prefix = str(p.get("account_sha256_prefix") or "")
        if not acct_prefix and p.get("account"):
            acct_prefix = hash_account_prefix(p.get("account"))

        pools_clean.append(
            dict(
                id=idx,
                origin=str(p.get("origin") or ""),
                account=acct_prefix,
                asset=str(p.get("asset") or ""),
                cut=int(p.get("cut") or 0),
                conservation=cons_label,
                conserved=cons_label == "established",
                fundable=fundable,
                fundingStatus=funding_label,
                cause=cause_str,
                causeSummary=cause_human,
                funds=raw_funds,
            )
        )

    # 2. Normalize decisions & classify refusals.
    decisions_clean: list[Row] = []
    for row in decisions_raw:
        if not isinstance(row, dict) or not isinstance(row.get("decision"), dict):
            continue
        d = row["decision"]
        timing = row.get("timing") or {}
        stages = timing.get("menu_stages") or {}
        sent_list = []
        for s in row.get("sent") or []:
            reply = s.get("reply")
            if isinstance(reply, dict) and "Err" in reply:
                sent_list.append({"id": str(s.get("id") or ""), "ok": False, "reply": str(reply["Err"])})
            elif isinstance(reply, dict) and "Ok" in reply:
                sent_list.append({"id": str(s.get("id") or ""), "ok": True, "reply": str(reply["Ok"])})
            else:
                sent_list.append({"id": str(s.get("id") or ""), "ok": False, "reply": str(reply)})

        rec = row.get("recorded")
        recorded_label = (
            str(rec["Ok"])
            if isinstance(rec, dict) and "Ok" in rec
            else (f"Err: {rec['Err']}" if isinstance(rec, dict) and "Err" in rec else str(rec or ""))
        )

        refusals_map = d.get("refusals") or {}
        refusal_rows = []
        bucket_totals = {"economic": 0, "input": 0, "block": 0}
        for reason, cnt in sorted(refusals_map.items(), key=lambda kv: (-int(kv[1]), kv[0])):
            n = int(cnt)
            b = classify_refusal(reason)
            bucket_totals[b] += n
            refusal_rows.append({"reason": reason, "count": n, "bucket": b})

        econ = d.get("economics") or {}
        selected_clean = []
        for sel in econ.get("selected") or []:
            selected_clean.append(
                dict(
                    column=sel.get("column"),
                    exposureSeconds=sel.get("exposure_seconds"),
                    creditDueSeconds=sel.get("credit_due_seconds"),
                    filledReleaseSeconds=sel.get("filled_release_seconds"),
                    legs=[
                        dict(
                            origin=str(leg.get("origin") or ""),
                            listing=str(leg.get("listing") or ""),
                            buys=bool(leg.get("buys_listing")),
                            closing=bool(leg.get("closing")),
                            limit=leg.get("limit"),
                            quantity=leg.get("quantity"),
                        )
                        for leg in (sel.get("legs") or [])
                    ],
                )
            )

        t_menus = float(timing.get("menus") or 0.0)
        t_credal = float(timing.get("credal") or 0.0)
        t_searches = float(timing.get("searches") or 0.0)
        t_decide = float(timing.get("decide") or 0.0)
        t_total = round(t_menus + t_credal + t_searches + t_decide, 4)

        at_ns_raw = d.get("at_ns")
        try:
            at_ms = int(at_ns_raw) // 1_000_000
        except (TypeError, ValueError):
            at_ms = at

        decisions_clean.append(
            dict(
                cut=int(d.get("cut") or 0),
                at=at_ms,
                atNs=str(at_ns_raw or ""),
                chain=str(d.get("chain") or ""),
                menu=str(d.get("menu") or ""),
                cash=d.get("cash"),
                tier=d.get("tier"),
                chosen=d.get("chosen"),
                holding=d.get("holding"),
                sameLawLower=d.get("same_law_lower"),
                portfolioUpper=d.get("portfolio_upper"),
                precision=d.get("precision"),
                ratePerSecond=d.get("rate_per_second"),
                rounds=int(d.get("rounds") or 0),
                searchInterrupted=bool(d.get("search_interrupted")),
                scopes=int(d.get("scopes") or 0),
                scopesKept=int(timing.get("scopes_kept") or 0),
                columnsTotal=int(d.get("columns_total") or 0),
                credalRows=int(d.get("credal_rows") or 0),
                acts=d.get("acts") or [],
                orders=d.get("orders") or [],
                authorizations=d.get("authorizations") or [],
                sent=sent_list,
                recorded=recorded_label,
                economics=dict(
                    entriesByVenue=econ.get("entries_by_venue") or {},
                    pricedByEngine=econ.get("priced_by_engine") or {},
                    pricedIncentiveOrders=int(econ.get("priced_incentive_orders") or 0),
                    newReserveUsd=econ.get("new_reserve_usd"),
                    latestReuseSeconds=econ.get("latest_declared_reuse_seconds"),
                    netLowerUsd=econ.get("modeled_discounted_net_lower_usd"),
                    netLowerUsdPerHour=econ.get("modeled_discounted_net_lower_usd_per_exposure_hour"),
                    selected=selected_clean,
                ),
                systemOne=d.get("system_one") or {},
                fillLaws=d.get("fill_laws") or {},
                observation=d.get("observation") or {},
                rewards=d.get("rewards") or {},
                zstar=d.get("zstar") or {},
                sleeves=d.get("sleeves") or {},
                evidence=d.get("evidence") or {},
                refusals=refusal_rows,
                refusalBuckets=bucket_totals,
                timing=dict(
                    total=t_total,
                    menus=round(t_menus, 4),
                    credal=round(t_credal, 4),
                    searches=round(t_searches, 4),
                    decide=round(t_decide, 4),
                    books=round(float(stages.get("books") or 0.0), 4),
                    scopes=round(float(stages.get("scopes") or 0.0), 4),
                    inventory=round(float(stages.get("inventory") or 0.0), 4),
                    coupling=round(float(stages.get("coupling") or 0.0), 4),
                ),
            )
        )

    latest_decision = decisions_clean[-1] if decisions_clean else None

    # 3. Normalize systemd units & processes.
    units_clean: list[Row] = []
    for u in units_raw:
        uid = str(u.get("Id") or "")
        proc = u.get("proc") or {}
        mem_cur = int(u["MemoryCurrent"]) if str(u.get("MemoryCurrent", "")).isdigit() else None
        if mem_cur is not None and mem_cur > (1 << 60):
            mem_cur = None
        mem_max = int(u["MemoryMax"]) if str(u.get("MemoryMax", "")).isdigit() else None
        if mem_max is not None and mem_max > (1 << 60):
            mem_max = None
        restarts = int(u["NRestarts"]) if str(u.get("NRestarts", "")).isdigit() else 0
        units_clean.append(
            dict(
                id=uid,
                short=uid.removeprefix("semarb-").removesuffix(".service"),
                description=str(u.get("Description") or ""),
                unitType=str(u.get("Type") or ""),
                unitResult=str(u.get("Result") or ""),
                active=str(u.get("ActiveState") or "unknown"),
                sub=str(u.get("SubState") or "unknown"),
                restarts=restarts,
                pid=int(u["ExecMainPID"]) if str(u.get("ExecMainPID", "")).isdigit() else 0,
                memBytes=mem_cur,
                memMaxBytes=mem_max,
                oom=str(u.get("OOMScoreAdjust") or ""),
                allowedCpus=str(u.get("AllowedCPUs") or ""),
                pcpu=proc.get("pcpu"),
                rssBytes=(int(proc["rss_kb"]) * 1024) if proc.get("rss_kb") is not None else mem_cur,
                uptimeSec=proc.get("etimes"),
            )
        )

    # 4. Normalize 16-feed universe matrix.
    signed_origins = {
        str(entry.get("origin"))
        for entry in (sources_doc.get("signed") or [])
        if isinstance(entry, dict) and entry.get("origin")
    }
    broker_doc = sources_doc.get("broker") if isinstance(sources_doc.get("broker"), dict) else {}
    broker_origin = broker_doc.get("origin")
    hosts_map = sources_doc.get("hosts") if isinstance(sources_doc.get("hosts"), dict) else {}
    acting_set = set(mandate.get("acting") or [])

    all_origins = sorted(
        set(sources_doc.get("public") or [])
        | signed_origins
        | ({broker_origin} if broker_origin else set())
        | {p["origin"] for p in pools_clean if p["origin"]}
    )
    cap_logs = logs_raw.get("capture") or []
    feeds_clean: list[Row] = []
    for origin in all_origins:
        role = _feed_role(origin, signed_origins, broker_origin)
        opools = [p for p in pools_clean if p["origin"] == origin]
        ofund = [p for p in opools if p["fundable"]]
        owarns = [
            l for l in cap_logs
            if origin in l.lower() and any(w in l.lower() for w in ("error", "403", "blocked", "failed", "disconnect"))
        ]
        # Count refusals mentioning this origin in latest decision
        oref = 0
        if latest_decision:
            for r in latest_decision["refusals"]:
                if f"({origin})" in r["reason"].lower():
                    oref += r["count"]
        feeds_clean.append(
            dict(
                origin=origin,
                role=role,
                authenticated=(origin in signed_origins or origin == broker_origin),
                acting=(origin in acting_set),
                host=hosts_map.get(origin) or (broker_doc.get("gateway") if origin == broker_origin else ""),
                pools=len(opools),
                fundablePools=len(ofund),
                deferredPins=int(deferred_pins.get(origin) or 0),
                refusals=oref,
                lastWarning=owarns[-1] if owarns else None,
            )
        )

    # 5. Normalize order-audit rows (strictly hashed account prefixes).
    audit_clean: list[Row] = []
    for row in audit_raw:
        if not isinstance(row, dict):
            continue
        prefix = str(row.get("account_sha256_prefix") or "")
        if not prefix and row.get("account"):
            prefix = hash_account_prefix(row.get("account"))
        audit_clean.append(
            dict(
                intent=int(row.get("intent") or 0),
                origin=str(row.get("origin") or ""),
                account=prefix,
                clientOrderId=str(row.get("client_order_id") or ""),
                verdict=str(row.get("verdict") or "unknown"),
                reason=row.get("reason"),
            )
        )

    # 6. Normalize state.json (redacting raw accounts if somehow present).
    state_clean = None
    if isinstance(state_raw, dict):
        pending_clean = []
        for po in state_raw.get("pending_orders") or []:
            if not isinstance(po, dict):
                continue
            prefix = str(po.get("account_sha256_prefix") or "")
            if not prefix and po.get("account"):
                prefix = hash_account_prefix(po.get("account"))
            pending_clean.append(
                dict(
                    clientOrderId=str(po.get("client_order_id") or ""),
                    origin=str(po.get("origin") or ""),
                    account=prefix,
                    registry=str(po.get("registry") or ""),
                    listing=str(po.get("listing") or ""),
                    sleeve=str(po.get("sleeve") or ""),
                    isBuy=bool(po.get("is_buy")),
                    isShortLeg=bool(po.get("is_short_leg")),
                    remainingQty=po.get("remaining_qty"),
                    limit=po.get("limit"),
                    predictedReturn=po.get("predicted_return"),
                )
            )
        state_clean = dict(
            schema=state_raw.get("schema"),
            source=state_raw.get("source") or {},
            digest=state_raw.get("digest"),
            fillsCount=int(state_raw.get("fills_count") or 0),
            rewards=state_raw.get("rewards") or [],
            sleeves=state_raw.get("sleeves") or {},
            pendingOrders=pending_clean,
        )

    # 7. Compute Pipeline Lag Metrics (anti-stall visibility per DECISION_ENGINE.md §2).
    # Guard against tape rollover where catalog.log still holds the prior tape's higher receipt.
    cat_receipt = catalog.get("receipt")
    cat_rollover = bool(ring_next and cat_receipt is not None and int(cat_receipt) > ring_next)
    cat_lag_events = (
        (ring_next - int(cat_receipt))
        if (ring_next and cat_receipt is not None and not cat_rollover)
        else None
    )
    cat_fold_sec = (
        round((int(catalog["folded_ns"]) - int(catalog["stamp_ns"])) / 1e9, 2)
        if catalog.get("folded_ns") and catalog.get("stamp_ns") and not cat_rollover
        else None
    )
    dec_cut = latest_decision["cut"] if latest_decision else None
    dec_lag_events = (
        (ring_next - int(dec_cut))
        if (ring_next and dec_cut is not None and ring_next >= int(dec_cut))
        else None
    )

    # 8. Synthesize Priority-Ranked Triage Alerts directly from real evidence.
    alerts: list[Row] = []
    desk_unit = next((u for u in units_clean if u["id"] == "semarb-desk.service"), None)
    cap_unit = next((u for u in units_clean if u["id"] == "semarb-capture.service"), None)
    chk_unit = next((u for u in units_clean if u["id"] == "semarb-checkpoint.service"), None)

    if cap_unit and cap_unit["active"] != "active":
        alerts.append(
            dict(
                severity="critical",
                code="capture_down",
                title="Capture service not active",
                subtitle=f"{cap_unit['active']} / {cap_unit['sub']} · restarts {cap_unit['restarts']}",
                metric=cap_unit["sub"].upper(),
                action="unit:semarb-capture.service",
            )
        )
    if desk_unit and (desk_unit["active"] != "active" or desk_unit["sub"] != "running"):
        err_hint = _extract_last_error(logs_raw.get("desk") or []) or desk_unit["sub"]
        alerts.append(
            dict(
                severity="critical",
                code="desk_loop",
                title="Decision engine down / restarting",
                subtitle=err_hint[:96],
                metric=f"RESTART #{desk_unit['restarts']}" if desk_unit["restarts"] else desk_unit["sub"].upper(),
                action="unit:semarb-desk.service",
            )
        )
    if latest_decision:
        refused_sent = [s for s in latest_decision["sent"] if not s["ok"]]
        if refused_sent:
            sample_err = refused_sent[0]["reply"]
            alerts.append(
                dict(
                    severity="critical",
                    code="sent_refused",
                    title="Order submissions refused",
                    subtitle=sample_err[:96],
                    metric=f"{len(refused_sent)} / {len(latest_decision['sent'])}",
                    action="tab:1",
                )
            )
        if latest_decision["searchInterrupted"]:
            alerts.append(
                dict(
                    severity="warn",
                    code="search_budget",
                    title="Optimizer search budget interrupted",
                    subtitle=f"Cut {latest_decision['cut']:,} · {latest_decision['columnsTotal']:,} cols",
                    metric=f"{latest_decision['timing']['searches']:.1f}s",
                    action="decision:" + str(len(decisions_clean) - 1),
                )
            )
        halted_sleeves = (latest_decision["sleeves"] or {}).get("halted") or []
        if halted_sleeves:
            alerts.append(
                dict(
                    severity="critical",
                    code="sleeves_halted",
                    title="Sleeves halted by test-martingale",
                    subtitle=", ".join(str(x) for x in halted_sleeves),
                    metric=str(len(halted_sleeves)),
                    action="tab:5",
                )
            )

    blocked_acting = [p for p in pools_clean if p["origin"] in acting_set and not p["fundable"]]
    if blocked_acting:
        by_org = sorted({p["origin"] for p in blocked_acting})
        alerts.append(
            dict(
                severity="warn",
                code="pools_unfundable",
                title=f"Unfundable pools ({', '.join(by_org)})",
                subtitle=(blocked_acting[0]["causeSummary"] or blocked_acting[0]["cause"] or blocked_acting[0]["fundingStatus"])[:96],
                metric="1 POOL" if len(blocked_acting) == 1 else f"{len(blocked_acting)} POOLS",
                action="tab:2",
            )
        )

    if cat_lag_events is not None and cat_lag_events > 250_000:
        alerts.append(
            dict(
                severity="warn",
                code="catalog_lag",
                title="Catalog plane behind capture ring",
                subtitle=f"Carried {cat_receipt:,} vs ring {ring_next:,}"
                + (f" · fold {cat_fold_sec:.0f}s" if cat_fold_sec is not None else ""),
                metric=f"-{cat_lag_events / 1e6:.2f}M" if cat_lag_events >= 1e6 else f"-{cat_lag_events // 1000}k",
                action="stage:catalog",
            )
        )

    if chk_unit and chk_unit["active"] == "failed":
        alerts.append(
            dict(
                severity="warn",
                code="checkpoint_failed",
                title="Ops checkpoint service failed",
                subtitle=(_extract_last_error(logs_raw.get("checkpoint") or []) or "semarb-checkpoint.service failed")[:96],
                metric="FAILED",
                action="unit:semarb-checkpoint.service",
            )
        )

    audit_bad = [a for a in audit_clean if a["verdict"] != "supported" or a["reason"]]
    if audit_bad:
        alerts.append(
            dict(
                severity="warn",
                code="audit_mismatch",
                title="Order-audit mismatch detected",
                subtitle=(audit_bad[-1]["reason"] or audit_bad[-1]["verdict"])[:96],
                metric=f"{len(audit_bad)} / {len(audit_clean)}",
                action="tab:3",
            )
        )

    disk_data = (host_metrics.get("disks") or {}).get("data") or {}
    disk_floor = release.get("disk_floor_bytes") or 0
    if disk_data.get("avail_bytes") is not None and disk_floor and disk_data["avail_bytes"] < disk_floor * 2:
        alerts.append(
            dict(
                severity="critical" if disk_data["avail_bytes"] <= disk_floor * 1.2 else "warn",
                code="disk_floor",
                title="/data disk approaching floor",
                subtitle=f"{disk_data['avail_bytes'] / (1024**3):.1f} GiB free vs {disk_floor / (1024**3):.1f} GiB floor",
                metric=f"{disk_data['avail_bytes'] / (1024**3):.1f}G",
                action="lens:4",
            )
        )

    for feed in feeds_clean:
        if feed["lastWarning"] and "403" in feed["lastWarning"]:
            alerts.append(
                dict(
                    severity="info",
                    code=f"feed_403_{feed['origin']}",
                    title=f"{feed['origin'].upper()} governing source blocked",
                    subtitle=feed["lastWarning"][:96],
                    metric="HTTP 403",
                    action="feed:" + feed["origin"],
                )
            )

    # Order alerts: critical -> warn -> info
    sev_rank = {"critical": 0, "warn": 1, "info": 2}
    alerts.sort(key=lambda a: sev_rank.get(a["severity"], 9))

    # Build canonical normalized snapshot.
    payload: Row = dict(
        mode="ashburn",
        at=at,
        cut=str(ring_next or (dec_cut or 0)),
        host=str(raw.get("host") or DEFAULT_HOST),
        balances=balances,
        release=dict(
            current=release.get("current"),
            decide=release.get("decide"),
            releaseSha256=release.get("release_sha256"),
            sourcesSha256=release.get("sources_sha256"),
            tape=release.get("tape"),
            diskFloorBytes=release.get("disk_floor_bytes"),
            opsCarry=release.get("ops_carry"),
            threadCpus=parse_thread_cpus(release.get("thread_cpus") or ""),
            mandateConfigured=bool(release.get("mandate_configured")),
            captureMeta=release.get("capture_meta") or {},
            tapeStats=release.get("tape_stats") or {},
        ),
        mandate=dict(
            said=mandate.get("said"),
            at=mandate.get("at"),
            givenIn=mandate.get("given_in"),
            acting=mandate.get("acting") or [],
            tape=mandate.get("tape"),
            tapeSha256=mandate.get("tape_sha256"),
        )
        if mandate
        else None,
        ring=dict(
            capacity=ring.get("capacity") if ring else None,
            writerNs=ring.get("writer_ns") if ring else None,
            head=ring.get("head") if ring else None,
            next=ring_next,
            tail=ring.get("tail") if ring else None,
            tailSeq=ring_tail,
            retainedEvents=(ring_next - ring_tail) if ring and ring_next >= ring_tail else 0,
            usedBytes=(ring["head"] - ring["tail"]) if ring and ring.get("head") is not None and ring.get("tail") is not None else 0,
            eventsPerSec=ring.get("events_per_sec") if ring else None,
            bytesPerSec=ring.get("bytes_per_sec") if ring else None,
        )
        if ring
        else None,
        pipeline=dict(
            feedsTotal=len(feeds_clean),
            feedsActing=len(acting_set),
            ringNext=ring_next,
            catalogReceipt=cat_receipt,
            catalogLagEvents=cat_lag_events,
            catalogFoldSec=cat_fold_sec,
            decisionCut=dec_cut,
            decisionLagEvents=dec_lag_events,
            auditTotal=len(audit_clean),
            auditSupported=sum(1 for a in audit_clean if a["verdict"] == "supported" and not a["reason"]),
            recorderLastLedger=recorder.get("last_ledger"),
            recorderLastSegment=recorder.get("last_segment"),
            recorderArchivedCount=int(recorder.get("archived_count") or 0),
        ),
        bankroll=dict(
            usdFundable=_format_fraction(usd_fundable_sum),
            usdFundablePools=usd_fundable_count,
            poolsTotal=len(pools_clean),
            poolsFundable=sum(1 for p in pools_clean if p["fundable"]),
            poolsConserved=sum(1 for p in pools_clean if p["conserved"]),
        ),
        units=units_clean,
        hostMetrics=host_metrics,
        feeds=feeds_clean,
        pools=pools_clean,
        decisions=decisions_clean,
        state=state_clean,
        audit=audit_clean,
        alerts=alerts,
        deferredPins=deferred_pins,
        logs=logs_raw,
        telemetry=raw.get("telemetry") or {"catalogHistory": [], "tapeHistory": [], "ringHistory": []},
        # Shared Session metadata keys (keeps Session.publish unified across modes):
        resourceCount=latest_decision["scopes"] if latest_decision else 0,
        candidates=latest_decision["columnsTotal"] if latest_decision else 0,
        orders=latest_decision["orders"] if latest_decision else [],
        selectedDeclarations=len(latest_decision["acts"]) if latest_decision else 0,
        admitted=bool(
            desk_unit
            and desk_unit["active"] == "active"
            and desk_unit["sub"] == "running"
            and latest_decision is not None
            and not any(not s["ok"] for s in latest_decision["sent"])
        ),
    )

    return project_probe_snapshot(payload, balances=balances)


def project_probe_snapshot(snapshot: Row, *, balances: bool = False) -> Row:
    """Apply the same privacy boundary to new frames, opened files and downloads.

    Compute the digest over what the user actually sees. Browser exports used to
    include transient session fields, and can have rounded 64-bit timestamps.
    """
    if type(snapshot.get("balances")) is not bool:
        raise ValueError("missing snapshot privacy mode")
    reveal = balances and snapshot["balances"]
    payload = _protect(snapshot, reveal)
    for key in ("id", "run", "digest"):
        payload.pop(key, None)
    payload["balances"] = reveal
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    ).hexdigest()
    payload["digest"] = digest
    return payload


def build_ssh_command(
    *,
    host: str = DEFAULT_HOST,
    project: str = DEFAULT_PROJECT,
    zone: str = DEFAULT_ZONE,
    ssh_target: str | None = None,
    interval: float = DEFAULT_INTERVAL,
) -> list[str]:
    remote = f"sudo python3 -u - {interval:.2f}"
    if ssh_target:
        return [
            "ssh",
            "-o",
            "BatchMode=yes",
            "-o",
            "ConnectTimeout=10",
            "-o",
            "ServerAliveInterval=15",
            "-o",
            "ServerAliveCountMax=3",
            ssh_target,
            remote,
        ]
    return [
        "gcloud",
        "compute",
        "ssh",
        host,
        "--project",
        project,
        "--zone",
        zone,
        "--quiet",
        "--ssh-flag=-oBatchMode=yes",
        "--ssh-flag=-oConnectTimeout=10",
        "--ssh-flag=-oServerAliveInterval=15",
        "--ssh-flag=-oServerAliveCountMax=3",
        "--command",
        remote,
    ]


def stream_probe(
    session,
    stop: threading.Event,
    *,
    balances: bool = False,
    host: str = DEFAULT_HOST,
    project: str = DEFAULT_PROJECT,
    zone: str = DEFAULT_ZONE,
    ssh_target: str | None = None,
    interval: float = DEFAULT_INTERVAL,
) -> None:
    """Run one persistent read-only SSH collector to probe-2 and publish immutable snapshots."""
    cmd = build_ssh_command(
        host=host,
        project=project,
        zone=zone,
        ssh_target=ssh_target,
        interval=interval,
    )
    run_label = f"ashburn:{ssh_target or host}"
    session.status("Connecting to probe-2")
    with subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as proc:
        assert proc.stdin is not None and proc.stdout is not None

        def killer():
            stop.wait()
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.kill()

        watcher = threading.Thread(target=killer, daemon=True)
        watcher.start()
        try:
            proc.stdin.write(REMOTE_COLLECTOR.encode("utf-8"))
            proc.stdin.close()
            for raw_line in proc.stdout:
                if stop.is_set():
                    break
                text = raw_line.decode("utf-8", errors="replace").strip()
                if not text or not text.startswith("{"):
                    continue
                frame = json.loads(text)
                normalized = normalize_probe_frame(frame, balances=balances)
                tape_name = (normalized["release"].get("tape") or run_label).rsplit("/", 1)[-1]
                rel_sha = (normalized["release"].get("current") or "")[:8]
                session.publish(f"{tape_name}:{rel_sha}", normalized)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.kill()
