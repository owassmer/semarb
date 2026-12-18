"""Assess the current writer and its recorded decisions under the release lock."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def latest(path):
    """Read the two most recent complete rows, including a partial tail as a write barrier."""
    with path.open("rb") as log:
        offset = log.seek(0, os.SEEK_END)
        chunks = []
        missing = 3
        while offset and missing > 0:
            length = min(offset, 65536)
            offset -= length
            log.seek(offset)
            chunk = log.read(length)
            missing -= chunk.count(b"\n")
            chunks.append(chunk)
    lines = b"".join(reversed(chunks)).rsplit(b"\n", 3)
    return [json.loads(line) for line in lines[-3:-1]], bool(lines[-1])


def grant_status(row):
    """Match proposed IDs to custody's complete alternatives and local socket reservations."""
    decision = row["decision"]
    grants = decision.get("authorizations", [])
    ids = [grant["client_order_id"] for grant in grants]
    if (len(set(ids)) != len(ids) or sorted(ids) != sorted(decision["orders"])
            or any(not identity for identity in ids)
            or any(grant["cut"] != decision["cut"] for grant in grants)):
        raise ValueError("ambiguous order authorization")
    ack = (row.get("preparation") or {}).get("Ok")
    unavailable = row.get("unavailable_columns", {})
    if ack is None:
        if unavailable:
            raise ValueError("socket failures without custody readiness")
        return dict.fromkeys(ids, "unconfirmed")
    ready, failed = set(ack["ready"]), set(ack["failed"])
    binding = ack["binding"]
    owner = binding["owner"]
    if (set(row["preparation"]) != {"Ok"} or row["recorded"].get("Ok") != f'recorded:{ack["seq"]}'
            or not decision["cut"] <= ack["seq"] < ack["through"]
            or owner["run"] != decision["evidence"]["market"]["run"]
            or owner["epoch"] != binding["policy"]["owner_epoch"] or owner["epoch"] >= ack["seq"]
            or not ready or len(ready) != len(ack["ready"]) or ready & failed
            or ack["orders"] != len(ids) or ready | failed != set(ids)):
        raise ValueError("custody readiness differs from decision")
    columns = {}
    result = {}
    for grant in grants:
        key = grant["client_order_id"]
        column = str(grant["alternative"])
        admitted = key in ready
        if columns.setdefault(column, admitted) != admitted:
            raise ValueError("partial custody readiness for an alternative")
        if not admitted:
            result[key] = "refused"
        elif column in unavailable:
            result[key] = "unavailable"
        elif row.get("published_ns") is None:
            result[key] = "unpublished"
        else:
            result[key] = "authorized"
    if any(not columns.get(column) for column in unavailable):
        raise ValueError("unavailable socket outside custody readiness")
    return result


def decision_outcome(row):
    decision = row["decision"]
    if decision["search_interrupted"]:
        return "search_interrupted"
    if decision.get("chosen") is None or decision.get("holding") is None:
        return "no_comparison"
    if not decision.get("columns_total"):
        return "empty_menu"
    published = row.get("published_ns")
    if published is None:
        return "publication_unverified"
    read = decision["evidence"]["market"]["monotonic_ns"]
    if published < read:
        return "clock_error"
    try:
        statuses = grant_status(row)
    except (KeyError, ValueError, TypeError):
        return "authorization_mismatch"
    if any(state != "authorized" for state in statuses.values()):
        return "preparation_incomplete"
    if any(grant["expires_monotonic_ns"] <= published for grant in decision["authorizations"]):
        return "expired_at_publication"
    if published - read >= 1_000_000_000:
        return "late_comparison"
    return "compared"


def follows(previous, previous_receipt, decision, receipt):
    """A new market or clock read can legitimately reuse a custody prefix."""
    before = previous["evidence"]["market"]
    after = decision["evidence"]["market"]
    if (after["run"] != before["run"] or receipt <= previous_receipt
            or decision["cut"] < previous["cut"]):
        return False
    if "end" in before and after.get("begin") != before["end"]:
        return False
    if after.get("end", 0) < after.get("begin", 0):
        return False
    if "monotonic_ns" in before:
        if after.get("monotonic_ns", -1) < before["monotonic_ns"]:
            return False
    return (decision["cut"] > previous["cut"]
            or after.get("end", 0) > before.get("end", 0)
            or after.get("monotonic_ns", 0) > before.get("monotonic_ns", 0))


# Health is whether the writer works: it is running, on this tape, and records a continuous chain
# of decisions. What those decisions are worth (each row's outcome, from search_interrupted to
# compared) is reported beside it and never makes a working writer unhealthy, so neither a
# release that would make decisions better nor the health unit waits on decisions being good.
# A process in one of these states is broken, whatever its decisions are worth.
BROKEN = frozenset({"tape_changed", "custody_unavailable", "clock_error", "recording_failed",
                    "invalid_receipt", "discontinuous", "decision_error", "authorization_mismatch"})


def assess(rows, started_ns, now_ns):
    """A recorded hold counts. A rejected decision or a receipt from a prior process cannot.
    How long the writer has gone without a decision is no verdict: a search or a checkpoint
    write can take minutes, and no clock here knows how fast decisions should come."""
    progress = []
    previous = None
    for row in rows:
        decision = row.get("decision", {})
        market = decision.get("evidence", {}).get("market")
        if not market:
            progress.clear()
            continue
        when = market["monotonic_ns"]
        if when < started_ns:
            continue
        if when > now_ns or (row.get("published_ns") or 0) > now_ns:
            return "clock_error", None
        reply = row["recorded"].get("Ok", "")
        if not reply.startswith("recorded:"):
            return "recording_failed", None
        receipt = int(reply.split(":")[1])
        cut = decision["cut"]
        if receipt < cut:
            return "invalid_receipt", None
        if progress and not follows(previous, progress[-1]["receipt"], decision, receipt):
            return "discontinuous", None
        previous = decision
        # fast::unchanged also records a row on timeout or without an
        # executable comparison. Only funded() supplies both valuations.
        outcome = decision_outcome(row)
        # A publication before its read, or custody readiness that contradicts the decision,
        # is a fault in the record itself, not a verdict on the market.
        if outcome in ("clock_error", "authorization_mismatch"):
            return outcome, None
        progress.append(dict(run=market["run"], cut=cut, receipt=receipt, read_ns=when,
                             outcome=outcome, rounds=decision["rounds"]))
    last = progress[-1] if progress else None
    if rows and not rows[-1].get("decision", {}).get("evidence", {}).get("market"):
        return "decision_error", None
    if len(progress) < 2:
        return "starting", last
    return "advancing", last


# The desk unit's instances (semarb-desk@.service): one writes, the other is idle or a standby.
INSTANCES = ("semarb-desk@a", "semarb-desk@b")


def enabled_for_boot(unit):
    done = subprocess.run(["systemctl", "is-enabled", f"{unit}.service"], stdout=subprocess.PIPE, text=True)
    return done.stdout.strip() == "enabled"


def writer(tape, proc=Path("/proc"), enabled=enabled_for_boot):
    """The desk instance that owns the tape: the holder of decide's lock on the tape directory
    (decide/handoff.rs own(); capture locks a file inside it, not the directory), else the
    instance enabled for boot, which a handoff moves to the instance it promotes, else the first."""
    st = os.stat(tape)
    held = f"{os.major(st.st_dev):02x}:{os.minor(st.st_dev):02x}:{st.st_ino}"
    for line in (proc / "locks").read_text().splitlines():
        fields = line.split()
        if len(fields) < 6 or fields[1] != "FLOCK" or fields[5] != held:
            continue
        try:
            cgroup = (proc / fields[4] / "cgroup").read_text()
        except FileNotFoundError:
            continue
        for unit in INSTANCES:
            if f"/{unit}.service" in cgroup:
                return unit
    for unit in INSTANCES:
        if enabled(unit):
            return unit
    return INSTANCES[0]


def show(name):
    fields = ("MainPID", "ActiveState", "ExecMainStartTimestampMonotonic", "NRestarts")
    out = subprocess.check_output(["systemctl", "show", name, "--property=" + ",".join(fields)], text=True)
    return dict(line.split("=", 1) for line in out.splitlines())


def publication_rings_present(stem):
    """Match intake::ops::plane_ring for every ledger the decision reader follows."""
    return all(stem.with_suffix(suffix).is_file() for suffix in (".catalog.ring", ".custody.ring"))


def inspect_desk(root, tape):
    """What the writer is and what it has recorded. It reports; it never stops or restarts decide."""
    unit = writer(tape)
    desk = show(unit)
    capture = show("semarb-capture")
    status = dict(tape=str(tape), unit=unit, desk=desk, capture=capture)
    if any(s["ActiveState"] != "active" or s["MainPID"] == "0" for s in (desk, capture)):
        return dict(status, health="inactive")
    config = root / "config"
    env = dict(line.split("=", 1) for line in (config / "capture.env").read_text().splitlines())
    if env["SEMARB_TAPE"] != str(tape):
        return dict(status, health="tape_changed")
    mandate = (config / "mandate.json").read_bytes()
    if (not publication_rings_present(Path(env["SEMARB_RING"]))
            or json.loads(mandate)["tape"] != str(tape)
            or hashlib.sha256(mandate).hexdigest() not in env["SEMARB_MANDATE_ARGS"]
            or not all((tape / name).is_socket() for name in ("decisions", "submissions"))):
        return dict(status, health="custody_unavailable")
    report = root / "desk-decisions.jsonl"
    rows, _ = latest(report) if report.exists() else ([], False)
    # Rust tape time includes suspend. systemd start timestamps exclude it.
    now = time.clock_gettime_ns(time.CLOCK_BOOTTIME)
    started = max(int(s["ExecMainStartTimestampMonotonic"]) for s in (desk, capture))
    started_ns = started * 1000 + now - time.monotonic_ns()
    health, last = assess(rows, started_ns, now)
    status.update(health=health, outcome=last["outcome"] if last else None, last=last,
                  uptime_s=(now - started_ns) / 1e9)
    if rows and "decision" in rows[-1]:
        stamp = rows[-1]["decision"]["evidence"]["market"]["wall_ns"]
        status["last_decision_read_utc_ns"] = stamp
    if last:
        status["age_s"] = (now - last["read_ns"]) / 1e9
    return status


def main():
    tape = Path(sys.argv[1])
    root = tape.parent
    with (root / "release.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        status = inspect_desk(root, tape)
        status["available"] = status["health"] == "advancing"
        print(json.dumps(status), flush=True)
        if status["health"] != "advancing":
            sys.exit(1)


if __name__ == "__main__":
    main()
