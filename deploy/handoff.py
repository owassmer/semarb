"""Move the tape to a standby desk instance warmed beside the writer, or leave the writer as it was.

The desk unit is a template, semarb-desk@.service, run as instance a or b, so each decide has a
cgroup and memory bound of its own and a standby can never take the writer's. The standby is the
idle instance, started with --standby under a runtime drop-in that also sets oom_score_adj 1000,
so under memory pressure the kernel takes it before the writer or capture, and no restart, so a
standby that dies stays dead. Ownership moves by decide's protocol (decide/handoff.rs): the
standby states the checkpoint it read; with the decision barrier held and that checkpoint still
the newest, the writer is stopped and must exit; only then is the standby told to take the tape
lock, which it confirms. The promoted instance then runs at the writer's oom_score_adj, starts at
boot in place of the old one, and keeps the template's restart policy. Any failure before the
writer stops stops the standby and changes nothing else.

Run by `release.py desk` as root on the desk: handoff.py WRITER STANDBY TAPE REPORT.
"""
import fcntl
import json
import os
from pathlib import Path
import select
import socket
import struct
import subprocess
import sys
import time

# How long a standby has to reach the live frontier and state its checkpoint.
DEADLINE_S = 240
# The writer's own oom_score_adj (semarb-desk@.service) and the standby's, above it.
WRITER_OOM, STANDBY_OOM = 900, 1000


class Systemd:
    """The manager, as the handoff uses it."""

    runtime = Path("/run/systemd/system")

    def run(self, *argv, timeout=None):
        subprocess.run(["systemctl", *argv], check=True, stdout=subprocess.DEVNULL, timeout=timeout)

    def main_pid(self, unit):
        return int(subprocess.check_output(["systemctl", "show", f"{unit}.service", "-p", "MainPID", "--value"]))

    def set_oom(self, pid, score):
        Path(f"/proc/{pid}/oom_score_adj").write_text(str(score))


def owns_tape(tape):
    """Whether a decision writer holds the tape directory's lock (handoff.rs own())."""
    test = os.open(tape, os.O_RDONLY)
    try:
        fcntl.flock(test, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    finally:
        os.close(test)
    return False


def transfer(systemd, writer, incumbent, standby, conn, tape, checkpoint, deadline):
    pid, _, _ = struct.unpack("3i", conn.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12))
    if pid != systemd.main_pid(standby):
        raise RuntimeError("unexpected standby peer")
    while not select.select([conn], [], [], 0.25)[0]:
        if systemd.main_pid(standby) != pid:
            raise RuntimeError("the standby exited before it was ready")
        if time.monotonic() >= deadline:
            raise RuntimeError("the standby did not reach the live frontier")
    conn.settimeout(10)
    with conn.makefile("rb") as channel:
        ready = json.loads(channel.readline())
    with (tape / "decision-publish.lock").open("a") as barrier:
        fcntl.flock(barrier, fcntl.LOCK_EX | fcntl.LOCK_NB)
        state = json.loads(checkpoint.read_bytes())
        if ready["digest"] != state["digest"] or ready["cut"] < state["source"]["cut"]:
            raise RuntimeError("checkpoint advanced during warmup")
        if systemd.main_pid(writer) != incumbent or systemd.main_pid(standby) != pid:
            raise RuntimeError("decision writer changed during warmup")
        old = os.pidfd_open(incumbent)
        try:
            # Never grant before the old writer is gone.
            systemd.run("stop", "--no-block", f"{writer}.service")
            if not select.select([old], [], [], 10)[0]:
                raise RuntimeError("incumbent has not exited")
        finally:
            os.close(old)
        conn.sendall(b"+")
        if conn.recv(1) != b"+":
            raise RuntimeError("standby rejected the final checkpoint")
    return pid


def warm(systemd, writer, standby, tape, report, deadline_s=DEADLINE_S, sockets=Path("/run/semarb")):
    tape = Path(tape)
    checkpoint = Path(report).with_suffix(".state.json")
    incumbent = systemd.main_pid(writer)
    if not incumbent:
        raise RuntimeError(f"{writer} is not running")
    if not owns_tape(tape):
        raise RuntimeError("incumbent does not own the tape")
    if systemd.main_pid(standby):
        raise RuntimeError(f"{standby} is already running")
    endpoint = sockets / f"{standby}.standby"
    conf = systemd.runtime / f"{standby}.service.d" / "standby.conf"
    conf.parent.mkdir(parents=True, exist_ok=True)
    conf.write_text(f'[Service]\nOOMScoreAdjust={STANDBY_OOM}\nRestart=no\n'
                    f'Environment="SEMARB_DESK_STANDBY=--standby {endpoint}"\n')
    endpoint.unlink(missing_ok=True)
    deadline = time.monotonic() + deadline_s
    with socket.socket(socket.AF_UNIX) as server:
        server.bind(str(endpoint))
        server.listen(1)
        server.settimeout(1)
        try:
            systemd.run("daemon-reload")
            systemd.run("start", f"{standby}.service", timeout=deadline_s)
            while True:
                if not systemd.main_pid(standby):
                    raise RuntimeError("the standby exited before it was ready")
                if time.monotonic() >= deadline:
                    raise RuntimeError("the standby did not reach the live frontier")
                try:
                    conn, _ = server.accept()
                except TimeoutError:
                    continue
                break
            with conn:
                promoted = transfer(systemd, writer, incumbent, standby, conn, tape, checkpoint, deadline)
        except BaseException:
            systemd.run("stop", f"{standby}.service")
            raise
        finally:
            conf.unlink(missing_ok=True)
            systemd.run("daemon-reload")
            endpoint.unlink(missing_ok=True)
    systemd.set_oom(promoted, WRITER_OOM)
    systemd.run("enable", f"{standby}.service")
    systemd.run("disable", f"{writer}.service")
    return promoted


if __name__ == "__main__":
    writer, standby, tape, report = sys.argv[1:]
    warm(Systemd(), writer, standby, Path(tape), Path(report))
