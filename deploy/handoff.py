"""ExecReload for the decision unit. Warm within the unit, then move MAINPID."""
import fcntl
import json
import os
from pathlib import Path
import select
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time


def main_pid(unit):
    return int(subprocess.check_output(["systemctl", "show", unit, "-p", "MainPID", "--value"]))


def transfer(unit, incumbent, child, conn, tape, checkpoint):
    pid, _, _ = struct.unpack("3i", conn.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12))
    if pid != child.pid:
        raise RuntimeError("unexpected standby peer")
    conn.settimeout(240)
    with conn.makefile("rb") as channel:
        ready = json.loads(channel.readline())
    with (tape / "decision-publish.lock").open("a") as barrier:
        fcntl.flock(barrier, fcntl.LOCK_EX | fcntl.LOCK_NB)
        state = json.loads(checkpoint.read_bytes())
        if ready["digest"] != state["digest"] or ready["cut"] < state["source"]["cut"]:
            raise RuntimeError("checkpoint advanced during warmup")
        old = os.pidfd_open(incumbent)
        try:
            if main_pid(unit) != incumbent or child.poll() is not None:
                raise RuntimeError("decision writer changed during warmup")
            # A synchronous notification keeps the new process in this unit
            # when the old one exits. Never grant before the old PID is gone.
            subprocess.run(["systemd-notify", f"--pid={child.pid}"], check=True, timeout=10)
            if main_pid(unit) != child.pid:
                raise RuntimeError("manager refused standby ownership")
            signal.pidfd_send_signal(old, signal.SIGTERM)
            if not select.select([old], [], [], 10)[0]:
                raise RuntimeError("incumbent has not exited")
            conn.settimeout(10)
            conn.sendall(b"+")
            if conn.recv(1) != b"+":
                raise RuntimeError("standby rejected the final checkpoint")
        finally:
            os.close(old)


def reload_desk(unit, incumbent, binary, tape, ring, report):
    checkpoint = report.with_suffix(".state.json")
    # The incumbent must already participate in the ownership protocol.
    test = os.open(tape, os.O_RDONLY)
    try:
        fcntl.flock(test, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        pass
    else:
        raise RuntimeError("incumbent does not own the tape")
    finally:
        os.close(test)
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    limit = (group / "memory.max").read_text().strip()
    # Warming shares the incumbent's cgroup. Keep at least the observed
    # high water mark available for the process that owns execution.
    reserve = int((group / "memory.peak").read_text())
    def headroom():
        if limit != "max" and int((group / "memory.current").read_text()) + reserve >= int(limit):
            raise RuntimeError("insufficient decision memory for a second replica")
    headroom()
    with tempfile.TemporaryDirectory(dir="/run") as scratch, socket.socket(socket.AF_UNIX) as server:
        endpoint = str(Path(scratch) / "standby")
        server.bind(endpoint)
        server.listen(1)
        server.settimeout(1)
        child = subprocess.Popen([str(binary), "live", "--tape", str(tape), "--ring", str(ring),
                                  "--report", str(report), "--standby", endpoint])
        try:
            deadline = time.monotonic() + 240
            while child.poll() is None and time.monotonic() < deadline:
                try:
                    conn, _ = server.accept()
                except TimeoutError:
                    continue
                with conn:
                    while not select.select([conn], [], [], 0.25)[0]:
                        headroom()
                        if time.monotonic() >= deadline:
                            raise TimeoutError("replica did not reach the live frontier")
                    transfer(unit, incumbent, child, conn, tape, checkpoint)
                return
            raise RuntimeError("standby exited or failed to connect")
        except BaseException:
            if child.poll() is None:
                child.kill()
            child.wait()
            raise


if __name__ == "__main__":
    unit, pid, binary, tape, ring, report = sys.argv[1:]
    reload_desk(unit, int(pid), Path(binary), Path(tape), Path(ring), Path(report))
