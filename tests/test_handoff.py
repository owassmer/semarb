"""A warm handoff moves the tape to a standby desk instance or leaves the writer exactly as it was.

The processes here are real: a writer holding the tape directory's lock, and a standby speaking
decide's side of the protocol (decide/handoff.rs). Only systemd is stood in for, by a manager that
starts and stops those processes the way the desk template's instances are started and stopped.
"""
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "deploy"))
import handoff  # noqa: E402

linux = pytest.mark.skipif(not sys.platform.startswith("linux"), reason="SO_PEERCRED and pidfd are Linux's")

WRITER = """
import fcntl, os, sys, time
fd = os.open(sys.argv[1], os.O_RDONLY)
fcntl.flock(fd, fcntl.LOCK_EX)
time.sleep(600)
"""

# decide's side (handoff.rs): state the checkpoint it read, wait for the grant, take the tape lock
# once the writer is gone, check the checkpoint is still the one it read, and confirm.
STANDBY = """
import fcntl, json, os, socket, sys, time
endpoint, tape, checkpoint, behavior = sys.argv[1:]
if behavior == "die":
    os._exit(137)
state = json.loads(open(checkpoint).read())
digest = "stale" if behavior == "stale" else state["digest"]
s = socket.socket(socket.AF_UNIX)
s.connect(endpoint)
s.sendall((json.dumps({"cut": state["source"]["cut"], "digest": digest}) + "\\n").encode())
if s.recv(1) != b"+":
    sys.exit(3)
fd = os.open(tape, os.O_RDONLY)
fcntl.flock(fd, fcntl.LOCK_EX)
if json.loads(open(checkpoint).read())["digest"] != digest:
    sys.exit(4)
s.sendall(b"+")
time.sleep(600)
"""


class Manager:
    """systemd as the handoff uses it: instances started, stopped, enabled and disabled, the
    runtime drop-in read at start, and each one's main process."""

    def __init__(self, root, tape, checkpoint, behavior="ok"):
        self.runtime = root / "run/systemd/system"
        self.runtime.mkdir(parents=True)
        # A Unix socket's path is at most 108 bytes; pytest's directories can be longer.
        self.sockets = Path(tempfile.mkdtemp(prefix="ho", dir="/tmp"))
        self.tape, self.checkpoint, self.behavior = tape, checkpoint, behavior
        self.processes, self.calls, self.oom = {}, [], {}

    def main_pid(self, unit):
        process = self.processes.get(unit)
        return process.pid if process is not None and process.poll() is None else 0

    def set_oom(self, pid, score):
        self.oom[pid] = score

    def run(self, *argv, timeout=None):
        self.calls.append(argv)
        unit = argv[-1].removesuffix(".service")
        if argv[0] == "start":
            conf = (self.runtime / f"{unit}.service.d" / "standby.conf").read_text()
            assert "OOMScoreAdjust=1000" in conf and "Restart=no" in conf
            endpoint = conf.split("--standby ", 1)[1].split('"', 1)[0]
            self.processes[unit] = subprocess.Popen(
                [sys.executable, "-c", STANDBY, endpoint, str(self.tape), str(self.checkpoint), self.behavior])
            time.sleep(0.2)
        elif argv[0] == "stop":
            process = self.processes.get(unit)
            if process is not None and process.poll() is None:
                process.terminate()
                if "--no-block" not in argv:
                    process.wait()

    def writer(self, unit):
        self.processes[unit] = subprocess.Popen([sys.executable, "-c", WRITER, str(self.tape)])
        time.sleep(0.2)

    def close(self):
        for process in self.processes.values():
            if process.poll() is None:
                process.kill()
                process.wait()


@pytest.fixture
def desk(tmp_path):
    tape = tmp_path / "tape"
    tape.mkdir()
    report = tmp_path / "desk-decisions.jsonl"
    checkpoint = report.with_suffix(".state.json")
    checkpoint.write_text(json.dumps({"digest": "d1", "source": {"cut": 5}}))

    def manager(behavior="ok"):
        made = Manager(tmp_path / behavior, tape, checkpoint, behavior)
        managers.append(made)
        return made

    managers = []
    yield tape, report, manager
    for made in managers:
        made.close()


def handed(manager, writer, standby, tape, report):
    handoff.warm(manager, writer, standby, tape, report, deadline_s=20, sockets=manager.sockets)


@linux
def test_two_handoffs_in_a_row_each_move_the_tape_to_the_other_instance(desk):
    tape, report, manager = desk
    systemd = manager()
    systemd.writer("semarb-desk@a")
    first = systemd.main_pid("semarb-desk@a")
    handed(systemd, "semarb-desk@a", "semarb-desk@b", tape, report)
    second = systemd.main_pid("semarb-desk@b")
    assert systemd.main_pid("semarb-desk@a") == 0 and second != 0 and second != first
    assert systemd.oom == {second: 900}
    assert ("enable", "semarb-desk@b.service") in systemd.calls
    assert ("disable", "semarb-desk@a.service") in systemd.calls
    assert not list(systemd.runtime.rglob("standby.conf"))
    # The writer this left is a standby's incumbent next time.
    handed(systemd, "semarb-desk@b", "semarb-desk@a", tape, report)
    third = systemd.main_pid("semarb-desk@a")
    assert systemd.main_pid("semarb-desk@b") == 0 and third not in (0, second)
    assert systemd.oom[third] == 900


@linux
@pytest.mark.parametrize("behavior, why", [("die", "exited"), ("stale", "checkpoint advanced")])
def test_a_standby_that_fails_is_stopped_and_the_writer_keeps_the_tape(desk, behavior, why):
    tape, report, manager = desk
    systemd = manager(behavior)
    systemd.writer("semarb-desk@a")
    writer = systemd.main_pid("semarb-desk@a")
    with pytest.raises(RuntimeError, match=why):
        handed(systemd, "semarb-desk@a", "semarb-desk@b", tape, report)
    assert systemd.main_pid("semarb-desk@a") == writer
    assert systemd.main_pid("semarb-desk@b") == 0
    assert ("stop", "semarb-desk@b.service") in systemd.calls
    assert not any(call[0] == "stop" and "semarb-desk@a" in call[-1] for call in systemd.calls)
    assert not any(call[0] in ("enable", "disable") for call in systemd.calls)
    assert not list(systemd.runtime.rglob("standby.conf"))
    assert systemd.oom == {}


def test_the_standby_is_bounded_by_its_own_instance_not_predicted_by_the_writers():
    source = Path(handoff.__file__).read_text()
    for gone in ("memory.peak", "memory.current", "systemd-notify", "headroom"):
        assert gone not in source
    assert handoff.STANDBY_OOM == 1000 > handoff.WRITER_OOM == 900
    assert "OOMScoreAdjust={STANDBY_OOM}" in source and "Restart=no" in source
