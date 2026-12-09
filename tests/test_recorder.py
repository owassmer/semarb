"""Supervise a rollout through gate approval, receipt, publication and process retirement."""

import importlib.util
import json
from pathlib import Path
import signal
from types import SimpleNamespace

import pytest


def load_recorder():
    file = Path(__file__).resolve().parents[1] / ".agents" / "tools" / "recorder.py"
    spec = importlib.util.spec_from_file_location("recorder", file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.mark.parametrize("outcome", ["gate rejected", "candidate exited", "receipt"])
def test_old_run_stays_until_a_gated_replacement_has_taken_a_cut(tmp_path, monkeypatch, outcome):
    recorder = load_recorder()
    old, new = "a" * 40, "b" * 40
    config = tmp_path / "recording.json"
    config.write_text(json.dumps({"root": str(tmp_path), "revision": old, "clients": [11, 12]}))
    clock = 0
    events = []
    handlers = {}

    class Process:
        def __init__(self, status):
            self.status = status

        def poll(self):
            return self.status()

        @property
        def returncode(self):
            return self.poll()

    class Run:
        def __init__(self, settings, client, *, candidate):
            self.config = settings
            self.revision = settings["revision"]
            self.tape = self.revision
            self.client = client
            self.candidate = candidate
            self.began = clock
            events.append(("start", self.revision, client))
            self.capture = Process(lambda: None)
            self.desk = Process(self.desk_status)

        def desk_status(self):
            if self.candidate and outcome == "candidate exited" and clock >= 3:
                return 1
            return None

        def tend_desk(self, now):
            pass

        def ready_cut(self):
            if self.candidate and outcome == "receipt" and clock >= 3:
                events.append(("read", self.revision, 42))
                return 42
            return None

        def stop(self):
            events.append(("stop", self.revision, json.loads(config.read_text())["revision"]))

    def gate(_root, revision):
        assert revision == new
        return Process(lambda: 1 if outcome == "gate rejected" else 0)

    def sleep(_seconds):
        nonlocal clock
        clock += 1
        if clock == 2:
            assert json.loads(config.read_text())["revision"] == old
            assert all(event[0] != "stop" for event in events)
        if clock == 5:
            handlers[signal.SIGTERM]()

    monkeypatch.setattr(recorder, "Run", Run)
    monkeypatch.setattr(recorder, "git", lambda *_: new)
    monkeypatch.setattr(recorder, "build_in_background", gate)
    monkeypatch.setattr(recorder, "say", lambda _message: None)
    monkeypatch.setattr(recorder.signal, "signal", handlers.__setitem__)
    monkeypatch.setattr(recorder.subprocess, "Popen", lambda *_: SimpleNamespace(terminate=lambda: None))
    monkeypatch.setattr(recorder.time, "monotonic", lambda: clock)
    monkeypatch.setattr(recorder.time, "sleep", sleep)

    recorder.supervise(config)

    expected = [("start", old, 11)]
    if outcome == "receipt":
        expected += [
            ("start", new, 12), ("read", new, 42), ("stop", old, new), ("stop", new, new),
        ]
    elif outcome == "candidate exited":
        expected += [("start", new, 12), ("stop", new, old), ("stop", old, old)]
    else:
        expected += [("stop", old, old)]
    assert events == expected


def test_ready_requires_a_marked_cut_from_a_living_pair(tmp_path):
    recorder = load_recorder()
    run = object.__new__(recorder.Run)
    run.ready_file = tmp_path / "desk.ready"
    run.capture = SimpleNamespace(poll=lambda: None)
    run.desk = SimpleNamespace(poll=lambda: None)
    assert run.ready_cut() is None
    run.ready_file.write_text("starting")
    assert run.ready_cut() is None
    run.ready_file.write_text("41\n")
    assert run.ready_cut() == 42
    run.desk = SimpleNamespace(poll=lambda: 1)
    assert run.ready_cut() is None


@pytest.mark.parametrize("different", [None, "lean-toolchain", "lake-manifest.json"])
def test_release_can_share_only_matching_lean_dependencies(tmp_path, different):
    recorder = load_recorder()
    current, staged = tmp_path / "current", tmp_path / "staged"
    packages = current / "lean" / ".lake" / "packages"
    packages.mkdir(parents=True)
    (staged / "lean").mkdir(parents=True)
    for name in ("lean-toolchain", "lake-manifest.json"):
        (current / "lean" / name).write_text(name)
        (staged / "lean" / name).write_text("different" if name == different else name)

    recorder.share_lake_packages(current, staged)

    linked = staged / "lean" / ".lake" / "packages"
    if different is None:
        assert linked.is_symlink() and linked.resolve() == packages
    else:
        assert not linked.exists()
