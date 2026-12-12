"""Supervise a rollout through gate approval, live frame check, publication and retirement."""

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


@pytest.mark.parametrize("outcome", [
    "gate rejected", "awaiting mark", "startup failed", "candidate exited", "pin failed", "receipt",
])
def test_old_run_stays_until_a_gated_replacement_has_taken_a_cut(tmp_path, monkeypatch, outcome):
    recorder = load_recorder()
    old, new = "a" * 40, "b" * 40
    config = tmp_path / "recording.json"
    old_flags = ["--server", "kalshi/old-book=wss.example"]
    new_flags = ["--host", "kalshi=external-api.kalshi.com", "--retain-segments", "32"]
    config.write_text(json.dumps({
        "root": str(tmp_path), "revision": old, "clients": [11, 12],
        "flags": old_flags, "next_flags": new_flags,
    }))
    clock = 0
    candidates = 0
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
            nonlocal candidates
            self.config = settings
            self.revision = settings["revision"]
            self.tape = self.revision
            self.client = client
            self.candidate = candidate
            self.began = clock
            if candidate:
                candidates += 1
                assert settings["flags"] == new_flags
                assert "next_flags" not in settings
                assert "catalog" not in settings
                if candidates == 1 and outcome == "startup failed":
                    events.append(("startup failed", self.revision, client))
                    raise OSError("temporary launch failure")
            else:
                assert settings["flags"] == old_flags
            events.append(("start", self.revision, client))
            self.capture = Process(self.capture_status)

        def capture_status(self):
            if self.candidate and outcome == "candidate exited" and candidates == 1 and clock > self.began:
                return 1
            return None

        def ready_cut(self):
            if self.candidate and outcome != "awaiting mark" and clock > self.began:
                events.append(("read", self.revision, 42))
                return 42
            return None

        def stop(self):
            events.append(("stop", self.revision, json.loads(config.read_text())["revision"]))

    def gate(_root, revision, config_path):
        assert revision == new
        assert config_path == config
        events.append(("gate", revision))
        return Process(lambda: 1 if outcome == "gate rejected" else 0)

    publish = recorder.publish

    def publish_pin(path, settings):
        if outcome == "pin failed" and ("pin failed", new) not in events:
            assert json.loads(path.read_text())["revision"] == old
            events.append(("pin failed", new))
            raise OSError("temporary pin failure")
        publish(path, settings)

    def sleep(_seconds):
        nonlocal clock
        clock += 1
        if clock == 2:
            assert json.loads(config.read_text())["revision"] == old
            assert all(event[0] != "stop" for event in events)
        if clock == 17:
            handlers[signal.SIGTERM]()

    monkeypatch.setattr(recorder, "Run", Run)
    monkeypatch.setattr(recorder, "git", lambda *_: new)
    monkeypatch.setattr(recorder, "build_in_background", gate)
    monkeypatch.setattr(recorder, "publish", publish_pin)
    monkeypatch.setattr(recorder, "say", lambda _message: None)
    monkeypatch.setattr(recorder.signal, "signal", handlers.__setitem__)
    monkeypatch.setattr(recorder.subprocess, "Popen", lambda *_: SimpleNamespace(terminate=lambda: None))
    monkeypatch.setattr(recorder.time, "monotonic", lambda: clock)
    monkeypatch.setattr(recorder.time, "sleep", sleep)

    recorder.supervise(config)

    expected = [("start", old, 11), ("gate", new)]
    if outcome == "startup failed":
        expected.append(("startup failed", new, 12))
    if outcome == "candidate exited":
        expected += [("start", new, 12), ("stop", new, old)]
    if outcome != "gate rejected":
        expected.append(("start", new, 12))
    if outcome == "pin failed":
        expected += [("read", new, 42), ("pin failed", new)]
    promoted = outcome not in ("gate rejected", "awaiting mark")
    if promoted:
        expected += [("read", new, 42), ("stop", old, new), ("stop", new, new)]
    elif outcome == "awaiting mark":
        expected += [("stop", new, old), ("stop", old, old)]
    else:
        expected.append(("stop", old, old))
    assert events == expected
    written = json.loads(config.read_text())
    assert written["flags"] == (new_flags if promoted else old_flags)
    assert ("next_flags" in written) is not promoted


def test_ready_requires_live_capture_zero_decode_errors_and_all_declared_streams_answered(tmp_path, monkeypatch):
    recorder = load_recorder()
    run = object.__new__(recorder.Run)
    run.root = tmp_path
    run.tape = tmp_path / "tape"
    run.config = {"desk": "desk"}
    run.capture = SimpleNamespace(poll=lambda: None)
    seen_cmds = []

    def fake_run(cmd, **_k):
        seen_cmds.append(cmd)
        # Tiny 6-record startup cut BEFORE declared streams answer MUST NOT promote!
        return SimpleNamespace(
            returncode=0,
            stdout="records=6 events=4 stepped=0 decode_errors=0 streams_answered=1/17 books=0\n",
        )

    monkeypatch.setattr(recorder.subprocess, "run", fake_run)
    assert run.ready_cut() is None
    assert run.reject_reason is None
    assert "--max-rolling" in seen_cmds[-1] and "5000" in seen_cmds[-1]

    # Candidate with decode_errors > 0 MUST NOT promote and must fail fast with reject_reason!
    monkeypatch.setattr(
        recorder.subprocess,
        "run",
        lambda *_a, **_k: SimpleNamespace(
            returncode=0,
            stdout="records=120 events=80 stepped=0 decode_errors=2 streams_answered=17/17 books=50\n",
        ),
    )
    assert run.ready_cut() is None
    assert run.reject_reason is not None and "decode_errors=2" in run.reject_reason

    # Candidate with 16/17 streams answered MUST wait until every declared stream answers!
    monkeypatch.setattr(
        recorder.subprocess,
        "run",
        lambda *_a, **_k: SimpleNamespace(
            returncode=0,
            stdout="records=5200 events=4000 stepped=0 decode_errors=0 streams_answered=16/17 books=50\n",
        ),
    )
    assert run.ready_cut() is None
    assert run.reject_reason is None

    # Candidate promotes ONLY once 17/17 declared streams answered cleanly with 0 decode errors!
    monkeypatch.setattr(
        recorder.subprocess,
        "run",
        lambda *_a, **_k: SimpleNamespace(
            returncode=0,
            stdout="records=5300 events=4200 stepped=0 decode_errors=0 streams_answered=17/17 books=120\n",
        ),
    )
    assert run.ready_cut() == 5300
    assert run.reject_reason is None

    # Legacy binary without streams_answered=X/Y MUST NOT promote at 6 records!
    monkeypatch.setattr(
        recorder.subprocess,
        "run",
        lambda *_a, **_k: SimpleNamespace(
            returncode=0,
            stdout="records=6 events=4 stepped=0 decode_errors=0\n",
        ),
    )
    assert run.ready_cut() is None

    run.capture = SimpleNamespace(poll=lambda: 1)
    assert run.ready_cut() is None


def test_recorder_strictly_refuses_word_flag_in_any_form(tmp_path):
    recorder = load_recorder()
    assert recorder.contains_word_flag(["--word", "/tmp/w.json"])
    assert recorder.contains_word_flag(["--word=/tmp/w.json"])
    assert not recorder.contains_word_flag(["--retain-segments", "32"])
    with pytest.raises(ValueError, match="information requests only"):
        recorder.Run(
            {
                "root": str(tmp_path),
                "tapes": str(tmp_path),
                "revision": "a" * 40,
                "flags": ["--word=/tmp/w.json"],
                "env_file": ".env",
                "capture": "capture",
            },
            11,
            candidate=False,
        )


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


def test_persistent_tape_and_auto_build_false(tmp_path, monkeypatch):
    recorder = load_recorder()
    persistent = tmp_path / "ibkr_live"
    config = tmp_path / "recording.json"
    rev = "c" * 40
    config.write_text(json.dumps({
        "root": str(tmp_path),
        "tapes": str(tmp_path),
        "persistent_tape": str(persistent),
        "auto_build": False,
        "env_file": ".env",
        "capture": "capture",
        "desk": "desk",
        "revision": rev,
        "clients": [11, 12],
        "flags": ["--public", "ibkr"],
    }))
    (tmp_path / ".env").write_text("")
    spawned = []
    monkeypatch.setattr(
        recorder.Run,
        "spawn",
        lambda self, kind, cmd, **opts: (
            spawned.append((kind, list(cmd))),
            SimpleNamespace(pid=1234, poll=lambda: None, returncode=None),
        )[1],
    )
    monkeypatch.setattr(recorder, "say", lambda _m: None)

    run1 = recorder.Run(json.loads(config.read_text()), 11, candidate=False)
    run2 = recorder.Run(json.loads(config.read_text()), 12, candidate=False)
    cand = recorder.Run(json.loads(config.read_text()), 12, candidate=True)

    assert run1.tape == persistent and run2.tape == persistent
    assert persistent.is_dir()
    assert cand.tape != persistent and cand.tape.name.startswith("tape_")

    # Verify auto_build=False never spawns background build workers.
    handlers = {}
    ticks = 0
    built = []

    def sleep(_s):
        nonlocal ticks
        ticks += 1
        if ticks >= 3:
            handlers[signal.SIGTERM]()

    class StubRun:
        def __init__(self, settings, client, *, candidate):
            self.config = settings
            self.revision = settings["revision"]
            self.tape = Path(settings["persistent_tape"])
            self.client = client
            self.candidate = candidate
            self.began = 0
            self.capture = SimpleNamespace(poll=lambda: None, returncode=0)

        def stop(self):
            pass

    monkeypatch.setattr(recorder, "Run", StubRun)
    monkeypatch.setattr(recorder, "build_in_background", lambda *a: built.append(a))
    monkeypatch.setattr(recorder, "git", lambda *_: "d" * 40)
    monkeypatch.setattr(recorder.signal, "signal", handlers.__setitem__)
    monkeypatch.setattr(recorder.subprocess, "Popen", lambda *_: SimpleNamespace(terminate=lambda: None))
    monkeypatch.setattr(recorder.time, "sleep", sleep)
    recorder.supervise(config)
    assert built == []

