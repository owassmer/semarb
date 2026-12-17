"""Stack evidence from a stalled decide, taken before any restart replaces the process."""
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "deploy"))
import desk_health  # noqa: E402


def test_a_dump_names_the_process_and_why_and_keeps_only_the_newest(tmp_path):
    calls = []

    def run(command, stdout, **kwargs):
        calls.append(command)
        stdout.write("Thread 1 (LWP 7) \"decide\":\n#0 desk::decide::prepare_at\n")
        return subprocess.CompletedProcess(command, 0)

    clock = iter(range(1_000_000, 1_000_000 + 60 * 120, 60))
    paths = [desk_health.dump_stacks(tmp_path, 7, "stalled", run=run, now=lambda: next(clock))
             for _ in range(desk_health.STACKS_KEPT + 5)]
    assert calls[0][:3] == ["gdb", "-p", "7"] and "thread apply all bt 60" in calls[0]
    kept = sorted((tmp_path / desk_health.STACKS).glob("*.txt"))
    assert len(kept) == desk_health.STACKS_KEPT
    assert Path(paths[-1]) in kept and Path(paths[0]) not in kept
    assert "prepare_at" in Path(paths[-1]).read_text()


def test_a_failed_debugger_still_leaves_a_record(tmp_path):
    def run(command, **kwargs):
        raise subprocess.TimeoutExpired(command, 90)

    path = Path(desk_health.dump_stacks(tmp_path, 9, "restart", run=run))
    assert "stack dump failed" in path.read_text()


def test_a_recent_dump_of_the_same_process_is_not_repeated(tmp_path):
    desk_health.dump_stacks(tmp_path, 11, "stalled", run=lambda c, stdout, **k: None)
    assert desk_health.dumped_since(tmp_path, 11, desk_health.STACK_EVERY_S)
    assert not desk_health.dumped_since(tmp_path, 12, desk_health.STACK_EVERY_S)


def test_every_restart_dumps_stacks_first():
    source = Path(desk_health.__file__).read_text()
    restart = source.index('subprocess.run(["systemctl", "try-restart", unit]')
    assert source.rindex('dump_stacks(root, desk["MainPID"], "restart")', 0, restart) > 0


def test_the_newest_heartbeat_is_read_from_decides_stderr(tmp_path):
    err = tmp_path / "desk.err"
    assert desk_health.latest_heartbeat(err) is None
    err.write_text('decide live: attached\n{"heartbeat": {"cut": 5, "published": 9}}\n'
                   'menu_books {"cut": 5}\n{"heartbeat": {"cut": 7, "published": 9}}\nother\n')
    assert desk_health.latest_heartbeat(err)["cut"] == 7
    err.write_text('{"heartbeat": {"cut": 3}}\n{"heartbeat": torn')
    assert desk_health.latest_heartbeat(err)["cut"] == 3
    err.write_text('{"heartbeat": torn')
    assert desk_health.latest_heartbeat(err) is None


def interrupted(cut, receipt, when):
    # Recorded cut, recording receipt and CLOCK_BOOTTIME of the 164452Z tape, from a decide whose
    # every search ran past its authority window: it records, but compares nothing.
    return {"decision": {"cut": cut, "acts": [], "search_interrupted": True, "rounds": 0,
                         "chosen": None, "holding": None, "evidence": {"market": {
        "run": 1797353112188909723, "monotonic_ns": when}}},
        "recorded": {"Ok": f"recorded:{receipt}"}}


STARTED, NOW, LIMIT = 2459962558000, 2482594225505, 120_000_000_000


def test_a_process_recording_a_continuous_chain_is_advancing_whatever_its_decisions_are_worth():
    rows = [interrupted(84097, 805962, 2467374400939), interrupted(336577, 6061301, 2482594225504)]
    health, last = desk_health.assess(rows, STARTED, NOW, LIMIT)
    assert (health, last["outcome"]) == ("advancing", "search_interrupted")


def test_a_broken_chain_is_broken_and_no_decision_outcome_is():
    first = interrupted(84097, 805962, 2467374400939)
    second = interrupted(336577, 6061301, 2482594225504)
    assert desk_health.assess([second, first], STARTED, NOW, LIMIT)[0] in desk_health.BROKEN
    second["recorded"] = {"Err": "closed"}
    assert desk_health.assess([first, second], STARTED, NOW, LIMIT)[0] in desk_health.BROKEN
    outcomes = {"search_interrupted", "no_comparison", "empty_menu", "publication_unverified",
                "preparation_incomplete", "expired_at_publication", "late_comparison", "compared"}
    assert not outcomes & desk_health.BROKEN
    assert not {"starting", "stalled", "advancing"} & desk_health.BROKEN


def test_a_decide_deploy_is_refused_only_for_a_broken_process():
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "deploy"))
    import release  # noqa: E402
    assert "status['health'] in health['BROKEN']" in release.DESK
    assert "'discontinuous', 'invalid_receipt'" not in release.DESK


def test_a_decide_still_taking_publications_is_never_restarted():
    # Its heartbeat position is part of the identity that must stay unchanged for a whole
    # interval before a restart, so every advance starts the observation over.
    source = Path(desk_health.__file__).read_text()
    observed = source.index('identity = [Path("/proc/sys/kernel/random/boot_id")')
    assert 'beat.get("cut") if beat else None]' in source[observed:observed + 400]
    assert source.index('beat = latest_heartbeat(root / "desk.err")') < observed


def test_the_writer_is_the_desk_instance_holding_the_tape_directorys_lock(tmp_path):
    tape = tmp_path / "tape"
    tape.mkdir()
    st = os.stat(tape)
    held = f"{os.major(st.st_dev):02x}:{os.minor(st.st_dev):02x}:{st.st_ino}"
    proc = tmp_path / "proc"
    for pid, unit in ((41, "semarb-capture.service"), (42, "semarb-desk@b.service"), (43, "semarb-desk@a.service")):
        (proc / str(pid)).mkdir(parents=True)
        (proc / str(pid) / "cgroup").write_text(f"0::/system.slice/{unit}\n")
    # Capture locks its own LOCK file; a waiter (->) holds nothing.
    (proc / "locks").write_text(f"1: FLOCK  ADVISORY  WRITE 41 {held}9 0 EOF\n"
                                f"2: FLOCK  ADVISORY  WRITE 42 {held} 0 EOF\n"
                                f"2: -> FLOCK  ADVISORY  WRITE 43 {held} 0 EOF\n")
    assert desk_health.writer(tape, proc=proc, enabled=lambda unit: False) == "semarb-desk@b"
    # Nobody holds it (the desk is down): the instance enabled for boot, else the first.
    (proc / "locks").write_text("")
    assert desk_health.writer(tape, proc=proc, enabled=lambda unit: unit == "semarb-desk@b") == "semarb-desk@b"
    assert desk_health.writer(tape, proc=proc, enabled=lambda unit: False) == "semarb-desk@a"
