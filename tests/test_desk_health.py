"""The desk health check: what it judges a writer by, and that it only ever reports."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "deploy"))
import desk_health  # noqa: E402


def interrupted(cut, receipt, when):
    # Recorded cut, recording receipt and CLOCK_BOOTTIME of the 164452Z tape, from a decide whose
    # every search ran past its authority window: it records, but compares nothing.
    return {"decision": {"cut": cut, "acts": [], "search_interrupted": True, "rounds": 0,
                         "chosen": None, "holding": None, "evidence": {"market": {
        "run": 1797353112188909723, "monotonic_ns": when}}},
        "recorded": {"Ok": f"recorded:{receipt}"}}


STARTED, NOW = 2459962558000, 2482594225505
# One day: far longer than any decision has taken.
DAY_NS = 86_400_000_000_000


def test_a_process_recording_a_continuous_chain_is_advancing_whatever_its_decisions_are_worth():
    rows = [interrupted(84097, 805962, 2467374400939), interrupted(336577, 6061301, 2482594225504)]
    health, last = desk_health.assess(rows, STARTED, NOW)
    assert (health, last["outcome"]) == ("advancing", "search_interrupted")


def test_a_broken_chain_is_broken_and_no_decision_outcome_is():
    first = interrupted(84097, 805962, 2467374400939)
    second = interrupted(336577, 6061301, 2482594225504)
    assert desk_health.assess([second, first], STARTED, NOW)[0] in desk_health.BROKEN
    second["recorded"] = {"Err": "closed"}
    assert desk_health.assess([first, second], STARTED, NOW)[0] in desk_health.BROKEN
    outcomes = {"search_interrupted", "no_comparison", "empty_menu", "publication_unverified",
                "preparation_incomplete", "expired_at_publication", "late_comparison", "compared"}
    assert not outcomes & desk_health.BROKEN
    assert not {"starting", "advancing"} & desk_health.BROKEN


def test_a_decide_deploy_is_refused_only_for_a_broken_process():
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "deploy"))
    import release  # noqa: E402
    assert "status['health'] in health['BROKEN']" in release.DESK
    assert "'discontinuous', 'invalid_receipt'" not in release.DESK


def test_time_since_the_last_decision_is_never_a_verdict():
    # A search can run for minutes and a checkpoint write for longer. How long the writer has
    # gone without a decision says nothing about whether it works.
    rows = [interrupted(84097, 805962, 2467374400939), interrupted(336577, 6061301, 2482594225504)]
    assert desk_health.assess(rows, STARTED, NOW + DAY_NS)[0] == "advancing"
    # A process that has recorded nothing yet is starting, however long it has run.
    assert desk_health.assess(rows, NOW, NOW + DAY_NS)[0] == "starting"
    assert desk_health.assess([], STARTED, NOW + DAY_NS)[0] == "starting"


def test_the_health_check_reports_and_never_restarts_or_stops_decide():
    source = Path(desk_health.__file__).read_text()
    for word in ("try-restart", '"restart"', '"stop"', '"kill"', "--recover", "stalled"):
        assert word not in source, word
    unit = (Path(__file__).resolve().parent.parent / "deploy/systemd/semarb-desk-health.service").read_text()
    assert "ExecStart=/usr/bin/python3 -IS /opt/semarb/current/desk_health.py ${SEMARB_TAPE}\n" in unit
    assert "--recover" not in unit and "recover" not in unit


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
