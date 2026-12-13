"""Unit tests for the git-backed CI runner and client under .agents/tools/."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".agents" / "tools"


def _load(name: str):
    path = TOOLS / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_parse_nextest_log_extracts_failures_and_slowest(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    log = tmp_path / "nextest.log"
    log.write_text(
        "\n".join(
            [
                "        PASS [   0.042s] (1/3) exact::num adds",
                "        FAIL [   1.250s] (2/3) desk::assessed fails_here",
                "        PASS [  12.500s] (3/3) desk::term_sensitivity mutates",
                "     Summary [  12.600s] 3 tests run: 2 passed, 1 failed",
                "        FAIL [   1.250s] (2/3) desk::assessed fails_here",
            ]
        )
        + "\n",
        encoding="utf-8",
    )
    parsed = runner.parse_nextest_log(log)
    assert parsed["parsed"] == 3
    assert parsed["summary"] == "Summary [  12.600s] 3 tests run: 2 passed, 1 failed"
    assert len(parsed["failed"]) == 1
    assert "desk::assessed fails_here" in parsed["failed"][0]
    assert parsed["slowest"][0]["seconds"] == 12.5
    assert parsed["slowest"][0]["test"] == "desk::term_sensitivity mutates"


def test_queue_prioritizes_integration_then_build_then_branches(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    qdir = tmp_path / "queue"
    qdir.mkdir()
    monkeypatch.setattr(runner, "QUEUE_DIR", qdir)
    runner.atomic_write_json(
        qdir / "2-1000-branch.json",
        {"sha": "a" * 40, "mode": "fast", "priority": 2, "submitted_utc": "2026-12-13T21:00:00Z"},
    )
    runner.atomic_write_json(
        qdir / "1-1500-build.json",
        {
            "sha": "d" * 40,
            "mode": "build-bin",
            "bin_kind": "example",
            "bin_name": "pools",
            "priority": 1,
            "submitted_utc": "2026-12-13T21:00:03Z",
        },
    )
    runner.atomic_write_json(
        qdir / "0-2000-int.json",
        {"sha": "b" * 40, "mode": "release", "priority": 0, "submitted_utc": "2026-12-13T21:00:05Z"},
    )
    first = runner.pick_next_job()
    assert first is not None
    p0, d0 = first
    assert d0["sha"] == "b" * 40
    assert d0["priority"] == 0
    p0.unlink()

    second = runner.pick_next_job()
    assert second is not None
    p1, d1 = second
    assert d1["sha"] == "d" * 40
    assert d1["priority"] == 1
    p1.unlink()

    third = runner.pick_next_job()
    assert third is not None
    _, d2 = third
    assert d2["sha"] == "a" * 40
    assert d2["priority"] == 2


def test_enqueue_supersedes_same_owner_and_mode_but_never_integration(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    qdir = tmp_path / "queue"
    vdir = tmp_path / "verdicts"
    qdir.mkdir()
    vdir.mkdir()
    monkeypatch.setattr(runner, "QUEUE_DIR", qdir)
    monkeypatch.setattr(runner, "VERDICTS_DIR", vdir)

    # Integration (priority 0) must never be superseded.
    r_int1 = runner.enqueue_job(
        {"sha": "1" * 40, "mode": "release", "priority": 0, "submitted_by": "integration/one-state@semarb"}
    )
    r_int2 = runner.enqueue_job(
        {"sha": "2" * 40, "mode": "release", "priority": 0, "submitted_by": "integration/one-state@semarb"}
    )
    assert r_int1["superseded"] == 0
    assert r_int2["superseded"] == 0

    # Branch worker pushing twice on same mode supersedes the stale queued commit only.
    r_b1 = runner.enqueue_job(
        {"sha": "3" * 40, "mode": "fast", "priority": 2, "submitted_by": "work/marohu@semarb-marohu"}
    )
    r_other = runner.enqueue_job(
        {"sha": "4" * 40, "mode": "fast", "priority": 2, "submitted_by": "work/homam@semarb-homam"}
    )
    r_b_rel = runner.enqueue_job(
        {"sha": "5" * 40, "mode": "release", "priority": 2, "submitted_by": "work/marohu@semarb-marohu"}
    )
    r_b2 = runner.enqueue_job(
        {"sha": "6" * 40, "mode": "fast", "priority": 2, "submitted_by": "work/marohu@semarb-marohu"}
    )
    assert r_b1["superseded"] == 0
    assert r_other["superseded"] == 0
    assert r_b_rel["superseded"] == 0
    assert r_b2["superseded"] == 1

    queued_shas = sorted(
        json.loads(p.read_text(encoding="utf-8"))["sha"] for p in qdir.glob("*.json")
    )
    assert queued_shas == ["1" * 40, "2" * 40, "4" * 40, "5" * 40, "6" * 40]


def test_orphaned_in_progress_jobs_requeue_on_start(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    qdir = tmp_path / "queue"
    ipdir = tmp_path / "in_progress"
    qdir.mkdir()
    ipdir.mkdir()
    monkeypatch.setattr(runner, "QUEUE_DIR", qdir)
    monkeypatch.setattr(runner, "IN_PROGRESS_DIR", ipdir)
    runner.atomic_write_json(
        ipdir / "0-1000-orphan.json",
        {"sha": "c" * 40, "mode": "fast", "priority": 0},
    )
    runner.requeue_orphaned_in_progress()
    assert not (ipdir / "0-1000-orphan.json").exists()
    assert (qdir / "0-1000-orphan.json").is_file()
    assert runner.verdict_mode_key({"mode": "build-bin", "bin_kind": "bin", "bin_name": "corpus"}) == "build-bin-corpus"
    assert (
        runner.verdict_mode_key(
            {"mode": "build-bin", "bin_kind": "bin", "bin_name": "zstar-state", "features": "cuda"}
        )
        == "build-bin-zstar-state+cuda"
    )


def test_python_suite_runs_whole_tests_directory_not_closed_list(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    venv_bin = tmp_path / "venv" / "bin"
    venv_bin.mkdir(parents=True)
    pytest_bin = venv_bin / "pytest"
    pytest_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    work_dir = tmp_path / "work"
    (work_dir / "tests").mkdir(parents=True)
    monkeypatch.setattr(runner, "VENV_BIN", venv_bin)

    seen_cmd: list[str] = []

    def fake_run_step(cmd, *, cwd, env, log_path):
        seen_cmd.extend(cmd)
        return {"cmd": cmd, "exit_code": 0, "elapsed_ms": 1, "log": str(log_path)}

    monkeypatch.setattr(runner, "run_step", fake_run_step)
    res = runner.run_python_suite(work_dir, {}, tmp_path / "pytest.log")
    assert res["exit_code"] == 0
    assert seen_cmd == [str(pytest_bin), "-q", "tests"]


def test_build_bin_wins_tiebreak_within_same_priority(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    qdir = tmp_path / "queue"
    qdir.mkdir()
    monkeypatch.setattr(runner, "QUEUE_DIR", qdir)
    runner.atomic_write_json(
        qdir / "1-1000-branch.json",
        {"sha": "a" * 40, "mode": "release", "priority": 1, "submitted_utc": "2026-12-13T21:00:00Z"},
    )
    runner.atomic_write_json(
        qdir / "1-2000-build.json",
        {
            "sha": "b" * 40,
            "mode": "build-bin",
            "bin_kind": "bin",
            "bin_name": "corpus",
            "priority": 1,
            "submitted_utc": "2026-12-13T21:05:00Z",
        },
    )
    picked = runner.pick_next_job()
    assert picked is not None
    _, data = picked
    assert data["sha"] == "b" * 40
    assert data["mode"] == "build-bin"


def test_publish_release_gate_binaries_discovers_executables_and_seeds_verdicts(
    tmp_path: Path, monkeypatch
) -> None:
    runner = _load("ci_runner")
    rel_target = tmp_path / "ci-release"
    rel_dir = rel_target / "release"
    rel_dir.mkdir(parents=True)
    bins_dir = tmp_path / "bins"
    verdicts_dir = tmp_path / "verdicts"
    monkeypatch.setattr(runner, "BINS_DIR", bins_dir)
    monkeypatch.setattr(runner, "VERDICTS_DIR", verdicts_dir)

    for name, body, mode in (
        ("capture", b"elf-capture", 0o755),
        ("desk", b"elf-desk", 0o755),
        ("stale_deleted_bin", b"elf-old", 0o755),
        ("xtask", b"elf-xtask", 0o755),
        ("notes", b"non-exec", 0o644),
    ):
        p = rel_dir / name
        p.write_bytes(body)
        p.chmod(mode)

    sha = "abcdef0123456789abcdef0123456789abcdef01"
    published = runner.publish_release_gate_binaries(
        sha,
        rel_target,
        ["capture", "desk", "xtask", "notes"],
        "mold",
        tmp_path / "logs",
        "2026-12-13T23:00:00Z",
    )
    assert sorted(published.keys()) == ["capture", "desk"]
    assert not (bins_dir / sha[:12] / "stale_deleted_bin").exists()
    assert (bins_dir / sha[:12] / "capture").read_bytes() == b"elf-capture"
    assert (bins_dir / sha[:12] / "desk.sha256").is_file()
    v_cap = json.loads((verdicts_dir / "build-bin-capture" / f"{sha}.json").read_text(encoding="utf-8"))
    assert v_cap["status"] == "PASS"
    assert v_cap["source"] == "release-gate"
    assert v_cap["artifact"]["path"] == str(bins_dir / sha[:12] / "capture")

