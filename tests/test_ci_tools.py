"""Unit tests for the git-backed CI runner and client under .agents/tools/."""

from __future__ import annotations

import importlib.util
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


def test_queue_prioritizes_integration_before_branches(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    qdir = tmp_path / "queue"
    qdir.mkdir()
    monkeypatch.setattr(runner, "QUEUE_DIR", qdir)
    runner.atomic_write_json(
        qdir / "1-1000-branch.json",
        {"sha": "a" * 40, "mode": "fast", "priority": 1, "submitted_utc": "2026-12-13T21:00:00Z"},
    )
    runner.atomic_write_json(
        qdir / "0-2000-int.json",
        {"sha": "b" * 40, "mode": "fast", "priority": 0, "submitted_utc": "2026-12-13T21:00:05Z"},
    )
    picked = runner.pick_next_job()
    assert picked is not None
    _, data = picked
    assert data["sha"] == "b" * 40
    assert data["priority"] == 0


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

