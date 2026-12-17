"""Unit tests for the git-backed CI runner and client under .agents/tools/."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import time

import pytest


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


def test_queue_takes_builds_first_then_integration_then_branches(tmp_path: Path, monkeypatch) -> None:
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
    # A build, sent at priority 1, goes ahead of the integration job: a minute that moves no ref.
    first = runner.pick_next_job()
    assert first is not None
    p0, d0 = first
    assert d0["sha"] == "d" * 40
    assert d0["mode"] == "build-bin"
    p0.unlink()

    second = runner.pick_next_job()
    assert second is not None
    p1, d1 = second
    assert d1["sha"] == "b" * 40
    assert d1["priority"] == 0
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
    monkeypatch.setattr(runner, "DROPPED_DIR", tmp_path / "dropped")
    monkeypatch.setattr(runner, "REPO_BARE", tmp_path / "no-mirror")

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
    record = json.loads((tmp_path / "dropped" / "fast" / f"{'3' * 40}.json").read_text(encoding="utf-8"))
    assert record["reason"] == "superseded" and record["superseded_by"] == "6" * 40

    # The branch, not the worktree, is the key: the same branch from a second worktree supersedes too.
    r_b3 = runner.enqueue_job(
        {"sha": "7" * 40, "mode": "fast", "priority": 2, "submitted_by": "work/marohu@semarb-marohu-2"}
    )
    assert r_b3["superseded"] == 1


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

    def fake_run_step(cmd, *, cwd, env, log_path, stop=None):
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
    (rel_dir / "examples").mkdir(parents=True)
    bins_dir = tmp_path / "bins"
    verdicts_dir = tmp_path / "verdicts"
    monkeypatch.setattr(runner, "BINS_DIR", bins_dir)
    monkeypatch.setattr(runner, "VERDICTS_DIR", verdicts_dir)

    for name, body, mode in (
        ("capture", b"elf-capture", 0o755),
        ("desk", b"elf-desk", 0o755),
        ("examples/quotes", b"elf-quotes", 0o755),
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
        {"capture": "bin", "desk": "bin", "quotes": "example"},
        "mold",
        tmp_path / "logs",
        "2026-12-13T23:00:00Z",
    )
    assert sorted(published) == ["capture", "desk", "quotes"]
    assert (bins_dir / sha[:12] / "quotes").read_bytes() == b"elf-quotes"
    assert (verdicts_dir / "build-example-quotes" / f"{sha}.json").is_file()
    with pytest.raises(ValueError, match="missing release executable"):
        runner.publish_release_gate_binaries(sha, rel_target, {"notes": "bin"}, "mold", tmp_path, "")
    assert not (bins_dir / sha[:12] / "stale_deleted_bin").exists()
    assert (bins_dir / sha[:12] / "capture").read_bytes() == b"elf-capture"
    assert (bins_dir / sha[:12] / "desk.sha256").is_file()
    v_cap = json.loads((verdicts_dir / "build-bin-capture" / f"{sha}.json").read_text(encoding="utf-8"))
    assert v_cap["status"] == "PASS"
    assert v_cap["source"] == "release-gate"
    assert v_cap["artifact"]["path"] == str(bins_dir / sha[:12] / "capture")



def _git(repo: Path, *args: str) -> str:
    env = {
        "GIT_AUTHOR_NAME": "ci",
        "GIT_AUTHOR_EMAIL": "ci@example.invalid",
        "GIT_COMMITTER_NAME": "ci",
        "GIT_COMMITTER_EMAIL": "ci@example.invalid",
        "PATH": os.environ.get("PATH", ""),
        "HOME": str(repo),
    }
    out = subprocess.run(["git", *args], cwd=repo, env=env, capture_output=True, text=True, check=True)
    return out.stdout.strip()


def _integration_repo(tmp_path: Path) -> dict[str, str]:
    """base -> integration tip that cherry-picked the branch's first change; the branch has
    that change (already in), then a second change (not in)."""
    repo = tmp_path / "mirror"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "integration/one-state")
    (repo / "a.txt").write_text("base\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "base")
    base = _git(repo, "rev-parse", "HEAD")
    _git(repo, "switch", "-q", "-c", "work/x", base)
    (repo / "b.txt").write_text("change one\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "change one")
    in_already = _git(repo, "rev-parse", "HEAD")
    (repo / "c.txt").write_text("change two\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "change two")
    not_in = _git(repo, "rev-parse", "HEAD")
    _git(repo, "switch", "-q", "integration/one-state")
    (repo / "d.txt").write_text("someone else's change\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "other")
    _git(repo, "cherry-pick", in_already)
    tip = _git(repo, "rev-parse", "HEAD")
    return {"git_dir": str(repo / ".git"), "base": base, "in": in_already, "not_in": not_in, "tip": tip}


def test_adds_nothing_to_sees_cherry_picks_and_never_the_tip_itself(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    r = _integration_repo(tmp_path)
    monkeypatch.setattr(runner, "REPO_BARE", Path(r["git_dir"]))
    assert runner.integration_tip() == r["tip"]
    # Cherry-picked: not an ancestor, but merging it changes nothing.
    assert subprocess.run(
        ["git", "--git-dir", r["git_dir"], "merge-base", "--is-ancestor", r["in"], r["tip"]]
    ).returncode == 1
    assert runner.adds_nothing_to(r["tip"], r["in"]) is True
    assert runner.adds_nothing_to(r["tip"], r["base"]) is True
    assert runner.adds_nothing_to(r["tip"], r["not_in"]) is False
    assert runner.adds_nothing_to(r["tip"], r["tip"]) is False
    assert runner.adds_nothing_to("", r["in"]) is False


def test_queue_drops_jobs_already_in_integration_and_superseded_branch_jobs(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    r = _integration_repo(tmp_path)
    for name, sub in (("QUEUE_DIR", "queue"), ("VERDICTS_DIR", "verdicts"), ("DROPPED_DIR", "dropped")):
        (tmp_path / sub).mkdir()
        monkeypatch.setattr(runner, name, tmp_path / sub)
    monkeypatch.setattr(runner, "REPO_BARE", Path(r["git_dir"]))
    qdir = tmp_path / "queue"

    def put(name: str, **job) -> None:
        runner.atomic_write_json(qdir / f"{name}.json", job)

    # Branch job whose change integration already cherry-picked: dropped.
    put("2-1-in", sha=r["in"], mode="release", priority=2, submitted_by="work/x@wt-x", submitted_utc="2026-12-13T23:00:00Z")
    # Same commit asked with --force, from another branch: kept.
    put("2-2-forced", sha=r["in"], mode="fast", priority=2, force=True, submitted_by="work/y@wt-y", submitted_utc="2026-12-13T23:00:01Z")
    # The integration tip itself at priority 0, and an ancestor at priority 0: never dropped.
    put("0-3-tip", sha=r["tip"], mode="release-gate", priority=0, submitted_by="integration/one-state@wt", submitted_utc="2026-12-13T23:00:02Z")
    # Two jobs of one branch and mode: the older is superseded by the newer.
    put("2-4-old", sha="e" * 40, mode="release", priority=2, submitted_by="work/z@wt-z", submitted_utc="2026-12-13T23:00:03Z")
    put("2-5-new", sha=r["not_in"], mode="release", priority=2, submitted_by="work/z@wt-z2", submitted_utc="2026-12-13T23:00:04Z")
    # A build of an integration commit's binary stays: release staging needs that exact artifact.
    put("1-6-build", sha=r["base"], mode="build-bin", bin_kind="bin", bin_name="desk", priority=1, submitted_by="work/x@wt-x", submitted_utc="2026-12-13T23:00:05Z")

    dropped = runner.prune_queue()
    reasons = sorted((d["sha"], d["mode"], d["reason"]) for d in dropped)
    assert reasons == sorted([(r["in"], "release", "in-integration"), ("e" * 40, "release", "superseded")])
    remaining = sorted(p.stem for p in qdir.glob("*.json"))
    assert remaining == ["0-3-tip", "1-6-build", "2-2-forced", "2-5-new"]

    in_record = json.loads((tmp_path / "dropped" / "release" / f"{r['in']}.json").read_text(encoding="utf-8"))
    assert in_record["integration_tip"] == r["tip"]
    old_record = json.loads((tmp_path / "dropped" / "release" / f"{'e' * 40}.json").read_text(encoding="utf-8"))
    assert old_record["superseded_by"] == r["not_in"]
    assert old_record["branch"] == "work/z"

    # Enqueue of a commit already in integration answers at once and queues nothing.
    res = runner.enqueue_job({"sha": r["in"], "mode": "fast", "priority": 2, "submitted_by": "work/x@wt-x"})
    assert res["state"] == "dropped"
    assert res["record"]["reason"] == "in-integration"
    assert not any(json.loads(p.read_text(encoding="utf-8"))["sha"] == r["in"] and p.stem != "2-2-forced" for p in qdir.glob("*.json"))
    # Re-enqueueing with --force clears the record and queues it.
    res = runner.enqueue_job({"sha": r["in"], "mode": "release", "priority": 2, "force": True, "submitted_by": "work/x@wt-x"})
    assert res["state"] == "queued"
    assert not (tmp_path / "dropped" / "release" / f"{r['in']}.json").exists()


def _sh(script: str) -> list[str]:
    return ["/bin/sh", "-c", script]


def test_a_red_lane_stops_the_other_lanes_processes(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    stop = runner.LaneStop(enabled=True)
    marker = tmp_path / "grandchild-survived"
    env = dict(os.environ)
    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=2) as pool:
        # The long lane forks a grandchild, as cargo forks rustc and xtask forks aeneas.
        f_long = pool.submit(
            runner.run_step,
            _sh(f"(sleep 20; touch {marker}) & sleep 20"),
            cwd=tmp_path,
            env=env,
            log_path=tmp_path / "formal.log",
            stop=stop,
        )
        time.sleep(0.3)
        f_red = pool.submit(
            runner.run_step, _sh("exit 3"), cwd=tmp_path, env=env, log_path=tmp_path / "clippy.log", stop=stop
        )
        long_step = f_long.result()
        red_step = f_red.result()
    assert time.monotonic() - t0 < 8
    assert red_step["exit_code"] == 3 and "stopped" not in red_step
    assert long_step["stopped"] == "clippy exited 3"
    # A step that had not started is not started.
    late = runner.run_step(_sh("exit 0"), cwd=tmp_path, env=env, log_path=tmp_path / "doctests.log", stop=stop)
    assert late["exit_code"] is None and late["stopped"] == "clippy exited 3"

    lanes = {
        "clippy": red_step,
        "formal": long_step,
        "tests": {"exit_code": 1, "steps": {"nextest": {"exit_code": 0}, "doctests": late}},
        "python": {"exit_code": 0},
    }
    outcome = runner.lane_outcome(lanes, stop)
    assert outcome["exit_code"] == 1
    assert outcome["red_lanes"] == ["clippy"]
    assert outcome["stopped_lanes"] == ["formal", "tests"]
    assert outcome["stopped_by"] == "clippy exited 3"
    # The whole process group went, grandchild included.
    time.sleep(0.5)
    assert not marker.exists()


def test_all_lanes_keeps_every_lane_running_after_a_red_one(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    stop = runner.LaneStop(enabled=False)
    env = dict(os.environ)
    red = runner.run_step(_sh("exit 3"), cwd=tmp_path, env=env, log_path=tmp_path / "clippy.log", stop=stop)
    after = runner.run_step(_sh("sleep 0.2; exit 0"), cwd=tmp_path, env=env, log_path=tmp_path / "formal.log", stop=stop)
    assert red["exit_code"] == 3
    assert after["exit_code"] == 0 and "stopped" not in after
    outcome = runner.lane_outcome({"clippy": red, "formal": after}, stop)
    assert outcome["red_lanes"] == ["clippy"] and outcome["stopped_lanes"] == [] and outcome["all_lanes"] is True


def test_a_lane_that_fails_on_its_own_after_the_stop_is_red_not_stopped(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    stop = runner.LaneStop(enabled=True)
    env = dict(os.environ)
    with ThreadPoolExecutor(max_workers=2) as pool:
        # Lane a ignores SIGTERM and then fails by itself: its failure is its own.
        fa = pool.submit(
            runner.run_step, _sh("trap '' TERM; sleep 0.6; exit 2"), cwd=tmp_path, env=env, log_path=tmp_path / "a.log", stop=stop
        )
        time.sleep(0.2)
        fb = pool.submit(runner.run_step, _sh("exit 5"), cwd=tmp_path, env=env, log_path=tmp_path / "b.log", stop=stop)
        a, b = fa.result(), fb.result()
    assert stop.reason == "b exited 5"
    assert a["exit_code"] == 2 and "stopped" not in a
    outcome = runner.lane_outcome({"a": a, "b": b}, stop)
    assert outcome["red_lanes"] == ["a", "b"] and outcome["stopped_lanes"] == []


def test_cargo_build_timings_reads_a_real_report_and_moves_it_into_the_log(tmp_path: Path) -> None:
    # tests/fixtures/cargo_timings/view_release.html: `cargo build --release -p view --timings` on
    # gate-1 (rust nightly-2026-11-25), whose own summary said "Finished ... in 24.76s".
    runner = _load("ci_runner")
    target = tmp_path / "target"
    reports = target / "cargo-timings"
    reports.mkdir(parents=True)
    (reports / "cargo-timing-20261213T220000000Z-0000000000000000.html").write_text("an earlier build's", encoding="utf-8")
    runner.clear_timing_reports(target)
    assert not any(reports.iterdir())
    fixture = (ROOT / "tests" / "fixtures" / "cargo_timings" / "view_release.html").read_bytes()
    (reports / "cargo-timing-20261214T000658021Z-dfdafc76174a402d.html").write_bytes(fixture)
    (reports / "cargo-timing.html").write_bytes(fixture)
    log_dir = tmp_path / "logs"
    log_dir.mkdir()

    t = runner.cargo_build_timings(target, log_dir, "nextest")
    assert t["units"] == 12
    assert t["span_s"] == 24.77
    assert t["slowest"][0] == {"unit": "view", "start_s": 2.66, "s": 22.11}
    assert t["slowest"][1]["unit"] == "typenum"
    # Its dependency chain, as computed independently from the same report: 24.5 s of 24.8 s.
    assert t["unlimited_slots_span_s"] == 24.49
    assert [u["s"] for u in t["slowest"]] == sorted((u["s"] for u in t["slowest"]), reverse=True)
    assert (log_dir / "nextest_timings.html").read_bytes() == fixture
    assert not any(reports.iterdir())

    # A build that wrote no report says so instead of reporting nothing.
    missing = runner.cargo_build_timings(target, log_dir, "bins")
    assert "no timing report" in missing["error"]


def test_every_job_environment_fingerprints_by_content_and_wraps_no_compiler(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    monkeypatch.setenv("RUSTC_WRAPPER", "sccache")
    env = runner.base_env(
        tmp_path / "work",
        tmp_path / "target",
        tmp_path / "tmp",
        "--remap-path-prefix=x=/semarb",
        incremental=False,
    )
    # Both are needed: since cargo#17382 the -Z flag alone leaves mtime freshness in place.
    assert env["CARGO_UNSTABLE_CHECKSUM_FRESHNESS"] == "true"
    assert env["CARGO_BUILD_FINGERPRINT"] == "content"
    # A wrapper that answers at the end of a compile (sccache) defeats cargo's pipelining.
    assert "RUSTC_WRAPPER" not in env
    # The reader-backed tests run on the 2-layer cut of the production reader.
    assert env["SEMARB_TEST_READER"].endswith("/ci-models/gliner2.5-cut2-047d4d6b21c3")
    assert env["SEMARB_PRIOR"].endswith("/ci-pins/libertas-pin-3e61cfe9")


def test_lake_build_dir_follows_the_extracted_model_and_alternation_reuses_it(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    work = tmp_path / "work"
    exact = work / "lean" / "Exact"
    exact.mkdir(parents=True)
    builds = tmp_path / "builds"
    link = work / "lean" / ".lake" / "build"

    def model(text: str) -> None:
        (exact / "Funs.lean").write_text(text, encoding="utf-8")
        (exact / "Types.lean").write_text("types\n", encoding="utf-8")

    # The directory every earlier job used is adopted, not thrown away.
    model("model before the law\n")
    link.mkdir(parents=True)
    (link / "Exact.olean").write_text("built before", encoding="utf-8")
    first = runner.select_lake_build_dir(work, builds, kept=2)
    assert link.is_symlink() and Path(first["dir"]).is_dir()
    assert first["seeded_from"] == "lean/.lake/build"
    assert (link / "Exact.olean").read_text(encoding="utf-8") == "built before"

    # A new model starts from a copy of the most recent build; Lake rebuilds what differs there.
    model("model after the law\n")
    second = runner.select_lake_build_dir(work, builds, kept=2)
    assert second["dir"] != first["dir"] and second["seeded_from"] == Path(first["dir"]).name
    (link / "Exact.olean").write_text("built after", encoding="utf-8")

    # Going back to the first model finds its own build as it was left.
    model("model before the law\n")
    again = runner.select_lake_build_dir(work, builds, kept=2)
    assert again["dir"] == first["dir"] and again["seeded_from"] == ""
    assert (link / "Exact.olean").read_text(encoding="utf-8") == "built before"
    assert again["exact_digest"] == first["exact_digest"]

    # Only the most recently used `kept` builds stay.
    model("a third model\n")
    runner.select_lake_build_dir(work, builds, kept=2)
    assert sorted(d.name for d in builds.iterdir() if d.is_dir()) == sorted([Path(again["dir"]).name, Path(link.resolve()).name])
    assert not Path(second["dir"]).exists()


def _commit(repo: Path, name: str, text: str) -> str:
    (repo / name).write_text(text, encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", name)
    return _git(repo, "rev-parse", "HEAD")


def test_merge_queue_fast_forwards_integration_only_onto_a_candidate_that_contains_it(
    tmp_path: Path, monkeypatch
) -> None:
    runner = _load("ci_runner")
    r = _integration_repo(tmp_path)
    repo = Path(r["git_dir"]).parent
    monkeypatch.setattr(runner, "REPO_BARE", Path(r["git_dir"]))
    monkeypatch.setattr(runner, "INTEGRATION_LOG", tmp_path / "integration.jsonl")
    # A candidate: integration's tip plus one commit.
    _git(repo, "switch", "-q", "-c", "integration/candidate-1", r["tip"])
    candidate = _commit(repo, "e.txt", "the candidate's change\n")

    assert runner.advance_integration(r["tip"]) == {"advanced": False, "reason": "already the tip", "tip": r["tip"]}
    refused = runner.advance_integration(r["not_in"])
    assert refused["advanced"] is False and "does not fast-forward" in refused["reason"]
    assert runner.integration_tip() == r["tip"]

    moved = runner.advance_integration(candidate)
    assert moved["advanced"] is True and moved["from"] == r["tip"] and moved["to"] == candidate
    assert runner.integration_tip() == candidate
    logged = [json.loads(line) for line in (tmp_path / "integration.jsonl").read_text(encoding="utf-8").splitlines()]
    assert [(e["from"], e["to"]) for e in logged] == [(r["tip"], candidate)]
    # The old tip no longer fast-forwards anything onto the new one.
    assert runner.advance_integration(r["tip"])["advanced"] is False

    # A SHA-only pass or failure cannot resolve a new publication with
    # potentially changed runtime evidence, tools or artifacts.
    for name in ("VERDICTS_DIR", "DROPPED_DIR", "QUEUE_DIR", "IN_PROGRESS_DIR"):
        monkeypatch.setattr(runner, name, tmp_path / name)
    for code in (0, 1):
        second = _commit(repo, f"f{code}.txt", "another\\n")
        vpath = runner.VERDICTS_DIR / "release-gate" / f"{second}.json"
        runner.atomic_write_json(vpath, {"sha": second, "mode": "release-gate", "exit_code": code})
        job = {"sha": second, "mode": "release-gate", "merge": True}
        assert runner.enqueue_job(job)["state"] == "queued"
        assert not vpath.exists() and runner.integration_tip() == candidate


def test_ci_py_brings_the_workers_integration_up_to_the_merge_queue(tmp_path: Path) -> None:
    ci = _load("ci")
    # gate-1's mirror and a worker's repository with integration checked out in a linked worktree.
    origin = tmp_path / "origin"
    origin.mkdir()
    _git(origin, "init", "-q", "-b", "integration/one-state")
    base = _commit(origin, "a.txt", "base\n")
    mirror = tmp_path / "mirror.git"
    _git(tmp_path, "clone", "-q", "--bare", str(origin), str(mirror))
    local = tmp_path / "local"
    _git(tmp_path, "clone", "-q", str(mirror), str(local))
    _git(local, "switch", "-q", "-c", "work/x")
    wt = tmp_path / "integration-wt"
    _git(local, "worktree", "add", "-q", str(wt), "integration/one-state")
    url = str(mirror)

    assert ci.sync_integration(local, url) == ""

    # The merge queue moved gate-1's tip: the clean worktree follows, files and all.
    merged = _commit(origin, "b.txt", "merged by the queue\n")
    _git(origin, "push", "-q", str(mirror), "integration/one-state")
    line = ci.sync_integration(local, url)
    assert f"{base[:12]} -> {merged[:12]}" in line
    assert _git(local, "rev-parse", "integration/one-state") == merged
    assert (wt / "b.txt").read_text(encoding="utf-8") == "merged by the queue\n"

    # A worktree with uncommitted changes is left where it is, and says why.
    nxt = _commit(origin, "c.txt", "next\n")
    _git(origin, "push", "-q", str(mirror), "integration/one-state")
    (wt / "a.txt").write_text("someone's edit in progress\n", encoding="utf-8")
    note = ci.sync_integration(local, url)
    assert "uncommitted changes" in note and _git(local, "rev-parse", "integration/one-state") == merged
    (wt / "a.txt").write_text("base\n", encoding="utf-8")

    # With no worktree on the branch, the ref itself moves.
    _git(local, "worktree", "remove", str(wt))
    assert "->" in ci.sync_integration(local, url)
    assert _git(local, "rev-parse", "integration/one-state") == nxt

    # A local integration ahead of gate-1's is not rewound (push_commit carries it up instead).
    _git(local, "switch", "-q", "integration/one-state")
    ahead = _commit(local, "d.txt", "liesma's local merge\n")
    assert ci.sync_integration(local, url) == ""
    assert _git(local, "rev-parse", "integration/one-state") == ahead

    # Diverged: reported, neither moved.
    _commit(origin, "e.txt", "elsewhere\n")
    _git(origin, "push", "-q", "--force", str(mirror), "integration/one-state")
    assert "diverged" in ci.sync_integration(local, url)
    assert _git(local, "rev-parse", "integration/one-state") == ahead


def test_parse_nextest_log_names_every_test_that_did_not_pass_whatever_its_status(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    # 86e3b279's real log (gate-1, 01:34Z): four tests FAILed and two hung until the run was
    # killed, which nextest reports as SIGTERM, beside 3,000 lines of passes and SLOW progress.
    real = ROOT / "tests" / "fixtures" / "nextest" / "86e3b279_two_tests_killed.log"
    parsed = runner.parse_nextest_log(real)
    assert parsed["summary"] == "Summary [ 787.508s] 675 tests run: 669 passed, 6 failed, 15 skipped"
    assert parsed["parsed"] == 675
    assert parsed["unaccounted"] == 0
    statuses = sorted(f.split(" ", 1)[0] for f in parsed["failed"])
    assert statuses == ["FAIL", "FAIL", "FAIL", "FAIL", "SIGTERM", "SIGTERM"]
    assert any("capture::bus a_follower_of_captures_ring_holds_the_state" in f for f in parsed["failed"])
    assert parsed["slowest"][0]["status"] == "SIGTERM" and parsed["slowest"][0]["seconds"] == 787.359

    # A test ended at rust/.config/nextest.toml's bound, as nextest 0.9.152 printed it on gate-1.
    bounded = tmp_path / "bounded.log"
    bounded.write_text(
        "\n".join(
            [
                "        PASS [   0.004s] (1/2) bound t::quick",
                "        SLOW [>  1.000s] (───) bound t::hangs",
                " TERMINATING [>  3.000s] (───) bound t::hangs",
                "     TIMEOUT [   3.005s] (2/2) bound t::hangs",
                "     Summary [   3.007s] 2 tests run: 1 passed, 1 timed out, 0 skipped",
                "     TIMEOUT [   3.005s] (2/2) bound t::hangs",
            ]
        )
        + "\n",
        encoding="utf-8",
    )
    parsed = runner.parse_nextest_log(bounded)
    assert parsed["parsed"] == 2
    assert parsed["failed"] == ["TIMEOUT [3.00s] bound t::hangs"]
    assert parsed["unaccounted"] == 0

    # A summary that counts more tests not passed than the log names says so.
    short = tmp_path / "short.log"
    short.write_text(
        "        PASS [   0.004s] (1/3) a t::one\n     Summary [   1.000s] 3 tests run: 1 passed, 2 failed, 0 skipped\n",
        encoding="utf-8",
    )
    assert runner.parse_nextest_log(short)["unaccounted"] == 2


def test_a_green_gates_slowest_tests_become_the_next_runs_priorities(tmp_path: Path, monkeypatch) -> None:
    import tomllib

    runner = _load("ci_runner")
    # 4a9a36c9's per-commit run on the cut reader (gate-1, 17:23Z): 792 passed in 43.9 s.
    real = ROOT / "tests" / "fixtures" / "nextest" / "4a9a36c9_green_cut_reader.log"
    details = runner.parse_nextest_log(real)
    assert details["summary"] == "Summary [  43.910s] 792 tests run: 792 passed, 13 skipped"
    path = tmp_path / "priorities.toml"
    assert runner.write_test_priorities(details, path) == 12
    overrides = tomllib.loads(path.read_text(encoding="utf-8"))["profile"]["default"]["overrides"]
    # Longest first, each override a priority and nothing else.
    assert [o["priority"] for o in overrides] == list(range(100, 88, -1))
    assert all(set(o) == {"filter", "priority"} for o in overrides)
    assert overrides[0]["filter"] == "test(=an_hours_ladder_on_one_observation_is_certified_by_its_declared_programs)"
    assert overrides[2]["filter"] == "test(=tests::examples_writes_every_matured_label_as_a_row_a_step_takes)"

    # Failed tests, and passing ones under the floor, give no priority.
    details["slowest"][0]["status"] = "FAIL"
    details["slowest"][1]["seconds"] = runner.PRIORITY_FLOOR_S - 0.1
    assert runner.write_test_priorities(details, path) == 10

    # Every gate's environment names the priorities, which xtask's test lane reads.
    monkeypatch.setattr(runner, "TEST_PRIORITIES", path)
    work = tmp_path / "work"
    env = runner.base_env(work, tmp_path / "target", tmp_path / "tmp", "", incremental=False)
    assert env["SEMARB_NEXTEST_PRIORITIES"] == str(path)
    path.unlink()
    # Inside a CI job the runner's own environment names the file; once it is gone, no
    # environment built from that one names it (14 Dec 19:54-20:02Z: it did, and this suite failed
    # in every gate until the file was moved aside).
    monkeypatch.setenv("SEMARB_NEXTEST_PRIORITIES", str(path))
    assert "SEMARB_NEXTEST_PRIORITIES" not in runner.base_env(work, tmp_path / "target", tmp_path / "tmp", "", incremental=False)


def test_two_builds_in_one_target_each_get_their_own_timing_report(tmp_path: Path) -> None:
    # The release gate's test build and then its shipping build both write a report into the
    # release target; each call takes the oldest left, so the reports keep their builds' names.
    runner = _load("ci_runner")
    target = tmp_path / "target"
    reports = target / "cargo-timings"
    reports.mkdir(parents=True)
    fixture = (ROOT / "tests" / "fixtures" / "cargo_timings" / "view_release.html").read_bytes()
    (reports / "cargo-timing-20261214T190000000Z-aaaaaaaaaaaaaaaa.html").write_bytes(fixture)
    (reports / "cargo-timing-20261214T190200000Z-bbbbbbbbbbbbbbbb.html").write_bytes(b"<html>no unit data</html>")
    (reports / "cargo-timing.html").write_bytes(b"<html>no unit data</html>")
    log_dir = tmp_path / "logs"
    log_dir.mkdir()
    tests = runner.cargo_build_timings(target, log_dir, "gate_tests")
    assert tests["units"] == 12 and (log_dir / "gate_tests_timings.html").read_bytes() == fixture
    bins = runner.cargo_build_timings(target, log_dir, "gate_bins")
    assert bins["error"] == "report has no UNIT_DATA"
    assert not any(reports.iterdir())


def test_the_workspace_ends_a_hung_test_and_leaves_a_working_one_to_finish() -> None:
    import tomllib

    config = tomllib.loads((ROOT / "rust" / ".config" / "nextest.toml").read_text(encoding="utf-8"))
    slow = config["profile"]["default"]["slow-timeout"]
    assert slow["period"] == "30s" and slow["terminate-after"] == 10


def test_unlimited_slots_span_follows_metadata_and_full_releases() -> None:
    runner = _load("ci_runner")
    frontend_then_codegen = [["frontend", {"start": 0.0, "end": 2.0}], ["codegen", {"start": 2.0, "end": 10.0}]]
    units = [
        # A takes 10 s; its metadata is ready at 2 s.
        {"i": 0, "start": 0.0, "duration": 10.0, "sections": frontend_then_codegen,
         "unblocked_units": [2], "unblocked_rmeta_units": [1]},
        # B needs only A's metadata: it could start at 2 s, though it started at 30 s here.
        {"i": 1, "start": 30.0, "duration": 5.0, "unblocked_units": [], "unblocked_rmeta_units": []},
        # C needs A whole (a test binary links it): from 10 s, 3 s long.
        {"i": 2, "start": 40.0, "duration": 3.0, "unblocked_units": [], "unblocked_rmeta_units": []},
    ]
    assert runner.unlimited_slots_span(units) == 13.0


def _land_world(tmp_path: Path, monkeypatch) -> dict:
    """A bare mirror whose integration has moved on from a branch's base, and the runner pointed at it.

    integration: base -> other (o.txt) -> picked (liesma's copy of the branch's first change)
    work/x:      base -> first (b.txt) -> second (c.txt)
    """
    runner = _load("ci_runner")
    src = tmp_path / "src"
    src.mkdir()
    _git(src, "init", "-q", "-b", "integration/one-state")
    (src / "a.txt").write_text("line one\nline two\n", encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-q", "-m", "base")
    base = _git(src, "rev-parse", "HEAD")
    _git(src, "switch", "-q", "-c", "work/x", base)
    (src / "b.txt").write_text("first\n", encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-q", "-m", "first change")
    first = _git(src, "rev-parse", "HEAD")
    (src / "c.txt").write_text("second\n", encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-q", "-m", "second change")
    second = _git(src, "rev-parse", "HEAD")
    _git(src, "switch", "-q", "integration/one-state")
    (src / "o.txt").write_text("someone else\n", encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-q", "-m", "other")
    _git(src, "cherry-pick", first)
    tip = _git(src, "rev-parse", "HEAD")
    mirror = tmp_path / "repo.git"
    _git(tmp_path, "clone", "-q", "--bare", str(src), str(mirror))
    _git(mirror, "update-ref", "refs/ci/commit-x", second)
    for name, path in (
        ("REPO_BARE", mirror),
        ("LAND_WT", tmp_path / "land-wt"),
        ("HOLDS_DIR", tmp_path / "holds"),
        ("QUEUE_DIR", tmp_path / "queue"),
        ("VERDICTS_DIR", tmp_path / "verdicts"),
        ("DROPPED_DIR", tmp_path / "dropped"),
        ("INTEGRATION_LOG", tmp_path / "integration.jsonl"),
    ):
        monkeypatch.setattr(runner, name, path)
    (tmp_path / "queue").mkdir()
    return {"runner": runner, "src": src, "mirror": mirror, "base": base, "first": first, "second": second, "tip": tip}


def test_replay_onto_tip_drops_what_integration_has_and_keeps_authorship(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    r = runner.replay_onto_tip(w["second"], w["tip"])
    assert r["ok"] and not r["empty"] and r["replayed"] == 1
    cand = r["candidate"]
    assert _git(mirror, "rev-parse", f"{cand}^") == w["tip"]
    assert sorted(_git(mirror, "ls-tree", "--name-only", cand).split()) == ["a.txt", "b.txt", "c.txt", "o.txt"]
    assert _git(mirror, "log", "-1", "--format=%s|%an|%cn", cand) == "second change|ci|SemArb merge queue"
    assert _git(mirror, "rev-parse", f"refs/ci/land/{cand}") == cand
    # A change integration already holds in full adds nothing.
    assert runner.replay_onto_tip(w["first"], w["tip"]) == {"ok": True, "empty": True, "candidate": w["tip"], "replayed": 0}


def test_replay_skips_a_picked_patch_after_integration_edits_it(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, src, mirror = w["runner"], w["src"], w["mirror"]
    (src / "b.txt").write_text("revised after landing\n", encoding="utf-8")
    _git(src, "commit", "-q", "-am", "revise the picked change")
    tip = _git(src, "rev-parse", "HEAD")
    _git(src, "push", "-q", str(mirror), "integration/one-state")
    replay = runner.replay_onto_tip(w["second"], tip)
    assert replay["ok"] and replay["replayed"] == 1
    candidate = replay["candidate"]
    assert _git(mirror, "rev-parse", f"{candidate}^") == tip
    assert _git(mirror, "show", f"{candidate}:b.txt") == "revised after landing"
    assert _git(mirror, "show", f"{candidate}:c.txt") == "second"


def test_replay_onto_tip_names_the_commit_and_files_that_conflict(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, src, mirror = w["runner"], w["src"], w["mirror"]
    _git(src, "switch", "-q", "-c", "work/y", w["base"])
    (src / "a.txt").write_text("line one\nmy edit\n", encoding="utf-8")
    _git(src, "commit", "-q", "-am", "edit line two one way")
    mine = _git(src, "rev-parse", "HEAD")
    _git(src, "switch", "-q", "integration/one-state")
    (src / "a.txt").write_text("line one\ntheir edit\n", encoding="utf-8")
    _git(src, "commit", "-q", "-am", "edit line two another way")
    tip = _git(src, "rev-parse", "HEAD")
    _git(src, "push", "-q", str(mirror), "integration/one-state", f"{mine}:refs/ci/commit-y")
    r = runner.replay_onto_tip(mine, tip)
    assert r["ok"] is False and r["conflict"] == ["a.txt"]
    assert r["at"] == mine and r["at_subject"] == "edit line two one way"
    # The queue's worktree is left with no rebase in progress, so the next replay starts clean.
    assert runner.replay_onto_tip(w["second"], tip)["ok"] is True


def _fake_gate(runner, mirror: Path, gates: list, *, red_if_tree_has: str = "", on_gate=None):
    """A land gate that is red exactly when the commit's tree holds `red_if_tree_has`."""

    def fake_run_ci_job(job):
        # A land candidate is checked by the land gate; the release gate follows the new tip.
        assert job["mode"] == runner.LAND_GATE_MODE and job["merge"] is False
        gates.append(job["sha"])
        if on_gate is not None:
            on_gate()
        names = _git(mirror, "ls-tree", "--name-only", job["sha"]).split()
        red = bool(red_if_tree_has) and red_if_tree_has in names
        return {"sha": job["sha"], "mode": runner.LAND_GATE_MODE, "status": "FAIL" if red else "PASS", "exit_code": 1 if red else 0, "lanes": {}}

    return fake_run_ci_job


def _branch(w: dict, name: str, files: dict) -> str:
    src, mirror = w["src"], w["mirror"]
    _git(src, "switch", "-q", "-c", name, w["tip"])
    for f, text in files.items():
        (src / f).write_text(text, encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-q", "-m", f"{name} change")
    sha = _git(src, "rev-parse", "HEAD")
    _git(src, "push", "-q", str(mirror), f"{sha}:refs/ci/commit-{name.replace('/', '-')}")
    _git(src, "switch", "-q", "integration/one-state")
    return sha


def _land_jobs(*shas: str) -> list:
    return [
        {"sha": sha, "mode": "land", "priority": 0, "submitted_by": f"work/{i}@wt", "submitted_utc": f"2026-12-14T05:00:0{i}Z"}
        for i, sha in enumerate(shas)
    ]


def test_land_job_moves_integration_only_on_a_green_gate_and_retries_when_the_tip_moves(
    tmp_path: Path, monkeypatch
) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, src, mirror = w["runner"], w["src"], w["mirror"]
    gates: list[str] = []
    job = {"sha": w["second"], "mode": "land", "priority": 0, "submitted_by": "work/x@wt", "submitted_utc": "2026-12-14T05:00:00Z"}

    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates, red_if_tree_has="c.txt"))
    red = runner.run_land_job(job)
    assert red["status"] == "FAIL" and runner.integration_tip() == w["tip"] and len(gates) == 1

    def push_by_hand():
        (src / "p.txt").write_text("pushed by hand\n", encoding="utf-8")
        _git(src, "add", "-A")
        _git(src, "commit", "-q", "-m", "pushed by hand")
        _git(src, "push", "-q", "-f", str(mirror), "integration/one-state")

    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates, on_gate=push_by_hand))
    assert runner.run_land_job(job) is None
    requeued = [d for d in (json.loads(p.read_text(encoding="utf-8")) for p in (tmp_path / "queue").glob("*.json")) if not d.get("auto_release")]
    assert len(requeued) == 1 and requeued[0]["attempt"] == 2 and requeued[0]["submitted_utc"] == job["submitted_utc"]

    moved_tip = runner.integration_tip()
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates))
    green = runner.run_land_job(requeued[0])
    cand = green["candidate"]
    assert green["status"] == "PASS" and green["integration"]["advanced"] is True
    assert green["base_tip"] == moved_tip and runner.integration_tip() == cand == green["landed_as"]
    assert _git(mirror, "rev-parse", f"{cand}^") == moved_tip
    saved = json.loads((tmp_path / "verdicts" / "land" / f"{w['second']}.json").read_text(encoding="utf-8"))
    assert saved["candidate"] == cand and saved["attempt"] == 2
    again = runner.run_land_job(job)
    assert again["integration"] == {"advanced": False, "reason": "every change is already in integration", "tip": cand}


def test_a_green_batch_lands_every_change_on_one_gate(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    shas = [_branch(w, f"work/b{i}", {f"b{i}.txt": f"{i}\n"}) for i in range(4)]
    gates: list[str] = []
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates))
    out = runner.run_land_batch(_land_jobs(*shas))
    assert len(gates) == 1
    top = runner.integration_tip()
    assert all(out[s]["status"] == "PASS" and out[s]["landed_as"] == top for s in shas)
    assert gates == [top] and int(_git(mirror, "rev-list", "--count", f"{w['tip']}..{top}")) == 4
    assert [out[s]["candidate"] for s in shas] == _git(mirror, "rev-list", "--reverse", f"{w['tip']}..{top}").split()


def _auto_releases(tmp_path: Path) -> list:
    return [
        data for data in (json.loads(p.read_text(encoding="utf-8")) for p in (tmp_path / "queue").glob("*.json"))
        if data.get("auto_release")
    ]


def test_a_landed_tip_gets_its_release_gate_behind_every_land_and_a_newer_tip_supersedes_it(
    tmp_path: Path, monkeypatch
) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    gates: list[str] = []
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates))
    first = _branch(w, "work/r1", {"r1.txt": "1\n"})
    runner.run_land_batch(_land_jobs(first))
    tip1 = runner.integration_tip()
    queued = _auto_releases(tmp_path)
    assert [(q["sha"], q["mode"], q["ref"]) for q in queued] == [(tip1, "release-gate", runner.INTEGRATION_REF)]
    # Behind a land, ahead of a branch check.
    assert runner.queue_rank({"mode": "land", "priority": 0}) < runner.queue_rank(queued[0])
    assert runner.queue_rank(queued[0]) < runner.queue_rank({"mode": "fast", "priority": 2})
    second = _branch(w, "work/r2", {"r2.txt": "2\n"})
    runner.run_land_batch(_land_jobs(second))
    tip2 = runner.integration_tip()
    assert tip2 != tip1 and [q["sha"] for q in _auto_releases(tmp_path)] == [tip2]
    # A red land moves nothing and queues no release gate.
    red = _branch(w, "work/r3", {"c.txt": "red\n"})
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates, red_if_tree_has="c.txt"))
    runner.run_land_batch(_land_jobs(red))
    assert runner.integration_tip() == tip2 and [q["sha"] for q in _auto_releases(tmp_path)] == [tip2]


def test_the_queues_release_gate_gives_way_to_a_land_until_a_deploy_claims_it(tmp_path, monkeypatch):
    runner = _load("ci_runner")
    monkeypatch.setattr(runner, "QUEUE_DIR", tmp_path / "queue")
    monkeypatch.setattr(runner, "HOLDS_DIR", tmp_path / "holds")
    monkeypatch.setattr(runner, "CLAIMS_DIR", tmp_path / "claims")
    monkeypatch.setattr(runner, "IN_PROGRESS_DIR", tmp_path / "in_progress")
    monkeypatch.setattr(runner, "already_in_integration_candidate", lambda job: False)
    (tmp_path / "queue").mkdir()
    (tmp_path / "in_progress").mkdir()
    release = {"sha": "c" * 40, "mode": "release-gate", "priority": 1, "auto_release": True}
    runner.atomic_write_json(tmp_path / "in_progress" / "release.json", release)
    land = {"sha": "d" * 40, "mode": "land", "priority": 0}
    runner.atomic_write_json(tmp_path / "queue" / "land.json", land)
    stop = runner.LaneStop(enabled=True)
    with ThreadPoolExecutor(max_workers=1) as pool:
        lane = pool.submit(runner.run_step, _sh("sleep 20"), cwd=tmp_path, env=os.environ.copy(),
                           log_path=tmp_path / "build.log", stop=stop)
        assert runner.yield_branch_to_release(release, stop, [lane]) == land["sha"]
        assert lane.result(timeout=5)["stopped"] == stop.reason
    # A deploy's request for the same release gate joins it, and from then on it keeps running.
    staging = {"sha": release["sha"], "mode": "release-gate", "priority": 0}
    assert runner.enqueue_job(staging)["state"] == "running"
    assert (tmp_path / "claims" / release["sha"]).exists()
    stop = runner.LaneStop(enabled=True)
    with ThreadPoolExecutor(max_workers=1) as pool:
        lane = pool.submit(runner.run_step, _sh("sleep 2"), cwd=tmp_path, env=os.environ.copy(),
                           log_path=tmp_path / "build2.log", stop=stop)
        assert runner.yield_branch_to_release(release, stop, [lane]) is None
        assert lane.result(timeout=10)["exit_code"] == 0


def test_a_pregate_checks_the_change_as_it_would_land_moves_nothing_and_takes_only_idle_time(
    tmp_path: Path, monkeypatch
) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    checked: list[dict] = []

    def fake_run_ci_job(job):
        checked.append(job)
        return {"sha": job["sha"], "mode": job["mode"], "status": "PASS", "exit_code": 0, "lanes": {}}

    monkeypatch.setattr(runner, "run_ci_job", fake_run_ci_job)
    sha = _branch(w, "work/p1", {"p1.txt": "1\n"})
    tip = runner.integration_tip()
    verdict = runner.run_pregate_job({"sha": sha, "mode": "pregate", "priority": 3, "submitted_by": "work/p1@wt"})
    # The land gate, on the change replayed onto the tip, flagged as a pre-gate; integration stays.
    assert [(j["mode"], j["pregate"], j["merge"]) for j in checked] == [(runner.LAND_GATE_MODE, True, False)]
    assert verdict["tested_as"] == checked[0]["sha"] and _git(mirror, "rev-parse", f"{verdict['tested_as']}^") == tip
    assert runner.integration_tip() == tip and verdict["mode"] == "pregate" and verdict["sha"] == sha
    saved = json.loads((tmp_path / "verdicts" / "pregate" / f"{sha}.json").read_text(encoding="utf-8"))
    assert saved["tested_as"] == verdict["tested_as"]
    # A change integration already holds is not checked.
    dropped = runner.run_pregate_job({"sha": tip, "mode": "pregate", "priority": 3, "submitted_by": "work/p2@wt"})
    assert len(checked) == 1 and dropped["reason"] == "in-integration"
    # It ranks behind everything, a branch check included.
    assert runner.queue_rank({"mode": "fast", "priority": 2}) < runner.queue_rank({"mode": "pregate", "priority": 3})


def test_a_pregate_gives_way_to_any_other_job(tmp_path, monkeypatch):
    runner = _load("ci_runner")
    monkeypatch.setattr(runner, "QUEUE_DIR", tmp_path / "queue")
    monkeypatch.setattr(runner, "HOLDS_DIR", tmp_path / "holds")
    (tmp_path / "queue").mkdir()
    pregate = {"sha": "e" * 40, "mode": runner.LAND_GATE_MODE, "pregate": True, "priority": 3}
    other = {"sha": "f" * 40, "mode": "fast", "priority": 2}
    runner.atomic_write_json(tmp_path / "queue" / "other.json", other)
    stop = runner.LaneStop(enabled=True)
    with ThreadPoolExecutor(max_workers=1) as pool:
        lane = pool.submit(runner.run_step, _sh("sleep 20"), cwd=tmp_path, env=os.environ.copy(),
                           log_path=tmp_path / "build.log", stop=stop)
        assert runner.yield_branch_to_release(pregate, stop, [lane]) == other["sha"]
        assert lane.result(timeout=5)["stopped"] == stop.reason
    # Another pre-gate is no reason to stop.
    (tmp_path / "queue" / "other.json").unlink()
    runner.atomic_write_json(tmp_path / "queue" / "another.json", {"sha": "a" * 40, "mode": "pregate", "priority": 3})
    stop = runner.LaneStop(enabled=True)
    with ThreadPoolExecutor(max_workers=1) as pool:
        lane = pool.submit(runner.run_step, _sh("sleep 2"), cwd=tmp_path, env=os.environ.copy(),
                           log_path=tmp_path / "build2.log", stop=stop)
        assert runner.yield_branch_to_release(pregate, stop, [lane]) is None
        assert lane.result(timeout=10)["exit_code"] == 0


def test_a_red_batch_lands_what_precedes_the_first_red_change_and_requeues_what_follows(
    tmp_path: Path, monkeypatch
) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    shas = [_branch(w, f"work/b{i}", {f"b{i}.txt": f"{i}\n"}) for i in range(5)]
    gates: list[str] = []
    # The fourth change breaks the gate.
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates, red_if_tree_has="b3.txt"))
    out = runner.run_land_batch(_land_jobs(*shas))
    assert [out[s]["status"] if out[s] else None for s in shas] == ["PASS", "PASS", "PASS", "FAIL", None]
    # One gate on the whole chain (c5, red), then the binary search: c2 green, c3 green, c4 red.
    # 1 + ceil(log2 5) = 4 gates.
    assert len(gates) == 4
    landed = out[shas[0]]["landed_as"]
    assert runner.integration_tip() == landed == out[shas[2]]["candidate"]
    assert "green on integration" in out[shas[3]]["reason"]
    requeued = [d for d in (json.loads(p.read_text(encoding="utf-8")) for p in (tmp_path / "queue").glob("*.json")) if not d.get("auto_release")]
    assert [j["sha"] for j in requeued] == [shas[4]] and requeued[0]["submitted_utc"] == "2026-12-14T05:00:04Z"
    assert "attempt" not in requeued[0]


def test_a_change_that_conflicts_with_one_ahead_of_it_stays_out_and_the_rest_land(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    a = _branch(w, "work/a", {"shared.txt": "a\n"})
    b = _branch(w, "work/b", {"shared.txt": "b\n"})
    c = _branch(w, "work/c", {"c-own.txt": "c\n"})
    gates: list[str] = []
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates))
    out = runner.run_land_batch(_land_jobs(a, b, c))
    assert out[a]["status"] == "PASS" and out[c]["status"] == "PASS" and len(gates) == 1
    assert out[b]["status"] == "FAIL" and "shared.txt" in out[b]["reason"] and "1 change(s) queued ahead" in out[b]["reason"]


def test_a_land_batch_takes_the_queued_land_jobs_in_order_and_stops_at_another_mode(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner = w["runner"]
    qdir = tmp_path / "queue"
    rows = [
        ("0-1", {"sha": "1" * 40, "mode": "land", "priority": 0, "submitted_by": "work/a@w", "submitted_utc": "2026-12-14T05:00:01Z"}),
        ("0-2", {"sha": "2" * 40, "mode": "land", "priority": 0, "submitted_by": "work/b@w", "submitted_utc": "2026-12-14T05:00:02Z"}),
        ("0-3", {"sha": "3" * 40, "mode": "land", "priority": 0, "submitted_by": "work/c@w", "submitted_utc": "2026-12-14T05:00:03Z"}),
        ("0-4", {"sha": "4" * 40, "mode": "release-gate", "merge": True, "priority": 0, "submitted_by": "integration/candidate-40@w", "submitted_utc": "2026-12-14T05:00:04Z"}),
        ("0-5", {"sha": "5" * 40, "mode": "land", "priority": 0, "submitted_by": "work/d@w", "submitted_utc": "2026-12-14T05:00:05Z"}),
    ]
    for name, job in rows:
        runner.atomic_write_json(qdir / f"{name}.json", job)
    runner.set_hold("work/b", "liesma", "")
    head_path, head = runner.pick_next_job()
    batch = runner.land_batch_from(head_path, head)
    assert [d["sha"][0] for _, d in batch] == ["1", "3"]


def test_a_hold_stops_land_jobs_at_the_queue_and_a_branchs_newer_land_job_replaces_its_older(
    tmp_path: Path, monkeypatch
) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner = w["runner"]
    qdir = tmp_path / "queue"
    for name, job in (
        ("0-1-x", {"sha": "a" * 40, "mode": "land", "priority": 0, "submitted_by": "work/x@wt", "submitted_utc": "2026-12-14T05:00:00Z"}),
        ("0-2-y", {"sha": "b" * 40, "mode": "land", "priority": 0, "submitted_by": "work/y@wt", "submitted_utc": "2026-12-14T05:00:01Z"}),
        ("2-3-z", {"sha": "c" * 40, "mode": "release", "priority": 2, "submitted_by": "work/z@wt", "submitted_utc": "2026-12-14T05:00:02Z"}),
    ):
        runner.atomic_write_json(qdir / f"{name}.json", job)
    runner.set_hold("work/x", "liesma", "waits for avior's law")
    assert runner.pick_next_job()[1]["sha"] == "b" * 40
    runner.set_hold("bbbbbbb", "liesma", "")
    assert runner.pick_next_job()[1]["sha"] == "c" * 40  # holds stop land jobs only
    assert runner.clear_hold("work/x") is True and runner.clear_hold("work/x") is False
    assert runner.pick_next_job()[1]["sha"] == "a" * 40

    res = runner.enqueue_job({"sha": "d" * 40, "mode": "land", "priority": 0, "submitted_by": "work/x@wt2"})
    assert res["state"] == "queued" and res["superseded"] == 1
    assert sorted(json.loads(p.read_text(encoding="utf-8"))["sha"][0] for p in qdir.glob("*.json")) == ["b", "c", "d"]


def test_a_job_that_leaves_the_desks_names_in_shared_memory_is_red_and_they_are_removed(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    shm = tmp_path / "shm"
    (shm / "ci-tmp" / "job-1").mkdir(parents=True)
    (shm / "semarb-cells-tape-20261214T2202Z").write_bytes(b"live")  # there before the job: not its
    (shm / "sem.mp-abc").write_bytes(b"")  # another program's name, never the desk's
    before = runner.desk_shm_entries(shm)
    assert before == {"semarb-cells-tape-20261214T2202Z"}

    # The job's own segments, under its temporary directory, are the job's to keep: green.
    (shm / "ci-tmp" / "job-1" / "semarb-cells-test").write_bytes(b"x")
    assert runner.shm_guard(before, shm)["exit_code"] == 0

    # A test that wrote at a production name is red, named, and its segment is gone.
    (shm / "semarb-cells-tape-test").write_bytes(b"x")
    (shm / "semarb-guards").mkdir()
    lane = runner.shm_guard(before, shm)
    assert lane["exit_code"] == 1 and lane["left"] == [str(shm / "semarb-cells-tape-test"), str(shm / "semarb-guards")]
    assert not (shm / "semarb-cells-tape-test").exists() and not (shm / "semarb-guards").exists()
    assert (shm / "semarb-cells-tape-20261214T2202Z").exists() and (shm / "sem.mp-abc").exists()
    assert runner.lane_outcome({"shm": lane}, runner.LaneStop(enabled=True))["red_lanes"] == ["shm"]
    # A name that merely starts with the desk's letters is not the desk's.
    (shm / "semarbx-other").write_bytes(b"")
    assert runner.shm_guard(before, shm)["exit_code"] == 0


def test_the_release_lane_gates_alone_ahead_of_every_queued_job(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner = w["runner"]
    qdir = tmp_path / "queue"
    monkeypatch.setattr(runner, "spawn_prewarm", lambda: None)
    for name, job in (
        ("0-1-a", {"sha": "a" * 40, "mode": "land", "priority": 0, "submitted_by": "work/a@wt", "submitted_utc": "2026-12-14T18:00:00Z"}),
        ("0-2-b", {"sha": "b" * 40, "mode": "land", "priority": 0, "submitted_by": "work/b@wt", "submitted_utc": "2026-12-14T18:00:01Z"}),
        ("1-3-build", {"sha": "c" * 40, "mode": "build-bin", "bin_kind": "example", "bin_name": "pools", "priority": 1, "submitted_utc": "2026-12-14T18:00:02Z"}),
    ):
        runner.atomic_write_json(qdir / f"{name}.json", job)
    # The integrator sends her release stack last, through the runner's own command line.
    assert runner.main(["enqueue", "d" * 40, "--mode", "land", "--priority", "0", "--next", "--by", "work/liesma-lanes@lanes"]) == 0
    assert runner.main(["enqueue", "e" * 40, "--mode", "release", "--priority", "2", "--next", "--by", "work/e@wt"]) == 0
    queued = {json.loads(p.read_text(encoding="utf-8"))["sha"][0]: json.loads(p.read_text(encoding="utf-8")) for p in qdir.glob("*.json")}
    assert queued["d"]["next"] is True and queued["e"]["next"] is False  # the lane is for land jobs only

    # It goes first, ahead of the earlier lands and the build, and its batch is itself alone.
    head_path, head = runner.pick_next_job()
    assert head["sha"] == "d" * 40
    assert [d["sha"][0] for _, d in runner.land_batch_from(head_path, head)] == ["d"]
    # Taken from an ordinary head, it is never part of that batch either.
    a_path = next(p for p in qdir.glob("*.json") if json.loads(p.read_text(encoding="utf-8"))["sha"][0] == "a")
    a_job = json.loads(a_path.read_text(encoding="utf-8"))
    assert [d["sha"][0] for _, d in runner.land_batch_from(a_path, a_job)] == ["a", "b"]

    # A hold stops it like any land, and the queue lists the lane.
    runner.set_hold("work/liesma-lanes", "liesma", "not yet")
    assert runner.pick_next_job()[1]["sha"] == "c" * 40
    runner.clear_hold("work/liesma-lanes")
    head_path.unlink()
    assert runner.pick_next_job()[1]["sha"] == "c" * 40


def test_a_release_lane_change_lands_alone_and_its_verdict_says_so(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    release = _branch(w, "work/liesma-lanes", {"lanes.txt": "release\n"})
    gates: list[str] = []
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates))
    job = {**_land_jobs(release)[0], "next": True}
    out = runner.run_land_batch([job])
    assert out[release]["status"] == "PASS" and out[release]["next"] is True and out[release]["batch"] == [release]
    assert runner.integration_tip() == out[release]["landed_as"] and gates == [out[release]["landed_as"]]
    assert int(_git(mirror, "rev-list", "--count", f"{w['tip']}..{runner.integration_tip()}")) == 1


def test_ci_py_takes_next_only_with_land(tmp_path: Path, capsys) -> None:
    ci = _load("ci")
    assert ci.main(["--next"]) == 2
    assert "--next goes with --land" in capsys.readouterr().err
    assert ci.main(["--release-gate", "--next"]) == 2


def test_a_per_commit_check_runs_on_the_change_as_it_would_land(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, src, mirror = w["runner"], w["src"], w["mirror"]
    checked: list[str] = []

    def fake_run_ci_job(job):
        checked.append(job["sha"])
        return {"sha": job["sha"], "mode": job["mode"], "status": "PASS", "exit_code": 0, "log_dir": "x"}

    monkeypatch.setattr(runner, "run_ci_job", fake_run_ci_job)

    # A branch on an old base is checked replayed onto the tip, and the verdict is filed under it.
    v = runner.run_per_commit_job({"sha": w["second"], "mode": "release"})
    assert v["sha"] == w["second"] and v["base_tip"] == w["tip"] and v["replayed"] == 1
    assert checked == [v["tested_as"]] and _git(mirror, "rev-parse", f"{v['tested_as']}^") == w["tip"]
    saved = json.loads((tmp_path / "verdicts" / "release" / f"{w['second']}.json").read_text(encoding="utf-8"))
    assert saved["tested_as"] == v["tested_as"]

    # A branch already on the tip is checked as it is.
    on_tip = runner.replay_onto_tip(w["second"], w["tip"])["candidate"]
    assert runner.run_per_commit_job({"sha": on_tip, "mode": "fast"})["tested_as"] == on_tip

    # A change that does not apply to the tip is red without a build, naming what conflicts.
    _git(src, "switch", "-q", "-c", "work/y", w["base"])
    (src / "o.txt").write_text("mine\n", encoding="utf-8")
    _git(src, "add", "-A")
    _git(src, "commit", "-q", "-m", "a different o.txt")
    mine = _git(src, "rev-parse", "HEAD")
    _git(src, "push", "-q", str(mirror), f"{mine}:refs/ci/commit-y")
    checked.clear()
    red = runner.run_per_commit_job({"sha": mine, "mode": "release"})
    assert red["status"] == "FAIL" and checked == []
    assert "o.txt" in red["reason"] and "a different o.txt" in red["reason"]


def test_a_per_commit_check_runs_the_land_gates_checks_in_its_warm_target_and_moves_nothing(
    tmp_path: Path, monkeypatch
) -> None:
    # 17 Dec 16:59Z: a `ci.py --wip` check ran per-commit lanes of its own (every test of the
    # workspace, no record of passing binaries, a cold /fast/ci-test) for over 25 minutes while a
    # land waited behind it. A per-commit check is the land gate's check of the change as it would
    # land, in the land gate's target, filed under the mode that asked for it.
    w = _land_world(tmp_path, monkeypatch)
    runner = w["runner"]
    checked: list[dict] = []

    def fake_run_ci_job(job):
        checked.append(job)
        return {"sha": job["sha"], "mode": job["mode"], "status": "PASS", "exit_code": 0, "log_dir": "x"}

    monkeypatch.setattr(runner, "run_ci_job", fake_run_ci_job)
    tip = runner.integration_tip()
    for mode in runner.PER_COMMIT_MODES:
        checked.clear()
        v = runner.run_per_commit_job({"sha": w["second"], "mode": mode, "priority": 2})
        assert [(j["mode"], j["merge"], j[runner.PER_COMMIT_KEY]) for j in checked] == [
            (runner.LAND_GATE_MODE, False, mode)
        ]
        assert v["mode"] == mode and v["sha"] == w["second"] and v["tested_as"] == checked[0]["sha"]
        assert runner.integration_tip() == tip
        saved = json.loads((tmp_path / "verdicts" / mode / f"{w['second']}.json").read_text(encoding="utf-8"))
        assert saved["mode"] == mode and saved["tested_as"] == v["tested_as"]


def test_a_per_commit_check_gives_way_to_any_queued_land_and_to_nothing_like_itself(tmp_path, monkeypatch):
    runner = _load("ci_runner")
    monkeypatch.setattr(runner, "QUEUE_DIR", tmp_path / "queue")
    monkeypatch.setattr(runner, "HOLDS_DIR", tmp_path / "holds")
    monkeypatch.setattr(runner, "CLAIMS_DIR", tmp_path / "claims")
    (tmp_path / "queue").mkdir()
    check = {"sha": "e" * 40, "mode": runner.LAND_GATE_MODE, runner.PER_COMMIT_KEY: "fast", "merge": False, "priority": 2}

    def with_queued(queued):
        for path in (tmp_path / "queue").glob("*.json"):
            path.unlink()
        runner.atomic_write_json(tmp_path / "queue" / "queued.json", queued)
        stop = runner.LaneStop(enabled=True)
        with ThreadPoolExecutor(max_workers=1) as pool:
            lane = pool.submit(runner.run_step, _sh("sleep 2"), cwd=tmp_path, env=os.environ.copy(),
                               log_path=tmp_path / "build.log", stop=stop)
            yielded = runner.yield_branch_to_release(check, stop, [lane])
            return yielded, lane.result(timeout=10)

    # An ordinary land, not only an urgent one, stops the check, and the daemon puts it back.
    land = {"sha": "d" * 40, "mode": "land", "priority": 2}
    yielded, lane = with_queued(land)
    assert yielded == land["sha"] and lane["stopped"]
    # Another per-commit check or a pre-gate is no reason to stop.
    for peer in ({"sha": "f" * 40, "mode": "fast", "priority": 2}, {"sha": "a" * 40, "mode": "pregate", "priority": 3}):
        yielded, lane = with_queued(peer)
        assert yielded is None and lane["exit_code"] == 0


def test_per_commit_modes_have_no_lanes_of_their_own() -> None:
    runner = _load("ci_runner")
    for mode in runner.PER_COMMIT_MODES:
        with pytest.raises(ValueError, match="land gate"):
            runner.run_ci_job({"sha": "a" * 40, "mode": mode})


def test_a_change_already_carried_by_one_ahead_of_it_lands_with_it_or_waits_for_it(tmp_path: Path, monkeypatch) -> None:
    # 05:31Z: alkaid's two branches were built on ukdah's, which was red; they were reported
    # "already in integration" and had not landed. Their fate is the carrying change's.
    w = _land_world(tmp_path, monkeypatch)
    runner, src, mirror = w["runner"], w["src"], w["mirror"]
    carrier = _branch(w, "work/carrier", {"carried.txt": "x\n"})
    # A branch built on the carrier: the carrier's commit, then one of its own that changes nothing.
    _git(src, "switch", "-q", "-c", "work/rider", carrier)
    _git(src, "commit", "-q", "--allow-empty", "-m", "rider's own commit, empty")
    rider = _git(src, "rev-parse", "HEAD")
    _git(src, "push", "-q", str(mirror), f"{rider}:refs/ci/commit-rider")
    _git(src, "switch", "-q", "integration/one-state")
    gates: list[str] = []

    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates, red_if_tree_has="carried.txt"))
    out = runner.run_land_batch(_land_jobs(carrier, rider))
    assert out[carrier]["status"] == "FAIL" and out[rider] is None
    assert runner.integration_tip() == w["tip"]
    assert [json.loads(p.read_text(encoding="utf-8"))["sha"] for p in (tmp_path / "queue").glob("*.json")] == [rider]
    for p in (tmp_path / "queue").glob("*.json"):
        p.unlink()

    gates.clear()
    monkeypatch.setattr(runner, "run_ci_job", _fake_gate(runner, mirror, gates))
    out = runner.run_land_batch(_land_jobs(carrier, rider))
    top = runner.integration_tip()
    assert out[carrier]["status"] == out[rider]["status"] == "PASS"
    assert out[carrier]["landed_as"] == out[rider]["landed_as"] == top and len(gates) == 1
    assert out[rider]["integration"]["advanced"] is True


def test_the_formal_paths_are_the_extractions_inputs_and_the_model_every_proof_imports() -> None:
    runner = _load("ci_runner")
    for path in (
        "rust/exact/src/custody.rs",
        "rust/exact/Cargo.toml",
        "rust/xtask/src/formal.rs",
        "rust/rust-toolchain.toml",
        "lean/Exact/Funs.lean",
        "lean/lakefile.lean",
        "lean/lean-toolchain",
        "lean/lake-manifest.json",
    ):
        assert runner.touches_formal([path]), path
    for path in ("rust/xtask/src/main.rs", "lean/SemArb/Realization/Conservation.lean", "rust/exactly/x.rs", "rust/view/src/lib.rs"):
        assert not runner.touches_formal([path]), path
    assert runner.touches_formal(["docs/x.md", "rust/exact/src/lib.rs"])


def _formal_world(tmp_path: Path, monkeypatch) -> dict:
    w = _land_world(tmp_path, monkeypatch)
    runner, src, mirror = w["runner"], w["src"], w["mirror"]
    for name, path in (
        ("PREWARM_WT", tmp_path / "prewarm-wt"),
        ("PREWARM_DIR", tmp_path / "prewarm"),
        ("IN_PROGRESS_DIR", tmp_path / "in_progress"),
        ("LOGS_ROOT", tmp_path / "logs"),
        ("SHM_ROOT", tmp_path / "shm"),
        ("FAST_LAKE_BUILDS", tmp_path / "lake-builds"),
    ):
        monkeypatch.setattr(runner, name, path)
    (tmp_path / "in_progress").mkdir()

    def branch(name: str, files: dict) -> str:
        _git(src, "switch", "-q", "-c", name, w["tip"])
        for f, text in files.items():
            (src / f).parent.mkdir(parents=True, exist_ok=True)
            (src / f).write_text(text, encoding="utf-8")
        _git(src, "add", "-A")
        _git(src, "commit", "-q", "-m", f"{name} change")
        sha = _git(src, "rev-parse", "HEAD")
        _git(src, "push", "-q", str(mirror), f"{sha}:refs/ci/commit-{name.replace('/', '-')}")
        _git(src, "switch", "-q", "integration/one-state")
        return sha

    w["branch"] = branch
    return w


def test_prewarm_takes_queued_changes_in_queue_order_and_skips_the_running_held_and_done(
    tmp_path: Path, monkeypatch
) -> None:
    w = _formal_world(tmp_path, monkeypatch)
    runner, tip = w["runner"], w["tip"]
    q = tmp_path / "queue"
    jobs = {
        "late": {"sha": "1" * 40, "mode": "land", "priority": 0, "submitted_utc": "2026-12-14T06:00:03Z"},
        "early": {"sha": "2" * 40, "mode": "land", "priority": 0, "submitted_utc": "2026-12-14T06:00:01Z"},
        "branch": {"sha": "3" * 40, "mode": "release", "priority": 2, "submitted_utc": "2026-12-14T05:00:00Z"},
        "bin": {"sha": "4" * 40, "mode": "build-bin", "priority": 1, "submitted_utc": "2026-12-14T05:00:00Z"},
        "running": {"sha": "5" * 40, "mode": "land", "priority": 0, "submitted_utc": "2026-12-14T06:00:00Z"},
        "held": {"sha": "6" * 40, "mode": "land", "priority": 0, "submitted_utc": "2026-12-14T06:00:02Z"},
        "done": {"sha": "7" * 40, "mode": "land", "priority": 0, "submitted_utc": "2026-12-14T06:00:04Z"},
    }
    for name, job in jobs.items():
        runner.atomic_write_json(q / f"{name}.json", job)
    # The batch the runner holds now is in in_progress/; its gate runs the formal step itself.
    runner.atomic_write_json(tmp_path / "in_progress" / "running.json", jobs["running"])
    runner.set_hold("6" * 40, "liesma", "")
    runner.atomic_write_json(runner._prewarm_record_path("7" * 40, tip), {"prewarmed": True})
    order = [j["sha"][0] for j in runner.prewarm_candidates(tip)]
    assert order == ["2", "1", "3"]
    # A record is per tip: on a new tip, the change is pre-warmed again.
    assert "7" in [j["sha"][0] for j in runner.prewarm_candidates("f" * 40)]


def test_direct_release_owns_its_formal_build_even_before_dequeue(tmp_path: Path, monkeypatch) -> None:
    w = _formal_world(tmp_path, monkeypatch)
    runner = w["runner"]
    queued = tmp_path / "queue" / "direct.json"
    job = {"sha": w["second"], "mode": "release-gate", "merge": True, "priority": -1}
    runner.atomic_write_json(queued, job)
    assert runner.prewarm_candidates(w["tip"]) == []
    runner.atomic_write_json(queued, dict(job, mode="land"))
    assert runner.prewarm_candidates(w["tip"]) == [dict(job, mode="land")]


def test_prewarm_runs_the_formal_step_on_the_change_as_it_would_land_and_only_when_it_touches_it(
    tmp_path: Path, monkeypatch
) -> None:
    w = _formal_world(tmp_path, monkeypatch)
    runner, tip, mirror = w["runner"], w["tip"], w["mirror"]
    plain = w["branch"]("work/plain", {"docs.txt": "words\n"})
    formal = w["branch"]("work/formal", {"rust/exact/src/lib.rs": "pub fn f() {}\n", "lean/Exact/Funs.lean": "def f := 0\n"})
    ran: list = []

    def fake_run_step(cmd, *, cwd, env, log_path, stop=None):
        tree = _git(cwd.parent, "rev-parse", "HEAD")
        ran.append({"cmd": cmd, "cwd": cwd, "tree": tree, "env": env})
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(
            "   Compiling xtask\n" + json.dumps({"action": "ci-checks", "exact_model": {"receipt_hit": False}, "timings_ms": {"charon_aeneas_extract": 299894}}, indent=2) + "\n",
            encoding="utf-8",
        )
        return {"cmd": cmd, "exit_code": 0, "elapsed_ms": 5, "log": str(log_path)}

    monkeypatch.setattr(runner, "run_step", fake_run_step)
    monkeypatch.setattr(runner, "base_rustflags", lambda work_dir, path_env: ("mold", ""))

    untouched = runner.prewarm_one({"sha": plain, "mode": "land"}, tip)
    assert untouched["prewarmed"] is False and "leaves the extraction" in untouched["reason"] and ran == []

    record = runner.prewarm_one({"sha": formal, "mode": "land"}, tip)
    assert record["prewarmed"] is True and record["extraction_receipt_hit"] is False
    assert record["timings_ms"] == {"charon_aeneas_extract": 299894}
    (step,) = ran
    assert step["cmd"][:3] == ["nice", "-n", str(runner.PREWARM_NICE)] and step["cmd"][-1] == "ci-checks"
    # It checks the tree the gate will: the change replayed onto the tip, in its own worktree.
    assert step["cwd"] == runner.PREWARM_WT / "rust"
    assert _git(mirror, "rev-parse", f"{step['tree']}^") == tip and step["tree"] == record["tree"]
    assert step["env"]["CARGO_TARGET_DIR"] == str(runner.PREWARM_TARGET)
    # It leaves no ref behind: the candidate is the land job's to name, if it ever lands.
    assert _git(mirror, "for-each-ref", "refs/ci/land") == ""
    # Its Lean build sits in the shared directory for the replayed model.
    assert (runner.PREWARM_WT / "lean" / ".lake" / "build").resolve().parent == (tmp_path / "lake-builds").resolve()
    assert runner._prewarm_record_path(formal, tip).is_file()
    assert [j["sha"] for j in runner.prewarm_candidates(tip)] == []


def test_lake_build_dir_seeds_from_an_idle_build_and_keeps_one_lake_is_writing(tmp_path: Path) -> None:
    import fcntl

    runner = _load("ci_runner")
    builds = tmp_path / "builds"
    builds.mkdir()
    idle = builds / "aaaaaaaaaaaaaaaa"
    busy = builds / "bbbbbbbbbbbbbbbb"
    for d, text in ((idle, "idle"), (busy, "busy")):
        d.mkdir()
        (d / "Exact.olean").write_text(text, encoding="utf-8")
    now = time.time_ns()
    os.utime(idle, ns=(now - 2_000_000_000, now - 2_000_000_000))
    os.utime(busy, ns=(now - 1_000_000_000, now - 1_000_000_000))
    # Another process's Lake build holds the most recently used directory (xtask: <dir>.lock).
    holder = (builds / f"{busy.name}.lock").open("a", encoding="utf-8")
    fcntl.flock(holder.fileno(), fcntl.LOCK_EX)
    try:
        work = tmp_path / "work"
        (work / "lean" / "Exact").mkdir(parents=True)
        (work / "lean" / "Exact" / "Funs.lean").write_text("a new model\n", encoding="utf-8")
        chosen = runner.select_lake_build_dir(work, builds, kept=1)
        assert chosen["seeded_from"] == idle.name
        assert (Path(chosen["dir"]) / "Exact.olean").read_text(encoding="utf-8") == "idle"
        # Past `kept`, the idle build goes; the one Lake is writing stays until it is released.
        assert busy.is_dir() and not idle.exists()
    finally:
        holder.close()
    (work / "lean" / "Exact" / "Funs.lean").write_text("a third model\n", encoding="utf-8")
    runner.select_lake_build_dir(work, builds, kept=1)
    assert not busy.exists() and not (builds / f"{busy.name}.lock").exists()


def test_a_submission_is_filed_under_the_branch_it_submits_not_the_one_checked_out(tmp_path: Path) -> None:
    ci = _load("ci")
    repo = tmp_path / "semarb-liesma"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "work/liesma")
    first = _commit(repo, "a.txt", "a\n")
    _git(repo, "branch", "work/brachium-decide")
    _git(repo, "branch", "work/alkaid-memory", first)
    # Submitting HEAD: the branch checked out.
    assert ci.detect_submitter(repo) == "work/liesma@semarb-liesma"
    # Submitting other branches from this worktree: each under its own, so neither replaces the other.
    assert ci.detect_submitter(repo, "work/brachium-decide") == "work/brachium-decide@semarb-liesma"
    assert ci.detect_submitter(repo, "work/alkaid-memory") == "work/alkaid-memory@semarb-liesma"
    # Submitting a commit: no branch, so it replaces nothing and nothing replaces it.
    assert ci.detect_submitter(repo, first) == "detached@semarb-liesma"
    assert ci.detect_submitter(repo, first[:12]) == "detached@semarb-liesma"
    runner = _load("ci_runner")
    assert runner.branch_of({"submitted_by": ci.detect_submitter(repo, first)}) == ""


def test_a_unit_whose_compile_was_killed_between_its_outputs_and_its_fingerprint_is_rebuilt(
    tmp_path: Path, monkeypatch
) -> None:
    runner = _load("ci_runner")
    monkeypatch.setattr(runner, "REPAIRS_LOG", tmp_path / "repairs.jsonl")
    target = tmp_path / "ci-release"
    t0 = 1_797_000_000_000_000_000

    def unit(rel: str, fingerprint_ns: int, outputs: dict) -> Path:
        u = target / rel
        (u / "fingerprint").mkdir(parents=True)
        (u / "out").mkdir()
        for name in ("dep-lib-exact", "lib-exact", "lib-exact.json"):
            f = u / "fingerprint" / name
            f.write_text("fp", encoding="utf-8")
            os.utime(f, ns=(fingerprint_ns, fingerprint_ns))
        for name, ns in outputs.items():
            f = u / "out" / name
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text("out", encoding="utf-8")
            os.utime(f, ns=(ns, ns))
        return u

    s = 1_000_000_000
    # A compile stopped after rustc wrote the new .rmeta and before the .rlib and the fingerprint:
    # the shape 56b1c7f9's stopped gate left for exact on 14 Dec, 07:12Z.
    torn = unit("xtask-cache/gate-test/release/build/exact/cb9ba3aa4edadae2", t0, {
        "libexact-cb9ba3aa4edadae2.rlib": t0 - 60 * s,
        "libexact-cb9ba3aa4edadae2.rmeta": t0 + 20 * s,
    })
    # A completed compile: Cargo wrote the fingerprint after the outputs.
    whole = unit("release/build/exact/1111111111111111", t0 + 5 * s, {
        "libexact-1111111111111111.rmeta": t0,
        "libexact-1111111111111111.rlib": t0 + 3 * s,
    })
    # A build script's own tree below out/ (written by the script, before its fingerprint too,
    # but at any depth) is not a unit output.
    script = unit("release/build/aws-lc-sys/2222222222222222", t0, {"include/openssl/aes.h": t0 + 99 * s})
    # Directories that hold no units are not walked.
    (target / "release" / "deps" / "x" / "fingerprint").mkdir(parents=True)
    (target / "release" / "deps" / "x" / "out").mkdir()

    assert runner.torn_units(target) == [torn]
    assert runner.repair_torn_units([target, tmp_path / "absent"]) == [str(torn)]
    assert not torn.exists() and whole.is_dir() and script.is_dir()
    logged = [json.loads(line) for line in (tmp_path / "repairs.jsonl").read_text().splitlines()]
    assert logged[0]["removed"] == [str(torn)]
    assert runner.repair_torn_units([target]) == []


def test_a_red_batchs_green_prefix_lands_before_the_bisection_gates_what_follows(tmp_path: Path, monkeypatch) -> None:
    w = _land_world(tmp_path, monkeypatch)
    runner, mirror = w["runner"], w["mirror"]
    shas = [_branch(w, f"work/b{i}", {f"b{i}.txt": f"{i}\n"}) for i in range(5)]
    gates: list[str] = []
    tips_at_gate: list[str] = []
    monkeypatch.setattr(
        runner,
        "run_ci_job",
        _fake_gate(runner, mirror, gates, red_if_tree_has="b3.txt", on_gate=lambda: tips_at_gate.append(runner.integration_tip())),
    )
    out = runner.run_land_batch(_land_jobs(*shas))
    # Gates: c5 red, c2 green, c3 green, c4 red. Each green prefix is on integration before the
    # next gate starts: c3's gate runs with c2 landed, and c4's with c3 landed.
    assert len(gates) == 4
    assert tips_at_gate[0] == tips_at_gate[1] == w["tip"]
    assert tips_at_gate[2] == gates[1] and tips_at_gate[3] == gates[2]
    assert runner.integration_tip() == gates[2] == out[shas[0]]["landed_as"]
    assert out[shas[0]]["integration"]["advanced"] is True
    moves = [json.loads(line) for line in (tmp_path / "integration.jsonl").read_text().splitlines()]
    assert [(m["from"], m["to"]) for m in moves] == [(w["tip"], gates[1]), (gates[1], gates[2])]
    assert [out[s]["status"] if out[s] else None for s in shas] == ["PASS", "PASS", "PASS", "FAIL", None]


@pytest.mark.parametrize("arrival", ["release-gate", "next", "hold", "held-next", "ordinary"])
def test_bisection_rechecks_the_queue_after_landing_a_green_prefix(tmp_path: Path, monkeypatch, arrival: str) -> None:
    world = _land_world(tmp_path, monkeypatch)
    runner, mirror = world["runner"], world["mirror"]
    shas = [_branch(world, f"work/b{i}", {f"b{i}.txt": f"{i}\n"}) for i in range(5)]
    jobs = _land_jobs(*shas)
    gates = []
    incoming = {**jobs[0], "sha": "f" * 40, "submitted_by": "work/urgent@wt"}

    def submit_during_second_gate():
        if len(gates) != 2:
            return
        if arrival == "hold":
            runner.set_hold(shas[3], "owner", "withdrawn")
            return
        if arrival == "release-gate":
            incoming.update(mode="release-gate", priority=-1, merge=True)
        if arrival in ("next", "held-next"):
            incoming["next"] = True
        if arrival == "held-next":
            runner.set_hold(incoming["sha"], "owner", "pending")
        runner.atomic_write_json(runner.QUEUE_DIR / "incoming.json", incoming)

    gate = _fake_gate(runner, mirror, gates, red_if_tree_has="b3.txt", on_gate=submit_during_second_gate)
    monkeypatch.setattr(runner, "run_ci_job", gate)
    results = runner.run_land_batch(jobs)
    if arrival in ("held-next", "ordinary"):
        assert len(gates) == 4 and results[shas[3]]["status"] == "FAIL"
        return
    assert len(gates) == 2 and runner.integration_tip() == gates[1]
    assert [results[sha]["status"] if results[sha] else None for sha in shas] == ["PASS", "PASS", None, None, None]
    queued = {job["sha"]: job["submitted_utc"] for _, job in runner._read_queue() if job["sha"] in shas}
    assert queued == {job["sha"]: job["submitted_utc"] for job in jobs[2:]}
    assert runner.pick_next_job()[1]["sha"] == (shas[2] if arrival == "hold" else incoming["sha"])


def test_every_verdict_names_the_quarantine_the_tree_states() -> None:
    import tomllib

    runner = _load("ci_runner")
    stated = runner.quarantine(ROOT)
    config = tomllib.loads((ROOT / "rust" / ".config" / "nextest.toml").read_text(encoding="utf-8"))
    assert stated == config["profile"]["default"].get("default-filter", "")
    # No test is quarantined: the two lesson tests left it with their fix (4d8bd373).
    assert stated == ""
    assert runner.quarantine(ROOT / "absent") == ""


def _gate_world(tmp_path: Path, monkeypatch):
    """run_ci_job's gate body with its outside steps stubbed: the checkout, the cargo and Python
    lanes, the timing reports. What it hands each step and what it writes are its own."""
    runner = _load("ci_runner")
    fast = tmp_path / "fast"
    (fast / "ci-release" / "release" / "deps").mkdir(parents=True)
    (fast / "ci-release" / "release" / "deps" / "libdep.rlib").write_text("dep\n", encoding="utf-8")
    (fast / "ci-clippy").mkdir()
    for name, value in {
        "FAST_ROOT": fast,
        "VERDICTS_DIR": tmp_path / "verdicts",
        "LOGS_ROOT": tmp_path / "logs",
        "SHM_ROOT": tmp_path / "shm",
        "TEST_PRIORITIES": tmp_path / "priorities.toml",
    }.items():
        monkeypatch.setattr(runner, name, value)
    monkeypatch.setattr(runner, "WORK_DIR", tmp_path / "checkout")
    monkeypatch.setattr(runner, "checkout_commit", lambda sha, log_dir: {"ok": True, "elapsed_ms": 1})
    monkeypatch.setattr(runner, "base_rustflags", lambda work_dir, path_env: ("mold", ""))
    monkeypatch.setattr(runner, "repair_torn_units", lambda dirs: [])
    steps: list[dict] = []

    def fake_step(argv, *, cwd, env, log_path, stop):
        steps.append({"argv": argv, "env": dict(env)})
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(getattr(runner, "_fake_gate_log", ""), encoding="utf-8")
        return {"cmd": argv, "exit_code": 0, "elapsed_ms": 1}

    monkeypatch.setattr(runner, "run_step", fake_step)
    monkeypatch.setattr(runner, "run_python_suite", lambda *a, **k: {"exit_code": 0, "elapsed_ms": 1})
    monkeypatch.setattr(runner, "cargo_build_timings", lambda *a, **k: {})
    monkeypatch.setattr(runner, "release_targets", lambda work_dir, env: {"desk": "bin", "quotes": "example"})
    published: list[str] = []
    monkeypatch.setattr(runner, "publish_release_gate_binaries", lambda sha, *a, **k: published.append(sha) or {"desk": {}})
    return runner, fast, steps, published


def test_a_land_gate_compiles_incrementally_in_its_own_targets_and_publishes_nothing(tmp_path: Path, monkeypatch) -> None:
    runner, fast, steps, published = _gate_world(tmp_path, monkeypatch)
    sha = "a" * 40
    verdict = runner.run_ci_job({"sha": sha, "mode": runner.LAND_GATE_MODE})
    assert verdict["status"] == "PASS" and verdict["mode"] == "land-gate"
    env = steps[0]["env"]
    assert env["SEMARB_XTASK_GATE_LAND"] == "1"
    assert env["SEMARB_XTASK_TEST_CACHE"] == str(fast / "ci-test-results")
    assert env["CARGO_TARGET_DIR"] == str(fast / "ci-land")
    assert env["SEMARB_XTASK_CLIPPY_DIR"] == str(fast / "ci-clippy-land")
    # The land target starts as the release target's copy: its dependencies are built already.
    assert (fast / "ci-land" / "release" / "deps" / "libdep.rlib").read_text(encoding="utf-8") == "dep\n"
    assert (fast / "ci-clippy-land").is_dir()
    # No binary is published from it, and its verdict is not a release gate's.
    assert published == [] and verdict["published_bins"] == {}
    assert (tmp_path / "verdicts" / "land-gate" / f"{sha}.json").is_file()
    assert not (tmp_path / "verdicts" / "release-gate" / f"{sha}.json").exists()


def test_a_release_gate_keeps_the_shipping_target_and_publishes_what_it_tested(tmp_path: Path, monkeypatch) -> None:
    runner, fast, steps, published = _gate_world(tmp_path, monkeypatch)
    # The suite itself runs inside a land gate, whose environment states the land build: a
    # release gate started from it is a release gate still.
    monkeypatch.setenv("SEMARB_XTASK_GATE_LAND", "1")
    monkeypatch.setenv("SEMARB_XTASK_TEST_CACHE", "/fast/ci-test-results")
    sha = "b" * 40
    verdict = runner.run_ci_job({"sha": sha, "mode": "release-gate", "priority": 0, "land_candidate": True})
    assert verdict["status"] == "PASS"
    env = steps[0]["env"]
    assert "SEMARB_XTASK_GATE_LAND" not in env
    # Incremental land receipts cannot authorize a shipping binary.
    assert "SEMARB_XTASK_TEST_CACHE" not in env
    assert env["CARGO_TARGET_DIR"] == str(fast / "ci-release")
    assert env["SEMARB_XTASK_CLIPPY_DIR"] == str(fast / "ci-clippy")
    assert env["CARGO_INCREMENTAL"] == "0"
    assert published == [sha]
    assert steps[1]["argv"][-2:] == ["--example", "quotes"]
    assert (tmp_path / "verdicts" / "release-gate" / f"{sha}.json").is_file()
    # A release gate never makes the land targets.
    assert not (fast / "ci-land").exists()


def test_a_historical_release_cannot_evict_shipping_units(tmp_path, monkeypatch):
    runner, fast, steps, published = _gate_world(tmp_path, monkeypatch)
    sha = "f" * 40
    verdict = runner.run_ci_job({"sha": sha, "mode": "release-gate", "priority": 2})
    assert verdict["status"] == "PASS" and published == [sha]
    env = steps[0]["env"]
    assert env["SEMARB_XTASK_CLIPPY_DIR"] == str(fast / "ci-clippy-branch")
    assert env["CARGO_TARGET_DIR"] == str(fast / "ci-artifacts")
    unit = Path("release/deps/libdep.rlib")
    (fast / "ci-artifacts" / unit).write_bytes(b"old")
    assert (fast / "ci-release" / unit).read_bytes() == b"dep\n"


def test_a_seeded_target_is_copied_once_and_never_half(tmp_path: Path, monkeypatch) -> None:
    runner = _load("ci_runner")
    monkeypatch.setattr(runner, "FAST_ROOT", tmp_path)
    (tmp_path / "seed" / "deps").mkdir(parents=True)
    (tmp_path / "seed" / "deps" / "a").write_text("1", encoding="utf-8")
    # A copy a stop cut short is staged beside the target, never in its place.
    (tmp_path / ".made.seeding").mkdir()
    (tmp_path / ".made.seeding" / "partial").write_text("x", encoding="utf-8")
    made = runner.seeded_target("made", "seed")
    assert (made / "deps" / "a").read_text(encoding="utf-8") == "1"
    assert not (made / "partial").exists() and not (tmp_path / ".made.seeding").exists()
    # Once made, the target is its own: the seed's later contents never reach it.
    (tmp_path / "seed" / "deps" / "b").write_text("2", encoding="utf-8")
    runner.seeded_target("made", "seed")
    assert not (made / "deps" / "b").exists()
    # With no seed there is nothing to copy, and the target is made by its first build.
    assert runner.seeded_target("other", "absent") == tmp_path / "other"
    assert not (tmp_path / "other").exists()


def test_a_release_gate_staging_asks_for_ranks_ahead_of_lands_and_a_merge_candidate_does_not() -> None:
    runner = _load("ci_runner")
    land = {"mode": "land", "priority": 0}
    staging = {"mode": "release-gate", "priority": 0}
    candidate = {"mode": "release-gate", "merge": True, "priority": 0}
    next_land = {"mode": "land", "priority": 0, "next": True}
    urgent = dict(candidate, priority=-1)
    assert runner.queue_rank(next_land) < runner.queue_rank(urgent) < runner.queue_rank(staging)
    assert runner.queue_rank(staging) < runner.queue_rank(land)
    assert runner.queue_rank(staging) == runner.queue_rank({"mode": "build-bin", "priority": 1})
    assert runner.queue_rank(candidate) == runner.queue_rank(land)


CACHED_RUN_LOG = """semarb test cache: {"binaries": 3, "ran": 1, "cached": 2, "recorded": 1, "cached_binaries": ["desk", "view"], "inputs_sha256": "ab"}
        PASS [cached from 0123456789ab] desk live_vs_replay_equivalence_on_real_four_venue_tapes
        PASS [cached from 0123456789ab] view state::merges
        PASS [  12.500s] (1/1) capture::it ops::captures_fold_restarts
     Summary [  12.600s] 1 test run: 1 passed, 0 skipped
"""


def test_the_runner_reads_a_land_gates_record_and_counts_only_the_tests_it_ran(tmp_path: Path) -> None:
    runner = _load("ci_runner")
    log = tmp_path / "xtask_gate.log"
    log.write_text(CACHED_RUN_LOG, encoding="utf-8")
    parsed = runner.parse_nextest_log(log)
    assert parsed["cache"]["cached"] == 2 and parsed["cache"]["cached_binaries"] == ["desk", "view"]
    # A reused pass is not a test this run ran: it is neither counted nor among the slowest.
    assert parsed["parsed"] == 1
    assert [row["test"] for row in parsed["slowest"]] == ["capture::it ops::captures_fold_restarts"]
    assert parsed["unaccounted"] == 0


def test_a_run_that_took_binaries_from_the_record_leaves_the_priorities_as_the_last_full_run_wrote_them(
    tmp_path: Path, monkeypatch
) -> None:
    runner, fast, steps, published = _gate_world(tmp_path, monkeypatch)
    priorities = tmp_path / "priorities.toml"
    priorities.write_text("# the last full run's\n", encoding="utf-8")
    runner._fake_gate_log = CACHED_RUN_LOG
    verdict = runner.run_ci_job({"sha": "c" * 40, "mode": runner.LAND_GATE_MODE})
    assert verdict["status"] == "PASS"
    assert verdict["lanes"]["xtask_gate"]["tests"]["cache"]["cached"] == 2
    assert priorities.read_text(encoding="utf-8") == "# the last full run's\n"
    # A run that ran every binary writes them as before.
    runner._fake_gate_log = CACHED_RUN_LOG.replace('"cached": 2', '"cached": 0')
    runner.run_ci_job({"sha": "d" * 40, "mode": runner.LAND_GATE_MODE})
    assert "filter = 'test(=ops::captures_fold_restarts)'" in priorities.read_text(encoding="utf-8")

def test_release_targets_match_host_and_cargo():
    runner = _load("ci_runner")
    targets = runner.release_targets(ROOT, os.environ)
    host = json.loads((ROOT / "deploy/hosts/ashburn.json").read_text())
    for binary in host["binaries"]:
        assert targets[binary["name"]] == ("example" if binary.get("example") else "bin")
    assert "xtask" not in targets


def test_failed_example_blocks_publication(tmp_path, monkeypatch):
    runner, _, _, published = _gate_world(tmp_path, monkeypatch)
    run_step = runner.run_step

    def fail_example(argv, **kwargs):
        if "--example" in argv:
            return {"exit_code": 1}
        return run_step(argv, **kwargs)

    monkeypatch.setattr(runner, "run_step", fail_example)
    verdict = runner.run_ci_job({"sha": "e" * 40, "mode": "release-gate"})
    assert verdict["red_lanes"] == ["examples"]
    assert verdict["status"] == "FAIL"
    assert published == []


def test_release_submissions_join_only_a_gate_covering_their_request(tmp_path, monkeypatch):
    runner = _load("ci_runner")
    for name in ("IN_PROGRESS_DIR", "QUEUE_DIR", "DROPPED_DIR", "VERDICTS_DIR"):
        monkeypatch.setattr(runner, name, tmp_path / name)
    runner.IN_PROGRESS_DIR.mkdir()
    job = {"sha": "351d6ef4b3a95047911df6671e1c56dfdc5af0d1", "mode": "release-gate",
           "priority": -1, "merge": True, "submitted_by": "work/pili-wave1@maasym-queue-speed"}
    active = runner.IN_PROGRESS_DIR / "shipping.json"
    active.write_text(json.dumps(job))
    other = dict(job, priority=0, submitted_by="work/pili-wave1@semarb-integration")
    assert runner.enqueue_job(other)["state"] == "running"
    assert not runner.QUEUE_DIR.exists()
    for option in ("force", "all_lanes"):
        assert runner.enqueue_job(dict(other, **{option: True}))["state"] == "queued"
    active.write_text(json.dumps(dict(job, merge=False)))
    assert runner.enqueue_job(other)["state"] == "queued"
    wip = dict(job, ref="refs/ci/wip-20079593507e", merge=False, priority=2)
    assert runner.queue_rank(other) < runner.queue_rank(wip)


@pytest.mark.parametrize("mode", ["release", "release-gate"])
def test_shipping_job_reclaims_the_slot_from_a_running_branch(tmp_path, monkeypatch, mode):
    runner = _load("ci_runner")
    monkeypatch.setattr(runner, "QUEUE_DIR", tmp_path)
    monkeypatch.setattr(runner, "HOLDS_DIR", tmp_path / "holds")
    release = {"sha": "b" * 40, "mode": "release-gate", "priority": -1, "merge": True}
    runner.atomic_write_json(tmp_path / "release.json", release)
    branch = {"sha": "a" * 40, "mode": mode, "priority": 2}
    stop = runner.LaneStop(enabled=True)
    with ThreadPoolExecutor(max_workers=1) as pool:
        lane = pool.submit(runner.run_step, _sh("sleep 20"), cwd=tmp_path, env=os.environ.copy(),
                           log_path=tmp_path / "build.log", stop=stop)
        for protected in (release, dict(branch, priority=0), dict(branch, force=True)):
            assert runner.yield_branch_to_release(protected, stop, [lane]) is None
        assert runner.yield_branch_to_release(branch, stop, [lane]) == release["sha"]
        assert lane.result(timeout=5)["stopped"] == stop.reason
    assert (tmp_path / "release.json").exists()

def test_only_an_unheld_descendant_supersedes_an_integration(tmp_path, monkeypatch):
    world = _land_world(tmp_path, monkeypatch)
    runner = world["runner"]
    active = {"mode": "release-gate", "merge": True, "priority": -2, "sha": world["first"]}
    pending = runner.QUEUE_DIR / "pending.json"
    runner.atomic_write_json(pending, dict(active, sha=world["base"]))
    assert runner.release_successor(active) is None
    runner.atomic_write_json(pending, dict(active, sha=world["second"], merge=False))
    assert runner.release_successor(active) is None
    runner.atomic_write_json(pending, dict(active, sha=world["second"]))
    assert runner.release_successor(active) == world["second"]
    assert runner.release_successor(dict(active, sha=world["tip"])) is None
    assert runner.release_successor(dict(active, force=True)) is None
    assert runner.release_successor(dict(active, all_lanes=True)) is None
    runner.atomic_write_json(runner.QUEUE_DIR / "active.json", active)
    assert runner.pick_next_job()[1]["sha"] == world["second"]
    assert runner.dropped_record_path("release-gate", world["first"]).exists()


def test_verified_products_reject_a_different_revision_and_file(tmp_path):
    runner = _load("ci_runner")
    binary = tmp_path / "desk"
    binary.write_bytes(b"product")
    manifest = tmp_path / "verified.json"
    sha = "a" * 40
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    payload = {"git_head": sha, "release_binaries": {"executables": {"desk": digest}}}
    runner.atomic_write_json(manifest, payload)
    targets = {"desk": "bin"}
    assert runner.verify_products(manifest, sha, tmp_path, targets) == payload
    with pytest.raises(ValueError, match="different source"):
        runner.verify_products(manifest, "b" * 40, tmp_path, targets)
    binary.write_bytes(b"altered")
    with pytest.raises(ValueError, match="changed"):
        runner.verify_products(manifest, sha, tmp_path, targets)


def test_gate_clock_starts_at_source_publication_and_rejects_a_mismatched_ref(tmp_path, monkeypatch):
    runner = _load("ci_runner")
    for name in ("REPO_BARE", "QUEUE_DIR", "VERDICTS_DIR", "DROPPED_DIR", "IN_PROGRESS_DIR"):
        monkeypatch.setattr(runner, name, tmp_path / name)
    sha = "b" * 40
    ref = f"refs/ci/commit-{sha[:12]}"
    source = runner.REPO_BARE / ref
    source.parent.mkdir(parents=True)
    source.write_text(sha + "\n")
    os.utime(source, (100, 100))
    job = {"sha": sha, "mode": "release-gate", "ref": ref, "priority": -1, "merge": True}
    runner.enqueue_job(job)
    path, queued = runner._read_queue()[0]
    assert queued["published_ns"] == 100_000_000_000 < queued["enqueued_ns"]
    path.unlink()
    source.write_text("a" * 40)
    runner.enqueue_job(job)
    assert "published_ns" not in runner._read_queue()[0][1]


def test_runner_upgrade_requires_its_own_green_suite_and_leaves_application_tip_alone(tmp_path, monkeypatch):
    world = _land_world(tmp_path, monkeypatch)
    runner = world["runner"]
    root = tmp_path / "scheduler"
    root.mkdir()
    monkeypatch.setattr(runner, "CI_ROOT", root)
    monkeypatch.setattr(runner, "VENV_BIN", root)
    dest = root / "ci_runner.py"
    dest.write_text("old")
    checkout = tmp_path / "candidate"
    subprocess.run(["git", "clone", "-q", str(runner.REPO_BARE), str(checkout)], check=True)
    candidate = checkout / ".agents/tools/ci_runner.py"
    candidate.parent.mkdir(parents=True, exist_ok=True)
    candidate.write_text("print('verified')\n")
    _git(checkout, "add", ".")
    _git(checkout, "-c", "user.email=test@local", "-c", "user.name=Test", "commit", "-qm", "runner")
    sha = _git(checkout, "rev-parse", "HEAD")
    _git(checkout, "push", "origin", "HEAD:refs/ci/runner")
    tip = runner.integration_tip()
    suite = root / "pytest"
    suite.symlink_to("/usr/bin/false")
    with pytest.raises(subprocess.CalledProcessError):
        runner.install_runner(sha)
    assert dest.read_text() == "old"
    suite.unlink()
    suite.symlink_to("/usr/bin/true")
    runner.install_runner(sha)
    assert dest.read_bytes() == candidate.read_bytes()
    assert runner.integration_tip() == tip
