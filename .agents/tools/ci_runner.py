#!/usr/bin/env python3
"""Content-addressed release verification runner for SemArb on gate-1.

Owns one canonical warm checkout (/work/ci/work) fed by a bare git mirror
(/work/ci/repo.git), lock-disjoint warm Cargo targets (/fast/ci-{clippy,test,release}),
a RAM-backed test scratch directory (/dev/shm/ci-tmp), and a commit-SHA verdict store
(/work/ci/verdicts/<mode>/<sha>.json).

Zero tarballs, zero `rm -rf` mtime destruction, zero duplicate worker builds, and
zero weakening of any check.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, wait
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any


CI_ROOT = Path(os.environ.get("SEMARB_CI_ROOT", "/work/ci"))
REPO_BARE = CI_ROOT / "repo.git"
WORK_DIR = CI_ROOT / "work"
QUEUE_DIR = CI_ROOT / "queue"
IN_PROGRESS_DIR = CI_ROOT / "in_progress"
VERDICTS_DIR = CI_ROOT / "verdicts"
DROPPED_DIR = CI_ROOT / "dropped"
BINS_DIR = CI_ROOT / "bins"
INTEGRATION_REF = "refs/heads/integration/one-state"
# The merge queue: a change submitted to land is replayed onto the integration tip in this worktree
# of the mirror, and the result is what the release gate runs and what integration moves to.
LAND_MODE = "land"
LAND_WT = CI_ROOT / "land-wt"
HOLDS_DIR = CI_ROOT / "holds"
# A deploy's request for a release gate that the merge queue's own release gate of the same tip is
# already running: the running gate then finishes for it instead of giving way to a land.
CLAIMS_DIR = CI_ROOT / "claims"
# A land job whose green candidate could not move integration because the tip moved during its
# gate (a push by hand) is replayed again on the new tip, this many times at most.
LAND_ATTEMPTS = 3
QUEUE_COMMITTER = {"GIT_COMMITTER_NAME": "SemArb merge queue", "GIT_COMMITTER_EMAIL": "merge-queue@semarb.invalid"}
# The merge queue's release gate of integration's new tip (see follow_with_release): ranked behind
# every land and giving way to one, so a land never waits on a release build.
AUTO_RELEASE = "auto_release"
# A pre-gate: a branch's newest commit, replayed onto the tip and checked by the land gate in the
# gate's own checkout and target while nothing else is queued (see run_pregate_job), so the land
# that follows finds its tests' results recorded and its build warm. It gives way to any other job.
PREGATE_MODE = "pregate"
# Per-commit verdict modes. A branch job in one of these modes whose content is already in
# integration is dropped; release-gate and build-bin jobs name an exact commit's artifacts and stay.
PER_COMMIT_MODES = ("fast", "release")
# The gate a land job's candidates take: every check of the release gate, compiled incrementally
# and publishing no binaries (rust/xtask/src/main.rs, GateBuild). The release gate keeps the
# shipping binaries' target and publishes what it tested; a release is staged from one.
LAND_GATE_MODE = "land-gate"
# A land gate's record of the test binaries that passed (rust/xtask/src/test_cache.rs): a binary
# whose bytes and runtime inputs a passing run recorded is not run again. A release gate has none.
TEST_CACHE_NAME = "ci-test-results"
# Each gate's targets, so neither gate's compile settings ever meet the other's units.
GATE_TARGETS = {
    "release-gate": ("ci-release", "ci-clippy"),
    LAND_GATE_MODE: ("ci-land", "ci-clippy-land"),
}
LOGS_ROOT = Path(os.environ.get("SEMARB_CI_LOGS", "/work/data/ci"))
FAST_ROOT = Path(os.environ.get("SEMARB_CI_FAST", "/fast"))
FAST_WORK_DIR = FAST_ROOT / "ci-work"
FAST_LAKE_PACKAGES = FAST_ROOT / "ci-lake-packages"
FAST_LAKE_BUILDS = FAST_ROOT / "ci-lake-builds"
LAKE_BUILDS_KEPT = 6
SHM_ROOT = Path(os.environ.get("SEMARB_CI_SHM", "/dev/shm/ci-tmp"))
# Where the desk's shared-memory segments live in production (/dev/shm/semarb-cells-<tape>, the
# market-data plane), and the names in it the desk's own processes take (see shm_guard).
SHARED_MEMORY = Path(os.environ.get("SEMARB_CI_SHARED_MEMORY", "/dev/shm"))
DESK_SHM_PREFIX = "semarb"
SHM_LAKE_PACKAGES = Path(os.environ.get("SEMARB_CI_SHM_LAKE", "/dev/shm/ci-lake-packages"))
VENV_BIN = CI_ROOT / "venv" / "bin"
RUNNER_LOCK = CI_ROOT / "runner.lock"
RUNNER_PID = CI_ROOT / "runner.pid"
RUNNER_FILE = Path(__file__).resolve()
RUNNER_ID = hashlib.sha256(RUNNER_FILE.read_bytes()).hexdigest()
ACTIVE_JOB = CI_ROOT / "active.json"
# The slowest tests of the last green release gate, as nextest overrides that give each a priority,
# so a run starts its longest tests first instead of finishing on them (see write_test_priorities).
TEST_PRIORITIES = FAST_ROOT / "ci-nextest-priorities.toml"
# The reader the reader-backed tests run on (SEMARB_TEST_READER): alkaid's cut of the production
# reader, GLiNER2.5 model.safetensors sha256 7274094d... (room #2616, #2627): its first 2 layers
# and the vocabulary pieces the test texts use, each of which tokenizes as under the production
# reader; manifest.json names the source digests. Weights sha256 047d4d6b21c3..., a read-only
# copy of gate-1:/work/alkaid/reader-cut checked against its SHA256SUMS. A test on it checks
# mechanics (a step is taken, gradients reach every tensor at the depth the checkpoint holds, a
# checkpoint round-trips), never the production reader's outputs. The production copy stays at
# /fast/ci-models/gliner2.5-7274094de2e0 for what needs its weights. Without a reader those tests
# fail by design, as with SEMARB_PRIVATE_EVIDENCE.
CI_TEST_READER = FAST_ROOT / "ci-models" / "gliner2.5-cut2-047d4d6b21c3"
# The pre-tape archive reading's outcome test reads (pin.json: commit 3e61cfe9, registry
# governing-document, manifest.json sha256 ab8665af...): CI's own read-only copy of
# gate-1:/work/data/libertas/pin-3e61cfe9, every content-named file checked against its name,
# with SHA256SUMS. The test holds the archive to its own digest.
CI_PRIOR = FAST_ROOT / "ci-pins" / "libertas-pin-3e61cfe9"
# The pre-warm: the formal step of a queued change, run before the change reaches its gate. The
# extraction (Charon + Aeneas, about 300 s on gate-1, most of it Aeneas) and the Lean build of a
# changed model (about 110 s) are kept by their inputs' digest in directories every gate shares
# (/fast/ci-receipts, /fast/ci-lake-builds), so whichever process runs them first for some inputs
# serves every later gate with the same inputs. A gate that meets a pre-warm still running on its
# inputs waits on the same lock (xtask's hold_exclusive) and takes its result.
PREWARM_WT = CI_ROOT / "prewarm-wt"
PREWARM_DIR = CI_ROOT / "prewarm"
PREWARM_LOCK = CI_ROOT / "prewarm.lock"
PREWARM_TARGET = FAST_ROOT / "ci-prewarm"
# Below the gate (nice 0) and above gate-1's nice-19 builds: what it takes, it takes from those.
PREWARM_NICE = 10
# A change to any of these changes the extraction's inputs or the model every proof imports.
FORMAL_PATHS = (
    "rust/exact/",
    "rust/xtask/src/formal.rs",
    "rust/rust-toolchain.toml",
    "lean/Exact/",
    "lean/lakefile",
    "lean/lean-toolchain",
    "lean/lake-manifest.json",
)


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def monotonic_ms() -> int:
    return time.monotonic_ns() // 1_000_000


def atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def build_tool_path() -> str:
    home = Path.home()
    parts = [
        str(home / ".cargo" / "bin"),
        str(home / ".elan" / "bin"),
        str(home / ".local" / "share" / "aeneas" / "nightly-2026.12.06-7d2dc39"),
        str(VENV_BIN),
        "/usr/local/bin",
        "/usr/bin",
        "/bin",
    ]
    existing = os.environ.get("PATH", "")
    if existing:
        parts.append(existing)
    return ":".join(parts)


def detect_linker_flag(path_env: str) -> tuple[str, str]:
    for name, flag in (("mold", "-C link-arg=-fuse-ld=mold"), ("ld.lld", "-C link-arg=-fuse-ld=lld")):
        if shutil.which(name, path=path_env):
            return name, flag
    return "default", ""


def base_rustflags(work_dir: Path, path_env: str) -> tuple[str, str]:
    linker_name, linker_flag = detect_linker_flag(path_env)
    flags = [f"--remap-path-prefix={work_dir}=/semarb"]
    if linker_flag:
        flags.append(linker_flag)
    return linker_name, " ".join(flags)


def seeded_target(name: str, seed: str) -> Path:
    """The target directory `name` under /fast, made on first use as a copy of `seed`'s.

    Third-party crates build once per target and never incrementally, so a new gate target that
    starts as a copy of the release target reuses every dependency the release target compiled
    and builds only the workspace's own crates under its settings. The copy keeps mtimes (cp -a),
    and is staged beside the target and renamed into place, so a copy a stop cut short is never
    taken for a target."""
    target = FAST_ROOT / name
    source = FAST_ROOT / seed
    if target.is_dir() or not source.is_dir() or name == seed:
        return target
    staged = FAST_ROOT / f".{name}.seeding"
    if staged.exists():
        shutil.rmtree(staged)
    subprocess.run(["cp", "-a", str(source), str(staged)], check=True)
    os.replace(staged, target)
    return target


def base_env(
    work_dir: Path,
    target_dir: Path,
    tmp_dir: Path,
    rustflags: str,
    *,
    incremental: bool,
    build_jobs: int | None = None,
    test_threads: int | None = None,
    lean_threads: int | None = None,
) -> dict[str, str]:
    path_env = build_tool_path()
    cpus = os.cpu_count() or 4
    env = dict(os.environ)
    env["PATH"] = path_env
    env["CARGO_TARGET_DIR"] = str(target_dir)
    env["CARGO_INCREMENTAL"] = "1" if incremental else "0"
    env["RUSTFLAGS"] = rustflags
    env["TMPDIR"] = str(tmp_dir)
    env["SEMARB_PRIVATE_EVIDENCE"] = str(Path.home() / "private-evidence")
    env["SEMARB_TEST_READER"] = str(CI_TEST_READER)
    env["SEMARB_PRIOR"] = str(CI_PRIOR)
    env["SEMARB_LEAN_THREADS"] = str(lean_threads if lean_threads is not None else min(cpus, 16))
    # Freshness by content, not mtime. The runner moves one checkout between commits, so a file
    # one job's commit changed and the next job's commit restored comes back with its old content
    # and a new mtime, and by mtime every crate that reads it rebuilds in every target directory
    # (0e0847bd's gate rebuilt view up to reading, 65.9 s, for content gate-test already had).
    # A rebuilt dependency still rebuilds its dependents: cargo keeps output mtimes for that.
    env["CARGO_UNSTABLE_CHECKSUM_FRESHNESS"] = "true"
    env["CARGO_BUILD_FINGERPRINT"] = "content"
    if FAST_ROOT.is_dir():
        receipt_dir = FAST_ROOT / "ci-receipts"
        receipt_dir.mkdir(parents=True, exist_ok=True)
        env["SEMARB_XTASK_RECEIPT_DIR"] = str(receipt_dir)
    if build_jobs is not None:
        env["CARGO_BUILD_JOBS"] = str(max(1, build_jobs))
    if test_threads is not None:
        env["NEXTEST_TEST_THREADS"] = str(max(1, test_threads))
    env.pop("CI", None)
    # A gate's kind comes from its job's mode alone (run_ci_job sets this for a land gate), never
    # from the environment the runner or a gate's own Python suite was started in: a land gate's
    # suite runs under it, and a release gate built from that environment took it (15 Dec, every
    # land after 15afe544 red on its own test).
    env.pop("SEMARB_XTASK_GATE_LAND", None)
    env.pop("SEMARB_XTASK_TEST_CACHE", None)
    env.pop("SEMARB_VERIFIED_MANIFEST", None)

    # No compiler wrapper: a wrapper that returns rustc's output at the end of the compile (sccache)
    # hides each library's metadata from cargo until its codegen is done, so nothing pipelines.
    env.pop("RUSTC_WRAPPER", None)
    # Set from the file as it is now, never inherited: a job's environment is the runner's, and
    # a job (the gate's own Python suite) builds environments of its own from it.
    if TEST_PRIORITIES.is_file():
        env["SEMARB_NEXTEST_PRIORITIES"] = str(TEST_PRIORITIES)
    else:
        env.pop("SEMARB_NEXTEST_PRIORITIES", None)
    return env


def _signal_group(proc: subprocess.Popen[bytes], sig: int) -> None:
    try:
        os.killpg(proc.pid, sig)
    except (ProcessLookupError, PermissionError):
        pass


class LaneStop:
    """Ends a job's remaining lanes once one lane has made its verdict red.

    A red lane means the commit is not ready whatever the other lanes say, so the other lanes'
    processes (each step runs in its own process group: cargo, rustc, xtask, charon, aeneas,
    lake, pytest) are terminated, steps not yet started are not started, and both are recorded
    as stopped with the red step named. A job submitted with `all_lanes` keeps every lane running.
    """

    GRACE_S = 10.0

    def __init__(self, enabled: bool) -> None:
        self.enabled = enabled
        self.reason: str | None = None
        self._lock = threading.Lock()
        self._procs: set[subprocess.Popen[bytes]] = set()

    def admit(self, proc: subprocess.Popen[bytes]) -> bool:
        with self._lock:
            if self.reason is not None:
                return False
            self._procs.add(proc)
            return True

    def release(self, proc: subprocess.Popen[bytes]) -> None:
        with self._lock:
            self._procs.discard(proc)

    def red(self, label: str, exit_code: int) -> bool:
        """Record a red step; returns True when this step is the one that stops the job."""
        return self.stop(f"{label} exited {exit_code}")

    def stop(self, reason: str) -> bool:
        if not self.enabled:
            return False
        with self._lock:
            if self.reason is not None:
                return False
            self.reason = reason
            procs = list(self._procs)
        for proc in procs:
            _signal_group(proc, signal.SIGTERM)
        if procs:
            threading.Thread(target=self._reap, args=(procs,), daemon=True).start()
        return True

    def _reap(self, procs: list[subprocess.Popen[bytes]]) -> None:
        deadline = time.monotonic() + self.GRACE_S
        for proc in procs:
            while proc.poll() is None and time.monotonic() < deadline:
                time.sleep(0.1)
            if proc.poll() is None:
                _signal_group(proc, signal.SIGKILL)


def run_step(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    log_path: Path,
    stop: LaneStop | None = None,
) -> dict[str, Any]:
    log_path.parent.mkdir(parents=True, exist_ok=True)
    if stop is not None and stop.reason is not None:
        return {"cmd": cmd, "exit_code": None, "elapsed_ms": 0, "log": str(log_path), "stopped": stop.reason}
    t0 = monotonic_ms()
    with log_path.open("wb") as log_file:
        proc = subprocess.Popen(
            cmd,
            cwd=cwd,
            env=env,
            stdout=log_file,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        if stop is not None and not stop.admit(proc):
            _signal_group(proc, signal.SIGTERM)
        try:
            returncode = proc.wait()
        finally:
            if stop is not None:
                stop.release(proc)
    step: dict[str, Any] = {
        "cmd": cmd,
        "exit_code": returncode,
        "elapsed_ms": monotonic_ms() - t0,
        "log": str(log_path),
    }
    if stop is not None and returncode != 0:
        caused = stop.red(log_path.stem, returncode)
        if not caused and stop.reason is not None and returncode < 0:
            step["stopped"] = stop.reason
    return step


def _lane_steps(lane: dict[str, Any]) -> list[dict[str, Any]]:
    steps = lane.get("steps")
    if isinstance(steps, dict) and steps:
        return [s for s in steps.values() if isinstance(s, dict)]
    return [lane]


def lane_is_red(lane: dict[str, Any]) -> bool:
    """Red on its own account: some step ran and failed without being stopped."""
    return any(s.get("exit_code") != 0 and not s.get("stopped") for s in _lane_steps(lane))


def lane_was_stopped(lane: dict[str, Any]) -> bool:
    return not lane_is_red(lane) and any(s.get("stopped") for s in _lane_steps(lane))


def desk_shm_entries(root: Path | None = None) -> set[str]:
    """The desk's names in shared memory now: every entry of /dev/shm whose name the desk takes."""
    root = SHARED_MEMORY if root is None else root
    if not root.is_dir():
        return set()
    return {p.name for p in root.iterdir() if p.name.split("-", 1)[0] == DESK_SHM_PREFIX}


def shm_guard(before: set[str], root: Path | None = None) -> dict[str, Any]:
    """A lane that is red when the job left the desk's names in shared memory, naming each.

    A test puts its segments under its temporary directory, which on gate-1 is the job's own
    directory on tmpfs (TMPDIR, under SHM_ROOT), removed when the job ends; so concurrent jobs and
    parallel tests never share a segment. A segment at a production name (/dev/shm/semarb-cells-*)
    is shared by every job on the box: it is removed here, and the job is red for it."""
    root = SHARED_MEMORY if root is None else root
    made = sorted(desk_shm_entries(root) - before)
    for name in made:
        path = root / name
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path, ignore_errors=True)
        else:
            path.unlink(missing_ok=True)
    return {
        "cmd": "desk names left in shared memory",
        "exit_code": 1 if made else 0,
        "elapsed_ms": 0,
        "left": [str(root / name) for name in made],
    }


def lane_outcome(lanes: dict[str, dict[str, Any]], stop: LaneStop) -> dict[str, Any]:
    """The verdict's exit code, which lanes are red on their own account, and which were stopped."""
    red = sorted(name for name, lane in lanes.items() if lane_is_red(lane))
    stopped = sorted(name for name, lane in lanes.items() if lane_was_stopped(lane))
    ok = all(lane.get("exit_code") == 0 for lane in lanes.values())
    return {
        "exit_code": 0 if ok else 1,
        "red_lanes": red,
        "stopped_lanes": stopped,
        "stopped_by": stop.reason,
        "all_lanes": not stop.enabled,
    }


def _status_line(line: str) -> tuple[str, float, str] | None:
    """One test's outcome as nextest prints it, `STATUS [ 1.234s] (i/n) binary test`, as
    (status, seconds, test). The status is whatever word nextest gives (PASS, FAIL, LEAK,
    TIMEOUT, SIGTERM, SIGKILL, SIGSEGV and any it adds), with a retry's `TRY n` before it.
    A progress line (`SLOW [>60.000s]`) and anything else is not an outcome."""
    open_bracket = line.find(" [")
    close_bracket = line.find("]")
    if open_bracket <= 0 or close_bracket < open_bracket:
        return None
    words = line[:open_bracket].split()
    if not words or not all(w.replace("-", "").isalnum() and w == w.upper() for w in words):
        return None
    duration = line[open_bracket + 2 : close_bracket].strip()
    if not duration.endswith("s") or duration.startswith(">"):
        return None
    try:
        seconds = float(duration[:-1])
    except ValueError:
        return None
    rest = line[close_bracket + 1 :].strip()
    if rest.startswith("("):
        close_paren = rest.find(")")
        if close_paren > 0:
            rest = rest[close_paren + 1 :].strip()
    return words[-1], seconds, rest


def _summary_counts(summary: str) -> tuple[int, int] | None:
    """(run, passed) from `Summary [ 787.508s] 675 tests run: 669 passed, 6 failed, ...`."""
    _, sep, counts = summary.partition("] ")
    if not sep:
        return None
    run_part, sep, rest = counts.partition(" tests run: ")
    if not sep:
        run_part, sep, rest = counts.partition(" test run: ")
    passed_part = rest.split(",", 1)[0].removesuffix(" passed")
    if not sep or not run_part.strip().isdigit() or not passed_part.strip().isdigit():
        return None
    return int(run_part), int(passed_part)


def parse_nextest_log(log_path: Path) -> dict[str, Any]:
    """Every test outcome in a nextest log, its slowest tests, and its summary line.

    Each outcome nextest reports is taken with its own status word, so a test killed by a signal
    or a timeout is named like a failure is. The tests the summary counts as run and not passed
    are checked against those named: any it counts that the log does not name are `unaccounted`.
    """
    if not log_path.is_file():
        return {"parsed": 0, "failed": [], "slowest": [], "summary": "", "unaccounted": 0}
    text = log_path.read_text(encoding="utf-8", errors="replace")
    summary_line = ""
    body = text
    marker = "Summary ["
    if marker in text:
        idx = text.index(marker)
        body = text[:idx]
        for line in text[idx:].splitlines():
            if line.strip().startswith(marker):
                summary_line = line.strip()
                break

    cache: dict[str, Any] = {}
    for line in text.splitlines():
        head, sep, rest = line.strip().partition(": ")
        if sep and head == "semarb test cache":
            try:
                cache = json.loads(rest)
            except json.JSONDecodeError:
                cache = {"unreadable": rest[:200]}
            break

    rows: list[tuple[float, str, str]] = []
    failed: list[str] = []
    for raw in body.splitlines():
        outcome = _status_line(raw.strip())
        if outcome is None:
            continue
        status, dur, rest = outcome
        rows.append((dur, status, rest))
        if status != "PASS":
            failed.append(f"{status} [{dur:.2f}s] {rest}")

    # LEAK is a pass that left handles open, so the summary counts it as passed.
    not_passed = sum(1 for _, status, _ in rows if status not in ("PASS", "LEAK"))
    counts = _summary_counts(summary_line)
    unaccounted = max(0, counts[0] - counts[1] - not_passed) if counts else 0
    rows.sort(reverse=True)
    slowest = [{"seconds": round(sec, 3), "status": st, "test": name} for sec, st, name in rows[:12]]
    return {
        "parsed": len(rows),
        "failed": failed,
        "slowest": slowest,
        "summary": summary_line,
        "unaccounted": unaccounted,
        "cache": cache,
    }


# The slowest tests a green release gate names, at least this long, become the next run's
# priorities; at most the 12 parse_nextest_log keeps.
PRIORITY_FLOOR_S = 5.0


def write_test_priorities(details: dict[str, Any], path: Path | None = None) -> int:
    """Write the slowest passing tests of a green release gate as nextest overrides, longest first
    at priority 100, the next at 99 and so on, and return how many. nextest starts higher
    priorities first, so the tests that ended the last run start at its beginning, beside the
    rest. Each override sets `priority` and nothing else: no test is selected, skipped or bounded
    by it, and it names a test only by its name, which nextest never refuses. The file is replaced
    whole, so a reader sees the previous set or this one."""
    path = TEST_PRIORITIES if path is None else path
    lines = [
        "# Written by ci_runner.write_test_priorities from the last green release gate's slowest",
        "# tests, longest first. A priority orders the run and changes nothing else.",
        "",
    ]
    priority = 100
    for row in details.get("slowest", []):
        if row.get("status") != "PASS" or float(row.get("seconds", 0.0)) < PRIORITY_FLOOR_S:
            continue
        # By the test's name alone: nextest refuses a whole config whose `binary_id(=...)` names
        # no binary it built, so a renamed test binary would turn every run red. A same-named test
        # in another binary gets the same priority, which only orders it.
        _, _, test = str(row.get("test", "")).partition(" ")
        if not test or "'" in test:
            continue
        lines += [
            "[[profile.default.overrides]]",
            f"filter = 'test(={test})'",
            f"priority = {priority}",
            "",
        ]
        priority -= 1
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    tmp.write_text("\n".join(lines), encoding="utf-8")
    os.replace(tmp, path)
    return 100 - priority


def nextest_config_args(work_dir: Path, tmp_dir: Path) -> list[str]:
    """`--config-file` for a nextest run: the checkout's rust/.config/nextest.toml followed by the
    written priorities, when there are any (xtask's gate does the same from
    SEMARB_NEXTEST_PRIORITIES). Without priorities, nextest reads the checkout's file itself."""
    if not TEST_PRIORITIES.is_file():
        return []
    repo_config = work_dir / "rust" / ".config" / "nextest.toml"
    base = repo_config.read_text(encoding="utf-8") if repo_config.is_file() else ""
    merged = tmp_dir / "nextest.toml"
    merged.write_text(base + "\n" + TEST_PRIORITIES.read_text(encoding="utf-8"), encoding="utf-8")
    return ["--config-file", str(merged)]


# Every Cargo target the runner's jobs build in. The pre-warm's own (/fast/ci-prewarm) is repaired
# by the pre-warm, under its lock.
CI_TARGET_DIRS = ("ci-artifacts", "ci-clippy-branch", "ci-release", "ci-release-test", "ci-test", "ci-clippy", "ci-formal", "ci-land", "ci-clippy-land")
# Directories of a Cargo target that hold no unit fingerprints, so the scan never walks them.
_NOT_UNITS = {"out", "deps", "incremental", "examples", ".fingerprint", "cargo-timings", "doc", "tmp", "lib", "package"}


def _newest_mtime_ns(directory: Path) -> int:
    """The newest mtime of the files directly in `directory`: where rustc writes a unit's outputs
    and Cargo its fingerprint (a build script's own tree below `out/` is not walked)."""
    newest = 0
    try:
        entries = list(os.scandir(directory))
    except OSError:
        return 0
    for entry in entries:
        try:
            if entry.is_file(follow_symlinks=False):
                newest = max(newest, entry.stat(follow_symlinks=False).st_mtime_ns)
        except OSError:
            continue
    return newest


def torn_units(target_root: Path) -> list[Path]:
    """Units of a Cargo target whose compile was killed between writing its outputs and its
    fingerprint: an output newer than every file of the unit's fingerprint.

    Cargo writes a unit's fingerprint after its outputs. A compile killed in between (a lane
    stopped because another went red, an OOM kill, a reboot) leaves new outputs beside the old
    fingerprint, such as a new .rmeta beside the old .rlib. A later tree whose sources match that
    fingerprint takes the unit as fresh, and its dependents fail: E0464, two candidates for one
    crate (exact, 07:14Z on 14 Dec, after 56b1c7f9's gate was stopped at 7 s while compiling it).
    """
    torn: list[Path] = []
    if not target_root.is_dir():
        return torn
    for dirpath, dirnames, _filenames in os.walk(target_root):
        here = Path(dirpath)
        if "fingerprint" in dirnames and "out" in dirnames:
            fingerprint = _newest_mtime_ns(here / "fingerprint")
            if _newest_mtime_ns(here / "out") > fingerprint:
                torn.append(here)
            dirnames[:] = []
            continue
        dirnames[:] = [d for d in dirnames if d not in _NOT_UNITS]
    return torn


REPAIRS_LOG = CI_ROOT / "repairs.jsonl"


def repair_torn_units(target_roots: list[Path]) -> list[str]:
    """Remove every torn unit (`torn_units`) of these targets, so Cargo builds it again, and log
    each. Run when no build is writing them: by the runner before each job, under its lock."""
    removed: list[str] = []
    for root in target_roots:
        for unit in torn_units(root):
            shutil.rmtree(unit, ignore_errors=True)
            removed.append(str(unit))
    if removed:
        REPAIRS_LOG.parent.mkdir(parents=True, exist_ok=True)
        with REPAIRS_LOG.open("a", encoding="utf-8") as log:
            log.write(json.dumps({"at_utc": utc_now(), "removed": removed}, sort_keys=True) + "\n")
    return removed


TIMING_REPORT_MARKER = "const UNIT_DATA = "


def clear_timing_reports(target_dir: Path) -> None:
    """Remove the reports earlier builds left, so the one present after a build is that build's."""
    for stale in (target_dir / "cargo-timings").glob("cargo-timing*.html"):
        stale.unlink(missing_ok=True)


def cargo_build_timings(target_dir: Path, log_dir: Path, name: str) -> dict[str, Any]:
    """Where a build's time went, unit by unit, from the report Cargo writes under `--timings`.

    Call clear_timing_reports on the target directory before the builds. With several builds in
    one target (the release gate's test build, then its shipping build), call this once per build
    in the order they ran: each call takes the oldest report left, named by its start time. The
    report's UNIT_DATA gives each unit Cargo compiled in that build (cached units are not in it)
    with its start and duration. The report is moved into the job's log directory; the summary
    gives the build's span, the summed compile time and the slowest units with their start times,
    which shows the chain the build waited on.
    """
    reports_dir = target_dir / "cargo-timings"
    reports = sorted(reports_dir.glob("cargo-timing-2*.html"))
    if not reports:
        return {"error": f"no timing report written under {reports_dir} by this build"}
    dest = log_dir / f"{name}_timings.html"
    shutil.move(str(reports[0]), dest)
    if len(reports) == 1:
        clear_timing_reports(target_dir)
    text = dest.read_text(encoding="utf-8", errors="replace")
    start = text.find(TIMING_REPORT_MARKER)
    end = text.find(";\n", start)
    if start < 0 or end < 0:
        return {"report": str(dest), "error": "report has no UNIT_DATA"}
    try:
        units = json.loads(text[start + len(TIMING_REPORT_MARKER) : end])
    except json.JSONDecodeError as err:
        return {"report": str(dest), "error": f"UNIT_DATA is not JSON: {err}"}
    rows = [
        {
            "unit": " ".join(f"{u.get('name', '')} {u.get('target', '')}".split()),
            "start_s": round(float(u.get("start", 0.0)), 2),
            "s": round(float(u.get("duration", 0.0)), 2),
        }
        for u in units
        if isinstance(u, dict)
    ]
    rows.sort(key=lambda r: r["s"], reverse=True)
    return {
        "report": str(dest),
        "units": len(rows),
        "span_s": round(max((r["start_s"] + r["s"] for r in rows), default=0.0), 2),
        "unlimited_slots_span_s": round(unlimited_slots_span(units), 2),
        "compile_s": round(sum(r["s"] for r in rows), 2),
        "slowest": rows[:15],
    }


def unlimited_slots_span(units: list[Any]) -> float:
    """The span this build would have had if every unit started the moment its dependencies
    released it, each taking the time it took here: its dependency chain. A unit is released by a
    dependency's full build (`unblocked_units`) at that unit's end, or by its metadata
    (`unblocked_rmeta_units`) at the end of its frontend section. The gap between this and the
    measured span is what waiting for a job slot or a CPU cost the build."""
    rows = [u for u in units if isinstance(u, dict) and "i" in u]
    released_by: dict[Any, list[tuple[Any, float]]] = {}
    for u in rows:
        duration = float(u.get("duration", 0.0))
        metadata_at = duration
        for section in u.get("sections") or []:
            if isinstance(section, list) and len(section) == 2 and section[0] == "frontend":
                metadata_at = float(section[1].get("end", duration))
        for i in u.get("unblocked_units") or []:
            released_by.setdefault(i, []).append((u["i"], duration))
        for i in u.get("unblocked_rmeta_units") or []:
            released_by.setdefault(i, []).append((u["i"], metadata_at))
    ready: dict[Any, float] = {}
    # A unit starts after every unit that releases it, so start order is an order of the graph.
    for u in sorted(rows, key=lambda x: float(x.get("start", 0.0))):
        ready[u["i"]] = max(
            (ready[dep] + offset for dep, offset in released_by.get(u["i"], []) if dep in ready),
            default=0.0,
        )
    return max((ready[u["i"]] + float(u.get("duration", 0.0)) for u in rows), default=0.0)


def ensure_ssd_work_and_ram_lake(work_dir: Path | None = None) -> None:
    """Keep the CI checkout on SSD (/fast/ci-work, symlinked at /work/ci/work so Lake trace
    paths stay stable) and pin Mathlib/Aeneas .lake/packages in RAM tmpfs (/dev/shm/ci-lake-packages)
    so random .olean mmap reads never stall on spinning-tier /work or get evicted by tape censuses.
    `work_dir` (default the CI checkout) is any checkout whose Lake packages should be those."""
    work_dir = WORK_DIR if work_dir is None else work_dir
    if FAST_ROOT.is_dir() and work_dir == WORK_DIR:
        if not WORK_DIR.is_symlink() and not WORK_DIR.exists():
            FAST_WORK_DIR.mkdir(parents=True, exist_ok=True)
            WORK_DIR.parent.mkdir(parents=True, exist_ok=True)
            WORK_DIR.symlink_to(FAST_WORK_DIR)
    lake_dir = work_dir / "lean" / ".lake"
    lake_pkgs = lake_dir / "packages"
    seed_src = FAST_LAKE_PACKAGES if FAST_LAKE_PACKAGES.is_dir() else (Path.home() / "semarb" / "lean" / ".lake" / "packages")
    if Path("/dev/shm").is_dir() and seed_src.is_dir():
        if not SHM_LAKE_PACKAGES.is_dir():
            tmp_shm = SHM_LAKE_PACKAGES.with_name(f".{SHM_LAKE_PACKAGES.name}.{os.getpid()}.tmp")
            if tmp_shm.exists():
                shutil.rmtree(tmp_shm, ignore_errors=True)
            shutil.copytree(seed_src, tmp_shm, symlinks=True)
            os.replace(tmp_shm, SHM_LAKE_PACKAGES)
        lake_dir.mkdir(parents=True, exist_ok=True)
        if lake_pkgs.is_symlink():
            if os.readlink(lake_pkgs) != str(SHM_LAKE_PACKAGES):
                lake_pkgs.unlink()
                lake_pkgs.symlink_to(SHM_LAKE_PACKAGES)
        elif not lake_pkgs.exists():
            lake_pkgs.symlink_to(SHM_LAKE_PACKAGES)


def lean_exact_digest(work_dir: Path) -> str:
    """sha256 over every file of lean/Exact (the model Aeneas extracts from exact), path and bytes."""
    h = hashlib.sha256()
    root = work_dir / "lean" / "Exact"
    for path in sorted(p for p in root.rglob("*") if p.is_file()):
        h.update(str(path.relative_to(root)).encode("utf-8") + b"\0")
        h.update(path.read_bytes() + b"\0")
    return h.hexdigest()


def select_lake_build_dir(work_dir: Path, builds_root: Path, kept: int = LAKE_BUILDS_KEPT) -> dict[str, Any]:
    """Point lean/.lake/build at the build directory kept for this commit's lean/Exact.

    Every proof imports Exact, and Lake keeps one build per module, so jobs alternating between
    trees with two versions of the extracted model rebuilt every proof each time (lake_build
    123.9 s on 708f497a, against 7-20 s warm). One directory is kept per Exact digest, the most
    recently used `kept`; a new digest starts from a copy of the most recently used one. Lake
    still checks each module's trace against the actual inputs, so the directory a build starts
    from decides only how much it rebuilds, never what it accepts.
    """
    link = work_dir / "lean" / ".lake" / "build"
    exact_dir = work_dir / "lean" / "Exact"
    if not exact_dir.is_dir():
        return {"error": f"no {exact_dir}"}
    digest = lean_exact_digest(work_dir)
    builds_root.mkdir(parents=True, exist_ok=True)
    # The gate and the pre-warm both choose here: one chooser at a time.
    with (builds_root / ".select.lock").open("a", encoding="utf-8") as select_lock:
        fcntl.flock(select_lock.fileno(), fcntl.LOCK_EX)
        return _select_lake_build_dir_locked(work_dir, builds_root.resolve(), digest, link, kept)


def _build_dir_lock(builds_root: Path, name: str) -> Path:
    """The lock a Lake build in builds_root/name holds (xtask locks the resolved build dir + .lock)."""
    return builds_root / f"{name}.lock"


def _try_flock(path: Path, how: int) -> Any:
    """The open lock file with flock `how` taken without waiting, or None when it is held."""
    handle = path.open("a", encoding="utf-8")
    try:
        fcntl.flock(handle.fileno(), how | fcntl.LOCK_NB)
    except BlockingIOError:
        handle.close()
        return None
    return handle


def _select_lake_build_dir_locked(
    work_dir: Path, builds_root: Path, digest: str, link: Path, kept: int
) -> dict[str, Any]:
    chosen = builds_root / digest[:16]
    seeded_from = ""
    if link.exists() and not link.is_symlink():
        # The directory every earlier job used: keep it as the build of whatever it holds now.
        if chosen.exists():
            shutil.rmtree(link)
        else:
            os.replace(link, chosen)
            seeded_from = "lean/.lake/build"
    if not chosen.exists():
        earlier = sorted((d for d in builds_root.iterdir() if d.is_dir() and not d.name.startswith(".")),
                         key=lambda d: d.stat().st_mtime_ns)
        tmp = builds_root / f".{chosen.name}.{os.getpid()}.tmp"
        shutil.rmtree(tmp, ignore_errors=True)
        # Seed from the most recently used build no Lake build is writing: a copy taken mid-build
        # could pair one module's new .olean with its old trace. The seed decides only how much
        # Lake rebuilds, so skipping a busy one costs time, never correctness.
        seed = None
        for candidate in reversed(earlier):
            held = _try_flock(_build_dir_lock(builds_root, candidate.name), fcntl.LOCK_SH)
            if held is not None:
                seed = (candidate, held)
                break
        if seed is not None:
            try:
                shutil.copytree(seed[0], tmp, symlinks=True)
            finally:
                seed[1].close()
            seeded_from = seed[0].name
        else:
            tmp.mkdir()
        os.replace(tmp, chosen)
    # Last use is the directory's mtime, set from the fine clock: a bare utime takes the kernel's
    # coarse one, which can give two uses milliseconds apart the same time.
    now_ns = time.time_ns()
    os.utime(chosen, ns=(now_ns, now_ns))
    link.parent.mkdir(parents=True, exist_ok=True)
    if link.is_symlink() and os.readlink(link) != str(chosen):
        link.unlink()
    if not link.is_symlink():
        link.symlink_to(chosen)
    kept_dirs = sorted((d for d in builds_root.iterdir() if d.is_dir() and not d.name.startswith(".")),
                       key=lambda d: d.stat().st_mtime_ns, reverse=True)
    for old in kept_dirs[kept:]:
        # A build Lake is writing (its lock held) stays until it is no longer in use.
        lock_path = _build_dir_lock(builds_root, old.name)
        held = _try_flock(lock_path, fcntl.LOCK_EX)
        if held is None:
            continue
        try:
            shutil.rmtree(old, ignore_errors=True)
            lock_path.unlink(missing_ok=True)
        finally:
            held.close()
    return {"exact_digest": digest, "dir": str(chosen), "seeded_from": seeded_from}


def quarantine(work_dir: Path) -> str:
    """The tree's quarantine: the default filter its nextest config states, which skips by name
    the tests that decide differently on one tree (their owners and reasons stand beside it in
    rust/.config/nextest.toml), or "" when it states none. Every verdict carries it, so a skip is
    seen wherever a verdict is read."""
    path = work_dir / "rust" / ".config" / "nextest.toml"
    try:
        import tomllib

        config = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return ""
    return str(((config.get("profile") or {}).get("default") or {}).get("default-filter", ""))


def checkout_commit(sha: str, log_dir: Path) -> dict[str, Any]:
    t0 = monotonic_ms()
    ensure_ssd_work_and_ram_lake()
    if not (WORK_DIR / ".git").exists():
        WORK_DIR.parent.mkdir(parents=True, exist_ok=True)
        res = subprocess.run(
            ["git", "clone", "--no-checkout", str(REPO_BARE), str(WORK_DIR)],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            return {"ok": False, "error": res.stderr.strip(), "elapsed_ms": monotonic_ms() - t0}

    # Fetch pushed refs from local bare mirror (preserves mtime of all untouched files on checkout)
    for args in (
        [
            "git",
            "-C",
            str(WORK_DIR),
            "fetch",
            "--quiet",
            str(REPO_BARE),
            "+refs/heads/*:refs/remotes/ci/heads/*",
            "+refs/ci/*:refs/remotes/ci/ci/*",
        ],
        ["git", "-C", str(WORK_DIR), "checkout", "--quiet", "--force", sha],
        ["git", "-C", str(WORK_DIR), "clean", "-fdxq", "-e", "lean/.lake", "-e", "rows/evidence/captures"],
    ):
        res = subprocess.run(args, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            return {
                "ok": False,
                "error": f"{' '.join(args)} failed: {res.stderr.strip()}",
                "elapsed_ms": monotonic_ms() - t0,
            }

    ensure_ssd_work_and_ram_lake()

    # Ensure private evidence symlink exists if expected by any test
    captures_link = WORK_DIR / "rows" / "evidence" / "captures"
    private_dir = Path.home() / "private-evidence"
    if private_dir.is_dir() and not captures_link.exists():
        captures_link.parent.mkdir(parents=True, exist_ok=True)
        captures_link.symlink_to(private_dir)

    resolved = subprocess.run(
        ["git", "-C", str(WORK_DIR), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    ).stdout.strip()
    log_dir.mkdir(parents=True, exist_ok=True)
    lake_build = select_lake_build_dir(WORK_DIR, FAST_LAKE_BUILDS) if FAST_ROOT.is_dir() else {}
    return {
        "ok": resolved == sha,
        "resolved": resolved,
        "elapsed_ms": monotonic_ms() - t0,
        "lake_build": lake_build,
    }


def has_xtask_subcommand(work_dir: Path, token: str) -> bool:
    main_rs = work_dir / "rust" / "xtask" / "src" / "main.rs"
    if not main_rs.is_file():
        return False
    return f'Some("{token}")' in main_rs.read_text(encoding="utf-8", errors="replace")


def has_profile(work_dir: Path, name: str) -> bool:
    toml = work_dir / "rust" / "Cargo.toml"
    if not toml.is_file():
        return False
    return f"[profile.{name}]" in toml.read_text(encoding="utf-8", errors="replace")


def release_targets(work_dir: Path, env: dict[str, str]) -> dict[str, str]:
    """Publish workspace binaries and exactly the examples shipped by this commit's hosts."""
    metadata = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--locked", "--offline", "--format-version", "1"],
        cwd=work_dir / "rust", env=env, capture_output=True, text=True, check=True,
    )
    declared = {
        (pkg["name"], kind, target["name"])
        for pkg in json.loads(metadata.stdout)["packages"] if pkg["name"] != "xtask"
        for target in pkg["targets"] for kind in target["kind"]
    }
    targets = {name: kind for _, kind, name in declared if kind == "bin"}
    for host in sorted((work_dir / "deploy/hosts").glob("*.json")):
        for binary in json.loads(host.read_text())["binaries"]:
            name = binary["name"]
            kind = "example" if binary.get("example") else "bin"
            if (binary["package"], kind, name) not in declared:
                raise ValueError(f"{host}: undeclared Cargo target {binary}")
            if targets.setdefault(name, kind) != kind:
                raise ValueError(f"{host}: conflicting release name {name}")
    return targets


def publish_release_gate_binaries(
    sha: str,
    rel_target: Path,
    targets: dict[str, str],
    linker_name: str,
    log_dir: Path,
    started_utc: str,
) -> dict[str, Any]:
    """Publish the gate's executables and seed each target's kind-specific build verdict."""
    release_dir = rel_target / "release"
    dest_dir = BINS_DIR / sha[:12]
    dest_dir.mkdir(parents=True, exist_ok=True)
    published: dict[str, Any] = {}
    finished_utc = utc_now()
    for name, kind in sorted(targets.items()):
        entry = release_dir / ("examples" if kind == "example" else "") / name
        if not entry.is_file() or entry.is_symlink() or not os.access(entry, os.X_OK):
            raise ValueError(f"missing release executable: {entry}")
        dest = dest_dir / name
        tmp_bin = dest.with_name(f".{name}.{os.getpid()}.tmp")
        shutil.copy2(entry, tmp_bin)
        os.replace(tmp_bin, dest)
        digest = hashlib.sha256(dest.read_bytes()).hexdigest()
        (dest_dir / f"{name}.sha256").write_text(f"{digest}  {name}\n", encoding="utf-8")
        artifact = {
            "path": str(dest),
            "sha256": digest,
            "bytes": dest.stat().st_size,
            "features": "",
        }
        published[name] = artifact
        mode_key = verdict_mode_key({"mode": "build-bin", "bin_kind": kind, "bin_name": name})
        atomic_write_json(
            VERDICTS_DIR / mode_key / f"{sha}.json",
            {
                "sha": sha,
                "mode": mode_key,
                "status": "PASS",
                "exit_code": 0,
                "started_utc": started_utc,
                "finished_utc": finished_utc,
                "wall_ms": 0,
                "linker": linker_name,
                "artifact": artifact,
                "source": "release-gate",
                "log_dir": str(log_dir),
            },
        )
    return published


class ReleaseWaiting(Exception):
    """The branch check yielded its slot. No verdict was produced."""


def yield_branch_to_release(job, stop, lanes):
    """An ordinary speculative run may yield to an urgent shipping job.

    All four futures share one stop token. The pool joins their subprocesses
    before the daemon returns the original request to the queue.
    """
    artifact = (job.get("mode") == "release-gate" and not job.get("merge")
                and not job.get("force") and int(job.get("priority", 1)) >= 1)
    pregate = bool(job.get(PREGATE_MODE))
    if not stop.enabled or not (artifact or pregate or already_in_integration_candidate(job)):
        return None
    while wait(lanes, timeout=1).not_done and stop.reason is None:
        # The merge queue's own release gate gives way to any land, until a deploy claims it.
        gives_way = bool(job.get(AUTO_RELEASE)) and not (CLAIMS_DIR / str(job["sha"])).exists()
        for _, queued in _read_queue():
            urgent = (queued.get("mode") == "release-gate" and queued.get("merge")
                      and queue_rank(queued)[0] < 0)
            land = gives_way and verdict_mode_key(queued) == LAND_MODE
            # A pre-gate is speculative: whatever else is asked for goes first.
            anything = pregate and verdict_mode_key(queued) != PREGATE_MODE
            if (urgent or land or anything or is_next_land(queued)) and held_by(queued) is None:
                if stop.stop(f"yield to release {queued['sha']}"):
                    return queued["sha"]
                return None
    return None


def release_successor(job: dict[str, Any]) -> str | None:
    """Only an eligible strict descendant covers the entire pending integration."""
    if (job.get("mode") != "release-gate" or not job.get("merge")
            or job.get("force") or job.get("all_lanes")):
        return None
    sha = job["sha"]
    for _, candidate in _read_queue():
        if (candidate.get("mode") != "release-gate" or not candidate.get("merge")
                or candidate["sha"] == sha or held_by(candidate) is not None
                or queue_rank(candidate) > queue_rank(job)):
            continue
        if _git_bare("merge-base", "--is-ancestor", sha, candidate["sha"]).returncode == 0:
            return candidate["sha"]
    return None


def verify_products(manifest_path: Path, sha: str, release: Path, targets: dict[str, str]) -> dict:
    """Bind the files copied for shipping to the exact products xtask verified."""
    manifest = json.loads(manifest_path.read_bytes())
    if manifest["git_head"] != sha:
        raise ValueError("verification belongs to a different source revision")
    verified = manifest["release_binaries"]
    for name, kind in targets.items():
        if kind == "bin":
            digest = hashlib.sha256((release / name).read_bytes()).hexdigest()
            if verified["executables"][name] != digest:
                raise ValueError(f"{name} changed after verification")
    return manifest


def release_root(sha: str, manifest: dict, tests: dict, published: dict, logs: Path) -> str:
    """Commit the dependency edges of the eligible release, independent of lane timings."""
    products = {name: artifact["sha256"] for name, artifact in published.items()}
    for name, digest in manifest["release_binaries"]["executables"].items():
        if products.get(name) != digest:
            raise ValueError(f"{name} changed during publication")
    nodes = {
        "source": sha,
        "products": products,
        "tests": tests.get("cache", {}).get("nodes", {}),
        "pins": manifest["pins"],
        "extraction": manifest["exact_model"]["input_sha256"],
        "lean": manifest["lean_audit"],
        "no_os": manifest["no_os_build"],
        "controls": manifest["controls"],
        "real_replay": manifest["live_vs_replay_equivalence"],
        "crate_graph": manifest["crate_graph"],
        "python": hashlib.sha256((logs / "pytest.log").read_bytes()).hexdigest(),
        "gate": hashlib.sha256((logs / "xtask_gate.log").read_bytes()).hexdigest(),
    }
    address = hashlib.sha256(json.dumps(nodes, sort_keys=True).encode()).hexdigest()
    atomic_write_json(FAST_ROOT / "verification" / "roots" / f"{address}.json", nodes)
    return address


def run_ci_job(job: dict[str, Any]) -> dict[str, Any]:
    sha = str(job["sha"])
    mode = str(job.get("mode", "fast"))
    started_utc = utc_now()
    t_total = monotonic_ms()
    log_dir = LOGS_ROOT / sha[:12] / mode
    log_dir.mkdir(parents=True, exist_ok=True)
    # A compile an earlier gate's stop killed (a batch's bisection runs several gates in a row)
    # must not reach this one's tree as fresh.
    repaired = repair_torn_units([FAST_ROOT / name for name in CI_TARGET_DIRS])

    checkout = checkout_commit(sha, log_dir)
    if not checkout.get("ok"):
        verdict = {
            "sha": sha,
            "mode": mode,
            "status": "FAIL",
            "exit_code": 2,
            "started_utc": started_utc,
            "finished_utc": utc_now(),
            "wall_ms": monotonic_ms() - t_total,
            "checkout": checkout,
            "log_dir": str(log_dir),
        }
        atomic_write_json(VERDICTS_DIR / mode / f"{sha}.json", verdict)
        return verdict

    path_env = build_tool_path()
    linker_name, rustflags = base_rustflags(WORK_DIR, path_env)
    tmp_dir = SHM_ROOT / f"{sha[:12]}-{os.getpid()}"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    rust_dir = WORK_DIR / "rust"
    load_start = Path("/proc/loadavg").read_text(encoding="utf-8").strip() if Path("/proc/loadavg").is_file() else ""
    stop = LaneStop(enabled=not bool(job.get("all_lanes", False)))

    cold = None
    lake_link = WORK_DIR / "lean/.lake/build"
    previous_lake = None
    try:
        if mode in GATE_TARGETS:
            target_name, clippy_name = GATE_TARGETS[mode]
            # A historical build of a crate has the same Cargo output path
            # as its current revision. Never let one overwrite the other.
            if mode == "release-gate" and not job.get("merge") and not job.get("land_candidate"):
                target_name, clippy_name = "ci-artifacts", "ci-clippy-branch"
            if mode == "release-gate" and job.get("force"):
                cold = tempfile.TemporaryDirectory(dir=FAST_ROOT, prefix="cold-gate-")
                rel_target = Path(cold.name) / "release"
                if lake_link.is_symlink():
                    previous_lake = lake_link.readlink()
                    isolated = Path(cold.name) / "lake"
                    isolated.mkdir()
                    lake_link.unlink()
                    lake_link.symlink_to(isolated)
            else:
                rel_target = seeded_target(target_name, "ci-release")
            env = base_env(WORK_DIR, rel_target, tmp_dir, rustflags, incremental=False)
            manifest_path = tmp_dir / "verified.json"
            gate_source = WORK_DIR / "rust/xtask/src/main.rs"
            graph = (mode == "release-gate" and gate_source.is_file()
                     and "SEMARB_VERIFIED_MANIFEST" in gate_source.read_text())
            if cold:
                env.pop("SEMARB_XTASK_RECEIPT_DIR", None)
                env["SEMARB_XTASK_CLIPPY_DIR"] = str(Path(cold.name) / "clippy")
            else:
                env["SEMARB_XTASK_CLIPPY_DIR"] = str(seeded_target(clippy_name, "ci-clippy"))
            if graph:
                env["SEMARB_VERIFIED_MANIFEST"] = str(manifest_path)
            if mode == LAND_GATE_MODE:
                env["SEMARB_XTASK_GATE_LAND"] = "1"
                env["SEMARB_XTASK_TEST_CACHE"] = str(FAST_ROOT / TEST_CACHE_NAME)
            # xtask gate manages its own parallel Rust/formal/Lean lanes; overlap Python concurrently.
            # Its tests and its shipping binaries build in this one target, tests first.
            clear_timing_reports(rel_target)
            shm_before = desk_shm_entries()
            with ThreadPoolExecutor(max_workers=2) as pool:
                f_gate = pool.submit(
                    run_step,
                    ["cargo", "run", "--release", "--locked", "--offline", "-p", "xtask", "--", "gate"],
                    cwd=rust_dir,
                    env=env,
                    log_path=log_dir / "xtask_gate.log",
                    stop=stop,
                )
                f_py = pool.submit(run_python_suite, WORK_DIR, env, log_dir / "pytest.log", stop)
                if mode == "release-gate" and job.get("merge"):
                    while wait([f_gate, f_py], timeout=0.5).not_done and stop.reason is None:
                        successor = release_successor(job)
                        if successor and stop.stop(f"superseded by {successor}"):
                            return drop_job(None, job, "superseded", {"by": successor})
                elif mode == "release-gate" or job.get(PREGATE_MODE):
                    waiting = yield_branch_to_release(job, stop, [f_gate, f_py])
                    if waiting:
                        raise ReleaseWaiting(waiting)
                gate_step = f_gate.result()
                py_step = f_py.result()
            gate_step["build_timings"] = {
                "tests": cargo_build_timings(rel_target, log_dir, "gate_tests"),
                "bins": cargo_build_timings(rel_target, log_dir, "gate_bins"),
            }
            gate_step["tests"] = parse_nextest_log(log_dir / "xtask_gate.log")
            # A run that took binaries from the record ran only some tests, and the slowest of
            # those are not the slowest of the suite: the priorities stand as the last full run
            # wrote them.
            if gate_step.get("exit_code") == 0 and not gate_step["tests"].get("cache", {}).get("cached"):
                gate_step["tests"]["priorities_written"] = write_test_priorities(gate_step["tests"])
            gate_lanes = {"xtask_gate": gate_step, "python": py_step, "shm": shm_guard(shm_before)}
            successor = release_successor(job)
            if successor:
                return drop_job(None, job, "superseded", {"by": successor})
            published_bins = {}
            root = None
            if mode == "release-gate" and all(lane["exit_code"] == 0 for lane in gate_lanes.values()):
                try:
                    targets = release_targets(WORK_DIR, env)
                    examples = sorted(name for name, kind in targets.items() if kind == "example")
                    if examples:
                        cmd = ["cargo", "build", "--release", "--locked", "--offline", "--workspace", "--exclude", "xtask"]
                        for name in examples:
                            cmd.extend(["--example", name])
                        gate_lanes["examples"] = run_step(
                            cmd, cwd=rust_dir, env=env, log_path=log_dir / "examples.log", stop=stop,
                        )
                    if not examples or gate_lanes["examples"]["exit_code"] == 0:
                        if graph:
                            verified = verify_products(manifest_path, sha, rel_target / "release", targets)
                        published_bins = publish_release_gate_binaries(
                            sha, rel_target, targets, linker_name, log_dir, started_utc,
                        )
                        if graph:
                            root = release_root(sha, verified, gate_step["tests"], published_bins, log_dir)
                except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
                    gate_lanes["artifacts"] = {"exit_code": 1, "error": str(exc)}
            outcome = lane_outcome(gate_lanes, stop)
            exit_code = outcome["exit_code"]
            verdict = {
                "sha": sha,
                "mode": mode,
                "status": "PASS" if exit_code == 0 else "FAIL",
                "exit_code": exit_code,
                "started_utc": started_utc,
                "finished_utc": utc_now(),
                "wall_ms": monotonic_ms() - t_total,
                "linker": linker_name,
                "load_start": load_start,
                "load_end": Path("/proc/loadavg").read_text(encoding="utf-8").strip() if Path("/proc/loadavg").is_file() else "",
                "checkout_ms": checkout["elapsed_ms"],
                "repaired_torn_units": repaired,
                "quarantine": quarantine(WORK_DIR),
                "lake_build": checkout.get("lake_build", {}),
                "published_bins": published_bins,
                "verification_root": root,
                "cold": cold is not None,
                "lanes": gate_lanes,
                **{k: v for k, v in outcome.items() if k != "exit_code"},
                "log_dir": str(log_dir),
            }
            if exit_code == 0 and mode == "release-gate":
                successor = release_successor(job)
                if successor:
                    return drop_job(None, job, "superseded", {"by": successor})
                verdict["runner_sha256"] = RUNNER_ID
                verdict["eligible_ns"] = time.time_ns()
                if "enqueued_ns" in job:
                    verdict["enqueue_to_eligible_ms"] = (verdict["eligible_ns"] - job["enqueued_ns"]) // 1_000_000
                if "published_ns" in job:
                    verdict["published_ns"] = job["published_ns"]
                    verdict["publication_to_eligible_ms"] = (
                        verdict["eligible_ns"] - verdict["published_ns"]
                    ) // 1_000_000
            if job.get("merge"):
                verdict["integration"] = (
                    advance_integration(sha)
                    if exit_code == 0
                    else {"advanced": False, "reason": "the release gate is red"}
                )
            atomic_write_json(VERDICTS_DIR / mode / f"{sha}.json", verdict)
            (CLAIMS_DIR / sha).unlink(missing_ok=True)
            return verdict

        if mode == "build-bin":
            target_name = str(job.get("bin_name", ""))
            target_kind = str(job.get("bin_kind", "bin"))
            pkg = str(job.get("package", ""))
            features = str(job.get("features", ""))
            rel_target = seeded_target("ci-artifacts", "ci-release")
            env = base_env(
                WORK_DIR,
                rel_target,
                tmp_dir,
                rustflags,
                    incremental=False,
            )
            cmd = ["cargo", "build", "--release", "--locked", "--offline"]
            if pkg:
                cmd.extend(["-p", pkg])
            if features:
                cmd.extend(["--features", features])
            cmd.extend(["--example" if target_kind == "example" else "--bin", target_name])
            build_step = run_step(cmd, cwd=rust_dir, env=env, log_path=log_dir / f"build_{target_name}.log")
            artifact: dict[str, Any] = {}
            exit_code = int(build_step["exit_code"])
            verdict_key = verdict_mode_key(job)
            if exit_code == 0:
                built = rel_target / "release" / ("examples" if target_kind == "example" else "") / target_name
                if built.is_file():
                    dest_dir = BINS_DIR / sha[:12]
                    dest_dir.mkdir(parents=True, exist_ok=True)
                    out_name = f"{target_name}+{features.replace(',', '+')}" if features else target_name
                    dest = dest_dir / out_name
                    tmp_bin = dest.with_name(f".{out_name}.{os.getpid()}.tmp")
                    shutil.copy2(built, tmp_bin)
                    os.replace(tmp_bin, dest)
                    digest = hashlib.sha256(dest.read_bytes()).hexdigest()
                    (dest_dir / f"{out_name}.sha256").write_text(f"{digest}  {out_name}\n", encoding="utf-8")
                    artifact = {"path": str(dest), "sha256": digest, "bytes": dest.stat().st_size, "features": features}
                else:
                    exit_code = 1
                    artifact = {"error": f"expected binary not found at {built}"}
            verdict = {
                "sha": sha,
                "mode": verdict_key,
                "status": "PASS" if exit_code == 0 else "FAIL",
                "exit_code": exit_code,
                "started_utc": started_utc,
                "finished_utc": utc_now(),
                "wall_ms": monotonic_ms() - t_total,
                "linker": linker_name,
                "artifact": artifact,
                "build": build_step,
                "log_dir": str(log_dir),
            }
            atomic_write_json(VERDICTS_DIR / verdict_key / f"{sha}.json", verdict)
            return verdict

        # Per-commit modes:
        # - "fast": uses [profile.ci] if defined (else --release) with incremental=1 + mold
        # - "release": uses --release with incremental=1 + mold
        use_ci_profile = (mode == "fast") and has_profile(WORK_DIR, "ci")
        nextest_profile_args = ["--cargo-profile", "ci"] if use_ci_profile else ["--cargo-profile", "release"]
        cargo_profile_args = ["--profile", "ci"] if use_ci_profile else ["--release"]
        test_target = FAST_ROOT / ("ci-test" if use_ci_profile else "ci-release-test")
        clippy_target = seeded_target("ci-clippy-branch", "ci-clippy")
        formal_target = FAST_ROOT / "ci-formal"

        cpus = os.cpu_count() or 4
        clippy_jobs = max(2, cpus // 3)
        # The test build is the critical path, and it is limited by job slots: from ~20 s on, 10-37
        # of its units stood ready while it held 18 slots on 24 vCPUs, and the vCPUs it left went
        # to gate-1's nice-19 work (79f1ef55, 9ae89e19 timing reports). With a slot per vCPU the
        # scheduler gives those back to it. Clippy and formal finish within the first ~20 s, while
        # the build is still waiting on its view -> codec -> intake chain and runs few units.
        test_jobs = cpus
        test_threads = max(4, cpus - 2)
        formal_jobs = max(2, cpus // 6)
        lean_jobs = max(2, cpus // 2)
        env_clippy = base_env(
            WORK_DIR,
            clippy_target,
            tmp_dir,
            rustflags,
            incremental=False,
            build_jobs=clippy_jobs,
        )
        env_test = base_env(
            WORK_DIR,
            test_target,
            tmp_dir,
            rustflags,
            incremental=True,
            build_jobs=test_jobs,
            test_threads=test_threads,
        )
        env_formal = base_env(
            WORK_DIR,
            formal_target,
            tmp_dir,
            rustflags,
            incremental=False,
            build_jobs=formal_jobs,
            lean_threads=lean_jobs,
        )

        def lane_clippy() -> dict[str, Any]:
            return run_step(
                [
                    "cargo",
                    "clippy",
                    "--offline",
                    "--locked",
                    "--release",
                    "--workspace",
                    "--all-targets",
                    "--",
                    "-D",
                    "warnings",
                ],
                cwd=rust_dir,
                env=env_clippy,
                log_path=log_dir / "clippy.log",
                stop=stop,
            )

        def lane_tests() -> dict[str, Any]:
            t0 = monotonic_ms()
            steps: dict[str, Any] = {}
            nextest_log = log_dir / "nextest.log"
            clear_timing_reports(test_target)
            nextest = run_step(
                [
                    "cargo",
                    "nextest",
                    "run",
                    "--offline",
                    "--locked",
                    *nextest_profile_args,
                    *nextest_config_args(WORK_DIR, tmp_dir),
                    "--timings",
                    "--workspace",
                    "--exclude",
                    "xtask",
                    # As the release gate builds them (xtask's run_test_lane): no example's release
                    # codegen; clippy checks every example, and one with tests says test = true.
                    "--lib",
                    "--bins",
                    "--tests",
                    "--no-fail-fast",
                    "--status-level",
                    "pass",
                    "--final-status-level",
                    "fail",
                ],
                cwd=rust_dir,
                env=env_test,
                log_path=nextest_log,
                stop=stop,
            )
            nextest["details"] = parse_nextest_log(nextest_log)
            nextest["build_timings"] = cargo_build_timings(test_target, log_dir, "nextest")
            steps["nextest"] = nextest

            doctests = run_step(
                [
                    "cargo",
                    "test",
                    "--doc",
                    "--offline",
                    "--locked",
                    *cargo_profile_args,
                    "--workspace",
                    "--exclude",
                    "xtask",
                ],
                cwd=rust_dir,
                env=env_test,
                log_path=log_dir / "doctests.log",
                stop=stop,
            )
            steps["doctests"] = doctests

            ok = all(s["exit_code"] == 0 for s in steps.values())
            return {
                "exit_code": 0 if ok else 1,
                "elapsed_ms": monotonic_ms() - t0,
                "profile": "ci" if use_ci_profile else "release",
                "steps": steps,
            }

        def lane_formal() -> dict[str, Any]:
            t0 = monotonic_ms()
            steps: dict[str, Any] = {}
            if has_xtask_subcommand(WORK_DIR, "ci-checks"):
                ci_log = log_dir / "xtask_ci_checks.log"
                ci_step = run_step(
                    ["cargo", "run", "--release", "--locked", "--offline", "-p", "xtask", "--", "ci-checks"],
                    cwd=rust_dir,
                    env=env_formal,
                    log_path=ci_log,
                    stop=stop,
                )
                if ci_step["exit_code"] == 0 and ci_log.is_file():
                    raw = ci_log.read_text(encoding="utf-8", errors="replace")
                    brace = raw.find("{")
                    if brace >= 0:
                        try:
                            parsed_ci = json.loads(raw[brace:])
                            if isinstance(parsed_ci.get("ast_audit"), dict):
                                ci_step["ast_audit"] = parsed_ci["ast_audit"]
                            if isinstance(parsed_ci.get("timings_ms"), dict):
                                ci_step["timings_ms"] = parsed_ci["timings_ms"]
                        except json.JSONDecodeError:
                            pass
                steps["xtask_ci_checks"] = ci_step
            else:
                steps["check_graph_noos"] = run_step(
                    ["cargo", "run", "--release", "--locked", "--offline", "-p", "xtask", "--", "check-graph-noos"],
                    cwd=rust_dir,
                    env=env_formal,
                    log_path=log_dir / "check_graph_noos.log",
                    stop=stop,
                )
            # Run fast xtask unit tests in /fast/ci-formal (where xtask was just compiled), keeping
            # them completely off the `tests` critical path and avoiding a second xtask build.
            steps["xtask_unit"] = run_step(
                [
                    "cargo",
                    "test",
                    "--offline",
                    "--locked",
                    "--release",
                    "-p",
                    "xtask",
                    "--",
                    "--skip",
                    "the_release_profile_cargo_resolves",
                    "--skip",
                    "each_extraction_control",
                    "--skip",
                    "the_crate_graph_is_the_table",
                    "--skip",
                    "exact_builds_with_no_os",
                ],
                cwd=rust_dir,
                env=env_formal,
                log_path=log_dir / "xtask_unit.log",
                stop=stop,
            )
            ok = all(s["exit_code"] == 0 for s in steps.values())
            return {
                "exit_code": 0 if ok else 1,
                "elapsed_ms": monotonic_ms() - t0,
                "steps": steps,
            }

        def lane_python() -> dict[str, Any]:
            return run_python_suite(WORK_DIR, env_formal, log_dir / "pytest.log", stop)

        shm_before = desk_shm_entries()
        with ThreadPoolExecutor(max_workers=4) as pool:
            f_clippy = pool.submit(lane_clippy)
            f_tests = pool.submit(lane_tests)
            f_formal = pool.submit(lane_formal)
            f_python = pool.submit(lane_python)
            yielded = yield_branch_to_release(job, stop, [f_clippy, f_tests, f_formal, f_python])
            res_clippy = f_clippy.result()
            res_tests = f_tests.result()
            res_formal = f_formal.result()
            res_python = f_python.result()

        lanes = {
            "clippy": res_clippy,
            "tests": res_tests,
            "formal": res_formal,
            "python": res_python,
            "shm": shm_guard(shm_before),
        }
        if yielded and lanes["shm"]["exit_code"] == 0:
            raise ReleaseWaiting(yielded)
        outcome = lane_outcome(lanes, stop)
        exit_code = outcome["exit_code"]
        verdict = {
            "sha": sha,
            "mode": mode,
            "status": "PASS" if exit_code == 0 else "FAIL",
            "exit_code": exit_code,
            "started_utc": started_utc,
            "finished_utc": utc_now(),
            "wall_ms": monotonic_ms() - t_total,
            "linker": linker_name,
            "load_start": load_start,
            "load_end": Path("/proc/loadavg").read_text(encoding="utf-8").strip() if Path("/proc/loadavg").is_file() else "",
            "checkout_ms": checkout["elapsed_ms"],
            "repaired_torn_units": repaired,
            "quarantine": quarantine(WORK_DIR),
            "lake_build": checkout.get("lake_build", {}),
            "lanes": lanes,
            **{k: v for k, v in outcome.items() if k != "exit_code"},
            "log_dir": str(log_dir),
        }
        atomic_write_json(VERDICTS_DIR / mode / f"{sha}.json", verdict)
        return verdict
    finally:
        if previous_lake is not None:
            lake_link.unlink(missing_ok=True)
            lake_link.symlink_to(previous_lake)
        if cold:
            cold.cleanup()
        shutil.rmtree(tmp_dir, ignore_errors=True)


def run_python_suite(
    work_dir: Path,
    env: dict[str, str],
    log_path: Path,
    stop: LaneStop | None = None,
) -> dict[str, Any]:
    pytest_bin = VENV_BIN / "pytest"
    if not pytest_bin.is_file():
        return {"exit_code": 1, "elapsed_ms": 0, "error": f"missing {pytest_bin}", "log": str(log_path)}
    tests_dir = work_dir / "tests"
    if not tests_dir.is_dir():
        return {"exit_code": 1, "elapsed_ms": 0, "error": f"missing {tests_dir}", "log": str(log_path)}
    return run_step(
        [str(pytest_bin), "-q", "tests"],
        cwd=work_dir,
        env=env,
        log_path=log_path,
        stop=stop,
    )


def _git_bare(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "--git-dir", str(REPO_BARE), *args],
        capture_output=True,
        text=True,
        check=False,
    )


def integration_tip() -> str:
    """The commit integration/one-state names in the mirror (every ci.py submission pushes it)."""
    if not REPO_BARE.is_dir():
        return ""
    res = _git_bare("rev-parse", "--verify", "-q", f"{INTEGRATION_REF}^{{commit}}")
    return res.stdout.strip() if res.returncode == 0 else ""


def adds_nothing_to(tip: str, sha: str) -> bool:
    """True when merging `sha` into `tip` leaves tip's tree as it is: every change the commit
    makes is already in integration, whether it arrived by fast-forward, merge or cherry-pick.
    The tip itself is not 'already in' itself; its own verdict is the one being asked for."""
    if not tip or not sha or sha == tip:
        return False
    if _git_bare("merge-base", "--is-ancestor", sha, tip).returncode == 0:
        return True
    tip_tree = _git_bare("rev-parse", f"{tip}^{{tree}}")
    merged = _git_bare("merge-tree", "--write-tree", tip, sha)
    if tip_tree.returncode != 0 or merged.returncode != 0:
        return False
    return merged.stdout.split("\n", 1)[0].strip() == tip_tree.stdout.strip()


INTEGRATION_LOG = CI_ROOT / "integration.jsonl"


def advance_integration(sha: str) -> dict[str, Any]:
    """The merge queue: move integration/one-state to a candidate whose release gate just passed.

    Only a fast-forward: the candidate must contain the current tip, so nothing on integration is
    ever lost or rewritten, and the move is a compare-and-swap on the tip the check was made
    against, so a tip moved meanwhile (by a push or another candidate) is left alone and reported.
    Every move is appended to integration.jsonl. The runner updates itself from the new tip at
    its next pick, and every ci.py call fast-forwards the workers' integration/one-state to it.
    """
    tip = integration_tip()
    if not tip:
        return {"advanced": False, "reason": f"the mirror has no {INTEGRATION_REF}"}
    if sha == tip:
        return {"advanced": False, "reason": "already the tip", "tip": tip}
    if _git_bare("merge-base", "--is-ancestor", tip, sha).returncode != 0:
        return {
            "advanced": False,
            "reason": f"does not fast-forward {INTEGRATION_REF}: the tip {tip[:12]} is not in it",
            "tip": tip,
        }
    moved = _git_bare("update-ref", "-m", f"merge queue: release gate PASS on {sha}", INTEGRATION_REF, sha, tip)
    if moved.returncode != 0:
        return {
            "advanced": False,
            "reason": f"{INTEGRATION_REF} moved during the check: {moved.stderr.strip()}",
            "tip": tip,
        }
    record = {"advanced": True, "from": tip, "to": sha, "at_utc": utc_now()}
    INTEGRATION_LOG.parent.mkdir(parents=True, exist_ok=True)
    with INTEGRATION_LOG.open("a", encoding="utf-8") as log:
        log.write(json.dumps(record, sort_keys=True) + "\n")
    return record


def _land_git(*args: str, wt: Path | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(LAND_WT if wt is None else wt), "-c", "core.hooksPath=/dev/null", *args],
        capture_output=True,
        text=True,
        check=False,
        env={**os.environ, **QUEUE_COMMITTER},
    )


def _land_worktree(tip: str, wt: Path | None = None) -> str:
    """A worktree of the mirror (default the queue's own), clean and detached at `tip`; \"\" or why not."""
    wt = LAND_WT if wt is None else wt
    if not (wt / ".git").exists():
        if wt.exists():
            shutil.rmtree(wt)
        _git_bare("worktree", "prune")
        added = _git_bare("worktree", "add", "--detach", "--force", str(wt), tip)
        if added.returncode != 0:
            return f"git worktree add failed: {added.stderr.strip()}"
    _land_git("rebase", "--abort", wt=wt)
    for args in (("reset", "--hard", "-q"), ("clean", "-fdxq"), ("checkout", "-q", "--detach", "--force", tip)):
        res = _land_git(*args, wt=wt)
        if res.returncode != 0:
            return f"git {' '.join(args)} failed: {res.stderr.strip()}"
    return ""


def replay_onto_tip(sha: str, tip: str, wt: Path | None = None, *, keep_ref: bool = True) -> dict[str, Any]:
    """The change `sha` makes, replayed onto `tip`: what landing it would make integration.

    The commits `sha` has and the tip lacks are replayed in order onto the tip,
    each keeping its author and message, with the merge queue as committer. A commit
    whose patch the tip already has is dropped, as are merges, which the history does not keep.
    The result is one of: a candidate commit whose parent chain is the tip; nothing left to add
    (`empty`); or a conflict, naming the commit that did not apply and its conflicting files.
    """
    if adds_nothing_to(tip, sha) or sha == tip:
        return {"ok": True, "empty": True, "candidate": tip, "replayed": 0}
    why = _land_worktree(tip, wt)
    if why:
        return {"ok": False, "error": why}
    base = _git_bare("merge-base", tip, sha).stdout.strip()
    if not base:
        return {"ok": False, "error": f"{sha[:12]} shares no history with integration"}
    # Use the tip as upstream so Git compares both histories for equivalent patches.
    # With the merge base as upstream, a picked patch can conflict with its own later edits.
    rebased = _land_git("rebase", "--no-reapply-cherry-picks", tip, sha, wt=wt)
    if rebased.returncode != 0:
        conflicted = [f for f in _land_git("diff", "--name-only", "--diff-filter=U", wt=wt).stdout.splitlines() if f]
        stopped_at = _land_git("rev-parse", "--verify", "-q", "REBASE_HEAD", wt=wt).stdout.strip()
        subject = _land_git("log", "-1", "--format=%s", stopped_at, wt=wt).stdout.strip() if stopped_at else ""
        _land_git("rebase", "--abort", wt=wt)
        return {
            "ok": False,
            "conflict": conflicted,
            "at": stopped_at,
            "at_subject": subject,
            "error": rebased.stderr.strip()[-2000:] if not conflicted else "",
        }
    candidate = _land_git("rev-parse", "HEAD", wt=wt).stdout.strip()
    if candidate == tip:
        return {"ok": True, "empty": True, "candidate": tip, "replayed": 0}
    count = _land_git("rev-list", "--count", f"{tip}..{candidate}", wt=wt).stdout.strip()
    # A ref keeps the candidate alive and lets the CI checkout fetch it (refs/ci/*).
    if keep_ref:
        _git_bare("update-ref", f"refs/ci/land/{candidate}", candidate)
    return {"ok": True, "empty": False, "candidate": candidate, "replayed": int(count or 0)}


def _hold_path(key: str) -> Path:
    return HOLDS_DIR / f"{key.replace('/', '%2F')}.json"


def holds() -> list[dict[str, Any]]:
    out = []
    for path in sorted(HOLDS_DIR.glob("*.json")) if HOLDS_DIR.is_dir() else []:
        try:
            out.append(json.loads(path.read_text(encoding="utf-8")))
        except (OSError, json.JSONDecodeError):
            continue
    return out


def held_by(job: dict[str, Any]) -> dict[str, Any] | None:
    """The hold that stops this land job, if any: one on a prefix (7+ hex) of its commit, or on
    its branch."""
    if verdict_mode_key(job) != LAND_MODE:
        return None
    sha = str(job.get("sha", ""))
    branch = branch_of(job)
    for hold in holds():
        key = str(hold.get("key", ""))
        if (len(key) >= 7 and sha.startswith(key)) or (branch and key == branch):
            return hold
    return None


def set_hold(key: str, by: str, reason: str) -> dict[str, Any]:
    record = {"key": key, "by": by, "reason": reason, "at_utc": utc_now()}
    atomic_write_json(_hold_path(key), record)
    return record


def clear_hold(key: str) -> bool:
    path = _hold_path(key)
    existed = path.is_file()
    path.unlink(missing_ok=True)
    return existed


def run_per_commit_job(job: dict[str, Any]) -> dict[str, Any]:
    """A per-commit check (fast, release) of a change as it would land: replayed onto the current
    integration tip, as a land job is, and checked there.

    Every job then builds on the one tree the tip is, and recompiles only what its own change
    touches, where a job on its branch's own base recompiled everything between that base and the
    last job's. Its verdict is also the question a worker asks: would this pass if it landed now.
    The verdict is stored under the submitted commit and names the commit checked (`tested_as`)
    and the tip it was replayed onto. A change that does not apply to the tip is red, naming the
    commit and files that conflict.
    """
    sha = str(job["sha"])
    mode = str(job.get("mode", "fast"))
    tip = integration_tip()
    replay = replay_onto_tip(sha, tip) if tip else {"ok": True, "empty": False, "candidate": sha, "replayed": 0}
    context = {"base_tip": tip, "replayed": replay.get("replayed", 0)}
    if not replay.get("ok"):
        reason = (
            f"conflicts with integration {tip[:12]} at {str(replay.get('at', ''))[:12]} "
            f"({replay.get('at_subject', '')}): {', '.join(replay['conflict'])}"
            if replay.get("conflict")
            else str(replay.get("error", "replay failed"))
        )
        verdict = {
            "sha": sha,
            "mode": mode,
            "status": "FAIL",
            "exit_code": 1,
            "started_utc": utc_now(),
            "finished_utc": utc_now(),
            "wall_ms": 0,
            "reason": reason,
            "replay": replay,
            **context,
        }
        atomic_write_json(VERDICTS_DIR / mode / f"{sha}.json", verdict)
        return verdict
    candidate = str(replay["candidate"])
    checked = run_ci_job({**job, "sha": candidate})
    if candidate == sha:
        verdict = {**checked, **context, "tested_as": sha}
    else:
        verdict = {**checked, **context, "sha": sha, "tested_as": candidate}
    atomic_write_json(VERDICTS_DIR / mode / f"{sha}.json", verdict)
    return verdict


def run_pregate_job(job: dict[str, Any]) -> dict[str, Any]:
    """Pre-gate a branch's commit: replay it onto the integration tip, as a land would, and run the
    land gate on the result in the gate's own checkout and target, so its tests' passes are
    recorded under the keys the land will look up (a test's key holds the paths its binary was
    built at) and the target holds its build. Nothing moves; the verdict, under the submitted
    commit, names the commit checked (`tested_as`) and the tip. A change already in integration,
    or one that does not apply, is not checked."""
    sha = str(job["sha"])
    tip = integration_tip()
    started = utc_now()
    if tip and (adds_nothing_to(tip, sha) or sha == tip):
        return drop_job(None, job, "in-integration", in_integration_detail(tip))
    # The candidate keeps a ref, which the gate's checkout fetches it by.
    replay = replay_onto_tip(sha, tip) if tip else {"ok": True, "candidate": sha, "replayed": 0}
    context = {"base_tip": tip, "replayed": replay.get("replayed", 0)}
    if not replay.get("ok") or replay.get("empty"):
        verdict = {
            "sha": sha, "mode": PREGATE_MODE, "status": "FAIL", "exit_code": 1,
            "started_utc": started, "finished_utc": utc_now(), "wall_ms": 0,
            "reason": "does not apply to the tip" if not replay.get("ok") else "adds nothing the queue ahead of it lacks",
            "replay": replay, **context,
        }
        atomic_write_json(VERDICTS_DIR / PREGATE_MODE / f"{sha}.json", verdict)
        return verdict
    candidate = str(replay["candidate"])
    checked = run_ci_job({**job, "sha": candidate, "mode": LAND_GATE_MODE, PREGATE_MODE: True, "merge": False})
    verdict = {**checked, **context, "sha": sha, "mode": PREGATE_MODE, "tested_as": candidate}
    atomic_write_json(VERDICTS_DIR / PREGATE_MODE / f"{sha}.json", verdict)
    return verdict


LAND_BATCH_MAX = 8


def _requeue_land(job: dict[str, Any], *, attempt: int | None = None) -> None:
    """Put a land job back in the queue at the place its submission gave it."""
    again = {**job}
    if attempt is not None:
        again["attempt"] = attempt
    sha = str(job["sha"])
    job_id = f"0-{int(time.time() * 1000)}-{sha[:12]}-{LAND_MODE}"
    again["job_id"] = job_id
    QUEUE_DIR.mkdir(parents=True, exist_ok=True)
    atomic_write_json(QUEUE_DIR / f"{job_id}.json", again)


def run_land_batch(jobs: list[dict[str, Any]]) -> dict[str, dict[str, Any] | None]:
    """Land submitted changes, in order, with as few release gates as their outcome allows.

    Each change is replayed onto the tip as the changes ahead of it left it, so the batch is a
    chain tip -> c1 -> ... -> cn whose every commit is a state integration would pass through. A
    change that does not apply is red (a conflict) and stays out of the chain; one that adds
    nothing passes without a gate. The release gate runs on cn. Green: integration moves to cn and
    every change in the chain has landed. Red: a binary search over the chain finds the first
    commit ck whose gate is red, with c(k-1) green (the tip is green, being integration):
    integration moves to c(k-1), change k is red with ck's verdict, and the changes after it go
    back to the queue at their places, to be replayed onto the new tip. One gate when all are
    green; 1 + ceil(log2 n) when one is red. Between gates, a higher-priority job or
    a hold on a suspect change returns the unresolved suffix to the scheduler.

    Returns each submitted sha's land verdict, or None for a change put back in the queue.
    """
    t0 = monotonic_ms()
    started_utc = utc_now()
    results: dict[str, dict[str, Any] | None] = {}
    batch = [str(job["sha"]) for job in jobs]

    def finish(job: dict[str, Any], verdict: dict[str, Any]) -> None:
        sha = str(job["sha"])
        record = {
            "sha": sha,
            "mode": LAND_MODE,
            "branch": branch_of(job),
            "submitted_by": job.get("submitted_by", ""),
            "submitted_utc": job.get("submitted_utc", ""),
            "started_utc": started_utc,
            "attempt": int(job.get("attempt", 1)),
            "next": is_next_land(job),
            "batch": batch,
            **verdict,
            "finished_utc": utc_now(),
            "land_wall_ms": monotonic_ms() - t0,
        }
        atomic_write_json(VERDICTS_DIR / LAND_MODE / f"{sha}.json", record)
        results[sha] = record

    tip = integration_tip()
    if not tip:
        for job in jobs:
            finish(job, {"status": "FAIL", "exit_code": 2, "reason": f"the mirror has no {INTEGRATION_REF}"})
        return results

    published: dict[str, int] = {}
    chain: list[tuple[dict[str, Any], str, int]] = []
    cur = tip
    for job in jobs:
        sha = str(job["sha"])
        if adds_nothing_to(tip, sha) or sha == tip:
            finish(
                job,
                {
                    "status": "PASS",
                    "exit_code": 0,
                    "base_tip": tip,
                    "candidate": tip,
                    "replayed": 0,
                    "integration": {"advanced": False, "reason": "every change is already in integration", "tip": tip},
                },
            )
            continue
        replay = replay_onto_tip(sha, cur)
        ahead = f" with the {len(chain)} change(s) queued ahead of it" if chain else ""
        if not replay.get("ok"):
            reason = (
                f"conflicts with integration {tip[:12]}{ahead} at {str(replay.get('at', ''))[:12]} "
                f"({replay.get('at_subject', '')}): {', '.join(replay['conflict'])}"
                if replay.get("conflict")
                else str(replay.get("error", "replay failed"))
            )
            finish(job, {"status": "FAIL", "exit_code": 1, "reason": reason, "replay": replay, "base_tip": tip})
        elif replay.get("empty"):
            # Its changes are in the chain ahead of it (a branch built on another queued branch),
            # not in integration: it lands exactly when the commit that carries them does.
            chain.append((job, cur, 0))
        else:
            cur = str(replay["candidate"])
            published.setdefault(cur, time.time_ns())
            chain.append((job, cur, int(replay.get("replayed", 0))))
    if not chain:
        return results

    all_lanes = any(bool(job.get("all_lanes")) for job, _, _ in chain)
    gates: dict[int, dict[str, Any]] = {}
    gated: dict[str, dict[str, Any]] = {}
    # The longest prefix already on integration, and the record of the move that put it there.
    landed = {"k": 0, "integ": {}}

    def gate(k: int) -> bool:
        # Positions whose changes rode in with the one before share its commit and its gate.
        commit = chain[k - 1][1]
        if commit not in gated:
            gated[commit] = run_ci_job({
                "sha": commit, "mode": LAND_GATE_MODE, "merge": False,
                "land_candidate": True, "priority": 0, "all_lanes": all_lanes,
                "force": any(job.get("force") for job, _, _ in chain[:k]),
                "published_ns": published[commit],
            })
        gates[k] = gated[commit]
        green_here = gates[k].get("exit_code") == 0
        # A green prefix lands at once, not after the bisection ends: every later candidate of
        # the chain descends from it, so each later move is still a fast-forward.
        if green_here and k > landed["k"]:
            moved = advance_integration(commit)
            if moved.get("advanced"):
                landed["k"], landed["integ"] = k, moved
        return green_here

    n = len(chain)
    if gate(n):
        green, red = n, None
    else:
        green, red = 0, n
        while red - green > 1:
            # Only a single suspect can inherit a failed gate. Until then, keep
            # the landed prefix and let the queue schedule the rest in order.
            waiting = pick_next_job()
            if (waiting and queue_rank(waiting[1]) < queue_rank(jobs[0])) or any(
                held_by(job) for job, _, _ in chain[green:red]
            ):
                red = None
                break
            mid = (green + red) // 2
            if gate(mid):
                green = mid
            else:
                red = mid

    integ: dict[str, Any] = landed["integ"]
    if green > landed["k"]:
        integ = advance_integration(chain[green - 1][1])
        if not integ.get("advanced"):
            # The tip moved under the batch (a push by hand): replay every change onto the new tip.
            for job, _, _ in chain:
                attempt = int(job.get("attempt", 1))
                if attempt < LAND_ATTEMPTS:
                    _requeue_land(job, attempt=attempt + 1)
                    results[str(job["sha"])] = None
                else:
                    finish(job, {"status": "FAIL", "exit_code": 1, "base_tip": tip, "reason": f"integration kept moving: {integ.get('reason', '')}"})
            return results

    gate_fields = ("lanes", "red_lanes", "stopped_lanes", "stopped_by", "log_dir", "linker", "load_start", "load_end", "wall_ms", "lake_build", "quarantine")
    for position, (job, candidate, replayed) in enumerate(chain, start=1):
        if position <= green:
            g = gates[green]
            finish(
                job,
                {
                    **{k: g[k] for k in gate_fields if k in g},
                    "status": "PASS",
                    "exit_code": 0,
                    "base_tip": tip,
                    "candidate": candidate,
                    "replayed": replayed,
                    "landed_as": chain[green - 1][1],
                    "integration": integ,
                    "gate_verdict": str(VERDICTS_DIR / LAND_GATE_MODE / f"{chain[green - 1][1]}.json"),
                },
            )
        elif position == red:
            g = gates[red]
            before = f"integration {tip[:12]} with the {position - 1} change(s) ahead of it" if position > 1 else f"integration {tip[:12]}"
            finish(
                job,
                {
                    **{k: g[k] for k in gate_fields if k in g},
                    "status": "FAIL",
                    "exit_code": 1,
                    "base_tip": tip,
                    "candidate": candidate,
                    "replayed": replayed,
                    "reason": f"the land gate is red with this change and green on {before}",
                    "gate_verdict": str(VERDICTS_DIR / LAND_GATE_MODE / f"{candidate}.json"),
                },
            )
        else:
            _requeue_land(job)
            results[str(job["sha"])] = None
    new_tip = integration_tip()
    if new_tip and new_tip != tip:
        follow_with_release(new_tip)
    return results


def follow_with_release(tip: str) -> dict[str, Any] | None:
    """Queue the release gate of integration's new tip `tip`: the shipping binaries built and tested
    in the release profile and published, as `deploy/release.py stage` takes them. It ranks behind
    every land and gives way to one that arrives while it runs (yield_branch_to_release), so a land
    never waits on a release build; a newer tip's release gate supersedes a queued older one, and a
    deploy that asks for this tip's release gate joins it and keeps it running."""
    if not tip:
        return None
    for path, data in _read_queue():
        if data.get(AUTO_RELEASE) and data.get("sha") != tip:
            drop_job(path, data, "superseded", {"by": tip})
    return enqueue_job({
        "sha": tip, "mode": "release-gate", "priority": 1, AUTO_RELEASE: True,
        "ref": INTEGRATION_REF, "submitted_by": "merge queue",
    })


def run_land_job(job: dict[str, Any]) -> dict[str, Any] | None:
    """Land one submitted change ([`run_land_batch`] of one)."""
    return run_land_batch([job])[str(job["sha"])]


def land_batch_from(head_path: Path, head: dict[str, Any]) -> list[tuple[Path, dict[str, Any]]]:
    """The land jobs to take together: the one the runner picked, then those after it in queue
    order, up to LAND_BATCH_MAX, stopping at the first job of another mode at the same priority
    so nothing is landed out of its turn. Held jobs stay where they are. A `--next` land gates
    alone, and is never taken into another batch: the tip it leaves is integration and that
    change, and nothing else."""
    if is_next_land(head):
        return [(head_path, head)]
    order = []
    for path, data in _read_queue():
        if held_by(data) is not None:
            continue
        order.append(((int(data.get("priority", 1)), 0 if data.get("mode") == "build-bin" else 1, str(data.get("submitted_utc", "")), path.name), path, data))
    order.sort(key=lambda item: item[0])
    batch: list[tuple[Path, dict[str, Any]]] = [(head_path, head)]
    seen = {str(head.get("sha", ""))}
    started = False
    for _, path, data in order:
        if path == head_path:
            started = True
            continue
        if not started:
            continue
        if verdict_mode_key(data) != LAND_MODE or int(data.get("priority", 1)) != int(head.get("priority", 0)):
            break
        if str(data.get("sha", "")) in seen or is_next_land(data):
            continue
        seen.add(str(data.get("sha", "")))
        batch.append((path, data))
        if len(batch) >= LAND_BATCH_MAX:
            break
    return batch


def branch_of(job: dict[str, Any]) -> str:
    """The branch a job was submitted from (`submitted_by` is `<branch>@<worktree>`)."""
    by = str(job.get("submitted_by", "")).strip()
    branch = by.rsplit("@", 1)[0] if "@" in by else by
    return "" if branch in ("", "detached", "HEAD") else branch


def dropped_record_path(mode_key: str, sha: str) -> Path:
    return DROPPED_DIR / mode_key / f"{sha}.json"


def integration_verdicts(tip: str) -> dict[str, str]:
    found: dict[str, str] = {}
    for mode in (*PER_COMMIT_MODES, "release-gate", LAND_GATE_MODE):
        path = VERDICTS_DIR / mode / f"{tip}.json"
        if path.is_file():
            try:
                found[mode] = str(json.loads(path.read_text(encoding="utf-8")).get("status", ""))
            except (OSError, json.JSONDecodeError):
                continue
    return found


def drop_job(path: Path | None, job: dict[str, Any], reason: str, detail: dict[str, Any]) -> dict[str, Any]:
    """Remove a queued job and leave a record its submitter's `status` reads instead of a verdict."""
    sha = str(job.get("sha", ""))
    mode_key = verdict_mode_key(job)
    record = {
        "sha": sha,
        "mode": mode_key,
        "state": "dropped",
        "reason": reason,
        **detail,
        "branch": branch_of(job),
        "submitted_by": job.get("submitted_by", ""),
        "submitted_utc": job.get("submitted_utc", ""),
        "dropped_utc": utc_now(),
    }
    atomic_write_json(dropped_record_path(mode_key, sha), record)
    if path is not None:
        path.unlink(missing_ok=True)
    return record


def in_integration_detail(tip: str) -> dict[str, Any]:
    return {"integration_tip": tip, "integration_verdicts": integration_verdicts(tip)}


def already_in_integration_candidate(job: dict[str, Any]) -> bool:
    """A branch job asking for a per-commit verdict, or a pre-gate, without --force."""
    return (
        int(job.get("priority", 1)) >= 1
        and str(job.get("mode", "fast")) in (*PER_COMMIT_MODES, PREGATE_MODE)
        and not bool(job.get("force", False))
    )


def already_in_integration(job: dict[str, Any], tip: str) -> bool:
    return already_in_integration_candidate(job) and adds_nothing_to(tip, str(job.get("sha", "")))


def _read_queue() -> list[tuple[Path, dict[str, Any]]]:
    entries: list[tuple[Path, dict[str, Any]]] = []
    for path in sorted(QUEUE_DIR.glob("*.json")):
        try:
            entries.append((path, json.loads(path.read_text(encoding="utf-8"))))
        except (OSError, json.JSONDecodeError):
            continue
    return entries


def _supersedes_by_branch(job: dict[str, Any]) -> bool:
    """Below integration priority, and every land job: a branch's newer job replaces its older."""
    if job.get("force") or job.get("all_lanes") or job.get("merge"):
        return False
    return int(job.get("priority", 1)) >= 1 or verdict_mode_key(job) == LAND_MODE


def supersede_queued_jobs(job: dict[str, Any]) -> int:
    """Below integration (`priority >= 1`), a newer job from a branch replaces every queued job of
    the same branch and mode: the branch has moved on and only its newest commit can be merged."""
    branch = branch_of(job)
    mode_key = verdict_mode_key(job)
    if not _supersedes_by_branch(job) or not branch or not QUEUE_DIR.is_dir():
        return 0
    removed = 0
    for path, data in _read_queue():
        if path.stem == job.get("job_id"):
            continue
        if _supersedes_by_branch(data) and branch_of(data) == branch and verdict_mode_key(data) == mode_key:
            if str(data.get("sha", "")) == str(job.get("sha", "")):
                path.unlink(missing_ok=True)
            else:
                drop_job(path, data, "superseded", {"superseded_by": str(job.get("sha", ""))})
            removed += 1
    return removed


def prune_queue() -> list[dict[str, Any]]:
    """Drop the queued branch jobs whose verdict can no longer change what anyone merges.

    Two cases, checked when the runner picks its next job (jobs queued before integration moved
    or by an older client are covered too): an older job of a branch and mode that has a newer one
    queued, and a per-commit job whose every change is already in integration/one-state.
    Integration jobs (priority 0) are never dropped.
    """
    entries = _read_queue()
    dropped: list[dict[str, Any]] = []
    newest: dict[tuple[str, str], tuple[Path, dict[str, Any]]] = {}
    for path, data in sorted(entries, key=lambda e: (str(e[1].get("submitted_utc", "")), e[0].name)):
        branch = branch_of(data)
        if not _supersedes_by_branch(data) or not branch:
            continue
        key = (branch, verdict_mode_key(data))
        prior = newest.get(key)
        if prior is not None:
            if str(prior[1].get("sha", "")) == str(data.get("sha", "")):
                prior[0].unlink(missing_ok=True)
            else:
                dropped.append(drop_job(prior[0], prior[1], "superseded", {"superseded_by": str(data.get("sha", ""))}))
        newest[key] = (path, data)
    remaining = [(p, d) for p, d in entries if p.exists()]
    if any(already_in_integration_candidate(d) for _, d in remaining):
        tip = integration_tip()
        if tip:
            for path, data in remaining:
                if already_in_integration(data, tip):
                    dropped.append(drop_job(path, data, "in-integration", in_integration_detail(tip)))
    return dropped


def enqueue_job(job_payload: dict[str, Any]) -> dict[str, Any]:
    enqueued_ns = time.time_ns()
    sha = str(job_payload["sha"])
    force = bool(job_payload.get("force", False))
    priority = int(job_payload.get("priority", 2))
    mode_key = verdict_mode_key(job_payload)
    verdict_path = VERDICTS_DIR / mode_key / f"{sha}.json"
    if mode_key == LAND_MODE:
        # What landing a change does depends on the tip it meets, so a land job always runs, and
        # the verdict of an earlier submission of the same commit no longer answers for it.
        verdict_path.unlink(missing_ok=True)
    elif mode_key == "release-gate":
        # A source SHA is not the identity of its toolchain, evidence or
        # installed products. A fresh publication resolves the graph again.
        verdict_path.unlink(missing_ok=True)
    elif verdict_path.is_file() and not force:
        verdict = json.loads(verdict_path.read_text(encoding="utf-8"))
        # A verdict that stopped lanes early does not answer a request for every lane.
        if not (job_payload.get("all_lanes") and verdict.get("stopped_lanes")):
            return {"state": "cached", "verdict": verdict}
    if mode_key == "release-gate" and not force:
        # All clients read the verdict keyed by mode and SHA. A second submitter
        # can join an active gate only if it already includes every requested action.
        for active_path in IN_PROGRESS_DIR.glob("*.json"):
            try:
                active = json.loads(active_path.read_text(encoding="utf-8"))
            except (FileNotFoundError, json.JSONDecodeError):
                continue
            if active.get("sha") != sha or verdict_mode_key(active) != mode_key:
                continue
            if all(not job_payload.get(flag) or active.get(flag) for flag in ("merge", "all_lanes")):
                if active.get(AUTO_RELEASE) and not job_payload.get(AUTO_RELEASE):
                    # A deploy waits on it now: it no longer gives way to lands.
                    CLAIMS_DIR.mkdir(parents=True, exist_ok=True)
                    (CLAIMS_DIR / sha).write_text(utc_now() + "\n", encoding="utf-8")
                return {"state": "running", "job_id": active_path.stem, "sha": sha, "mode": mode_key}
    if verdict_path.is_file() and (force or job_payload.get("all_lanes")):
        verdict_path.unlink(missing_ok=True)
    dropped_record_path(mode_key, sha).unlink(missing_ok=True)
    payload = dict(job_payload)
    payload.setdefault("submitted_utc", utc_now())
    payload["enqueued_ns"] = enqueued_ns
    # Receive-pack publishes each detached revision by atomically installing
    # this ref. Read its timestamp and value from the same open descriptor.
    for prefix in ("commit", "wip"):
        ref = f"refs/ci/{prefix}-{sha[:12]}"
        if payload.get("ref") == ref:
            try:
                with (REPO_BARE / ref).open() as published:
                    if published.read().strip() == sha:
                        payload["published_ns"] = os.fstat(published.fileno()).st_mtime_ns
            except FileNotFoundError:
                pass
    QUEUE_DIR.mkdir(parents=True, exist_ok=True)
    superseded = 0
    if already_in_integration_candidate(payload):
        tip = integration_tip()
        if already_in_integration(payload, tip):
            record = drop_job(None, payload, "in-integration", in_integration_detail(tip))
            return {"state": "dropped", "record": record, "superseded": superseded}
    job_id = f"{priority}-{int(time.time() * 1000)}-{sha[:12]}-{mode_key}"
    payload["job_id"] = job_id
    atomic_write_json(QUEUE_DIR / f"{job_id}.json", payload)
    superseded = supersede_queued_jobs(payload)
    return {
        "state": "queued",
        "job_id": job_id,
        "sha": sha,
        "mode": mode_key,
        "superseded": superseded,
    }


def is_next_land(data: dict[str, Any]) -> bool:
    """A land job sent with `--next`: the release lane (see queue_rank and land_batch_from)."""
    return verdict_mode_key(data) == LAND_MODE and bool(data.get("next"))


def queue_rank(data: dict[str, Any]) -> tuple[int, int]:
    """Order: a land sent with `--next`, urgent integration releases, staging and
    binary builds, then ordinary integration and branch checks by priority.

    `--next` is the release lane: a change the live desk is waiting for, which the integrator
    sends to gate alone and ahead of everything queued (twice on 14 Dec a release stack waited
    behind ordinary batches until the queue was held by hand: avior's at 17:27Z, liesma's at
    18:41Z, room #2755). A running gate finishes before the lane takes over; speculative branch checks yield. A
    build is about a minute of compile that moves no ref, and a
    read of a real tape waits on its binary; ranked behind lands, three builds waited 75-85 minutes
    on 14 Dec while every new land entered ahead of them (room #2622)."""
    if is_next_land(data):
        return (-2, 0)
    # The merge queue's release gate of a new tip follows every land.
    if data.get(AUTO_RELEASE):
        return (1, 0)
    # A pre-gate takes only the time nothing else wants.
    if verdict_mode_key(data) == PREGATE_MODE:
        return (3, 0)
    # A requested urgent integration release outranks a branch requesting
    # binaries. Both carry release-gate, including ordinary priority-2 builds.
    if data.get("mode") == "release-gate" and data.get("merge") and int(data.get("priority", 1)) < 0:
        return (-2, 1)
    # A speculative workspace snapshot cannot be staged ahead of a shipping candidate.
    if data.get("mode") == "release-gate" and str(data.get("ref", "")).startswith("refs/ci/wip-"):
        return (int(data.get("priority", 2)), 1)
    # A release gate without `--merge` is asked for by `release.py stage`, for the commit a
    # release is staged from, and the builds of its binaries follow it at the same rank. A merge
    # queue candidate's release gate (`--release-gate --merge`) keeps its priority.
    if data.get("mode") == "build-bin" or (data.get("mode") == "release-gate" and not data.get("merge")):
        return (-1, 0)
    return (int(data.get("priority", 1)), 1)


def pick_next_job() -> tuple[Path, dict[str, Any]] | None:
    QUEUE_DIR.mkdir(parents=True, exist_ok=True)
    if any(QUEUE_DIR.glob("*.json")):
        for record in prune_queue():
            print(json.dumps({"dropped": record}, sort_keys=True), flush=True)
    candidates: list[tuple[int, int, str, Path, dict[str, Any]]] = []
    for path, data in _read_queue():
        if held_by(data) is not None:
            continue
        successor = release_successor(data)
        if successor:
            drop_job(path, data, "superseded", {"by": successor})
            continue
        prio, mode_rank = queue_rank(data)
        submitted = str(data.get("submitted_utc", ""))
        candidates.append((prio, mode_rank, submitted, path, data))
    if not candidates:
        return None
    candidates.sort(key=lambda item: (item[0], item[1], item[2], item[3].name))
    _, _, _, chosen_path, chosen_data = candidates[0]
    return chosen_path, chosen_data


def install_runner(source: str) -> None:
    """Publish just the independently tested scheduler. No application ref moves."""
    sha = _git_bare("rev-parse", "--verify", "--end-of-options", source + "^{commit}")
    sha.check_returncode()
    commit = sha.stdout.strip()
    versions = CI_ROOT / "runner-versions"
    versions.mkdir(exist_ok=True)
    with (versions / "install.lock").open("w") as lock, tempfile.TemporaryDirectory(dir=versions) as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX)
        tree = Path(tmp) / "src"
        _git_bare("worktree", "add", "--detach", str(tree), commit).check_returncode()
        try:
            candidate = tree / ".agents/tools/ci_runner.py"
            source_bytes = candidate.read_bytes()
            compile(source_bytes, str(candidate), "exec")
            env = dict(os.environ, PATH=build_tool_path(), SEMARB_CI_ROOT=str(Path(tmp) / "test-ci"))
            subprocess.run([str(VENV_BIN / "pytest"), "-q", "tests/test_ci_tools.py"],
                           cwd=tree, env=env, check=True)
            dest = CI_ROOT / "ci_runner.py"
            if dest.exists():
                previous = dest.read_bytes()
                (versions / hashlib.sha256(previous).hexdigest()).write_bytes(previous)
            digest = hashlib.sha256(source_bytes).hexdigest()
            (versions / digest).write_bytes(source_bytes)
            record = {"commit": commit, "sha256": digest, "verified": utc_now()}
            atomic_write_json(versions / f"{digest}.json", record)
            staged = Path(tmp) / "runner"
            staged.write_bytes(source_bytes)
            staged.chmod(0o755)
            os.replace(staged, dest)
            print(json.dumps(record))
        finally:
            _git_bare("worktree", "remove", "--force", str(tree)).check_returncode()


def requeue_orphaned_in_progress() -> None:
    if not IN_PROGRESS_DIR.is_dir():
        return
    QUEUE_DIR.mkdir(parents=True, exist_ok=True)
    for p in sorted(IN_PROGRESS_DIR.glob("*.json")):
        dest = QUEUE_DIR / p.name
        if not dest.exists():
            os.replace(p, dest)
        else:
            p.unlink(missing_ok=True)


def verdict_mode_key(job: dict[str, Any]) -> str:
    mode = str(job.get("mode", "fast"))
    if mode == "build-bin":
        kind = str(job.get("bin_kind", "bin"))
        name = str(job.get("bin_name", ""))
        feats = str(job.get("features", "")).strip()
        suffix = f"+{feats.replace(',', '+')}" if feats else ""
        return f"build-{kind}-{name}{suffix}"
    return mode


def changed_paths(sha: str, tip: str) -> list[str]:
    """The files the change `sha` makes, from where its history meets `tip`."""
    base = _git_bare("merge-base", tip, sha).stdout.strip()
    if not base:
        return []
    res = _git_bare("diff", "--name-only", base, sha)
    return [p for p in res.stdout.splitlines() if p] if res.returncode == 0 else []


def touches_formal(paths: list[str]) -> bool:
    return any(p.startswith(FORMAL_PATHS) for p in paths)


def _prewarm_record_path(sha: str, tip: str) -> Path:
    return PREWARM_DIR / f"{sha}-{tip[:12]}.json"


def prewarm_candidates(tip: str) -> list[dict[str, Any]]:
    """Queued changes not yet pre-warmed on `tip`, in the order the runner will take them: not
    held, and not in the job the runner holds now (its gate runs the formal step itself)."""
    active: set[str] = set()
    if IN_PROGRESS_DIR.is_dir():
        for p in IN_PROGRESS_DIR.glob("*.json"):
            try:
                active.add(str(json.loads(p.read_text(encoding="utf-8")).get("sha", "")))
            except (OSError, json.JSONDecodeError):
                continue
    rows: list[tuple[tuple[int, int, str, str], dict[str, Any]]] = []
    for path, data in _read_queue():
        # Direct releases run their own formal lane on the submitted tree. Starting
        # it here can strand that lane behind a low-priority holder of the Lake lock.
        if data.get("mode") not in (LAND_MODE, *PER_COMMIT_MODES):
            continue
        sha = str(data.get("sha", ""))
        if not sha or sha in active or held_by(data) is not None:
            continue
        if _prewarm_record_path(sha, tip).is_file():
            continue
        order = (int(data.get("priority", 1)), 1, str(data.get("submitted_utc", "")), path.name)
        rows.append((order, data))
    rows.sort(key=lambda row: row[0])
    return [data for _, data in rows]


def _ci_checks_report(log_path: Path) -> dict[str, Any]:
    """The extraction's receipt hit and the formal timings from `xtask ci-checks`' JSON report."""
    try:
        raw = log_path.read_text(encoding="utf-8", errors="replace")
        report = json.loads(raw[raw.index("{\n"):])
    except (OSError, ValueError):
        return {}
    return {
        "extraction_receipt_hit": (report.get("exact_model") or {}).get("receipt_hit"),
        "timings_ms": report.get("timings_ms"),
    }


def prewarm_one(job: dict[str, Any], tip: str) -> dict[str, Any]:
    """Run the formal step of the tree the gate of `job` will check, if the change alters the
    extraction's inputs or the extracted model; record what was done under (change, tip)."""
    sha = str(job["sha"])
    t0 = monotonic_ms()
    record: dict[str, Any] = {"sha": sha, "tip": tip, "mode": job.get("mode"), "started_utc": utc_now()}
    record_path = _prewarm_record_path(sha, tip)
    PREWARM_DIR.mkdir(parents=True, exist_ok=True)
    if not touches_formal(changed_paths(sha, tip)):
        record.update(prewarmed=False, reason="leaves the extraction's inputs and the extracted model as the tip has them")
        atomic_write_json(record_path, record)
        return record
    replay = replay_onto_tip(sha, tip, PREWARM_WT, keep_ref=False)
    why = "" if replay.get("ok") else "does not replay onto the tip"
    tree = str(replay.get("candidate", ""))
    if why:
        record.update(prewarmed=False, reason=why)
        atomic_write_json(record_path, record)
        return record
    ensure_ssd_work_and_ram_lake(PREWARM_WT)
    repair_torn_units([PREWARM_TARGET])
    lake_build = select_lake_build_dir(PREWARM_WT, FAST_LAKE_BUILDS)
    path_env = build_tool_path()
    _, rustflags = base_rustflags(PREWARM_WT, path_env)
    tmp_dir = SHM_ROOT / f"prewarm-{sha[:12]}-{os.getpid()}"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    cpus = os.cpu_count() or 4
    env = base_env(
        PREWARM_WT,
        PREWARM_TARGET,
        tmp_dir,
        rustflags,
        incremental=False,
        build_jobs=max(2, cpus // 3),
        lean_threads=max(2, cpus // 3),
    )
    log_path = LOGS_ROOT / "prewarm" / f"{sha[:12]}-{tip[:12]}.log"
    try:
        step = run_step(
            ["nice", "-n", str(PREWARM_NICE), "cargo", "run", "--release", "--locked", "--offline", "-p", "xtask", "--", "ci-checks"],
            cwd=PREWARM_WT / "rust",
            env=env,
            log_path=log_path,
        )
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
    record.update(
        prewarmed=step["exit_code"] == 0,
        tree=tree,
        exit_code=step["exit_code"],
        elapsed_ms=monotonic_ms() - t0,
        lake_build=lake_build,
        log=str(log_path),
        finished_utc=utc_now(),
        **_ci_checks_report(log_path),
    )
    atomic_write_json(record_path, record)
    return record


def prewarm_main() -> int:
    """Pre-warm every queued change in queue order, one at a time, until none is left; exit at
    once if another pre-warm runs. The queue is read again after each, since the tip and the
    queue move while one runs."""
    PREWARM_DIR.mkdir(parents=True, exist_ok=True)
    while True:
        lock_file = PREWARM_LOCK.open("a", encoding="utf-8")
        try:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            lock_file.close()
            return 0
        try:
            while True:
                tip = integration_tip()
                pending = prewarm_candidates(tip) if tip else []
                if not pending:
                    break
                record = prewarm_one(pending[0], tip)
                print(json.dumps({"prewarm": {k: record.get(k) for k in ("sha", "tip", "prewarmed", "reason", "exit_code", "elapsed_ms", "extraction_receipt_hit")}}, sort_keys=True), flush=True)
        finally:
            lock_file.close()
        # A job queued after the last read, whose own spawn found this pre-warm holding the lock.
        tip = integration_tip()
        if not (tip and prewarm_candidates(tip)):
            return 0


def spawn_prewarm() -> None:
    """Start the pre-warm in the background, detached; it exits at once if one already runs."""
    if os.environ.get("SEMARB_CI_PREWARM", "1") == "0" or not REPO_BARE.is_dir():
        return
    log = LOGS_ROOT / "prewarm" / "prewarm.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("a", encoding="utf-8") as out:
        subprocess.Popen(
            [sys.executable, str(Path(__file__).resolve()), "prewarm"],
            stdin=subprocess.DEVNULL,
            stdout=out,
            stderr=subprocess.STDOUT,
            start_new_session=True,
            cwd=str(CI_ROOT),
        )


def daemon_loop(idle_exit_s: int) -> int:
    CI_ROOT.mkdir(parents=True, exist_ok=True)
    IN_PROGRESS_DIR.mkdir(parents=True, exist_ok=True)
    lock_file = RUNNER_LOCK.open("w", encoding="utf-8")
    try:
        fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return 0
    RUNNER_PID.write_text(f"{os.getpid()}\n", encoding="utf-8")
    requeue_orphaned_in_progress()
    idle_since = time.monotonic()
    try:
        while True:
            if hashlib.sha256(RUNNER_FILE.read_bytes()).hexdigest() != RUNNER_ID:
                ACTIVE_JOB.unlink(missing_ok=True)
                RUNNER_PID.unlink(missing_ok=True)
                lock_file.close()
                os.execv(sys.executable, [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]])

            picked = pick_next_job()
            if picked is None:
                ACTIVE_JOB.unlink(missing_ok=True)
                if idle_exit_s > 0 and (time.monotonic() - idle_since) >= idle_exit_s:
                    return 0
                time.sleep(0.25)
                continue

            idle_since = time.monotonic()
            job_path, job = picked
            sha = str(job["sha"])
            mode_key = verdict_mode_key(job)
            force = bool(job.get("force", False))
            verdict_path = VERDICTS_DIR / mode_key / f"{sha}.json"

            # Collect and deduplicate any duplicate queued requests for the exact same (sha, mode_key)
            dup_paths = [job_path]
            for other in sorted(QUEUE_DIR.glob("*.json")):
                if other == job_path:
                    continue
                try:
                    odata = json.loads(other.read_text(encoding="utf-8"))
                except (OSError, json.JSONDecodeError):
                    continue
                if odata.get("sha") == sha and verdict_mode_key(odata) == mode_key:
                    force = force or bool(odata.get("force", False))
                    job["force"] = force
                    if odata.get("all_lanes"):
                        job["all_lanes"] = True
                    if odata.get("merge"):
                        job["merge"] = True
                    dup_paths.append(other)

            if mode_key not in (LAND_MODE, "release-gate") and verdict_path.is_file() and not force:
                for p in dup_paths:
                    p.unlink(missing_ok=True)
                continue

            # Crash-safe transition: move primary job to in_progress/ until verdict is written
            batch = land_batch_from(job_path, job) if mode_key == LAND_MODE else [(job_path, job)]
            in_prog_path = IN_PROGRESS_DIR / job_path.name
            os.replace(job_path, in_prog_path)
            for p in dup_paths[1:]:
                p.unlink(missing_ok=True)
            batch_in_progress = []
            for path, _ in batch[1:]:
                moved = IN_PROGRESS_DIR / path.name
                os.replace(path, moved)
                batch_in_progress.append(moved)

            atomic_write_json(
                ACTIVE_JOB,
                {"sha": sha, "mode": mode_key, "started_utc": utc_now(), "pid": os.getpid(),
                 "runner_sha256": RUNNER_ID, "published_ns": job.get("published_ns")},
            )
            # What waits behind this job gets its formal step done meanwhile.
            spawn_prewarm()
            if mode_key == LAND_MODE:
                run_land_batch([data for _, data in batch])
            else:
                try:
                    if mode_key in PER_COMMIT_MODES:
                        run_per_commit_job(job)
                    elif mode_key == PREGATE_MODE:
                        run_pregate_job(job)
                    else:
                        run_ci_job(job)
                except ReleaseWaiting as waiting:
                    os.replace(in_prog_path, job_path)
                    ACTIVE_JOB.unlink(missing_ok=True)
                    print(json.dumps({"requeued": sha, "yielded_to": str(waiting)}), flush=True)
                    continue
            in_prog_path.unlink(missing_ok=True)
            for moved in batch_in_progress:
                moved.unlink(missing_ok=True)
            ACTIVE_JOB.unlink(missing_ok=True)
    finally:
        ACTIVE_JOB.unlink(missing_ok=True)
        RUNNER_PID.unlink(missing_ok=True)
        lock_file.close()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SemArb gate-1 serialized CI runner")
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("install-runner", help="Verify and activate CI independently").add_argument("source")
    p_daemon = sub.add_parser("daemon", help="Run the serialized CI queue worker")
    p_daemon.add_argument("--idle-exit", type=int, default=0, help="Exit after N idle seconds (0 = stay resident)")

    p_enqueue = sub.add_parser("enqueue", help="Enqueue a commit SHA and print status JSON")
    p_enqueue.add_argument("sha")
    p_enqueue.add_argument("--mode", choices=("fast", "release", "release-gate", "build-bin", LAND_MODE, PREGATE_MODE), default="fast")
    p_enqueue.add_argument("--bin-name", default="")
    p_enqueue.add_argument("--bin-kind", choices=("bin", "example"), default="bin")
    p_enqueue.add_argument("--package", default="")
    p_enqueue.add_argument("--features", default="")
    p_enqueue.add_argument("--priority", type=int, default=1)
    p_enqueue.add_argument("--force", action="store_true")
    p_enqueue.add_argument(
        "--all-lanes",
        action="store_true",
        help="Run every lane to its end even after one lane has made the verdict red",
    )
    p_enqueue.add_argument(
        "--merge",
        action="store_true",
        help="With --mode release-gate: on PASS, fast-forward integration/one-state to this commit",
    )
    p_enqueue.add_argument("--ref", default="")
    p_enqueue.add_argument("--by", default="")
    p_enqueue.add_argument(
        "--next",
        action="store_true",
        help="With --mode land: the release lane. Gate this change alone, ahead of every queued job",
    )

    p_status = sub.add_parser("status", help="Inspect verdict/queue state for a SHA")
    p_status.add_argument("sha")
    p_status.add_argument("--mode", default="fast")

    p_hold = sub.add_parser("hold", help="Stop the land jobs of a commit (7+ hex) or a branch")
    p_hold.add_argument("key")
    p_hold.add_argument("--by", default="")
    p_hold.add_argument("--reason", default="")
    p_unhold = sub.add_parser("unhold", help="Release a hold")
    p_unhold.add_argument("key")
    sub.add_parser("queue", help="The queue in the order the runner takes it, with holds")
    sub.add_parser("prewarm", help="Run the formal step of queued changes ahead of their gates")

    p_run = sub.add_parser("run-now", help="Run one SHA directly under the runner lock")
    p_run.add_argument("sha")
    p_run.add_argument("--mode", choices=("fast", "release", "release-gate"), default="fast")

    args = parser.parse_args(argv)
    if args.cmd == "install-runner":
        install_runner(args.source)
        return 0
    if args.cmd == "daemon":
        return daemon_loop(args.idle_exit)
    if args.cmd == "prewarm":
        return prewarm_main()

    if args.cmd == "run-now":
        CI_ROOT.mkdir(parents=True, exist_ok=True)
        with RUNNER_LOCK.open("w", encoding="utf-8") as lf:
            fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
            verdict = run_ci_job({"sha": args.sha, "mode": args.mode})
            print(json.dumps(verdict, indent=2, sort_keys=True))
            return int(verdict["exit_code"])

    if args.cmd == "enqueue":
        job_payload = {
            "sha": args.sha,
            "mode": args.mode,
            "bin_name": args.bin_name,
            "bin_kind": args.bin_kind,
            "package": args.package,
            "features": args.features,
            "priority": args.priority,
            "force": args.force,
            "all_lanes": args.all_lanes,
            "merge": bool(args.merge and args.mode == "release-gate"),
            "next": bool(args.next and args.mode == LAND_MODE),
            "ref": args.ref,
            "submitted_by": args.by,
            "submitted_utc": utc_now(),
        }
        queued = enqueue_job(job_payload)
        print(json.dumps(queued))
        if queued.get("state") == "queued":
            spawn_prewarm()
        return 0

    if args.cmd == "hold":
        print(json.dumps({"held": set_hold(args.key, args.by, args.reason)}))
        return 0
    if args.cmd == "unhold":
        print(json.dumps({"released": clear_hold(args.key), "key": args.key}))
        return 0
    if args.cmd == "queue":
        rows = []
        for path, data in _read_queue():
            hold = held_by(data)
            rows.append(
                {
                    "order": (*queue_rank(data), str(data.get("submitted_utc", "")), path.name),
                    "sha": str(data.get("sha", "")),
                    "mode": verdict_mode_key(data),
                    "branch": branch_of(data),
                    "next": is_next_land(data),
                    "submitted_utc": data.get("submitted_utc", ""),
                    "held": hold,
                }
            )
        rows.sort(key=lambda r: r["order"])
        active = json.loads(ACTIVE_JOB.read_text(encoding="utf-8")) if ACTIVE_JOB.is_file() else None
        print(json.dumps({"active": active, "queue": [{k: v for k, v in r.items() if k != "order"} for r in rows], "holds": holds()}))
        return 0

    if args.cmd == "status":
        verdict_path = VERDICTS_DIR / args.mode / f"{args.sha}.json"
        if verdict_path.is_file():
            verdict = json.loads(verdict_path.read_text(encoding="utf-8"))
            print(json.dumps({"state": "done", "verdict": verdict}))
            return 0
        if ACTIVE_JOB.is_file():
            active = json.loads(ACTIVE_JOB.read_text(encoding="utf-8"))
            if active.get("sha") == args.sha and active.get("mode") == args.mode:
                print(json.dumps({"state": "running", "active": active}))
                return 0
        queued = 0
        found = False
        if QUEUE_DIR.is_dir():
            for p in QUEUE_DIR.glob("*.json"):
                queued += 1
                try:
                    d = json.loads(p.read_text(encoding="utf-8"))
                    if d.get("sha") == args.sha and verdict_mode_key(d) == args.mode:
                        found = True
                except (OSError, json.JSONDecodeError):
                    pass
        if not found:
            record_path = dropped_record_path(args.mode, args.sha)
            if record_path.is_file():
                record = json.loads(record_path.read_text(encoding="utf-8"))
                print(json.dumps({"state": "dropped", "record": record}))
                return 0
        print(json.dumps({"state": "queued" if found else "unknown", "queue_depth": queued}))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
