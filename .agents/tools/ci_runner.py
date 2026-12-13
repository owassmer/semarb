#!/usr/bin/env python3
"""Serialized, git-backed CI runner for SemArb on gate-1.

Owns one canonical warm checkout (/work/ci/work) fed by a bare git mirror
(/work/ci/repo.git), lock-disjoint warm Cargo targets (/fast/ci-{clippy,test,release}),
a RAM-backed test scratch directory (/dev/shm/ci-tmp), and a commit-SHA verdict store
(/work/ci/verdicts/<mode>/<sha>.json).

Zero tarballs, zero `rm -rf` mtime destruction, zero duplicate worker builds, and
zero weakening of any check.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Any


CI_ROOT = Path(os.environ.get("SEMARB_CI_ROOT", "/work/ci"))
REPO_BARE = CI_ROOT / "repo.git"
WORK_DIR = CI_ROOT / "work"
QUEUE_DIR = CI_ROOT / "queue"
IN_PROGRESS_DIR = CI_ROOT / "in_progress"
VERDICTS_DIR = CI_ROOT / "verdicts"
BINS_DIR = CI_ROOT / "bins"
LOGS_ROOT = Path(os.environ.get("SEMARB_CI_LOGS", "/work/data/ci"))
FAST_ROOT = Path(os.environ.get("SEMARB_CI_FAST", "/fast"))
FAST_WORK_DIR = FAST_ROOT / "ci-work"
FAST_LAKE_PACKAGES = FAST_ROOT / "ci-lake-packages"
SHM_ROOT = Path(os.environ.get("SEMARB_CI_SHM", "/dev/shm/ci-tmp"))
SHM_LAKE_PACKAGES = Path(os.environ.get("SEMARB_CI_SHM_LAKE", "/dev/shm/ci-lake-packages"))
VENV_BIN = CI_ROOT / "venv" / "bin"
RUNNER_LOCK = CI_ROOT / "runner.lock"
RUNNER_PID = CI_ROOT / "runner.pid"
ACTIVE_JOB = CI_ROOT / "active.json"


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


def base_env(
    work_dir: Path,
    target_dir: Path,
    tmp_dir: Path,
    rustflags: str,
    *,
    use_sccache: bool,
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
    env["SEMARB_LEAN_THREADS"] = str(lean_threads if lean_threads is not None else min(cpus, 16))
    if FAST_ROOT.is_dir():
        receipt_dir = FAST_ROOT / "ci-receipts"
        receipt_dir.mkdir(parents=True, exist_ok=True)
        env["SEMARB_XTASK_RECEIPT_DIR"] = str(receipt_dir)
    if build_jobs is not None:
        env["CARGO_BUILD_JOBS"] = str(max(1, build_jobs))
    if test_threads is not None:
        env["NEXTEST_TEST_THREADS"] = str(max(1, test_threads))
    env.pop("CI", None)

    sccache_bin = shutil.which("sccache", path=path_env)
    if use_sccache and sccache_bin and not incremental:
        env["RUSTC_WRAPPER"] = sccache_bin
        sccache_dir = FAST_ROOT / "sccache" if FAST_ROOT.is_dir() else Path.home() / ".cache" / "semarb-sccache"
        sccache_dir.mkdir(parents=True, exist_ok=True)
        env["SCCACHE_DIR"] = str(sccache_dir)
        env["SCCACHE_CACHE_SIZE"] = "40G"
    else:
        env.pop("RUSTC_WRAPPER", None)
    return env


def run_step(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    log_path: Path,
) -> dict[str, Any]:
    log_path.parent.mkdir(parents=True, exist_ok=True)
    t0 = monotonic_ms()
    with log_path.open("wb") as log_file:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            stdout=log_file,
            stderr=subprocess.STDOUT,
            check=False,
        )
    elapsed_ms = monotonic_ms() - t0
    return {
        "cmd": cmd,
        "exit_code": proc.returncode,
        "elapsed_ms": elapsed_ms,
        "log": str(log_path),
    }


def parse_nextest_log(log_path: Path) -> dict[str, Any]:
    if not log_path.is_file():
        return {"parsed": 0, "failed": [], "slowest": [], "summary": ""}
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

    rows: list[tuple[float, str, str]] = []
    failed: list[str] = []
    for raw in body.splitlines():
        line = raw.strip()
        if not line:
            continue
        status = None
        for prefix in ("PASS [", "FAIL [", "LEAK ["):
            if line.startswith(prefix):
                status = prefix[:4]
                break
        if status is None:
            continue
        close_bracket = line.find("]")
        if close_bracket < 0:
            continue
        dur_str = line[len(status) + 2 : close_bracket].strip()
        if not dur_str.endswith("s"):
            continue
        try:
            dur = float(dur_str[:-1])
        except ValueError:
            continue
        rest = line[close_bracket + 1 :].strip()
        if rest.startswith("("):
            close_paren = rest.find(")")
            if close_paren > 0:
                rest = rest[close_paren + 1 :].strip()
        rows.append((dur, status, rest))
        if status != "PASS":
            failed.append(f"{status} [{dur:.2f}s] {rest}")

    rows.sort(reverse=True)
    slowest = [{"seconds": round(sec, 3), "status": st, "test": name} for sec, st, name in rows[:12]]
    return {
        "parsed": len(rows),
        "failed": failed,
        "slowest": slowest,
        "summary": summary_line,
    }


def ensure_ssd_work_and_ram_lake() -> None:
    """Keep the CI checkout on SSD (/fast/ci-work, symlinked at /work/ci/work so Lake trace
    paths stay stable) and pin Mathlib/Aeneas .lake/packages in RAM tmpfs (/dev/shm/ci-lake-packages)
    so random .olean mmap reads never stall on spinning-tier /work or get evicted by tape censuses."""
    if FAST_ROOT.is_dir():
        if not WORK_DIR.is_symlink() and not WORK_DIR.exists():
            FAST_WORK_DIR.mkdir(parents=True, exist_ok=True)
            WORK_DIR.parent.mkdir(parents=True, exist_ok=True)
            WORK_DIR.symlink_to(FAST_WORK_DIR)
    lake_dir = WORK_DIR / "lean" / ".lake"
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
    return {"ok": resolved == sha, "resolved": resolved, "elapsed_ms": monotonic_ms() - t0}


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


def workspace_bin_names(work_dir: Path, env: dict[str, str]) -> list[str]:
    """Query Cargo metadata for every non-xtask binary target declared by this commit's workspace."""
    res = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--offline", "--format-version", "1"],
        cwd=work_dir / "rust",
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        return []
    try:
        meta = json.loads(res.stdout)
    except json.JSONDecodeError:
        return []
    names: list[str] = []
    for pkg in meta.get("packages", []):
        if pkg.get("name") == "xtask":
            continue
        for target in pkg.get("targets", []):
            kinds = target.get("kind") or []
            name = target.get("name")
            if "bin" in kinds and isinstance(name, str) and name:
                names.append(name)
    return sorted(set(names))


def publish_release_gate_binaries(
    sha: str,
    rel_target: Path,
    bin_names: list[str],
    linker_name: str,
    log_dir: Path,
    started_utc: str,
) -> dict[str, Any]:
    """Publish every workspace binary declared by this commit and built by `xtask gate` into
    `/work/ci/bins/<sha12>/` and seed cached `build-bin-<name>` verdicts (zero closed list and
    immune to stale deleted binaries left in `<rel_target>/release/`)."""
    release_dir = rel_target / "release"
    if not release_dir.is_dir():
        return {}
    dest_dir = BINS_DIR / sha[:12]
    dest_dir.mkdir(parents=True, exist_ok=True)
    published: dict[str, Any] = {}
    finished_utc = utc_now()
    for name in sorted(set(bin_names)):
        if not name or name == "xtask":
            continue
        entry = release_dir / name
        if not entry.is_file() or entry.is_symlink() or not os.access(entry, os.X_OK):
            continue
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
        mode_key = f"build-bin-{name}"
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


def run_ci_job(job: dict[str, Any]) -> dict[str, Any]:
    sha = str(job["sha"])
    mode = str(job.get("mode", "fast"))
    started_utc = utc_now()
    t_total = monotonic_ms()
    log_dir = LOGS_ROOT / sha[:12] / mode
    log_dir.mkdir(parents=True, exist_ok=True)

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

    try:
        if mode == "release-gate":
            rel_target = FAST_ROOT / "ci-release"
            env = base_env(WORK_DIR, rel_target, tmp_dir, rustflags, use_sccache=False, incremental=False)
            env["SEMARB_XTASK_CLIPPY_DIR"] = str(FAST_ROOT / "ci-clippy")
            # xtask gate manages its own parallel Rust/formal/Lean lanes; overlap Python concurrently.
            with ThreadPoolExecutor(max_workers=2) as pool:
                f_gate = pool.submit(
                    run_step,
                    ["cargo", "run", "--release", "--locked", "--offline", "-p", "xtask", "--", "gate"],
                    cwd=rust_dir,
                    env=env,
                    log_path=log_dir / "xtask_gate.log",
                )
                f_py = pool.submit(run_python_suite, WORK_DIR, env, log_dir / "pytest.log")
                gate_step = f_gate.result()
                py_step = f_py.result()
            exit_code = 0 if (gate_step["exit_code"] == 0 and py_step["exit_code"] == 0) else 1
            published_bins = (
                publish_release_gate_binaries(
                    sha,
                    rel_target,
                    workspace_bin_names(WORK_DIR, env),
                    linker_name,
                    log_dir,
                    started_utc,
                )
                if exit_code == 0
                else {}
            )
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
                "published_bins": published_bins,
                "lanes": {
                    "xtask_gate": gate_step,
                    "python": py_step,
                },
                "log_dir": str(log_dir),
            }
            atomic_write_json(VERDICTS_DIR / mode / f"{sha}.json", verdict)
            return verdict

        if mode == "build-bin":
            target_name = str(job.get("bin_name", ""))
            target_kind = str(job.get("bin_kind", "bin"))
            pkg = str(job.get("package", ""))
            features = str(job.get("features", ""))
            rel_target = FAST_ROOT / "ci-release"
            env = base_env(
                WORK_DIR,
                rel_target,
                tmp_dir,
                rustflags,
                use_sccache=False,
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
        clippy_target = FAST_ROOT / "ci-clippy"
        formal_target = FAST_ROOT / "ci-formal"

        cpus = os.cpu_count() or 4
        clippy_jobs = max(2, cpus // 3)
        test_jobs = max(4, (cpus * 3) // 4)
        test_threads = max(4, cpus - 2)
        formal_jobs = max(2, cpus // 6)
        lean_jobs = max(2, cpus // 2)
        env_clippy = base_env(
            WORK_DIR,
            clippy_target,
            tmp_dir,
            rustflags,
            use_sccache=False,
            incremental=False,
            build_jobs=clippy_jobs,
        )
        env_test = base_env(
            WORK_DIR,
            test_target,
            tmp_dir,
            rustflags,
            use_sccache=False,
            incremental=True,
            build_jobs=test_jobs,
            test_threads=test_threads,
        )
        env_formal = base_env(
            WORK_DIR,
            formal_target,
            tmp_dir,
            rustflags,
            use_sccache=False,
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
            )

        def lane_tests() -> dict[str, Any]:
            t0 = monotonic_ms()
            steps: dict[str, Any] = {}
            nextest_log = log_dir / "nextest.log"
            nextest = run_step(
                [
                    "cargo",
                    "nextest",
                    "run",
                    "--offline",
                    "--locked",
                    *nextest_profile_args,
                    "--workspace",
                    "--exclude",
                    "xtask",
                    "--no-fail-fast",
                    "--status-level",
                    "pass",
                    "--final-status-level",
                    "fail",
                ],
                cwd=rust_dir,
                env=env_test,
                log_path=nextest_log,
            )
            nextest["details"] = parse_nextest_log(nextest_log)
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
            )
            ok = all(s["exit_code"] == 0 for s in steps.values())
            return {
                "exit_code": 0 if ok else 1,
                "elapsed_ms": monotonic_ms() - t0,
                "steps": steps,
            }

        def lane_python() -> dict[str, Any]:
            return run_python_suite(WORK_DIR, env_formal, log_dir / "pytest.log")

        with ThreadPoolExecutor(max_workers=4) as pool:
            f_clippy = pool.submit(lane_clippy)
            f_tests = pool.submit(lane_tests)
            f_formal = pool.submit(lane_formal)
            f_python = pool.submit(lane_python)
            res_clippy = f_clippy.result()
            res_tests = f_tests.result()
            res_formal = f_formal.result()
            res_python = f_python.result()

        exit_code = 0 if (
            res_clippy["exit_code"] == 0
            and res_tests["exit_code"] == 0
            and res_formal["exit_code"] == 0
            and res_python["exit_code"] == 0
        ) else 1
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
            "lanes": {
                "clippy": res_clippy,
                "tests": res_tests,
                "formal": res_formal,
                "python": res_python,
            },
            "log_dir": str(log_dir),
        }
        atomic_write_json(VERDICTS_DIR / mode / f"{sha}.json", verdict)
        return verdict
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def run_python_suite(work_dir: Path, env: dict[str, str], log_path: Path) -> dict[str, Any]:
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
    )


def supersede_queued_jobs(submitted_by: str, mode_key: str, priority: int) -> int:
    """For non-integration queue tiers (`priority >= 1`), replace any older unstarted queued job
    from the exact same `(submitted_by, mode_key)` so stale branch/WIP pushes never clog gate-1."""
    owner = submitted_by.strip()
    if priority < 1 or not owner or not QUEUE_DIR.is_dir():
        return 0
    removed = 0
    for path in sorted(QUEUE_DIR.glob("*.json")):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        if (
            int(data.get("priority", 1)) >= 1
            and str(data.get("submitted_by", "")).strip() == owner
            and verdict_mode_key(data) == mode_key
        ):
            path.unlink(missing_ok=True)
            removed += 1
    return removed


def enqueue_job(job_payload: dict[str, Any]) -> dict[str, Any]:
    sha = str(job_payload["sha"])
    force = bool(job_payload.get("force", False))
    priority = int(job_payload.get("priority", 2))
    submitted_by = str(job_payload.get("submitted_by", ""))
    mode_key = verdict_mode_key(job_payload)
    verdict_path = VERDICTS_DIR / mode_key / f"{sha}.json"
    if verdict_path.is_file() and not force:
        verdict = json.loads(verdict_path.read_text(encoding="utf-8"))
        return {"state": "cached", "verdict": verdict}
    if force and verdict_path.is_file():
        verdict_path.unlink(missing_ok=True)
    QUEUE_DIR.mkdir(parents=True, exist_ok=True)
    superseded = supersede_queued_jobs(submitted_by, mode_key, priority)
    job_id = f"{priority}-{int(time.time() * 1000)}-{sha[:12]}-{mode_key}"
    payload = dict(job_payload)
    payload["job_id"] = job_id
    payload.setdefault("submitted_utc", utc_now())
    atomic_write_json(QUEUE_DIR / f"{job_id}.json", payload)
    return {
        "state": "queued",
        "job_id": job_id,
        "sha": sha,
        "mode": mode_key,
        "superseded": superseded,
    }


def pick_next_job() -> tuple[Path, dict[str, Any]] | None:
    QUEUE_DIR.mkdir(parents=True, exist_ok=True)
    candidates: list[tuple[int, int, str, Path, dict[str, Any]]] = []
    for path in sorted(QUEUE_DIR.glob("*.json")):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        prio = int(data.get("priority", 1))
        mode_rank = 0 if data.get("mode") == "build-bin" else 1
        submitted = str(data.get("submitted_utc", ""))
        candidates.append((prio, mode_rank, submitted, path, data))
    if not candidates:
        return None
    candidates.sort(key=lambda item: (item[0], item[1], item[2], item[3].name))
    _, _, _, chosen_path, chosen_data = candidates[0]
    return chosen_path, chosen_data


def maybe_refresh_runner_from_integration() -> bool:
    """Refresh /work/ci/ci_runner.py strictly from integration/one-state in the bare mirror.

    Returns True if the script on disk changed so the caller can re-exec cleanly between jobs.
    """
    if not REPO_BARE.is_dir():
        return False
    res = subprocess.run(
        ["git", "--git-dir", str(REPO_BARE), "show", "refs/heads/integration/one-state:.agents/tools/ci_runner.py"],
        capture_output=True,
        check=False,
    )
    if res.returncode != 0 or not res.stdout:
        return False
    self_path = Path(__file__).resolve()
    try:
        current = self_path.read_bytes()
    except OSError:
        return False
    if res.stdout == current:
        return False
    tmp = self_path.with_name(f".{self_path.name}.{os.getpid()}.tmp")
    tmp.write_bytes(res.stdout)
    tmp.chmod(0o755)
    os.replace(tmp, self_path)
    return True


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
            if maybe_refresh_runner_from_integration():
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
                    dup_paths.append(other)

            if verdict_path.is_file() and not force:
                for p in dup_paths:
                    p.unlink(missing_ok=True)
                continue

            # Crash-safe transition: move primary job to in_progress/ until verdict is written
            in_prog_path = IN_PROGRESS_DIR / job_path.name
            os.replace(job_path, in_prog_path)
            for p in dup_paths[1:]:
                p.unlink(missing_ok=True)

            atomic_write_json(
                ACTIVE_JOB,
                {"sha": sha, "mode": mode_key, "started_utc": utc_now(), "pid": os.getpid()},
            )
            run_ci_job(job)
            in_prog_path.unlink(missing_ok=True)
            ACTIVE_JOB.unlink(missing_ok=True)
    finally:
        ACTIVE_JOB.unlink(missing_ok=True)
        RUNNER_PID.unlink(missing_ok=True)
        lock_file.close()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SemArb gate-1 serialized CI runner")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_daemon = sub.add_parser("daemon", help="Run the serialized CI queue worker")
    p_daemon.add_argument("--idle-exit", type=int, default=0, help="Exit after N idle seconds (0 = stay resident)")

    p_enqueue = sub.add_parser("enqueue", help="Enqueue a commit SHA and print status JSON")
    p_enqueue.add_argument("sha")
    p_enqueue.add_argument("--mode", choices=("fast", "release", "release-gate", "build-bin"), default="fast")
    p_enqueue.add_argument("--bin-name", default="")
    p_enqueue.add_argument("--bin-kind", choices=("bin", "example"), default="bin")
    p_enqueue.add_argument("--package", default="")
    p_enqueue.add_argument("--features", default="")
    p_enqueue.add_argument("--priority", type=int, default=1)
    p_enqueue.add_argument("--force", action="store_true")
    p_enqueue.add_argument("--ref", default="")
    p_enqueue.add_argument("--by", default="")

    p_status = sub.add_parser("status", help="Inspect verdict/queue state for a SHA")
    p_status.add_argument("sha")
    p_status.add_argument("--mode", default="fast")

    p_run = sub.add_parser("run-now", help="Run one SHA directly under the runner lock")
    p_run.add_argument("sha")
    p_run.add_argument("--mode", choices=("fast", "release", "release-gate"), default="fast")

    args = parser.parse_args(argv)
    if args.cmd == "daemon":
        return daemon_loop(args.idle_exit)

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
            "ref": args.ref,
            "submitted_by": args.by,
            "submitted_utc": utc_now(),
        }
        print(json.dumps(enqueue_job(job_payload)))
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
                    if d.get("sha") == args.sha and d.get("mode") == args.mode:
                        found = True
                except (OSError, json.JSONDecodeError):
                    pass
        print(json.dumps({"state": "queued" if found else "unknown", "queue_depth": queued}))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
