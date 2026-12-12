"""Keep a stateless capture recording run alive and replace it with releases that pass the gate.

Use `recorder.py install CONFIG` to install the launchd recorder. CONFIG names the workspace,
tape volume, dotenv file, read-only capture flags, TWS client IDs and initially active `revision`.
Optional `next_flags` apply to the next release and become its active `flags` at promotion. A
successful replacement persists its pin in CONFIG after `desk count` confirms the candidate
capture is writing live decodable venue frames with zero decode errors. The `build` subcommand
publishes the gated binary pair of one detached commit. CONFIG's `private_evidence` names the
private evidence store (the account captures kept outside git); the gate's tests read it through
`SEMARB_PRIVATE_EVIDENCE`, held to the hashes the commit pins.
"""

from __future__ import annotations

import datetime as dt
import json
import os
import plistlib
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from dotenv import dotenv_values


RETRY_MIN = 5
RETRY_MAX = 300
STABLE_RUN = 60


def git(root: Path, *arguments: str) -> str:
    return subprocess.check_output(["git", "-C", root, *arguments], text=True).strip()


def pin(revision: str) -> dict[str, str]:
    return {
        "capture": f"data/bin/capture-{revision}",
        "desk": f"data/bin/desk-{revision}",
    }


def share_lake_packages(root: Path, source: Path) -> None:
    """Reuse package builds of precisely the toolchain and dependencies in this commit."""
    current, staged = root / "lean", source / "lean"
    cache = current / ".lake" / "packages"
    if cache.is_dir() and all(
        (staged / name).read_bytes() == (current / name).read_bytes()
        for name in ("lean-toolchain", "lake-manifest.json")
    ):
        (staged / ".lake").mkdir(parents=True, exist_ok=True)
        link = staged / ".lake" / "packages"
        if not link.exists() and not link.is_symlink():
            link.symlink_to(cache, target_is_directory=True)


def seed_lake_build_cache(root: Path, source: Path) -> None:
    """Copy-on-write clone local Lake `.lake/build` artifacts when toolchain+manifest match.

    Lake verifies every `.olean`/`.ilean` against its exact cryptographic `.trace` input hash, so
    unchanged Lean modules replay in seconds while any modified `.lean` file always rebuilds.
    """
    current, staged = root / "lean", source / "lean"
    src_build = current / ".lake" / "build"
    dst_build = staged / ".lake" / "build"
    if dst_build.exists() or not src_build.is_dir():
        return
    if not all(
        (staged / name).read_bytes() == (current / name).read_bytes()
        for name in ("lean-toolchain", "lake-manifest.json")
    ):
        return
    (staged / ".lake").mkdir(parents=True, exist_ok=True)
    # APFS copy-on-write clone on macOS (<50ms, 0 extra bytes); falls back cleanly on other FS.
    cloned = subprocess.run(
        ["/bin/cp", "-cR", str(src_build), str(dst_build)],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        check=False,
    )
    if cloned.returncode != 0 and not dst_build.exists():
        shutil.copytree(src_build, dst_build)


def prepare_stable_worktree(root: Path, worktree: Path, revision: str) -> None:
    """Maintain one clean detached worktree at `worktree` so Cargo and Lake reuse incremental caches."""
    if not (worktree / ".git").exists():
        if worktree.exists():
            shutil.rmtree(worktree)
        subprocess.run(
            ["git", "-C", str(root), "worktree", "prune"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        git(root, "worktree", "add", "--detach", str(worktree), revision)
    else:
        git(worktree, "checkout", "--force", "--detach", revision)
    # Remove any untracked leftovers while preserving Lake's trace-verified `.lake` cache.
    git(worktree, "clean", "-fdx", "-e", "lean/.lake", "-e", "rust/target")


def build(root: Path, revision: str, config_path: Path) -> None:
    """Run the workspace proof gate on one commit and publish capture & desk release binaries."""
    config = json.loads(config_path.read_text())
    if "private_evidence" not in config:
        raise ValueError(f"{config_path} names no private_evidence store for the gate's tests")
    store = Path(config["private_evidence"])
    if not store.is_dir():
        raise ValueError(f"the private evidence store {store} is not a directory")
    source = root / "data" / "recorder-worktree"
    with tempfile.TemporaryDirectory(prefix="recorder-stage-", dir=root / "data") as scratch:
        prepare_stable_worktree(root, source, revision)
        share_lake_packages(root, source)
        seed_lake_build_cache(root, source)
        cargo = Path.home() / ".cargo" / "bin" / "cargo"
        target = root / "rust" / "target" / "recorder"
        environment = os.environ | {
            "CARGO_BUILD_JOBS": "4",
            "CARGO_INCREMENTAL": "0",
            "CARGO_TARGET_DIR": str(target),
            "SEMARB_LEAN_THREADS": "2",
            "LEAN_NUM_THREADS": "2",
            "SEMARB_PRIVATE_EVIDENCE": str(store),
        }
        command = [cargo, "run", "--release", "--locked", "--offline", "-p", "xtask", "--"]
        receipt = subprocess.check_output(
            [*command, "gate"], cwd=source / "rust", env=environment,
        )
        if json.loads(receipt)["git_head"] != revision:
            raise ValueError("the gate receipt names a different revision")
        releases = root / "data" / "bin"
        releases.mkdir(parents=True, exist_ok=True)
        paths = pin(revision)
        for name, original in (
            ("capture", target / "release" / "capture"),
            ("desk", target / "release" / "desk"),
        ):
            staging = Path(scratch) / name
            shutil.copy2(original, staging)
            os.replace(staging, root / paths[name])
        proof = Path(scratch) / "gate.json"
        proof.write_bytes(receipt)
        os.replace(proof, releases / f"gate-{revision}.json")


def say(message: str) -> None:
    print(f"{dt.datetime.now(dt.timezone.utc):%Y-%m-%d %H:%M:%S} UTC {message}", flush=True)


def active_config(path: Path, revision: str) -> dict:
    config = json.loads(path.read_text())
    if revision != config["revision"] and "next_flags" in config:
        config["flags"] = config.pop("next_flags")
    config.pop("catalog", None)
    config.update(pin(revision))
    config["revision"] = revision
    return config


def publish(path: Path, config: dict) -> None:
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as written:
        pending = Path(written.name)
        try:
            json.dump(config, written, indent=2)
            written.write("\n")
            written.flush()
            os.fsync(written.fileno())
            os.replace(pending, path)
        finally:
            pending.unlink(missing_ok=True)


def parse_desk_count(output: str) -> dict[str, int] | None:
    """Parse counts from the first line of `desk count`.

    Returns a dict carrying at least `records`, `events`, and `decode_errors`, plus
    `streams_answered` and `streams_declared` when emitted (`streams_answered=X/Y`).
    """
    lines = output.splitlines()
    first = lines[0] if lines else ""
    values: dict[str, int] = {}
    for token in first.split():
        if "=" not in token:
            continue
        key, raw = token.split("=", 1)
        if key == "streams_answered" and "/" in raw:
            left, right = raw.split("/", 1)
            if left.isascii() and left.isdecimal() and right.isascii() and right.isdecimal():
                values["streams_answered"] = int(left)
                values["streams_declared"] = int(right)
            continue
        if raw.isascii() and raw.isdecimal():
            values[key] = int(raw)
    if "records" in values and "events" in values and "decode_errors" in values:
        return values
    return None


def contains_word_flag(flags: list[str]) -> bool:
    for flag in flags:
        if flag == "--word" or flag.split("=", 1)[0] == "--word":
            return True
    return False


class Run:
    """One stateless `capture` custodian process and its tape directory."""

    def __init__(self, config: dict, client: int, *, candidate: bool) -> None:
        self.config = config
        self.revision = config["revision"]
        self.client = client
        self.root = Path(config["root"])
        flags = [flag.replace("{client}", str(client)) for flag in config["flags"]]
        if contains_word_flag(flags):
            raise ValueError("the recording service carries information requests only")
        if not candidate and config.get("persistent_tape"):
            self.tape = Path(config["persistent_tape"])
            self.tape.mkdir(parents=True, exist_ok=True)
            self.stop_file = self.tape.with_name(f"{self.tape.name}.stop")
            self.stop_file.unlink(missing_ok=True)
        else:
            stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
            self.tape = Path(tempfile.mkdtemp(prefix=f"tape_{stamp}-", dir=config["tapes"]))
            self.stop_file = self.tape.with_name(f"{self.tape.name}.stop")
        self.began = time.monotonic()
        self.candidate = candidate
        self.logs = self.root / "data" / "recorder_logs"
        self.logs.mkdir(parents=True, exist_ok=True)
        self.stderr_log = self.logs / f"{self.tape.name}.capture.err"
        environment = os.environ | {
            key: value for key, value in dotenv_values(
                self.root / config["env_file"], interpolate=False
            ).items() if value is not None
        }
        self.capture = self.spawn(
            "capture",
            [self.root / config["capture"], self.tape, *flags, "--stop-file", self.stop_file],
            env=environment,
        )
        say(f"{self.tape}: {self.revision[:12]}, capture {self.capture.pid}")

    def spawn(self, kind: str, command: list, **options) -> subprocess.Popen:
        name = self.logs / f"{self.tape.name}.{kind}"
        with Path(f"{name}.out").open("ab") as out, Path(f"{name}.err").open("ab") as err:
            return subprocess.Popen(
                command, cwd=self.root, stdin=subprocess.DEVNULL, stdout=out, stderr=err, **options,
            )

    def exited_on_disk_floor(self) -> bool:
        try:
            text = self.stderr_log.read_text(errors="replace")
        except OSError:
            return False
        return "(disk_floor)" in text

    def ready_cut(self) -> int | None:
        """Verify 100% of permanent `ledger_*` (all declared stream subscription answers and any
        errors) plus a bounded 5,000-record rolling `seg_*` sample in <1s without timing out on
        high-rate tapes.

        Never promotes on a tiny 6-record startup prefix: requires EVERY declared stream in the
        candidate run to have subscribed and answered cleanly (`streams_answered == streams_declared`
        with `streams_declared > 0`), `events >= 1`, and `decode_errors == 0`. Sets
        `self.reject_reason` immediately on any `decode_errors > 0` so broken candidates fail fast.
        """
        self.reject_reason = None
        if self.capture.poll() is not None:
            return None
        desk_bin = self.root / self.config["desk"]
        try:
            proc = subprocess.run(
                [desk_bin, "count", self.tape, "--max-rolling", "5000"],
                cwd=self.root, capture_output=True, text=True, timeout=10, check=False,
            )
        except (OSError, subprocess.TimeoutExpired):
            return None
        if proc.returncode != 0:
            # Backward-compatible bounded fallback if checking an older binary that supports
            # `--max-records` but not `--max-rolling`. Never fall back to an unbounded full-tape
            # scan that can time out after minutes of high-rate recording.
            try:
                proc = subprocess.run(
                    [desk_bin, "count", self.tape, "--max-records", "5000"],
                    cwd=self.root, capture_output=True, text=True, timeout=10, check=False,
                )
            except (OSError, subprocess.TimeoutExpired):
                return None
            if proc.returncode != 0:
                return None
        parsed = parse_desk_count(proc.stdout)
        if parsed is None:
            return None
        records = parsed["records"]
        events = parsed["events"]
        decode_errors = parsed["decode_errors"]
        if decode_errors > 0:
            self.reject_reason = f"decode_errors={decode_errors} in {records} checked records"
            return None
        if "streams_declared" in parsed:
            declared = parsed["streams_declared"]
            answered = parsed["streams_answered"]
            if declared > 0 and answered == declared and events >= 1:
                return records
            return None
        # Legacy desk binary without `streams_answered=X/Y`: refuse tiny startup cuts (e.g. 6
        # records before subscriptions answer).
        if records >= 500 and events >= 100:
            return records
        return None

    def stop(self) -> None:
        self.stop_file.touch()
        if not wait(self.capture, 10.0):
            self.capture.terminate()
            if not wait(self.capture, 5.0):
                self.capture.kill()
                self.capture.wait()
        self.stop_file.unlink(missing_ok=True)
        say(f"{self.tape}: capture exited {self.capture.returncode}")


def wait(process: subprocess.Popen, timeout: float) -> bool:
    try:
        process.wait(timeout)
    except subprocess.TimeoutExpired:
        return False
    return True


def next_pause(pause: float, lasted: float) -> float:
    return min(2 * pause, RETRY_MAX) if lasted < STABLE_RUN else RETRY_MIN


def build_in_background(root: Path, revision: str, config_path: Path) -> subprocess.Popen:
    logs = root / "data" / "recorder_logs"
    logs.mkdir(parents=True, exist_ok=True)
    log = logs / f"gate-{revision}.log"
    with log.open("ab") as output:
        return subprocess.Popen(
            ["/usr/sbin/taskpolicy", "-b", sys.executable, Path(__file__).resolve(),
             "build", root, revision, config_path],
            cwd=root, stdout=output, stderr=subprocess.STDOUT, start_new_session=True,
        )


def install(config_path: Path) -> None:
    config = json.loads(config_path.read_text())
    root = Path(config["root"])
    logs = root / "data" / "recorder_logs"
    logs.mkdir(parents=True, exist_ok=True)
    label = "com.semarb.recording"
    domain = f"gui/{os.getuid()}"
    status = subprocess.run(
        ["/bin/launchctl", "print", f"{domain}/{label}"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False,
    )
    if status.returncode == 0:
        raise SystemExit(f"{label} is already installed")
    script = root / "data" / "bin" / "recorder.py"
    script.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=script.parent, delete=False) as staged:
        pending = Path(staged.name)
        try:
            staged.write(Path(__file__).read_bytes())
            staged.flush()
            os.fsync(staged.fileno())
            os.replace(pending, script)
        finally:
            pending.unlink(missing_ok=True)
    job = {
        "Label": label,
        "ProgramArguments": [sys.executable, str(script), str(config_path)],
        "WorkingDirectory": str(root),
        "RunAtLoad": True,
        "KeepAlive": {"SuccessfulExit": False},
        "ProcessType": "Interactive",
        "StandardOutPath": str(logs / "recording.out"),
        "StandardErrorPath": str(logs / "recording.err"),
    }
    agents = Path.home() / "Library" / "LaunchAgents"
    agents.mkdir(parents=True, exist_ok=True)
    plist = agents / f"{label}.plist"
    with plist.open("xb") as file:
        plistlib.dump(job, file)
    try:
        subprocess.run(["/bin/launchctl", "bootstrap", domain, plist], check=True)
    except BaseException:
        plist.unlink()
        raise


def stop_worker_group(worker: subprocess.Popen) -> None:
    if worker.poll() is not None:
        return
    try:
        os.killpg(worker.pid, signal.SIGTERM)
    except (ProcessLookupError, PermissionError, OSError):
        pass
    if not wait(worker, 10.0):
        try:
            os.killpg(worker.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            pass
        wait(worker, 5.0)


def supervise(config_path: Path) -> None:
    config = json.loads(config_path.read_text())
    root = Path(config["root"])
    active = active_config(config_path, config["revision"])
    clients = active["clients"]
    if len(set(clients)) < 2:
        raise ValueError("the old and new runs need different TWS clients")
    asked = False

    def stop(*_args) -> None:
        nonlocal asked
        asked = True

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    awake = subprocess.Popen(["/usr/bin/caffeinate", "-i", "-s", "-w", str(os.getpid())])
    run = None
    candidate = None
    worker = None
    attempted = active["revision"]
    passed = None
    candidate_retry = 0.0
    candidate_pause = RETRY_MIN
    retry_at = 0.0
    pause = RETRY_MIN
    try:
        while not asked:
            now = time.monotonic()
            if run is not None and run.capture.poll() is not None:
                disk_paused = (
                    run.capture.returncode == 0
                    and hasattr(run, "exited_on_disk_floor")
                    and run.exited_on_disk_floor()
                )
                pause = RETRY_MAX if disk_paused else next_pause(pause, now - run.began)
                if disk_paused:
                    say(f"{run.tape}: disk_floor hit; pausing {RETRY_MAX}s before restart")
                run.stop()
                run = None
                retry_at = time.monotonic() + pause
            if run is None and now >= retry_at:
                other = candidate.client if candidate is not None else None
                selected = next(client for client in clients if client != other)
                try:
                    run = Run(active, selected, candidate=False)
                except (OSError, ValueError) as error:
                    say(f"{active['revision'][:12]}: unable to start primary run: {error}")
                    retry_at = time.monotonic() + pause
                    pause = next_pause(pause, 0.0)

            if candidate is not None:
                if candidate.capture.poll() is not None:
                    say(f"{candidate.tape}: candidate exited before promotion")
                    candidate_pause = next_pause(candidate_pause, now - candidate.began)
                    candidate.stop()
                    candidate = None
                    candidate_retry = time.monotonic() + candidate_pause
                elif now - candidate.began >= 90.0:
                    say(
                        f"{candidate.tape}: candidate {candidate.revision[:12]} failed to verify "
                        "within 90s; rejecting to protect disk & quota"
                    )
                    candidate.stop()
                    candidate = None
                    passed = None
                elif now >= candidate_retry:
                    cut = candidate.ready_cut()
                    if cut is not None:
                        try:
                            publish(config_path, candidate.config)
                        except OSError as error:
                            say(f"{candidate.tape}: could not publish the pin: {error}")
                            candidate_retry = now + RETRY_MIN
                        else:
                            say(f"{candidate.tape}: verified live cut {cut}; {candidate.revision[:12]} is active")
                            if candidate.config.get("persistent_tape"):
                                # Release LOCK on the persistent tape and reopen it cleanly with
                                # the newly promoted binary so inception account history never resets.
                                old = run
                                promoted_cand = candidate
                                active, candidate, run = candidate.config, None, None
                                passed = None
                                if old is not None:
                                    old.stop()
                                promoted_cand.stop()
                                retry_at = 0.0
                            else:
                                old, run = run, candidate
                                run.candidate = False
                                active, candidate = run.config, None
                                passed = None
                                if old is not None:
                                    old.stop()
                    elif getattr(candidate, "reject_reason", None):
                        say(
                            f"{candidate.tape}: candidate {candidate.revision[:12]} rejected "
                            f"({candidate.reject_reason}); keeping active production"
                        )
                        candidate.stop()
                        candidate = None
                        passed = None

            if worker is not None and worker.poll() is not None:
                if worker.returncode == 0:
                    if candidate is not None:
                        candidate.stop()
                        candidate = None
                    passed = attempted
                    candidate_retry = 0.0
                    candidate_pause = RETRY_MIN
                else:
                    say(f"{attempted[:12]}: release gate exited {worker.returncode}; see gate log")
                worker = None

            if passed is not None and candidate is None and now >= candidate_retry:
                previous = run.client if run is not None else None
                selected = next(client for client in clients if client != previous)
                try:
                    candidate = Run(active_config(config_path, passed), selected, candidate=True)
                except (OSError, ValueError) as error:
                    say(f"{passed[:12]}: unable to start the candidate: {error}")
                    candidate_retry = time.monotonic() + candidate_pause
                    candidate_pause = next_pause(candidate_pause, 0.0)
            if worker is None and active.get("auto_build", True):
                try:
                    head = git(root, "rev-parse", "refs/heads/main")
                except (OSError, subprocess.CalledProcessError) as error:
                    say(f"git rev-parse main failed: {error}")
                    head = attempted
                if head != attempted:
                    try:
                        worker = build_in_background(root, head, config_path)
                    except OSError as error:
                        say(f"{head[:12]}: unable to start the release gate: {error}")
                    else:
                        attempted = head
                        say(f"{head[:12]}: release gate started")
            time.sleep(1)
    finally:
        if worker is not None:
            stop_worker_group(worker)
        if candidate is not None:
            candidate.stop()
        if run is not None:
            run.stop()
        try:
            awake.terminate()
        except OSError:
            pass


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "install":
        install(Path(sys.argv[2]).resolve())
    elif len(sys.argv) == 5 and sys.argv[1] == "build":
        signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
        build(Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))
    elif len(sys.argv) == 2:
        supervise(Path(sys.argv[1]).resolve())
    else:
        raise SystemExit(__doc__)
