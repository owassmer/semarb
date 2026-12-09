"""Keep a recording run alive and replace it with releases that pass the workspace gate.

Use `recorder.py install CONFIG` to install the launchd recorder. CONFIG names the workspace,
tape volume, dotenv file, read-only capture flags, TWS client IDs and initially active
`revision`. Optional `next_flags` apply to the next release and become its active `flags`
at promotion. A successful replacement persists its pin in CONFIG after the matching desk
reads a marked assertion. The `build` subcommand publishes the gated binary pair of one
detached commit.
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
        "catalog": f"data/bin/catalog-{revision}.json",
    }


def share_lake_packages(root: Path, source: Path) -> None:
    """Reuse package builds of precisely the toolchain and dependencies in this commit."""
    current, staged = root / "lean", source / "lean"
    cache = current / ".lake" / "packages"
    if cache.is_dir() and all(
        (staged / name).read_bytes() == (current / name).read_bytes()
        for name in ("lean-toolchain", "lake-manifest.json")
    ):
        (staged / ".lake").mkdir(exist_ok=True)
        (staged / ".lake" / "packages").symlink_to(cache, target_is_directory=True)


def build(root: Path, revision: str) -> None:
    """The worker operates on one commit and publishes the gate receipt last."""
    with tempfile.TemporaryDirectory(prefix="recorder-build-", dir=root / "data") as scratch:
        source = Path(scratch) / "source"
        git(root, "worktree", "add", "--detach", str(source), revision)
        try:
            share_lake_packages(root, source)
            cargo = Path.home() / ".cargo" / "bin" / "cargo"
            target = root / "rust" / "target" / "recorder"
            environment = os.environ | {
                "CARGO_BUILD_JOBS": "2",
                "CARGO_INCREMENTAL": "0",
                "CARGO_TARGET_DIR": str(target),
            }
            command = [cargo, "run", "--release", "--locked", "-p", "xtask", "--"]
            receipt = subprocess.check_output(
                [*command, "gate"], cwd=source / "rust", env=environment,
            )
            if json.loads(receipt)["git_head"] != revision:
                raise ValueError("the gate receipt names a different revision")
            subprocess.run(
                [cargo, "build", "--release", "--locked", "--bin", "capture", "--bin", "desk"],
                cwd=source / "rust", env=environment, check=True,
            )
            releases = root / "data" / "bin"
            releases.mkdir(exist_ok=True)
            paths = pin(revision)
            for name, original in (
                ("capture", target / "release" / "capture"),
                ("desk", target / "release" / "desk"),
                ("catalog", source / "rows" / "compiled" / "full.json"),
            ):
                staging = Path(scratch) / name
                shutil.copy2(original, staging)
                os.replace(staging, root / paths[name])
            proof = Path(scratch) / "gate.json"
            proof.write_bytes(receipt)
            os.replace(proof, releases / f"gate-{revision}.json")
        finally:
            git(root, "worktree", "remove", "--force", str(source))


def say(message: str) -> None:
    print(f"{dt.datetime.now(dt.timezone.utc):%Y-%m-%d %H:%M:%S} UTC {message}", flush=True)


def active_config(path: Path, revision: str) -> dict:
    config = json.loads(path.read_text())
    if revision != config["revision"] and "next_flags" in config:
        config["flags"] = config.pop("next_flags")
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


class Run:
    """The capture process, its matching desk, and the cut the desk has taken."""

    def __init__(self, config: dict, client: int, *, candidate: bool) -> None:
        self.config = config
        self.revision = config["revision"]
        self.client = client
        self.root = Path(config["root"])
        stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        self.tape = Path(tempfile.mkdtemp(prefix=f"tape_{stamp}-", dir=config["tapes"]))
        self.stop_file = self.tape.with_name(f"{self.tape.name}.stop")
        self.ready_file = self.tape / "desk.ready"
        self.began = time.monotonic()
        self.candidate = candidate
        self.desk_began = self.began
        self.desk_retry = self.began
        self.desk_pause = RETRY_MIN
        self.logs = self.root / "data" / "recorder_logs"
        self.logs.mkdir(exist_ok=True)
        flags = [flag.replace("{client}", str(client)) for flag in config["flags"]]
        if "--word" in flags:
            raise ValueError("the recording service carries information requests")
        environment = os.environ | {
            key: value for key, value in dotenv_values(
                self.root / config["env_file"], interpolate=False
            ).items() if value is not None
        }
        self.capture = self.spawn(
            "capture",
            [self.root / config["capture"], self.tape, self.root / config["catalog"],
             *flags, "--stop-file", self.stop_file],
            env=environment,
        )
        try:
            self.desk = self.open_desk()
        except BaseException:
            self.stop_file.touch()
            self.capture.wait()
            raise
        say(f"{self.tape}: {self.revision[:12]}, capture {self.capture.pid}, desk {self.desk.pid}")

    def spawn(self, kind: str, command: list, **options) -> subprocess.Popen:
        name = self.logs / f"{self.tape.name}.{kind}"
        with Path(f"{name}.out").open("ab") as out, Path(f"{name}.err").open("ab") as err:
            return subprocess.Popen(
                command, cwd=self.root, stdin=subprocess.DEVNULL, stdout=out, stderr=err, **options,
            )

    def open_desk(self) -> subprocess.Popen:
        args = ["--ready", self.ready_file] if self.candidate else []
        return self.spawn("desk", [self.root / self.config["desk"], "record", self.tape, *args])

    def ready_cut(self) -> int | None:
        if self.capture.poll() is not None or self.desk.poll() is not None:
            return None
        try:
            sequence = self.ready_file.read_text().strip()
        except FileNotFoundError:
            return None
        if sequence.isascii() and sequence.isdecimal():
            return int(sequence) + 1
        return None

    def tend_desk(self, now: float) -> None:
        if self.desk.poll() is None or now < self.desk_retry:
            return
        self.desk_pause = next_pause(self.desk_pause, now - self.desk_began)
        self.desk_retry = now + self.desk_pause
        say(f"{self.tape}: desk exited {self.desk.returncode}; restarting the reader")
        try:
            self.desk = self.open_desk()
            self.desk_began = now
        except OSError as error:
            say(f"{self.tape}: could not restart the reader: {error}")

    def stop(self) -> None:
        self.stop_file.touch()
        if not wait(self.capture, 35.0):
            self.capture.terminate()
            if not wait(self.capture, 10.0):
                self.capture.kill()
                self.capture.wait()
        if not wait(self.desk, 10.0):
            self.desk.terminate()
            if not wait(self.desk, 10.0):
                self.desk.kill()
                self.desk.wait()
        self.stop_file.unlink(missing_ok=True)
        say(f"{self.tape}: capture exited {self.capture.returncode}, desk {self.desk.returncode}")


def wait(process: subprocess.Popen, timeout: float) -> bool:
    try:
        process.wait(timeout)
    except subprocess.TimeoutExpired:
        return False
    return True


def next_pause(pause: float, lasted: float) -> float:
    return min(2 * pause, RETRY_MAX) if lasted < STABLE_RUN else RETRY_MIN


def build_in_background(root: Path, revision: str) -> subprocess.Popen:
    log = root / "data" / "recorder_logs" / f"gate-{revision}.log"
    with log.open("ab") as output:
        return subprocess.Popen(
            ["/usr/sbin/taskpolicy", "-b", sys.executable, Path(__file__).resolve(),
             "build", root, revision],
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
                pause = next_pause(pause, now - run.began)
                run.stop()
                run = None
                retry_at = time.monotonic() + pause
            if run is None and now >= retry_at:
                other = candidate.client if candidate is not None else None
                run = Run(active, next(client for client in clients if client != other),
                          candidate=False)
            if run is not None:
                run.tend_desk(now)

            if candidate is not None:
                if candidate.capture.poll() is not None or candidate.desk.poll() is not None:
                    say(f"{candidate.tape}: candidate exited before promotion")
                    candidate_pause = next_pause(candidate_pause, now - candidate.began)
                    candidate.stop()
                    candidate = None
                    candidate_retry = time.monotonic() + candidate_pause
                elif now >= candidate_retry and (cut := candidate.ready_cut()) is not None:
                    try:
                        publish(config_path, candidate.config)
                    except OSError as error:
                        say(f"{candidate.tape}: could not publish the pin: {error}")
                        candidate_retry = now + RETRY_MIN
                    else:
                        say(f"{candidate.tape}: desk took cut {cut}; {candidate.revision[:12]} is active")
                        old, run = run, candidate
                        run.candidate = False
                        active, candidate = run.config, None
                        passed = None
                        if old is not None:
                            old.stop()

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
            if worker is None:
                head = git(root, "rev-parse", "refs/heads/main")
                if head != attempted:
                    attempted = head
                    try:
                        worker = build_in_background(root, head)
                    except OSError as error:
                        say(f"{head[:12]}: unable to start the release gate: {error}")
                    else:
                        say(f"{head[:12]}: release gate started")
            time.sleep(1)
    finally:
        if worker is not None and worker.poll() is None:
            os.killpg(worker.pid, signal.SIGTERM)
            worker.wait()
        if candidate is not None:
            candidate.stop()
        if run is not None:
            run.stop()
        awake.terminate()


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "install":
        install(Path(sys.argv[2]).resolve())
    elif len(sys.argv) == 4 and sys.argv[1] == "build":
        signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
        build(Path(sys.argv[2]), sys.argv[3])
    elif len(sys.argv) == 2:
        supervise(Path(sys.argv[1]).resolve())
    else:
        raise SystemExit(__doc__)
