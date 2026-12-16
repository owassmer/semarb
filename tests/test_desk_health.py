"""Stack evidence from a stalled decide, taken before any restart replaces the process."""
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
    restart = source.index('subprocess.run(["systemctl", "try-restart", "semarb-desk"]')
    assert source.rindex('dump_stacks(root, desk["MainPID"], "restart")', 0, restart) > 0
