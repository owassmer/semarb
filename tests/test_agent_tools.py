"""The operational tools under .agents/tools, held to what each says it does."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".agents" / "tools"


def run_tool(name: str, *args: object) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(TOOLS / name), *map(str, args)], capture_output=True, text=True, timeout=300,
    )


def test_live_desk_does_not_forward_order_authority() -> None:
    for flag in ("--dispatch", "--word", "--persist-economic"):
        result = run_tool("live_desk.py", "release", "tape", "demand", "--gateway", "127.0.0.1:4001",
                          "--client", 8719, flag)
        assert result.returncode == 2
        assert f"unrecognized arguments: {flag}" in result.stderr


def test_disk_free_without_arguments_prints_usage() -> None:
    done = run_tool("disk_free.py")
    assert done.returncode == 1
    assert "Usage" in done.stderr
    assert "Traceback" not in done.stderr


def test_disk_free_prints_bytes_in_the_one_unit() -> None:
    source = (TOOLS / "disk_free.py").read_text(encoding="utf-8")
    assert "from disk_read import" in source
    for divisor in ("1 << 30", "1024**3", "1024 ** 3", "2**30", "1e9", "1e6"):
        assert divisor not in source, f"disk_free.py divides by {divisor}"

