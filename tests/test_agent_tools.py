"""The agent tools under .agents/tools, held to what each says it does.

Each test runs a tool as its own process, or loads it by path, on bytes made here. The cases are the
defects the shared review of 01c98dd verified (reviews/main-files-01c98dd.md, finding 6).
"""

from __future__ import annotations

import importlib.util
import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".agents" / "tools"


def run_tool(name: str, *args: object) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(TOOLS / name), *map(str, args)], capture_output=True, text=True, timeout=300,
    )


def load(name: str):
    spec = importlib.util.spec_from_file_location(name.removesuffix(".py"), TOOLS / name)
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(TOOLS))
    try:
        spec.loader.exec_module(module)
    finally:
        sys.path.remove(str(TOOLS))
    return module


# record_roles.py and disk_free.py: called without what they need, they say how to call them.

@pytest.mark.parametrize("tool", ["record_roles.py", "disk_free.py"])
def test_tool_without_arguments_prints_its_usage(tool: str) -> None:
    done = run_tool(tool)
    assert done.returncode == 1
    assert "Usage" in done.stderr
    assert "Traceback" not in done.stderr


# The disk tools: one unit, du's reading taken from its standard output, a rate from two samples.

DISK_TOOLS = ["apfs_rate.py", "disk_holders.py", "growing_files.py", "recent_bytes.py", "tree_owner.py", "disk_free.py"]


@pytest.mark.parametrize("tool", DISK_TOOLS)
def test_disk_tool_prints_bytes_in_the_one_unit(tool: str) -> None:
    source = (TOOLS / tool).read_text(encoding="utf-8")
    assert "from disk_read import" in source
    for divisor in ("1 << 30", "1024**3", "1024 ** 3", "2**30", "1e9", "1e6"):
        assert divisor not in source, f"{tool} divides by {divisor}"


def test_apfs_rate_refuses_one_sample() -> None:
    done = run_tool("apfs_rate.py", "1", "0")
    assert done.returncode == 1
    assert "two samples" in done.stderr
    assert "Traceback" not in done.stderr


@pytest.mark.skipif(os.geteuid() == 0, reason="root reads a directory its mode forbids")
def test_apfs_rate_reads_dus_total_when_du_cannot_read_everything(tmp_path: Path) -> None:
    (tmp_path / "data").write_bytes(b"x" * 300_000)
    locked = tmp_path / "locked"
    locked.mkdir()
    (locked / "inside").write_bytes(b"y")
    locked.chmod(0)
    try:
        rate = load("apfs_rate.py")
        rate.UPDATE_DIRECTORIES = (str(tmp_path),)
        size = rate.sizes()[str(tmp_path)]
        size = size[0] if isinstance(size, tuple) else size
        assert size >= 300_000
    finally:
        locked.chmod(0o700)
