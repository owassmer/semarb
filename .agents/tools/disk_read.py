"""What the disk tools share: the unit they print bytes in, and du's reading of a directory. Read-only.

Every disk tool prints bytes through `gb` and `mb`, so a figure means the same thing in each tool's
output: a GB is 10^9 bytes and an MB 10^6, the units macOS's diskutil and Finder report in.
"""

from __future__ import annotations

import subprocess

GB = 10**9
MB = 10**6


def gb(n: float, digits: int = 2) -> str:
    """Bytes as GB (10^9 bytes)."""
    return f"{n / GB:.{digits}f} GB"


def mb(n: float, digits: int = 1) -> str:
    """Bytes as MB (10^6 bytes)."""
    return f"{n / MB:.{digits}f} MB"


def du_bytes(path: str) -> tuple[int | None, int]:
    """du's allocated size of PATH in bytes, and how many entries under it du could not read.

    The size is read from du's standard output alone; what du could not read it reports on standard
    error, and those lines are counted, never parsed as a size. With unreadable entries the size is
    a lower bound. It is None when du printed no total (PATH is missing or wholly unreadable).
    """
    done = subprocess.run(["/usr/bin/du", "-sk", path], capture_output=True, text=True, timeout=1800)
    total = None
    lines = done.stdout.splitlines()
    if lines:
        kilobytes = lines[-1].split("\t", 1)[0].strip()
        if kilobytes.isdigit():
            total = int(kilobytes) * 1024
    unreadable = sum(1 for line in done.stderr.splitlines() if line.strip())
    return total, unreadable


def du_text(path: str) -> str:
    """du's reading of PATH as one line: its size, and what du could not read."""
    total, unreadable = du_bytes(path)
    size = "no total" if total is None else gb(total, 3)
    note = f", at least: {unreadable} entries unreadable" if unreadable else ""
    return f"{size}{note}  {path}"
