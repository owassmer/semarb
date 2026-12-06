"""Print the lines of a file that contain any of the given words, each with context.

Usage: lines.py FILE CONTEXT WORD [WORD ...]
       lines.py FILE FIRST:LAST

For files too large to be worth reading whole when the work needs a handful of
call sites. Overlapping windows are merged, and every line carries its number.
"""

from __future__ import annotations

import sys
from pathlib import Path


def main() -> None:
    path = Path(sys.argv[1])
    lines = path.read_text(encoding="utf-8").splitlines()
    if ":" in sys.argv[2]:
        first, last = map(int, sys.argv[2].split(":"))
        print(f"{path}: {len(lines)} lines")
        for i in range(first - 1, min(last, len(lines))):
            print(f"{i + 1}\t{lines[i]}")
        return
    context, words = int(sys.argv[2]), sys.argv[3:]
    hits = [i for i, line in enumerate(lines) if any(word in line for word in words)]
    windows: list[list[int]] = []
    for i in hits:
        lo, hi = max(0, i - context), min(len(lines) - 1, i + context)
        if windows and lo <= windows[-1][1] + 1:
            windows[-1][1] = hi
        else:
            windows.append([lo, hi])
    print(f"{path}: {len(lines)} lines, {len(hits)} matching")
    for lo, hi in windows:
        print(f"--- {lo + 1}..{hi + 1}")
        for i in range(lo, hi + 1):
            print(f"{i + 1}\t{lines[i]}")


if __name__ == "__main__":
    main()
