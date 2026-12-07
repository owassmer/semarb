"""Which files on the data volume are growing now. Read-only.

Usage: growing_files.py MINUTES MIN_MB SECONDS ROOT [ROOT ...]

Finds the regular files under each ROOT (staying on its file system) modified in the last
MINUTES and of at least MIN_MB, then stats them again SECONDS later, and prints every one whose
size changed, largest growth first, with its rate, and the largest files modified recently with
their sizes. Directories the user cannot read are skipped. A GB is 10^9 bytes and an MB 10^6
(disk_read.py).
"""

from __future__ import annotations

import os
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_read import GB, MB, gb  # noqa: E402


def candidates(roots: list[str], minutes: int, min_mb: int) -> list[str]:
    found: list[str] = []
    for root in roots:
        done = subprocess.run(
            ["/usr/bin/find", root, "-xdev", "-type", "f", "-mmin", f"-{minutes}", "-size", f"+{min_mb * MB // 512}"],
            capture_output=True, text=True, timeout=900)
        found += [line for line in done.stdout.splitlines() if line]
    return found


def sizes(paths: list[str]) -> dict[str, int]:
    out = {}
    for path in paths:
        try:
            out[path] = os.stat(path).st_blocks * 512
        except OSError:
            out[path] = -1
    return out


def main() -> None:
    if len(sys.argv) < 5:
        raise SystemExit(__doc__)
    minutes, min_mb, seconds = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    paths = candidates(sys.argv[4:], minutes, min_mb)
    first = sizes(paths)
    start = time.monotonic()
    time.sleep(seconds)
    second = sizes(paths)
    hours = (time.monotonic() - start) / 3600
    grew = sorted(((second[p] - first[p], p) for p in paths if second[p] != first[p]), reverse=True)
    print(f"{len(paths)} files of at least {min_mb} MB modified in the last {minutes} min; changed over {seconds:.0f} s:")
    for change, path in grew:
        print(f"  {change / MB:+10.1f} MB ({change / GB / hours:+.2f} GB an hour)  now {gb(second[path], 3)}  {path}")
    print("largest of them:")
    for size, path in sorted(((second[p], p) for p in paths), reverse=True)[:25]:
        print(f"  {gb(size, 3):>12}  {path}")


if __name__ == "__main__":
    main()
