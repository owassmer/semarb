"""Where recently written bytes went: every file modified in the last MINUTES, summed by directory.

Usage: recent_bytes.py MINUTES DEPTH ROOT [ROOT ...]

Read-only. For each ROOT (staying on its file system), sums the allocated size of every regular
file modified in the last MINUTES under each directory DEPTH levels below the root, and prints the
directories that hold at least 10 MB of such files, largest first, with their file counts.
Directories the user cannot read are skipped.
"""

from __future__ import annotations

import subprocess
import sys
from collections import defaultdict


def main() -> None:
    if len(sys.argv) < 4:
        raise SystemExit(__doc__)
    minutes, depth = int(sys.argv[1]), int(sys.argv[2])
    totals: dict[str, list[int]] = defaultdict(lambda: [0, 0])
    for root in sys.argv[3:]:
        done = subprocess.run(
            ["/usr/bin/find", root, "-xdev", "-type", "f", "-mmin", f"-{minutes}", "-print0"],
            capture_output=True, timeout=1800)
        names = [n for n in done.stdout.decode(errors="replace").split("\0") if n]
        stat = subprocess.run(["/usr/bin/xargs", "-0", "/usr/bin/stat", "-f", "%b %N"],
                              input="\0".join(names).encode(), capture_output=True, timeout=1800)
        base = root.rstrip("/").count("/")
        for line in stat.stdout.decode(errors="replace").splitlines():
            blocks, _, name = line.partition(" ")
            if not blocks.isdigit():
                continue
            key = "/".join(name.split("/")[: base + 1 + depth])
            totals[key][0] += int(blocks) * 512
            totals[key][1] += 1
    rows = sorted(((size, count, key) for key, (size, count) in totals.items()), reverse=True)
    print(f"files modified in the last {minutes} min, by directory: {sum(r[0] for r in rows) / 1e9:.3f} GB in all")
    for size, count, key in rows:
        if size >= 10e6:
            print(f"  {size / 1e9:8.3f} GB  {count:7d} files  {key}")


if __name__ == "__main__":
    main()
