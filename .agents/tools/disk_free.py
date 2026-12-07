"""Print the free and total bytes of the volume a path is on, and the size of each file under it.

Usage: disk_free.py PATH

Read-only, from the operating system's own figures. A GB is 10^9 bytes (disk_read.py).
"""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_read import gb  # noqa: E402


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    path = Path(sys.argv[1]).resolve()
    usage = shutil.disk_usage(path)
    print(f"{path}: {gb(usage.free)} free of {gb(usage.total)} ({usage.free} bytes free)")
    if path.is_dir():
        files = sorted((p for p in path.rglob("*") if p.is_file()), key=lambda p: -p.stat().st_size)
        total = sum(p.stat().st_size for p in files)
        print(f"{len(files)} files, {gb(total)} under it; the largest:")
        for p in files[:12]:
            print(f"  {gb(p.stat().st_size, 3):>12}  {p.relative_to(path)}  modified {p.stat().st_mtime:.0f}")


if __name__ == "__main__":
    main()
