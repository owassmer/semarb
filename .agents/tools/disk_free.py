"""Print the free and total bytes of the volume a path is on, and the size of each file under it.

Usage: disk_free.py PATH

Read-only, from the operating system's own figures.
"""

from __future__ import annotations

import shutil
import sys
from pathlib import Path


def main() -> None:
    path = Path(sys.argv[1]).resolve()
    usage = shutil.disk_usage(path)
    gb = 1024**3
    print(f"{path}: {usage.free / gb:.2f} GB free of {usage.total / gb:.2f} GB ({usage.free} bytes free)")
    if path.is_dir():
        files = sorted((p for p in path.rglob("*") if p.is_file()), key=lambda p: -p.stat().st_size)
        total = sum(p.stat().st_size for p in files)
        print(f"{len(files)} files, {total / gb:.2f} GB under it; the largest:")
        for p in files[:12]:
            print(f"  {p.stat().st_size / gb:8.3f} GB  {p.relative_to(path)}  modified {p.stat().st_mtime:.0f}")


if __name__ == "__main__":
    main()
