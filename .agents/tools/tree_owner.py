"""What a directory holds, when it was written, and which processes have files open under it. Read-only.

Usage: tree_owner.py DIR [DIR ...]

For each DIR: its entries two levels down with sizes and modification instants (UTC), the
total allocated size, and `lsof +D DIR` (this user's processes only).
"""

from __future__ import annotations

import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


def stamp(path: Path) -> str:
    return datetime.fromtimestamp(path.lstat().st_mtime, tz=timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")


def main() -> None:
    for name in sys.argv[1:]:
        root = Path(name)
        total = 0
        for path in root.rglob("*"):
            if path.is_file() and not path.is_symlink():
                total += path.lstat().st_blocks * 512
        print(f"{root}: created/modified {stamp(root)}, {total / 1e9:.3f} GB allocated in all")
        for child in sorted(root.iterdir()):
            print(f"  {stamp(child)}  {child.name}{'/' if child.is_dir() else f' {child.lstat().st_size:,} bytes'}")
            if child.is_dir() and not child.is_symlink():
                for grandchild in sorted(child.iterdir())[:15]:
                    size = "" if grandchild.is_dir() else f" {grandchild.lstat().st_size:,} bytes"
                    print(f"    {stamp(grandchild)}  {grandchild.name}{'/' if grandchild.is_dir() else size}")
        held = subprocess.run(["/usr/sbin/lsof", "+D", str(root)], capture_output=True, text=True, timeout=300)
        print("  open by: " + (held.stdout.strip() or "no process of this user"))


if __name__ == "__main__":
    main()
