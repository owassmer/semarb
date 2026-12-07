"""Find files of an exact length, with their APFS private size and clone reference count. Read-only.

Usage: same_size.py BYTES ROOT [ROOT ...]

A file deleted while a clone of it exists returns none of its blocks; the clone, then the only
holder, shows a private size equal to its length. Uses disk_holders.clone_facts.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from disk_holders import clone_facts  # noqa: E402


def main() -> None:
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    length = int(sys.argv[1])
    for root in sys.argv[2:]:
        done = subprocess.run(["/usr/bin/find", root, "-xdev", "-type", "f", "-size", f"{length}c"],
                              capture_output=True, text=True, timeout=1800)
        for path in done.stdout.splitlines():
            private, clone_id, refs = clone_facts(path)
            print(f"{path}: private {private} clone refs {refs} id {clone_id}")
    print("done")


if __name__ == "__main__":
    main()
