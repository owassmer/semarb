"""Pin the private evidence store into `rows/evidence/private_captures.json`.

The account captures the replay tests read are kept outside git (the repository is public). Each
file in the store directory named by SEMARB_PRIVATE_EVIDENCE is pinned here by its path in the
store, its length and its SHA-256; `rust/evidence` returns a file's bytes only when they match.
Run this after adding a capture to the store, and commit the pins with the test that reads it.

Usage: SEMARB_PRIVATE_EVIDENCE=/path/to/store python .agents/tools/pin_private_captures.py
"""

from __future__ import annotations

import hashlib
import json
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PINS = ROOT / "rows" / "evidence" / "private_captures.json"
ABOUT = (
    "Private account captures the replay tests read. The bytes are kept outside git in the "
    "directory named by SEMARB_PRIVATE_EVIDENCE; each file is pinned by its path in that store, "
    "its length and its SHA-256. Rewrite with .agents/tools/pin_private_captures.py."
)


def main() -> int:
    store_env = os.environ.get("SEMARB_PRIVATE_EVIDENCE")
    if not store_env:
        print("SEMARB_PRIVATE_EVIDENCE is not set", file=sys.stderr)
        return 2
    store = Path(store_env)
    if not store.is_dir():
        print(f"{store} is not a directory", file=sys.stderr)
        return 2
    files: dict[str, dict[str, object]] = {}
    refused: list[str] = []
    for path in sorted(p for p in store.rglob("*") if p.is_file()):
        rel = path.relative_to(store).as_posix()
        if any(part.startswith(".") for part in path.relative_to(store).parts):
            refused.append(f"{rel}: hidden file")
            continue
        data = path.read_bytes()
        if not data:
            refused.append(f"{rel}: empty")
            continue
        files[rel] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
    if refused:
        print("refused to pin:", *refused, sep="\n  ", file=sys.stderr)
        return 1
    document = {"about": ABOUT, "files": files}
    PINS.write_text(json.dumps(document, indent=1, sort_keys=True) + "\n")
    print(f"pinned {len(files)} files, {sum(int(v['bytes']) for v in files.values())} bytes, into {PINS.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
