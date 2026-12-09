"""Run the reader's checks against the published reference implementation.

Usage:
    drive.py reference REFERENCE_PYTHON CHECKPOINT_DIR SOURCES_DIR OUT_FILE SEED SAMPLES
    drive.py check BINARY CHECKPOINT_DIR REFERENCE_FILE SOURCES_DIR

`reference` runs encoder.py, beside this file, under REFERENCE_PYTHON (an interpreter with the
reference installed), isolated (-I) and offline (HF_HUB_OFFLINE, TRANSFORMERS_OFFLINE), so nothing
is fetched and the checkpoint read is the one named. `check` runs the Rust port's check binary,
built by cargo from rust/reading, on the reference's outputs. Each passes its program's exit status
on, and its output whole.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main() -> int:
    args = sys.argv[1:]
    if len(args) == 7 and args[0] == "reference":
        python, rest = args[1], args[2:]
        env = dict(os.environ, HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1")
        return subprocess.run([python, "-I", str(HERE / "encoder.py"), *rest], env=env).returncode
    if len(args) == 5 and args[0] == "check":
        return subprocess.run(args[1:]).returncode
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
