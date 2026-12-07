"""Run the desk binary, built in the release profile and held to its Cargo.lock, with the arguments given.

Usage: desk.py ARGUMENT...

For example `desk.py tape import SOURCE TAPE` or `desk.py host`. An argument that names an
existing path is passed as its absolute path, since the binary is run from the Cargo workspace.
The binary's exit status is this program's.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path


def main() -> None:
    if len(sys.argv) < 2:
        print(__doc__, file=sys.stderr)
        raise SystemExit(2)
    arguments = [str(Path(argument).resolve()) if Path(argument).exists() else argument for argument in sys.argv[1:]]
    workspace = Path(__file__).resolve().parents[2] / "rust"
    cargo = Path.home() / ".cargo" / "bin" / "cargo"
    command = [str(cargo), "run", "--locked", "--release", "--quiet", "--bin", "desk", "--", *arguments]
    raise SystemExit(subprocess.run(command, cwd=workspace, env=os.environ).returncode)


if __name__ == "__main__":
    main()
