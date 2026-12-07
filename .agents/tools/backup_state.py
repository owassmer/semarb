"""Time Machine's state and the data volume's own account of its space. Read-only.

Usage: backup_state.py

Prints `tmutil status` (whether a backup is running, its phase and progress), `tmutil
destinationinfo`, and the space lines of `diskutil info /System/Volumes/Data` (free space with and
without purgeable space). A backup in progress holds open each file it is copying, so a file
deleted while being copied keeps its blocks until the backup moves past it; the backup daemon runs
as root, so a user's `lsof` does not show it.
"""

from __future__ import annotations

import subprocess


def run(*argv: str) -> str:
    done = subprocess.run(argv, capture_output=True, text=True, timeout=120)
    return (done.stdout + done.stderr).strip()


def main() -> None:
    print("tmutil status:\n" + run("/usr/bin/tmutil", "status"))
    print("tmutil destinationinfo:\n" + run("/usr/bin/tmutil", "destinationinfo"))
    for line in run("/usr/sbin/diskutil", "info", "/System/Volumes/Data").splitlines():
        if "Space" in line or "Purgeable" in line or "Capacity" in line:
            print(line.strip())


if __name__ == "__main__":
    main()
