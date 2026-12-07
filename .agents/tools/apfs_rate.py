"""Which APFS volume is consuming the container's free space, measured over time. Read-only.

Usage: apfs_rate.py [SAMPLES] [SECONDS]

Lists each volume's snapshots (`diskutil apfs listSnapshots`), then samples every volume's
consumed space (`diskutil apfs list`) and the container's unallocated space SAMPLES times
(default 6, at least 2, since a rate is a change between two samples), SECONDS apart (default
30), and prints each volume's change over the whole span and as a rate, beside the change in free
space. Also du's size of the system's update directories at the start and the end, since an
operating-system update in preparation writes there. Bytes are in GB of 10^9 (disk_read.py).
"""

from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_read import du_bytes, gb  # noqa: E402

UPDATE_DIRECTORIES = (
    "/System/Library/AssetsV2/com_apple_MobileAsset_MacSoftwareUpdate",
    "/Library/Updates",
    "/System/Volumes/VM",
)


def run(*argv: str) -> str:
    """A program's standard output; its standard error is a failure, never part of the reading."""
    done = subprocess.run(argv, capture_output=True, text=True, timeout=120)
    if done.returncode != 0:
        raise SystemExit(f"{' '.join(argv)}: exit {done.returncode}: {done.stderr.strip()}")
    return done.stdout


def sample() -> tuple[dict[str, int], int]:
    consumed: dict[str, int] = {}
    free = 0
    name = None
    for line in run("/usr/sbin/diskutil", "apfs", "list").splitlines():
        text = line.strip(" |+-")
        if text.startswith("APFS Volume Disk (Role)"):
            name = text.split(":", 1)[1].strip()
        elif text.startswith("Capacity Consumed:") and name:
            consumed[name] = int(text.split(":", 1)[1].split()[0])
        elif text.startswith("Capacity Not Allocated:") and not free:
            free = int(text.split(":", 1)[1].split()[0])
    return consumed, free


def sizes() -> dict[str, tuple[int | None, int]]:
    """du's size of each update directory, with the count of entries du could not read."""
    return {directory: du_bytes(directory) for directory in UPDATE_DIRECTORIES}


def size_text(reading: tuple[int | None, int]) -> str:
    total, unreadable = reading
    text = "no total" if total is None else gb(total, 3)
    return text + (f" (at least: {unreadable} unreadable)" if unreadable else "")


def main() -> None:
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    interval = float(sys.argv[2]) if len(sys.argv) > 2 else 30
    if count < 2:
        raise SystemExit(f"a rate needs two samples; asked for {count}\n\n{__doc__}")
    if interval <= 0:
        raise SystemExit(f"samples must be apart in time; asked for {interval} s\n\n{__doc__}")
    first_consumed, _ = sample()
    for volume in first_consumed:
        disk = volume.split()[0]
        listed = run("/usr/sbin/diskutil", "apfs", "listSnapshots", disk)
        print(f"snapshots of {volume}: " + " | ".join(line.strip() for line in listed.splitlines() if line.strip()))
    start_sizes = sizes()
    samples = []
    for i in range(count):
        samples.append((time.monotonic(), *sample()))
        if i < count - 1:
            time.sleep(interval)
    end_sizes = sizes()
    (t0, c0, f0), (t1, c1, f1) = samples[0], samples[-1]
    hours = (t1 - t0) / 3600
    print(f"over {t1 - t0:.0f} s:")
    print(f"  container unallocated {gb(f0, 3)} -> {gb(f1, 3)} ({gb((f1 - f0) / hours)} an hour)")
    for volume in c0:
        change = c1.get(volume, 0) - c0[volume]
        print(f"  {volume:<28} {gb(c0[volume], 3):>12} -> {gb(c1.get(volume, 0), 3):>12} ({gb(change / hours)} an hour)")
    for directory in UPDATE_DIRECTORIES:
        print(f"  du {directory}: {size_text(start_sizes[directory])} -> {size_text(end_sizes[directory])}")
    print("  free by sample: " + ", ".join(gb(f, 3) for _, _, f in samples))


if __name__ == "__main__":
    main()
