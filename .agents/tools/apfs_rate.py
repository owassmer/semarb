"""Which APFS volume is consuming the container's free space, measured over time. Read-only.

Usage: apfs_rate.py [SAMPLES] [SECONDS]

Lists each volume's snapshots (`diskutil apfs listSnapshots`), then samples every volume's
consumed space (`diskutil apfs list`) and the container's unallocated space SAMPLES times
(default 6), SECONDS apart (default 30), and prints each volume's change over the whole span and
as a rate, beside the change in free space. Also `du -sk` of the system's update directories at
the start and the end, since an operating-system update in preparation writes there.
"""

from __future__ import annotations

import subprocess
import sys
import time

UPDATE_DIRECTORIES = (
    "/System/Library/AssetsV2/com_apple_MobileAsset_MacSoftwareUpdate",
    "/Library/Updates",
    "/System/Volumes/VM",
)


def run(*argv: str) -> str:
    done = subprocess.run(argv, capture_output=True, text=True, timeout=120)
    return (done.stdout + done.stderr).strip()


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


def sizes() -> dict[str, int]:
    out = {}
    for directory in UPDATE_DIRECTORIES:
        last = run("/usr/bin/du", "-sk", directory).splitlines()[-1].split()
        out[directory] = int(last[0]) * 1024 if last and last[0].isdigit() else -1
    return out


def main() -> None:
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    interval = float(sys.argv[2]) if len(sys.argv) > 2 else 30
    first_consumed, _ = sample()
    for volume in first_consumed:
        disk = volume.split()[0]
        listed = run("/usr/sbin/diskutil", "apfs", "listSnapshots", disk)
        print(f"snapshots of {volume}: " + " | ".join(l.strip() for l in listed.splitlines() if l.strip()))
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
    print(f"  container unallocated {f0 / 1e9:.3f} -> {f1 / 1e9:.3f} GB ({(f1 - f0) / 1e9 / hours:+.2f} GB an hour)")
    for volume in c0:
        change = c1.get(volume, 0) - c0[volume]
        print(f"  {volume:<28} {c0[volume] / 1e9:8.3f} -> {c1.get(volume, 0) / 1e9:8.3f} GB ({change / 1e9 / hours:+.2f} GB an hour)")
    for directory in UPDATE_DIRECTORIES:
        print(f"  du {directory}: {start_sizes[directory] / 1e9:.3f} -> {end_sizes[directory] / 1e9:.3f} GB")
    print("  free by sample: " + ", ".join(f"{f / 1e9:.3f}" for _, _, f in samples))


if __name__ == "__main__":
    main()
