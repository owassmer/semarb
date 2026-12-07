"""Say what holds disk space that deleting files has not returned, and what is consuming it now.

Usage: disk_holders.py [MIN_MB] [PATH ...]

Read-only, from the operating system's own accounts on macOS:
- each APFS volume of the container with the space it consumes (`diskutil apfs list`), so growth
  of the system, VM, update or data volume can be told apart, and the container's free space;
- `sysctl vm.swapusage` and `du` of the directories where the system keeps large files of its own
  (swap and the sleep image, a prepared operating-system update);
- local snapshots of the system and of the data volume (`tmutil listlocalsnapshots`), which keep
  the blocks of every file deleted since they were taken;
- for each PATH (a file, or every file of at least MIN_MB under a directory): its size, its
  APFS private size (the bytes deleting it alone would return; blocks shared with a clone are
  not private), and its clone reference count, from `getattrlist`;
- `lsof -nP +L1`: deleted files a process still holds open, at least MIN_MB (default 50) each;
- the container's free space three times, 30 seconds apart, for its present rate of change.

A GB is 10^9 bytes and an MB 10^6 (disk_read.py). A program's standard error is never read as
part of its output; it is passed on to this program's standard error.
"""

from __future__ import annotations

import ctypes
import ctypes.util
import os
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path

SYSTEM_DIRECTORIES = (
    "/private/var/vm",
    "/System/Volumes/VM",
    "/System/Library/AssetsV2/com_apple_MobileAsset_MacSoftwareUpdate",
    "/System/Library/AssetsV2/com_apple_MobileAsset_MobileSoftwareUpdate_MacUpdateBrain",
    "/private/var/db/softwareupdate",
    "/Library/Updates",
    "/private/var/MobileSoftwareUpdate",
    "/System/Volumes/Update",
)

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_read import GB, MB, du_text, mb  # noqa: E402

# <sys/attr.h>
ATTR_BIT_MAP_COUNT = 5
ATTR_CMN_RETURNED_ATTRS = 0x80000000
ATTR_CMNEXT_PRIVATESIZE = 0x00000008
ATTR_CMNEXT_CLONEID = 0x00000100
ATTR_CMNEXT_CLONE_REFCNT = 0x00001000
FSOPT_NOFOLLOW = 0x00000001
FSOPT_ATTR_CMN_EXTENDED = 0x00000020


class AttrList(ctypes.Structure):
    _fields_ = [("bitmapcount", ctypes.c_ushort), ("reserved", ctypes.c_uint16),
                ("commonattr", ctypes.c_uint32), ("volattr", ctypes.c_uint32),
                ("dirattr", ctypes.c_uint32), ("fileattr", ctypes.c_uint32),
                ("forkattr", ctypes.c_uint32)]


LIBC = ctypes.CDLL(ctypes.util.find_library("c"), use_errno=True)


def clone_facts(path: str) -> tuple[int | None, int | None, int | None]:
    """APFS private size, clone id and clone reference count of a file (None where not returned)."""
    request = AttrList(ATTR_BIT_MAP_COUNT, 0, ATTR_CMN_RETURNED_ATTRS, 0, 0, 0,
                       ATTR_CMNEXT_PRIVATESIZE | ATTR_CMNEXT_CLONEID | ATTR_CMNEXT_CLONE_REFCNT)
    buffer = ctypes.create_string_buffer(256)
    if LIBC.getattrlist(path.encode(), ctypes.byref(request), buffer, len(buffer),
                        FSOPT_NOFOLLOW | FSOPT_ATTR_CMN_EXTENDED) != 0:
        raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()), path)
    raw = buffer.raw
    returned_fork = struct.unpack_from("<5I", raw, 4)[4]
    offset = 24
    private = clone_id = refcount = None
    if returned_fork & ATTR_CMNEXT_PRIVATESIZE:
        (private,) = struct.unpack_from("<q", raw, offset)
        offset += 8
    if returned_fork & ATTR_CMNEXT_CLONEID:
        (clone_id,) = struct.unpack_from("<Q", raw, offset)
        offset += 8
    if returned_fork & ATTR_CMNEXT_CLONE_REFCNT:
        (refcount,) = struct.unpack_from("<I", raw, offset)
    return private, clone_id, refcount


def run(*argv: str) -> str:
    """A program's standard output; what it writes to standard error goes to ours, apart."""
    try:
        done = subprocess.run(argv, capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired) as error:
        print(f"{' '.join(argv)}: {error}", file=sys.stderr)
        return ""
    if done.stderr.strip():
        print(f"{' '.join(argv)}: {done.stderr.strip()}", file=sys.stderr)
    return done.stdout.strip()


def volumes() -> None:
    """Each APFS volume of each container with its role and the space it consumes."""
    name = role = None
    for line in run("/usr/sbin/diskutil", "apfs", "list").splitlines():
        text = line.strip(" |+-")
        if text.startswith("Capacity Not Allocated") or text.startswith("Size (Capacity Ceiling)"):
            print(f"container  {text}")
        elif text.startswith("APFS Volume Disk (Role)"):
            role = text.split(":", 1)[1].strip()
        elif text.startswith("Name:"):
            name = text.split(":", 1)[1].strip()
        elif text.startswith("Capacity Consumed:"):
            print(f"volume     {role:<24} {name:<28} consumed {text.split(':', 1)[1].strip()}")


def files_under(paths: list[str], floor: int) -> list[str]:
    found = []
    for name in paths:
        path = Path(name)
        if path.is_dir():
            found += [str(p) for p in sorted(path.rglob("*")) if p.is_file() and not p.is_symlink()
                      and p.stat().st_size >= floor]
        elif path.exists():
            found.append(str(path))
    return found


def main() -> None:
    args = sys.argv[1:]
    floor = (int(args.pop(0)) if args and args[0].isdigit() else 50) * MB
    volumes()
    print(run("/usr/sbin/sysctl", "vm.swapusage"))
    for directory in SYSTEM_DIRECTORIES:
        print(du_text(directory))
    for volume in ("/", "/System/Volumes/Data"):
        print(f"local snapshots of {volume}:\n  " + run("/usr/bin/tmutil", "listlocalsnapshots", volume).replace("\n", "\n  "))
    for path in files_under(args, floor):
        try:
            private, clone_id, refcount = clone_facts(path)
        except OSError as error:
            print(f"  {path}: {error}")
            continue
        size = os.stat(path).st_size
        private_text = "?" if private is None else f"{private / GB:.3f}"
        print(f"  {size / GB:7.3f} GB  private {private_text} GB  clone refs {refcount}  id {clone_id}  {path}")
    lines = run("/usr/sbin/lsof", "-nP", "+L1").splitlines()
    held = []
    for line in lines[1:]:
        parts = line.split()
        if len(parts) >= 9 and parts[6].isdigit():
            held.append((int(parts[6]), line))
    print(f"deleted files still open: {len(held)}, {sum(s for s, _ in held) / GB:.2f} GB; at least {mb(floor, 0)}:")
    for size, line in sorted(held, reverse=True):
        if size >= floor:
            print(f"  {size / GB:6.2f} GB  {line}")
    samples = []
    for i in range(3):
        samples.append((time.monotonic(), shutil.disk_usage("/System/Volumes/Data").free))
        if i < 2:
            time.sleep(30)
    (t0, f0), (t1, f1) = samples[0], samples[-1]
    print("free: " + ", ".join(f"{f / GB:.3f}" for _, f in samples)
          + f" GB at 30 s intervals ({(f1 - f0) / GB * 3600 / (t1 - t0):+.2f} GB an hour)")


if __name__ == "__main__":
    main()
