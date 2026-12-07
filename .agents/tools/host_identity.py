"""Print what this host's operating system offers as a name for the host and for its boot.

Usage: host_identity.py

On macOS: every sysctl whose name contains "uuid", with its value, and the IOPlatformUUID and
IOPlatformSerialNumber keys of the IOPlatformExpertDevice registry entry (their presence, and the
UUID). On Linux: /etc/machine-id and /proc/sys/kernel/random/boot_id.

Read-only.
"""

from __future__ import annotations

import platform
import plistlib
import subprocess
from pathlib import Path


def main() -> None:
    if platform.system() == "Darwin":
        listing = subprocess.run(["/usr/sbin/sysctl", "-a"], capture_output=True, text=True, check=True)
        for line in listing.stdout.splitlines():
            name, _, value = line.partition(":")
            if "uuid" in name.lower():
                print(f"sysctl {name} = {value.strip()}")
        registry = subprocess.run(
            ["/usr/sbin/ioreg", "-a", "-d", "2", "-c", "IOPlatformExpertDevice"],
            capture_output=True,
            check=True,
        )
        for entry in plistlib.loads(registry.stdout).get("IORegistryEntryChildren", []):
            print(f"ioreg IOPlatformUUID = {entry.get('IOPlatformUUID')}")
            print(f"ioreg IOPlatformSerialNumber present = {'IOPlatformSerialNumber' in entry}")
        # The same value by the system's own reader of a property list, given a key path.
        extracted = subprocess.run(
            ["/usr/bin/plutil", "-extract", "IORegistryEntryChildren.0.IOPlatformUUID", "raw", "-o", "-", "-"],
            input=registry.stdout,
            capture_output=True,
        )
        print(f"plutil exit {extracted.returncode}: {extracted.stdout.decode().strip()!r} {extracted.stderr.decode().strip()!r}")
    else:
        for path in ("/etc/machine-id", "/proc/sys/kernel/random/boot_id"):
            print(f"{path} = {Path(path).read_text(encoding='utf-8').strip()}")


if __name__ == "__main__":
    main()
