"""Measure each direction between the Gateway host and the capture station.

Run on the Gateway host. One authenticated SSH stdio channel carries only
numbered timing markers. No broker connection or shared tunnel is modified.
All values in nanoseconds. Preserve the two independent clock observations,
not just a midpoint. NTP server root distance and the entire unallocated
network delay are charged to the offset interval (no symmetry required).
"""

import argparse
from decimal import Decimal
import json
from statistics import median
import shlex
import socket
import struct
import subprocess
import time

NS = 10**9
EPOCH = 2208988800
REMOTE = """import time, sys, subprocess
print(subprocess.check_output(["chronyc", "-c", "tracking"],text=True).strip(),flush=True)
for line in sys.stdin:
    received=time.time_ns()
    if line.strip()=="done": break
    print(line.strip(),received,time.time_ns(),flush=True)
print(subprocess.check_output(["chronyc", "-c", "tracking"],text=True).strip(),flush=True)
"""


def stamp(raw):
    seconds, fraction = struct.unpack("!II", raw)
    return (seconds - EPOCH) * NS + (fraction * NS >> 32)


def reference(server, timeout):
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        s.settimeout(timeout)
        s.connect((server, socket.getservbyname("ntp", "udp")))
        start = time.time_ns()
        token = struct.pack("!II", start // NS + EPOCH, ((start % NS) << 32) // NS)
        s.send(bytes([0x23]) + bytes(39) + token)
        raw = s.recv(512)
        end = time.time_ns()
        if (
            len(raw) < 48
            or raw[0] >> 6 == 3
            or raw[0] & 7 != 4
            or not 0 < raw[1] < 16
            or raw[24:32] != token
        ):
            raise ValueError("invalid time reference")
        r, t = stamp(raw[32:40]), stamp(raw[40:48])
        delay, dispersion = struct.unpack("!iI", raw[4:12])
        root = ((max(delay, 0) + 2 * dispersion) * NS + 131071) // 131072
        if not 0 <= t - r <= end - start:
            raise ValueError("noncausal reference exchange")
        return dict(
            server=server,
            stamps=[start, r, t, end],
            lower=t - end - root,
            upper=r - start + root,
        )


def measure(args):
    first = [reference(host, args.timeout) for host in args.reference]
    process = subprocess.Popen(
        [
            args.cloud,
            "compute",
            "ssh",
            args.station,
            "--zone=" + args.zone,
            "--project=" + args.project,
            "--ssh-flag=-T",
            "--command=python3 -u -c " + shlex.quote(REMOTE),
        ],
        text=True,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    with process as p:
        initial = p.stdout.readline().strip()
        samples = []
        for i in range(args.samples):
            before = time.time_ns()
            print(i, file=p.stdin, flush=True)
            line = p.stdout.readline()
            after = time.time_ns()
            k, r, s = map(int, line.split())
            if k != i or r > s or before > after:
                raise ValueError("clock regression or incorrect echo")
            samples.append([before, r, s, after])
        print("done", file=p.stdin, flush=True)
        final = p.stdout.readline().strip()
    if p.returncode or not all(t.split(",")[-1] == "Normal" for t in [initial, final]):
        raise ValueError("station clock not synchronized")
    last = [reference(host, args.timeout) for host in args.reference]
    return dict(
        station=args.station,
        gateway=[first, last],
        station_tracking=[initial, final],
        stamps=samples,
    )


def bounds(record):
    """Identify all common clock corrections consistent with the observations.

    Over a train of markers the relative offset is assumed stable. Enforce
    both clocks' independent UTC intervals AND causal ordering in each
    direction. The intersection doesn't assume a common transmission delay.
    """
    tracking = [x.split(",") for x in record["station_tracking"]]
    station_error = max(
        int((abs(Decimal(t[4])) + Decimal(t[10]) / 2 + Decimal(t[11])) * NS) + 1
        for t in tracking
    )
    clocks = [x for sample in record["gateway"] for x in sample]
    ash_to_gateway = [end - sent for _, _, sent, end in record["stamps"]]
    gateway_to_ash = [received - start for start, received, _, _ in record["stamps"]]
    # Add this correction to the Mac reading relative to the station.
    lo = max(max(x["lower"] for x in clocks) - station_error, -min(ash_to_gateway))
    hi = min(min(x["upper"] for x in clocks) + station_error, min(gateway_to_ash))
    if lo > hi:
        raise ValueError("inconsistent relative clock evidence")

    def direction(values, lower, upper):
        m = median(values)
        return dict(
            raw_median_ns=m,
            median_interval_ns=[m + lower, m + upper],
            min_interval_ns=[min(values) + lower, min(values) + upper],
            max_interval_ns=[max(values) + lower, max(values) + upper],
        )

    return dict(
        samples=len(ash_to_gateway),
        relative_clock_ns=[lo, hi],
        station_error_ns=station_error,
        station_to_gateway_host=direction(ash_to_gateway, lo, hi),
        gateway_host_to_station=direction(gateway_to_ash, -hi, -lo),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cloud", default="gcloud")
    for key in ("station", "project", "zone"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--samples", type=int, required=True)
    parser.add_argument("--reference", action="append", required=True)
    parser.add_argument("--timeout", type=float, required=True)
    result = measure(parser.parse_args())
    result["bounds"] = bounds(result)
    print(json.dumps(result))
