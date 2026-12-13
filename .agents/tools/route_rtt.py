"""Measure transport RTT on the operating station, never submit an order.

Sources are the exact order_endpoint declarations of a verified release. For
HTTPS, collect Linux TCP_INFO immediately after connect, before userspace TLS
or application work, then authenticate the peer using TLS. For a local TWS
forwarder observe the established TCP connection owned by the process that
owns the station's configured gateway socket. Do not open another TWS session.
Output contains no account, address of the operator, payload or credentials.
"""

import argparse
import hashlib
import json
from pathlib import Path
import socket
import ssl
import struct
import subprocess
import time


def emit(row):
    print(json.dumps(row, separators=(",", ":"), sort_keys=True), flush=True)


def tls(host):
    ctx = ssl.create_default_context()
    with socket.create_connection((host, socket.getservbyname("https", "tcp"))) as s:
        # Linux uapi/linux/tcp.h: tcpi_rtt is microseconds, offset 68.
        (rtt_us,) = struct.unpack_from(
            "=I", s.getsockopt(socket.IPPROTO_TCP, socket.TCP_INFO, 72), 68
        )
        with ctx.wrap_socket(s, server_hostname=host) as conn:
            return dict(
                kind="tls_tcp",
                rtt_ns=rtt_us * 1000,
                peer_sha256=hashlib.sha256(
                    conn.getpeercert(binary_form=True)
                ).hexdigest(),
            )


def established(*flags):
    return subprocess.check_output(
        ["ss", "-H", *flags, "state", "established"], text=True
    ).splitlines()


def forward(path):
    if path is None or not path.is_socket():
        raise ValueError("required broker forwarder is not a socket")
    owners = {
        pid
        for line in established("-xnp")
        if str(path) in line.split()
        for item in line.split(",")
        for key, eq, pid in [item.partition("=")]
        if key == "pid" and eq and pid.isdecimal()
    }
    if len(owners) != 1:
        raise ValueError("non-unique forwarding process")
    (pid,) = owners
    lines = established("-ntip")
    paths = [
        lines[i + 1]
        for i, line in enumerate(lines[:-1])
        if f"pid={pid}" in line.split(",")
    ]
    if len(paths) != 1:
        raise ValueError("non-unique forwarding TCP path")
    fields = {
        k: v for part in paths[0].split() for k, sep, v in [part.partition(":")] if sep
    }
    if "rtt" not in fields or "bytes_acked" not in fields:
        raise ValueError("no acknowledged transport RTT")
    from decimal import Decimal

    return dict(
        kind="forward_tcp",
        rtt_ns=int(Decimal(fields["rtt"].partition("/")[0]) * 1_000_000),
        observation=hashlib.sha256(
            f"{pid}:{fields['bytes_acked']}".encode()
        ).hexdigest(),
    )


def main():
    p = argparse.ArgumentParser()
    p.add_argument("sources", type=Path)
    p.add_argument("--gateway", type=Path)
    args = p.parse_args()
    for path in sorted(args.sources.glob("*.json")):
        raw = path.read_bytes()
        doc = json.loads(raw)
        for term in doc["terms"]:
            rule = term["rule"]
            if rule["kind"] != "order_endpoints":
                continue
            row = dict(
                schema=1,
                origin=doc["origin"],
                term=term["id"],
                declaration_sha256=hashlib.sha256(raw).hexdigest(),
                host=rule["default_host"],
                transport=rule["transport"],
            )
            try:
                match row["transport"]:
                    case "http1_tls":
                        result = tls(row["host"])
                    case "tws_proto":
                        result = forward(args.gateway)
                    case other:
                        raise ValueError(f"no route measurement for {other}")
                if result["rtt_ns"] <= 0:
                    raise ValueError("no transport observation")
                row.update(result)
            except (ValueError, OSError, subprocess.SubprocessError) as e:
                row["error"] = str(e)
            row.update(
                wall_ns=time.time_ns(),
                monotonic_ns=time.clock_gettime_ns(time.CLOCK_BOOTTIME),
            )
            emit(row)


if __name__ == "__main__":
    main()
