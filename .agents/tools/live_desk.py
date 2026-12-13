"""Supervise one read-only IB Gateway session and its direct policy consumer.

launchd runs this in the workspace. The release directory holds one pinned
capture/desk pair and its source archive. The tape owns the exclusive writer
lock; restarts reopen that tape. No command-line passthrough or trading word.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading

from dotenv import dotenv_values


def commands(release: Path, tape: Path, demand: Path, gateway: str, client: int, stop: Path):
    return (
        [release / 'capture', tape, '--public', 'cloudflare_ntp', '--public', 'ibkr-public',
         '--public', 'ibkr', '--server', f'ibkr/tws-api={gateway}', '--tws',
         f'v228..228 +PACEAPI,228,{client}', '--tws-demand', demand, '--stop-file', stop],
        [release / 'desk', 'decide', tape, '--live'],
    )


def run() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('release', type=Path)
    parser.add_argument('tape', type=Path)
    parser.add_argument('demand', type=Path)
    parser.add_argument('--gateway', required=True)
    parser.add_argument('--client', required=True, type=int)
    args = parser.parse_args()
    os.umask(0o077)
    release = args.release.resolve(strict=True)
    tape = args.tape.resolve(strict=True)
    demand = args.demand.resolve(strict=True)
    sources = (release / 'rows' / 'sources').resolve(strict=True)
    for name in ('capture', 'desk'):
        if not os.access(release / name, os.X_OK):
            raise RuntimeError(f'missing executable: {name}')
    public = {k: os.environ[k] for k in ('HOME', 'PATH', 'TMPDIR') if k in os.environ}
    public['SEMARB_SOURCES_DIR'] = str(sources)
    # The desk has no credentials. Give capture only the statement reader's inputs.
    values = dotenv_values('.env', interpolate=False)
    private = public.copy()
    for name in ('IBKR_FLEX_TOKEN', 'IBKR_FLEX_QUERY_ID'):
        value = values.get(name)
        if not value or not value.strip():
            raise RuntimeError(f'missing statement configuration: {name}')
        private[name] = value
    shutdown = threading.Event()
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: shutdown.set())
    stop = tape / f'.stop-{os.getpid()}'
    stop.unlink(missing_ok=True)
    capture, desk = commands(release, tape, demand, args.gateway, args.client, stop)
    reader = None
    writer = subprocess.Popen(capture, env=private)
    print(f'capture={writer.pid} release={release.name} tape={tape}', flush=True)
    try:
        while not shutdown.is_set():
            if writer.poll() is not None:
                print(f'capture exited {writer.returncode}', file=sys.stderr, flush=True)
                return 1
            if reader is not None and reader.poll() is not None:
                print(f'desk exited {reader.returncode}; rebuilding from the same tape',
                      file=sys.stderr, flush=True)
                reader = None
                if shutdown.wait(2):
                    break
            if reader is None and (tape / 'live').is_socket() and writer.poll() is None:
                reader = subprocess.Popen(desk, env=public)
                print(f'desk={reader.pid} dispatch=false', flush=True)
            shutdown.wait(0.25)
    finally:
        if writer.poll() is None:
            stop.touch()
            writer.wait()
        stop.unlink(missing_ok=True)
        if reader is not None:
            try:
                reader.wait(timeout=5)
            except subprocess.TimeoutExpired:
                reader.terminate()
                reader.wait()
    return writer.returncode


if __name__ == '__main__':
    raise SystemExit(run())
