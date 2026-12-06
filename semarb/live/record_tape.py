"""The record tape: bytes received from one origin over one channel, with their receipt instants.

docs/ONTOLOGY_SPEC.md, section 8: a record is bytes received from one origin over one channel,
and the tape is the ordered set of records and the one primary store. Every other table is a fold
of it. This module writes that tape from live channels. It keeps each frame exactly as it arrived
and stamps it with the wall clock and the monotonic clock at receipt; the source's own instant is
inside the bytes, for the channel's codec to read when the tape is folded.

It reads and subscribes, and sends nothing else: each channel sends its subscription request and
then only receives. The requests it sends are recorded too, under the origin `desk`.

A segment is one zstd frame of JSON lines. The first line names the fields. Each record line is
`[received_wall_ns, received_monotonic_ns, origin, channel, text]`. A line
`{"available_wall_ns": ..., "available_monotonic_ns": ...}` ends each flushed block: the records
before it became readable from disk at that instant.

    python -m semarb.live.record_tape --dir data/records --budget-mb 600 --free-floor-mb 600

A channel named plainly is held open. A channel named `name@every:hold` is sampled: every `every`
seconds it connects, subscribes, records for `hold` seconds, and disconnects.

`pmus-leg-books@every:hold` samples the books customers are acting on. At each sample it asks for
the books of the markets named as legs of the requests for quote, and in the prints, that arrived
in the last half hour. Polymarket US answers 1,000 markets on one connection (ten subscriptions of
100), so a sample opens one connection for each 1,000 markets, twelve at a time. A connection
closes when a book has arrived for every market it asked for, or after `hold` seconds. A market
whose book comes back expired or closed leaves the later samples, and so does the symbol of a
combination, which a request for quote or a trade on the request-for-quote channel names as one.
A market that stayed silent in one sample is asked again in the next. Each sample closes with a
record of how many markets it asked for, how many answered, and the first of those that stayed
silent.

The capture stops when it has written its budget, when the volume's free space reaches the floor,
or on SIGTERM, and closes its segment so every byte written is readable.
"""

from __future__ import annotations

import argparse
import asyncio
import base64
import json
import os
import shutil
import signal
import time
from pathlib import Path

import websockets
import zstandard

from semarb.live.auth import load_credentials
from semarb.live.feeds import KALSHI_WS, PMUS_WS_MARKETS, PMUS_WS_PRIVATE, USER_AGENT

FIELDS = ("received_wall_ns", "received_monotonic_ns", "origin", "channel", "text")
MARKETS_PER_CONNECTION = 1000
MARKETS_PER_SUBSCRIPTION = 100


class RecordTape:
    """Append records to compressed segments under a directory, within a budget of bytes."""

    def __init__(
        self, directory: Path, *, budget_bytes: int, free_floor_bytes: int,
        segment_bytes: int = 64 << 20, level: int = 19,
    ) -> None:
        self.directory = Path(directory)
        self.directory.mkdir(parents=True, exist_ok=True)
        self.budget_bytes = budget_bytes
        self.free_floor_bytes = free_floor_bytes
        self.segment_bytes = segment_bytes
        self.level = level
        self.closed_bytes = 0
        self.frames: dict[str, int] = {}
        self.raw_bytes: dict[str, int] = {}
        self._file = None
        self._writer = None
        self._open_segment()

    def _open_segment(self) -> None:
        path = self.directory / f"records-{time.time_ns()}.jsonl.zst"
        self._file = open(path, "wb")
        parameters = zstandard.ZstdCompressionParameters.from_level(
            self.level, window_log=25, enable_ldm=True, write_checksum=True,
        )
        self._writer = zstandard.ZstdCompressor(compression_params=parameters).stream_writer(self._file)
        header = {
            "record_tape": 1, "fields": FIELDS, "host_pid": os.getpid(),
            "wall_clock": "unix nanoseconds, time.time_ns",
            "monotonic_clock": "nanoseconds of this host's monotonic clock, time.monotonic_ns",
        }
        self._writer.write((json.dumps(header) + "\n").encode("utf-8"))

    def append(self, origin: str, channel: str, frame: str | bytes, wall_ns: int, monotonic_ns: int) -> None:
        if isinstance(frame, bytes):
            line = json.dumps([wall_ns, monotonic_ns, origin, channel, {"base64": base64.b64encode(frame).decode("ascii")}])
            size = len(frame)
        else:
            line = json.dumps([wall_ns, monotonic_ns, origin, channel, frame], ensure_ascii=False, separators=(",", ":"))
            size = len(frame.encode("utf-8"))
        self._writer.write((line + "\n").encode("utf-8"))
        key = f"{origin}/{channel}"
        self.frames[key] = self.frames.get(key, 0) + 1
        self.raw_bytes[key] = self.raw_bytes.get(key, 0) + size

    def note(self, channel: str, text: str) -> None:
        """A record the desk writes of its own act: a connection, a request sent, a close."""
        self.append("desk", channel, text, time.time_ns(), time.monotonic_ns())

    @property
    def written_bytes(self) -> int:
        return self.closed_bytes + self._file.tell()

    def flush(self) -> bool:
        """Flush the compressed block so its records are readable, and say whether to go on."""
        marker = {"available_wall_ns": time.time_ns(), "available_monotonic_ns": time.monotonic_ns()}
        self._writer.write((json.dumps(marker) + "\n").encode("utf-8"))
        self._writer.flush(zstandard.FLUSH_BLOCK)
        self._file.flush()
        if self._file.tell() >= self.segment_bytes:
            self._close_segment()
            self._open_segment()
        free = shutil.disk_usage(self.directory).free
        return self.written_bytes < self.budget_bytes and free > self.free_floor_bytes

    def _close_segment(self) -> None:
        self._writer.flush(zstandard.FLUSH_FRAME)
        self._file.flush()
        self.closed_bytes += self._file.tell()
        self._file.close()

    def close(self) -> None:
        marker = {"available_wall_ns": time.time_ns(), "available_monotonic_ns": time.monotonic_ns()}
        self._writer.write((json.dumps(marker) + "\n").encode("utf-8"))
        self._close_segment()


def _parsed(frame: str | bytes) -> dict | None:
    if not isinstance(frame, str):
        return None
    try:
        data = json.loads(frame)
    except ValueError:
        return None
    return data if isinstance(data, dict) else None


class Legs:
    """The markets named in what arrives: the legs of requests for quote, and the markets of prints."""

    def __init__(self, window_seconds: float = 1800.0) -> None:
        self.window_seconds = window_seconds
        self.seen: dict[str, float] = {}
        self.combinations: set[str] = set()
        self.over: set[str] = set()

    def note(self, frame: str | bytes) -> None:
        """A request for quote or a print arrived: its legs and its market are being acted on."""
        data = _parsed(frame)
        if data is None:
            return
        now = time.monotonic()
        event = data.get("rfqEvent")
        if isinstance(event, dict):
            for body in event.values():
                rfq = body.get("rfq") if isinstance(body, dict) else None
                traded = body.get("trade") if isinstance(body, dict) else None
                if isinstance(traded, dict) and traded.get("symbol"):
                    self.combinations.add(str(traded["symbol"]))  # a trade on this channel is of a combination
                if isinstance(rfq, dict):
                    if rfq.get("symbol"):
                        self.combinations.add(str(rfq["symbol"]))
                    for leg in rfq.get("comboLegs") or ():
                        if isinstance(leg, dict) and leg.get("symbol"):
                            self.seen[str(leg["symbol"])] = now
        trade = data.get("trade")
        if isinstance(trade, dict) and trade.get("marketSlug"):
            self.seen[str(trade["marketSlug"])] = now

    def book(self, frame: str | bytes) -> str | None:
        """The market a book frame is of. An expired or closed market is over."""
        data = _parsed(frame)
        book = data.get("marketData") if data is not None else None
        if not (isinstance(book, dict) and book.get("marketSlug")):
            return None
        slug = str(book["marketSlug"])
        if book.get("state") in ("MARKET_STATE_EXPIRED", "MARKET_STATE_CLOSED"):
            self.over.add(slug)
        return slug

    def wanted(self) -> list[str]:
        """The markets to ask for now, the most recently named first."""
        now = time.monotonic()
        self.seen = {slug: at for slug, at in self.seen.items() if now - at < self.window_seconds}
        skip = self.combinations | self.over
        return sorted((slug for slug in self.seen if slug not in skip), key=lambda slug: -self.seen[slug])


def _connect(url: str, headers):
    signed = headers()
    signed["User-Agent"] = USER_AGENT
    return websockets.connect(
        url, additional_headers=signed, open_timeout=10.0, ping_interval=20.0, ping_timeout=20.0, max_size=1 << 26,
    )


async def receive(
    tape: RecordTape, stop: asyncio.Event, origin: str, channel: str, url: str, headers, requests,
    every: float = 0.0, hold: float = 0.0, observe=None,
) -> None:
    """Record one channel: send its subscription requests, then record every frame that arrives.

    With `every` set the channel is sampled: each connection records for `hold` seconds, and the
    next opens `every` seconds after the last one opened.
    """
    backoff = 0.5
    while not stop.is_set():
        opened = time.monotonic()
        try:
            async with _connect(url, headers) as ws:
                tape.note(f"{channel}:connected", url)
                for request in requests():
                    text = json.dumps(request)
                    await ws.send(text)
                    tape.note(f"{channel}:sent", text)
                backoff = 0.5
                while not stop.is_set() and not (every and time.monotonic() - opened >= hold):
                    try:
                        frame = await asyncio.wait_for(ws.recv(), timeout=1.0)
                    except asyncio.TimeoutError:
                        continue
                    tape.append(origin, channel, frame, time.time_ns(), time.monotonic_ns())
                    if observe is not None:
                        observe(frame)
            if every:
                tape.note(f"{channel}:closed", url)
                while not stop.is_set() and time.monotonic() - opened < every:
                    await asyncio.sleep(0.5)
        except asyncio.CancelledError:
            raise
        except Exception as exc:  # the connection dropped or was refused: record it and reconnect
            tape.note(f"{channel}:disconnected", f"{type(exc).__name__}: {exc}")
            if stop.is_set():
                break
            await asyncio.sleep(backoff)
            backoff = min(30.0, backoff * 2.0)


async def sample_books(
    tape: RecordTape, stop: asyncio.Event, origin: str, channel: str, url: str, headers, legs: Legs,
    every: float, hold: float, parallel: int = 12,
) -> None:
    """Every `every` seconds, record the books of the markets being acted on."""

    async def one(markets: list[str], pending: set[str], gate: asyncio.Semaphore) -> set[str]:
        """Record one connection's books, and return the markets that stayed silent through its hold."""
        async with gate:
            opened = time.monotonic()
            try:
                async with _connect(url, headers) as ws:
                    tape.note(f"{channel}:connected", url)
                    stamp = int(time.time() * 1000)
                    for start in range(0, len(markets), MARKETS_PER_SUBSCRIPTION):
                        text = json.dumps({"subscribe": {
                            "request_id": f"books-{start}-{stamp}", "subscription_type": 1,
                            "market_slugs": markets[start : start + MARKETS_PER_SUBSCRIPTION],
                        }})
                        await ws.send(text)
                        tape.note(f"{channel}:sent", text)
                    mine = set(markets)
                    while not stop.is_set() and mine & pending and time.monotonic() - opened < hold:
                        try:
                            frame = await asyncio.wait_for(ws.recv(), timeout=1.0)
                        except asyncio.TimeoutError:
                            continue
                        tape.append(origin, channel, frame, time.time_ns(), time.monotonic_ns())
                        pending.discard(legs.book(frame))
                    return set() if stop.is_set() else mine & pending
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                tape.note(f"{channel}:disconnected", f"{type(exc).__name__}: {exc}")
                return set()

    while not stop.is_set():
        opened = time.monotonic()
        markets = legs.wanted()
        pending = set(markets)
        gate = asyncio.Semaphore(parallel)
        await asyncio.gather(*(
            one(markets[start : start + MARKETS_PER_CONNECTION], pending, gate)
            for start in range(0, len(markets), MARKETS_PER_CONNECTION)
        ))
        tape.note(f"{channel}:closed", json.dumps({
            "asked": len(markets), "answered": len(markets) - len(pending), "silent": sorted(pending)[:40],
            "over": len(legs.over), "combinations": len(legs.combinations), "seconds": round(time.monotonic() - opened, 1),
        }))
        while not stop.is_set() and time.monotonic() - opened < every:
            await asyncio.sleep(0.5)


def channels(names: list[str], tape: RecordTape, stop: asyncio.Event) -> list:
    """The coroutine of each channel asked for."""
    credentials = load_credentials()
    now_ms = lambda: int(time.time() * 1000)
    legs = Legs()
    pmus_markets = lambda: credentials.pmus.sign_headers("GET", "/v1/ws/markets")
    out = []
    for spec in names:
        name, _, sampling = spec.partition("@")
        every, _, hold = sampling.partition(":")
        sampled = (float(every), float(hold)) if sampling else (0.0, 0.0)
        if name.startswith("pmus-") and credentials.pmus is None:
            raise SystemExit(f"{name} needs the Polymarket US key")
        if name.startswith("kalshi-") and credentials.kalshi is None:
            raise SystemExit(f"{name} needs the Kalshi key")
        if name == "pmus-rfq":
            out.append(receive(
                tape, stop, "polymarket-us", "ws/private:rfq", PMUS_WS_PRIVATE,
                lambda: credentials.pmus.sign_headers("GET", "/v1/ws/private"),
                lambda: [{"subscribe": {"requestId": f"rfq-{now_ms()}", "subscriptionType": "SUBSCRIPTION_TYPE_RFQ"}}],
                *sampled, legs.note,
            ))
        elif name == "pmus-trades":
            out.append(receive(
                tape, stop, "polymarket-us", "ws/markets:trades", PMUS_WS_MARKETS, pmus_markets,
                lambda: [{"subscribe": {"request_id": f"trades-{now_ms()}", "subscription_type": 3, "market_slugs": []}}],
                *sampled, legs.note,
            ))
        elif name == "pmus-leg-books":
            if not sampling:
                raise SystemExit("pmus-leg-books is sampled: name it pmus-leg-books@every:hold")
            out.append(sample_books(
                tape, stop, "polymarket-us", "ws/markets:leg-books", PMUS_WS_MARKETS, pmus_markets, legs, *sampled,
            ))
        elif name == "pmus-books":
            out.append(receive(
                tape, stop, "polymarket-us", "ws/markets:books", PMUS_WS_MARKETS, pmus_markets,
                lambda: [{"subscribe": {"request_id": f"books-{now_ms()}", "subscription_type": 1, "market_slugs": []}}],
                *sampled,
            ))
        elif name.startswith("kalshi-"):
            feed = name.removeprefix("kalshi-")
            out.append(receive(
                tape, stop, "kalshi", f"ws/v2:{feed}", KALSHI_WS,
                lambda: credentials.kalshi.sign_headers("GET", "/trade-api/ws/v2"),
                lambda feed=feed: [{"id": 1, "cmd": "subscribe", "params": {"channels": [feed]}}],
                *sampled,
            ))
        else:
            raise SystemExit(f"no channel named {name!r}")
    return out


async def capture(args: argparse.Namespace) -> None:
    tape = RecordTape(
        args.dir, budget_bytes=args.budget_mb << 20, free_floor_bytes=args.free_floor_mb << 20, level=args.level,
    )
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for signum in (signal.SIGTERM, signal.SIGINT):
        loop.add_signal_handler(signum, stop.set)
    tasks = [asyncio.create_task(channel) for channel in channels(args.channels.split(","), tape, stop)]
    started = time.monotonic()
    last_report = started
    try:
        while not stop.is_set():
            await asyncio.sleep(args.flush_seconds)
            if not tape.flush():
                print("stopping: the budget is written or the volume's free space reached the floor", flush=True)
                stop.set()
            now = time.monotonic()
            if args.seconds and now - started >= args.seconds:
                stop.set()
            if now - last_report >= args.report_seconds or stop.is_set():
                last_report = now
                free = shutil.disk_usage(args.dir).free
                parts = ", ".join(
                    f"{key.removeprefix('polymarket-us/')}: {tape.frames[key]} frames {tape.raw_bytes[key] / 1e6:.1f} MB"
                    for key in sorted(tape.frames) if not key.startswith("desk/")
                )
                print(
                    f"{now - started:8.0f} s  on disk {tape.written_bytes / 1e6:.2f} MB  free {free / 1e9:.2f} GB  {parts}",
                    flush=True,
                )
    finally:
        stop.set()
        for task in tasks:
            task.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)
        tape.close()
        print(f"closed: {tape.written_bytes / 1e6:.2f} MB under {args.dir}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Write the record tape from live channels, within a budget of bytes.")
    parser.add_argument("--dir", type=Path, default=Path("data/records"))
    parser.add_argument("--channels", default="pmus-rfq,pmus-trades,pmus-leg-books@120:20")
    parser.add_argument("--budget-mb", type=int, default=600, help="stop after writing this many megabytes")
    parser.add_argument("--free-floor-mb", type=int, default=600, help="stop when the volume has this little free")
    parser.add_argument("--level", type=int, default=19, help="zstd level")
    parser.add_argument("--flush-seconds", type=float, default=5.0)
    parser.add_argument("--report-seconds", type=float, default=60.0)
    parser.add_argument("--seconds", type=float, default=0.0, help="stop after this long; 0 runs to the budget")
    asyncio.run(capture(parser.parse_args()))


if __name__ == "__main__":
    main()
