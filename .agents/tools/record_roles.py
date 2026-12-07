"""Print every message of the named writers from a reground record of a conversation, whole and in order.

Usage: record_roles.py RECORD WRITER [WRITER ...]

A record is Markdown whose messages open with a line `### <time> · <WRITER> [<entry id>]`. A message
runs to the next such line. WRITER is matched against the start of the text after the dot, so
`USER` selects the user's messages and `SIDE CHAT` every side chat's. Nothing inside a message is
cut. The last line gives the count and characters of each writer in the file.
"""

from __future__ import annotations

import sys
from pathlib import Path


def main() -> None:
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    path, wanted = Path(sys.argv[1]), tuple(sys.argv[2:])
    messages: list[tuple[str, str, list[str]]] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        head, dot, rest = line.partition(" · ")
        if line.startswith("### ") and dot:
            messages.append((head[4:], rest, []))
        elif messages:
            messages[-1][2].append(line)
    totals: dict[str, list[int]] = {}
    for time, rest, body in messages:
        text = "\n".join(body).strip("\n")
        writer = rest.split(" [")[0].split(",")[0].split(" (")[0]
        count = totals.setdefault(writer, [0, 0])
        count[0] += 1
        count[1] += len(text)
        if rest.startswith(wanted):
            print(f"=== {time} · {rest} ({len(text):,} characters)")
            print(text)
            print()
    print("; ".join(f"{writer}: {count:,} messages, {size:,} characters" for writer, (count, size) in totals.items()))


if __name__ == "__main__":
    main()
