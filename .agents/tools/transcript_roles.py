"""Print every section of the named roles from a Codex conversation transcript, whole and in order.

Usage: transcript_roles.py TRANSCRIPT ROLE [ROLE ...] [--from N] [--to M]

A transcript is Markdown whose sections open with `## User`, `## Assistant`, `## Reasoning` or
`## Activity` at the start of a line. A section runs to the next such heading. Every section of
the named roles is printed in full with its ordinal and first line number; nothing inside a
section is cut. `--from` and `--to` select sections by ordinal among those of the named roles
(1-based, inclusive), so a long role can be read in consecutive whole parts. The last line gives
the count and characters of every role in the file.
"""

from __future__ import annotations

import sys
from pathlib import Path

ROLES = ("User", "Assistant", "Reasoning", "Activity")


def main() -> None:
    args = sys.argv[1:]
    first, last = 1, None
    for flag in ("--from", "--to"):
        if flag in args:
            i = args.index(flag)
            value = int(args[i + 1])
            del args[i:i + 2]
            if flag == "--from":
                first = value
            else:
                last = value
    path, wanted = Path(args[0]), set(args[1:])
    sections: list[tuple[str, int, list[str]]] = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("## ") and line[3:].strip() in ROLES:
            sections.append((line[3:].strip(), number, []))
        elif sections:
            sections[-1][2].append(line)
    totals = {role: [0, 0] for role in ROLES}
    ordinal = 0
    for role, number, body in sections:
        text = "\n".join(body).strip("\n")
        totals[role][0] += 1
        totals[role][1] += len(text)
        if role in wanted:
            ordinal += 1
            if ordinal >= first and (last is None or ordinal <= last):
                print(f"=== {role} {ordinal} (line {number}, {len(text):,} characters)")
                print(text)
                print()
    print("; ".join(f"{role}: {count:,} sections, {size:,} characters" for role, (count, size) in totals.items()))


if __name__ == "__main__":
    main()
