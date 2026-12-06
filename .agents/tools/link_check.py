"""Check the relative links of a Markdown document.

Usage: link_check.py FILE.md

Prints every relative link whose target is absent on disk, and ends with the word count. A link
target is the text after `](` up to the next `)`, `#`, or space. The register of a document is a
question of meaning and is put to the decision model (the `judge` tool), one block at a time.
"""

from __future__ import annotations

import sys
from pathlib import Path


def targets(line: str) -> list[str]:
    found = []
    start = line.find("](")
    while start != -1:
        rest = line[start + 2 :]
        end = min((i for i in (rest.find(")"), rest.find("#"), rest.find(" ")) if i != -1), default=len(rest))
        if end:
            found.append(rest[:end])
        start = line.find("](", start + 2)
    return found


def main() -> None:
    path = Path(sys.argv[1]).resolve()
    text = path.read_text(encoding="utf-8")
    missing = 0
    for number, line in enumerate(text.splitlines(), 1):
        for target in targets(line):
            if "://" in target:
                continue
            if not (path.parent / target).exists():
                missing += 1
                print(f"{number}: missing link target {target}")
    print(f"{len(text.split())} words, {missing} missing links")


if __name__ == "__main__":
    main()
