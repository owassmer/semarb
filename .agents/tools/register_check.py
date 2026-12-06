"""Check a Markdown document's register and its local links.

Usage: register_check.py FILE.md

Prints every line that carries a word of negation or obligation (the document is written in
the positive, indicative register), with the word, and every relative link whose target is
absent on disk. Ends with the word count.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

WORDS = re.compile(
    r"\b(not|never|no|without|cannot|unless|instead|rather|nobody|must|should|until|don't|avoid)\b", re.I,
)
LINK = re.compile(r"\]\(([^)#\s]+)")


def main() -> None:
    path = Path(sys.argv[1]).resolve()
    text = path.read_text(encoding="utf-8")
    flagged = missing = 0
    for number, line in enumerate(text.splitlines(), 1):
        for match in WORDS.finditer(line):
            flagged += 1
            start = max(0, match.start() - 60)
            print(f"{number}: [{match.group(0)}] ...{line[start:match.end() + 60]}...")
        for target in LINK.findall(line):
            if "://" in target:
                continue
            if not (path.parent / target).exists():
                missing += 1
                print(f"{number}: missing link target {target}")
    print(f"{len(text.split())} words, {flagged} flagged, {missing} missing links")


if __name__ == "__main__":
    main()
