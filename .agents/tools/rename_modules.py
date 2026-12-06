"""Rename modules and carry every reference to them, in one pass.

Usage: rename_modules.py [--dry-run] OLD_PATH=NEW_PATH [OLD_PATH=NEW_PATH ...]

Each pair names a tracked file by its path from the repository root. The file is moved with
`git mv`, and in every tracked text file (Python, Lean, Markdown, TOML, shell, plist, text) four
spellings of the old name are replaced by the new one, longest name first:

  the path                    semarb/growth/old.py        tests/test_old.py     lean/SemArb/Old.lean
  the dotted module           semarb.growth.old           tests.test_old        SemArb.Old
  the file name               old.py                      test_old.py           Old.lean
  the bare module name        old                         test_old              Old

A bare name is replaced only where it stands as a whole identifier (so `old` inside `an_old_name`
is left alone). Every replaced line is printed with its file and number, so the bare-name sites can
be read. With --dry-run nothing is moved or written. The last lines list any old bare name still
present in a tracked text file.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

TEXT = {".py", ".lean", ".md", ".toml", ".sh", ".plist", ".txt", ".cfg"}
ROOTS = ("lean/",)  # a module's dotted name starts below these


def dotted(path: str) -> str:
    stem = path.rsplit(".", 1)[0]
    for root in ROOTS:
        if stem.startswith(root):
            stem = stem[len(root):]
    return stem.replace("/", ".")


def forms(old: str, new: str) -> list[tuple[re.Pattern[str], str]]:
    old_name, new_name = old.rsplit("/", 1)[-1], new.rsplit("/", 1)[-1]
    old_stem, new_stem = old_name.rsplit(".", 1)[0], new_name.rsplit(".", 1)[0]
    return [
        (re.compile(re.escape(old)), new),
        (re.compile(rf"(?<![\w.]){re.escape(dotted(old))}(?!\w)"), dotted(new)),
        (re.compile(rf"(?<!\w){re.escape(old_name)}(?!\w)"), new_name),
        (re.compile(rf"(?<!\w){re.escape(old_stem)}(?!\w)"), new_stem),
    ]


def main() -> None:
    args = sys.argv[1:]
    dry = "--dry-run" in args
    pairs = sorted((tuple(a.split("=", 1)) for a in args if "=" in a), key=lambda p: -len(p[0]))
    tracked = subprocess.run(("git", "ls-files"), check=True, capture_output=True, text=True).stdout.splitlines()
    for old, new in pairs:
        if old not in tracked:
            raise SystemExit(f"{old} is not a tracked file")
        if Path(new).exists():
            raise SystemExit(f"{new} exists")
    rules = [rule for old, new in pairs for rule in forms(old, new)]
    moved = dict(pairs)
    total = 0
    for name in tracked:
        path = Path(name)
        if path.suffix not in TEXT or not path.is_file():
            continue
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        changed = False
        for i, line in enumerate(lines):
            out = line
            for pattern, replacement in rules:
                out = pattern.sub(replacement, out)
            if out != line:
                changed = True
                total += 1
                print(f"{moved.get(name, name)}:{i + 1}: {out.strip()[:200]}")
                lines[i] = out
        if changed and not dry:
            path.write_text("".join(lines), encoding="utf-8")
    if not dry:
        for old, new in pairs:
            Path(new).parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(("git", "mv", old, new), check=True)
    print(f"\n{len(pairs)} modules {'would be ' if dry else ''}renamed, {total} lines rewritten")
    stems = [old.rsplit("/", 1)[-1].rsplit(".", 1)[0] for old, _ in pairs]
    left = subprocess.run(
        ("git", "grep", "-n", "-w", *(arg for stem in stems for arg in ("-e", stem)), "--",
         *(f"*{suffix}" for suffix in sorted(TEXT))),
        capture_output=True, text=True,
    ).stdout.splitlines()
    print(f"{len(left)} lines still carry an old name" + (":" if left else ""))
    for line in left:
        print("  " + line[:220])


if __name__ == "__main__":
    main()
