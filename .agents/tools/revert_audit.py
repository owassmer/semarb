"""Measure what a revert removed and which of it touches the s1-lab runtime.

Usage: revert_audit.py BEFORE KEPT [AFTER] [--files]
  BEFORE  the last commit before the reverted work (its tree is what the revert restored)
  KEPT    the last commit of the reverted work
  AFTER   the revert itself (default HEAD)

Prints, read-only:
  1. whether AFTER's tree equals BEFORE's tree
  2. per-file line counts of what the revert removed (KEPT relative to AFTER)
  3. every line of KEPT's Python that names the s1lab package
  4. for each module that names s1lab, every other file of KEPT that imports it

With --files, only 1 and 2.
"""

from __future__ import annotations

import subprocess
import sys


def git(*args: str) -> str:
    return subprocess.run(("git", *args), check=True, capture_output=True, text=True).stdout


def main() -> None:
    args = [arg for arg in sys.argv[1:] if arg != "--files"]
    before, kept = args[0], args[1]
    after = args[2] if len(args) > 2 else "HEAD"

    same = git("rev-parse", f"{before}^{{tree}}") == git("rev-parse", f"{after}^{{tree}}")
    print(f"## 1. tree({after}) == tree({before}): {same}")

    print(f"\n## 2. removed by the revert: {kept} relative to {after} (added, deleted, path)")
    numstat = git("diff", "--numstat", after, kept)
    status = dict(
        (line.split("\t")[-1], line.split("\t")[0])
        for line in git("diff", "--name-status", after, kept).splitlines()
    )
    total_added = total_deleted = 0
    for line in numstat.splitlines():
        added, deleted, path = line.split("\t")
        if added != "-":
            total_added += int(added)
            total_deleted += int(deleted)
        print(f"{status.get(path, '?')}\t+{added}\t-{deleted}\t{path}")
    print(f"total\t+{total_added}\t-{total_deleted}\t{len(numstat.splitlines())} files")

    if "--files" in sys.argv:
        return

    print(f"\n## 3. lines of {kept} that name s1lab")
    hits = subprocess.run(
        ("git", "grep", "-n", "-w", "s1lab", kept, "--", "*.py"), capture_output=True, text=True,
    ).stdout
    wired = []
    for line in hits.splitlines():
        _, path, lineno, text = line.split(":", 3)
        print(f"{path}:{lineno}: {text.strip()}")
        if path not in wired:
            wired.append(path)

    print("\n## 4. importers of each module that names s1lab")
    for path in wired:
        if not path.startswith("semarb/"):
            continue
        module = path[:-3].replace("/", ".")
        leaf = module.rsplit(".", 1)[-1]
        found = subprocess.run(
            ("git", "grep", "-n", "-w", leaf, kept, "--", "*.py", "*.md", "*.lean"),
            capture_output=True, text=True,
        ).stdout
        print(f"\n{module}")
        for line in found.splitlines():
            _, other, lineno, text = line.split(":", 3)
            if other != path:
                print(f"  {other}:{lineno}: {text.strip()}")


if __name__ == "__main__":
    main()
