"""List every line of the working tree's source that contains one of the given strings.

Usage: grep_tree.py STRING [STRING ...]

Covers tracked and untracked Python, Lean, TOML and Markdown under the package,
tests, docs, lean and the repository root's project files. Session transcripts,
review dumps and local audit notes are evidence about past work and are left out.
"""

from __future__ import annotations

import subprocess
import sys

SCOPE = (
    "semarb", "tests", "lean/SemArb", "docs/*.md", "README.md", "AGENTS.md", "ARCHITECTURE_SPEC.md",
    "pyproject.toml", "requirements.txt", "requirements-dev.txt", ".agents", "benchmarks", "scripts",
)


def main() -> None:
    patterns = [arg for word in sys.argv[1:] for arg in ("-e", word)]
    found = subprocess.run(
        ("git", "grep", "-n", "-F", "--untracked", *patterns, "--", *SCOPE),
        capture_output=True, text=True,
    ).stdout
    lines = found.splitlines()
    print(f"{len(lines)} lines")
    for line in lines:
        path, lineno, text = line.split(":", 2)
        print(f"{path}:{lineno}: {text.strip()[:220]}")


if __name__ == "__main__":
    main()
