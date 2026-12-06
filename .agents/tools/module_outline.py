"""Print what each named Python module is: its docstring and its top-level definitions.

Usage: module_outline.py FILE.py [FILE.py ...]

For each file: line count, the module docstring whole, the modules it imports from this
repository, and every top-level class and function by name. Read-only.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path


def main() -> None:
    for name in sys.argv[1:]:
        path = Path(name)
        source = path.read_text(encoding="utf-8")
        tree = ast.parse(source)
        print(f"=== {path} ({len(source.splitlines())} lines)")
        print((ast.get_docstring(tree) or "(no module docstring)").strip())
        local = sorted({
            node.module for node in ast.walk(tree)
            if isinstance(node, ast.ImportFrom) and node.module and node.module.split(".")[0] in ("semarb", "tests", "benchmarks")
        })
        print("imports:", ", ".join(local) or "-")
        names = [
            ("class " if isinstance(node, ast.ClassDef) else "def ") + node.name
            for node in tree.body if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef))
        ]
        print("defines:", "; ".join(names) or "-")
        print()


if __name__ == "__main__":
    main()
