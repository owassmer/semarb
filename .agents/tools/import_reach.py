"""Which modules of each semarb package the live entry points load, and which they leave unloaded.

Usage: import_reach.py [ENTRY_MODULE ...]

Imports the entry modules (default: the executor and the decision replay) in a fresh interpreter
state and reports, per package under semarb/, the modules that ended up in sys.modules and the
modules on disk that did not. A package whose __init__ imports its own submodules loads them all as
soon as anything touches the package, so the report also lists, for each loaded module, one importer
outside its own package when there is one: a module with no outside importer is loaded only because
its package was.
"""

from __future__ import annotations

import ast
import importlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ENTRIES = ("semarb.live.universal_executor", "semarb.live.decision_replay")


def module_name(path: Path) -> str:
    parts = path.relative_to(ROOT).with_suffix("").parts
    return ".".join(parts[:-1] if parts[-1] == "__init__" else parts)


def imports_of(path: Path) -> set[str]:
    found: set[str] = set()
    package = module_name(path) if path.name == "__init__.py" else module_name(path).rpartition(".")[0]
    for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(node, ast.Import):
            found.update(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            base = node.module or ""
            if node.level:
                anchor = package.split(".")[: len(package.split(".")) - node.level + 1]
                base = ".".join((*anchor, base)) if base else ".".join(anchor)
            found.add(base)
            found.update(f"{base}.{alias.name}" for alias in node.names)
    return found


def main() -> None:
    sys.path.insert(0, str(ROOT))
    entries = tuple(sys.argv[1:]) or ENTRIES
    for entry in entries:
        importlib.import_module(entry)
    files = {module_name(p): p for p in sorted((ROOT / "semarb").rglob("*.py")) if p.name != "__init__.py"}
    importers: dict[str, list[str]] = {name: [] for name in files}
    for name, path in {**files, **{module_name(p): p for p in (ROOT / "semarb").rglob("__init__.py")}}.items():
        if name not in sys.modules:
            continue
        for target in imports_of(path):
            if target in importers and target.rpartition(".")[0] != (name if path.name == "__init__.py" else name.rpartition(".")[0]):
                importers[target].append(name)
    packages: dict[str, list[str]] = {}
    for name in files:
        packages.setdefault(name.rpartition(".")[0], []).append(name)
    print(f"entries: {', '.join(entries)}")
    for package, names in sorted(packages.items()):
        loaded = [n for n in names if n in sys.modules]
        outside = [n for n in loaded if importers[n]]
        print(f"\n{package}: {len(loaded)} of {len(names)} loaded, {len(outside)} imported from outside the package")
        for n in names:
            state = "unloaded" if n not in sys.modules else (
                f"imported by {sorted(importers[n])[0]}" + (f" and {len(importers[n]) - 1} more" if len(importers[n]) > 1 else "")
                if importers[n] else "loaded with its package only")
            print(f"  {n.rpartition('.')[2]:28s} {state}")


if __name__ == "__main__":
    main()
