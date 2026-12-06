"""List the record types a Python tree declares.

Usage: signature_inventory.py DIR             every class under DIR that is a dataclass, an Enum or a
                                              Protocol, with its field or member names
       signature_inventory.py DIR --names     the same, names and field counts only, one line a module

Read-only, from Python's own parser. The types the Lean declares are printed by Lean itself:
lean/tools/export_schema.py writes them to tests/fixtures/ontology_schema.json.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path


def python(directory: Path, names_only: bool) -> None:
    total = 0
    for path in sorted(directory.rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        found = []
        for node in tree.body:
            if not isinstance(node, ast.ClassDef):
                continue
            decorators = {ast.unparse(d).split("(")[0].split(".")[-1] for d in node.decorator_list}
            bases = {ast.unparse(b).split(".")[-1].split("[")[0] for b in node.bases}
            kind = ("dataclass" if "dataclass" in decorators else
                    "enum" if bases & {"Enum", "IntEnum", "IntFlag", "StrEnum", "Flag"} else
                    "protocol" if "Protocol" in bases else None)
            if kind is None:
                continue
            members = [
                (item.target.id if isinstance(item, ast.AnnAssign) else item.targets[0].id)
                for item in node.body
                if (isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name))
                or (kind == "enum" and isinstance(item, ast.Assign) and isinstance(item.targets[0], ast.Name))
            ]
            if kind == "protocol":
                members = [item.name for item in node.body if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef))]
            found.append((kind, node.name, members))
        if not found:
            continue
        total += len(found)
        if names_only:
            print(f"{path}: " + "; ".join(f"{name}({len(members)})" for _, name, members in found))
        else:
            print(f"{path}: {len(found)}")
            for kind, name, members in found:
                print(f"  {kind} {name}: {', '.join(members) or '-'}")
    print(f"\n{total} types")


def main() -> None:
    arguments = [a for a in sys.argv[1:] if a not in ("python", "--names")]
    python(Path(arguments[0]), "--names" in sys.argv)


if __name__ == "__main__":
    main()
