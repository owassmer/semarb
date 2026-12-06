"""List the types a tree declares: the sorts of the Lean development and the record types of the Python.

Usage: signature_inventory.py lean DIR        every structure, inductive and class in DIR/*.lean, with
                                              its parameters and the names of its fields or constructors
       signature_inventory.py python DIR      every class under DIR that is a dataclass, an Enum or a
                                              Protocol, with its field or member names
       signature_inventory.py python DIR --names
                                              the same, names and field counts only, one line a module

Read-only. A Lean declaration is read up to its first blank line; a field is a line of the form
`name : type` (or `| name` for a constructor) inside it.
"""

from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

LEAN_HEAD = re.compile(r"^(?:noncomputable\s+)?(structure|inductive|class)\s+(\S+)(.*)$")
LEAN_FIELD = re.compile(r"^\s+(?:\|\s*)?([A-Za-z_][\w']*)\b\s*(?::|$|\(|\{)")


def lean(directory: Path) -> None:
    total = 0
    for path in sorted(directory.glob("*.lean")):
        lines = path.read_text(encoding="utf-8").splitlines()
        found = []
        i = 0
        while i < len(lines):
            head = LEAN_HEAD.match(lines[i])
            if head:
                kind, name, rest = head.groups()
                fields = []
                j = i + 1
                while j < len(lines) and lines[j].strip() and not LEAN_HEAD.match(lines[j]):
                    field = LEAN_FIELD.match(lines[j])
                    if field and field.group(1) not in ("where", "deriving", "extends"):
                        fields.append(field.group(1))
                    j += 1
                params = rest.split(" where")[0].split(":=")[0].strip()
                found.append(f"  {kind} {name} {params[:90]}\n      {', '.join(fields) or '-'}")
                i = j
            else:
                i += 1
        if found:
            total += len(found)
            print(f"{path.name}: {len(found)}")
            print("\n".join(found))
    print(f"\n{total} declarations")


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
    mode, directory = sys.argv[1], Path(sys.argv[2])
    if mode == "lean":
        lean(directory)
    else:
        python(directory, "--names" in sys.argv)


if __name__ == "__main__":
    main()
