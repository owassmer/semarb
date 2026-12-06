"""Print, for each relation of the ontology, the laws that read it, from Lean's own printout.

Usage: schema_reach.py

Reads tests/fixtures/ontology_schema.json, which lean/tools/export_schema.py writes. A relation
with an empty list is read by none of the laws named there.
"""

from __future__ import annotations

import json
from pathlib import Path


def main() -> None:
    fixture = json.loads((Path(__file__).resolve().parents[2] / "tests" / "fixtures" / "ontology_schema.json").read_text(encoding="utf-8"))
    printout = fixture["printout"]
    print(f"laws: {', '.join(fixture['laws'])}")
    print(f"{len(printout['types'])} types, {len(printout['relations'])} relations, {len(printout['entries'])} mechanisms")
    for relation, (kind, codomain) in printout["relations"].items():
        readers = printout["reach"][relation]
        print(f"  {relation:12s} {kind:10s} -> {json.dumps(codomain):38s} read by {len(readers)}: {', '.join(readers)}")
    for mechanism, tree in printout["entries"].items():
        print(f"  {mechanism:10s} writes {json.dumps(tree)}")


if __name__ == "__main__":
    main()
