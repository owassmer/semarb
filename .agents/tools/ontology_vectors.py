"""Print what the Python laws give on each world of semarb/ontology/instances.vectors().

Usage: ontology_vectors.py [WORLD_INDEX]

For each world: its name, the number of facts and occurrences, and each query with the Python
answer. With tests/fixtures/ontology_schema.json holding Lean's answers, each line also says
whether the two agree. Read-only.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

from semarb.ontology import instances
from semarb.ontology.amounts import evaluate


def main() -> None:
    only = int(sys.argv[1]) if len(sys.argv) > 1 else None
    fixture = json.loads((Path(__file__).resolve().parents[2] / "tests" / "fixtures" / "ontology_schema.json").read_text(encoding="utf-8"))
    computed = fixture.get("computed", {})
    vectors = instances.vectors()
    if only is None:
        for index, (expr, inputs) in enumerate(vectors["amounts"]):
            value = evaluate(expr, lambda i: inputs[i] if i < len(inputs) else None)
            shown = None if value is None else f"{value.numerator}/{value.denominator}"
            lean = computed.get("amount", {}).get(str(index), "?")
            print(f"amount {index}: {shown}  lean {lean}  {'same' if lean == shown else 'DIFFERENT' if lean != '?' else ''}")
    for index, vector in enumerate(vectors["worlds"]):
        if only is not None and index != only:
            continue
        print(f"world {index}: {vector['name']} ({len(vector['facts'])} facts, {len(vector['occurrences'])} occurrences)")
        for q, query in enumerate(vector["queries"]):
            value = instances.answer(vector, query)
            lean = computed.get("answer", {}).get(f"{index}.{q}", "?")
            verdict = "" if lean == "?" else "same" if lean == value else f"DIFFERENT, lean: {json.dumps(lean)}"
            print(f"  {q} {query[0]}: {json.dumps(value)}  {verdict}")


if __name__ == "__main__":
    main()
