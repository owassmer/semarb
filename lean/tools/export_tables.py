"""Evaluate the finite tables of SemArb/Epistemic.lean with Lean and print them as JSON.

    python lean/tools/export_tables.py /path/to/bin/lean > tests/fixtures/lean_tables.json

The N4 / B3Subset / V5 part of Epistemic.lean needs no Mathlib once ``Fintype``
is dropped from its deriving clauses, so a bare Lean 4 toolchain is enough.
Lean first checks that part (including every ``q5_*`` congruence theorem) and
then evaluates each operator on every argument tuple.  A file that does not
compile produces no tables.

Orderings: N4 = uGap, top, bot, kRule; V5 = top, bot, U, D, K; subsets by mask
``hasT + 2 hasF + 4 hasDisp`` from 0 to 7.  Tables are flattened with the first
argument outermost.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

EVAL = r"""
open SemArb
def n4s : List N4 := [.uGap, .top, .bot, .kRule]
def n4n : N4 → String
  | .uGap => "uGap" | .top => "top" | .bot => "bot" | .kRule => "kRule"
def v5s : List V5 := [.top, .bot, .U, .D, .K]
def v5n : V5 → String
  | .top => "top" | .bot => "bot" | .U => "U" | .D => "D" | .K => "K"
def bs : List Bool := [false, true]
def subs : List B3Subset := bs.bind fun d => bs.bind fun f => bs.map fun t => ⟨t, f, d⟩
def mask (s : B3Subset) : String :=
  toString ((if s.hasT then 1 else 0) + (if s.hasF then 2 else 0) + (if s.hasDisp then 4 else 0))
def row (name : String) (xs : List String) : IO Unit :=
  IO.println (name ++ ":" ++ String.intercalate "," xs)
#eval row "op_norm" (n4s.bind fun x => n4s.map fun y => n4n (N4.opNorm x y))
#eval row "override" (n4s.bind fun x => n4s.map fun y => n4n (N4.override x y))
#eval row "guard_true" (n4s.map fun c => n4n (N4.guard true c))
#eval row "guard_false" (n4s.map fun c => n4n (N4.guard false c))
#eval row "q5" (subs.map fun s => v5n (q5 s))
#eval row "neg5" (v5s.map fun x => v5n (V5.neg5 x))
#eval row "and5" (v5s.bind fun x => v5s.map fun y => v5n (V5.and5 x y))
#eval row "or5" (v5s.bind fun x => v5s.map fun y => v5n (V5.or5 x y))
#eval row "kand5" (v5s.bind fun x => v5s.map fun y => v5n (V5.kand5 x y))
#eval row "if5" (v5s.bind fun c => v5s.bind fun t => v5s.map fun e => v5n (V5.if5 c t e))
#eval row "negM" (subs.map fun s => mask (B3Subset.negM s))
#eval row "andM" (subs.bind fun a => subs.map fun b => mask (B3Subset.andM a b))
#eval row "orM" (subs.bind fun a => subs.map fun b => mask (B3Subset.orM a b))
#eval row "kandM" (subs.bind fun a => subs.map fun b => mask (B3Subset.kand a b))
#eval row "ifM" (subs.bind fun c => subs.bind fun t => subs.map fun e => mask (B3Subset.ifM c t e))
"""


def main() -> None:
    lean = sys.argv[1]
    source_path = pathlib.Path(__file__).resolve().parents[1] / "SemArb" / "Epistemic.lean"
    source = source_path.read_text()
    start = source.index("namespace SemArb")
    stop = source.index("/-- Closed interval")
    program = source[start:stop].replace(", Fintype", "") + "\nend SemArb\n" + EVAL
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "Tables.lean"
        path.write_text(program)
        result = subprocess.run([lean, str(path)], capture_output=True, text=True)
    if result.returncode != 0:
        sys.exit(f"Lean rejected Epistemic.lean:\n{result.stdout}{result.stderr}")
    tables = {}
    for line in result.stdout.splitlines():
        name, _, values = line.partition(":")
        tables[name] = values.split(",")
    version = subprocess.run([lean, "--version"], capture_output=True, text=True).stdout.strip()
    header = {
        "source": "lean/SemArb/Epistemic.lean",
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "lean": version,
    }
    lines = [f" {json.dumps(key)}: {json.dumps(value)}," for key, value in header.items()]
    rows = [f"  {json.dumps(name)}: {json.dumps(values)}" for name, values in tables.items()]
    sys.stdout.write("{\n" + "\n".join(lines) + '\n "tables": {\n' + ",\n".join(rows) + "\n }\n}\n")


if __name__ == "__main__":
    main()
