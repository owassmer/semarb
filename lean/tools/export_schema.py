"""Have Lean print the schema declared in SemArb/Ontology.lean, and write it as JSON.

    python lean/tools/export_schema.py /path/to/bin/lake tests/fixtures/ontology_schema.json

Run `lake build` first: Lean reads the compiled module. For every structure Lean prints each
field with its type, and for every inductive each constructor with its arguments, taken from the
environment and so exactly as declared. Lean also evaluates three functions on finite inputs:
`Occurrence.change` on every occurrence, `Stratum.flowsTo` on every pair of strata, and
`Expr.eval` on a battery of expressions over a grid of inputs. The Python package
`semarb/ontology` is checked against all of it by tests/test_ontology_schema.py.

A type is printed as a JSON tree read off Lean's own term: a name, or a list of a head and its
arguments. `["ref", "Party"]` is the schema's type `Party`, and `["fun", a, ..., r]` is a relation
from `a, ...` to `r`. An expression is a JSON tree of the same shape. Rationals are `num/den`.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

STRUCTURES = [
    "Schema", "Instant", "Report", "Determination", "Trade", "Fill", "Posting", "Transition",
    "InterestChange", "Action", "Record", "Scope", "Evidence", "JointBound", "Constraint", "Law",
]
INDUCTIVES = [
    "LegalRelation", "Change", "Occurrence", "Rounding", "Expr", "Stratum", "Force", "Reading",
    "OrderState", "TransferState", "ActionKind", "Proposition",
]

PROGRAM = r"""
import SemArb.Ontology
open Lean Meta

def js (s : String) : String := "\"" ++ s ++ "\""
def jl (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
def short (n : Name) : String := (toString n).replace "SemArb.Ontology." ""

/-- A type, as a JSON tree read off the term. -/
partial def tree (e : Expr) : MetaM String := do
  match e with
  | .sort .zero => return js "Prop"
  | .sort _ => return js "Type"
  | .fvar id => return js (toString (← id.getUserName))
  | .proj s i _ =>
    let env ← getEnv
    return jl [js "ref", js (toString (getStructureFields env s)[i]!)]
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const n _ =>
      if n.getPrefix == ``SemArb.Ontology.Schema then
        return jl [js "ref", js n.getString!]
      else if args.isEmpty then
        return js (short n)
      else
        return jl (js (short n) :: (← args.toList.mapM tree))
    | _ => throwError "unreadable type {e}"

/-- A field's type: a tree, or `["fun", argument, ..., result]` for a relation. -/
def fieldTree (ty : Expr) : MetaM String :=
  forallTelescope ty fun xs res => do
    if xs.isEmpty then
      tree res
    else
      let doms ← xs.toList.mapM fun x => do tree (← inferType x)
      return jl (js "fun" :: doms ++ [← tree res])

def structures : List Name := [STRUCTURES]
def inductives : List Name := [INDUCTIVES]

#eval show MetaM Unit from do
  let env ← getEnv
  for n in structures do
    let some info := getStructureInfo? env n | throwError "not a structure: {n}"
    let .inductInfo ind ← getConstInfo n | throwError "not an inductive: {n}"
    for f in info.fieldNames do
      let some proj := getProjFnForField? env n f | throwError "no projection for {n}.{f}"
      let pinfo ← getConstInfo proj
      let ty ← forallBoundedTelescope pinfo.type (some (ind.numParams + 1)) fun _ body =>
        fieldTree body
      IO.println s!"field\t{n}\t{f}\t{ty}"
  for n in inductives do
    let .inductInfo ind ← getConstInfo n | throwError "not an inductive: {n}"
    for c in ind.ctors do
      let cinfo ← getConstInfo c
      let args ← forallTelescope cinfo.type fun xs _ => do
        let mut out : Array String := #[]
        for x in xs[ind.numParams:] do
          let decl ← x.fvarId!.getDecl
          out := out.push (jl [js (toString decl.userName), ← tree decl.type])
        return out
      IO.println s!"ctor\t{n}\t{c}\t{jl args.toList}"

open SemArb.Ontology

def occurrences : List Occurrence :=
  [.report, .determination, .trade, .posting, .transition, .action, .sourceVersion,
   .agreementChange, .arrival, .derivation]
def strata : List Stratum := [.recordObs, .corpusDecl, .defEq, .normConseq, .queryHyp]

#eval show IO Unit from do
  for o in occurrences do
    IO.println s!"change\t{repr o}\t{repr o.change}"
  for a in strata do
    for b in strata do
      IO.println s!"flows\t{repr a}\t{repr b}\t{decide (a.flowsTo b)}"

def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"

def roundName : Rounding → String
  | .down => "down" | .up => "up" | .halfUp => "halfUp"

def sexp : SemArb.Ontology.Expr → String
  | .const v => jl [js "const", js (showQ v)]
  | .input n => jl [js "input", js n]
  | .add a b => jl [js "add", sexp a, sexp b]
  | .mul a b => jl [js "mul", sexp a, sexp b]
  | .neg a => jl [js "neg", sexp a]
  | .div a b => jl [js "div", sexp a, sexp b]
  | .least a b => jl [js "least", sexp a, sexp b]
  | .greatest a b => jl [js "greatest", sexp a, sexp b]
  | .ifLe a b t e => jl [js "ifLe", sexp a, sexp b, sexp t, sexp e]
  | .round m q a => jl [js "round", js (roundName m), js (showQ q), sexp a]

def Q : SemArb.Ontology.Expr := .input "quantity"
def P : SemArb.Ontology.Expr := .input "price"
def c (q : ℚ) : SemArb.Ontology.Expr := .const q

def battery : List SemArb.Ontology.Expr := [
  .round .up (1/100) (.mul (c (7/100)) (.mul Q (.mul P (.add (c 1) (.neg P))))),
  .round .up (1/10000) (.mul (c (175/10000)) (.mul Q (.mul P (.add (c 1) (.neg P))))),
  .mul (c (1/100)) Q,
  .least (.greatest (.mul (c (65/100)) Q) (c 1)) (.mul (c (1/100)) (.mul Q P)),
  .ifLe Q (c 100) (c (1/2)) (c (1/4)),
  .div Q P,
  .round .down (1/4) (.neg P),
  .round .halfUp (1/2) P,
  .round .halfUp (1/100) (.mul Q P),
  .round .up 0 P,
  .round .down (1/100) (.div (c 1) (.greatest Q (c 1)))
]

def quantities : List ℚ := [0, 1, 3, 100, 1037/100]
def prices : List ℚ := [0, 1/100, 1/3, 1/2, 99/100, 5/4, -3/8, 1/200]

#eval show IO Unit from do
  let mut i := 0
  for e in battery do
    IO.println s!"expr\t{i}\t{sexp e}"
    for q in quantities do
      for p in prices do
        let env : String → ℚ := fun n => if n = "quantity" then q else if n = "price" then p else 0
        IO.println s!"eval\t{i}\t{showQ q}\t{showQ p}\t{showQ (e.eval env)}"
    i := i + 1
"""


def main() -> None:
    lake = pathlib.Path(sys.argv[1])
    output = pathlib.Path(sys.argv[2])
    lean_dir = pathlib.Path(__file__).resolve().parents[1]
    source_path = lean_dir / "SemArb" / "Ontology.lean"
    names = lambda items: ", ".join(f"``SemArb.Ontology.{item}" for item in items)
    program = PROGRAM.replace("[STRUCTURES]", f"[{names(STRUCTURES)}]").replace(
        "[INDUCTIVES]", f"[{names(INDUCTIVES)}]"
    )
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "ExportSchema.lean"
        path.write_text(program, encoding="utf-8")
        result = subprocess.run(
            [str(lake), "env", str(lake.parent / "lean"), str(path)],
            capture_output=True, text=True, cwd=lean_dir,
        )
    if result.returncode != 0:
        sys.exit(f"Lean rejected the export program:\n{result.stdout}{result.stderr}")

    structures: dict[str, list[list]] = {}
    inductives: dict[str, list[list]] = {}
    change: dict[str, str] = {}
    flows: list[list[str]] = []
    expressions: list[list] = []
    evaluations: list[list[str]] = []
    for line in result.stdout.splitlines():
        parts = line.split("\t")
        kind = parts[0]
        if kind == "field":
            structures.setdefault(parts[1].rsplit(".", 1)[-1], []).append([parts[2], json.loads(parts[3])])
        elif kind == "ctor":
            inductives.setdefault(parts[1].rsplit(".", 1)[-1], []).append(
                [parts[2].rsplit(".", 1)[-1], json.loads(parts[3])]
            )
        elif kind == "change":
            change[parts[1].rsplit(".", 1)[-1]] = parts[2].rsplit(".", 1)[-1]
        elif kind == "flows":
            flows.append([parts[1].rsplit(".", 1)[-1], parts[2].rsplit(".", 1)[-1], parts[3]])
        elif kind == "expr":
            expressions.append(json.loads(parts[2]))
        elif kind == "eval":
            evaluations.append(parts[1:])
        elif line.strip():
            sys.exit(f"unexpected line from Lean: {line!r}")
    missing = [n for n in STRUCTURES if n not in structures] + [n for n in INDUCTIVES if n not in inductives]
    if missing:
        sys.exit(f"Lean printed nothing for: {missing}")

    version = subprocess.run(
        [str(lake.parent / "lean"), "--version"], capture_output=True, text=True
    ).stdout.strip()
    dump = lambda value: json.dumps(value, ensure_ascii=False)
    rows = lambda items: "[\n" + ",\n".join(f"   {dump(item)}" for item in items) + "\n  ]"
    table = lambda mapping: "{\n" + ",\n".join(
        f"  {dump(name)}: {rows(items)}" for name, items in mapping.items()
    ) + "\n }"
    sections = [
        f' "source": {dump("lean/SemArb/Ontology.lean")}',
        f' "source_sha256": {dump(hashlib.sha256(source_path.read_bytes()).hexdigest())}',
        f' "lean": {dump(version)}',
        f' "structures": {table(structures)}',
        f' "inductives": {table(inductives)}',
        f' "change": {dump(change)}',
        f' "flows": {table({"rows": flows})}',
        f' "expressions": {table({"rows": expressions})}',
        f' "evaluations": {table({"rows": evaluations})}',
    ]
    output.write_text("{\n" + ",\n".join(sections) + "\n}\n", encoding="utf-8")
    print(
        f"{len(structures)} structures, {len(inductives)} inductives, "
        f"{len(expressions)} expressions, {len(evaluations)} evaluations -> {output}"
    )


if __name__ == "__main__":
    main()
