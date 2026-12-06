"""Have Lean print the schema declared in SemArb/Ontology.lean, and write its two mirrors.

    python lean/tools/export_schema.py /path/to/bin/lake [--types]

Run `lake build` first: Lean reads the compiled module. Two files are written.

`semarb/ontology/types.py` is generated: one Python type per type Lean declares, found by Lean in
its own environment, with Lean's field names, types and docstrings. An inductive whose
constructors carry nothing is an `Enum`; any other inductive is a class whose constructors are
classes inside it, under their Lean names, so `Cause.fill` and `MarketEvent.fill` are two things as
they are in Lean. A structure is a dataclass, and a structure indexed by a value (`Name kind`)
carries the index as its first field. The file also holds Lean's printout itself (`DECLARED`),
the signature (`SIGNATURE`), and the type of what each mechanism writes (`ENTRY`).

`tests/fixtures/ontology_schema.json` holds the same printout, for every relation the laws that
read it, and what Lean computes on the worlds of `semarb/ontology/instances.vectors()`: each
world is written out as Lean terms (what is stated, as rows, and what happened, as occurrences),
and Lean evaluates the laws on it. tests/test_ontology_schema.py holds the Python laws to those
values and the generated file to this printout.

With `--types` only the generated file and the printout are written, for when the Python laws
are still to be brought in line with a changed schema.

A type is a JSON tree read off Lean's own term: a name, or a list of a head and its arguments.
Rationals are `num/den`.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
SOURCE = LEAN_DIR / "SemArb" / "Ontology.lean"
TYPES = ROOT / "semarb" / "ontology" / "types.py"
FIXTURE = ROOT / "tests" / "fixtures" / "ontology_schema.json"

# The laws: a relation belongs to the schema when one of these reads it.
LAWS = ("World.dues", "World.admits", "World.holds", "World.Lawful", "World.forceOf", "Constraint.admits")

PRELUDE = r"""
import SemArb.OntologyBindings

def js (s : String) : String := "\"" ++ s ++ "\""
def jl (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
def oneLine (s : String) : String := ((s.replace "\n" " ").replace "\t" " ").trim
def lastDot (s : String) : String := (s.splitOn ".").getLast!
def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"
"""

DECLARATIONS = r"""
open Lean Meta

def short (n : Name) : String := ((toString n).replace "SemArb.Ontology." "").replace "SemArb." ""

/-- A type, as a JSON tree read off the term. -/
partial def tree (e : Expr) : MetaM String := do
  let e ← whnfR e
  match e with
  | .sort .zero => return js "Prop"
  | .sort _ => return js "Type"
  | .forallE .. =>
    forallTelescope e fun xs res => do
      let doms ← xs.toList.mapM fun x => do tree (← inferType x)
      return jl (js "fun" :: doms ++ [← tree res])
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .fvar id =>
      let name := js (toString (← id.getUserName))
      if args.isEmpty then return name else return jl (name :: (← args.toList.mapM tree))
    | .const n _ =>
      if args.isEmpty then return js (short n)
      else return jl (js (short n) :: (← args.toList.mapM tree))
    | _ => throwError "unreadable type {e}"

#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `SemArb.Ontology | throwError "SemArb.Ontology is not imported"
  let names := env.constants.fold (fun (acc : Array Name) n ci =>
    match ci with
    | .inductInfo _ =>
      if env.getModuleIdxFor? n == some idx && !n.isInternal then acc.push n else acc
    | _ => acc) #[]
  let mut placed : Array (Nat × Name) := #[]
  for n in names do
    match ← findDeclarationRanges? n with
    | some r => placed := placed.push (r.range.pos.line, n)
    | none => pure ()
  for (_, n) in placed.qsort (fun a b => a.1 < b.1) do
    let .inductInfo ind ← getConstInfo n | throwError "not an inductive: {n}"
    let proposition ← forallTelescope ind.type fun _ res => pure (res == .sort .zero)
    if proposition then continue
    let doc := (← findDocString? env n).getD ""
    let params ← forallBoundedTelescope ind.type (some ind.numParams) fun xs _ =>
      xs.toList.mapM fun x => do
        return jl [js (toString (← x.fvarId!.getUserName)), ← tree (← inferType x)]
    if isStructure env n then
      IO.println s!"type\t{short n}\tstructure\t{jl params}\t{oneLine doc}"
      for f in getStructureFields env n do
        let some proj := getProjFnForField? env n f | throwError "no projection for {n}.{f}"
        let pinfo ← getConstInfo proj
        let ty ← forallBoundedTelescope pinfo.type (some (ind.numParams + 1)) fun _ body => do
          try tree body catch _ => pure (js "dependent")
        let fdoc := (← findDocString? env proj).getD ""
        IO.println s!"field\t{short n}\t{f}\t{ty}\t{oneLine fdoc}"
    else
      IO.println s!"type\t{short n}\tinductive\t{jl params}\t{oneLine doc}"
      for c in ind.ctors do
        let cinfo ← getConstInfo c
        let args ← forallTelescope cinfo.type fun xs _ => do
          let mut out : Array String := #[]
          for x in xs[ind.numParams:] do
            let decl ← x.fvarId!.getDecl
            out := out.push (jl [js (toString decl.userName), ← tree decl.type])
          return out
        let cdoc := (← findDocString? env c).getD ""
        IO.println s!"ctor\t{short n}\t{c.getString!}\t{jl args.toList}\t{oneLine cdoc}"

-- What each mechanism writes: the type `Entry` takes at each constructor.
#eval show MetaM Unit from do
  let .inductInfo mechanism ← getConstInfo ``SemArb.Ontology.Mechanism
    | throwError "Mechanism is not an inductive"
  for c in mechanism.ctors do
    let cinfo ← getConstInfo c
    forallTelescope cinfo.type fun xs _ => do
      let entry ← whnf (mkApp (mkConst ``SemArb.Ontology.Entry) (mkAppN (mkConst c) xs))
      IO.println s!"entry\t{c.getString!}\t{← tree entry}"

-- What a cause of each kind gives a term to read: the type `Cause.Own` takes at each constructor.
#eval show MetaM Unit from do
  let .inductInfo cause ← getConstInfo ``SemArb.Ontology.Cause | throwError "Cause is not an inductive"
  for c in cause.ctors do
    let cinfo ← getConstInfo c
    forallTelescope cinfo.type fun xs _ => do
      let own ← whnf (mkApp (mkConst ``SemArb.Ontology.Cause.Own) (mkAppN (mkConst c) xs))
      IO.println s!"own\t{c.getString!}\t{← tree own}"

-- For each relation, the laws that read it: those from which its accessor is reached through
-- the declarations of the module.
#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `SemArb.Ontology | throwError "SemArb.Ontology is not imported"
  let inModule (n : Name) : Bool := env.getModuleIdxFor? n == some idx
  let reach (root : Name) : MetaM NameSet := do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[root]
    while !todo.isEmpty do
      let some n := todo.back? | break
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        for used in ci.getUsedConstantsAsSet.toList do
          if inModule used && !seen.contains used then todo := todo.push used
      | none => pure ()
    return seen
  let laws : List Name := LAWS
  let mut reached : Array (Name × NameSet) := #[]
  for law in laws do
    if (env.find? law).isNone then throwError "no declaration {law}"
    reached := reached.push (law, ← reach law)
  let .inductInfo rel ← getConstInfo ``SemArb.Ontology.Relation | throwError "Relation is not an inductive"
  for c in rel.ctors do
    let accessor := ``SemArb.Ontology.Stated ++ Name.mkSimple c.getString!
    let readers := reached.toList.filterMap fun (law, seen) =>
      if seen.contains accessor then some (js (short law)) else none
    IO.println s!"reach\t{c.getString!}\t{jl readers}"

def kindName (k : SemArb.Ontology.Kind) : String := lastDot (toString (repr k))

def tyTree : SemArb.Ontology.Ty → String
  | .thing k => jl [js "Name", js ("Kind." ++ kindName k)]
  | .truth => js "Bool"
  | .natural => js "Nat"
  | .rational => js "Rat"
  | .list t => jl [js "List", tyTree t]
  | .partyKind => js "PartyKind"
  | .assetKind => js "AssetKind"
  | .termContent => js "TermContent"
  | .priorityKey => js "PriorityKey"

#eval show IO Unit from do
  for r in SemArb.Ontology.Relation.all do
    IO.println s!"relation\t{lastDot (toString (repr r))}\t{kindName r.dom}\t{tyTree r.cod}"
"""

BATTERY_HEAD = r"""
open SemArb.Ontology

def strata : List Stratum := [.recordObs, .corpusDecl, .defEq, .normConseq, .queryHyp]
def bases : List Basis :=
  [.record .constitutive, .record .reportive, .declaration .constitutive, .declaration .reportive,
   .definition, .consequence, .hypothesis]

#eval show IO Unit from do
  for a in strata do
    for b in strata do
      IO.println s!"flows\t{lastDot (toString (repr a))}\t{lastDot (toString (repr b))}\t{decide (a.flowsTo b)}"
  let mut i := 0
  for b in bases do
    IO.println s!"stratum\t{i}\t{lastDot (toString (repr b.stratum))}"
    i := i + 1

def showOQ : Option ℚ → String
  | some v => js (showQ v)
  | none => "null"
def showOB : Option Bool → String
  | some true => "true"
  | some false => "false"
  | none => "null"
def showON {k : Kind} : Option (Name k) → String
  | some n => js n.name
  | none => "null"
def showInstant (i : Instant) : String := jl [js i.clock.name, toString i.tick]
def showPosting (p : Posting) : String :=
  jl [js p.asset.name, js (showQ p.amount), toString p.encumbers, js p.performs.name, showON p.cause]
def showPostings : Option (List Posting) → String
  | some ps => jl (ps.map showPosting)
  | none => "null"
def showNames {k : Kind} : Option (List (Name k)) → String
  | some ns => jl (ns.map fun n => js n.name)
  | none => "null"
def showState : Option (Option (Name .state) × Option Instant) → String
  | some (state, entered) =>
    jl [showON state, match entered with | some i => showInstant i | none => "null"]
  | none => "null"
def showForce : Option Force → String
  | some .constitutive => js "constitutive"
  | some .reportive => js "reportive"
  | none => "null"
def showKeeping : Option Keeping → String
  | some k => jl [js k.pool.name, showON k.keeper, js k.holder.name]
  | none => "null"
"""


def lean_q(value: Fraction) -> str:
    if value.denominator == 1:
        return f"({value.numerator} : ℚ)"
    return f"(({value.numerator} : ℚ) / {value.denominator})"


def snake(name: str) -> str:
    return "".join("_" + letter.lower() if letter.isupper() else letter for letter in name).lstrip("_")


class Leaner:
    """Write a value of the generated Python types as the Lean term it mirrors.

    The walk is driven by Lean's own printout: each value is written at the type tree Lean gave
    for the field that holds it.
    """

    def __init__(self, printout: dict) -> None:
        self.types = printout["types"]
        self.entry = printout["entries"]

    def substitute(self, tree, env: dict):
        if isinstance(tree, str):
            return env.get(tree, tree)
        return [tree[0], *(self.substitute(a, env) for a in tree[1:])]

    def type(self, tree) -> str:
        """A type tree, as Lean syntax."""
        if isinstance(tree, str):
            return {"Rat": "ℚ", "Int": "ℤ", "Nat": "ℕ"}.get(tree, tree)
        head, *args = tree
        if head == "Name":
            return f"(Name .{args[0].removeprefix('Kind.')})"
        if head == "Prod":
            return f"({self.type(args[0])} × {self.type(args[1])})"
        return "(" + " ".join([head, *(self.type(a) for a in args)]) + ")"

    def term(self, value, tree, env: dict | None = None) -> str:
        env = env or {}
        if isinstance(tree, str):
            if tree in env:
                return self.term(value, env[tree])
            if tree == "Rat":
                return lean_q(value)
            if tree == "Int":
                return f"({value} : ℤ)"
            if tree == "Nat":
                return str(int(value))
            if tree == "Bool":
                return "true" if value else "false"
            if tree == "String":
                return json.dumps(value, ensure_ascii=False)
            return self.named(value, tree, [])
        head, *args = tree
        if head == "Name":
            return f"⟨{json.dumps(value.name, ensure_ascii=False)}⟩"
        if head == "Option":
            return "none" if value is None else f"(some {self.term(value, args[0], env)})"
        if head == "List":
            return "[" + ", ".join(self.term(item, args[0], env) for item in value) + "]"
        if head == "Prod":
            return f"({self.term(value[0], args[0], env)}, {self.term(value[1], args[1], env)})"
        if head == "Cause.Own":  # what the cause gives: one of the input enumerations
            return f"{type(value).__name__}.{value.name}"
        return self.named(value, head, [self.substitute(a, env) for a in args])

    def named(self, value, name: str, args: list) -> str:
        declared = self.types[name]
        env = dict(zip((p for p, _ in declared["parameters"]), args))
        if declared["form"] == "structure":
            fields = [self.term(getattr(value, snake(f)), tree, env) for f, tree, _ in declared["fields"]]
            return "⟨" + ", ".join(fields) + "⟩"
        constructors = declared["constructors"]
        if all(not arguments for _, arguments, _ in constructors):
            return f"{name}.{value.name}"
        constructor = type(value).__name__
        arguments = next(arguments for c, arguments, _ in constructors if c == constructor)
        if not arguments:
            return f"{name}.{constructor}"
        written = [self.term(getattr(value, snake(a)), tree, env) for a, tree in arguments]
        return "(" + " ".join([f"{name}.{constructor}", *written]) + ")"

    def occurrence(self, mechanism, name, entry) -> str:
        tree = self.entry[type(mechanism).__name__]
        return (
            f"⟨{self.term(mechanism, 'Mechanism')}, (⟨{json.dumps(name.name, ensure_ascii=False)}⟩, "
            f"({self.term(entry, tree)} : {self.type(tree)}))⟩"
        )


def world_program(leaner: Leaner, printout: dict, index: int, vector: dict) -> str:
    """Lean commands that build one world and print what the laws give on it."""
    by_relation: dict[str, list] = {relation: [] for relation in printout["relations"]}
    for fact in vector["facts"]:
        by_relation[fact.relation.name].append(fact)
    lines = [f"namespace V{index}", "def rows : (r : Relation) → List (Name r.dom × r.cod.interp)"]
    for relation, (kind, codomain) in printout["relations"].items():
        pairs = ", ".join(
            f"(⟨{json.dumps(fact.subject.name, ensure_ascii=False)}⟩, {leaner.term(fact.value, codomain)})"
            for fact in by_relation[relation]
        )
        lines.append(f"  | .{relation} => ([{pairs}] : List ((Name .{kind}) × {leaner.type(codomain)}))")
    occurrences = ",\n  ".join(leaner.occurrence(*occurrence) for occurrence in vector["occurrences"])
    lines += [
        f"def occurrences : List Occurrence := [\n  {occurrences}]",
        "def w : World := (World.start (Stated.ofRows rows)).afterAll occurrences",
    ]
    instant = lambda i: leaner.term(i, "Instant")
    name = lambda n: f"⟨{json.dumps(n.name, ensure_ascii=False)}⟩"
    for q, query in enumerate(vector["queries"]):
        kind, *arguments = query
        if kind == "dues":
            shown = f"showPostings (w.dues {instant(arguments[0])} {name(arguments[1])})"
        elif kind == "admits":
            shown = f"showOB (w.admits {instant(arguments[0])} {leaner.term(arguments[1], 'Act')})"
        elif kind == "holds":
            shown = f"showOB (w.holds {instant(arguments[0])} {name(arguments[1])})"
        elif kind == "read":
            shown = f"showOQ (w.read {instant(arguments[0])} {leaner.term(arguments[1], 'Reading')})"
        elif kind == "terms":
            shown = f"showNames (w.termsInForce {instant(arguments[0])} {name(arguments[1])})"
        elif kind == "keeping":
            shown = f"showKeeping (w.keeping {instant(arguments[0])} {name(arguments[1])})"
        elif kind == "state":
            shown = f"showState (w.stateAt {instant(arguments[0])} {name(arguments[1])} {name(arguments[2])})"
        elif kind == "venue_allows":
            entry = f"({leaner.term(arguments[1], ['Stamped', 'MarketEvent'])} : Stamped MarketEvent)"
            shown = f"showOB (w.venueAllows {name(arguments[0])} {entry})"
        elif kind == "rail_allows":
            entry = f"({leaner.term(arguments[1], ['Stamped', 'RailEvent'])} : Stamped RailEvent)"
            shown = f"showOB (w.railAllows {name(arguments[0])} {entry})"
        elif kind == "may_adjust":
            shown = f"showOB (w.mayAdjust {instant(arguments[0])} {name(arguments[1])} {name(arguments[2])})"
        elif kind == "force":
            record = f"({leaner.term(arguments[1], 'Record')} : Record)"
            shown = f"showForce (w.forceOf {instant(arguments[0])} {record} {leaner.term(arguments[2], 'Mechanism')})"
        elif kind == "not_after":
            shown = f"showOB (w.stated.notAfter {instant(arguments[0])} {instant(arguments[1])})"
        elif kind == "filled_twice":  # the same occurrences arriving a second time
            shown = f"showOQ ((w.afterAll occurrences).read {instant(arguments[0])} {leaner.term(arguments[1], 'Reading')})"
        else:
            sys.exit(f"a vector asks {kind!r}, which the exporter has yet to learn")
        lines.append(f'#eval IO.println ("answer\\t{index}\\t{q}\\t" ++ {shown})')
    lines.append(f"end V{index}")
    return "\n".join(lines) + "\n"


def amounts_program(leaner: Leaner, amounts: list) -> str:
    """Lean commands that evaluate expressions over positional inputs."""
    lines = []
    for index, (expr, inputs) in enumerate(amounts):
        env = "[" + ", ".join("none" if v is None else f"(some {lean_q(v)})" for v in inputs) + "]"
        written = leaner.term(expr, ["Expr", "Nat"])
        lines.append(
            f'#eval IO.println ("amount\\t{index}\\t" ++ showOQ (({written} : Expr ℕ).eval '
            f"(fun i => (({env} : List (Option ℚ))[i]?).bind id)))"
        )
    return "\n".join(lines) + "\n"


def run_lean(lake: pathlib.Path, program: str) -> list[list[str]]:
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "Export.lean"
        path.write_text(program, encoding="utf-8")
        result = subprocess.run(
            [str(lake), "env", str(lake.parent / "lean"), str(path)], capture_output=True, text=True, cwd=LEAN_DIR
        )
    if result.returncode != 0:
        sys.exit(f"Lean rejected the export program:\n{result.stdout[-6000:]}{result.stderr[-2000:]}")
    return [line.split("\t") for line in result.stdout.splitlines() if line.strip()]


# --- the generated Python --------------------------------------------------------------------

ATOMS = {"String": "str", "Rat": "Fraction", "Int": "int", "Nat": "int", "Bool": "bool", "Prop": "bool", "Empty": "object"}


def annotation(tree, parameters: tuple[str, ...] = ()) -> str:
    """The Python annotation a Lean type reads as."""
    if isinstance(tree, str):
        return "object" if tree in parameters else ATOMS.get(tree, tree.split(".")[-1])
    head, *arguments = tree
    if head == "Name":
        return "Name"
    if head == "Option":
        return f"{annotation(arguments[0], parameters)} | None"
    if head == "List":
        return f"tuple[{annotation(arguments[0], parameters)}, ...]"
    if head == "Prod":
        return f"tuple[{annotation(arguments[0], parameters)}, {annotation(arguments[1], parameters)}]"
    if head in ("fun", "Cause.Own"):
        return "object"
    inner = [annotation(a, parameters) for a in arguments]
    return head + (f"[{', '.join(inner)}]" if inner else "")


def docstring(text: str, indent: str) -> list[str]:
    return [f'{indent}"""{text}"""'] if text else []


HAND_HELD = ("Stated", "Fact", "World")  # their fields depend on a value: semarb/ontology/world.py holds them


def generate(printout: dict) -> str:
    """The text of semarb/ontology/types.py."""
    out = [
        '"""The ontology\'s types. Generated from lean/SemArb/Ontology.lean by lean/tools/export_schema.py.',
        "",
        "Edit the Lean and regenerate. Each type has Lean's name, fields, and docstring. An inductive",
        "whose constructors carry nothing is an Enum. Any other inductive is a class whose constructors",
        "are classes inside it under their Lean names. A structure is a dataclass, and a structure",
        "indexed by a value carries the index as its first field.",
        '"""',
        "",
        "from __future__ import annotations",
        "",
        "import enum",
        "import json",
        "from dataclasses import dataclass",
        "from fractions import Fraction",
        "",
        "",
        "class _Applied:",
        '    """A type that takes arguments in Lean."""',
        "",
        "    def __class_getitem__(cls, item):",
        "        return cls",
        "",
    ]
    for name, declared in printout["types"].items():
        if name in HAND_HELD:
            continue
        out.append("")
        parameters = declared["parameters"]
        type_parameters = tuple(p for p, tree in parameters if tree == "Type")
        indices = [(p, tree) for p, tree in parameters if tree != "Type"]
        if declared["form"] == "structure":
            if any(tree == "dependent" for _, tree, _ in declared["fields"]):
                sys.exit(f"{name} has a field whose type depends on a value, and has yet to be given a Python form")
            out += ["@dataclass(frozen=True, slots=True)", f"class {name}(_Applied):" if type_parameters else f"class {name}:"]
            out += docstring(declared["doc"], "    ")
            out += [f"    {snake(p)}: {annotation(tree)}" for p, tree in indices]
            for field, tree, _ in declared["fields"]:
                out.append(f"    {snake(field)}: {annotation(tree, type_parameters)}")
            out.append("")
            continue
        constructors = declared["constructors"]
        if all(not arguments for _, arguments, _ in constructors):
            out.append(f"class {name}(enum.Enum):")
            out += docstring(declared["doc"], "    ")
            out += [f'    {constructor} = "{constructor}"' for constructor, _, _ in constructors]
            out.append("")
            continue
        out.append(f"class {name}(_Applied):")
        out += docstring(declared["doc"], "    ")
        for constructor, arguments, doc in constructors:
            out += ["", "    @dataclass(frozen=True, slots=True)", f"    class {constructor}:"]
            out += docstring(doc, "        ")
            out += [f"        {snake(argument)}: {annotation(tree, type_parameters)}" for argument, tree in arguments]
            if not arguments and not doc:
                out.append("        pass")
        out.append("")
    out += ["", "SIGNATURE: dict[Relation, tuple[Kind, object]] = {"]
    for relation, (kind, codomain) in printout["relations"].items():
        out.append(f"    Relation.{relation}: (Kind.{kind}, json.loads({json.dumps(codomain)!r})),")
    out += ["}", '"""For each relation, the kind of its subject and the tree of its value type."""', ""]
    out += ["ENTRY: dict[str, object] = {"]
    for mechanism, tree in printout["entries"].items():
        out.append(f"    {mechanism!r}: json.loads({json.dumps(tree)!r}),")
    out += ["}", '"""For each constructor of Mechanism, the tree of the type of what it writes."""', ""]
    out += ["OWN: dict[str, object] = {"]
    for cause, tree in printout["own"].items():
        out.append(f"    {cause!r}: json.loads({json.dumps(tree)!r}),")
    out += ["}", '"""For each constructor of Cause, the tree of the type of what it gives a term to read."""', ""]
    declared = json.dumps(printout["types"], ensure_ascii=False, separators=(",", ":"))
    out += [f"DECLARED: dict = json.loads({declared!r})", '"""Lean\'s printout of every type it declares."""', ""]
    return "\n".join(out)


def read_printout(rows: list[list[str]]) -> dict:
    types: dict[str, dict] = {}
    relations: dict[str, list] = {}
    reach: dict[str, list[str]] = {}
    entries: dict[str, object] = {}
    own: dict[str, object] = {}
    for row in rows:
        kind = row[0]
        if kind == "type":
            types[row[1]] = {"form": row[2], "parameters": json.loads(row[3]), "doc": row[4] if len(row) > 4 else "", "fields": [], "constructors": []}
        elif kind == "field":
            types[row[1]]["fields"].append([row[2], json.loads(row[3]), row[4] if len(row) > 4 else ""])
        elif kind == "ctor":
            types[row[1]]["constructors"].append([row[2], json.loads(row[3]), row[4] if len(row) > 4 else ""])
        elif kind == "relation":
            relations[row[1]] = [row[2], json.loads(row[3])]
        elif kind == "reach":
            reach[row[1]] = json.loads(row[2])
        elif kind == "entry":
            entries[row[1]] = json.loads(row[2])
        elif kind == "own":
            own[row[1]] = json.loads(row[2])
        else:
            sys.exit(f"unexpected line from Lean: {row!r}")
    return {"types": types, "relations": relations, "reach": reach, "entries": entries, "own": own}


def main() -> None:
    lake = pathlib.Path(sys.argv[1])
    laws = "[" + ", ".join(f"`SemArb.Ontology.{law}" for law in LAWS) + "]"
    printout = read_printout(run_lean(lake, PRELUDE + DECLARATIONS.replace("LAWS", laws)))
    TYPES.write_text(generate(printout), encoding="utf-8")
    version = subprocess.run([str(lake.parent / "lean"), "--version"], capture_output=True, text=True).stdout.strip()
    document = {
        "source": "lean/SemArb/Ontology.lean",
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "lean": version,
        "laws": list(LAWS),
        "printout": printout,
    }
    if "--types" in sys.argv:
        FIXTURE.write_text(json.dumps(document, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
        print(f"{len(printout['types'])} types, {len(printout['relations'])} relations -> {TYPES.relative_to(ROOT)}")
        return

    sys.path.insert(0, str(ROOT))
    from semarb.ontology import instances  # the worlds on record, built on the types just written

    leaner = Leaner(printout)
    vectors = instances.vectors()
    program = PRELUDE + BATTERY_HEAD + amounts_program(leaner, vectors["amounts"])
    program += "".join(world_program(leaner, printout, i, vector) for i, vector in enumerate(vectors["worlds"]))
    computed = {"flows": [], "stratum": [], "amount": {}, "answer": {}}
    for row in run_lean(lake, program):
        if row[0] == "flows":
            computed["flows"].append(row[1:])
        elif row[0] == "stratum":
            computed["stratum"].append(row[1:])
        elif row[0] == "amount":
            computed["amount"][row[1]] = json.loads(row[2])
        elif row[0] == "answer":
            computed["answer"][f"{row[1]}.{row[2]}"] = json.loads(row[3])
        else:
            sys.exit(f"unexpected line from Lean: {row!r}")
    document["computed"] = computed
    FIXTURE.write_text(json.dumps(document, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(
        f"{len(printout['types'])} types, {len(printout['relations'])} relations, "
        f"{len(computed['amount'])} amounts, {len(computed['answer'])} answers on "
        f"{len(vectors['worlds'])} worlds -> {TYPES.relative_to(ROOT)}, {FIXTURE.relative_to(ROOT)}"
    )


if __name__ == "__main__":
    main()
