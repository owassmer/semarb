"""The Python ontology against Lean's own printout of lean/SemArb/Ontology.lean.

``tests/fixtures/ontology_schema.json`` is written by ``lean/tools/export_schema.py``: Lean prints
every structure's fields and every inductive's constructors from its environment, each type as a
JSON tree read off the term, and evaluates ``Occurrence.change``, ``Stratum.flowsTo`` and
``Expr.eval`` on finite inputs. Regenerate it whenever the Lean file changes; the hash check
below fails until that is done.

Every type Lean declares has one class here, with the same fields in the same order and each
field's type as Lean's type translates.
"""

from __future__ import annotations

import dataclasses
import enum
import hashlib
import json
import pathlib
from fractions import Fraction

import pytest

from semarb.ontology import expressions, records
from semarb.ontology.expressions import evaluate
from semarb.ontology.records import Change, Occurrence, Stratum, change_of, flows_to

ROOT = pathlib.Path(__file__).resolve().parents[1]
FIXTURE = json.loads((ROOT / "tests" / "fixtures" / "ontology_schema.json").read_text(encoding="utf-8"))
STRUCTURES: dict[str, list[list]] = FIXTURE["structures"]
INDUCTIVES: dict[str, list[list]] = FIXTURE["inductives"]

ATOMS = {"String": "str", "Rat": "Fraction", "Int": "int", "Nat": "int", "Bool": "bool", "Prop": "bool", "Clock": "ClockId"}


def snake(name: str) -> str:
    return "".join("_" + letter.lower() if letter.isupper() else letter for letter in name).lstrip("_")


def pascal(name: str) -> str:
    return name[0].upper() + name[1:]


def translate(tree) -> str:
    """The Python annotation a Lean type reads as."""
    if isinstance(tree, str):
        return ATOMS.get(tree, tree)
    head, *arguments = tree
    if head == "ref":  # a primitive type of the schema: its identifier
        return arguments[0] + "Id"
    if head == "Option":
        return f"{translate(arguments[0])} | None"
    if head == "List":
        return f"tuple[{translate(arguments[0])}, ...]"
    if head == "Prod":
        return f"tuple[{translate(arguments[0])}, {translate(arguments[1])}]"
    return head  # a structure applied to the schema, or `Instant` to a clock


def fields_of(cls) -> list[tuple[str, str]]:
    return [(field.name, field.type) for field in dataclasses.fields(cls)]


def module_class(name: str):
    for module in (records, expressions):
        if hasattr(module, name):
            return getattr(module, name)
    raise AssertionError(f"semarb.ontology declares no {name}")


def test_fixture_was_generated_from_the_current_lean_file():
    source = (ROOT / FIXTURE["source"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == FIXTURE["source_sha256"]


def test_the_translation_of_lean_types():
    assert translate(["Option", ["Instant", ["ref", "Clock"]]]) == "Instant | None"
    assert translate(["List", ["Prod", "String", "String"]]) == "tuple[tuple[str, str], ...]"
    assert (
        translate(["List", ["List", ["Prod", ["List", "Rat"], "Rat"]]])
        == "tuple[tuple[tuple[tuple[Fraction, ...], Fraction], ...], ...]"
    )
    assert translate(["Proposition", "S"]) == "Proposition"
    assert translate(["ref", "Party"]) == "PartyId"


@pytest.mark.parametrize("name", [n for n in STRUCTURES if n != "Schema"])
def test_each_structure_is_one_record_with_leans_fields(name):
    expected = [(snake(field), translate(tree)) for field, tree in STRUCTURES[name]]
    assert fields_of(module_class(name)) == expected


def test_each_primitive_type_is_a_record_of_the_relations_out_of_it():
    schema = STRUCTURES["Schema"]
    primitives = [name for name, tree in schema if tree == "Type"]
    relations = [(name, tree[1:]) for name, tree in schema if tree != "Type"]
    assert primitives == ["Party", "Source", "Version", "Passage", "Agreement", "Role", "Term", "Quantity", "Asset", "Clock"]
    assert all(tree[0] == "fun" for name, tree in schema if tree != "Type")
    covered = 0
    for primitive in primitives:
        expected = [("id", f"{primitive}Id")]
        for name, parts in relations:
            if parts[0] != ["ref", primitive]:
                continue
            covered += 1
            if len(parts) == 2:
                expected.append((snake(name), translate(parts[1])))
            else:  # a relation of two arguments with an optional value: a tuple of pairs
                assert len(parts) == 3 and parts[2][0] == "Option"
                expected.append((snake(name), f"tuple[tuple[{translate(parts[1])}, {translate(parts[2][1])}], ...]"))
        assert fields_of(module_class(primitive)) == expected, primitive
    assert covered == len(relations)


@pytest.mark.parametrize("name", list(INDUCTIVES))
def test_each_inductive_is_an_enum_or_one_record_per_constructor(name):
    constructors = INDUCTIVES[name]
    if all(not arguments for _, arguments in constructors):
        cls = module_class(name)
        assert issubclass(cls, enum.Enum)
        assert [member.name for member in cls] == [constructor for constructor, _ in constructors]
        return
    for constructor, arguments in constructors:
        expected = [(snake(argument), translate(tree)) for argument, tree in arguments]
        assert fields_of(module_class(pascal(constructor))) == expected, constructor


def test_every_class_of_the_package_is_declared_in_lean():
    declared = set(STRUCTURES) - {"Schema"} | {name for name, tree in STRUCTURES["Schema"] if tree == "Type"}
    for name, constructors in INDUCTIVES.items():
        if all(not arguments for _, arguments in constructors):
            declared.add(name)
        else:
            declared.update(pascal(constructor) for constructor, _ in constructors)
    for module in (records, expressions):
        for name, value in vars(module).items():
            if isinstance(value, type) and value.__module__ == module.__name__:
                assert name in declared, f"{module.__name__}.{name} has no Lean declaration"


def test_change_of_equals_lean():
    assert {o.name: change_of(o).name for o in Occurrence} == FIXTURE["change"]
    assert {c.name for c in Change} == set(FIXTURE["change"].values())


def test_flows_to_equals_lean():
    rows = FIXTURE["flows"]["rows"]
    assert len(rows) == 25
    for a, b, value in rows:
        assert flows_to(Stratum[a], Stratum[b]) == (value == "true"), (a, b)


def read_expression(tree):
    head, *rest = tree
    if head == "const":
        return expressions.Const(Fraction(rest[0]))
    if head == "input":
        return expressions.Input(rest[0])
    if head == "round":
        return expressions.Round(expressions.Rounding[rest[0]], Fraction(rest[1]), read_expression(rest[2]))
    return getattr(expressions, pascal(head))(*[read_expression(part) for part in rest])


def test_evaluate_equals_lean_on_every_exported_value():
    battery = [read_expression(tree) for tree in FIXTURE["expressions"]["rows"]]
    rows = FIXTURE["evaluations"]["rows"]
    assert len(battery) == 11 and len(rows) == 440
    for index, quantity, price, value in rows:
        env = {"quantity": Fraction(quantity), "price": Fraction(price)}
        assert evaluate(battery[int(index)], env) == Fraction(value), (index, quantity, price)
