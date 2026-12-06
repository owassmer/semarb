"""A world: what sources state, and what has happened.

These are `Fact`, `Stated`, `History` and `World` of lean/SemArb/Ontology.lean. What is stated is
held as facts, each typed by the signature Lean declares (`types.SIGNATURE`) and checked against
it when it is held: one relation at one subject has one value. What has happened is held as one
log for each mechanism, each entry under the name its writer gave it and typed by what that
mechanism writes (`types.ENTRY`): an occurrence that arrives twice is one occurrence.

Every value is checked against Lean's own printout of its type (`types.DECLARED`), down to the
kind of each name inside it.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from fractions import Fraction

from semarb.ontology import types
from semarb.ontology.types import DECLARED, ENTRY, OWN, SIGNATURE, Kind, Name, Relation


def snake(name: str) -> str:
    return "".join("_" + letter.lower() if letter.isupper() else letter for letter in name).lstrip("_")


@dataclass(frozen=True, slots=True)
class Fact:
    """One fact: a relation, its subject, and its value."""

    relation: Relation
    subject: Name
    value: object


def _substitute(tree, env: dict):
    if isinstance(tree, str):
        return env.get(tree, tree)
    return [tree[0], *(_substitute(a, env) for a in tree[1:])]


def _resolve(tree, bound: dict):
    """Replace what a cause gives (`Cause.Own cause`) by the type Lean gives it at the cause held."""
    if isinstance(tree, str):
        return tree
    if tree[0] == "Cause.Own":
        return OWN[type(bound[tree[1]]).__name__]
    return [tree[0], *(_resolve(a, bound) for a in tree[1:])]


def conforms(value, tree, env: dict | None = None) -> bool:
    """The value is of the type the tree names, as Lean declares that type."""
    env = env or {}
    if isinstance(tree, str):
        if tree in env:
            return conforms(value, env[tree])
        if tree == "Rat":
            return isinstance(value, Fraction)
        if tree == "Int":
            return isinstance(value, int) and not isinstance(value, bool)
        if tree == "Nat":
            return isinstance(value, int) and not isinstance(value, bool) and value >= 0
        if tree == "Bool":
            return isinstance(value, bool)
        if tree == "String":
            return isinstance(value, str)
        if tree == "Empty":
            return False
        return _declared(value, tree, [])
    head, *arguments = tree
    if head == "Name":
        return isinstance(value, Name) and value.kind.name == arguments[0].removeprefix("Kind.")
    if head == "Option":
        return value is None or conforms(value, arguments[0], env)
    if head == "List":
        return isinstance(value, tuple) and all(conforms(item, arguments[0], env) for item in value)
    if head == "Prod":
        return (
            isinstance(value, tuple) and len(value) == 2
            and conforms(value[0], arguments[0], env) and conforms(value[1], arguments[1], env)
        )
    return _declared(value, head, [_substitute(a, env) for a in arguments])


def _declared(value, name: str, arguments: list) -> bool:
    declared = DECLARED[name]
    cls = getattr(types, name)
    env = dict(zip((p for p, _ in declared["parameters"]), arguments))
    if declared["form"] == "structure":
        if not isinstance(value, cls):
            return False
        fields = [(f, tree) for f, tree, _ in declared["fields"]]
    else:
        constructors = declared["constructors"]
        if all(not arguments_ for _, arguments_, _ in constructors):
            return isinstance(value, cls)
        constructor = type(value).__name__
        if getattr(cls, constructor, None) is not type(value):
            return False
        fields = next(arguments_ for c, arguments_, _ in constructors if c == constructor)
    bound: dict = {}
    for field, tree in fields:
        held = getattr(value, snake(field))
        if not conforms(held, _resolve(tree, bound), env):
            return False
        bound[field] = held
    return True


class Stated:
    """What sources state and what things are: the value of each relation at each subject that has one."""

    def __init__(self, facts: Iterable[Fact] = ()) -> None:
        self._values: dict[tuple[Relation, Name], object] = {}
        self.version = 0
        for fact in facts:
            self.hold(fact)

    def hold(self, fact: Fact) -> None:
        kind, codomain = SIGNATURE[fact.relation]
        if not (isinstance(fact.subject, Name) and fact.subject.kind is kind):
            raise TypeError(f"{fact.relation.name} is of a {kind.name}, and was given {fact.subject!r}")
        if not conforms(fact.value, codomain):
            raise TypeError(f"{fact.relation.name} has values of {codomain}, and was given {fact.value!r}")
        key = (fact.relation, fact.subject)
        if key in self._values and self._values[key] != fact.value:
            raise ValueError(f"{fact.relation.name} of {fact.subject.name} is held as {self._values[key]!r} and as {fact.value!r}")
        if key not in self._values:
            self._values[key] = fact.value
            self.version += 1

    def value(self, relation: Relation, subject: Name):
        """The value of a relation at a subject, where it has one."""
        return self._values.get((relation, subject))

    def facts(self) -> tuple[Fact, ...]:
        return tuple(Fact(relation, subject, value) for (relation, subject), value in self._values.items())


class History:
    """What has happened: for each mechanism, the log of what it has written, oldest first."""

    def __init__(self) -> None:
        self._logs: dict[object, dict[Name, object]] = {}
        self.version = 0

    def happen(self, mechanism, name: Name, entry) -> None:
        """One occurrence happens. A name already in the mechanism's log keeps its entry."""
        if not conforms(mechanism, "Mechanism"):
            raise TypeError(f"{mechanism!r} is no mechanism")
        if not (isinstance(name, Name) and name.kind is Kind.occurrence):
            raise TypeError(f"an occurrence is named by a name of an occurrence, and was given {name!r}")
        tree = ENTRY[type(mechanism).__name__]
        if not conforms(entry, tree):
            raise TypeError(f"{type(mechanism).__name__} writes {tree}, and was given {entry!r}")
        log = self._logs.setdefault(mechanism, {})
        if name not in log:
            log[name] = entry
            self.version += 1

    def log(self, mechanism) -> tuple[tuple[Name, object], ...]:
        return tuple(self._logs.get(mechanism, {}).items())

    def occurrences(self) -> tuple[tuple[object, Name, object], ...]:
        return tuple((mechanism, name, entry) for mechanism, log in self._logs.items() for name, entry in log.items())


@dataclass(slots=True)
class World:
    """A world: what sources state, and what has happened."""

    stated: Stated
    history: History
    memo: dict = field(default_factory=dict, repr=False, compare=False)

    def remembered(self, key, compute):
        """A reading of this world, computed once for as long as the world stays as it is."""
        stamp = (self.stated.version, self.history.version)
        if self.memo.get("as of") != stamp:
            self.memo.clear()
            self.memo["as of"] = stamp
        if key not in self.memo:
            self.memo[key] = compute()
        return self.memo[key]

    @classmethod
    def start(cls, facts: Iterable[Fact] = ()) -> "World":
        return cls(Stated(facts), History())

    def after(self, mechanism, name: Name, entry) -> "World":
        self.history.happen(mechanism, name, entry)
        return self

    def after_all(self, occurrences: Iterable[tuple[object, Name, object]]) -> "World":
        for mechanism, name, entry in occurrences:
            self.history.happen(mechanism, name, entry)
        return self
