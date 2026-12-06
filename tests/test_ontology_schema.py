"""The Python ontology against Lean's own printout of lean/SemArb/Ontology.lean.

``lean/tools/export_schema.py`` has Lean print every type it declares, the signature, what each
mechanism writes, and for every relation the laws that read it. It writes
``semarb/ontology/types.py`` from the printout. It then writes each world of
``semarb/ontology/instances.vectors()`` out as Lean terms and has Lean evaluate the laws on it.
The printout and Lean's answers are in ``tests/fixtures/ontology_schema.json``. Regenerate after
any change to the Lean file or to the vectors; the hash check below fails until that is done.
"""

from __future__ import annotations

import dataclasses
import hashlib
import importlib.util
import json
import pathlib
from fractions import Fraction

import pytest

from semarb.ontology import instances, law, types
from semarb.ontology.amounts import evaluate
from semarb.ontology.instances import T, agreement, clock, occurrence, party, term
from semarb.ontology.instants import rfc3339
from semarb.ontology.knowledge import flows_to, stratum_of
from semarb.ontology.types import (
    Basis,
    Cause,
    Conduct,
    FillFacts,
    Force,
    Instant,
    Kind,
    LegalRelation,
    Mechanism,
    Name,
    Payer,
    Posting,
    Relation,
    Stamped,
    StepInput,
    Stratum,
    TermContent,
)
from semarb.ontology.world import Fact, History, Stated, World

ROOT = pathlib.Path(__file__).resolve().parents[1]
FIXTURE = json.loads((ROOT / "tests" / "fixtures" / "ontology_schema.json").read_text(encoding="utf-8"))
PRINTOUT = FIXTURE["printout"]
COMPUTED = FIXTURE["computed"]
VECTORS = instances.vectors()
F = Fraction
QUERIES = [(w, q) for w, vector in enumerate(VECTORS["worlds"]) for q in range(len(vector["queries"]))]


def exporter():
    spec = importlib.util.spec_from_file_location("export_schema", ROOT / "lean" / "tools" / "export_schema.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_fixture_was_generated_from_the_current_lean_file():
    source = (ROOT / FIXTURE["source"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == FIXTURE["source_sha256"]


def test_the_python_types_are_the_ones_generated_from_leans_printout():
    assert exporter().generate(PRINTOUT) == (ROOT / "semarb" / "ontology" / "types.py").read_text(encoding="utf-8")


def test_every_type_lean_declares_has_its_python_type():
    for name, declared in PRINTOUT["types"].items():
        if name in ("Stated", "World"):  # held as facts and logs: semarb.ontology.world
            continue
        if name == "Fact":
            assert [field.name for field in dataclasses.fields(Fact)] == [f for f, _, _ in declared["fields"]]
            continue
        python = getattr(types, name)
        for constructor, arguments, _ in declared["constructors"]:
            member = getattr(python, constructor)
            if dataclasses.is_dataclass(member):
                assert len(dataclasses.fields(member)) == len(arguments), (name, constructor)
        if declared["form"] == "structure":
            indices = [p for p, tree in declared["parameters"] if tree != "Type"]
            assert len(dataclasses.fields(python)) == len(declared["fields"]) + len(indices), name


def test_the_signature_has_exactly_leans_relations():
    assert [r.name for r in Relation] == list(PRINTOUT["relations"])
    assert set(types.SIGNATURE) == set(Relation)
    assert {kind.name for kind, _ in types.SIGNATURE.values()} <= {k.name for k in Kind}
    assert set(types.ENTRY) == {c for c, _, _ in PRINTOUT["types"]["Mechanism"]["constructors"]}
    assert set(types.OWN) == {c for c, _, _ in PRINTOUT["types"]["Cause"]["constructors"]}


def test_every_relation_is_read_by_a_law():
    """A relation belongs to the schema when a law reads it. Lean finds, for each relation, the laws
    from which its accessor is reached through the module's own declarations."""
    assert set(PRINTOUT["reach"]) == set(PRINTOUT["relations"])
    for relation, readers in PRINTOUT["reach"].items():
        assert readers, f"{relation} is read by none of {FIXTURE['laws']}"
    assert {law_ for readers in PRINTOUT["reach"].values() for law_ in readers} == set(FIXTURE["laws"])


def test_flows_to_and_stratum_of_equal_lean():
    assert len(COMPUTED["flows"]) == 25
    for a, b, value in COMPUTED["flows"]:
        assert flows_to(Stratum[a], Stratum[b]) == (value == "true"), (a, b)
    bases = [
        Basis.record(Force.constitutive), Basis.record(Force.reportive), Basis.declaration(Force.constitutive),
        Basis.declaration(Force.reportive), Basis.definition(), Basis.consequence(), Basis.hypothesis(),
    ]
    assert [stratum_of(b).name for b in bases] == [name for _, name in COMPUTED["stratum"]]


@pytest.mark.parametrize("index", range(len(VECTORS["amounts"])))
def test_an_amount_equals_lean(index):
    expr, inputs = VECTORS["amounts"][index]
    value = evaluate(expr, lambda i: inputs[i] if i < len(inputs) else None)
    assert (None if value is None else f"{value.numerator}/{value.denominator}") == COMPUTED["amount"][str(index)]


def test_the_amounts_reach_both_a_value_and_its_absence():
    results = list(COMPUTED["amount"].values())
    assert sum(r is None for r in results) >= 5 and sum(r is not None for r in results) >= 10


@pytest.mark.parametrize("world,query", QUERIES)
def test_a_law_equals_lean(world, query):
    vector = VECTORS["worlds"][world]
    assert instances.answer(vector, vector["queries"][query]) == COMPUTED["answer"][f"{world}.{query}"], (
        vector["name"], vector["queries"][query][0],
    )


def test_the_worlds_reach_every_kind_of_answer():
    assert len(COMPUTED["answer"]) == len(QUERIES)
    kinds = {vector["queries"][q][0] for w, vector in enumerate(VECTORS["worlds"]) for q in range(len(vector["queries"]))}
    assert kinds == {
        "dues", "admits", "holds", "read", "filled_twice", "terms", "keeping", "state", "venue_allows", "rail_allows",
        "may_adjust", "force", "not_after",
    }
    answers = list(COMPUTED["answer"].values())
    assert True in answers and False in answers and None in answers
    assert "constitutive" in answers and "reportive" in answers


def by_name(name: str) -> dict:
    return next(v for v in VECTORS["worlds"] if v["name"] == name)


def test_an_occurrence_that_arrives_twice_is_one():
    vector = by_name("two fills of a direct member's order")
    once = World.start(vector["facts"]).after_all(vector["occurrences"])
    twice = World.start(vector["facts"]).after_all(vector["occurrences"]).after_all(vector["occurrences"])
    assert once.history.occurrences() == twice.history.occurrences()
    filled = next(q for q in vector["queries"] if q[0] == "filled_twice")
    assert law.read(twice, *filled[1:]) == F("10.37")


def test_a_rule_change_reaches_the_fills_after_it():
    vector = by_name("a fee schedule superseded between two fills")
    due = instances.answer(vector, vector["queries"][0])
    fees = [(posting[3], posting[1]) for posting in due if ":fee:" in posting[3]]
    assert fees == [("A:fee:fee-schedule@1", "-546/3125"), ("A:fee:fee-schedule@2", "-1293/100000")]


def test_what_the_desk_may_do_next_depends_on_what_has_happened():
    """The same order is admitted before another order rests, refused while that order's need is
    locked, and admitted again once its cancellation releases the lock."""
    vector = by_name("admission before, during and after a resting order")
    before, during, after = (instances.answer(vector, q) for q in vector["queries"][:3])
    assert (before, during, after) == (True, False, True)


def test_kalshis_worked_example_of_fee_rounding():
    """docs.kalshi.com/getting_started/fee_rounding: a buy with -$0.055 of revenue and a model fee
    of $0.00363825, at cent precision: the trade fee and the rounding fee come to exactly $0.005,
    and $0.001361 of rounding is carried."""
    rows = instances.Rows()
    v = instances.order_book(rows, precision=F(1, 100))
    m = instances.listed(rows, v, "A")
    order = instances.place(rows, v, m, 1, F(1), F("0.055"), T(10))
    instances.fill(rows, m, order, 1, F("0.055"), F(1), False, T(11))
    due = law.dues(rows.world(), T(20), v.account)
    fees = {p.performs: p.amount for p in due if p.performs in (m.fee, v.rounding)}
    assert fees[m.fee] == F("-0.003639") and fees[v.rounding] == F("-0.001361")
    assert sum(fees.values()) == F("-0.005")
    fill = FillFacts(occurrence("fill:1"), T(11), F(1), F("0.055"), False, True, False)
    amount, carries = instances.kalshi_rounding_fee(F(1, 100))
    payer = Payer(v.rounding, F(-1), instances.USD, False, amount, carries)
    env_of = lambda carried, net: law.env(rows.world(), T(11), v.account, None, law.fill_own(fill), carried, net)
    posted, carried = law.charge(lambda c, n: env_of(c, F("-0.058639")), None, (), [payer])
    assert posted[0].amount == F("-0.001361") and carried[0] == (v.rounding, (F("0.001361"),))


def test_the_two_kalshi_fee_terms_give_what_one_fill_is_charged():
    """The trade fee is the listing's and the rounding fee the account's. Together they give the
    fee Kalshi reports on a fill: $0.1748 and $0.0064 on 10 and 0.37 contracts at 52 cents."""
    vector = by_name("two fills of a direct member's order")
    due = instances.answer(vector, vector["queries"][0])
    fee = lambda fill: -sum(F(p[1]) for p in due if p[4] == fill and p[3] in ("A:fee:fee-schedule@1", "account:rounding"))
    assert (fee("fill:1"), fee("fill:2")) == (F("0.1748"), F("0.0064"))


def test_polymarket_us_published_fee_examples():
    """docs.polymarket.us/fees, Standard Fee Examples 1 to 5, at the coefficient 0.0695."""
    amount, carries = instances.pmus_fee_as_published(F(695, 10_000))
    payer = Payer(term("fee"), F(1), instances.USD, False, amount, carries)
    empty = World.start()
    for quantity, price, fee in (("1000", "0.10", "6.26"), ("100", "0.65", "1.58"), ("100", "0.30", "1.46"), ("100", "0.90", "0.63"), ("100", "0.50", "1.74")):
        fill = FillFacts(occurrence("fill"), T(0), F(quantity), F(price), False, True, False)
        posted, _ = law.charge(
            lambda c, n, fill=fill: law.env(empty, T(0), agreement("account"), None, law.fill_own(fill), c, n), None, (), [payer],
        )
        assert posted[0].amount == F(fee), (quantity, price)


def test_a_fact_is_typed_by_the_signature_down_to_the_kind_of_each_name():
    stated = Stated()
    stated.hold(Fact(Relation.issuer, instances.source("rulebook"), party("exchange")))
    content = TermContent(LegalRelation.duty, Conduct.keep(agreement("pool")))
    stated.hold(Fact(Relation.content, term("keep"), content))
    assert stated.value(Relation.content, term("keep")) is content
    assert stated.value(Relation.content, term("another")) is None
    with pytest.raises(TypeError):  # the subject is of another kind
        stated.hold(Fact(Relation.issuer, party("exchange"), party("exchange")))
    with pytest.raises(TypeError):  # the value is of another kind
        stated.hold(Fact(Relation.issuer, instances.source("fees"), term("exchange")))
    with pytest.raises(TypeError):  # a name inside the value is of another kind
        stated.hold(Fact(Relation.content, term("bad"), TermContent(LegalRelation.duty, Conduct.keep(party("pool")))))
    with pytest.raises(TypeError):  # an amount typed by another cause: a fill gives no limit to read
        bad = Conduct.pay(Cause.fill(), instances.USD, False, instances.own(StepInput.limit), ())
        stated.hold(Fact(Relation.content, term("bad"), TermContent(LegalRelation.duty, bad)))
    with pytest.raises(ValueError):  # one relation at one subject has one value
        stated.hold(Fact(Relation.issuer, instances.source("rulebook"), party("another")))


def test_an_entry_is_typed_by_the_mechanism_that_writes_it():
    history = History()
    posting = Stamped(T(1), Posting(instances.USD, F(1), False, term("adjust"), None))
    history.happen(Mechanism.keeper(agreement("account")), occurrence("p1"), posting)
    with pytest.raises(TypeError):
        history.happen(Mechanism.desk(), occurrence("p2"), posting)
    with pytest.raises(TypeError):
        history.happen(Mechanism.keeper(agreement("account")), Name(Kind.term, "p3"), posting)
    with pytest.raises(TypeError):
        history.happen(Mechanism.keeper(party("account")), occurrence("p4"), posting)


def test_an_rfc_3339_instant_is_read_exactly():
    ns = clock("utc-ns")
    assert rfc3339("2026-12-03T17:38:28.641358987Z", ns, 10**9) == Instant(ns, 1796319508641358987)
    assert rfc3339("2026-12-03T17:38:28Z", ns, 10**9).tick == 1796319508 * 10**9
    assert rfc3339("2026-12-03T22:38:28+05:00", ns, 10**9) == rfc3339("2026-12-03T17:38:28Z", ns, 10**9)
    assert rfc3339("2026-12-03T12:38:28.5-05:00", clock("utc-ms"), 1000).tick == 1796319508500
    for bad in ("2026-12-03 17:38:28Z", "2026-12-03T17:38:28", "2026-13-03T17:38:28Z", "2026-12-03T17:38:28.Z", "2026-12-03T17:38Z", "20261203T173828Z"):
        with pytest.raises(ValueError):
            rfc3339(bad, ns, 10**9)
    with pytest.raises(ValueError):  # finer than the clock's tick
        rfc3339("2026-12-03T17:38:28.6413Z", clock("utc-ms"), 1000)
