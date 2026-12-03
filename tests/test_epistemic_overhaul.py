"""Observation meaning and incremental relational work, checked independently."""

import datetime as dt
import itertools
from decimal import Decimal
from fractions import Fraction as F

import pytest
import z3

from semarb.core import epistemic as e


def test_finite_logic_quotients_preserve_collecting_semantics():
    operations = [(e.neg_m, e.neg5, 1), (e.and_m, e.and5, 2),
                  (e.or_m, e.or5, 2), (e.if_m, e.if5, 3), (e.and_k, e.kand5, 2)]
    for concrete, abstract, arity in operations:
        for args in itertools.product(e.ALL_B3_SUBSETS, repeat=arity):
            assert e.q5(e.lift(concrete, *args)) is abstract(*(e.q5(arg) for arg in args))
    for a, b, c in itertools.product(e.V5, repeat=3):
        assert e.kand5(e.kand5(a, b), c) is e.kand5(a, e.kand5(b, c))
        assert e.kand5(a, b) is e.kand5(b, a)
    assert e.and5(e.V5.bot, e.V5.D) is not e.and5(e.V5.D, e.V5.bot)


def test_types_remain_disjoint_before_hashing_and_membership():
    assert e.Scalar(True) != e.Scalar(1)
    assert len({e.Scalar(True), e.Scalar(1)}) == 2
    assert not e.observation_contains(e.Scalar(True), 1)
    assert not e.observation_contains(e.Scalar(1), True)
    assert not e.observation_contains(e.Interval(None, None), "one")
    assert not e.observation_contains(e.Interval(None, None), True)
    with pytest.raises(TypeError):
        e.FiniteSet([True, F(1)])
    with pytest.raises(TypeError):
        e.FiniteSet(["one", True])
    with pytest.raises(TypeError):
        e.Interval(True, True)
    with pytest.raises(TypeError):
        e.Interval(0, 1, domain="date")
    assert e.Scalar(Decimal("0.2")) == e.Scalar(F(1, 5))


def test_unbounded_interval_retains_its_domain_and_unknown_identity():
    for domain in ("number", "date", "datetime-naive", "datetime-aware", "any-ordered"):
        observation = e.Interval(None, None, domain=domain)
        assert e.intersect_observations(e.UNKNOWN, observation) == observation
        assert e.intersect_observations(observation, e.UNKNOWN) == observation
        assert not isinstance(observation, e.Unknown)
    for observations in ((e.Interval(None, None), e.Scalar("x")),
                         (e.Scalar("x"), e.Interval(None, None))):
        with pytest.raises(TypeError):
            e.intersect_observations(*observations)


def test_numeric_observation_algebra_against_set_membership():
    observations = [e.UNKNOWN, e.K_FACT, e.Scalar(-1), e.Scalar(0), e.FiniteSet([-1, 1]),
                    e.Interval(None, None, domain="number"), e.Interval(-1, 1),
                    e.Interval(-1, 1, False, False), e.Interval(None, 0, hi_closed=False),
                    e.Interval(0, None, lo_closed=False),
                    e.family(e.Interval(-2, -1), e.Interval(1, 2))]
    probes = [F(i, 2) for i in range(-6, 7)]
    for a, b in itertools.product(observations, repeat=2):
        meet = e.intersect_observations(a, b)
        join = e.family(a, b)
        assert meet == e.intersect_observations(b, a)
        assert join == e.family(b, a)
        for x in probes:
            assert e.observation_contains(meet, x) == (
                e.observation_contains(a, x) and e.observation_contains(b, x))
            assert e.observation_contains(join, x) == (
                e.observation_contains(a, x) or e.observation_contains(b, x))
        if meet is not e.K_FACT:
            witness = e.observation_witness(meet)
            assert e.observation_contains(a, witness) and e.observation_contains(b, witness)
    for a, b, c in itertools.product(observations, repeat=3):
        assert e.intersect_observations(e.intersect_observations(a, b), c) == e.intersect_observations(
            a, e.intersect_observations(b, c))
        assert e.family(e.family(a, b), c) == e.family(a, e.family(b, c))


def test_direct_family_construction_validates_and_normalizes():
    family = e.Family((e.Interval(2, 4), e.Interval(0, 3), e.Scalar(4)))
    assert family.pieces == (e.Interval(0, 4),)
    assert e.intersect_observations(family) == e.Interval(0, 4)
    assert e.intersect_observations(e.Family(())) is e.K_FACT
    for pieces in ((e.Scalar("text"),), (e.UNKNOWN,), (e.Scalar(1), e.Scalar(dt.date.today()))):
        with pytest.raises(TypeError):
            e.Family(pieces)


def test_calendar_dates_are_discrete_and_have_exact_unbounded_arithmetic():
    start = dt.date(2026, 1, 1)
    tomorrow = start + dt.timedelta(days=1)
    assert e.intersect_observations(e.Interval(start, tomorrow, False, False)) is e.K_FACT
    merged = e.family(e.Scalar(start), e.Scalar(tomorrow))
    assert merged == e.Interval(start, tomorrow)
    assert e.observation_contains(merged, start)
    assert not e.observation_contains(merged, tomorrow + dt.timedelta(days=1))
    beyond_host = e.Interval(dt.date.max, None, False)
    witness = e.observation_witness(beyond_host)
    assert witness.ordinal == dt.date.max.toordinal() + 1
    assert e.observation_contains(beyond_host, witness)
    with pytest.raises(ValueError):
        witness.to_date()


def test_dense_timestamps_have_actual_interior_witnesses_and_timezone_identity():
    start = dt.datetime(2026, 1, 1)
    end = start + dt.timedelta(microseconds=1)
    interval = e.Interval(start, end, False, False)
    witness = e.observation_witness(interval)
    assert isinstance(witness, e.Timestamp)
    assert start < witness < end
    assert e.observation_contains(interval, witness)
    assert not e.observation_contains(interval, start)
    assert not e.observation_contains(interval, end)
    with pytest.raises(ValueError):
        witness.to_datetime()
    assert e.Timestamp(start).to_datetime() == start
    nested = e.Interval(e.Timestamp(start), witness, False, False)
    nested_witness = e.observation_witness(nested)
    assert start < nested_witness < witness
    assert e.observation_contains(nested, nested_witness)
    local = dt.datetime(2026, 1, 1, 12, tzinfo=dt.timezone(dt.timedelta(hours=2)))
    utc = dt.datetime(2026, 1, 1, 10, tzinfo=dt.timezone.utc)
    assert e.Scalar(local) == e.Scalar(utc)
    assert e.observation_contains(e.Scalar(local), utc)
    assert not e.observation_contains(e.Scalar(local), utc.replace(tzinfo=None))
    with pytest.raises(TypeError):
        e.Interval(local, utc.replace(tzinfo=None))


def test_empty_observations_cannot_return_a_witness():
    for observation in (e.K_FACT, e.FiniteSet([]), e.Interval(1, 0), e.Interval(0, 0, False)):
        with pytest.raises(e.FactualContradiction):
            e.observation_witness(observation)


def test_direct_facts_construction_reconciles_observations_and_dimensions():
    x = e.Quantity("x", e.DIMENSIONLESS)
    facts = e.RelationalFacts(((x, e.Interval(0, 3)), (x, e.Interval(1, 2))))
    assert facts.observations == ((x, e.Interval(1, 2)),)
    with pytest.raises(TypeError):
        e.RelationalFacts(((x, e.Scalar(True)),))
    with pytest.raises(e.DimensionError):
        e.RelationalFacts(((x, e.UNKNOWN), (e.Quantity("x", e.Dimension.base("USD")), e.UNKNOWN)))
    with pytest.raises(e.DimensionError):
        facts.observe(x, e.Measurement(e.Scalar(1), e.Dimension.base("USD")))
    contradiction = facts.observe(x, e.Measurement(e.Scalar(4), e.DIMENSIONLESS))
    assert contradiction.witness() is None
    with pytest.raises(TypeError):
        contradiction.observe(x, e.Measurement(e.Scalar(True), e.DIMENSIONLESS))
    with pytest.raises(TypeError):
        e.RelationalFacts(((x, e.K_FACT), (x, e.Scalar("invalid"))))


def test_relational_sign_and_contradiction_semantics():
    a, b = (e.Quantity(name, e.DIMENSIONLESS) for name in ("a", "b"))
    facts = e.RelationalFacts().relate(e.RelationalAssertion(a, e.Rel.EQ, F(3, 10), b))
    query = e.RelationalAssertion(a, e.Rel.GE, F(7, 20), b)
    decision = e.decide(facts, query)
    assert decision.verdict is e.V5.U
    assert query.holds(decision.witness_yes)
    assert not query.holds(decision.witness_no)
    assert e.decide(facts.relate(e.RelationalAssertion(b, e.Rel.LE, beta=0)), query).verdict is e.V5.top
    assert e.decide(facts.relate(e.RelationalAssertion(b, e.Rel.GT, beta=0)), query).verdict is e.V5.bot
    contradiction = facts.observe(b, e.Measurement(e.Scalar(2), e.DIMENSIONLESS)).observe(
        a, e.Measurement(e.Scalar(1), e.DIMENSIONLESS))
    assert e.decide(contradiction, query).verdict is e.V5.K
    assert e.RelationalFacts().relate(e.RelationalAssertion(a, e.Rel.LT, 1, a)).witness() is None


def test_independent_components_reuse_actual_work_across_updates(monkeypatch):
    quantities = [e.Quantity(f"q{i:02d}", e.DIMENSIONLESS) for i in range(24)]
    facts = e.RelationalFacts(tuple((q, e.FiniteSet([0, 1])) for q in quantities))
    calls = []
    original = e._feasible_point

    def counted(constraints, variables):
        calls.append(tuple(variables))
        return original(constraints, variables)

    monkeypatch.setattr(e, "_feasible_point", counted)
    first = facts.witness()
    assert first is not None and len(calls) == len(quantities)
    calls.clear()
    assert facts.witness() == first
    assert calls == []
    first[quantities[-1].name] = F(100)
    assert facts.witness()[quantities[-1].name] in (0, 1)
    updated = facts.observe(quantities[0], e.Measurement(e.Scalar(1), e.DIMENSIONLESS))
    assert updated.witness()[quantities[0].name] == 1
    assert calls == [(quantities[0].name,)]
    calls.clear()
    joined = updated.relate(e.RelationalAssertion(quantities[0], e.Rel.EQ, 1, quantities[1]))
    point = joined.witness()
    assert point[quantities[0].name] == point[quantities[1].name] == 1
    assert all(set(names) == {quantities[0].name, quantities[1].name} for names in calls)
    calls.clear()
    query = e.RelationalAssertion(quantities[-1], e.Rel.EQ, beta=0)
    decision = e.decide(joined, query)
    assert decision.verdict is e.V5.U
    assert all(names == (quantities[-1].name,) for names in calls)
    calls.clear()
    assert e.decide(joined, query) == decision
    assert calls == []


def test_relational_results_against_an_independent_exact_solver():
    a, b = (e.Quantity(name, e.DIMENSIONLESS) for name in ("a", "b"))
    za, zb = z3.Reals("observation_test_a observation_test_b")
    zv = {"a": za, "b": zb}
    relations = [e.RelationalAssertion(a, e.Rel.LE, F(1, 2), b, beta=1),
                 e.RelationalAssertion(a, e.Rel.GT, -1, b, beta=0),
                 e.RelationalAssertion(a, e.Rel.EQ, 1, b),
                 e.RelationalAssertion(b, e.Rel.NE, beta=0)]
    query = e.RelationalAssertion(a, e.Rel.LT, F(2), b)

    def symbolic(assertion):
        right = z3.RealVal(str(assertion.beta.value))
        if assertion.rhs is not None:
            right += z3.RealVal(str(assertion.alpha.value)) * zv[assertion.rhs.name]
        left = zv[assertion.lhs.name]
        return {e.Rel.LT: lambda: left < right, e.Rel.LE: lambda: left <= right,
                e.Rel.EQ: lambda: left == right, e.Rel.GE: lambda: left >= right,
                e.Rel.GT: lambda: left > right, e.Rel.NE: lambda: left != right}[assertion.rel]()

    for mask in range(1 << len(relations)):
        selected = tuple(relation for index, relation in enumerate(relations) if mask & (1 << index))
        facts = e.RelationalFacts(((a, e.FiniteSet([-1, 0, 1])), (b, e.Interval(-2, 2, False, True))), selected)
        decision = e.decide(facts, query)
        states = []
        for positive, witness in ((True, decision.witness_yes), (False, decision.witness_no)):
            solver = z3.Solver()
            solver.add(z3.Or(za == -1, za == 0, za == 1), zb > -2, zb <= 2)
            solver.add(*(symbolic(relation) for relation in selected))
            solver.add(symbolic(query) if positive else z3.Not(symbolic(query)))
            possible = solver.check() == z3.sat
            states.append(possible)
            assert (witness is not None) == possible
            if witness is not None:
                assert all(relation.holds(witness) for relation in selected)
                assert query.holds(witness) == positive
                assert all(e.observation_contains(obs, witness[q.name]) for q, obs in facts.observations)
        expected = {(True, True): e.V5.U, (True, False): e.V5.top,
                    (False, True): e.V5.bot, (False, False): e.V5.K}[tuple(states)]
        assert decision.verdict is expected
