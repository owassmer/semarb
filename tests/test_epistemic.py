"""Gate 1 (algebraic parity) and Gate 2 (sign partition and dimensions), plus the
N4, pre-collapse settlement and observation algebras."""

from __future__ import annotations

import datetime as dt
import itertools
import random
from fractions import Fraction as Fr

import pytest
import z3
from hypothesis import given
from hypothesis import strategies as st

from semarb.core.epistemic import (
    ALL_B3_SUBSETS,
    B3,
    DIMENSIONLESS,
    K_FACT,
    N4,
    UNKNOWN,
    V5,
    B3Subset,
    Dimension,
    DimensionError,
    FactualContradiction,
    Family,
    FiniteSet,
    Interval,
    Magnitude,
    Measurement,
    PayoffInterval,
    Quantity,
    RelationalAssertion,
    RelationalFacts,
    RootLabel,
    Scalar,
    Settlement,
    VenueDisputeMap,
    and5,
    and_k,
    and_m,
    collect,
    decide,
    default_clause,
    family,
    guard,
    if5,
    if_m,
    intersect_observations,
    kand5,
    kand5_all,
    lift,
    neg5,
    neg_m,
    observation_contains,
    observe_root,
    op_norm,
    or5,
    or_m,
    override,
    payoff_hull,
    percent,
    q5,
    world_payoff,
)

ALL_V5 = list(V5)
ALL_N4 = list(N4)


# --------------------------------------------------------------------------- #
# Gate 1: exhaustive algebraic parity
# --------------------------------------------------------------------------- #


def test_v5_is_a_congruence_for_the_mccarthy_lift_on_all_648_tuples():
    checked = violations = 0
    for (s,) in itertools.product(ALL_B3_SUBSETS, repeat=1):
        checked += 1
        violations += q5(lift(neg_m, s)) is not neg5(q5(s))
    for a, b in itertools.product(ALL_B3_SUBSETS, repeat=2):
        checked += 2
        violations += q5(lift(and_m, a, b)) is not and5(q5(a), q5(b))
        violations += q5(lift(or_m, a, b)) is not or5(q5(a), q5(b))
    for c, t, e in itertools.product(ALL_B3_SUBSETS, repeat=3):
        checked += 1
        violations += q5(lift(if_m, c, t, e)) is not if5(q5(c), q5(t), q5(e))
    assert checked == 8 + 64 + 64 + 512 == 648
    assert violations == 0


def test_and5_or5_kand5_are_associative_on_all_125_triples():
    for op in (and5, or5, kand5):
        triples = list(itertools.product(ALL_V5, repeat=3))
        assert len(triples) == 125
        assert sum(op(op(x, y), z) is not op(x, op(y, z)) for x, y, z in triples) == 0


def test_kand5_is_a_congruence_for_the_kleene_lift_on_all_64_pairs():
    pairs = list(itertools.product(ALL_B3_SUBSETS, repeat=2))
    assert len(pairs) == 64
    assert sum(q5(lift(and_k, a, b)) is not kand5(q5(a), q5(b)) for a, b in pairs) == 0


def test_and5_is_not_commutative_and_kand5_is():
    def non_commuting(op):
        return {(x, y) for x, y in itertools.product(ALL_V5, repeat=2) if op(x, y) is not op(y, x)}

    assert non_commuting(and5) == {(V5.bot, V5.D), (V5.D, V5.bot)}
    assert non_commuting(or5) == {(V5.top, V5.D), (V5.D, V5.top)}
    assert non_commuting(kand5) == set()
    assert and5(V5.bot, V5.D) is V5.bot and and5(V5.D, V5.bot) is V5.D
    assert kand5(V5.bot, V5.D) is V5.bot and kand5(V5.D, V5.bot) is V5.bot


def test_five_classes_are_all_needed():
    """Every two classes are told apart at the root by some context, so none can be merged."""
    sizes = {v: sum(q5(s) is v for s in ALL_B3_SUBSETS) for v in ALL_V5}
    assert sizes == {V5.top: 1, V5.bot: 1, V5.U: 1, V5.D: 4, V5.K: 1}
    contexts = [lambda x: x, lambda x: if5(x, V5.top, V5.top)]
    for x, y in itertools.combinations(ALL_V5, 2):
        assert any(observe_root(c(x)) is not observe_root(c(y)) for c in contexts), (x, y)
    # The pair that a four-state abstraction merges:
    assert if5(V5.U, V5.top, V5.top) is V5.top
    assert if5(V5.D, V5.top, V5.top) is V5.D


def test_d_is_read_as_unsettled_only_at_the_root():
    assert observe_root(V5.D) is RootLabel.unsettled
    assert observe_root(V5.U) is RootLabel.unsettled
    assert observe_root(V5.K) is RootLabel.inconsistent
    assert observe_root(V5.top) is RootLabel.yes and observe_root(V5.bot) is RootLabel.no
    # Inside a formula D and U behave differently.
    assert and5(V5.D, V5.bot) is V5.D and and5(V5.U, V5.bot) is V5.bot


def test_k_is_absorbing_in_every_operator():
    for x, y in itertools.product(ALL_V5, repeat=2):
        assert and5(V5.K, x) is and5(x, V5.K) is V5.K
        assert or5(V5.K, x) is or5(x, V5.K) is V5.K
        assert kand5(V5.K, x) is kand5(x, V5.K) is V5.K
        assert if5(V5.K, x, y) is if5(x, V5.K, y) is if5(x, y, V5.K) is V5.K
    assert neg5(V5.K) is V5.K


def test_u_or_bot_is_u():
    """``{T, F} or {F}`` collects to ``{T, F}``.  (Lean stubs v2 say ``bot`` here.)"""
    assert lift(or_m, B3Subset.of(B3.T, B3.F), B3Subset.of(B3.F)) == B3Subset.of(B3.T, B3.F)
    assert or5(V5.U, V5.bot) is V5.U


@given(st.lists(st.sampled_from(ALL_B3_SUBSETS), min_size=1, max_size=4))
def test_nary_folds_match_the_lift_of_left_to_right_evaluation(subsets):
    def chain(op):
        def run(*values):
            out = values[0]
            for v in values[1:]:
                out = op(out, v)
            return out

        return run

    for op_m, op_5 in ((and_m, and5), (or_m, or5)):
        folded = q5(subsets[0])
        for s in subsets[1:]:
            folded = op_5(folded, q5(s))
        assert q5(lift(chain(op_m), *subsets)) is folded
    assert q5(lift(chain(and_k), *subsets)) is kand5_all(q5(s) for s in subsets)


def test_kand5_all_of_nothing_is_top():
    assert kand5_all([]) is V5.top


# --------------------------------------------------------------------------- #
# N4
# --------------------------------------------------------------------------- #


def test_op_norm_is_a_commutative_non_idempotent_monoid():
    assert op_norm(N4.top, N4.top) is N4.kRule
    assert op_norm(N4.bot, N4.bot) is N4.kRule
    assert op_norm(N4.top, N4.bot) is N4.kRule
    for x in ALL_N4:
        assert op_norm(N4.uGap, x) is op_norm(x, N4.uGap) is x
    for x, y in itertools.product(ALL_N4, repeat=2):
        assert op_norm(x, y) is op_norm(y, x)
        if N4.uGap not in (x, y):
            assert op_norm(x, y) is N4.kRule
    for x, y, z in itertools.product(ALL_N4, repeat=3):
        assert op_norm(op_norm(x, y), z) is op_norm(x, op_norm(y, z))


def test_override_is_an_associative_monoid_and_not_commutative():
    for x in ALL_N4:
        assert override(N4.uGap, x) is override(x, N4.uGap) is x
    for x, y in itertools.product(ALL_N4, repeat=2):
        assert override(x, y) is (y if x is N4.uGap else x)
    for x, y, z in itertools.product(ALL_N4, repeat=3):
        assert override(override(x, y), z) is override(x, override(y, z))
    assert override(N4.top, N4.bot) is not override(N4.bot, N4.top)


def test_guard_and_default_clause():
    for c in ALL_N4:
        assert guard(True, c) is c and guard(False, c) is N4.uGap
    # No exception fires: the guarded base decides.
    assert default_clause([N4.uGap, N4.uGap], True, N4.bot) is N4.bot
    assert default_clause([], False, N4.bot) is N4.uGap
    # One exception fires: it overrides the base.
    assert default_clause([N4.uGap, N4.top], True, N4.bot) is N4.top
    # Two fire, even with the same value: a clash, whatever the base says.
    assert default_clause([N4.top, N4.top], True, N4.top) is N4.kRule
    for exceptions in itertools.product(ALL_N4, repeat=3):
        for fires, c in itertools.product((True, False), ALL_N4):
            combined = op_norm(op_norm(exceptions[0], exceptions[1]), exceptions[2])
            assert default_clause(exceptions, fires, c) is override(combined, guard(fires, c))


def test_algebra_rejects_foreign_types():
    with pytest.raises(TypeError):
        op_norm(V5.top, N4.top)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        guard(1, N4.top)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        and5(N4.top, V5.top)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        B3Subset(1, 0, 0)  # type: ignore[arg-type]


# --------------------------------------------------------------------------- #
# Pre-collapse settlement: K_fact versus K_rule
# --------------------------------------------------------------------------- #

fractions01 = st.fractions(min_value=0, max_value=1, max_denominator=50)


def test_b3subset_is_the_eight_element_powerset():
    assert len(set(ALL_B3_SUBSETS)) == 8
    assert {s.mask for s in ALL_B3_SUBSETS} == set(range(8))
    for s in ALL_B3_SUBSETS:
        assert B3Subset.of(*s.members()) == s
        assert s.is_empty == (len(s) == 0)
        assert (s.has_T, s.has_F, s.has_disp) == (B3.T in s, B3.F in s, B3.disp in s)


def test_dispute_map_fixes_everything_but_the_gap():
    for target in B3:
        rho = VenueDisputeMap(target)
        assert rho(N4.top) is B3.T and rho(N4.bot) is B3.F and rho(N4.kRule) is B3.disp
        assert rho(N4.uGap) is target


@given(st.lists(st.sampled_from(ALL_N4), max_size=6), st.sampled_from(list(B3)))
def test_k_fact_is_the_empty_world_set_and_k_rule_is_a_realizable_dispute(verdicts, gap_target):
    rho = VenueDisputeMap(gap_target)
    subset = collect(rho, verdicts)
    assert subset.is_empty == (len(verdicts) == 0)
    if N4.kRule in verdicts:
        assert subset.has_disp and not subset.is_empty


@given(
    st.lists(st.sampled_from(ALL_N4), min_size=1, max_size=6),
    st.data(),
    st.sampled_from(list(B3)),
    fractions01,
    fractions01,
)
def test_collecting_image_and_hull_shrink_under_fact_accumulation(verdicts, data, gap_target, d0, d1):
    rho, phi = VenueDisputeMap(gap_target), Settlement.binary(min(d0, d1), max(d0, d1))
    keep = data.draw(st.lists(st.booleans(), min_size=len(verdicts), max_size=len(verdicts)))
    refined = [v for v, k in zip(verdicts, keep) if k]
    coarse, fine = collect(rho, verdicts), collect(rho, refined)
    assert fine <= coarse
    if refined:
        assert payoff_hull(fine, phi).issubset(payoff_hull(coarse, phi))


@given(fractions01, fractions01)
def test_payoff_hull_is_exact_on_all_seven_non_empty_subsets(d0, d1):
    lo, hi = min(d0, d1), max(d0, d1)
    phi = Settlement.binary(lo, hi)
    points = {B3.T: (Fr(1), Fr(1)), B3.F: (Fr(0), Fr(0)), B3.disp: (lo, hi)}
    for subset in ALL_B3_SUBSETS:
        if subset.is_empty:
            continue
        hull = payoff_hull(subset, phi)
        assert hull.lo == min(points[b][0] for b in subset.members())
        assert hull.hi == max(points[b][1] for b in subset.members())


def test_payoff_hull_refuses_v5_and_the_empty_subset():
    phi = Settlement.binary("1/2", "1/2")
    for value in V5:
        with pytest.raises(TypeError):
            payoff_hull(value, phi)  # type: ignore[arg-type]
    with pytest.raises(FactualContradiction):
        payoff_hull(B3Subset.of(), phi)


def test_any_sound_evaluator_on_v5_is_strictly_wider_than_the_pre_collapse_hull():
    """Prop. 10.3(2): the best a post-V5 evaluator can do on D is the hull of its whole class."""
    phi = Settlement.binary("1/2", "1/2")
    in_d = [s for s in ALL_B3_SUBSETS if q5(s) is V5.D]
    assert len(in_d) == 4
    forced = payoff_hull(in_d[0], phi)
    for s in in_d[1:]:
        forced = forced.hull(payoff_hull(s, phi))
    assert forced == PayoffInterval(0, 1)
    strictly_narrower = [s for s in in_d if payoff_hull(s, phi) != forced]
    assert set(strictly_narrower) == {
        B3Subset.of(B3.disp),
        B3Subset.of(B3.T, B3.disp),
        B3Subset.of(B3.F, B3.disp),
    }
    assert payoff_hull(B3Subset.of(B3.disp), phi) == PayoffInterval("1/2", "1/2")


def test_belnap_meet_certifies_a_losing_trade_where_collecting_semantics_does_not():
    """Prop. 10.3(3), first counterexample: A is unknown, B clashes in both worlds."""
    phi, rho = Settlement.binary("1/2", "1/2"), VenueDisputeMap(B3.F)
    # World-wise: A and B evaluated inside each world, then collected.
    world_values = []
    for a in (N4.bot, N4.top):  # w0, w1
        b = N4.kRule
        # sequential conjunction on verdicts: a false A short-circuits, a true A exposes the clash
        world_values.append(a if a is N4.bot else b)
    subset = collect(rho, world_values)
    assert subset == B3Subset.of(B3.F, B3.disp)
    hull = payoff_hull(subset, phi)
    assert hull == PayoffInterval(0, "1/2")
    # Belnap's truth-order meet sends (U, K) to "false", i.e. a payoff of exactly 0.
    belnap_claim = PayoffInterval(0, 0)
    short_price = Fr(1, 10)
    assert short_price - belnap_claim.hi > 0  # looks riskless
    assert short_price - hull.hi == Fr(-2, 5)  # loses 0.40 in the clash world


def test_pruning_a_clash_world_as_k_fact_certifies_a_losing_trade():
    """Prop. 10.3(3), second counterexample."""
    rho = VenueDisputeMap(B3.F)
    r1 = {"w0": N4.top, "w1": N4.bot}
    r2 = {"w0": N4.top, "w1": N4.kRule}
    pruned = [w for w in r1 if r2[w] is not N4.kRule]
    assert collect(rho, [r1[w] for w in pruned]) == B3Subset.of(B3.T)  # "X1 surely pays 1"
    kept = collect(rho, r1.values())
    assert kept == B3Subset.of(B3.T, B3.F)
    assert payoff_hull(kept, Settlement.binary(0, 1)).lo - Fr(3, 5) == Fr(-3, 5)
    assert world_payoff(r2["w1"], rho, Settlement.binary("1/2", "1/2")) == PayoffInterval("1/2", "1/2")


# --------------------------------------------------------------------------- #
# Observations
# --------------------------------------------------------------------------- #

small = st.fractions(min_value=-4, max_value=4, max_denominator=4)


@st.composite
def intervals(draw):
    a, b = draw(small), draw(small)
    lo, hi = min(a, b), max(a, b)
    lo_v = None if draw(st.integers(0, 9)) == 0 else lo
    hi_v = None if draw(st.integers(0, 9)) == 0 else hi
    return Interval(lo_v, hi_v, draw(st.booleans()), draw(st.booleans()))


simple_observations = st.one_of(
    st.just(UNKNOWN),
    st.just(K_FACT),
    small.map(Scalar),
    intervals(),
    st.lists(small, max_size=4).map(FiniteSet),
)
observations = st.one_of(
    simple_observations, st.lists(simple_observations, min_size=1, max_size=3).map(lambda xs: family(*xs))
)
probes = [Fr(n, 8) for n in range(-36, 37)]


def members(obs):
    return {p for p in probes if observation_contains(obs, p)}


@given(observations, observations)
def test_intersection_is_exactly_set_intersection(a, b):
    assert members(intersect_observations(a, b)) == members(a) & members(b)


@given(observations, observations, observations)
def test_intersection_laws(a, b, c):
    canonical = intersect_observations
    assert canonical(UNKNOWN, a) == canonical(a, UNKNOWN) == canonical(a)
    assert canonical(K_FACT, a) is K_FACT and canonical(a, K_FACT) is K_FACT
    assert canonical(a, a) == canonical(a)
    assert canonical(a, b) == canonical(b, a)
    assert canonical(canonical(a, b), c) == canonical(a, canonical(b, c)) == canonical(a, b, c)


@given(observations, observations)
def test_canonical_forms_separate_different_sets(a, b):
    left, right = intersect_observations(a), intersect_observations(b)
    if members(left) != members(right):
        assert left != right


@given(st.lists(simple_observations, min_size=1, max_size=4), st.randoms())
def test_family_expansion_does_not_depend_on_member_order(parts, rng):
    shuffled = list(parts)
    rng.shuffle(shuffled)
    assert family(*parts) == family(*shuffled)
    union = set().union(*(members(p) for p in parts))
    assert members(family(*parts)) == union


def test_intersection_examples():
    assert intersect_observations(Interval(1, 3), Interval(2, 4)) == Interval(2, 3)
    assert intersect_observations(Interval(1, 2), Interval(2, 3)) == Scalar(2)
    assert intersect_observations(Interval(1, 2, True, False), Interval(2, 3)) is K_FACT
    assert intersect_observations(Scalar(5), Scalar(5)) == Scalar(5)
    assert intersect_observations(Scalar(5), Scalar(6)) is K_FACT
    assert intersect_observations(FiniteSet([1, 2, 3, 4]), Interval(2, 4, False, True)) == FiniteSet([3, 4])
    assert intersect_observations(FiniteSet([10, 20]), Interval(15, None)) == Scalar(20)
    assert intersect_observations(Interval(None, None), Scalar(1)) == Scalar(1)
    assert intersect_observations() is UNKNOWN
    windows = family(Interval(0, 1), Interval(2, 3, False, False), Scalar(5))
    assert isinstance(windows, Family)
    # Strings are atoms in an observation, so numbers are given as numbers.
    assert intersect_observations(windows, Interval(Fr(1, 2), Fr(5, 2))) == family(
        Interval(Fr(1, 2), 1), Interval(2, Fr(5, 2), False, True)
    )


@given(small, small, small, st.booleans(), st.booleans())
def test_pieces_that_touch_merge_into_one_canonical_interval(x, y, z, left_closed, right_closed):
    a, m, b = sorted((x, y, z))
    if not a < m < b:
        return
    whole = Interval(a, b, left_closed, right_closed)
    left_open_at_m = Interval(a, m, left_closed, False)
    right_open_at_m = Interval(m, b, False, right_closed)
    # [a, m) + [m, b] and [a, m] + (m, b] and [a, m) + {m} + (m, b] are all [a, b].
    assert family(left_open_at_m, Interval(m, b, True, right_closed)) == whole
    assert family(Interval(a, m, left_closed, True), right_open_at_m) == whole
    assert family(left_open_at_m, Scalar(m), right_open_at_m) == whole
    # [a, m) + (m, b] misses m and stays two pieces.
    split = family(left_open_at_m, right_open_at_m)
    assert isinstance(split, Family) and len(split.pieces) == 2
    assert not observation_contains(split, m)
    assert intersect_observations(split, whole) == split


def test_no_width_cutoff_on_tiny_intervals():
    tiny = Fr(1, 10**13)
    assert intersect_observations(Interval(0, tiny), Interval(tiny / 2, 1)) == Interval(tiny / 2, tiny)
    assert intersect_observations(Interval(0, tiny, True, False), Interval(tiny, 1)) is K_FACT
    assert intersect_observations(Scalar(tiny), Interval(0, 1, False, True)) == Scalar(tiny)


def test_atoms_and_dates():
    assert intersect_observations(FiniteSet(["USD", "EUR"]), FiniteSet(["EUR", "GBP"])) == Scalar("EUR")
    assert intersect_observations(Scalar("USD"), Scalar("EUR")) is K_FACT
    assert intersect_observations(Scalar(True), FiniteSet([True, False])) == Scalar(True)
    window = Interval(dt.date(2026, 1, 1), dt.date(2026, 3, 31))
    assert intersect_observations(window, Scalar(dt.date(2026, 2, 1))) == Scalar(dt.date(2026, 2, 1))
    assert intersect_observations(window, Scalar(dt.date(2026, 4, 1))) is K_FACT
    with pytest.raises(TypeError):
        intersect_observations(Scalar("USD"), Scalar(1))
    with pytest.raises(TypeError):
        intersect_observations(Interval(0, 1), Scalar("USD"))
    with pytest.raises(TypeError):
        intersect_observations(window, Scalar(1))
    with pytest.raises(TypeError):
        Interval("a", "b")


# --------------------------------------------------------------------------- #
# Gate 2: sign partition, dimensions, relational assertions
# --------------------------------------------------------------------------- #

USD = Dimension.base("USD")
SHARE = Dimension.base("share")
A = Quantity("A", USD)
B = Quantity("B", USD)
rationals = st.fractions(min_value=-20, max_value=20, max_denominator=30)
nonzero_gap = st.fractions(min_value=Fr(1, 30), max_value=10, max_denominator=30)


def measured(obs, dimension=USD):
    return Measurement(obs, dimension)


@given(rationals, nonzero_gap, nonzero_gap)
def test_sign_trichotomy_for_a_ge_c1_b_given_a_eq_c2_b(c2, gap, magnitude):
    """With ``A = c2 B`` and ``c2 < c1``:  ``A >= c1 B``  iff  ``B <= 0``."""
    c1 = c2 + gap
    facts = RelationalFacts().relate(RelationalAssertion(A, "==", c2, B))
    query = RelationalAssertion(A, ">=", c1, B)

    # B strictly negative, B exactly zero, and the whole closed region B <= 0: yes.
    for obs in (Scalar(-magnitude), Scalar(0), Interval(None, 0)):
        decision = decide(facts.observe(B, measured(obs)), query)
        assert decision.verdict is V5.top and decision.label is RootLabel.yes
        assert decision.witness_no is None
        assert query.holds(decision.witness_yes)

    # B strictly positive, pointwise and as an open region: no.
    for obs in (Scalar(magnitude), Interval(0, None, False, False)):
        decision = decide(facts.observe(B, measured(obs)), query)
        assert decision.verdict is V5.bot and decision.label is RootLabel.no
        assert decision.witness_yes is None
        assert not query.holds(decision.witness_no)

    # Nothing stated about B: both regions are admissible.
    decision = decide(facts, query)
    assert decision.verdict is V5.U and decision.label is RootLabel.unsettled
    yes, no = decision.witness_yes, decision.witness_no
    assert yes["B"] < 0 and yes["A"] == c2 * yes["B"] and yes["A"] >= c1 * yes["B"]
    assert no["B"] > 0 and no["A"] == c2 * no["B"] and no["A"] < c1 * no["B"]

    # A band straddling zero is still unsettled, with one witness on each side.
    straddle = decide(facts.observe(B, measured(Interval(-magnitude, magnitude))), query)
    assert straddle.verdict is V5.U
    assert -magnitude <= straddle.witness_yes["B"] <= 0 < straddle.witness_no["B"] <= magnitude


@given(rationals, nonzero_gap, nonzero_gap)
def test_sign_partition_mirrors_when_c2_exceeds_c1(c1, gap, magnitude):
    c2 = c1 + gap
    facts = RelationalFacts().relate(RelationalAssertion(A, "==", c2, B))
    query = RelationalAssertion(A, ">=", c1, B)
    assert decide(facts.observe(B, measured(Scalar(magnitude))), query).verdict is V5.top
    assert decide(facts.observe(B, measured(Scalar(0))), query).verdict is V5.top
    assert decide(facts.observe(B, measured(Scalar(-magnitude))), query).verdict is V5.bot
    assert decide(facts, query).verdict is V5.U
    # Equal coefficients: the query is the fact, weakened.
    same = RelationalFacts().relate(RelationalAssertion(A, "==", c1, B))
    assert decide(same, query).verdict is V5.top


def test_no_sign_prior_is_synthesized_from_a_dimension():
    """A dollar amount is not assumed positive, or non-negative, because it is in dollars."""
    facts = RelationalFacts().relate(RelationalAssertion(A, "==", Fr(1, 2), B))
    query = RelationalAssertion(A, ">=", 1, B)
    decision = decide(facts, query)
    assert decision.verdict is V5.U
    assert decision.witness_yes["B"] < 0
    non_negative = RelationalAssertion(B, ">=", beta=0)
    assert decide(RelationalFacts(), non_negative).verdict is V5.U
    assert decide(facts, non_negative).verdict is V5.U
    # A record that mentions B without stating a value says nothing about its sign either.
    silent = facts.observe(B, measured(UNKNOWN))
    assert dict(silent.observations)[B] is UNKNOWN
    assert decide(silent, query).verdict is V5.U and decide(silent, query).witness_yes["B"] < 0
    assert decide(silent, non_negative).verdict is V5.U
    # Once stated, B > 0 does settle it.
    assert decide(facts.relate(RelationalAssertion(B, ">", beta=0)), query).verdict is V5.bot


def test_the_division_free_form_is_defined_at_zero():
    """At ``B = 0`` a ratio ``A / B`` is undefined; ``A >= c1 * B`` reads ``0 >= 0``."""
    facts = (
        RelationalFacts()
        .relate(RelationalAssertion(A, "==", Fr(1, 3), B))
        .observe(B, measured(Scalar(0)))
    )
    decision = decide(facts, RelationalAssertion(A, ">=", Fr(9, 2), B))
    assert decision.verdict is V5.top
    assert decision.witness_yes == {"A": Fr(0), "B": Fr(0)}
    assert decide(facts, RelationalAssertion(A, ">", Fr(9, 2), B)).verdict is V5.bot


def test_binding_a_dimensionless_ratio_onto_a_dollar_amount_is_a_type_error():
    drawn, commitment = Quantity("drawn", USD), Quantity("commitment", USD)
    with pytest.raises(DimensionError):
        RelationalFacts().observe(drawn, Measurement(Scalar(Fr(35, 100)), DIMENSIONLESS))
    with pytest.raises(TypeError):  # DimensionError is a TypeError
        RelationalFacts().observe(drawn, Measurement(Interval(0, 1), DIMENSIONLESS))
    with pytest.raises(DimensionError):  # a bare non-zero offset is dimensionless
        RelationalAssertion(drawn, ">=", beta=Fr(35, 100))
    with pytest.raises(DimensionError):
        RelationalAssertion(drawn, "==", percent(35), commitment, beta=percent(5))
    with pytest.raises(DimensionError):  # a percentage cannot turn shares into dollars
        RelationalAssertion(drawn, "==", percent(35), Quantity("shares", SHARE))
    with pytest.raises(DimensionError):
        RelationalFacts().observe(drawn, measured(Scalar(1))).observe(
            Quantity("drawn", SHARE), Measurement(Scalar(1), SHARE)
        )


def test_the_same_ratio_bound_multiplicatively_settles():
    drawn, commitment = Quantity("drawn", USD), Quantity("commitment", USD)
    facts = (
        RelationalFacts()
        .relate(RelationalAssertion(drawn, "==", percent(35), commitment))
        .observe(commitment, measured(Scalar(200)))
    )
    at_least_50 = RelationalAssertion(drawn, ">=", beta=Magnitude(50, USD))
    decision = decide(facts, at_least_50)
    assert decision.verdict is V5.top and decision.witness_yes["drawn"] == 70
    assert decide(facts, RelationalAssertion(drawn, ">", beta=Magnitude(70, USD))).verdict is V5.bot
    # A coefficient with units relates quantities of different dimensions.
    shares, price = Quantity("shares", SHARE), Magnitude(Fr(5, 2), USD / SHARE)
    value = Quantity("value", USD)
    priced = (
        RelationalFacts()
        .relate(RelationalAssertion(value, "==", price, shares))
        .observe(shares, Measurement(Interval(10, 20), SHARE))
    )
    assert decide(priced, RelationalAssertion(value, ">=", beta=Magnitude(25, USD))).verdict is V5.top
    assert decide(priced, RelationalAssertion(value, ">=", beta=Magnitude(30, USD))).verdict is V5.U


def test_contradictory_record_is_k_not_unsettled():
    facts = (
        RelationalFacts()
        .relate(RelationalAssertion(A, "==", 2, B))
        .observe(A, measured(Scalar(5)))
        .observe(B, measured(Scalar(3)))
    )
    decision = decide(facts, RelationalAssertion(A, ">=", 1, B))
    assert decision.verdict is V5.K and decision.label is RootLabel.inconsistent
    clash = RelationalFacts().observe(A, measured(Scalar(1))).observe(A, measured(Scalar(2)))
    assert dict(clash.observations)[A] is K_FACT
    assert decide(clash, RelationalAssertion(A, ">=", beta=0)).verdict is V5.K


def test_accumulated_observations_intersect():
    facts = RelationalFacts().observe(A, measured(Interval(1, 3))).observe(A, measured(Interval(2, 4)))
    assert dict(facts.observations)[A] == Interval(2, 3)
    assert decide(facts, RelationalAssertion(A, ">=", beta=Magnitude(2, USD))).verdict is V5.top
    assert decide(facts, RelationalAssertion(A, "!=", beta=Magnitude(Fr(5, 2), USD))).verdict is V5.U


def _z3_verdict(observations, assertions, query) -> V5:
    variables: dict[str, z3.ArithRef] = {}

    def var(name):
        return variables.setdefault(name, z3.Real(name))

    def num(x: Fr):
        return z3.RealVal(f"{x.numerator}/{x.denominator}")

    def encode(a: RelationalAssertion):
        right = num(a.beta.value)
        if a.rhs is not None:
            right = right + num(a.alpha.value) * var(a.rhs.name)
        left = var(a.lhs.name)
        return {"<": left < right, "<=": left <= right, "==": left == right,
                ">=": left >= right, ">": left > right, "!=": left != right}[a.rel.value]

    base = [encode(a) for a in assertions]
    for quantity, (lo, hi, lo_closed, hi_closed) in observations:
        v = var(quantity.name)
        base.append(v >= num(lo) if lo_closed else v > num(lo))
        base.append(v <= num(hi) if hi_closed else v < num(hi))

    def sat(extra):
        solver = z3.Solver()
        solver.add(*base, extra)
        return solver.check() == z3.sat

    yes, no = sat(encode(query)), sat(z3.Not(encode(query)))
    return V5.U if yes and no else V5.top if yes else V5.bot if no else V5.K


def test_decisions_agree_with_z3_on_random_relational_systems():
    rng = random.Random(20261202)
    names = [Quantity(n, USD) for n in "ABCD"]
    relations = ["<", "<=", "==", ">=", ">", "!="]
    seen = {v: 0 for v in V5}
    for _ in range(400):
        def coefficient():
            return Fr(rng.randint(-6, 6), rng.randint(1, 4))

        def assertion():
            lhs, rhs = rng.sample(names, 2)
            if rng.random() < 0.25:
                return RelationalAssertion(lhs, rng.choice(relations), beta=Magnitude(coefficient(), USD))
            return RelationalAssertion(
                lhs, rng.choice(relations), coefficient(), rhs, Magnitude(coefficient(), USD)
            )

        assertions = [assertion() for _ in range(rng.randint(1, 4))]
        observed = []
        facts = RelationalFacts()
        for a in assertions:
            facts = facts.relate(a)
        for quantity in rng.sample(names, rng.randint(0, 2)):
            lo = coefficient()
            hi = lo + Fr(rng.randint(0, 6), rng.randint(1, 3))
            closed = (rng.random() < 0.5, rng.random() < 0.5) if hi > lo else (True, True)
            facts = facts.observe(quantity, measured(Interval(lo, hi, *closed)))
            observed.append((quantity, (lo, hi, *closed)))
        query = assertion()
        decision = decide(facts, query)
        assert decision.verdict is _z3_verdict(observed, assertions, query)
        seen[decision.verdict] += 1
        for witness, expected in ((decision.witness_yes, True), (decision.witness_no, False)):
            if witness is not None:
                assert all(a.holds(witness) for a in assertions)
                assert query.holds(witness) is expected
                for quantity, obs in facts.observations:
                    assert observation_contains(obs, witness[quantity.name])
    assert all(seen[v] > 0 for v in (V5.top, V5.bot, V5.U, V5.K)) and seen[V5.D] == 0
