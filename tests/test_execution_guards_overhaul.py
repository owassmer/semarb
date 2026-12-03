"""Independent equations, finite-state references and positive execution tests."""

from fractions import Fraction as F
import math

import pytest

from semarb.core.execution_guards import (
    Channel, CredalBand, DualESRMonitor, EquityFloorBreach,
    FundedCredalRiskBudget, FundedESR, INFORMED, UNINFORMED,
    KernelMonotonicityError, PhysicalQueueKernel, QueueCancelPolicy,
    first_order_dominates, verify_monotone_kernel,
)


def budget(reserve=0):
    return FundedCredalRiskBudget(
        1, F(1, 100), CredalBand(F(49, 100), F(52, 100)),
        CredalBand(F(50, 100), F(51, 100)), reserve,
    )


def test_touch_policy_and_fixed_size_have_exact_feasible_boundaries():
    r = budget()
    touch = r.quote(F(1, 2), F(51, 100), 2, F(1, 100))
    assert (touch.bid, touch.bid_size) == (F(1, 2), F(1))
    assert (touch.ask, touch.ask_size) == (F(51, 100), F(1))
    fixed = r.quote(F(1, 2), F(51, 100), 2, F(1, 100), fixed_size=True)
    assert (fixed.bid, fixed.bid_size) == (F(49, 100), F(2))
    assert (fixed.ask, fixed.ask_size) == (F(52, 100), F(2))
    assert r.quote_admissible(touch) and r.quote_admissible(fixed)
    # Test the exact limiting price, not merely the price selected by quote().
    for size in (F(1, 7), F(1), F(2), F(17, 3)):
        bid = r.max_admissible_bid_price(size)
        ask = r.min_admissible_ask_price(size)
        assert r.bid_admissible(bid, size)
        assert not r.bid_admissible(bid + F(1, 10**12), size)
        assert r.ask_admissible(ask, size)
        assert not r.ask_admissible(ask - F(1, 10**12), size)


def test_quote_uses_constant_work_as_tick_shrinks(monkeypatch):
    r = budget()
    calls = []
    original = r.bid_admissible
    def counted(*args):
        calls.append(args)
        return original(*args)
    monkeypatch.setattr(r, "bid_admissible", counted)
    for exponent in (2, 9, 30, 100):
        quote = r.quote(F(1, 2), F(51, 100), 100, F(1, 10**exponent), fixed_size=True)
        assert r.quote_admissible(quote)
    assert len(calls) == 4  # Our explicit checks; construction never scans ticks.


def test_price_size_bounds_agree_with_direct_cash_and_inventory_equations():
    for inventory in (F(-3), F(-1, 2), F(0), F(1, 2), F(3)):
        r = budget(F(1, 1000))
        r.inventory = inventory
        # Supply positive headroom independently of the sign of inventory.
        mark = inventory * (r.sym_band.lo if inventory >= 0 else r.sym_band.hi)
        r.cash = r.floor + F(1, 20) - mark + abs(inventory) * r.delta_shock
        for price in (F(2, 5), F(49, 100), F(1, 2), F(51, 100), F(3, 5)):
            for buy in (True, False):
                maximum = r.max_bid_size(price) if buy else r.max_ask_size(price)
                for size in (F(0), F(1, 10), F(1), F(3), F(10)):
                    q = inventory + size if buy else inventory - size
                    cash = r.cash - price * size if buy else r.cash + price * size
                    equity = cash + q * (r.sym_band.lo if q >= 0 else r.sym_band.hi)
                    clamp = price <= r.adv_band.lo if buy else price >= r.adv_band.hi
                    expected = size == 0 or (clamp and equity - abs(q) * r.delta_shock >= r.floor)
                    assert (maximum is None or size <= maximum) == expected


def test_partial_and_simultaneous_fills_preserve_the_actual_floor():
    for bought in (F(0), F(1, 4), F(1, 2), F(1)):
        for sold in (F(0), F(1, 4), F(1, 2), F(1)):
            r = budget()
            quote = r.quote(F(1, 2), F(51, 100), 2, F(1, 100))
            r.fill_both(quote, bought, sold)
            assert r.equity >= r.floor


def test_shock_recovery_reports_actual_deficit_worsening_and_can_trade():
    r = FundedCredalRiskBudget(
        10, F(1, 10), CredalBand(F(49, 100), F(3, 5)),
        CredalBand(F(1, 2), F(11, 20)),
    )
    r.fill_bid(F(1, 2), 10)
    with pytest.raises(EquityFloorBreach):
        r.update_bands(CredalBand(F(2, 5), F(3, 5)), CredalBand(F(9, 20), F(11, 20)))
    assert r.reserve_depleted
    assert r.max_bid_size(F(9, 20)) == 0
    assert r.max_ask_size(F(11, 20)) >= 10
    assert r.ask_admissible(F(11, 20), r.max_ask_size(F(11, 20)))
    before = r.equity
    r.fill_ask(F(11, 20), 2)
    assert r.equity > before and r.equity < r.floor
    # Still below the original floor, but an improving update is not a new breach.
    receipt = r.update_bands(CredalBand(F(41, 100), F(3, 5)), CredalBand(F(9, 20), F(11, 20)))
    assert receipt.equity_after > receipt.equity_before
    with pytest.raises(EquityFloorBreach):
        r.update_bands(CredalBand(F(3, 10), F(3, 5)), CredalBand(F(9, 20), F(11, 20)))
    assert r.quote(F(2, 5), F(11, 20), 20, F(1, 100)).ask_size >= 8


def kernel(cap=7):
    return PhysicalQueueKernel(
        physical_depth_cap=cap, market_order=F(1, 5), cancel_per_lot=F(1, 100),
        join=F(1, 10), sweep=[F(1, 10)] + [F(1, 20 * depth) for depth in range(1, cap + 1)],
    )


def independent_law(k, ahead, depth):
    """Enumerate individual lots and event rates; do not call transitions()."""
    law = {}
    total = F(0)
    def add(outcome, rate):
        nonlocal total
        total += rate
        law[outcome] = law.get(outcome, F(0)) + rate / k.uniformization_rate
    add(INFORMED, k.sweep[depth])
    add(UNINFORMED if ahead == 0 else (ahead - 1, depth - 1), k.market_order)
    for lot in range(depth - 1):
        add((ahead - 1, depth - 1) if lot < ahead else (ahead, depth - 1), k.cancel_per_lot)
    add((ahead, depth + 1) if depth < k.physical_depth_cap else (ahead, depth), k.join)
    add((ahead, depth), k.uniformization_rate - total)
    return {outcome: probability for outcome, probability in law.items() if probability}


def independent_dense_values(k, horizon, gain, loss):
    states = [(ahead, depth) for depth in range(1, k.physical_depth_cap + 1) for ahead in range(depth)]
    values = [{state: F(0) for state in states} for _ in range(horizon + 1)]
    for t in range(horizon - 1, -1, -1):
        for state in states:
            hold = F(0)
            for outcome, probability in independent_law(k, *state).items():
                payoff = gain if outcome is UNINFORMED else -loss if outcome is INFORMED else values[t + 1][outcome]
                hold += probability * payoff
            values[t][state] = max(F(0), hold)
    return values


def test_physical_kernel_matches_individual_lot_process_and_stochastic_order():
    k = kernel()
    for depth in range(1, k.physical_depth_cap + 1):
        for ahead in range(depth):
            law = dict(k.transitions(0, ahead, depth))
            assert law == independent_law(k, ahead, depth)
            assert sum(law.values()) == 1
            for outcome in law:
                if isinstance(outcome, tuple):
                    assert 0 <= outcome[0] < outcome[1] <= k.physical_depth_cap
    verify_monotone_kernel(k, 2)
    assert first_order_dominates({UNINFORMED: F(1)}, {INFORMED: F(1)})
    assert not first_order_dominates({INFORMED: F(1)}, {UNINFORMED: F(1)})
    with pytest.raises(KernelMonotonicityError):
        PhysicalQueueKernel(3, F(1, 10), 0, 0, [0, F(1, 10), F(1, 5), F(1, 5)])


def test_reachable_state_solver_matches_independent_dense_optimum():
    k, horizon = kernel(), 5
    gain, loss = F(1, 100), F(3, 100)
    expected = independent_dense_values(k, horizon, gain, loss)
    lazy = QueueCancelPolicy(k, horizon, {0: (gain, loss)}, cache_depth=0)
    eager = QueueCancelPolicy(k, horizon, {0: (gain, loss)}, cache_depth=3)
    actions = set()
    for t in range(horizon + 1):
        previous_threshold = -1
        for depth in range(1, k.physical_depth_cap + 1):
            holding = []
            for ahead in range(depth):
                value = expected[t][ahead, depth]
                assert lazy.value(0, t, ahead, depth) == eager.value(0, t, ahead, depth) == value
                assert lazy.should_cancel(0, ahead, depth, t) == (value == 0)
                actions.add(value > 0)
                if value > 0:
                    holding.append(ahead)
            threshold = lazy.threshold(0, t, depth)
            assert holding == list(range(threshold + 1))
            assert threshold >= previous_threshold
            previous_threshold = threshold
    assert actions == {False, True}


def test_uncached_states_use_physical_model_and_discrete_reachability():
    k = PhysicalQueueKernel(20, F(1, 2), 0, F(1, 4), [0] * 21)
    p = QueueCancelPolicy(k, 4, {0: (1, 1)}, cache_depth=1)
    assert p.value(0, 0, 3, 18) > 0  # Needed advances plus fill fit the horizon.
    assert not p.should_cancel(0, 3, 18, 0)
    assert p.should_cancel(0, 4, 18, 0)
    assert dict(k.transitions(0, 3, 18))[(3, 19)] == F(1, 4)
    with pytest.raises(ValueError, match="physical"):
        p.value(0, 0, 0, 21)  # Beyond the explicit model capacity, not its cache.


def test_generic_monotone_kernel_does_not_inherit_unit_advance_theorem():
    class BatchedFlow(PhysicalQueueKernel):
        def transitions(self, t, queue_ahead, depth):
            return [(UNINFORMED, F(1))]
    k = BatchedFlow(4, 0, 0, 0, [0] * 5)
    policy = QueueCancelPolicy(k, 1, {0: (F(1, 100), F(1, 25))})
    assert policy.value(0, 0, 3, 4) == F(1, 100)
    assert not policy.should_cancel(0, 3, 4, 0)


def test_funded_esr_matches_independent_recurrence_and_exact_stakes():
    process, reference, stake = FundedESR(), F(0), F(0)
    for e, w in ((F(1, 2), F(1, 4)), (F(2), F(1, 2)), (F(0), F(3, 4)), (F(3, 2), F(1, 8))):
        reference = (reference + w) * e
        stake += w
        process.settled(float(e), w)
        assert process.R == float(reference)
        assert process.S == stake
    before = (process.R, process.S, process.log_R)
    process.called_off()
    assert (process.R, process.S, process.log_R) == before
    for _ in range(10000):
        process.settled(.5, F(1, 2))
    assert 0 < process.R <= 1
    assert math.isfinite(process.log_R)
    for _ in range(1100):
        process.settled(2, 1)
    assert process.R == math.inf and math.isfinite(process.log_R)


@pytest.mark.parametrize("outcome", [0., 1.])
def test_directional_streams_preserve_stake_and_evidence_across_book_ticks(outcome):
    monitor = DualESRMonitor(16)
    for _ in range(60):
        monitor.observe_resolution(outcome, .4, .6, 1, 1)
        before = tuple((monitor.channel(c).R, monitor.channel(c).S)
                       for c in (Channel.SEMANTIC_ABOVE, Channel.SEMANTIC_BELOW))
        for _ in range(20):
            monitor.settled(.5, Channel.TOXICITY, F(1, 10))
        assert tuple((monitor.channel(c).R, monitor.channel(c).S)
                     for c in (Channel.SEMANTIC_ABOVE, Channel.SEMANTIC_BELOW)) == before
    assert monitor.alarmed
    assert monitor.channel(Channel.SEMANTIC_ABOVE).S == 30
    assert monitor.channel(Channel.SEMANTIC_BELOW).S == 30
    assert monitor.S == 180
    before = (monitor.R, monitor.S, monitor.alarm_stake)
    monitor.void_resolution()
    assert (monitor.R, monitor.S, monitor.alarm_stake) == before


def test_resolution_is_one_atomic_observation_for_the_alarm():
    monitor = DualESRMonitor(11)
    monitor.channel(Channel.SEMANTIC_BELOW).settled(10)
    assert not monitor.alarmed and monitor.R == 10
    monitor.observe_resolution(1, .5, .5, 2, 2)
    assert monitor.R == 1 and monitor.S == 2
    assert not monitor.alarmed
