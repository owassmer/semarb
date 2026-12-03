"""Gate 5: one-tick queue alpha with an equity floor (Thm. 5.3, Prop. 5.6, Thm. 6.2).

Soundness: worst-case equity never falls below ``W_0 - B_0`` on any path, a
refunded ticket moves nothing, and the false-alarm run length is at least
``A``.  Completeness: on a one-cent book inside a three-cent credal band the
funded budget trades at the touch and earns the spread where the static clamp
never trades, and the monitor cancels ahead of every sweep.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as Fr

import pytest
from hypothesis import given
from hypothesis import strategies as st

from semarb.core.execution_guards import (
    INFORMED,
    UNINFORMED,
    Channel,
    CredalBand,
    CredalUpdateKind,
    DualESRMonitor,
    EquityFloorBreach,
    FundedCredalRiskBudget,
    FundedESR,
    InadmissibleFill,
    KernelMonotonicityError,
    MonotoneQueueKernel,
    QueueCancelPolicy,
    Quote,
    betting_e_value,
    calibration_e_values,
    depletion_fraction,
    first_order_dominates,
    verify_monotone_kernel,
)

CENT = Fr(1, 100)
BEST_BID, BEST_ASK = Fr(50, 100), Fr(51, 100)
SYM = CredalBand("0.49", "0.52")  # three cents wide
ADV = CredalBand("0.50", "0.51")  # one cent wide: the book itself


def mark_to_credal(cash: Fr, inventory: Fr, band: CredalBand) -> Fr:
    """``W + max(0, q) p_lo - max(0, -q) p_hi``, as in the Lean statement."""
    return cash + max(Fr(0), inventory) * band.lo - max(Fr(0), -inventory) * band.hi


def static_clamp() -> FundedCredalRiskBudget:
    return FundedCredalRiskBudget(100, 0, SYM, ADV)


def funded(budget=1, delta_shock=0) -> FundedCredalRiskBudget:
    return FundedCredalRiskBudget(100, budget, SYM, ADV, delta_shock)


# --------------------------------------------------------------------------- #
# The funded budget on the gate's book
# --------------------------------------------------------------------------- #


def test_static_clamp_sits_behind_the_touch_and_the_funded_budget_joins_it():
    clamp = static_clamp().quote(BEST_BID, BEST_ASK, 1, CENT)
    assert (clamp.bid, clamp.ask) == (Fr(49, 100), Fr(52, 100))  # one tick behind on each side
    assert clamp.bid < BEST_BID and clamp.ask > BEST_ASK
    assert not static_clamp().bid_admissible(BEST_BID, Fr(1, 10**9))
    assert static_clamp().max_bid_size(BEST_BID) == 0 == static_clamp().max_ask_size(BEST_ASK)

    budget = funded()
    touch = budget.quote(BEST_BID, BEST_ASK, 1, CENT)
    assert touch == Quote(BEST_BID, Fr(1), BEST_ASK, Fr(1))
    # Thm. 5.3(3): feasible at the touch exactly while B_t covers the credal deficit.
    assert budget.max_bid_size(BEST_BID) == budget.available_budget / (BEST_BID - SYM.lo) == 100
    assert budget.max_ask_size(BEST_ASK) == budget.available_budget / (SYM.hi - BEST_ASK) == 100
    assert budget.bid_admissible(BEST_BID, 100) and not budget.bid_admissible(BEST_BID, 100 + Fr(1, 10**9))


def test_adversarial_band_is_a_hard_clamp_whatever_the_budget():
    rich = FundedCredalRiskBudget(100, 50, SYM, CredalBand("0.495", "0.515"))
    assert not rich.bid_admissible(BEST_BID, 1) and not rich.ask_admissible(BEST_ASK, 1)
    assert rich.max_bid_size(BEST_BID) == 0
    quote = rich.quote(BEST_BID, BEST_ASK, 1, CENT)
    assert (quote.bid, quote.ask) == (Fr(49, 100), Fr(52, 100))
    with pytest.raises(InadmissibleFill):
        rich.fill_bid(BEST_BID, 1)
    with pytest.raises(ValueError):
        FundedCredalRiskBudget(100, 1, ADV, SYM)  # adversarial band must sit inside


def test_simultaneous_fills_are_checked_against_the_quote():
    budget = funded()
    quote = budget.quote(BEST_BID, BEST_ASK, 5, CENT)
    budget.fill_both(quote, 5, 2)  # both sides in one instant, the ask only partly
    assert budget.inventory == 3 and budget.cash == 100 - 5 * BEST_BID + 2 * BEST_ASK
    state = (budget.cash, budget.inventory)
    with pytest.raises(InadmissibleFill):  # more than was quoted
        budget.fill_both(quote, 6, 0)
    with pytest.raises(InadmissibleFill):  # a quote the budget would not have made
        budget.fill_both(Quote(BEST_BID, Fr(500), BEST_ASK, Fr(1)), 1, 1)
    with pytest.raises(InadmissibleFill):  # inside the adversarial band
        budget.fill_both(Quote(BEST_BID + CENT / 2, Fr(1), BEST_ASK, Fr(1)), 1, 1)
    assert state == (budget.cash, budget.inventory)
    with pytest.raises(InadmissibleFill):
        static_clamp().fill_both(Quote(BEST_BID, Fr(1), BEST_ASK, Fr(1)), 1, 1)


def test_round_trip_is_self_funding_under_every_measure():
    for bid, ask, size in [(BEST_BID, BEST_ASK, Fr(3)), (Fr(50, 100), Fr(52, 100), Fr(7, 2))]:
        budget = funded()
        before = budget.available_budget
        budget.fill_bid(bid, size)
        assert budget.equity == 100 - size * (bid - SYM.lo) >= budget.floor
        budget.fill_ask(ask, size)
        assert budget.inventory == 0
        assert budget.available_budget - before == (ask - bid) * size > 0
        assert budget.floor == 99  # the floor does not move
        # With no inventory the mark does not depend on the band at all.
        for band in (SYM, CredalBand("0.01", "0.99"), CredalBand("0.50", "0.50")):
            assert mark_to_credal(budget.cash, budget.inventory, band) == budget.equity


amounts = st.fractions(min_value=0, max_value=30, max_denominator=4)
prices = st.fractions(min_value=Fr(40, 100), max_value=Fr(60, 100), max_denominator=200)


@given(st.fractions(min_value=-30, max_value=30, max_denominator=4), amounts, prices, amounts, prices)
def test_equity_transitions_of_lemma_5_2(inventory, buy_size, bid, sell_size, ask):
    lo, hi = SYM.lo, SYM.hi
    cash = Fr(100)
    equity = mark_to_credal(cash, inventory, SYM)
    # (1) buy fill, in each of the three sign regimes
    after = mark_to_credal(cash - bid * buy_size, inventory + buy_size, SYM)
    if inventory >= 0:
        assert after - equity == (lo - bid) * buy_size
    elif inventory + buy_size <= 0:
        assert after - equity == (hi - bid) * buy_size
    else:
        assert after - equity == -inventory * (hi - bid) + (inventory + buy_size) * (lo - bid)
    # (2) sell fill
    sold = mark_to_credal(cash + ask * sell_size, inventory - sell_size, SYM)
    if inventory <= 0:
        assert sold - equity == (ask - hi) * sell_size
    elif inventory - sell_size >= 0:
        assert sold - equity == (ask - lo) * sell_size
    else:
        assert sold - equity == inventory * (ask - lo) + (sell_size - inventory) * (ask - hi)
    # (3) both at once, with bid <= ask
    if bid <= ask:
        both = mark_to_credal(cash - bid * buy_size + ask * sell_size, inventory + buy_size - sell_size, SYM)
        assert both >= min(after, sold)
    # (4) a nested band never lowers equity
    nested = CredalBand(lo + Fr(1, 300), hi - Fr(1, 400))
    assert mark_to_credal(cash, inventory, nested) >= equity


def test_max_size_is_the_exact_boundary_of_admissibility():
    rng = random.Random(4)
    tiny = Fr(1, 10**12)
    bounded = 0
    for _ in range(400):
        budget = funded(budget=Fr(rng.randint(0, 8), 4), delta_shock=Fr(rng.randint(0, 3), 200))
        for _ in range(rng.randint(0, 4)):  # walk to a random admissible state
            quote = budget.quote(BEST_BID, BEST_ASK, Fr(rng.randint(1, 30)), CENT)
            if rng.random() < 0.5 and quote.bid_size:
                budget.fill_bid(quote.bid, quote.bid_size)
            elif quote.ask_size:
                budget.fill_ask(quote.ask, quote.ask_size)
        bid = Fr(rng.randint(44, 50), 100)
        ask = Fr(rng.randint(51, 57), 100)
        for limit, admissible in (
            (budget.max_bid_size(bid), lambda s: budget.bid_admissible(bid, s)),
            (budget.max_ask_size(ask), lambda s: budget.ask_admissible(ask, s)),
        ):
            if limit is None:
                assert admissible(Fr(10**9))
            else:
                assert admissible(limit) and not admissible(limit + tiny)
                bounded += 1
    assert bounded > 200


# --------------------------------------------------------------------------- #
# The floor on every path
# --------------------------------------------------------------------------- #


def run_adversarial_path(rng: random.Random, steps: int, delta_shock: Fr) -> tuple[int, Fr]:
    """Random and worst-case fills, nested collapses, and outward shocks of at most ``delta_shock``.

    Returns the number of events applied and the smallest ``equity - floor`` seen.
    """
    lo, hi = rng.randint(40, 49), rng.randint(52, 60)
    adv_lo = rng.randint(lo, hi)
    sym, adv = CredalBand(Fr(lo, 100), Fr(hi, 100)), CredalBand(Fr(adv_lo, 100), Fr(rng.randint(adv_lo, hi), 100))
    budget = FundedCredalRiskBudget(100, Fr(rng.randint(0, 12), 4), sym, adv, delta_shock)
    floor = budget.floor
    slack = budget.equity - floor
    events = 0
    for _ in range(steps):
        kind = rng.random()
        wide = budget.sym_band.widened(Fr(2, 100))
        if kind < 0.55:  # a quote on the tick grid, then a one-sided or simultaneous fill
            size = Fr(rng.randint(1, 60), rng.choice([1, 2, 4]))
            touch_bid = Fr(rng.randint(int(wide.lo * 100), int(budget.adv_band.lo * 100)), 100)
            touch_ask = Fr(rng.randint(math.ceil(budget.adv_band.hi * 100), math.ceil(wide.hi * 100)), 100)
            quote = budget.quote(touch_bid, touch_ask, size, CENT)
            assert budget.quote_admissible(quote)
            share = rng.choice([Fr(1), Fr(1), Fr(1, 2), Fr(1, 7)])  # full and partial fills
            which = rng.random()
            if which < 0.4:
                budget.fill_bid(quote.bid, quote.bid_size * share)
            elif which < 0.8:
                budget.fill_ask(quote.ask, quote.ask_size * share)
            else:
                budget.fill_both(quote, quote.bid_size * share, quote.ask_size * rng.choice([Fr(1), Fr(1, 3)]))
        elif kind < 0.70:  # the adversary takes everything the budget will give at the worst price
            if rng.random() < 0.5:
                limit = budget.max_bid_size(budget.adv_band.lo)
                budget.fill_bid(budget.adv_band.lo, min(limit, Fr(500)) if limit is not None else Fr(500))
            else:
                limit = budget.max_ask_size(budget.adv_band.hi)
                budget.fill_ask(budget.adv_band.hi, min(limit, Fr(500)) if limit is not None else Fr(500))
        elif kind < 0.85:  # a fact arrives: the band contracts
            lo, hi = budget.sym_band.lo, budget.sym_band.hi
            new_lo = lo + (hi - lo) * Fr(rng.randint(0, 3), 10)
            new_hi = hi - (hi - new_lo) * Fr(rng.randint(0, 3), 10)
            mid = (new_lo + new_hi) / 2
            before = budget.equity
            receipt = budget.update_bands(CredalBand(new_lo, new_hi), CredalBand(mid, mid))
            assert receipt.kind is CredalUpdateKind.NESTED and budget.equity >= before
        elif kind < 0.95:  # a structural break of at most delta_shock, taken while the reserve is intact
            if budget.reserved_equity >= floor:
                lo, hi = budget.sym_band.lo, budget.sym_band.hi
                shift_lo = delta_shock * rng.choice([0, Fr(1, 2), 1])
                shift_hi = delta_shock * rng.choice([0, Fr(1, 2), 1])
                band = CredalBand(lo - shift_lo, hi + shift_hi)
                receipt = budget.update_bands(band, CredalBand(max(band.lo, budget.adv_band.lo), min(band.hi, budget.adv_band.hi)))
                assert receipt.floor_held
                if max(shift_lo, shift_hi) > 0:
                    assert receipt.kind is CredalUpdateKind.SHOCK_WITHIN_RESERVE
        else:  # a fill the budget never quoted is refused and changes nothing
            state = (budget.cash, budget.inventory)
            with pytest.raises(InadmissibleFill):
                budget.fill_bid(budget.adv_band.lo + Fr(1, 1000), 1)
            with pytest.raises(InadmissibleFill):
                budget.fill_ask(budget.adv_band.hi - Fr(1, 1000), 1)
            assert state == (budget.cash, budget.inventory)
        events += 1
        equity = budget.equity
        assert equity == mark_to_credal(budget.cash, budget.inventory, budget.sym_band)
        assert equity >= floor, "worst-case equity fell below W_0 - B_0"
        slack = min(slack, equity - floor)
    return events, slack


def test_equity_floor_holds_on_100_000_adversarial_events():
    rng = random.Random(20261202)
    events, tightest = 0, None
    for path in range(500):
        delta = Fr(rng.choice([0, 1, 2, 3]), 100)
        count, slack = run_adversarial_path(rng, 200, delta)
        events += count
        tightest = slack if tightest is None else min(tightest, slack)
    assert events == 100_000
    assert tightest == 0  # the floor is reached exactly, and never crossed


def test_shock_reserve_is_what_stands_between_a_structural_break_and_the_floor():
    shocked = CredalBand("0.47", "0.52")  # lower edge drops two cents: not nested
    # Without a reserve the budget fills to the floor and the break takes it through.
    bare = funded(delta_shock=0)
    bare.fill_bid(BEST_BID, bare.max_bid_size(BEST_BID))
    assert bare.equity == bare.floor
    with pytest.raises(EquityFloorBreach) as breach:
        bare.update_bands(shocked, ADV)
    assert breach.value.receipt.kind is CredalUpdateKind.SHOCK_BEYOND_RESERVE
    assert breach.value.receipt.equity_after == 99 - 100 * Fr(2, 100) == 97
    assert bare.sym_band == shocked  # the world moved; the breach is reported, not hidden

    # With |q| * delta_shock held back, the same break lands exactly on the floor.
    reserved = funded(delta_shock=Fr(2, 100))
    size = reserved.max_bid_size(BEST_BID)
    assert size == Fr(1) / (BEST_BID - SYM.lo + Fr(2, 100)) == Fr(100, 3)
    reserved.fill_bid(BEST_BID, size)
    assert reserved.shock_reserve == size * Fr(2, 100)
    assert reserved.reserved_equity == reserved.floor < reserved.equity
    receipt = reserved.update_bands(shocked, ADV)
    assert receipt.kind is CredalUpdateKind.SHOCK_WITHIN_RESERVE and receipt.shift == Fr(2, 100)
    assert reserved.equity == reserved.floor  # |q| * delta is tight
    # The reserve is now spent: nothing that adds risk is quoted, selling down is.
    assert not reserved.bid_admissible(BEST_BID, 1)
    assert reserved.ask_admissible(BEST_ASK, size)
    reserved.fill_ask(BEST_ASK, size)
    assert reserved.inventory == 0 and reserved.equity > reserved.floor

    # A break larger than the reserve is classified as such even when the floor survives it.
    light = funded(delta_shock=Fr(1, 100))
    light.fill_bid(BEST_BID, 1)
    receipt = light.update_bands(CredalBand("0.40", "0.52"), ADV)
    assert receipt.kind is CredalUpdateKind.SHOCK_BEYOND_RESERVE and receipt.floor_held


def test_after_a_shock_a_fill_must_also_keep_equity_at_the_floor():
    """Reserve spent, short, adversarial band high in the symmetric band.

    A bid that covers the short and flips long can leave the reserved worst
    case no worse while taking plain worst-case equity through the floor.
    """
    sym, adv, delta = CredalBand("0.40", "0.60"), CredalBand("0.58", "0.60"), Fr(5, 100)
    budget = FundedCredalRiskBudget(100, Fr(1, 2), sym, adv, delta)
    budget.fill_ask("0.60", 10)
    assert budget.equity == 100 and budget.reserved_equity == budget.floor
    receipt = budget.update_bands(CredalBand("0.40", "0.65"), adv)
    assert receipt.kind is CredalUpdateKind.SHOCK_WITHIN_RESERVE
    assert budget.equity == budget.floor and budget.reserved_equity < budget.floor  # reserve spent

    bid = Fr(58, 100)

    def after(size):
        cash, inventory = budget.cash - bid * size, budget.inventory + size
        equity = mark_to_credal(cash, inventory, budget.sym_band)
        return equity, equity - abs(inventory) * delta

    # Cover 10 and go long 5: reserved equity improves, equity drops below the floor.
    equity, reserved = after(15)
    assert reserved > budget.reserved_equity and equity < budget.floor
    assert not budget.bid_admissible(bid, 15)
    with pytest.raises(InadmissibleFill):
        budget.fill_bid(bid, 15)
    # Cover 10 and go long 3: both improve.
    equity, reserved = after(13)
    assert reserved > budget.reserved_equity and equity >= budget.floor
    assert budget.bid_admissible(bid, 13)
    limit = budget.max_bid_size(bid)
    assert budget.bid_admissible(bid, limit) and not budget.bid_admissible(bid, limit + Fr(1, 10**9))
    budget.fill_bid(bid, limit)
    assert budget.equity >= budget.floor


# --------------------------------------------------------------------------- #
# Funded asynchronous E-SR
# --------------------------------------------------------------------------- #


def test_called_off_leaves_the_state_alone_and_is_not_a_settled_ticket_with_e_equal_one():
    monitor = DualESRMonitor(1000.0)
    assert (monitor.R, monitor.S) == (0.0, 0)
    monitor.called_off()
    assert (monitor.R, monitor.S) == (0.0, 0)  # not (1, 0), not (1, 1)
    monitor.settled(2.0)
    assert (monitor.R, monitor.S) == (2.0, 1)
    monitor.called_off()
    monitor.void_resolution()
    assert (monitor.R, monitor.S) == (2.0, 1)
    monitor.settled(0.5)
    assert (monitor.R, monitor.S) == (1.5, 2)
    assert monitor.channel(Channel.TOXICITY).tickets_called_off == 2
    # Settling a ticket at e = 1 is a different event: it stakes a unit and R grows by one.
    monitor.settled(1.0)
    assert (monitor.R, monitor.S) == (2.5, 3)
    for bad in (-0.1, math.inf, math.nan):
        with pytest.raises(ValueError):
            monitor.settled(bad)
    assert (monitor.R, monitor.S) == (2.5, 3)


def test_alarm_latches():
    monitor = DualESRMonitor(10.0)
    while not monitor.alarmed:
        monitor.settled(3.0)
    stake = monitor.alarm_stake
    assert stake == monitor.S == 2 and monitor.R == 12.0  # 3, then (3 + 1) * 3
    monitor.settled(0.0)
    monitor.called_off()
    assert monitor.R == 0.0 and monitor.alarmed and monitor.alarm_stake == stake


def test_recurrence_matches_exact_rationals():
    rng = random.Random(6)
    for _ in range(50):
        process, exact, stake = FundedESR(), Fr(0), 0
        for _ in range(200):
            if rng.random() < 0.3:
                process.called_off()
            else:
                e = rng.choice([0.0, 0.5, 0.75, 1.0, 1.5, 2.0, rng.uniform(0, 3), rng.expovariate(1.0)])
                process.settled(e)
                exact = (exact + 1) * Fr(e)
                stake += 1
            assert process.S == stake
            if exact == 0:
                assert process.R == 0.0 and process.log_R == -math.inf
            else:
                assert abs(process.R - float(exact)) <= 1e-12 * float(exact)
    # Dyadic e-values are carried without any rounding at all.
    process, exact = FundedESR(), Fr(0)
    for e in [0.5, 1.5, 0.25, 2.0, 0.75, 1.25, 0.5, 4.0, 0.125]:
        process.settled(e)
        exact = (exact + 1) * Fr(e)
        assert Fr(process.R) == exact


def test_cash_conservation_and_the_stake_bound_by_exhaustive_enumeration():
    """Thm. 6.2(1)-(2) with half of all tickets called off, over every path of length 7."""
    threshold = 3.0
    for values, expectation_sign in (((Fr(1, 2), Fr(3, 2)), 0), ((Fr(1, 2), Fr(5, 4)), -1)):
        drift = stopped_drift = stake = alarm_probability = Fr(0)
        outcomes = [(None, Fr(1, 2)), (values[0], Fr(1, 4)), (values[1], Fr(1, 4))]
        for path in itertools.product(outcomes, repeat=7):
            probability = Fr(1)
            monitor, exact, settled = DualESRMonitor(threshold), Fr(0), 0
            stopped = None
            for e, p in path:
                probability *= p
                if e is None:
                    monitor.called_off()
                else:
                    monitor.settled(float(e))
                    exact, settled = (exact + 1) * e, settled + 1
                assert Fr(monitor.R) == exact and monitor.S == settled
                if stopped is None and exact >= threshold:
                    stopped = (exact, settled)
                    assert monitor.alarmed and monitor.alarm_stake == settled
            assert monitor.alarmed == (stopped is not None)
            drift += probability * (exact - settled)
            at_stop = stopped or (exact, settled)
            stopped_drift += probability * (at_stop[0] - at_stop[1])
            stake += probability * at_stop[1]
            alarm_probability += probability * (stopped is not None)
        if expectation_sign == 0:
            assert drift == 0 and stopped_drift == 0  # a martingale: E[R - S] is exactly zero
        else:
            assert drift < 0 and stopped_drift < 0
        assert stake >= Fr(threshold) * alarm_probability > 0


def test_no_underflow_and_no_late_start_penalty_after_long_stationary_runs():
    threshold = 1000.0
    fresh = DualESRMonitor(threshold)
    delay_from_start = 0
    while not fresh.alarmed:
        fresh.settled(2.0)
        delay_from_start += 1
    assert delay_from_start <= math.ceil(math.log2(threshold)) + 1
    for null_e, ticks in ((0.5, 100_000), (0.5, 1_000_000), (1e-300, 100_000), (5e-324, 100_000), (0.999, 250_000)):
        monitor = DualESRMonitor(threshold)
        for _ in range(ticks):
            monitor.settled(null_e)
        assert not monitor.alarmed and monitor.S == ticks
        assert math.isfinite(monitor.R) and monitor.R >= 0.0
        assert monitor.R >= null_e  # Thm. 6.2(3): R is at least the last e-value
        delay = 0
        while not monitor.alarmed:
            monitor.settled(2.0)
            delay += 1
        # Never slower than a fresh start; faster when the null left R near the threshold.
        assert delay <= delay_from_start, (null_e, ticks)
        if null_e <= 0.5:
            assert delay == delay_from_start


def test_statistic_survives_values_far_outside_the_double_range():
    process, exact = FundedESR(), Fr(0)
    for e in [1e300] * 5 + [1e-300] * 3 + [1e-200] * 9 + [1e150] * 4:
        process.settled(e)
        exact = (exact + 1) * Fr(e)
        log_exact = math.log(exact.numerator) - math.log(exact.denominator)
        assert abs(process.log_R - log_exact) < 1e-9
        assert not math.isnan(process.R)
    process = FundedESR()
    for _ in range(5):
        process.settled(1e300)
    assert process.R == math.inf
    process.called_off()
    assert process.R == math.inf and process.S == 5
    process.settled(0.0)  # no inf * 0
    assert process.R == 0.0 and process.S == 6


def test_e_values_have_null_expectation_at_most_one():
    null_mean, bet = Fr(1, 10), Fr(5)
    for scores in ([0, 1], [0, Fr(1, 4), Fr(1, 2), 1], [Fr(1, 10)]):
        for weights in itertools.product(range(4), repeat=len(scores)):
            if sum(weights) == 0:
                continue
            mean = sum(Fr(w) * s for w, s in zip(weights, scores)) / sum(weights)
            expectation = sum(
                Fr(w, sum(weights)) * Fr(betting_e_value(float(s), float(null_mean), float(bet)))
                for w, s in zip(weights, scores)
            )
            if mean <= null_mean:
                assert expectation <= 1 + Fr(1, 10**12)
    assert betting_e_value(0.0, 0.1, 10.0) == 0.0  # the largest bet stays non-negative
    with pytest.raises(ValueError):
        betting_e_value(0.5, 0.1, 10.5)
    assert depletion_fraction(20, 12) == 0.4 and depletion_fraction(20, 25) == 0.0
    assert depletion_fraction(0, 0) == 0.0
    # Calibration: an outcome whose mean is inside the band cannot be bet against, either way.
    for p in (Fr(3, 10), Fr(9, 20), Fr(3, 5)):
        up_1, down_1 = (Fr(v) for v in calibration_e_values(1.0, 0.3, 0.6, 1.5, 1.25))
        up_0, down_0 = (Fr(v) for v in calibration_e_values(0.0, 0.3, 0.6, 1.5, 1.25))
        assert p * up_1 + (1 - p) * up_0 <= 1 + Fr(1, 10**12)
        assert p * down_1 + (1 - p) * down_0 <= 1 + Fr(1, 10**12)
    assert calibration_e_values(1.0, 0.3, 0.6, 1.5, 1.25)[0] > 1 > calibration_e_values(1.0, 0.3, 0.6, 1.5, 1.25)[1]
    assert calibration_e_values(0.0, 0.3, 0.6, 1.5, 1.25)[1] > 1 > calibration_e_values(0.0, 0.3, 0.6, 1.5, 1.25)[0]
    with pytest.raises(ValueError):
        calibration_e_values(1.0, 0.3, 0.6, 2.0, 0.0)


def test_miscalibration_in_either_direction_raises_the_alarm_and_calibrated_outcomes_do_not():
    """A model that says [0.3, 0.6] while outcomes arrive at rate 0.95, or at rate 0.02."""
    for rate in (0.95, 0.02):
        rng = random.Random(8)
        monitor = DualESRMonitor(500.0)
        resolutions = 0
        while not monitor.alarmed:
            monitor.observe_resolution(1.0 if rng.random() < rate else 0.0, 0.3, 0.6, 1.5, 1.25)
            resolutions += 1
        assert resolutions < 60 and monitor.S == 2 * resolutions
        winner = Channel.SEMANTIC_ABOVE if rate > 0.6 else Channel.SEMANTIC_BELOW
        loser = Channel.SEMANTIC_BELOW if rate > 0.6 else Channel.SEMANTIC_ABOVE
        assert monitor.channel(winner).R > 400 > 5 > monitor.channel(loser).R
    rng = random.Random(8)
    monitor = DualESRMonitor(500.0)
    for _ in range(2000):
        monitor.observe_resolution(1.0 if rng.random() < 0.45 else 0.0, 0.3, 0.6, 1.5, 1.25)
        if rng.random() < 0.5:
            monitor.void_resolution()
    assert not monitor.alarmed and monitor.S == 4000


@pytest.mark.slow
def test_empirical_run_length_to_false_alarm_is_at_least_the_threshold():
    """Worst-case null (e-values of mean exactly one), 150,000+ ticks, restarted after each alarm."""
    rng = random.Random(1)
    threshold, null_mean, bet = 200.0, 0.1, 5.0
    burst, calm = betting_e_value(1.0, null_mean, bet), betting_e_value(0.0, null_mean, bet)
    assert abs(null_mean * burst + (1 - null_mean) * calm - 1.0) < 1e-15
    runs, ticks = [], 0
    while ticks < 150_000 or len(runs) < 300:
        monitor = DualESRMonitor(threshold)
        while not monitor.alarmed:
            monitor.settled(burst if rng.random() < null_mean else calm)
        runs.append(monitor.alarm_stake)
        ticks += monitor.alarm_stake
    mean = ticks / len(runs)
    spread = (sum((r - mean) ** 2 for r in runs) / (len(runs) - 1)) ** 0.5 / len(runs) ** 0.5
    print(f"\nARL: {len(runs)} alarms over {ticks} null ticks, mean run {mean:.1f} +/- {spread:.1f} vs A = {threshold}")
    assert mean >= threshold
    assert mean - 3 * spread >= threshold  # not a coin flip around A


def test_depletion_sweep_is_detected_within_the_deterministic_bound():
    """Thm. 6.2(3): k toxic ticks give ``R >= prod e_j``, whatever came before."""
    threshold, null_mean, bet = 1000.0, 0.1, 5.0
    toxic_e = betting_e_value(0.4, null_mean, bet)
    bound = math.ceil(math.log(threshold) / math.log(toxic_e))
    rng = random.Random(3)
    for history in (0, 10, 10_000, 100_000):
        monitor = DualESRMonitor(threshold)
        for _ in range(history):  # calm book: small or no depletion
            before = rng.randint(15, 30)
            monitor.observe_depletion(before, before - rng.choice([0, 0, 0, 0, 0, 0, 0, 0, 1, 2]), null_mean, bet)
        if monitor.alarmed:
            continue
        depth, delay = 400.0, 0
        while not monitor.alarmed:
            monitor.observe_depletion(depth, depth * 0.6, null_mean, bet)
            depth *= 0.6
            delay += 1
        assert delay <= bound


# --------------------------------------------------------------------------- #
# Queue cancel boundary
# --------------------------------------------------------------------------- #


def reference_values(kernel, horizon, gain, loss):
    """Prop. 5.6's recursion in plain ``Fraction``s."""
    states = [(q, l) for q in range(kernel.max_queue + 1) for l in range(kernel.max_depth + 1)]
    value = {x: Fr(0) for x in states}
    table = [value]
    for t in range(horizon - 1, -1, -1):
        current = {}
        for x in states:
            hold = Fr(0)
            for outcome, p in kernel.transitions(t, *x):
                if outcome is UNINFORMED:
                    hold += p * gain
                elif outcome is INFORMED:
                    hold -= p * loss
                else:
                    hold += p * value[outcome]
            current[x] = max(Fr(0), hold)
        value = current
        table.append(value)
    return table[::-1]


def random_monotone_kernel(rng: random.Random) -> MonotoneQueueKernel:
    max_queue, max_depth = rng.randint(2, 6), rng.randint(2, 7)
    hazards = sorted((Fr(rng.randint(0, 12), 100) for _ in range(max_depth + 1)), reverse=True)
    rates = [Fr(rng.randint(0, 20), 100) for _ in range(4)]
    return MonotoneQueueKernel(max_queue, max_depth, *rates, hazards)


def test_cancel_boundary_is_monotone_and_the_values_are_exact():
    rng = random.Random(12)
    interior = 0
    for _ in range(40):
        kernel = random_monotone_kernel(rng)
        horizon = rng.randint(1, 8)
        payoffs = {0: (Fr(1, 100), Fr(rng.randint(0, 4), 100)), 1: (Fr(3, 200), Fr(1, 200)), -1: (Fr(1, 200), Fr(3, 100))}
        policy = QueueCancelPolicy(kernel, horizon, payoffs)
        for inventory, (gain, loss) in payoffs.items():
            reference = reference_values(kernel, horizon, gain, loss)
            for t in range(horizon + 1):
                for l in range(kernel.max_depth + 1):
                    threshold = policy.threshold(inventory, t, l)
                    for q in range(kernel.max_queue + 1):
                        value = policy.value(inventory, t, q, l)
                        assert value == reference[t][(q, l)]
                        assert 0 <= value <= gain  # Prop. 5.6(1)
                        assert policy.should_cancel(inventory, q, l, t) == (value == 0) == (q > threshold)
                        if q + 1 <= kernel.max_queue:  # Prop. 5.6(2): more ahead is never better
                            assert policy.value(inventory, t, q + 1, l) <= value
                        if l >= 1:  # ... and neither is less depth
                            assert policy.value(inventory, t, q, l - 1) <= value
                    if l >= 1:  # Prop. 5.6(3): Q*(L, t) is non-decreasing in L
                        assert policy.threshold(inventory, t, l - 1) <= threshold
                    interior += -1 < threshold < kernel.max_queue
            # A fill that pays more and costs less is held at least as long.
            for t in range(horizon):
                for l in range(kernel.max_depth + 1):
                    assert policy.threshold(1, t, l) >= policy.threshold(-1, t, l)
    assert interior > 50  # the boundary is not trivially "always" or "never"


def test_first_order_dominance_matches_the_upper_set_definition():
    outcomes = [INFORMED, (1, 0), (0, 0), (1, 1), (0, 1), UNINFORMED]

    def below(a, b):  # a is no better than b
        if a is INFORMED or b is UNINFORMED:
            return True
        if a is UNINFORMED or b is INFORMED:
            return False
        return b[0] <= a[0] and b[1] >= a[1]

    upper_sets = []
    for mask in range(1 << len(outcomes)):
        chosen = [o for i, o in enumerate(outcomes) if mask >> i & 1]
        if all(b in chosen for a in chosen for b in outcomes if below(a, b)):
            upper_sets.append(chosen)
    rng = random.Random(2)
    yes = no = 0
    for _ in range(400):
        def law():
            weights = [rng.choice([0, 0, 1, 2, 3]) for _ in outcomes]
            if sum(weights) == 0:
                weights[0] = 1
            return {o: Fr(w, sum(weights)) for o, w in zip(outcomes, weights)}

        better, worse = law(), law()
        expected = all(
            sum(better[o] for o in upper) >= sum(worse[o] for o in upper) for upper in upper_sets
        )
        assert first_order_dominates(better, worse) == expected
        yes += expected
        no += not expected
    assert yes > 20 and no > 20


def test_the_computed_boundary_is_checked_on_the_table_itself():
    """The threshold shape is verified on the values, not only inferred from the kernel."""
    kernel = MonotoneQueueKernel(3, 3, "0.2", "0.05", "0.05", "0.05", ["0.04", "0.03", "0.02", "0.01"])
    policy = QueueCancelPolicy(kernel, 2, {0: (Fr(1, 100), Fr(1, 100))})
    good = policy._values[0]
    assert policy._extract_threshold(good) == policy._threshold[0]

    def tampered(changes):
        values = [dict(step) for step in good]
        values[0].update(changes)
        return values

    top = max(good[0].values())
    hold_deeper_in_a_thinner_book = {(q, l): (top if q <= (2 if l == 0 else 0) else 0) for q in range(4) for l in range(4)}
    with pytest.raises(KernelMonotonicityError, match="decreases in depth"):
        policy._extract_threshold(tampered(hold_deeper_in_a_thinner_book))
    hole = {(q, 3): (0 if q == 1 else top) for q in range(4)}
    with pytest.raises(KernelMonotonicityError, match="not an interval"):
        policy._extract_threshold(tampered(hole))
    better_further_back = {(q, l): top * (q + 1) for q in range(4) for l in range(4)}
    with pytest.raises(KernelMonotonicityError, match="not monotone"):
        policy._extract_threshold(tampered(better_further_back))


class ThinnerIsSafer:
    """Violates Assumption 5.5: the sweep hazard rises with depth."""

    max_queue, max_depth = 3, 3

    def transitions(self, t, queue_ahead, depth):
        hazard = Fr(depth, 10)
        fill = UNINFORMED if queue_ahead == 0 else (queue_ahead - 1, depth)
        return [(INFORMED, hazard), (fill, Fr(1, 5)), ((queue_ahead, depth), Fr(4, 5) - hazard)]


class BackOfQueueJumps:
    """Violates Assumption 5.5: the order is filled sooner the further back it sits."""

    max_queue, max_depth = 3, 2

    def transitions(self, t, queue_ahead, depth):
        fill = Fr(1 + queue_ahead, 10)
        return [(UNINFORMED, fill), ((queue_ahead, depth), 1 - fill)]


def test_kernels_that_violate_assumption_5_5_are_rejected():
    for kernel in (ThinnerIsSafer(), BackOfQueueJumps()):
        with pytest.raises(KernelMonotonicityError):
            verify_monotone_kernel(kernel, 2)
        with pytest.raises(KernelMonotonicityError):
            QueueCancelPolicy(kernel, 2, {0: (Fr(1, 100), Fr(1, 100))})
    with pytest.raises(KernelMonotonicityError):
        MonotoneQueueKernel(2, 2, "0.1", "0.1", "0.1", "0.1", ["0.01", "0.02", "0.03"])
    rng = random.Random(5)
    for _ in range(25):
        verify_monotone_kernel(random_monotone_kernel(rng), 1)
    # The rejected kernel really does break the threshold shape, so the check is not idle.
    values = reference_values(ThinnerIsSafer(), 3, Fr(1, 100), Fr(1, 50))
    assert values[0][(0, 0)] > values[0][(0, 3)]


# --------------------------------------------------------------------------- #
# The gate, end to end: a one-cent book with uninformed flow and toxic sweeps
# --------------------------------------------------------------------------- #

NULL_MEAN, BET, ALARM = 0.1, 8.0, 150.0


class Session:
    """One trading session on the book [0.50, 0.51].

    Each side shows ``depth`` lots at the touch.  Per tick and side an
    uninformed market order of one to three lots arrives with probability
    ``flow``, executes at the touch only, and the level then refills.  With
    probability ``toxic`` the session contains an informed sweep of one side:
    for ``warning`` ticks 40% of the resting depth is pulled each tick, then
    the sweep takes the touch and, half the time, the level behind it.  A
    sweep reveals the value at the adverse edge of the symmetric band; a calm
    session settles at the mid.
    """

    ticks, depth, flow, toxic, warning, drain = 240, 36, 0.5, 0.5, 6, Fr(2, 5)

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.swept = rng.choice(["bid", "ask"]) if rng.random() < self.toxic else None
        self.sweep_tick = rng.randint(self.warning + 20, self.ticks - 1) if self.swept else None
        self.deep = rng.random() < 0.5
        self.resting = {"bid": self.depth, "ask": self.depth}

    def events(self):
        """Yield ``(side, kind, depth_before, depth_after)``; the session ends at a sweep."""
        for tick in range(self.ticks):
            for side in ("bid", "ask"):
                before = self.resting[side]
                if self.swept == side and self.sweep_tick - self.warning <= tick < self.sweep_tick:
                    self.resting[side] = before - math.ceil(before * self.drain)
                    yield side, "drain", before, self.resting[side]
                elif self.swept == side and tick == self.sweep_tick:
                    yield side, "sweep", before, 0
                    return
                elif self.rng.random() < self.flow:
                    yield side, "market_order", before, before - self.rng.randint(1, 3)
                    self.resting[side] = self.depth  # the level refills behind the queue
                else:
                    yield side, "calm", before, before


def trade_session(budget: FundedCredalRiskBudget, rng: random.Random, use_monitor: bool) -> dict:
    """Quote one lot a side through one session; returns what happened."""
    session = Session(rng)
    monitors = {side: DualESRMonitor(ALARM) for side in ("bid", "ask")}
    resting: dict[str, tuple[Fr, int] | None] = {"bid": None, "ask": None}  # (price, lots ahead)
    stats = {"uninformed": 0, "informed": 0, "market_orders": 0, "cancelled_ahead": 0, "swept": session.swept}
    floor = budget.floor
    value = (SYM.lo + SYM.hi) / 2
    touch = {"bid": BEST_BID, "ask": BEST_ASK}

    def post(side: str) -> None:
        quote = budget.quote(BEST_BID, BEST_ASK, 1, CENT)
        price, size = (quote.bid, quote.bid_size) if side == "bid" else (quote.ask, quote.ask_size)
        blocked = use_monitor and monitors[side].alarmed
        resting[side] = (price, session.resting[side]) if size and not blocked else None  # back of the queue

    post("bid")
    post("ask")
    for side, kind, before, after in session.events():
        order = resting[side]
        at_touch = order is not None and order[0] == touch[side]
        fill = budget.fill_bid if side == "bid" else budget.fill_ask
        if kind == "market_order":
            stats["market_orders"] += 1
            lots = before - after
            if at_touch and order[1] < lots:  # the queue ahead is exhausted: we trade
                fill(order[0], 1)
                stats["uninformed"] += 1
                resting[side] = None
            elif at_touch:
                resting[side] = (order[0], order[1] - lots)
        elif kind == "drain" and at_touch:
            resting[side] = (order[0], min(order[1], after))  # orders ahead of us were pulled too
        elif kind == "sweep":
            if at_touch or (order is not None and session.deep):
                fill(order[0], 1)
                stats["informed"] += 1
            elif use_monitor and monitors[side].alarmed:
                stats["cancelled_ahead"] += 1
            value = SYM.lo if side == "bid" else SYM.hi
            break
        assert budget.equity >= floor
        if monitors[side].observe_depletion(before, after, NULL_MEAN, BET) and use_monitor:
            resting[side] = None  # cancel, and stay off this side for the session
        for s in ("bid", "ask"):
            if resting[s] is None:
                post(s)

    # Settlement: the band collapses onto the revealed value (a nested update) and the
    # inventory is closed there; then the bands are restored for the next session.
    assert budget.equity >= floor
    point = CredalBand(value, value)
    assert budget.update_bands(point, point).kind is CredalUpdateKind.NESTED
    assert budget.equity >= floor
    if budget.inventory > 0:
        budget.fill_ask(value, budget.inventory)
    elif budget.inventory < 0:
        budget.fill_bid(value, -budget.inventory)
    assert budget.inventory == 0 and budget.equity >= floor
    assert budget.update_bands(SYM, ADV).floor_held  # flat, so the reset moves nothing
    stats["alarms"] = sum(m.alarmed for m in monitors.values())
    return stats


def run_sessions(make_budget, sessions: int, use_monitor: bool, seed: int) -> dict:
    rng = random.Random(seed)
    budget = make_budget()
    keys = ("uninformed", "informed", "market_orders", "cancelled_ahead", "alarms")
    totals = dict.fromkeys(keys, 0)
    totals["sweeps"] = 0
    for _ in range(sessions):
        stats = trade_session(budget, rng, use_monitor)
        for key in keys:
            totals[key] += stats[key]
        totals["sweeps"] += stats["swept"] is not None
        assert budget.equity >= budget.floor
    totals["pnl"] = budget.cash - budget.initial_wealth
    return totals


def test_one_tick_book_static_clamp_never_trades_uninformed_flow_and_funded_budget_earns_the_spread():
    sessions, seed = 300, 2026
    clamp = run_sessions(static_clamp, sessions, use_monitor=False, seed=seed)
    naive = run_sessions(funded, sessions, use_monitor=False, seed=seed)
    guarded = run_sessions(funded, sessions, use_monitor=True, seed=seed)
    print(
        f"\none-tick book, {sessions} sessions, {clamp['market_orders']} uninformed market orders, "
        f"{clamp['sweeps']} sweeps\n"
        f"  uninformed fills  clamp/unguarded/guarded = {clamp['uninformed']}/{naive['uninformed']}/{guarded['uninformed']}\n"
        f"  informed fills    clamp/unguarded/guarded = {clamp['informed']}/{naive['informed']}/{guarded['informed']}\n"
        f"  PnL               clamp/unguarded/guarded = {float(clamp['pnl']):.3f}/{float(naive['pnl']):.3f}/{float(guarded['pnl']):.3f}"
    )
    # The same order flow in all three runs.
    assert clamp["market_orders"] == naive["market_orders"] == guarded["market_orders"] > 10_000
    assert clamp["sweeps"] == naive["sweeps"] == guarded["sweeps"] > 100

    # Static clamp: no uninformed market order reaches it; its only fills are deep sweeps.
    assert clamp["uninformed"] == 0
    assert 0 < clamp["informed"] < clamp["sweeps"] and clamp["pnl"] == 0

    # Funded budget: at the touch, filled by uninformed flow, and paid for it.
    assert naive["uninformed"] > 1000 and guarded["uninformed"] > 1000
    assert guarded["pnl"] > 0

    # Without the monitor every sweep finds the resting order.  With it none does,
    # and the alarm never fires in a session without a sweep.
    assert naive["informed"] == naive["sweeps"]
    assert guarded["informed"] == 0 and guarded["cancelled_ahead"] == guarded["sweeps"]
    assert guarded["alarms"] == guarded["sweeps"]
    assert guarded["pnl"] - naive["pnl"] > 0


def test_the_session_parameters_guarantee_detection_before_the_sweep():
    """The warning outlasts the worst-case detection delay, so the cancel is not luck."""
    # Calm flow satisfies the null with room to spare: at most 3 lots leave a level of 36.
    assert depletion_fraction(Session.depth, Session.depth - 3) <= NULL_MEAN
    assert betting_e_value(depletion_fraction(Session.depth, Session.depth - 3), NULL_MEAN, BET) <= 1.0
    # From R = 0, the least favourable start (R only helps), the drain alarms in time.
    for start in range(Session.depth - 3, Session.depth + 1):
        monitor, depth, delay = DualESRMonitor(ALARM), start, 0
        while not monitor.alarmed:
            after = depth - math.ceil(depth * Session.drain)
            assert depth > 0 and depletion_fraction(depth, after) >= float(Session.drain) - 1e-12
            monitor.observe_depletion(depth, after, NULL_MEAN, BET)
            depth, delay = after, delay + 1
        assert delay < Session.warning
