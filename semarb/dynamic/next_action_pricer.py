"""Next-Action Inventory Market Maker Pricer (Codex Direction #2).

Replaces blind spread-based entry heuristics with exact decision-time valuation of every
executable action available on inventory we ACTUALLY OWN (or a 1-leg residual from a partial
multi-leg execution):

  1. `HOLD_TO_SETTLEMENT`: Expected settlement payout minus opportunity cost of locked collateral
     and tail-loss charge on unhedged worst-case exposure.
  2. `CROSS_EXIT_NOW`: Exact L2 book-sweep liquidation proceeds from `fee_adjusted_ladder` plus
     redeployment value of immediately freed collateral, with ZERO remaining tail risk!
  3. `POST_PASSIVE_REDUCE`: Strictly non-crossing, `reduce_only`, 0%-maker-fee resting reduction
     valued as `q_fill * (passive_proceeds + freed_collateral - adverse_markout) + (1 - q_fill) * EV_hold`.
  4. `COMPLETE_HEDGE_LEG`: Sweep cost of executing a compiled complementary hedge leg (from the
     exact `ClashMarket`!) to lock in a guaranteed payoff floor `min_w Pi(q_hedged; w)` with
     zero residual directional tail risk!
  5. `WAIT_ONE_OBSERVATION`: Expected value of deferring action by one observation tick when
     the spread is abnormally wide and expiry gamma decay is small.

All 5 `ActionValuation`s are returned together and logged to `ExecutionTruthLedger.record_decision(...)`
so every decision is 100% auditable and falsifiable prospectively against real settled outcomes.
"""

from __future__ import annotations

from dataclasses import dataclass
import enum
from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.execution_state import DualOutcomeRiskEnvelope, UncertainOrderExposure, compute_dual_outcome_risk
from semarb.live.feeds import LiveBookSnapshot


class ActionKind(enum.Enum):
    HOLD_TO_SETTLEMENT = "hold_to_settlement"
    POST_PASSIVE_REDUCE = "post_passive_reduce"
    CROSS_EXIT_NOW = "cross_exit_now"
    COMPLETE_HEDGE_LEG = "complete_hedge_leg"
    WAIT_ONE_OBSERVATION = "wait_one_observation"


@dataclass(frozen=True, slots=True)
class OwnedLot:
    """One exchange-confirmed owned inventory lot (positive `net_qty` = long YES, negative = short YES / long NO)."""

    venue: VenueKind
    instrument_id: str
    net_qty: Fraction
    avg_entry_yes_price: Fraction  # Entry YES price (for short YES, NO entry cost is 1 - avg_entry_yes_price)
    hours_to_expiry: Fraction
    exchange_index: int = 0

    @property
    def is_long_yes(self) -> bool:
        return self.net_qty > 0

    @property
    def abs_qty(self) -> Fraction:
        return abs(self.net_qty)

    @property
    def unit_cost_basis(self) -> Fraction:
        return self.avg_entry_yes_price if self.is_long_yes else (Fraction(1) - self.avg_entry_yes_price)


@dataclass(frozen=True, slots=True)
class HedgeLegCandidate:
    """One compiled complementary hedge leg that locks a certified payoff floor against an `OwnedLot`."""

    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" | "sell_yes"
    book: LiveBookSnapshot
    locked_payoff_per_unit: Fraction = Fraction(1)  # Certified `min_w (lot_payoff + hedge_payoff)` per matched unit!


@dataclass(frozen=True, slots=True)
class ActionValuation:
    """Complete risk- and collateral-adjusted valuation of one candidate action on an owned lot."""

    action: ActionKind
    feasible: bool
    executable_qty: Fraction
    limit_price: Fraction | None
    expected_value_usd: Fraction  # Expected net liquidation/settlement value (after exact fees & adverse selection)
    freed_collateral_value_usd: Fraction  # Redeployment credit for freeing collateral early
    worst_case_tail_loss_usd: Fraction  # Worst-case remaining loss under adversarial settlement & uncertain fills
    risk_adjusted_score_usd: Fraction  # `expected_value_usd + freed_collateral_value_usd - lambda_tail * worst_case_tail_loss_usd`
    reason: str
    target_venue: VenueKind | None = None
    target_instrument_id: str | None = None
    target_side: str | None = None

    def to_audit_dict(self) -> dict[str, Any]:
        return {
            "action": self.action.value,
            "feasible": self.feasible,
            "executable_qty": float(self.executable_qty),
            "limit_price": None if self.limit_price is None else float(self.limit_price),
            "expected_value_usd": round(float(self.expected_value_usd), 4),
            "freed_collateral_value_usd": round(float(self.freed_collateral_value_usd), 4),
            "worst_case_tail_loss_usd": round(float(self.worst_case_tail_loss_usd), 4),
            "risk_adjusted_score_usd": round(float(self.risk_adjusted_score_usd), 4),
            "reason": self.reason,
            "target_venue": None if self.target_venue is None else self.target_venue.value,
            "target_instrument_id": self.target_instrument_id,
            "target_side": self.target_side,
        }


@dataclass(frozen=True, slots=True)
class NextActionDecision:
    """Optimal action chosen alongside all 5 evaluated alternatives and the dual-outcome uncertainty envelope."""

    lot: OwnedLot
    risk_envelope: DualOutcomeRiskEnvelope
    chosen: ActionValuation
    alternatives: tuple[ActionValuation, ...]


def _sweep_exit_proceeds(
    fee_ladder: OrderBookLadder,
    *,
    is_long_yes: bool,
    qty: Fraction,
) -> tuple[Fraction, Fraction, Fraction | None]:
    """Compute exact executable exit proceeds `(filled_qty, net_proceeds_usd, worst_limit_yes_px)` walking L2 depth.

    - Long YES exits by selling into `fee_ladder.bids` (net proceeds = `sum take * bid_fee_px`).
    - Short YES (= Long NO) exits by buying back YES from `fee_ladder.asks`:
      paying `ask_fee_px` to close a short YES frees `$1.00 - ask_fee_px` of locked NO collateral!
    """
    if qty <= 0:
        return Fraction(0), Fraction(0), None
    levels = fee_ladder.bids if is_long_yes else fee_ladder.asks
    rem = qty
    filled = Fraction(0)
    proceeds = Fraction(0)
    worst_px: Fraction | None = None
    for lvl in levels:
        if rem <= 0:
            break
        take = min(rem, lvl.quantity)
        if take <= 0:
            continue
        unit_val = lvl.price if is_long_yes else (Fraction(1) - lvl.price)
        proceeds += take * unit_val
        filled += take
        worst_px = lvl.price
        rem -= take
    return filled, proceeds, worst_px


def _sweep_entry_cost(
    fee_ladder: OrderBookLadder,
    *,
    side: str,
    qty: Fraction,
) -> tuple[Fraction, Fraction, Fraction | None]:
    """Compute exact fee-adjusted cash cost `(filled_qty, total_cost_usd, worst_limit_yes_px)` to enter a hedge leg."""
    if qty <= 0:
        return Fraction(0), Fraction(0), None
    is_buy_yes = side == "buy_yes"
    levels = fee_ladder.asks if is_buy_yes else fee_ladder.bids
    rem = qty
    filled = Fraction(0)
    cost = Fraction(0)
    worst_px: Fraction | None = None
    for lvl in levels:
        if rem <= 0:
            break
        take = min(rem, lvl.quantity)
        if take <= 0:
            continue
        unit_cost = lvl.price if is_buy_yes else (Fraction(1) - lvl.price)
        cost += take * unit_cost
        filled += take
        worst_px = lvl.price
        rem -= take
    return filled, cost, worst_px


def evaluate_next_action(
    *,
    lot: OwnedLot,
    lot_book: LiveBookSnapshot,
    p_fair_yes: Number,
    pending_orders: Sequence[UncertainOrderExposure] = (),
    hedge_candidate: HedgeLegCandidate | None = None,
    lambda_tail: Number = Fraction(15, 100),  # Risk aversion weight per $1 of worst-case tail loss
    collateral_opportunity_rate_per_hour: Number = Fraction(1, 100),  # 1%/hr expected redeployment return on freed cash
    passive_fill_prob: Number = Fraction(45, 100),
    adverse_selection_per_unit: Number = Fraction(1, 100),  # Expected post-fill adverse markout on passive quotes
    tick_size: Number = Fraction(1, 100),
) -> NextActionDecision:
    """Evaluate all 5 candidate actions on `lot` in exact rational arithmetic and pick the highest risk-adjusted score."""
    p_yes = max(Fraction(0), min(Fraction(1), as_fraction(p_fair_yes)))
    p_lot = p_yes if lot.is_long_yes else (Fraction(1) - p_yes)
    lam = max(Fraction(0), as_fraction(lambda_tail))
    opp_rate = max(Fraction(0), as_fraction(collateral_opportunity_rate_per_hour))
    q_fill = max(Fraction(0), min(Fraction(1), as_fraction(passive_fill_prob)))
    adv = max(Fraction(0), as_fraction(adverse_selection_per_unit))
    tick = as_fraction(tick_size)
    hrs = max(Fraction(0), lot.hours_to_expiry)
    opp_mult = min(Fraction(1, 5), opp_rate * hrs)  # Bounded redeployment multiplier

    env = compute_dual_outcome_risk(
        instrument_id=lot.instrument_id,
        confirmed_net_qty=lot.net_qty,
        pending_orders=pending_orders,
        yes_mark_price=p_yes,
    )
    qty = lot.abs_qty
    # Strictly respect dual-outcome safe reducible quantity whenever uncertain orders exist!
    reducible_qty = env.safe_to_unwind_qty if env.has_uncertain_orders else qty
    exit_side = "sell_yes" if lot.is_long_yes else "buy_yes"
    mark_val = qty * p_lot

    # ---- Action 1: HOLD_TO_SETTLEMENT ----
    hold_ev = mark_val
    hold_tail = mark_val  # Worst-case settlement pays $0 -> losing full current mark value
    hold_score = hold_ev - lam * hold_tail
    v_hold = ActionValuation(
        action=ActionKind.HOLD_TO_SETTLEMENT,
        feasible=True,
        executable_qty=qty,
        limit_price=None,
        expected_value_usd=hold_ev,
        freed_collateral_value_usd=Fraction(0),
        worst_case_tail_loss_usd=hold_tail,
        risk_adjusted_score_usd=hold_score,
        reason=f"Hold {qty} to settlement (p_fair={float(p_lot):.3f}, mark=${float(mark_val):.2f})",
    )

    # ---- Action 2: CROSS_EXIT_NOW ----
    if reducible_qty >= 1 and lot_book.executable:
        cross_q, cross_proc, cross_px = _sweep_exit_proceeds(
            lot_book.fee_adjusted_ladder, is_long_yes=lot.is_long_yes, qty=reducible_qty
        )
        if cross_q >= 1:
            rem_q = qty - cross_q
            rem_mark = rem_q * p_lot
            freed_val = cross_proc * opp_mult
            cross_ev = cross_proc + rem_mark
            cross_tail = rem_mark
            cross_score = cross_ev + freed_val - lam * cross_tail
            v_cross = ActionValuation(
                action=ActionKind.CROSS_EXIT_NOW,
                feasible=True,
                executable_qty=cross_q,
                limit_price=cross_px,
                expected_value_usd=cross_ev,
                freed_collateral_value_usd=freed_val,
                worst_case_tail_loss_usd=cross_tail,
                risk_adjusted_score_usd=cross_score,
                reason=f"Cross {cross_q}/{qty} immediately for net ${float(cross_proc):.2f} (+${float(freed_val):.2f} freed collateral)",
                target_venue=lot.venue,
                target_instrument_id=lot.instrument_id,
                target_side=exit_side,
            )
        else:
            v_cross = ActionValuation(
                action=ActionKind.CROSS_EXIT_NOW,
                feasible=False,
                executable_qty=Fraction(0),
                limit_price=None,
                expected_value_usd=Fraction(-9999),
                freed_collateral_value_usd=Fraction(0),
                worst_case_tail_loss_usd=hold_tail,
                risk_adjusted_score_usd=Fraction(-9999),
                reason="No executable exit liquidity on book",
            )
    else:
        v_cross = ActionValuation(
            action=ActionKind.CROSS_EXIT_NOW,
            feasible=False,
            executable_qty=Fraction(0),
            limit_price=None,
            expected_value_usd=Fraction(-9999),
            freed_collateral_value_usd=Fraction(0),
            worst_case_tail_loss_usd=hold_tail,
            risk_adjusted_score_usd=Fraction(-9999),
            reason="Blocked by uncertain pending order or non-executable book",
        )

    # ---- Action 3: POST_PASSIVE_REDUCE (0%-maker-fee, strictly non-crossing) ----
    bb = lot_book.best_bid
    ba = lot_book.best_ask
    if reducible_qty >= 1 and lot_book.executable and bb is not None and ba is not None and ba > bb:
        if lot.is_long_yes:
            # Post resting offer strictly above best_bid, >= fair + 1 tick when possible, <= best_ask
            raw_post = max(bb + tick, min(ba, p_yes + tick))
            post_px = max(Fraction(2, 100), min(Fraction(98, 100), raw_post))
            non_crossing = post_px > bb
            unit_proc = post_px  # 0% maker fee!
        else:
            # Short YES -> post resting bid strictly below best_ask
            raw_post = min(ba - tick, max(bb, p_yes - tick))
            post_px = max(Fraction(2, 100), min(Fraction(98, 100), raw_post))
            non_crossing = post_px < ba
            unit_proc = Fraction(1) - post_px  # 0% maker fee!

        if non_crossing:
            filled_proc = reducible_qty * max(Fraction(0), unit_proc - adv)
            unfilled_rem = qty - reducible_qty
            rem_mark = unfilled_rem * p_lot
            freed_if_filled = (reducible_qty * unit_proc) * opp_mult
            # Expected outcome combining fill prob q_fill and residual hold (1 - q_fill)
            post_ev = q_fill * (filled_proc + rem_mark) + (Fraction(1) - q_fill) * hold_ev
            post_freed = q_fill * freed_if_filled
            # Tail risk: if unfilled (prob 1-q_fill), still bears hold_tail
            post_tail = q_fill * rem_mark + (Fraction(1) - q_fill) * hold_tail
            post_score = post_ev + post_freed - lam * post_tail
            v_post = ActionValuation(
                action=ActionKind.POST_PASSIVE_REDUCE,
                feasible=True,
                executable_qty=reducible_qty,
                limit_price=post_px,
                expected_value_usd=post_ev,
                freed_collateral_value_usd=post_freed,
                worst_case_tail_loss_usd=post_tail,
                risk_adjusted_score_usd=post_score,
                reason=f"Post 0%-fee {exit_side} {reducible_qty}@{float(post_px):.2f} (q_fill={float(q_fill):.2f}, adv={float(adv)*100:.1f}c)",
                target_venue=lot.venue,
                target_instrument_id=lot.instrument_id,
                target_side=exit_side,
            )
        else:
            v_post = ActionValuation(
                action=ActionKind.POST_PASSIVE_REDUCE,
                feasible=False,
                executable_qty=Fraction(0),
                limit_price=None,
                expected_value_usd=Fraction(-9999),
                freed_collateral_value_usd=Fraction(0),
                worst_case_tail_loss_usd=hold_tail,
                risk_adjusted_score_usd=Fraction(-9999),
                reason="Spread too tight for non-crossing passive reduction",
            )
    else:
        v_post = ActionValuation(
            action=ActionKind.POST_PASSIVE_REDUCE,
            feasible=False,
            executable_qty=Fraction(0),
            limit_price=None,
            expected_value_usd=Fraction(-9999),
            freed_collateral_value_usd=Fraction(0),
            worst_case_tail_loss_usd=hold_tail,
            risk_adjusted_score_usd=Fraction(-9999),
            reason="Book too thin/locked or uncertain order blocks passive reduction",
        )

    # ---- Action 4: COMPLETE_HEDGE_LEG (compiled complementary leg locking guaranteed floor!) ----
    if hedge_candidate is not None and hedge_candidate.book.executable and reducible_qty >= 1:
        h_q, h_cost, h_px = _sweep_entry_cost(
            hedge_candidate.book.fee_adjusted_ladder, side=hedge_candidate.side, qty=reducible_qty
        )
        if h_q >= 1:
            # Completing the hedge on h_q units locks in `h_q * locked_payoff_per_unit` guaranteed at expiry
            # for an incremental cash outlay of `h_cost`, eliminating tail risk on the matched h_q units!
            locked_net = h_q * hedge_candidate.locked_payoff_per_unit - h_cost
            rem_q = qty - h_q
            rem_mark = rem_q * p_lot
            # Note: locking ties up `h_cost` until expiry -> subtract carry opportunity cost on `h_cost`!
            hedge_carry = h_cost * opp_mult
            hedge_ev = locked_net + rem_mark - hedge_carry
            hedge_tail = rem_mark  # Matched h_q units have ZERO directional tail risk!
            hedge_score = hedge_ev - lam * hedge_tail
            v_hedge = ActionValuation(
                action=ActionKind.COMPLETE_HEDGE_LEG,
                feasible=True,
                executable_qty=h_q,
                limit_price=h_px,
                expected_value_usd=hedge_ev,
                freed_collateral_value_usd=-hedge_carry,
                worst_case_tail_loss_usd=hedge_tail,
                risk_adjusted_score_usd=hedge_score,
                reason=f"Complete hedge {hedge_candidate.side} {h_q} on {hedge_candidate.instrument_id} for ${float(h_cost):.2f} -> locks ${float(locked_net):.2f} risk-free",
                target_venue=hedge_candidate.venue,
                target_instrument_id=hedge_candidate.instrument_id,
                target_side=hedge_candidate.side,
            )
        else:
            v_hedge = ActionValuation(
                action=ActionKind.COMPLETE_HEDGE_LEG,
                feasible=False,
                executable_qty=Fraction(0),
                limit_price=None,
                expected_value_usd=Fraction(-9999),
                freed_collateral_value_usd=Fraction(0),
                worst_case_tail_loss_usd=hold_tail,
                risk_adjusted_score_usd=Fraction(-9999),
                reason="Hedge leg has zero executable book depth",
            )
    else:
        v_hedge = ActionValuation(
            action=ActionKind.COMPLETE_HEDGE_LEG,
            feasible=False,
            executable_qty=Fraction(0),
            limit_price=None,
            expected_value_usd=Fraction(-9999),
            freed_collateral_value_usd=Fraction(0),
            worst_case_tail_loss_usd=hold_tail,
            risk_adjusted_score_usd=Fraction(-9999),
            reason="No compiled complementary hedge leg available",
        )

    # ---- Action 5: WAIT_ONE_OBSERVATION ----
    # Waiting avoids paying an abnormally wide spread immediately, at the cost of gamma/time-decay risk near expiry.
    spread = (ba - bb) if (bb is not None and ba is not None) else Fraction(1, 10)
    # Option value of waiting scales modestly with wide spread (> 6c) when > 5 min remain, penalized near expiry!
    near_exp_pen = Fraction(1, 50) if hrs < Fraction(1, 12) else Fraction(1, 250)
    wide_spread_opt = max(Fraction(0), (spread - Fraction(6, 100)) * Fraction(1, 4)) if hrs >= Fraction(1, 12) else Fraction(0)
    wait_ev = hold_ev + qty * (wide_spread_opt - near_exp_pen)
    wait_tail = hold_tail
    wait_score = wait_ev - lam * wait_tail
    v_wait = ActionValuation(
        action=ActionKind.WAIT_ONE_OBSERVATION,
        feasible=True,
        executable_qty=Fraction(0),
        limit_price=None,
        expected_value_usd=wait_ev,
        freed_collateral_value_usd=Fraction(0),
        worst_case_tail_loss_usd=wait_tail,
        risk_adjusted_score_usd=wait_score,
        reason=f"Wait 1 tick (spread={float(spread)*100:.1f}c, hrs={float(hrs):.3f})",
    )

    all_alts = (v_hold, v_post, v_cross, v_hedge, v_wait)
    feasible_alts = [a for a in all_alts if a.feasible]
    # Deterministic tie-breaking: prefer strictly lower tail risk on equal score
    chosen = max(feasible_alts, key=lambda a: (a.risk_adjusted_score_usd, -a.worst_case_tail_loss_usd))
    return NextActionDecision(
        lot=lot,
        risk_envelope=env,
        chosen=chosen,
        alternatives=all_alts,
    )
