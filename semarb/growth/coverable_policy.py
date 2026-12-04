"""Pillar 7 — Single-Policy Reconstruction, Variable-Quantity Top-k L2 Sub-Basket LP,
All-Leg-Count Coverable-Liability RFQ Pricing, and Unified Lot-State Continuation.

Direct 1-to-1 Python realization of `lean/SemArb/CoverableSubBasketPolicy.lean`:
1. **Single-Policy Reconstruction (`FundedPolicy`):**
   Impossible by construction to mix the expected profit of one optimization with the
   quantities of another. Every decision owns ONE concrete `(existing_lots, order_legs)`
   vector; settlement floor, expected P&L, robust log-growth `L_eps`, upfront fees, and
   buying power are pure functions of that exact policy.
2. **Type-Separated Calibration (`CalibrationKind`):**
   Strictly separates `SETTLEMENT_FLOOR_CERTIFIED`, `EMPIRICAL_CALIBRATED`, and
   `UNCALIBRATED_PRIOR` — live execution gates refuse uncalibrated priors unless
   `settlement_floor_usd > 0`.
3. **Exact Variable-Quantity Top-k / CVaR L2 Sub-Basket Superhedging LP:**
   Implements Lean Theorems `topk_cvar_weak_duality` & `topk_cvar_strong_duality_exact`:
   walks actual multi-tier fractional L2 bid ladders at each market's true `minimumTradeQty`
   (`0.01` on PMUS `/v2/orders`, `1` on whole-contract markets) to discover capital-optimal
   sub-baskets maximizing guaranteed net surplus per scarce dollar.
4. **All-Leg-Count Coverable-Liability Two-Sided RFQ Pricer (`price_covered_rfq_two_sided`):**
   Implements Lean Theorems `subset_coverable_liability_bound` & `covered_rfq_first_sale_floor`
   across ALL leg counts (`2..50`): searches every single leg and every already-owned sub-combo
   `S ⊆ I` (`C = ∏_{I} X_i <= ∏_{S} X_i` through fractional settlement!), strictly enforces
   PMUS Rule 5.3(n)(ii)-(vii) (two-sided quotes, zero pre-hedging on private RFQ info).
5. **Unified Lot-State Inventory Continuation & Price-Driven Break-Even Disagreement:**
   Implements Lean Theorems `lot_continuation_value_dominates_hold` and
   `price_driven_breakeven_disagreement_iff`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import enum
from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

import numpy as np
from scipy.optimize import linprog

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import exact_proper_subset_min
from semarb.growth.capacity_combo_voi import solve_reverse_kl_robust_log_growth
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    LiveRFQObservation,
    PMUS_EMPIRICAL_FEES,
    VenueFeeSchedule,
)


class CalibrationKind(str, enum.Enum):
    """Explicit epistemic provenance of every payoff/return input."""

    SETTLEMENT_FLOOR_CERTIFIED = "settlement_floor_certified"
    COVERED_ASK_BOUNDED_BID = "covered_ask_bounded_bid"
    EMPIRICAL_CALIBRATED = "empirical_calibrated"
    UNCALIBRATED_PRIOR = "uncalibrated_prior"


@dataclass(frozen=True, slots=True)
class InventoryLot:
    """Actual owned inventory lot carried forward across execution decisions."""

    venue: VenueKind
    instrument_id: str
    net_qty: Fraction  # > 0 = long YES / combo, < 0 = short YES / combo
    avg_entry_price: Fraction
    is_combo: bool = False
    combo_legs: tuple[tuple[str, str], ...] = ()  # ((market_id, "SIDE_BUY"|"SIDE_SELL"), ...)
    acquired_at_ms: int = 0
    lot_id: str = ""

    @property
    def cost_basis_usd(self) -> Fraction:
        if self.net_qty >= 0:
            return self.net_qty * self.avg_entry_price
        return (-self.net_qty) * (Fraction(1) - self.avg_entry_price)


@dataclass(frozen=True, slots=True)
class ConcreteOrderLeg:
    """Single concrete executable order leg carrying an explicit positive quantity."""

    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" | "sell_yes" | "rfq_two_sided_quote"
    quantity: Fraction
    limit_price: Fraction
    post_only: bool
    is_combo: bool = False
    upfront_fee_usd: Fraction = Fraction(0)
    net_fee_usd: Fraction = Fraction(0)
    buying_power_usd: Fraction = Fraction(0)
    min_trade_qty: Fraction = Fraction(1, 100)
    # Unambiguous maker-perspective prices for mandatory Rule 5.3(n)(ii) two-sided RFQ quotes:
    # - `maker_bid_price` (LOW price: WE BUY when requester SELLs -> PMUS OpenAPI `"sellPrice"`)
    # - `maker_ask_price` (HIGH price: WE SELL when requester BUYs -> PMUS OpenAPI `"buyPrice"`)
    maker_bid_price: Fraction | None = None
    maker_ask_price: Fraction | None = None

    def __post_init__(self) -> None:
        if self.quantity <= 0:
            raise ValueError(f"ConcreteOrderLeg {self.instrument_id!r} requires quantity > 0, got {self.quantity}")
        if not (Fraction(0) < self.limit_price < Fraction(1)):
            raise ValueError(f"ConcreteOrderLeg {self.instrument_id!r} limit_price must lie in (0, 1), got {self.limit_price}")
        if self.venue == VenueKind.PM_INTL_SIGNAL:
            raise PermissionError("PM_INTL_SIGNAL is strictly non-executable")
        if self.maker_bid_price is not None or self.maker_ask_price is not None:
            if self.maker_bid_price is None or self.maker_ask_price is None:
                raise ValueError("Two-sided RFQ leg requires BOTH maker_bid_price and maker_ask_price")
            if not (Fraction(0) < self.maker_bid_price < self.maker_ask_price < Fraction(1)):
                raise ValueError(
                    f"Inverted two-sided RFQ quote: maker_bid_price={self.maker_bid_price} "
                    f"must be strictly below maker_ask_price={self.maker_ask_price}"
                )


@dataclass(frozen=True, slots=True)
class PartialFillContingency:
    """Explicit policy specifying what happens if only a subset of legs fills."""

    mode: str  # "single_leg_atomic" | "abort_and_flatten_unhedged" | "hold_covered_residual" | "confirm_last_look_only_if_covered"
    max_unhedged_loss_usd: float
    description: str


@dataclass(frozen=True, slots=True)
class FundedPolicy:
    """Single-Policy Reconstruction container — ALL metrics computed strictly on ONE policy `q`."""

    policy_id: str
    strategy_family: str
    category: str
    calibration_kind: CalibrationKind
    existing_lots: tuple[InventoryLot, ...]
    order_legs: tuple[ConcreteOrderLeg, ...]
    partial_fill_plan: PartialFillContingency
    # Metrics computed STRICTLY on `(existing_lots, order_legs)` — never from another solver!
    settlement_floor_usd: float
    expected_pnl_usd: float
    robust_log_growth: float
    total_upfront_fee_usd: float
    total_net_fee_usd: float
    incremental_buying_power_usd: float
    return_on_committed_capital: float
    kl_radius_used: float
    initial_wealth_usd: float
    executable_ready: bool
    block_reason: str | None = None
    diagnostics: Mapping[str, Any] = field(default_factory=dict)

    @classmethod
    def from_scenario_payoffs(
        cls,
        *,
        policy_id: str,
        strategy_family: str,
        category: str,
        calibration_kind: CalibrationKind,
        existing_lots: Sequence[InventoryLot],
        order_legs: Sequence[ConcreteOrderLeg],
        partial_fill_plan: PartialFillContingency,
        scenario_net_pnls_usd: Sequence[float],
        reference_law: Sequence[float],
        initial_wealth_usd: float,
        kl_radius: float = 0.01,
        block_reason: str | None = None,
        diagnostics: Mapping[str, Any] | None = None,
    ) -> "FundedPolicy":
        """Canonical constructor guaranteeing all reported metrics come strictly from ONE policy."""
        if not scenario_net_pnls_usd or len(scenario_net_pnls_usd) != len(reference_law):
            raise ValueError("scenario_net_pnls_usd and reference_law must share positive length")
        w0 = float(initial_wealth_usd)
        if w0 <= 0.0:
            raise ValueError("initial_wealth_usd must be > 0")

        pnls = [float(x) for x in scenario_net_pnls_usd]
        probs = [max(0.0, float(p)) for p in reference_law]
        sp = sum(probs)
        if sp <= 0.0:
            raise ValueError("reference_law must have positive sum")
        probs = [p / sp for p in probs]

        floor_usd = min(pnls)
        exp_pnl = sum(p * v for p, v in zip(probs, pnls))

        # Exact Pillar 6 reverse-KL robust expected log-growth strictly on THIS policy's wealth multiples!
        multiples = [1.0 + v / w0 for v in pnls]
        if min(multiples) <= 1e-9:
            rob_lg = float("-inf")
        elif kl_radius <= 0.0:
            rob_lg = sum(p * math.log(m) for p, m in zip(probs, multiples) if p > 0.0)
        else:
            rkl = solve_reverse_kl_robust_log_growth(probs, multiples, kl_radius)
            rob_lg = float(rkl.robust_expected_log_growth)

        up_fee = sum(float(l.upfront_fee_usd) for l in order_legs)
        net_fee = sum(float(l.net_fee_usd) for l in order_legs)
        bp = sum(float(l.buying_power_usd) for l in order_legs)
        roc = (floor_usd / bp) if (bp > 1e-9 and floor_usd > 0) else ((exp_pnl / bp) if bp > 1e-9 else 0.0)

        # Hard mechanical execution gate:
        # Uncalibrated priors CANNOT be executable_ready unless they carry a strictly positive settlement floor!
        reason = block_reason
        if reason is None and calibration_kind is CalibrationKind.UNCALIBRATED_PRIOR and floor_usd <= 1e-6:
            reason = "uncalibrated_prior_without_positive_settlement_floor"
        if reason is None and not order_legs:
            reason = "empty_order_legs"
        if reason is None and bp > w0:
            reason = f"exceeds_initial_wealth:{bp:.2f}>{w0:.2f}"
        if reason is None and not math.isfinite(rob_lg):
            reason = "non_finite_log_growth_ruin_scenario"

        return cls(
            policy_id=policy_id,
            strategy_family=strategy_family,
            category=category,
            calibration_kind=calibration_kind,
            existing_lots=tuple(existing_lots),
            order_legs=tuple(order_legs),
            partial_fill_plan=partial_fill_plan,
            settlement_floor_usd=round(floor_usd, 6),
            expected_pnl_usd=round(exp_pnl, 6),
            robust_log_growth=round(rob_lg, 8) if math.isfinite(rob_lg) else rob_lg,
            total_upfront_fee_usd=round(up_fee, 6),
            total_net_fee_usd=round(net_fee, 6),
            incremental_buying_power_usd=round(bp, 6),
            return_on_committed_capital=round(roc, 6),
            kl_radius_used=float(kl_radius),
            initial_wealth_usd=round(w0, 4),
            executable_ready=(reason is None),
            block_reason=reason,
            diagnostics=dict(diagnostics or {}),
        )


# --------------------------------------------------------------------------- #
# 1. Exact Variable-Quantity Top-k / CVaR L2 Sub-Basket Superhedging LP
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class SubBasketMarketInput:
    """Single instrument's real multi-tier L2 bid ladder & step size for sub-basket LP."""

    venue: VenueKind
    market_id: str
    bid_tiers: tuple[PriceLevel, ...]
    min_trade_qty: Fraction = Fraction(1, 100)
    fee_schedule: VenueFeeSchedule = PMUS_EMPIRICAL_FEES


@dataclass(frozen=True, slots=True)
class SubBasketLPResult:
    """Exact variable-quantity L2 sub-basket superhedging certificate (`topk_cvar_strong_duality_exact`)."""

    event_id: str
    cardinality_k: int
    effective_k_with_ties: int
    governing_terms_verified: bool
    active_legs_count: int
    total_markets_count: int
    lp_continuous_surplus_usd: float
    quantized_settlement_floor_usd: float
    quantized_upfront_fees_usd: float
    quantized_buying_power_usd: float
    quantized_return_on_capital: float
    max_topk_liability_usd: float
    gross_bid_proceeds_usd: float
    policy: FundedPolicy | None


def _floor_to_step(val: float, step: Fraction) -> Fraction:
    s = float(step)
    if s <= 0.0 or val <= 0.0:
        return Fraction(0)
    n_steps = int(math.floor((val + 1e-12) / s))
    return Fraction(n_steps) * step


def _exact_topk_liability(quantities: Sequence[Fraction], k: int) -> Fraction:
    """Exact maximum payout `max_{y in [0,1]^n, sum y <= k} sum q_i y_i` = sum of `k` largest `q_i`."""
    if k <= 0 or not quantities:
        return Fraction(0)
    desc = sorted((max(Fraction(0), q) for q in quantities), reverse=True)
    return sum(desc[:k], Fraction(0))


def _walk_bid_ladder_exact(
    tiers: Sequence[PriceLevel],
    qty: Fraction,
    fee_sched: VenueFeeSchedule,
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Walk bid ladder for selling `qty` YES contracts.

    Returns `(gross_proceeds, upfront_fee, net_fee, standalone_bp_locked, worst_limit_price)`.
    """
    rem = qty
    gross = Fraction(0)
    up_fee = Fraction(0)
    net_fee = Fraction(0)
    worst_px = Fraction(0)
    for lvl in sorted(tiers, key=lambda lv: lv.price, reverse=True):
        if rem <= 0:
            break
        take = min(rem, lvl.quantity)
        if take <= 0:
            continue
        gross += take * lvl.price
        up_fee += fee_sched.taker_fee_upfront(lvl.price, take)
        net_fee += fee_sched.taker_fee_net(lvl.price, take)
        worst_px = lvl.price
        rem -= take
    if rem > Fraction(1, 1_000_000):
        raise ValueError(f"Insufficient bid depth to sell {qty}; remaining={rem}")
    # Standalone PMUS/Kalshi short collateral = qty * $1.00 - gross_proceeds + upfront_fee
    bp_locked = qty - gross + up_fee
    return gross, up_fee, net_fee, bp_locked, worst_px


def _walk_ask_ladder_exact(
    tiers: Sequence[PriceLevel],
    qty: Fraction,
    fee_sched: VenueFeeSchedule,
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Walk ask ladder for buying `qty` YES contracts.

    Returns `(gross_cost, upfront_fee, net_fee, standalone_bp_locked, worst_limit_price)`.
    """
    rem = qty
    gross = Fraction(0)
    up_fee = Fraction(0)
    net_fee = Fraction(0)
    worst_px = Fraction(0)
    for lvl in sorted(tiers, key=lambda lv: lv.price):
        if rem <= 0:
            break
        take = min(rem, lvl.quantity)
        if take <= 0:
            continue
        gross += take * lvl.price
        up_fee += fee_sched.taker_fee_upfront(lvl.price, take)
        net_fee += fee_sched.taker_fee_net(lvl.price, take)
        worst_px = lvl.price
        rem -= take
    if rem > Fraction(1, 1_000_000):
        raise ValueError(f"Insufficient ask depth to buy {qty}; remaining={rem}")
    bp_locked = gross + up_fee
    return gross, up_fee, net_fee, bp_locked, worst_px


def solve_variable_qty_subbasket_lp(
    *,
    event_id: str,
    category: str,
    markets: Sequence[SubBasketMarketInput],
    cardinality_k: int,
    max_buying_power_usd: float,
    initial_wealth_usd: float,
    tie_buffer_k: int = 0,
    governing_terms_verified: bool = False,
    capital_shadow_price_lambda: float = 0.0,
    optimize_roc_dinkelbach: bool = True,
) -> SubBasketLPResult:
    """Solve the exact variable-quantity L2 sub-basket superhedging LP (`topk_cvar_strong_duality_exact`).

    Maximizes shadow-priced guaranteed net surplus (after exact upfront taker fees):
      maximize   sum_{i,l} (net_bid_{i,l} - lambda_BP * bp_{i,l}) * x_{i,l} - (k_eff * t + sum_i u_i)
      s.t.       0 <= x_{i,l} <= depth_{i,l}
                 sum_l x_{i,l} - t - u_i <= 0        (for each market i)
                 sum_{i,l} bp_{i,l} * x_{i,l} <= max_buying_power_usd
                 t >= 0, u_i >= 0

    - When `capital_shadow_price_lambda > 0` (from Pillar 5 Semi-Markov endogenous bias LP), uses
      that exact shadow cost of capital to drop low-ROC tail legs automatically.
    - When `optimize_roc_dinkelbach=True` and `capital_shadow_price_lambda <= 0`, iterates exact
      Dinkelbach fractional programming (`r_{m+1} = surplus(x^m) / bp(x^m)`) so even when total
      event depth < `max_buying_power_usd`, the LP selects the global maximum-ROC sub-basket
      (e.g., 7-leg 13.2% ROC over 20-leg 4.8% ROC)!
    - Partial-fill worst-case loss is computed via Pillar 2's exact O(n) `exact_proper_subset_min`
      over all `2^n - 2` nonempty proper subsets (NEVER a 1-leg proxy!).
    """
    n = len(markets)
    k_eff = int(cardinality_k) + max(0, int(tie_buffer_k))
    if n == 0 or k_eff <= 0 or k_eff >= n or max_buying_power_usd <= 0.0:
        return SubBasketLPResult(
            event_id=event_id,
            cardinality_k=cardinality_k,
            effective_k_with_ties=k_eff,
            governing_terms_verified=governing_terms_verified,
            active_legs_count=0,
            total_markets_count=n,
            lp_continuous_surplus_usd=0.0,
            quantized_settlement_floor_usd=0.0,
            quantized_upfront_fees_usd=0.0,
            quantized_buying_power_usd=0.0,
            quantized_return_on_capital=0.0,
            max_topk_liability_usd=0.0,
            gross_bid_proceeds_usd=0.0,
            policy=None,
        )

    # Flatten all executable bid tiers across all n markets
    tier_vars: list[tuple[int, PriceLevel, float, float]] = []  # (mkt_idx, lvl, net_bid, bp_per_unit)
    for m_idx, mkt in enumerate(markets):
        for lvl in sorted(mkt.bid_tiers, key=lambda lv: lv.price, reverse=True):
            if lvl.quantity <= 0 or not (Fraction(0) < lvl.price < Fraction(1)):
                continue
            fee_u = float(mkt.fee_schedule.taker_fee_upfront(lvl.price, Fraction(1)))
            net_bid = float(lvl.price) - fee_u
            bp_u = (1.0 - float(lvl.price)) + fee_u
            if net_bid > 0.0:
                tier_vars.append((m_idx, lvl, net_bid, bp_u))

    n_x = len(tier_vars)
    if n_x == 0:
        return SubBasketLPResult(
            event_id=event_id,
            cardinality_k=cardinality_k,
            effective_k_with_ties=k_eff,
            governing_terms_verified=governing_terms_verified,
            active_legs_count=0,
            total_markets_count=n,
            lp_continuous_surplus_usd=0.0,
            quantized_settlement_floor_usd=0.0,
            quantized_upfront_fees_usd=0.0,
            quantized_buying_power_usd=0.0,
            quantized_return_on_capital=0.0,
            max_topk_liability_usd=0.0,
            gross_bid_proceeds_usd=0.0,
            policy=None,
        )

    # Variable layout: [x_0 .. x_{n_x-1}, t, u_0 .. u_{n-1}]
    t_col = n_x
    u_start = n_x + 1
    total_vars = n_x + 1 + n

    # Constraints:
    # (1) For each market i: sum_{l in i} x_{i,l} - t - u_i <= 0
    # (2) Budget constraint: sum_j bp_u[j] * x_j <= max_buying_power_usd
    a_ub = np.zeros((n + 1, total_vars), dtype=np.float64)
    b_ub = np.zeros(n + 1, dtype=np.float64)
    for j, (m_idx, _, _, bp_u) in enumerate(tier_vars):
        a_ub[m_idx, j] = 1.0
        a_ub[n, j] = bp_u
    for i in range(n):
        a_ub[i, t_col] = -1.0
        a_ub[i, u_start + i] = -1.0
    b_ub[n] = float(max_buying_power_usd)

    bounds: list[tuple[float, float | None]] = [(0.0, float(lvl.quantity)) for _, lvl, _, _ in tier_vars]
    bounds.append((0.0, None))  # t >= 0
    bounds.extend([(0.0, None)] * n)  # u_i >= 0

    def _solve_for_lambda(lam: float) -> tuple[np.ndarray | None, float, float]:
        c = np.zeros(total_vars, dtype=np.float64)
        for j, (_, _, net_bid, bp_u) in enumerate(tier_vars):
            c[j] = -(net_bid - lam * bp_u)
        c[t_col] = float(k_eff)
        c[u_start:] = 1.0
        r = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not r.success or r.x is None:
            return None, 0.0, 0.0
        # Compute raw guaranteed surplus & BP on r.x
        raw_net_bid = sum(tier_vars[j][2] * max(0.0, float(r.x[j])) for j in range(n_x))
        raw_bp = sum(tier_vars[j][3] * max(0.0, float(r.x[j])) for j in range(n_x))
        raw_liab = float(k_eff) * max(0.0, float(r.x[t_col])) + sum(max(0.0, float(r.x[u_start + i])) for i in range(n))
        return r.x, raw_net_bid - raw_liab, raw_bp

    lam_used = max(0.0, float(capital_shadow_price_lambda))
    best_x, best_surplus, best_bp = _solve_for_lambda(lam_used)
    if best_x is None or best_surplus <= 1e-7:
        return SubBasketLPResult(
            event_id=event_id,
            cardinality_k=cardinality_k,
            effective_k_with_ties=k_eff,
            governing_terms_verified=governing_terms_verified,
            active_legs_count=0,
            total_markets_count=n,
            lp_continuous_surplus_usd=0.0,
            quantized_settlement_floor_usd=0.0,
            quantized_upfront_fees_usd=0.0,
            quantized_buying_power_usd=0.0,
            quantized_return_on_capital=0.0,
            max_topk_liability_usd=0.0,
            gross_bid_proceeds_usd=0.0,
            policy=None,
        )

    # Exact finite-step Dinkelbach fractional ROC maximization when no exogenous shadow price is supplied!
    if optimize_roc_dinkelbach and lam_used <= 1e-12 and best_bp > 1e-9:
        r_curr = best_surplus / best_bp
        for _ in range(12):
            cand_x, cand_surplus, cand_bp = _solve_for_lambda(r_curr)
            if cand_x is None or cand_bp <= 1e-9 or cand_surplus <= 1e-7:
                break
            r_next = cand_surplus / cand_bp
            if r_next > r_curr + 1e-7:
                best_x, best_surplus, best_bp = cand_x, cand_surplus, cand_bp
                r_curr = r_next
            else:
                # Prefer tighter higher-ROC sub-basket if strictly higher ROC or equal ROC with smaller BP
                if r_next >= r_curr - 1e-7 and cand_bp < best_bp - 1e-6:
                    best_x, best_surplus, best_bp = cand_x, cand_surplus, cand_bp
                break
        lam_used = r_curr

    lp_surplus = max(0.0, best_surplus)

    # Aggregate solved continuous quantity per market, then floor strictly to market's exact `min_trade_qty`!
    raw_q_by_mkt = [0.0] * n
    for j, (m_idx, _, _, _) in enumerate(tier_vars):
        raw_q_by_mkt[m_idx] += max(0.0, float(best_x[j]))

    quant_qs: list[Fraction] = [
        _floor_to_step(raw_q_by_mkt[i], markets[i].min_trade_qty)
        for i in range(n)
    ]

    # Exact deterministic re-verification on the quantized vector `quant_qs`!
    order_legs: list[ConcreteOrderLeg] = []
    tot_gross = Fraction(0)
    tot_up_fee = Fraction(0)
    tot_net_fee = Fraction(0)
    tot_bp = Fraction(0)
    for i, q_i in enumerate(quant_qs):
        if q_i <= 0:
            continue
        mkt = markets[i]
        gross_i, up_i, net_i, bp_i, worst_px = _walk_bid_ladder_exact(mkt.bid_tiers, q_i, mkt.fee_schedule)
        tot_gross += gross_i
        tot_up_fee += up_i
        tot_net_fee += net_i
        tot_bp += bp_i
        order_legs.append(
            ConcreteOrderLeg(
                venue=mkt.venue,
                instrument_id=mkt.market_id,
                side="sell_yes",
                quantity=q_i,
                limit_price=worst_px,
                post_only=False,
                is_combo=False,
                upfront_fee_usd=up_i,
                net_fee_usd=net_i,
                buying_power_usd=bp_i,
                min_trade_qty=mkt.min_trade_qty,
            )
        )

    max_liab = _exact_topk_liability(quant_qs, k_eff)
    # Exact guaranteed worst-case settlement floor after upfront taker fees!
    quant_floor = tot_gross - tot_up_fee - max_liab
    roc = (float(quant_floor) / float(tot_bp)) if tot_bp > 0 else 0.0

    # Construct strict single-policy FundedPolicy using Pillar 2's exact O(n) partial-fill risk!
    policy: FundedPolicy | None = None
    if order_legs and quant_floor > 0:
        best_case_pnl = float(tot_gross - tot_up_fee)  # if 0 of shorted legs finish top-k
        worst_case_pnl = float(quant_floor)            # if k_eff largest shorted legs all win!
        block = None if governing_terms_verified else "governing_terms_tie_clause_unverified"
        cal = CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED if governing_terms_verified else CalibrationKind.UNCALIBRATED_PRIOR
        # EXACT Pillar 2 O(n) partial-fill worst-case risk across ALL 2^n - 2 nonempty proper subsets!
        # In the worst-case settlement where the k_eff legs with largest short exposure settle YES (=1)
        # and the remaining legs settle NO (=0):
        #   winning shorted leg i has PnL = -bp_i (< 0); losing shorted leg j has PnL = +(q_j - bp_j) (> 0).
        if len(order_legs) >= 2:
            ranked_legs = sorted(order_legs, key=lambda l: l.buying_power_usd, reverse=True)
            worst_world_leg_pnls = [
                (-l.buying_power_usd if idx < k_eff else (l.quantity - l.buying_power_usd))
                for idx, l in enumerate(ranked_legs)
            ]
            pf_min = exact_proper_subset_min(worst_world_leg_pnls)
            max_partial_loss = max(0.0, float(-pf_min.min_net_pnl))
        else:
            max_partial_loss = float(order_legs[0].buying_power_usd)
        policy = FundedPolicy.from_scenario_payoffs(
            policy_id=f"subbasket:{event_id}:k={k_eff}",
            strategy_family="variable_qty_subbasket_lp",
            category=category,
            calibration_kind=cal,
            existing_lots=(),
            order_legs=order_legs,
            partial_fill_plan=PartialFillContingency(
                mode="abort_and_flatten_unhedged",
                max_unhedged_loss_usd=round(max_partial_loss, 4),
                description=f"Pillar 2 O(n) exact proper-subset risk across up to k={k_eff} winning legs; execute in fragility order.",
            ),
            # Pure worst-case floor law (zero fabricated zero-winner probability weight!)
            scenario_net_pnls_usd=(worst_case_pnl,),
            reference_law=(1.0,),
            initial_wealth_usd=initial_wealth_usd,
            kl_radius=0.0,
            block_reason=block,
            diagnostics={
                "cardinality_k": cardinality_k,
                "effective_k_with_ties": k_eff,
                "active_legs": len(order_legs),
                "total_markets": n,
                "lp_continuous_surplus_usd": round(lp_surplus, 6),
                "max_topk_liability_usd": round(float(max_liab), 6),
                "best_case_zero_winner_pnl_usd": round(best_case_pnl, 6),
                "capital_shadow_price_lambda": round(lam_used, 6),
                "governing_terms_verified": governing_terms_verified,
            },
        )

    return SubBasketLPResult(
        event_id=event_id,
        cardinality_k=cardinality_k,
        effective_k_with_ties=k_eff,
        governing_terms_verified=governing_terms_verified,
        active_legs_count=len(order_legs),
        total_markets_count=n,
        lp_continuous_surplus_usd=round(lp_surplus, 6),
        quantized_settlement_floor_usd=round(float(quant_floor), 6),
        quantized_upfront_fees_usd=round(float(tot_up_fee), 6),
        quantized_buying_power_usd=round(float(tot_bp), 6),
        quantized_return_on_capital=round(roc, 6),
        max_topk_liability_usd=round(float(max_liab), 6),
        gross_bid_proceeds_usd=round(float(tot_gross), 6),
        policy=policy,
    )


# --------------------------------------------------------------------------- #
# 2. All-Leg-Count Coverable-Liability Two-Sided RFQ Pricer (Rule 5.3(n) Compliant!)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CommittedComboObligation:
    """One active open RFQ quote or executed short combo obligation encumbering an owned cover lot."""

    obligation_id: str
    cover_lot_id: str
    combo_symbol: str
    combo_legs: tuple[tuple[str, str], ...]  # ((market_id, "SIDE_BUY"|"SIDE_SELL"), ...)
    quantity_contracts: float
    status: str = "executed_short_combo"  # "active_quote" | "executed_short_combo"


def _legs_contradict(
    legs_a: Sequence[tuple[str, str]],
    legs_b: Sequence[tuple[str, str]],
) -> bool:
    """Exact tautological Boolean contradiction check: True iff some market has BOTH SIDE_BUY and SIDE_SELL."""
    by_mkt: dict[str, str] = {}
    for m, s in legs_a:
        by_mkt[m] = s
    for m, s in legs_b:
        prev = by_mkt.get(m)
        if prev is not None and prev != s:
            return True
    return False


def compute_exact_residual_cover_capacity(
    lot: InventoryLot,
    target_combo_legs: Sequence[tuple[str, str]],
    *,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
) -> float:
    """Exact settlement-covered remaining capacity of `lot` for selling `target_combo_legs`.

    Implements Lean-verified `residual_cover_second_customer_complementary`,
    `double_promising_same_lot_incurs_uncovered_loss`, and `multi_customer_residual_cover_floor`:
    - Collects EVERY open obligation against `lot` from BOTH:
      1. Executed open short combos (`net_qty < 0`, `is_combo=True`) already in `owned_inventory`, AND
      2. Active unexecuted RFQ quotes / obligations in `committed_obligations`.
    - Filters strictly to obligations jointly satisfiable with `target_combo_legs` (any obligation
      containing an exact complement `(m, opposite_side)` of a literal in `target_combo_legs` has
      ZERO concurrent settlement liability when `target_combo_legs = 1`!).
    - Computes the exact maximum concurrent liability across all mutually satisfiable subsets of
      compatible obligations (branch-and-bound for `r <= 20`, sound conservative sum for `r > 20`).
    """
    if lot.net_qty == 0:
        return 0.0
    target_set = frozenset(target_combo_legs)
    if lot.is_combo:
        if lot.net_qty <= 0 or not lot.combo_legs:
            return 0.0
        lot_set = frozenset(lot.combo_legs)
        lot_qty = float(lot.net_qty)
    else:
        lot_key_lit = (lot.instrument_id, "SIDE_BUY" if lot.net_qty > 0 else "SIDE_SELL")
        lot_set = frozenset((lot_key_lit,))
        lot_qty = float(abs(lot.net_qty))

    if not lot_set.issubset(target_set):
        return 0.0

    lot_id_key = lot.lot_id or f"{lot.venue.value}:{lot.instrument_id}"

    # Deduplicate obligations by obligation_id so an executed short combo present in BOTH
    # `owned_inventory` and `committed_obligations` is never double-counted.
    seen_ids: set[str] = set()
    compat: list[tuple[tuple[tuple[str, str], ...], float]] = []

    def _consider(ob_id: str, cover_id: str, ob_legs: Sequence[tuple[str, str]], qty: float) -> None:
        if qty <= 0.0:
            return
        if ob_id and ob_id in seen_ids:
            return
        ob_set = frozenset(ob_legs)
        # Obligation applies to this cover lot if either it explicitly names this cover_lot_id
        # OR its combo legs are covered by `lot_set` (i.e. `lot_set ⊆ ob_set`).
        applies = (cover_id == lot_id_key) or (bool(ob_set) and lot_set.issubset(ob_set))
        if not applies:
            return
        if ob_id:
            seen_ids.add(ob_id)
        # If `ob_legs` contradicts `target_combo_legs`, they can NEVER both pay $1 simultaneously!
        if ob_legs and _legs_contradict(ob_legs, target_combo_legs):
            return
        compat.append((tuple(ob_legs), float(qty)))

    for ob in committed_obligations:
        _consider(ob.obligation_id, ob.cover_lot_id, ob.combo_legs, ob.quantity_contracts)

    for inv_l in owned_inventory:
        if inv_l is lot or not inv_l.is_combo or inv_l.net_qty >= 0:
            continue
        inv_id = inv_l.lot_id or f"short_combo:{inv_l.instrument_id}"
        _consider(inv_id, "", inv_l.combo_legs, float(-inv_l.net_qty))

    if not compat:
        return lot_qty
    if len(compat) > 20:
        return max(0.0, lot_qty - sum(q for _, q in compat))

    # Exact maximum-weight mutually satisfiable clique over `compat` obligations
    n = len(compat)
    adj_ok: list[list[bool]] = [[True] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if compat[i][0] and compat[j][0] and _legs_contradict(compat[i][0], compat[j][0]):
                adj_ok[i][j] = False
                adj_ok[j][i] = False

    # Suffix sum pruning for fast exact branch-and-bound
    suffix = [0.0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suffix[i] = suffix[i + 1] + compat[i][1]

    best = 0.0

    def _dfs(idx: int, chosen: list[int], cur_w: float) -> None:
        nonlocal best
        if cur_w > best:
            best = cur_w
        if idx >= n or cur_w + suffix[idx] <= best + 1e-12:
            return
        # Option 1: include idx if jointly satisfiable with every already-chosen obligation
        if all(adj_ok[idx][c] for c in chosen):
            chosen.append(idx)
            _dfs(idx + 1, chosen, cur_w + compat[idx][1])
            chosen.pop()
        # Option 2: skip idx
        _dfs(idx + 1, chosen, cur_w)

    _dfs(0, [], 0.0)
    return max(0.0, lot_qty - best)


@dataclass(frozen=True, slots=True)
class CoverCandidate:
    """One valid covering instrument/sub-combo `S ⊆ I` satisfying `C = ∏_I X_i <= ∏_S X_i`."""

    cover_source: str  # "preexisting_inventory" | "independent_market_reference"
    cover_legs: tuple[tuple[str, str], ...]
    cover_unit_cost_usd: float  # Owned cost basis (if preexisting) or market ask + upfront taker fee (if reference)
    available_qty: float
    is_rule_53n_immediately_quotable: bool


@dataclass(frozen=True, slots=True)
class CoveredRFQQuotePlan:
    """Rule 5.3(n)-compliant TWO-SIDED RFQ quote plan grounded in exact Coverable-Liability math.

    UNAMBIGUOUS MAKER-PERSPECTIVE NAMING (eliminates P0 PMUS JSON polarity trap permanently!):
    - `maker_bid_price`: LOW price where WE BUY combo (requester SELLs) -> PMUS JSON `"sellPrice"`
    - `maker_ask_price`: HIGH price where WE SELL combo (requester BUYs) -> PMUS JSON `"buyPrice"`
    Models BOTH sides explicitly (`first_sale_floor_per_100_usd` on maker ask AND
    `bid_side_worst_case_pnl_usd` on maker bid)!
    """

    rfq_id: str
    combo_symbol: str
    leg_count: int
    requested_qty_contracts: float | None
    best_preexisting_cover: CoverCandidate | None
    best_independent_market_cover: CoverCandidate | None
    frechet_lower_bound: float
    frechet_upper_bound: float
    maker_bid_price: float | None  # LOW price: WE BUY (maps strictly to PMUS `"sellPrice"`)
    maker_ask_price: float | None  # HIGH price: WE SELL (maps strictly to PMUS `"buyPrice"`)
    first_sale_floor_per_100_usd: float | None
    bid_side_worst_case_pnl_usd: float | None
    combo_maker_fee_per_100_usd: float | None
    standalone_bp_required_usd: float | None
    residual_payoff_formula: str
    policy: FundedPolicy | None
    constituent_leg_ids: tuple[str, ...] = ()
    constituent_signed_legs: tuple[tuple[str, str], ...] = ()


def _min_combo_ask_above_cover_cost(
    cover_unit_cost: float,
    target_net_margin: float,
    combo_maker_coeff: float = 0.03,
) -> float | None:
    """Exact quadratic root solving `p - theta * p * (1 - p) = cover_unit_cost + target_net_margin`."""
    rhs = cover_unit_cost + target_net_margin
    if rhs <= 0.0:
        return 0.0001
    if rhs >= 1.0:
        return None
    if combo_maker_coeff <= 0.0:
        return rhs
    b = 1.0 - combo_maker_coeff
    disc = b * b + 4.0 * combo_maker_coeff * rhs
    p = (-b + math.sqrt(disc)) / (2.0 * combo_maker_coeff)
    return p if 0.0 < p < 1.0 else None


def _max_combo_bid_below_frechet_floor(
    frechet_lo: float,
    combo_maker_coeff: float = 0.03,
) -> float:
    """Exact quadratic root solving `p + theta * p * (1 - p) = frechet_lo` (exact fee-adjusted bid ceiling)."""
    if frechet_lo <= 0.0:
        return 0.0
    if frechet_lo >= 1.0:
        return 0.9999
    if combo_maker_coeff <= 0.0:
        return frechet_lo
    # -theta * p^2 + (1 + theta) * p - frechet_lo = 0 -> smaller root in (0, 1)
    b = 1.0 + combo_maker_coeff
    disc = max(0.0, b * b - 4.0 * combo_maker_coeff * frechet_lo)
    return (b - math.sqrt(disc)) / (2.0 * combo_maker_coeff)


def price_covered_rfq_two_sided(
    rfq: LiveRFQObservation,
    *,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    leg_l2_books: Mapping[str, OrderBookLadder] | None = None,
    pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
    initial_wealth_usd: float = 155.45,
    capital_shadow_price_lambda: float = 0.0,
    min_profit_margin_per_contract: float | None = None,
    max_bid_side_drawdown_usd: float = 0.25,
    min_quote_tick: float = 0.0001,
) -> CoveredRFQQuotePlan | None:
    """Price a live PMUS RFQ across ALL leg counts (`2..50`) with EXACT Residual Cover & True Bid Settlement Floor.

    - Parses BOTH share-sized `order_qty_contracts` (`orderQty`) AND `cash_order_qty_usd` (`cashOrderQty`);
      NEVER fabricates `req_qty = 10.0` when both are absent!
    - Checks exact residual capacity via `compute_exact_residual_cover_capacity` over BOTH executed
      short combos in `owned_inventory` AND active `committed_obligations` — permanently preventing
      double-promising an owned lot while unlocking complementary second-customer sales (`A·(1-B)·D`)!
    - Models BOTH sides with TRUE settlement payoff (Lean `unhedged_long_combo_settlement_floor_is_full_cost`):
      1. **Maker ASK side (requester BUYs):** guaranteed floor from residual cover `X_S` (`maker_ask_price -> PMUS "buyPrice"`).
      2. **Maker BID side (requester SELLs):** true worst-case settlement floor is `-(q * (maker_bid_px + bid_fee))`
         (NEVER treating probability expectation `frechet_lo` as a cash settlement floor!).
    """
    n_legs = len(rfq.legs)
    if n_legs < 2:
        return None

    books_map = leg_l2_books or {}
    constituent_ids = tuple(dict.fromkeys(l.market_id for l in rfq.legs if l.market_id))
    constituent_signed = tuple((l.market_id, l.side) for l in rfq.legs if l.market_id)
    req_leg_set = frozenset(constituent_signed)

    leg_asks: list[tuple[tuple[str, str], float, float]] = []
    leg_bids_p: list[float] = []
    leg_asks_p: list[float] = []

    for l in rfq.legs:
        bk = books_map.get(l.market_id)
        if l.side == "SIDE_BUY":
            if bk is not None and bk.asks:
                ask_px = float(bk.asks[0].price)
                ask_qty = float(bk.asks[0].quantity)
            elif l.best_ask is not None:
                ask_px = float(l.best_ask)
                ask_qty = float(l.ask_qty)
            else:
                continue
            bid_px = float(bk.bids[0].price) if (bk is not None and bk.bids) else (float(l.best_bid) if l.best_bid is not None else 0.0)
        else:
            if bk is not None and bk.bids:
                ask_px = 1.0 - float(bk.bids[0].price)
                ask_qty = float(bk.bids[0].quantity)
            elif l.best_bid is not None:
                ask_px = 1.0 - float(l.best_bid)
                ask_qty = float(l.bid_qty)
            else:
                continue
            bid_px = (1.0 - float(bk.asks[0].price)) if (bk is not None and bk.asks) else ((1.0 - float(l.best_ask)) if l.best_ask is not None else 0.0)

        if 0.0 < ask_px < 1.0:
            fee_u = float(pmus_fees.taker_fee_upfront(Fraction(ask_px).limit_denominator(10_000), Fraction(1)))
            leg_asks.append(((l.market_id, l.side), ask_px + fee_u, ask_qty))
            leg_asks_p.append(ask_px)
            leg_bids_p.append(max(0.0, min(1.0, bid_px)))

    frechet_hi = min(leg_asks_p) if leg_asks_p else 1.0
    frechet_lo = max(0.0, sum(leg_bids_p) - (n_legs - 1)) if len(leg_bids_p) == n_legs else 0.0

    # Exact requested quantity — NEVER fabricate `10.0` if exchange supplied neither `orderQty` nor `cashOrderQty`!
    # When only `cashOrderQty` is supplied, divide by `frechet_hi` (cheapest leg upper bound on combo price)
    # rather than `0.5 * frechet_hi` so a $65.30 order on a ~65c combo isn't falsely doubled to ~214 contracts!
    req_qty: float | None = None
    if rfq.order_qty_contracts is not None and rfq.order_qty_contracts > 0:
        req_qty = float(rfq.order_qty_contracts)
    elif rfq.cash_order_qty_usd is not None and rfq.cash_order_qty_usd > 0:
        ref_px = max(0.05, min(0.99, frechet_hi))
        req_qty = max(0.01, float(rfq.cash_order_qty_usd) / ref_px)

    # 1) Search ALL pre-existing owned inventory lots for exact RESIDUAL cover S ⊆ req_leg_set!
    #    Accounts for EVERY open executed short combo AND active quote via `compute_exact_residual_cover_capacity`!
    best_owned: CoverCandidate | None = None
    best_owned_lot: InventoryLot | None = None
    if req_qty is not None:
        for lot in owned_inventory:
            if lot.venue != VenueKind.PMUS or lot.net_qty == 0:
                continue
            if lot.is_combo:
                if lot.net_qty <= 0 or not lot.combo_legs:
                    continue
                unit_cost = float(lot.avg_entry_price)
                legs_tuple = lot.combo_legs
            else:
                if lot.net_qty > 0:
                    key = (lot.instrument_id, "SIDE_BUY")
                    unit_cost = float(lot.avg_entry_price)
                else:
                    key = (lot.instrument_id, "SIDE_SELL")
                    unit_cost = 1.0 - float(lot.avg_entry_price)
                legs_tuple = (key,)

            avail = compute_exact_residual_cover_capacity(
                lot,
                constituent_signed,
                owned_inventory=owned_inventory,
                committed_obligations=committed_obligations,
            )
            if avail + 1e-9 < req_qty:
                continue
            cand = CoverCandidate(
                cover_source="preexisting_inventory",
                cover_legs=legs_tuple,
                cover_unit_cost_usd=round(unit_cost, 6),
                available_qty=round(avail, 4),
                is_rule_53n_immediately_quotable=True,
            )
            if best_owned is None or cand.cover_unit_cost_usd < best_owned.cover_unit_cost_usd:
                best_owned = cand
                best_owned_lot = lot

    # 2) Search ALL k constituent legs for cheapest independent market reference cover (O(k) for ANY k <= 50!)
    best_mkt: CoverCandidate | None = None
    for leg_key, unit_cost_fee, depth in leg_asks:
        cand = CoverCandidate(
            cover_source="independent_market_reference",
            cover_legs=(leg_key,),
            cover_unit_cost_usd=round(unit_cost_fee, 6),
            available_qty=round(depth, 4),
            is_rule_53n_immediately_quotable=False,
        )
        if best_mkt is None or cand.cover_unit_cost_usd < best_mkt.cover_unit_cost_usd:
            best_mkt = cand

    active_cover = best_owned if best_owned is not None else best_mkt
    if active_cover is None or req_qty is None:
        return CoveredRFQQuotePlan(
            rfq_id=rfq.rfq_id,
            combo_symbol=rfq.combo_symbol,
            leg_count=n_legs,
            requested_qty_contracts=round(req_qty, 4) if req_qty is not None else None,
            best_preexisting_cover=best_owned,
            best_independent_market_cover=best_mkt,
            frechet_lower_bound=round(frechet_lo, 6),
            frechet_upper_bound=round(frechet_hi, 6),
            maker_bid_price=None,
            maker_ask_price=None,
            first_sale_floor_per_100_usd=None,
            bid_side_worst_case_pnl_usd=None,
            combo_maker_fee_per_100_usd=None,
            standalone_bp_required_usd=None,
            residual_payoff_formula=("missing_rfq_size" if req_qty is None else "no_cover_available"),
            policy=None,
            constituent_leg_ids=constituent_ids,
            constituent_signed_legs=constituent_signed,
        )

    # Margin hurdle derived strictly from endogenous capital shadow price `lambda_BP` (or explicit caller floor; ZERO magic 0.015!)
    est_unit_bp = max(0.01, 1.0 - active_cover.cover_unit_cost_usd)
    margin_hurdle = (
        float(min_profit_margin_per_contract)
        if min_profit_margin_per_contract is not None
        else max(min_quote_tick, float(capital_shadow_price_lambda) * est_unit_bp)
    )

    maker_ask_raw = _min_combo_ask_above_cover_cost(
        active_cover.cover_unit_cost_usd,
        margin_hurdle,
        float(pmus_fees.combo_maker_coeff),
    )
    if maker_ask_raw is None or maker_ask_raw >= 0.999:
        return CoveredRFQQuotePlan(
            rfq_id=rfq.rfq_id,
            combo_symbol=rfq.combo_symbol,
            leg_count=n_legs,
            requested_qty_contracts=round(req_qty, 4),
            best_preexisting_cover=best_owned,
            best_independent_market_cover=best_mkt,
            frechet_lower_bound=round(frechet_lo, 6),
            frechet_upper_bound=round(frechet_hi, 6),
            maker_bid_price=None,
            maker_ask_price=None,
            first_sale_floor_per_100_usd=None,
            bid_side_worst_case_pnl_usd=None,
            combo_maker_fee_per_100_usd=None,
            standalone_bp_required_usd=None,
            residual_payoff_formula=f"X_S - C >= 0 (cover cost ${active_cover.cover_unit_cost_usd:.4f} too high to quote profitably)",
            policy=None,
            constituent_leg_ids=constituent_ids,
            constituent_signed_legs=constituent_signed,
        )

    maker_ask_px = min(0.9999, max(2 * min_quote_tick, round(math.ceil(maker_ask_raw / min_quote_tick) * min_quote_tick, 4)))

    # TRUE BID-SIDE SETTLEMENT PAYOFF (Lean `unhedged_long_combo_settlement_floor_is_full_cost`):
    # Buying an unhedged combo `C = ∏ X_i` pays `$0` whenever ANY leg settles false (`C = 0`),
    # regardless of marginal Fréchet expectation `frechet_lo`! Therefore bid-side settlement worst-case
    # P&L is ALWAYS `-(q * (maker_bid_px + bid_fee_u))`, strictly bounded by `max_bid_side_drawdown_usd`!
    q_frac = Fraction(round(req_qty, 2)).limit_denominator(10_000)
    q_flt = float(q_frac)
    max_unit_bid = max(min_quote_tick, min(maker_ask_px - min_quote_tick, float(max_bid_side_drawdown_usd) / max(1e-9, q_flt)))
    maker_bid_px = min(min_quote_tick, round(math.floor(max_unit_bid / min_quote_tick) * min_quote_tick, 4))
    maker_bid_px = max(min_quote_tick, min(maker_ask_px - min_quote_tick, maker_bid_px))

    ask_fee_u = float(pmus_fees.maker_fee(Fraction(maker_ask_px).limit_denominator(10_000), Fraction(1), is_combo=True))
    bid_fee_u = float(pmus_fees.maker_fee(Fraction(maker_bid_px).limit_denominator(10_000), Fraction(1), is_combo=True))

    ask_floor_per_unit = maker_ask_px - active_cover.cover_unit_cost_usd - ask_fee_u
    ask_floor_usd = q_flt * ask_floor_per_unit
    floor_per_100 = round(100.0 * ask_floor_per_unit, 4)
    fee_per_100 = round(100.0 * ask_fee_u, 4)

    # Exact settlement worst-case P&L if requester sells combo to us (matches executor post-fill accounting 1-to-1!)
    bid_side_worst_pnl_usd = -q_flt * (maker_bid_px + bid_fee_u)

    # Full two-sided collateral envelope: max(ask-side short BP, bid-side long BP)
    ask_bp_req = q_flt * (1.0 - maker_ask_px + ask_fee_u)
    bid_bp_req = q_flt * (maker_bid_px + bid_fee_u)
    bp_req = max(ask_bp_req, bid_bp_req)

    cover_desc = " * ".join(f"{m}({s})" for m, s in active_cover.cover_legs)
    residual_desc = f"[{cover_desc}] - [{rfq.combo_symbol}] >= 0 across all [0,1]^{n_legs}"

    leg = ConcreteOrderLeg(
        venue=VenueKind.PMUS,
        instrument_id=rfq.combo_symbol,
        side="rfq_two_sided_quote",
        quantity=q_frac,
        limit_price=Fraction(maker_ask_px).limit_denominator(10_000),
        post_only=True,
        is_combo=True,
        upfront_fee_usd=Fraction(ask_fee_u * q_flt).limit_denominator(1_000_000),
        net_fee_usd=Fraction(ask_fee_u * q_flt).limit_denominator(1_000_000),
        buying_power_usd=Fraction(bp_req).limit_denominator(1_000_000),
        maker_bid_price=Fraction(maker_bid_px).limit_denominator(10_000),
        maker_ask_price=Fraction(maker_ask_px).limit_denominator(10_000),
    )

    block_reason: str | None = None
    cal_kind = CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED
    if best_owned is None:
        block_reason = "no_preexisting_inventory_cover_rule_5_3_n_vii"
        cal_kind = CalibrationKind.UNCALIBRATED_PRIOR
    elif ask_floor_per_unit <= 0.0:
        block_reason = "non_positive_first_sale_floor"
    elif bid_side_worst_pnl_usd < -float(max_bid_side_drawdown_usd) - 1e-6:
        block_reason = f"bid_side_drawdown_exceeds_budget:{bid_side_worst_pnl_usd:.4f}<-{max_bid_side_drawdown_usd:.4f}"

    # Single-Policy Reconstruction over BOTH mandatory sides:
    # - Ask-side guaranteed floor (`ask_floor_usd`) when requester buys
    # - Bid-side worst-case floor (`bid_side_worst_pnl_usd`) when requester sells
    # If bid side itself has positive Fréchet floor, BOTH scenarios are strictly positive;
    # otherwise bid-side worst-case bounded loss is explicitly priced alongside ask-side floor!
    if bid_side_worst_pnl_usd >= 0.0:
        scen_pnls = (min(ask_floor_usd, bid_side_worst_pnl_usd),)
        scen_probs = (1.0,)
        effective_cal = cal_kind
    else:
        # Distinct explicit CalibrationKind (`COVERED_ASK_BOUNDED_BID`): never falsely stamp `EMPIRICAL_CALIBRATED`
        # when zero requester-side probabilities have been measured!
        scen_pnls = (ask_floor_usd, bid_side_worst_pnl_usd)
        scen_probs = (0.5, 0.5)
        effective_cal = CalibrationKind.COVERED_ASK_BOUNDED_BID if best_owned is not None else CalibrationKind.UNCALIBRATED_PRIOR

    policy = FundedPolicy.from_scenario_payoffs(
        policy_id=f"covered_rfq:{rfq.rfq_id[:12]}",
        strategy_family="covered_liability_rfq",
        category="cross_category_combo",
        calibration_kind=effective_cal,
        existing_lots=(best_owned_lot,) if best_owned_lot is not None else (),
        order_legs=(leg,),
        partial_fill_plan=PartialFillContingency(
            mode="confirm_last_look_only_if_covered",
            max_unhedged_loss_usd=round(max(0.0, -bid_side_worst_pnl_usd) if best_owned is not None else bp_req, 4),
            description="Confirm via PUT .../confirm during last-look ONLY if pre-existing cover lot remains intact; bid side bounded by drawdown budget.",
        ),
        scenario_net_pnls_usd=scen_pnls,
        reference_law=scen_probs,
        initial_wealth_usd=initial_wealth_usd,
        kl_radius=0.0,
        block_reason=block_reason,
        diagnostics={
            "cover_source": active_cover.cover_source,
            "cover_unit_cost_usd": active_cover.cover_unit_cost_usd,
            "maker_bid_price": maker_bid_px,
            "maker_ask_price": maker_ask_px,
            "pmus_api_sellPrice": maker_bid_px,
            "pmus_api_buyPrice": maker_ask_px,
            "ask_side_floor_usd": round(ask_floor_usd, 6),
            "bid_side_worst_case_pnl_usd": round(bid_side_worst_pnl_usd, 6),
            "ask_side_bp_usd": round(ask_bp_req, 4),
            "bid_side_bp_usd": round(bid_bp_req, 4),
            "first_sale_floor_per_100": floor_per_100,
            "residual": residual_desc,
        },
    )

    return CoveredRFQQuotePlan(
        rfq_id=rfq.rfq_id,
        combo_symbol=rfq.combo_symbol,
        leg_count=n_legs,
        requested_qty_contracts=round(q_flt, 4),
        best_preexisting_cover=best_owned,
        best_independent_market_cover=best_mkt,
        frechet_lower_bound=round(frechet_lo, 6),
        frechet_upper_bound=round(frechet_hi, 6),
        maker_bid_price=maker_bid_px,
        maker_ask_price=maker_ask_px,
        first_sale_floor_per_100_usd=floor_per_100,
        bid_side_worst_case_pnl_usd=round(bid_side_worst_pnl_usd, 6),
        combo_maker_fee_per_100_usd=fee_per_100,
        standalone_bp_required_usd=round(bp_req, 4),
        residual_payoff_formula=residual_desc,
        policy=policy,
        constituent_leg_ids=constituent_ids,
        constituent_signed_legs=constituent_signed,
    )


# --------------------------------------------------------------------------- #
# 3. Unified Lot-State Inventory Continuation Evaluator (`lot_continuation_value_dominates_hold`)
# --------------------------------------------------------------------------- #


class LotActionKind(str, enum.Enum):
    HOLD_TO_SETTLEMENT = "hold_to_settlement"
    PASSIVE_EXIT = "passive_exit"
    CROSS_EXIT = "cross_exit"
    COVER_CUSTOMER_RFQ = "cover_customer_rfq"


@dataclass(frozen=True, slots=True)
class LotContinuationOption:
    """One concrete action evaluated on an existing carried `InventoryLot`."""

    action: LotActionKind
    net_cash_release_usd: float
    expected_incremental_pnl_vs_entry_usd: float
    guaranteed_floor_vs_entry_usd: float
    estimated_hours_to_cash: float
    calibration_kind: CalibrationKind
    limit_price: float | None = None
    rfq_id: str | None = None
    note: str = ""


def evaluate_lot_continuation_actions(
    lot: InventoryLot,
    book: OrderBookLadder | None,
    *,
    fair_prob_estimate: float,
    hours_to_settlement: float,
    fee_schedule: VenueFeeSchedule | None = None,
    matching_covered_rfq: CoveredRFQQuotePlan | None = None,
    calibration_kind: CalibrationKind = CalibrationKind.UNCALIBRATED_PRIOR,
    empirical_passive_exit_hours: float | None = None,
) -> tuple[LotContinuationOption, ...]:
    """Compare hold, passive exit, immediate cross exit, and covered RFQ sale on ONE carried lot.

    Honors Lean Theorem `lot_continuation_value_dominates_hold`: directly values disposal
    and residual monetization against holding to settlement on the exact same carried lot!
    """
    sched = fee_schedule or (PMUS_EMPIRICAL_FEES if lot.venue == VenueKind.PMUS else KALSHI_EMPIRICAL_FEES)
    q = float(abs(lot.net_qty))
    is_long = lot.net_qty > 0
    cost_basis = float(lot.cost_basis_usd)
    p_fair = max(0.0, min(1.0, float(fair_prob_estimate)))

    options: list[LotContinuationOption] = []

    # 1. HOLD_TO_SETTLEMENT
    exp_settle = q * (p_fair if is_long else (1.0 - p_fair))
    options.append(
        LotContinuationOption(
            action=LotActionKind.HOLD_TO_SETTLEMENT,
            net_cash_release_usd=0.0,
            expected_incremental_pnl_vs_entry_usd=round(exp_settle - cost_basis, 6),
            guaranteed_floor_vs_entry_usd=round(-cost_basis, 6),
            estimated_hours_to_cash=max(0.0, float(hours_to_settlement)),
            calibration_kind=calibration_kind,
            note="Hold existing lot through terminal settlement.",
        )
    )

    if book is not None:
        if is_long:
            # 2. CROSS_EXIT (sell YES at best bid, paying upfront taker fee -> immediate cash!)
            if book.bids:
                b_px = book.bids[0].price
                if book.bids[0].quantity >= abs(lot.net_qty):
                    fee_u = float(sched.taker_fee_upfront(b_px, abs(lot.net_qty)))
                    proceeds = q * float(b_px) - fee_u
                    options.append(
                        LotContinuationOption(
                            action=LotActionKind.CROSS_EXIT,
                            net_cash_release_usd=round(proceeds, 6),
                            expected_incremental_pnl_vs_entry_usd=round(proceeds - cost_basis, 6),
                            guaranteed_floor_vs_entry_usd=round(proceeds - cost_basis, 6),
                            estimated_hours_to_cash=0.0,
                            calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                            limit_price=float(b_px),
                            note="Immediate IOC close into bid; recovers cash immediately.",
                        )
                    )
            # 3. PASSIVE_EXIT (rest post-only sell YES at best ask, 0% maker fee!)
            if book.asks:
                a_px = book.asks[0].price
                fee_m = float(sched.maker_fee(a_px, abs(lot.net_qty), is_combo=lot.is_combo))
                proceeds = q * float(a_px) - fee_m
                options.append(
                    LotContinuationOption(
                        action=LotActionKind.PASSIVE_EXIT,
                        net_cash_release_usd=round(proceeds, 6),
                        expected_incremental_pnl_vs_entry_usd=round(proceeds - cost_basis, 6),
                        guaranteed_floor_vs_entry_usd=round(-cost_basis, 6),
                        estimated_hours_to_cash=(
                        min(float(hours_to_settlement), float(empirical_passive_exit_hours))
                        if empirical_passive_exit_hours is not None
                        else max(0.0, float(hours_to_settlement))
                    ),
                        calibration_kind=calibration_kind,
                        limit_price=float(a_px),
                        note="Rest 0%-maker post-only exit order on ask.",
                    )
                )
        else:
            # Short YES lot: closing buys back YES (paying ask -> returns locked collateral!)
            if book.asks and book.asks[0].quantity >= abs(lot.net_qty):
                a_px = book.asks[0].price
                fee_u = float(sched.taker_fee_upfront(a_px, abs(lot.net_qty)))
                close_cost = q * float(a_px) + fee_u
                cash_rel = q - close_cost
                options.append(
                    LotContinuationOption(
                        action=LotActionKind.CROSS_EXIT,
                        net_cash_release_usd=round(cash_rel, 6),
                        expected_incremental_pnl_vs_entry_usd=round(cash_rel - cost_basis, 6),
                        guaranteed_floor_vs_entry_usd=round(cash_rel - cost_basis, 6),
                        estimated_hours_to_cash=0.0,
                        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                        limit_price=float(a_px),
                        note="Immediate IOC buy-to-cover; recovers collateral immediately.",
                    )
                )
            if book.bids:
                b_px = book.bids[0].price
                fee_m = float(sched.maker_fee(b_px, abs(lot.net_qty), is_combo=lot.is_combo))
                cash_rel = q - (q * float(b_px) + fee_m)
                options.append(
                    LotContinuationOption(
                        action=LotActionKind.PASSIVE_EXIT,
                        net_cash_release_usd=round(cash_rel, 6),
                        expected_incremental_pnl_vs_entry_usd=round(cash_rel - cost_basis, 6),
                        guaranteed_floor_vs_entry_usd=round(-cost_basis, 6),
                        estimated_hours_to_cash=(
                        min(float(hours_to_settlement), float(empirical_passive_exit_hours))
                        if empirical_passive_exit_hours is not None
                        else max(0.0, float(hours_to_settlement))
                    ),
                        calibration_kind=calibration_kind,
                        limit_price=float(b_px),
                        note="Rest 0%-maker post-only cover on bid.",
                    )
                )

    # 4. COVER_CUSTOMER_RFQ (sell combo covered by this owned lot -> guaranteed floor + nonnegative residual!)
    if (
        matching_covered_rfq is not None
        and matching_covered_rfq.best_preexisting_cover is not None
        and matching_covered_rfq.first_sale_floor_per_100_usd is not None
        and matching_covered_rfq.maker_ask_price is not None
        and matching_covered_rfq.requested_qty_contracts is not None
    ):
        q_use = min(q, matching_covered_rfq.requested_qty_contracts)
        floor_usd = q_use * (matching_covered_rfq.first_sale_floor_per_100_usd / 100.0)
        options.append(
            LotContinuationOption(
                action=LotActionKind.COVER_CUSTOMER_RFQ,
                net_cash_release_usd=round(q_use * matching_covered_rfq.maker_ask_price, 6),
                expected_incremental_pnl_vs_entry_usd=round(floor_usd, 6),
                guaranteed_floor_vs_entry_usd=round(floor_usd, 6),
                estimated_hours_to_cash=max(0.0, float(hours_to_settlement)),
                calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                limit_price=matching_covered_rfq.maker_ask_price,
                rfq_id=matching_covered_rfq.rfq_id,
                note=f"Cover RFQ {matching_covered_rfq.rfq_id[:10]} with owned lot; retain nonnegative residual.",
            )
        )

    options.sort(key=lambda o: (-o.guaranteed_floor_vs_entry_usd, -o.expected_incremental_pnl_vs_entry_usd, o.estimated_hours_to_cash))
    return tuple(options)


# --------------------------------------------------------------------------- #
# 4. Price-Driven Break-Even Disagreement Question (`price_driven_breakeven_disagreement_iff`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class PriceDrivenDisagreementQuery:
    """Exact market-implied settlement disagreement threshold handed to `s1-lab` / rulebook verifier."""

    query_id: str
    buy_venue: VenueKind
    buy_instrument_id: str
    buy_ask: float
    sell_venue: VenueKind
    sell_instrument_id: str
    sell_bid: float
    gross_credit_usd: float
    upfront_fees_usd: float
    net_entry_credit_d_usd: float
    rulebook_dominance_certified: bool
    question_for_s1: str


def build_price_driven_disagreement_query(
    *,
    buy_venue: VenueKind,
    buy_instrument_id: str,
    buy_ask: Fraction,
    sell_venue: VenueKind,
    sell_instrument_id: str,
    sell_bid: Fraction,
    buy_fee_sched: VenueFeeSchedule,
    sell_fee_sched: VenueFeeSchedule,
    rulebook_dominance_certified: bool = False,
) -> PriceDrivenDisagreementQuery | None:
    """Invert cross-market price gap into the exact break-even settlement shortfall question.

    Returns `None` if net entry credit `d <= 0` (no economic reason to ask S1!).
    Otherwise asks S1 strictly: does `Omega` certify `Y_bought >= Y_sold` (making `d` a hard
    floor), OR is fill-conditional expected shortfall `E[(Y_sold - Y_bought)_+ | filled] < d`?
    """
    gross_d = float(sell_bid - buy_ask)
    if gross_d <= 0.0:
        return None
    f_buy = float(buy_fee_sched.taker_fee_upfront(buy_ask, Fraction(1)))
    f_sell = float(sell_fee_sched.taker_fee_upfront(sell_bid, Fraction(1)))
    net_d = gross_d - f_buy - f_sell
    if net_d <= 0.0:
        return None
    q_txt = (
        f"CERTIFIED FLOOR d=${net_d:.4f}/sh (Y_bought >= Y_sold on Omega)"
        if rulebook_dominance_certified
        else f"S1 QUERY: Does governing rulebook certify Y({buy_instrument_id}) >= Y({sell_instrument_id}), "
        f"or is fill-conditional shortfall E[(Y_sold - Y_bought)_+ | filled] < ${net_d:.4f}?"
    )
    return PriceDrivenDisagreementQuery(
        query_id=f"breakeven:{buy_venue.value}:{buy_instrument_id}<-{sell_venue.value}:{sell_instrument_id}",
        buy_venue=buy_venue,
        buy_instrument_id=buy_instrument_id,
        buy_ask=round(float(buy_ask), 4),
        sell_venue=sell_venue,
        sell_instrument_id=sell_instrument_id,
        sell_bid=round(float(sell_bid), 4),
        gross_credit_usd=round(gross_d, 6),
        upfront_fees_usd=round(f_buy + f_sell, 6),
        net_entry_credit_d_usd=round(net_d, 6),
        rulebook_dominance_certified=rulebook_dominance_certified,
        question_for_s1=q_txt,
    )
