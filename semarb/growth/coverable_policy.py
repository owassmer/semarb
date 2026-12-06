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
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.core.epistemic import as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import exact_proper_subset_min
from semarb.growth.capacity_combo_voi import solve_reverse_kl_robust_log_growth
from semarb.growth.sequence_financing import (
    EndogenousCapitalRate,
    EntailmentCoverGraph,
    FinancingTransition,
    compute_long_exit_financing,
    compute_rfq_sale_financing,
    compute_short_buyback_financing,
    evaluate_sequence_action_interval,
)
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
    planned_average_price: Fraction | None = None

    def __post_init__(self) -> None:
        quantity, step = as_fraction(self.quantity), as_fraction(self.min_trade_qty)
        if quantity <= 0:
            raise ValueError(f"ConcreteOrderLeg {self.instrument_id!r} requires quantity > 0, got {self.quantity}")
        if step <= 0:
            raise ValueError(f"ConcreteOrderLeg {self.instrument_id!r} requires a positive quantity step")
        object.__setattr__(self, "quantity", quantity)
        object.__setattr__(self, "min_trade_qty", step)
        object.__setattr__(self, "limit_price", as_fraction(self.limit_price))
        if self.venue == VenueKind.PM_INTL_SIGNAL:
            raise PermissionError("PM_INTL_SIGNAL is strictly non-executable")
        if self.maker_bid_price is not None or self.maker_ask_price is not None:
            if self.maker_bid_price is None or self.maker_ask_price is None:
                raise ValueError("Two-sided RFQ leg requires BOTH maker_bid_price and maker_ask_price")
            bid, ask = as_fraction(self.maker_bid_price), as_fraction(self.maker_ask_price)
            if bid >= ask:
                raise ValueError(
                    f"Inverted two-sided RFQ quote: maker_bid_price={self.maker_bid_price} "
                    f"must be strictly below maker_ask_price={self.maker_ask_price}"
                )
            object.__setattr__(self, "maker_bid_price", bid)
            object.__setattr__(self, "maker_ask_price", ask)


@dataclass(frozen=True, slots=True)
class PartialFillContingency:
    """Explicit policy specifying what happens if only a subset of legs fills."""

    mode: str  # "single_leg_atomic" | "abort_and_flatten_unhedged" | "hold_covered_residual" | "confirm_last_look_only_if_covered"
    max_unhedged_loss_usd: float
    description: str
    # Lower payout of each direction-normalized leg in each admitted joint world.
    prefix_acquired_payouts_by_world: tuple[tuple[Fraction, ...], ...] = ()


@dataclass(frozen=True, slots=True)
class QuoteExploration:
    """Explicit downside cap and probability of quoting against the abstain control."""

    loss_limit_usd: Fraction
    quote_probability: Fraction

    def __post_init__(self) -> None:
        if self.loss_limit_usd <= 0 or not 0 < self.quote_probability <= 1:
            raise ValueError("Quote exploration needs a positive loss limit and a probability in (0, 1]")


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
    quote_exploration: QuoteExploration | None = None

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
        reference_law: Sequence[float] | None,
        initial_wealth_usd: float,
        kl_radius: float = 0.01,
        block_reason: str | None = None,
        diagnostics: Mapping[str, Any] | None = None,
        quote_exploration: QuoteExploration | None = None,
    ) -> "FundedPolicy":
        """Canonical constructor guaranteeing all reported metrics come strictly from ONE policy."""
        if not scenario_net_pnls_usd or (reference_law is not None and len(scenario_net_pnls_usd) != len(reference_law)):
            raise ValueError("scenario_net_pnls_usd and reference_law must share positive length")
        w0 = float(initial_wealth_usd)
        if w0 <= 0.0:
            raise ValueError("initial_wealth_usd must be > 0")

        pnls = [float(x) for x in scenario_net_pnls_usd]
        floor_usd = min(pnls)
        if reference_law is None:
            exp_pnl = floor_usd
            probs = None
        else:
            probs = [max(0.0, float(p)) for p in reference_law]
            sp = sum(probs)
            if sp <= 0.0:
                raise ValueError("reference_law must have positive sum")
            probs = [p / sp for p in probs]
            exp_pnl = sum(p * v for p, v in zip(probs, pnls))

        # Exact Pillar 6 reverse-KL robust expected log-growth strictly on THIS policy's wealth multiples!
        multiples = [1.0 + v / w0 for v in pnls]
        if min(multiples) <= 1e-9:
            rob_lg = float("-inf")
        elif probs is None:
            rob_lg = math.log(min(multiples))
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
        if (reason is None and calibration_kind is CalibrationKind.UNCALIBRATED_PRIOR
                and floor_usd <= 1e-6 and quote_exploration is None):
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
            quote_exploration=quote_exploration,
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
    """Walk bid depth for sold YES quantity, using the displayed prices and proportional fees."""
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
    if rem > 0:
        raise ValueError(f"Insufficient bid depth to sell {qty}; remaining={rem}")
    return gross, up_fee, net_fee, qty - gross + up_fee, worst_px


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

    # Flatten all executable bid tiers across all n markets, pre-sorted descending per market
    per_mkt_tiers: list[list[tuple[float, float, float, float]]] = []  # (cum_lo, cum_hi, net_bid, bp_u)
    max_bid_bp_ratio = 0.0
    for m_idx, mkt in enumerate(markets):
        tiers_m: list[tuple[float, float, float, float]] = []
        cum = 0.0
        for lvl in sorted(mkt.bid_tiers, key=lambda lv: lv.price, reverse=True):
            if lvl.quantity <= 0 or not (Fraction(0) < lvl.price < Fraction(1)):
                continue
            fee_u = float(mkt.fee_schedule.taker_fee_upfront(lvl.price, Fraction(1)))
            net_bid = float(lvl.price) - fee_u
            bp_u = (1.0 - float(lvl.price)) + fee_u
            if net_bid > 0.0 and bp_u > 0.0:
                q_f = float(lvl.quantity)
                tiers_m.append((cum, cum + q_f, net_bid, bp_u))
                cum += q_f
                ratio = net_bid / bp_u
                if ratio > max_bid_bp_ratio:
                    max_bid_bp_ratio = ratio
        per_mkt_tiers.append(tiers_m)

    if not any(per_mkt_tiers):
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

    def _eval_at_cap(nu: float, t_cap: float) -> tuple[list[float], float, float]:
        """Given multiplier `nu >= 0` and cap `t_cap >= 0`, evaluate `(q_vec, raw_surplus, raw_bp)`."""
        qs = [0.0] * n
        raw_net = 0.0
        raw_bp = 0.0
        if t_cap <= 0.0:
            return qs, 0.0, 0.0
        for i, tiers_m in enumerate(per_mkt_tiers):
            q_i = 0.0
            for lo, hi, nb, bp_u in tiers_m:
                if nb - nu * bp_u <= 1e-15:
                    break
                take = min(hi, t_cap) - lo
                if take <= 0.0:
                    break
                q_i += take
                raw_net += nb * take
                raw_bp += bp_u * take
                if hi >= t_cap:
                    break
            qs[i] = q_i
        return qs, raw_net - float(k_eff) * t_cap, raw_bp

    def _unconstrained_sweep_for_nu(nu: float) -> tuple[float, list[float], float, float]:
        """Exact O(M log M) depth-breakpoint sweep (`binding_budget_topk_cvar_zero_slack`: u_i* = 0!)."""
        events: list[tuple[float, float]] = []
        for tiers_m in per_mkt_tiers:
            for lo, hi, nb, bp_u in tiers_m:
                h = nb - nu * bp_u
                if h <= 1e-15:
                    break
                events.append((lo, h))
                events.append((hi, -h))
        if not events:
            return 0.0, [0.0] * n, 0.0, 0.0
        events.sort(key=lambda e: e[0])
        slope = -float(k_eff)
        best_t = 0.0
        idx = 0
        ne = len(events)
        while idx < ne:
            pos = events[idx][0]
            if pos > best_t and slope > 1e-12:
                best_t = pos
            while idx < ne and abs(events[idx][0] - pos) <= 1e-15:
                slope += events[idx][1]
                idx += 1
            if slope <= 1e-12:
                break
        qs, raw_surp, raw_bp = _eval_at_cap(nu, best_t)
        return best_t, qs, raw_surp, raw_bp

    def _solve_for_lambda(lam: float) -> tuple[list[float] | None, float, float]:
        """Exact O(M log M) binding-budget solver via 1D monotone bisection on budget dual `mu >= 0`."""
        B = float(max_buying_power_usd)
        t0, q0, surp0, bp0 = _unconstrained_sweep_for_nu(lam)
        if surp0 <= 1e-9 or bp0 <= 1e-12:
            return None, 0.0, 0.0
        if bp0 <= B + 1e-9:
            return q0, surp0, bp0

        # Budget binds! By `binding_budget_topk_cvar_zero_slack`, u_i* = 0 identically -> 1D bisection on mu >= 0!
        mu_lo = 0.0
        mu_hi = max(1e-6, max_bid_bp_ratio - lam + 1e-6)
        t_lo, q_lo, surp_lo, bp_lo = t0, q0, surp0, bp0
        t_hi, q_hi, surp_hi, bp_hi = 0.0, [0.0] * n, 0.0, 0.0

        for _ in range(48):
            mu_mid = 0.5 * (mu_lo + mu_hi)
            t_m, q_m, surp_m, bp_m = _unconstrained_sweep_for_nu(lam + mu_mid)
            if bp_m > B:
                mu_lo, t_lo, q_lo, surp_lo, bp_lo = mu_mid, t_m, q_m, surp_m, bp_m
            else:
                mu_hi, t_hi, q_hi, surp_hi, bp_hi = mu_mid, t_m, q_m, surp_m, bp_m
            if mu_hi - mu_lo <= 1e-13 * (1.0 + mu_hi):
                break

        # Exact interpolation on the binding face between `(q_hi, bp_hi <= B)` and `(q_lo, bp_lo > B)`
        if bp_lo > bp_hi + 1e-12:
            alpha = max(0.0, min(1.0, (B - bp_hi) / (bp_lo - bp_hi)))
            q_opt = [(1.0 - alpha) * q_hi[i] + alpha * q_lo[i] for i in range(n)]
            t_opt = (1.0 - alpha) * t_hi + alpha * t_lo
            # Re-evaluate exact raw surplus & BP on the convex combination `q_opt`
            raw_net = 0.0
            raw_bp = 0.0
            for i, qi in enumerate(q_opt):
                rem = qi
                for lo, hi, nb, bp_u in per_mkt_tiers[i]:
                    if rem <= 1e-15:
                        break
                    take = min(rem, hi - lo)
                    raw_net += nb * take
                    raw_bp += bp_u * take
                    rem -= take
            surp_opt = raw_net - float(k_eff) * t_opt
            return q_opt, surp_opt, raw_bp
        return q_hi, surp_hi, bp_hi

    lam_used = max(0.0, float(capital_shadow_price_lambda))
    best_q, best_surplus, best_bp = _solve_for_lambda(lam_used)
    if best_q is None or best_surplus <= 1e-7:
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
            cand_q, cand_surplus, cand_bp = _solve_for_lambda(r_curr)
            if cand_q is None or cand_bp <= 1e-9 or cand_surplus <= 1e-7:
                break
            r_next = cand_surplus / cand_bp
            if r_next > r_curr + 1e-7:
                best_q, best_surplus, best_bp = cand_q, cand_surplus, cand_bp
                r_curr = r_next
            else:
                if r_next >= r_curr - 1e-7 and cand_bp < best_bp - 1e-6:
                    best_q, best_surplus, best_bp = cand_q, cand_surplus, cand_bp
                break
        lam_used = r_curr

    lp_surplus = max(0.0, best_surplus)
    raw_q_by_mkt = best_q

    cash_budget = as_fraction(max_buying_power_usd)
    available_quantities = [
        (sum((tier.quantity for tier in market.bid_tiers
              if 0 < tier.price < 1 and tier.quantity > 0), Fraction(0)) // market.min_trade_qty)
        * market.min_trade_qty
        for market in markets
    ]

    def _verify_discrete_candidate(
        q_vec: Sequence[Fraction],
    ) -> tuple[list[ConcreteOrderLeg], Fraction, Fraction, Fraction, Fraction, Fraction]:
        legs: list[ConcreteOrderLeg] = []
        tg = Fraction(0)
        tu = Fraction(0)
        tb = Fraction(0)
        for idx_m, q_i in enumerate(q_vec):
            if q_i <= 0:
                continue
            mkt = markets[idx_m]
            _, _, _, _, w_px = _walk_bid_ladder_exact(mkt.bid_tiers, q_i, mkt.fee_schedule)
            # The dispatch commits a single limit per leg. The relaxation above sees all quoted
            # prices and proportional fees. The authorization guarantees the limit and reserves
            # the same native fee and collateral that dispatch must fund.
            g_i = q_i * w_px
            u_i = mkt.fee_schedule.fee_reserve(q_i, w_px, "sell_yes", False)
            b_i = q_i - g_i + u_i
            tg += g_i
            tu += u_i
            tb += b_i
            legs.append(
                ConcreteOrderLeg(
                    venue=mkt.venue,
                    instrument_id=mkt.market_id,
                    side="sell_yes",
                    quantity=q_i,
                    limit_price=w_px,
                    planned_average_price=w_px,
                    post_only=False,
                    is_combo=False,
                    upfront_fee_usd=u_i,
                    net_fee_usd=u_i,
                    buying_power_usd=b_i,
                    min_trade_qty=mkt.min_trade_qty,
                )
            )
        liab = _exact_topk_liability(q_vec, k_eff)
        flr = tg - tu - liab
        return legs, tg, tu, tb, liab, flr

    def _cand_score(flr: Fraction, bp: Fraction) -> float:
        if flr <= 0 or bp <= 0 or bp > cash_budget:
            return -1e18
        if optimize_roc_dinkelbach and capital_shadow_price_lambda <= 1e-12:
            return float(flr) - lam_used * float(bp) + 1e-6 * (float(flr) / float(bp))
        return float(flr) - max(0.0, float(capital_shadow_price_lambda)) * float(bp)

    # Candidate 1: direct independent step flooring of the continuous LP solution
    quant_qs: list[Fraction] = [
        min(_floor_to_step(raw_q_by_mkt[i], markets[i].min_trade_qty), available_quantities[i])
        for i in range(n)
    ]
    best_eval = _verify_discrete_candidate(quant_qs)
    best_score = _cand_score(best_eval[5], best_eval[3])

    # Candidate 2: Uncapped Discrete Layer-Cake Lot Repair (ZERO arbitrary `k + 24` cutoff!)
    # Sweeps ALL feasible uniform discrete subsets `m = k_eff + 1 .. len(elig)` using O(n) incremental
    # top-of-book prefix sums (losslessly skipping only subsets proven infeasible or non-positive at L0!)
    # plus greedy non-uniform step augmentation, while ALWAYS retaining `lp_continuous_surplus_usd`
    # so any remaining integrality gap stays explicit.
    active_steps = {markets[i].min_trade_qty for i in range(n) if per_mkt_tiers[i]}
    if len(active_steps) == 1:
        step_u = next(iter(active_steps))
        step_f = float(step_u)
        avail_depth_i = available_quantities
        elig = [i for i in range(n) if avail_depth_i[i] >= step_u]
        if len(elig) > k_eff:
            by_net = sorted(elig, key=lambda i: per_mkt_tiers[i][0][2], reverse=True)
            by_roc = sorted(elig, key=lambda i: per_mkt_tiers[i][0][2] / max(1e-9, per_mkt_tiers[i][0][3]), reverse=True)
            by_bp = sorted(elig, key=lambda i: per_mkt_tiers[i][0][3])
            seen_orders: list[list[int]] = [by_net]
            for cand_ord in (by_roc, by_bp):
                if cand_ord not in seen_orders:
                    seen_orders.append(cand_ord)
            B_cap = float(max_buying_power_usd)
            for order_i in seen_orders:
                pref_net = 0.0
                pref_bp = 0.0
                pref_min_dep: Fraction | None = None
                for m_cnt, idx_add in enumerate(order_i, start=1):
                    nb_top = per_mkt_tiers[idx_add][0][2] * step_f
                    bp_top = per_mkt_tiers[idx_add][0][3] * step_f
                    pref_net += nb_top
                    pref_bp += bp_top
                    d_i = avail_depth_i[idx_add]
                    pref_min_dep = d_i if pref_min_dep is None else min(pref_min_dep, d_i)
                    if m_cnt <= k_eff:
                        continue
                    # Lossless top-of-book feasibility & positivity bounds (deeper tiers only lower net_bid and raise BP!)
                    if pref_bp > B_cap + 1e-9:
                        break
                    if pref_net <= float(k_eff) * step_f + 1e-12:
                        continue
                    assert pref_min_dep is not None
                    max_clips = min(
                        int(pref_min_dep / step_u),
                        int(math.floor((B_cap + 1e-9) / max(1e-12, pref_bp))),
                    )
                    if max_clips < 1:
                        continue
                    top_m = order_i[:m_cnt]
                    def uniform_candidate(clips: int) -> list[Fraction]:
                        q_try = [Fraction(0)] * n
                        for i in top_m:
                            q_try[i] = step_u * clips
                        return q_try

                    max_funded = max_clips
                    if _verify_discrete_candidate(uniform_candidate(max_clips))[3] > cash_budget:
                        lo, hi = 0, max_clips
                        while hi - lo > 1:
                            mid = (lo + hi) // 2
                            if _verify_discrete_candidate(uniform_candidate(mid))[3] <= cash_budget:
                                lo = mid
                            else:
                                hi = mid
                        max_funded = lo
                    if not max_funded:
                        continue
                    for clips in dict.fromkeys((max_funded, max(1, max_funded - 1), 1)):
                        q_try = uniform_candidate(clips)
                        ev_try = _verify_discrete_candidate(q_try)
                        sc_try = _cand_score(ev_try[5], ev_try[3])
                        if sc_try > best_score + 1e-12:
                            best_score = sc_try
                            best_eval = ev_try
                            quant_qs = q_try
                        if ev_try[3] <= cash_budget and ev_try[5] > 0:
                            break

            # Greedy non-uniform step augmentation on top of the best feasible discrete vector
            if best_score > -1e17:
                cur_q = list(quant_qs)
                for _ in range(min(32, len(elig))):
                    improved = False
                    best_step_idx = -1
                    best_step_eval = best_eval
                    best_step_score = best_score
                    for i in by_net:
                        if cur_q[i] + step_u > avail_depth_i[i]:
                            continue
                        cur_q[i] += step_u
                        ev_s = _verify_discrete_candidate(cur_q)
                        sc_s = _cand_score(ev_s[5], ev_s[3])
                        cur_q[i] -= step_u
                        if sc_s > best_step_score + 1e-12:
                            best_step_score = sc_s
                            best_step_eval = ev_s
                            best_step_idx = i
                    if best_step_idx >= 0:
                        cur_q[best_step_idx] += step_u
                        best_score = best_step_score
                        best_eval = best_step_eval
                        quant_qs = list(cur_q)
                        improved = True
                    if not improved:
                        break

    order_legs, tot_gross, tot_up_fee, tot_bp, max_liab, quant_floor = best_eval
    roc = (float(quant_floor) / float(tot_bp)) if tot_bp > 0 else 0.0

    # Construct strict single-policy FundedPolicy using Pillar 2's exact O(n) partial-fill risk!
    policy: FundedPolicy | None = None
    if order_legs and quant_floor > 0 and tot_bp <= cash_budget:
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


@dataclass(frozen=True, slots=True)
class LotPortfolioEncumbrance:
    """Single canonical portfolio encumbrance & unrecovered-basis state for ONE owned cover lot.

    Governs quoting (`price_covered_rfq_two_sided`), lot disposal (`evaluate_lot_continuation_actions`),
    execution guards (`execute_lot_continuation_action`), and exchange reconciliation identically.

    Lean 4 invariants enforced:
    - `uncovered_parent_exit_creates_negative_settlement_floor`: exitable size is strictly
      `free_exitable_qty = max(0, lot_qty - peak_encumbered_qty)`.
    - `unresolved_combo_fail_closed_preserves_coverage` (`s1-lab/WorldConservativity.lean`):
      ANY open short combo or active obligation with empty/unresolved `combo_legs` FAILS CLOSED,
      conservatively encumbering EVERY cover lot on that venue!
    - `residual_sale_marginal_floor_and_continuation`: tracks exact cumulative net proceeds
      already collected from executed short combos attributed to this cover lot so compatible
      second-customer sales are priced strictly on marginal unrecovered cost basis + continuation
      value rather than double-charging sunk parent cost `c_A`!
    """

    lot_qty: float
    peak_encumbered_qty: float
    free_exitable_qty: float
    unresolved_short_combo_qty: float
    residual_capacity_for_target: float
    prior_executed_net_proceeds_usd: float
    unrecovered_cost_basis_usd: float
    cumulative_floor_before_new_sale_usd: float


def _simplify_term_under_fixed(
    term_legs: Sequence[tuple[str, str]],
    fixed_map: Mapping[str, str],
) -> tuple[bool, tuple[tuple[str, str], ...]]:
    """Substitute `fixed_map` into conjunction `term_legs`.

    Returns `(is_possible, remaining_legs)`:
    - `(False, ())` if any literal contradicts `fixed_map` (product is identically 0).
    - `(True, ())` if every literal is satisfied by `fixed_map` (product is identically 1).
    - `(True, rem)` otherwise.
    """
    rem: list[tuple[str, str]] = []
    seen: dict[str, str] = {}
    for m, s in term_legs:
        f_s = fixed_map.get(m)
        if f_s is not None:
            if f_s != s:
                return False, ()
            continue
        prev = seen.get(m)
        if prev is not None:
            if prev != s:
                return False, ()
            continue
        seen[m] = s
        rem.append((m, s))
    return True, tuple(rem)


def _solve_component_max_deficit(
    comp_vars: Sequence[str],
    comp_parents: Sequence[tuple[tuple[tuple[str, str], ...], float]],
    comp_obls: Sequence[tuple[tuple[tuple[str, str], ...], float]],
    comp_entailments: Sequence[tuple[tuple[str, str], tuple[str, str]]] = (),
    comp_cardinality_bounds: Sequence[tuple[tuple[str, ...], float]] = (),
) -> float:
    """Compute exact `max_{x in {0,1}^V ∩ Ω_ent} [ sum_o q_o * o(x) - sum_p q_p * p(x) ]` over component `comp_vars`.

    Crucially evaluates parent-only components (`comp_obls == []`, `comp_parents != []`) too!
    For example, owning `10 AB + 10 A(1-B)` simplified under `A=1, D=1` leaves parent-only
    component `["B"]` with `10 B + 10 (1 - B)` -> `max_deficit = -10.0` (exact synthetic parent `+10`!).

    Enforces BOTH:
    - Exact (`delta == 0`) governing-evidence entailment pairs `val(tar_lit) <= val(cov_lit)`, AND
    - General linear cardinality bounds `∑_{m in E} x_m <= K_rem` for ANY `K_rem >= 0` (covering
      single-winner `k = 1`, split-payout ties, multi-winner Top-k, and open-world tie envelopes
      `max(admissible_k_bounds)` — skipping any bound only if a single obligation multiplies `>= 2`
      markets from `E`, keeping fractional settlement `[0, 1]^V` 100% sound!).
    """
    if not comp_obls and not comp_parents:
        return 0.0
    n_v = len(comp_vars)
    if n_v == 0:
        return sum(q for _, q in comp_obls) - sum(q for _, q in comp_parents)

    v_idx = {v: i for i, v in enumerate(comp_vars)}

    # Collect valid constraints within `comp_vars`
    valid_ent: list[tuple[tuple[str, str], tuple[str, str]]] = []
    if comp_entailments:
        for cov_lit, tar_lit in comp_entailments:
            mc, sc = cov_lit
            mt, st = tar_lit
            if mc not in v_idx or mt not in v_idx or mc == mt:
                continue
            valid_ent.append((cov_lit, tar_lit))

    valid_cards_raw: list[tuple[tuple[str, ...], float]] = []
    if comp_cardinality_bounds:
        for grp_ms, k_rem in comp_cardinality_bounds:
            ms_in = tuple(m for m in grp_ms if m in v_idx)
            if len(ms_in) < 2:
                continue
            k_f = max(0.0, float(k_rem))
            if k_f >= len(ms_in) - 1e-9:
                continue
            valid_cards_raw.append((ms_in, k_f))

    # Layer 0 Canonical Realization Quotient (EXACT on BOTH `{0, 1}^V` AND `[0, 1]^V ∩ Ω_E`):
    # Any unconstrained variable `v ∉ constrained_vars` enters `f(x) = ∑ q_o z_o(x) - ∑ q_p w_p(x)`
    # affinely! If `∂f/∂x_v >= 0` everywhere (only `(obl, BUY)` / `(par, SELL)`), `sup_{x_v∈[0,1]} f`
    # is attained identically at `x_v = 1`; if `∂f/∂x_v <= 0` everywhere (only `(obl, SELL)` / `(par, BUY)`),
    # it is attained identically at `x_v = 0`. Eliminating all unconstrained monotone gauge variables
    # collapses 15..50-leg sports combo components down to 1..4 active splitting variables (1000x faster,
    # zero approximation!).
    constrained_vars: set[str] = set()
    for (mc, _), (mt, _) in valid_ent:
        constrained_vars.add(mc)
        constrained_vars.add(mt)
    for ms_in, _ in valid_cards_raw:
        constrained_vars.update(ms_in)

    cur_obls: list[tuple[tuple[tuple[str, str], ...], float]] = list(comp_obls)
    cur_parents: list[tuple[tuple[tuple[str, str], ...], float]] = list(comp_parents)
    const_deficit = 0.0

    while True:
        has_inc: set[str] = set()
        has_dec: set[str] = set()
        for legs, q in cur_obls:
            if q <= 0.0:
                continue
            for m, s in legs:
                if s == "SIDE_BUY":
                    has_inc.add(m)
                else:
                    has_dec.add(m)
        for legs, q in cur_parents:
            if q <= 0.0:
                continue
            for m, s in legs:
                if s == "SIDE_BUY":
                    has_dec.add(m)
                else:
                    has_inc.add(m)

        fix_val: dict[str, int] = {}
        for m in (has_inc | has_dec) - constrained_vars:
            in_inc = m in has_inc
            in_dec = m in has_dec
            if in_inc and not in_dec:
                fix_val[m] = 1
            elif in_dec and not in_inc:
                fix_val[m] = 0
        if not fix_val:
            break

        next_obls_map: dict[tuple[tuple[str, str], ...], float] = {}
        for legs, q in cur_obls:
            if q <= 0.0:
                continue
            killed = False
            kept: list[tuple[str, str]] = []
            for m, s in legs:
                fv = fix_val.get(m)
                if fv is not None:
                    if (s == "SIDE_BUY" and fv == 0) or (s == "SIDE_SELL" and fv == 1):
                        killed = True
                        break
                else:
                    kept.append((m, s))
            if killed:
                continue
            if not kept:
                const_deficit += q
            else:
                key = tuple(kept)
                next_obls_map[key] = next_obls_map.get(key, 0.0) + q

        next_pars_map: dict[tuple[tuple[str, str], ...], float] = {}
        for legs, q in cur_parents:
            if q <= 0.0:
                continue
            killed = False
            kept = []
            for m, s in legs:
                fv = fix_val.get(m)
                if fv is not None:
                    if (s == "SIDE_BUY" and fv == 0) or (s == "SIDE_SELL" and fv == 1):
                        killed = True
                        break
                else:
                    kept.append((m, s))
            if killed:
                continue
            if not kept:
                const_deficit -= q
            else:
                key = tuple(kept)
                next_pars_map[key] = next_pars_map.get(key, 0.0) + q

        cur_obls = list(next_obls_map.items())
        cur_parents = list(next_pars_map.items())

    if not cur_obls and not cur_parents:
        return const_deficit

    # Rebuild compact variable index after exact monotone-gauge elimination
    active_vars_set = {m for legs, _ in cur_obls for m, _ in legs} | {
        m for legs, _ in cur_parents for m, _ in legs
    }
    comp_vars = sorted(active_vars_set | (constrained_vars if active_vars_set & constrained_vars else set()))
    n_v = len(comp_vars)
    if n_v == 0:
        return const_deficit + sum(q for _, q in cur_obls) - sum(q for _, q in cur_parents)
    v_idx = {v: i for i, v in enumerate(comp_vars)}
    comp_obls = cur_obls
    comp_parents = cur_parents
    valid_ent = [
        (cov_lit, tar_lit)
        for cov_lit, tar_lit in valid_ent
        if cov_lit[0] in v_idx and tar_lit[0] in v_idx
    ]
    valid_cards: list[tuple[tuple[int, ...], float]] = []
    for ms_in, k_f in valid_cards_raw:
        idxs = tuple(v_idx[m] for m in ms_in if m in v_idx)
        if len(idxs) >= 2 and k_f < len(idxs) - 1e-9:
            valid_cards.append((idxs, k_f))

    # Theorem A (Exact Fractional Corner Check) vs Theorem B (Certified Continuous McCormick + AM-GM LP):
    # Boolean `{0, 1}^V` corner evaluation is EXACT over the entire continuous fractional polytope
    # `[0, 1]^V ∩ Ω_E` IF AND ONLY IF:
    #   1. Every constraint-coupled variable cluster `C` (connected by `valid_ent` / `valid_cards`)
    #      has at most ONE variable appearing inside any single parent or obligation term (so the
    #      objective is purely affine/linear in `x_C`!), AND
    #   2. Every cluster's constraints are totally unimodular (either purely same-polarity monotone
    #      entailments OR a single integer cardinality bound `∑ x_i <= K`).
    # Whenever ANY term multiplies `>= 2` variables in a coupled cluster (e.g. `B(1 - A)` or `A*B`
    # under `B <= A`, where Boolean corners vanish while `A = B = 0.5` pays `0.25`!), we MUST use
    # the Certified Continuous McCormick + AM-GM LP (`fractional_entailment_quadratic_deficit_witness` &
    # `mccormick_amgm_fractional_cover_sound`) so fractional settlement capacity is NEVER overstated!
    corner_exact_for_fractional = True
    if valid_ent or valid_cards:
        c_adj: dict[int, set[int]] = {}
        edge_pol_same_only: dict[int, bool] = {}
        card_count_by_node: dict[int, int] = {}
        for (mc, sc), (mt, st) in valid_ent:
            ic, it = v_idx[mc], v_idx[mt]
            c_adj.setdefault(ic, set()).add(it)
            c_adj.setdefault(it, set()).add(ic)
            if sc != st:
                edge_pol_same_only[ic] = False
                edge_pol_same_only[it] = False
        for idxs, k_f in valid_cards:
            if abs(k_f - round(k_f)) > 1e-9:
                corner_exact_for_fractional = False
                break
            for i in idxs:
                card_count_by_node[i] = card_count_by_node.get(i, 0) + 1
                c_adj.setdefault(i, set())
            for a_i in range(len(idxs)):
                for b_i in range(a_i + 1, len(idxs)):
                    c_adj[idxs[a_i]].add(idxs[b_i])
                    c_adj[idxs[b_i]].add(idxs[a_i])

        if corner_exact_for_fractional and c_adj:
            # Find connected constraint clusters
            seen_c: set[int] = set()
            clusters: list[set[int]] = []
            for nd in c_adj:
                if nd in seen_c:
                    continue
                stk = [nd]
                seen_c.add(nd)
                cl: set[int] = set()
                while stk:
                    u = stk.pop()
                    cl.add(u)
                    for w in c_adj[u]:
                        if w not in seen_c:
                            seen_c.add(w)
                            stk.append(w)
                clusters.append(cl)

            all_term_idx_sets = [{v_idx[m] for m, _ in legs} for legs, _ in (list(comp_parents) + list(comp_obls))]
            for cl in clusters:
                # 1) No term may contain >= 2 variables from `cl`
                if any(len(ts & cl) >= 2 for ts in all_term_idx_sets):
                    corner_exact_for_fractional = False
                    break
                # 2) Cluster must be TU: either pure same-polarity monotone entailment OR a single cardinality bound
                has_ent = any(
                    (v_idx[mc] in cl and v_idx[mt] in cl) for (mc, _), (mt, _) in valid_ent
                )
                n_cards_in_cl = sum(1 for idxs, _ in valid_cards if idxs[0] in cl)
                if has_ent and n_cards_in_cl > 0:
                    corner_exact_for_fractional = False
                    break
                if n_cards_in_cl > 1:
                    corner_exact_for_fractional = False
                    break
                if has_ent and any(edge_pol_same_only.get(nd, True) is False for nd in cl):
                    # Single cross-polarity `x_a + x_b <= 1` on a 2-node cluster IS TU (single row); >2 nodes may have odd cycle!
                    if len(cl) > 2:
                        corner_exact_for_fractional = False
                        break

    if not corner_exact_for_fractional:
        # Theorem B — Certified Continuous McCormick + AM-GM LP over `[0, 1]^V ∩ Ω_E`!
        # Variables: [x_0..x_{n_v-1} ∈ [0,1], z_0..z_{n_o-1} ∈ [0,1], w_0..w_{n_p-1} ∈ [0,1]]
        # Maximize ∑ q_o z_o - ∑ q_p w_p  <=>  Minimize -∑ q_o z_o + ∑ q_p w_p
        n_o = len(comp_obls)
        n_p = len(comp_parents)
        total_vars = n_v + n_o + n_p
        c_lp = np.zeros(total_vars, dtype=np.float64)
        ub_vars = np.ones(total_vars, dtype=np.float64)
        for oi, (_, q) in enumerate(comp_obls):
            c_lp[n_v + oi] = -float(q)
        for pi, (_, q) in enumerate(comp_parents):
            c_lp[n_v + n_o + pi] = float(q)

        rows_lp: list[np.ndarray] = []
        rhs_lp: list[float] = []

        # 1) Exact continuous entailment inequalities: `val(tar_lit) - val(cov_lit) <= 0`
        for (mc, sc), (mt, st) in valid_ent:
            row = np.zeros(total_vars, dtype=np.float64)
            rhs = 0.0
            if st == "SIDE_BUY":
                row[v_idx[mt]] += 1.0
            else:
                row[v_idx[mt]] -= 1.0
                rhs -= 1.0
            if sc == "SIDE_BUY":
                row[v_idx[mc]] -= 1.0
            else:
                row[v_idx[mc]] += 1.0
                rhs += 1.0
            rows_lp.append(row)
            rhs_lp.append(rhs)

        # 2) Exact continuous cardinality inequalities: `∑_{i in idxs} x_i <= k_f`
        for idxs, k_f in valid_cards:
            row = np.zeros(total_vars, dtype=np.float64)
            for i in idxs:
                row[i] = 1.0
            rows_lp.append(row)
            rhs_lp.append(float(k_f))

        # 3) Exact McCormick obligation upper bounds + Exact Lean AM-GM cuts (`B(1 - A) <= 1/4` when `B <= A`!)
        for oi, (legs, _) in enumerate(comp_obls):
            z_col = n_v + oi
            leg_set_o = set(legs)
            for m, s in legs:
                row = np.zeros(total_vars, dtype=np.float64)
                row[z_col] = 1.0
                if s == "SIDE_BUY":
                    row[v_idx[m]] = -1.0
                    rhs_lp.append(0.0)
                else:
                    row[v_idx[m]] = 1.0
                    rhs_lp.append(1.0)
                rows_lp.append(row)
            # Pillar 9 Theorem 9.2 — Exact Factored Order-Polytope Bernstein–Handelman + Cardinality Cuts:
            # Transitive entailment reachability `u_1..u_r <= t <= v_1..v_s` certifies BOTH:
            #   (a) constant box bound `z_o <= B_H = r^r s^s / (r + s)^(r + s)`, AND
            #   (b) factored linear cuts `z_o <= B_H * val(l')` for EVERY co-factor `l' ∉ S_used`,
            # preserving exact homogeneity in parent factors `C` across ALL `x_C ∈ [0, 1]`!
            from semarb.growth.combinatorial_dealership import compute_obligation_handelman_cuts

            for bnd_h, used_factors in compute_obligation_handelman_cuts(
                leg_set_o, valid_ent, valid_cards, comp_vars
            ):
                ub_vars[z_col] = min(ub_vars[z_col], bnd_h)
                for m_cf, s_cf in leg_set_o - used_factors:
                    row_h = np.zeros(total_vars, dtype=np.float64)
                    row_h[z_col] = 1.0
                    if s_cf == "SIDE_BUY":
                        row_h[v_idx[m_cf]] = -bnd_h
                        rhs_lp.append(0.0)
                    else:
                        row_h[v_idx[m_cf]] = bnd_h
                        rhs_lp.append(bnd_h)
                    rows_lp.append(row_h)

        # 4) Exact McCormick parent lower bounds: `w_p >= ∑ val(lit) - (|p| - 1)`
        for pi, (legs, _) in enumerate(comp_parents):
            w_col = n_v + n_o + pi
            row = np.zeros(total_vars, dtype=np.float64)
            row[w_col] = -1.0
            n_sell = 0
            for m, s in legs:
                if s == "SIDE_BUY":
                    row[v_idx[m]] = 1.0
                else:
                    row[v_idx[m]] = -1.0
                    n_sell += 1
            rows_lp.append(row)
            rhs_lp.append(float(len(legs) - 1 - n_sell))

        lp_res = linprog(
            c=c_lp,
            A_ub=(np.vstack(rows_lp) if rows_lp else None),
            b_ub=(np.array(rhs_lp, dtype=np.float64) if rhs_lp else None),
            bounds=[(0.0, float(ub_vars[j])) for j in range(total_vars)],
            method="highs",
        )
        if lp_res.success and lp_res.fun is not None:
            return const_deficit + float(-lp_res.fun)
        return const_deficit + sum(q for _, q in comp_obls)

    valid_cards_int: list[tuple[tuple[int, ...], int]] = [
        (idxs, int(round(k_f))) for idxs, k_f in valid_cards
    ]

    if n_v <= 14:
        # Exact bitmask evaluation over all 2^|V| assignments (PROVEN exact on `[0, 1]^V ∩ Ω_E` by Theorem A!)
        n_states = 1 << n_v
        ent_checks = [
            (v_idx[mc], sc == "SIDE_BUY", v_idx[mt], st == "SIDE_BUY")
            for (mc, sc), (mt, st) in valid_ent
        ]
        card_masks = [
            (sum(1 << i for i in idxs), k_cap)
            for idxs, k_cap in valid_cards_int
        ]

        # Precompute positive/negative bitmasks for each term
        def _masks(terms: Sequence[tuple[tuple[tuple[str, str], ...], float]]) -> list[tuple[int, int, float]]:
            out: list[tuple[int, int, float]] = []
            for legs, q in terms:
                pos_m = 0
                neg_m = 0
                for m, s in legs:
                    bit = 1 << v_idx[m]
                    if s == "SIDE_BUY":
                        pos_m |= bit
                    else:
                        neg_m |= bit
                out.append((pos_m, neg_m, q))
            return out

        obl_masks = _masks(comp_obls)
        par_masks = _masks(comp_parents)
        best_def = -1e18
        for st in range(n_states):
            if ent_checks:
                admissible = True
                for ic, c_pos, it, t_pos in ent_checks:
                    vc = ((st >> ic) & 1) if c_pos else (1 - ((st >> ic) & 1))
                    vt = ((st >> it) & 1) if t_pos else (1 - ((st >> it) & 1))
                    if vt > vc:
                        admissible = False
                        break
                if not admissible:
                    continue
            if card_masks:
                admissible_c = True
                for cmask, k_cap in card_masks:
                    if (st & cmask).bit_count() > k_cap:
                        admissible_c = False
                        break
                if not admissible_c:
                    continue
            val = 0.0
            for pm, nm, q in obl_masks:
                if (st & pm) == pm and (st & nm) == 0:
                    val += q
            for pm, nm, q in par_masks:
                if (st & pm) == pm and (st & nm) == 0:
                    val -= q
            if val > best_def:
                best_def = val
        return (const_deficit + best_def) if best_def > -1e17 else const_deficit

    # |V| > 14: Exact HiGHS MILP linearization:
    # Variables: [x_0..x_{n_v-1} (binary), z_0..z_{n_o-1} (in [0,1]), w_0..w_{n_p-1} (in [0,1])]
    # Maximize sum q_o z_o - sum q_p w_p  <=>  Minimize -sum q_o z_o + sum q_p w_p
    n_o = len(comp_obls)
    n_p = len(comp_parents)
    total_vars = n_v + n_o + n_p
    c = np.zeros(total_vars, dtype=np.float64)
    integrality = np.zeros(total_vars, dtype=np.int8)
    integrality[:n_v] = 1
    for oi, (_, q) in enumerate(comp_obls):
        c[n_v + oi] = -float(q)
    for pi, (_, q) in enumerate(comp_parents):
        c[n_v + n_o + pi] = float(q)

    rows_A: list[np.ndarray] = []
    ub_list: list[float] = []

    # Exact governing-evidence entailment constraints: `val(tar_lit) - val(cov_lit) <= 0`
    for (mc, sc), (mt, st) in valid_ent:
        row = np.zeros(total_vars, dtype=np.float64)
        rhs = 0.0
        if st == "SIDE_BUY":
            row[v_idx[mt]] += 1.0
        else:
            row[v_idx[mt]] -= 1.0
            rhs -= 1.0
        if sc == "SIDE_BUY":
            row[v_idx[mc]] -= 1.0
        else:
            row[v_idx[mc]] += 1.0
            rhs += 1.0
        rows_A.append(row)
        ub_list.append(rhs)

    # Exact governing-evidence cardinality bounds: `∑_{i in idxs} x_i <= k_cap` (ANY k >= 1!)
    for idxs, k_cap in valid_cards_int:
        row = np.zeros(total_vars, dtype=np.float64)
        for i in idxs:
            row[i] = 1.0
        rows_A.append(row)
        ub_list.append(float(k_cap))

    # Obligation upper bounds: z_o <= x_v (if SIDE_BUY), z_o <= 1 - x_v (if SIDE_SELL)
    for oi, (legs, _) in enumerate(comp_obls):
        z_col = n_v + oi
        for m, s in legs:
            row = np.zeros(total_vars, dtype=np.float64)
            row[z_col] = 1.0
            if s == "SIDE_BUY":
                row[v_idx[m]] = -1.0
                ub_list.append(0.0)
            else:
                row[v_idx[m]] = 1.0
                ub_list.append(1.0)
            rows_A.append(row)

    # Parent lower bounds: w_p >= sum_{lit} lit(x) - (|p| - 1)
    # <=> sum_{BUY} x_v - sum_{SELL} x_v - w_p <= |p| - 1 - #{SELL}
    for pi, (legs, _) in enumerate(comp_parents):
        w_col = n_v + n_o + pi
        row = np.zeros(total_vars, dtype=np.float64)
        row[w_col] = -1.0
        n_sell = 0
        for m, s in legs:
            if s == "SIDE_BUY":
                row[v_idx[m]] = 1.0
            else:
                row[v_idx[m]] = -1.0
                n_sell += 1
        rows_A.append(row)
        ub_list.append(float(len(legs) - 1 - n_sell))

    if rows_A:
        A_mat = np.vstack(rows_A)
        lb_arr = np.full(len(ub_list), -np.inf, dtype=np.float64)
        ub_arr = np.array(ub_list, dtype=np.float64)
        constraints = LinearConstraint(A_mat, lb_arr, ub_arr)
    else:
        constraints = ()

    res = milp(
        c=c,
        integrality=integrality,
        bounds=Bounds(np.zeros(total_vars), np.ones(total_vars)),
        constraints=constraints,
    )
    if res.success and res.fun is not None:
        return const_deficit + float(-res.fun)
    # Fail-closed fallback ONLY if MILP fails to prove optimality
    return const_deficit + sum(q for _, q in comp_obls)


def _min_portfolio_residual_under_condition(
    *,
    venue: VenueKind,
    owned_inventory: Sequence[InventoryLot],
    committed_obligations: Sequence[CommittedComboObligation],
    fixed_literals: Sequence[tuple[str, str]],
    entailment_graph: EntailmentCoverGraph | None = None,
) -> tuple[float, float, float]:
    """Compute exact fail-closed `(min_residual_after_unresolved, unresolved_qty, resolved_min_before_unres)`.

    Implements Lean Theorems `pooled_portfolio_residual_floor_exact` + `entailment_lifts_to_combo_product`:
      `min_{w in Ω_ent : fixed(w) = 1} [ sum_{p in Parents} q_p p(w) - sum_{o in ResolvedObls} q_o o(w) ] - U_unres`
    Handles pooled fungible lots (`6A + 6A = 12A`), synthetic assembled parents (`10AB + 10A(1-B) = 10A`),
    multi-parent cover (`10A + 10B - 10AB`), generalized governing-evidence entailment (`BTC>=100k` covering
    `BTC>=110k ∧ D` + contrapositive complements), arbitrary `r > 20` obligations via connected-component
    pivotal decomposition + exact HiGHS MILP, and open-world fail-closed deduction of EVERY unresolved short combo.
    """
    fixed_map: dict[str, str] = {}
    for m, s in fixed_literals:
        prev = fixed_map.get(m)
        if prev is not None and prev != s:
            return 0.0, 0.0, 0.0
        fixed_map[m] = s

    # Expand `fixed_map` with every exact (`delta == 0`) governing-evidence ancestor of `fixed_literals`,
    # AND apply general linear cardinality exhaustion (`∑ y_m <= K`: if `K` markets in `E` are already fixed
    # to `SIDE_BUY`, every remaining market in `E` MUST settle `0` = `SIDE_SELL` — for ANY `K >= 1`!).
    if entailment_graph is not None and len(entailment_graph) > 0 and fixed_map:
        changed = True
        while changed:
            changed = False
            for m, s in list(fixed_map.items()):
                for cm, cs in entailment_graph.exact_covers_of((m, s)).keys():
                    prev = fixed_map.get(cm)
                    if prev is not None and prev != cs:
                        return 0.0, 0.0, 0.0
                    if prev is None:
                        fixed_map[cm] = cs
                        changed = True
            seen_cb_ids: set[int] = set()
            for m, s in list(fixed_map.items()):
                if s != "SIDE_BUY":
                    continue
                for cb in entailment_graph.cardinality_bounds_for_market(m):
                    if id(cb) in seen_cb_ids or cb.venue != venue:
                        continue
                    seen_cb_ids.add(id(cb))
                    fixed_yes = sum(1 for cm in cb.market_ids if fixed_map.get(cm) == "SIDE_BUY")
                    if fixed_yes > cb.max_payout_sum_k + 1e-9:
                        return 0.0, 0.0, 0.0
                    if abs(fixed_yes - cb.max_payout_sum_k) <= 1e-9:
                        for cm in cb.market_ids:
                            if cm not in fixed_map:
                                fixed_map[cm] = "SIDE_SELL"
                                changed = True

    # 1) Pool ALL covering parent lots on `venue` (long/short straight lots + long combo lots with known legs)
    const_val = 0.0
    rem_parents: list[tuple[tuple[tuple[str, str], ...], float]] = []
    for inv_l in owned_inventory:
        if inv_l.venue != venue or inv_l.net_qty == 0:
            continue
        p_set = _lot_cover_literal_set(inv_l)
        if p_set is None:
            continue
        q_p = float(abs(inv_l.net_qty))
        ok, rem = _simplify_term_under_fixed(tuple(p_set), fixed_map)
        if not ok:
            continue
        if not rem:
            const_val += q_p
        else:
            rem_parents.append((rem, q_p))

    # 2) Deduplicate ALL open short combos + active committed obligations on `venue`
    seen_ob_ids: set[str] = set()
    unresolved_qty = 0.0
    rem_obls: list[tuple[tuple[tuple[str, str], ...], float]] = []

    def _add_ob(ob_id: str, ob_venue: VenueKind, ob_legs: Sequence[tuple[str, str]], qty: float) -> None:
        nonlocal const_val, unresolved_qty
        if qty <= 0.0 or ob_venue != venue:
            return
        if ob_id and ob_id in seen_ob_ids:
            return
        if ob_id:
            seen_ob_ids.add(ob_id)
        if not ob_legs:
            # Open-world fail-closed (`unresolved_combo_fail_closed_preserves_coverage`)!
            unresolved_qty += float(qty)
            return
        ok, rem = _simplify_term_under_fixed(ob_legs, fixed_map)
        if not ok:
            return
        if not rem:
            const_val -= float(qty)
        else:
            rem_obls.append((rem, float(qty)))

    for ob in committed_obligations:
        _add_ob(ob.obligation_id, VenueKind.PMUS, ob.combo_legs, ob.quantity_contracts)
    for inv_l in owned_inventory:
        if inv_l.venue != venue or not inv_l.is_combo or inv_l.net_qty >= 0:
            continue
        inv_id = inv_l.lot_id or f"short_combo:{inv_l.instrument_id}"
        _add_ob(inv_id, inv_l.venue, inv_l.combo_legs, float(-inv_l.net_qty))

    if not rem_obls and not rem_parents:
        resolved_min = const_val
        return max(0.0, resolved_min - unresolved_qty), unresolved_qty, resolved_min

    # 3) Decompose `(rem_parents, rem_obls)` into connected components over shared markets + licensed entailment edges.
    #    Only connected components are needed: a spanning star for a k-market factor has k-1 edges
    #    and induces identical connected components to a k*(k-1)/2 clique (4.20x faster at 27k+ instruments).
    adj: dict[str, set[str]] = {}

    def connect(markets: Sequence[str]) -> None:
        if not markets:
            return
        root = markets[0]
        neighbors = adj.setdefault(root, set())
        for market in markets[1:]:
            neighbors.add(market)
            adj.setdefault(market, set()).add(root)

    for legs, _ in rem_parents + rem_obls:
        connect([market for market, _ in legs])

    active_ent_pairs: tuple[tuple[tuple[str, str], tuple[str, str]], ...] = ()
    active_card_bounds: list[tuple[tuple[str, ...], float]] = []
    if entailment_graph is not None and len(entailment_graph) > 0 and adj:
        active_ent_pairs = entailment_graph.exact_entailment_pairs_among(adj.keys())
        for (mc, _), (mt, _) in active_ent_pairs:
            if mc in adj and mt in adj and mc != mt:
                adj[mc].add(mt)
                adj[mt].add(mc)
        # Attach general linear cardinality bounds `∑_{m in active ∩ E} x_m <= K_max - #{fixed YES in E}`!
        # Works identically for ANY `K >= 1` (`k=1` single-winner, `k=2` Top-2 / co-winner tie, `k=4` Top-4)!
        for cb in entailment_graph.cardinality_bounds_touching(adj.keys()):
            if cb.venue != venue:
                continue
            fixed_yes = sum(1 for cm in cb.market_ids if fixed_map.get(cm) == "SIDE_BUY")
            k_rem = float(cb.max_payout_sum_k) - float(fixed_yes)
            rem_ms = tuple(cm for cm in cb.market_ids if cm in adj and cm not in fixed_map)
            if len(rem_ms) >= 2 and k_rem < len(rem_ms) - 1e-9:
                active_card_bounds.append((rem_ms, max(0.0, k_rem)))
                connect(rem_ms)

    visited: set[str] = set()
    var_to_comp: dict[str, int] = {}
    comps_vars: list[list[str]] = []
    for m in sorted(adj.keys()):
        if m in visited:
            continue
        cid = len(comps_vars)
        stack = [m]
        visited.add(m)
        c_vars: list[str] = []
        while stack:
            cur = stack.pop()
            c_vars.append(cur)
            var_to_comp[cur] = cid
            for nxt in adj[cur]:
                if nxt not in visited:
                    visited.add(nxt)
                    stack.append(nxt)
        comps_vars.append(sorted(c_vars))

    comp_parents: list[list[tuple[tuple[tuple[str, str], ...], float]]] = [[] for _ in comps_vars]
    comp_obls: list[list[tuple[tuple[tuple[str, str], ...], float]]] = [[] for _ in comps_vars]
    comp_ents: list[list[tuple[tuple[str, str], tuple[str, str]]]] = [[] for _ in comps_vars]
    comp_cards: list[list[tuple[tuple[str, ...], float]]] = [[] for _ in comps_vars]
    for legs, q in rem_parents:
        comp_parents[var_to_comp[legs[0][0]]].append((legs, q))
    for legs, q in rem_obls:
        comp_obls[var_to_comp[legs[0][0]]].append((legs, q))
    for cov_lit, tar_lit in active_ent_pairs:
        c_id = var_to_comp.get(cov_lit[0])
        if c_id is not None and c_id == var_to_comp.get(tar_lit[0]):
            comp_ents[c_id].append((cov_lit, tar_lit))
    for rem_ms, k_rem in active_card_bounds:
        c_id = var_to_comp.get(rem_ms[0])
        if c_id is not None:
            comp_cards[c_id].append((rem_ms, k_rem))

    # Sum exact signed component max-deficits across ALL components (including parent-only synthetic
    # partition components like `10 B + 10 (1 - B)` and `k`-winner `NO` pools like `10 NO(A) + 10 NO(C)`!)
    total_max_deficit = 0.0
    for cid, c_vars in enumerate(comps_vars):
        total_max_deficit += _solve_component_max_deficit(
            c_vars,
            comp_parents[cid],
            comp_obls[cid],
            comp_ents[cid],
            comp_cards[cid],
        )

    resolved_min = const_val - total_max_deficit
    return max(0.0, resolved_min - unresolved_qty), unresolved_qty, resolved_min


def _lot_cover_literal_set(lot: InventoryLot) -> frozenset[tuple[str, str]] | None:
    if lot.net_qty == 0:
        return None
    if lot.is_combo:
        if lot.net_qty <= 0 or not lot.combo_legs:
            return None
        return frozenset(lot.combo_legs)
    return frozenset(((lot.instrument_id, "SIDE_BUY" if lot.net_qty > 0 else "SIDE_SELL"),))


def can_portfolio_support_joint_actions(
    *,
    venue: VenueKind = VenueKind.PMUS,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    additional_short_combos: Sequence[tuple[Sequence[tuple[str, str]], float]] = (),
    exit_lot_slices: Sequence[tuple[str, float]] = (),
    entailment_graph: EntailmentCoverGraph | None = None,
) -> bool:
    """Exact post-action global residual verification (`post_action_global_residual_iff_safe_tranche`).

    Constructs the exact successor portfolio after executing ALL `exit_lot_slices` (reducing owned lots)
    and ALL `additional_short_combos` (adding new short obligations), then verifies globally across
    ALL fractional worlds `w in [0, 1]^V ∩ Ω_E` that `min_w R_next(w) >= U_unres`!
    """
    exit_map: dict[str, float] = {}
    for lk, q_ex in exit_lot_slices:
        if q_ex > 0.0:
            exit_map[lk] = exit_map.get(lk, 0.0) + float(q_ex)

    seen_exit_keys: set[str] = set()
    next_inv: list[InventoryLot] = []
    for l in owned_inventory:
        lk = l.lot_id or f"{l.venue.value}:{l.instrument_id}"
        q_ex = exit_map.get(lk, 0.0)
        if q_ex > 0.0 and l.venue == venue:
            seen_exit_keys.add(lk)
            q_abs = float(abs(l.net_qty))
            if q_ex > q_abs + 1e-9:
                return False
            rem = q_abs - q_ex
            if rem > 1e-9:
                rem_frac = Fraction(rem).limit_denominator(1_000_000)
                next_inv.append(
                    InventoryLot(
                        venue=l.venue,
                        instrument_id=l.instrument_id,
                        net_qty=(rem_frac if l.net_qty > 0 else -rem_frac),
                        avg_entry_price=l.avg_entry_price,
                        is_combo=l.is_combo,
                        combo_legs=l.combo_legs,
                        acquired_at_ms=l.acquired_at_ms,
                        lot_id=l.lot_id,
                    )
                )
        else:
            next_inv.append(l)
    if any(lk not in seen_exit_keys for lk in exit_map):
        return False

    for idx, (legs, q_add) in enumerate(additional_short_combos):
        if q_add <= 1e-12:
            continue
        q_f = Fraction(float(q_add)).limit_denominator(1_000_000)
        if q_f <= 0:
            continue
        next_inv.append(
            InventoryLot(
                venue=venue,
                instrument_id=f"__probe_short_{idx}__",
                net_qty=-q_f,
                avg_entry_price=Fraction(1, 2),
                is_combo=True,
                combo_legs=tuple(legs),
                lot_id=f"__probe_short_{idx}__",
            )
        )

    _, unres_all, res_min_all = _min_portfolio_residual_under_condition(
        venue=venue,
        owned_inventory=next_inv,
        committed_obligations=committed_obligations,
        fixed_literals=(),
        entailment_graph=entailment_graph,
    )
    return (res_min_all - unres_all) >= -1e-7


def compute_post_action_cover_capacity_bounds(
    target_combo_legs: Sequence[tuple[str, str]],
    *,
    venue: VenueKind = VenueKind.PMUS,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    entailment_graph: EntailmentCoverGraph | None = None,
) -> tuple[float, float]:
    """Return `(certified_fractional_capacity, conditioned_upper_bound)` (`post_action_global_residual_iff_safe_tranche`).

    - Step 1: Verify pre-action global non-negativity `min_{w in Ω_E} R(w) >= U_unres`.
    - Step 2: Compute fast upper bound `q_hi = min_{w in Ω_E : H(w) = 1} R(w) - U_unres`.
    - Step 3: On unconstrained `[0, 1]^V` (no entailment/cardinality constraints), multilinearity
      guarantees `q_cert == q_hi` identically! When `entailment_graph` is active, ALWAYS verify the
      ENTIRE post-action successor residual `R(w) - q * H(w) >= U_unres` globally across ALL
      fractional worlds `w in [0, 1]^V ∩ Ω_E`—bisecting cleanly to exact `q_cert ∈ [0, q_hi]`
      whenever conditioning on `H(w) = 1` overstates fractional capacity (e.g. `A - BD` vs `A(1-B)`
      under `B <= A` at `(0.5, 0.5, 1)`)!
    """
    if not target_combo_legs:
        return 0.0, 0.0
    has_obls = bool(committed_obligations) or any(
        l.venue == venue and l.is_combo and l.net_qty < 0 for l in owned_inventory
    )
    if has_obls:
        _, unres_all, res_min_all = _min_portfolio_residual_under_condition(
            venue=venue,
            owned_inventory=owned_inventory,
            committed_obligations=committed_obligations,
            fixed_literals=(),
            entailment_graph=entailment_graph,
        )
        if res_min_all - unres_all < -1e-9:
            return 0.0, 0.0

    q_hi, _, _ = _min_portfolio_residual_under_condition(
        venue=venue,
        owned_inventory=owned_inventory,
        committed_obligations=committed_obligations,
        fixed_literals=target_combo_legs,
        entailment_graph=entailment_graph,
    )
    if q_hi <= 1e-9:
        return 0.0, 0.0

    # Fast exact path: unconstrained multilinear cube `[0, 1]^V` with distinct target variables
    # has `q_cert == q_hi` identically!
    has_distinct_target_vars = len({m for m, _ in target_combo_legs}) == len(target_combo_legs)
    if has_distinct_target_vars and (entailment_graph is None or len(entailment_graph) == 0):
        q_r = round(q_hi, 6)
        return q_r, q_r

    # Entailment/cardinality active: verify the ENTIRE post-action successor residual `R - q*H >= U_unres`!
    if can_portfolio_support_joint_actions(
        venue=venue,
        owned_inventory=owned_inventory,
        committed_obligations=committed_obligations,
        additional_short_combos=((target_combo_legs, q_hi),),
        entailment_graph=entailment_graph,
    ):
        q_r = round(q_hi, 6)
        return q_r, q_r

    # Downward-closed 1D bisection (`post_action_global_residual_iff_safe_tranche`) for exact safe tranche `q_cert`!
    lo, hi = 0.0, float(q_hi)
    for _ in range(26):
        mid = 0.5 * (lo + hi)
        if mid <= 1e-9:
            break
        if can_portfolio_support_joint_actions(
            venue=venue,
            owned_inventory=owned_inventory,
            committed_obligations=committed_obligations,
            additional_short_combos=((target_combo_legs, mid),),
            entailment_graph=entailment_graph,
        ):
            lo = mid
        else:
            hi = mid
        if hi - lo <= 1e-7:
            break
    if lo < 1e-6:
        lo = 0.0
    return round(lo, 6), round(q_hi, 6)


def compute_pooled_portfolio_cover_capacity(
    target_combo_legs: Sequence[tuple[str, str]],
    *,
    venue: VenueKind = VenueKind.PMUS,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    entailment_graph: EntailmentCoverGraph | None = None,
) -> float:
    """Exact fractionally-certified post-action cover capacity `q_cert(T)` across ALL `[0, 1]^V ∩ Ω_E`."""
    q_cert, _ = compute_post_action_cover_capacity_bounds(
        target_combo_legs,
        venue=venue,
        owned_inventory=owned_inventory,
        committed_obligations=committed_obligations,
        entailment_graph=entailment_graph,
    )
    return q_cert


def compute_lot_encumbrance_and_proceeds(
    lot: InventoryLot,
    *,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    target_combo_legs: Sequence[tuple[str, str]] | None = None,
    pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
    entailment_graph: EntailmentCoverGraph | None = None,
) -> LotPortfolioEncumbrance:
    """Canonical portfolio encumbrance, free-exitable quantity, residual capacity & net proceeds for `lot`.

    Grounded in Lean Theorem `pooled_portfolio_residual_floor_exact` + `entailment_lifts_to_combo_product`:
    - Free-exitable slice of `lot` is `min(lot_qty, min_{w in Ω_ent : lot(w)=1} R(w) - U_unres)`,
      protecting both direct AND entailed short combo obligations from uncovered parent disposal!
    """
    lot_qty = float(abs(lot.net_qty))
    cost_basis = float(lot.cost_basis_usd)
    lot_set = _lot_cover_literal_set(lot)
    if lot_qty <= 0.0 or lot_set is None:
        return LotPortfolioEncumbrance(
            lot_qty=lot_qty,
            peak_encumbered_qty=0.0,
            free_exitable_qty=lot_qty,
            unresolved_short_combo_qty=0.0,
            residual_capacity_for_target=0.0,
            prior_executed_net_proceeds_usd=0.0,
            unrecovered_cost_basis_usd=cost_basis,
            cumulative_floor_before_new_sale_usd=-cost_basis,
        )

    # Ensure `lot` is present in the portfolio snapshot passed to the canonical residual solver
    inv_has_lot = any(
        (l is lot) or (lot.lot_id and l.lot_id == lot.lot_id)
        for l in owned_inventory
    )
    full_inv = list(owned_inventory) if inv_has_lot else [lot, *owned_inventory]

    # Exact portfolio-level free-exitable capacity for `lot` (`min_{w in Ω_ent: lot(w)=1} R(w) - U_unres`)!
    free_from_portfolio, unresolved_qty, _ = _min_portfolio_residual_under_condition(
        venue=lot.venue,
        owned_inventory=full_inv,
        committed_obligations=committed_obligations,
        fixed_literals=tuple(lot_set),
        entailment_graph=entailment_graph,
    )
    free_exit = min(lot_qty, free_from_portfolio)
    peak_enc = max(0.0, lot_qty - free_exit)

    def _expand_exact_ancestors(legs: Sequence[tuple[str, str]]) -> frozenset[tuple[str, str]]:
        if entailment_graph is None or len(entailment_graph) == 0:
            return frozenset(legs)
        exp = set(legs)
        for t_lit in legs:
            exp.update(entailment_graph.exact_covers_of(t_lit).keys())
        return frozenset(exp)

    # Exact residual capacity for `target_combo_legs` (direct subset OR exact licensed entailment!)
    target_covered = (
        target_combo_legs is not None and lot_set.issubset(_expand_exact_ancestors(target_combo_legs))
    )
    if target_covered and target_combo_legs is not None:
        port_res, _ = compute_post_action_cover_capacity_bounds(
            target_combo_legs,
            venue=lot.venue,
            owned_inventory=full_inv,
            committed_obligations=committed_obligations,
            entailment_graph=entailment_graph,
        )
        # Single-lot view caps at `lot_qty`; pooled view is accessed via `compute_pooled_portfolio_cover_capacity`!
        residual_cap = min(lot_qty, port_res)
    else:
        residual_cap = 0.0

    # Prior net proceeds STRICTLY from executed open short combos with known `combo_legs`,
    # deterministically attributed to ONE canonical primary covering parent lot (zero double-crediting!).
    prior_net_proceeds = 0.0
    for inv_l in full_inv:
        if inv_l is lot or inv_l.venue != lot.venue or not inv_l.is_combo or inv_l.net_qty >= 0:
            continue
        if not inv_l.combo_legs:
            continue
        ob_set = _expand_exact_ancestors(inv_l.combo_legs)
        if not lot_set.issubset(ob_set):
            continue
        covering_parents = [
            p
            for p in full_inv
            if p.venue == inv_l.venue
            and p is not inv_l
            and (ps := _lot_cover_literal_set(p)) is not None
            and ps.issubset(ob_set)
        ]
        if covering_parents:
            primary = min(
                covering_parents,
                key=lambda p: (
                    float(p.cost_basis_usd) / max(1e-9, float(abs(p.net_qty))),
                    p.lot_id or p.instrument_id,
                ),
            )
            is_owner = (primary is lot) or (
                (primary.lot_id or primary.instrument_id) == (lot.lot_id or lot.instrument_id)
            )
        else:
            is_owner = True
        if is_owner:
            q_short = float(-inv_l.net_qty)
            fee_u = float(pmus_fees.maker_fee(inv_l.avg_entry_price, Fraction(1), is_combo=True))
            prior_net_proceeds += max(0.0, q_short * (float(inv_l.avg_entry_price) - fee_u))

    unrecovered = max(0.0, cost_basis - prior_net_proceeds)
    cum_floor = prior_net_proceeds - cost_basis

    return LotPortfolioEncumbrance(
        lot_qty=round(lot_qty, 6),
        peak_encumbered_qty=round(peak_enc, 6),
        free_exitable_qty=round(free_exit, 6),
        unresolved_short_combo_qty=round(unresolved_qty, 6),
        residual_capacity_for_target=round(residual_cap, 6),
        prior_executed_net_proceeds_usd=round(prior_net_proceeds, 6),
        unrecovered_cost_basis_usd=round(unrecovered, 6),
        cumulative_floor_before_new_sale_usd=round(cum_floor, 6),
    )


def compute_exact_residual_cover_capacity(
    lot: InventoryLot,
    target_combo_legs: Sequence[tuple[str, str]],
    *,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    entailment_graph: EntailmentCoverGraph | None = None,
) -> float:
    """Exact fail-closed residual capacity of `lot` for selling `target_combo_legs`."""
    return compute_lot_encumbrance_and_proceeds(
        lot,
        owned_inventory=owned_inventory,
        committed_obligations=committed_obligations,
        target_combo_legs=target_combo_legs,
        entailment_graph=entailment_graph,
    ).residual_capacity_for_target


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


def _canonical_prior_proceeds_by_lot_id(
    owned_inventory: Sequence[InventoryLot],
    *,
    venue: VenueKind = VenueKind.PMUS,
    pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
    entailment_graph: EntailmentCoverGraph | None = None,
) -> dict[int, float]:
    """Exact proceeds-conserving, lot-split-invariant attribution of prior short-combo proceeds.

    Guarantees `sum_l attributed(l) <= sum_s net_proceeds(s)` identically across the entire
    portfolio (NEVER double-counting a multi-parent combo `A ∧ B` onto both `A` and `B`!),
    while grouping positive lots by canonical literal signature `l_set` first so splitting
    `12 A` into `6 A + 6 A` produces the exact same attribution (`single_commitment_lot_split_invariance`).
    """
    pos_groups: dict[frozenset[tuple[str, str]], list[InventoryLot]] = {}
    for l in owned_inventory:
        if l.venue != venue or l.net_qty == 0:
            continue
        if l.is_combo and l.net_qty < 0:
            continue
        l_set = _lot_cover_literal_set(l)
        if l_set is None:
            continue
        pos_groups.setdefault(l_set, []).append(l)

    if not pos_groups:
        return {}

    # Canonical summary per literal group: `(sorted_lits, unit_cost, total_qty, lots)`
    group_meta: list[tuple[float, tuple[tuple[str, str], ...], float, list[InventoryLot]]] = []
    for l_set, lots in pos_groups.items():
        tot_q = sum(float(abs(l.net_qty)) for l in lots)
        if tot_q <= 1e-12:
            continue
        tot_cost = sum(float(l.cost_basis_usd) for l in lots)
        group_meta.append((tot_cost / tot_q, tuple(sorted(l_set)), tot_q, lots))
    group_meta.sort(key=lambda item: (round(item[0], 9), item[1]))

    attributed_by_id: dict[int, float] = {}
    seen_short_ids: set[str] = set()
    short_lots = [
        l
        for l in owned_inventory
        if l.venue == venue and l.is_combo and l.net_qty < 0 and l.combo_legs
    ]
    short_lots.sort(key=lambda l: (l.acquired_at_ms, l.lot_id or l.instrument_id))

    for inv_l in short_lots:
        sid = inv_l.lot_id or f"short:{inv_l.instrument_id}"
        if sid in seen_short_ids:
            continue
        seen_short_ids.add(sid)
        q_short = float(-inv_l.net_qty)
        if q_short <= 1e-12:
            continue
        fee_u_s = float(pmus_fees.maker_fee(inv_l.avg_entry_price, Fraction(1), is_combo=True))
        net_s = max(0.0, q_short * (float(inv_l.avg_entry_price) - fee_u_s))
        if net_s <= 1e-12:
            continue

        # Allocate `q_short` greedily across cheapest covering literal groups without exceeding `q_short`
        rem_q = q_short
        for _u_cost, _key, tot_q, lots in group_meta:
            if rem_q <= 1e-12:
                break
            cap_g = compute_pooled_portfolio_cover_capacity(
                inv_l.combo_legs,
                venue=venue,
                owned_inventory=lots,
                committed_obligations=(),
                entailment_graph=entailment_graph,
            )
            if cap_g <= 1e-9:
                continue
            take_q = min(rem_q, cap_g)
            share_usd = net_s * (take_q / q_short)
            for l in lots:
                w = float(abs(l.net_qty)) / tot_q
                attributed_by_id[id(l)] = attributed_by_id.get(id(l), 0.0) + share_usd * w
            rem_q -= take_q

        # Synthetic assembled-parent fallback (e.g. `10 AB + 10 A(1-B) = 10 A` covering `10 AD`)
        # when no single literal group covered the remaining quantity: allocate conservatively across
        # all positive lots proportionally to their cover contribution, strictly bounded by `rem_q / q_short`.
        if rem_q > 1e-9:
            all_pos = [l for _, _, _, lots in group_meta for l in lots]
            tot_pos_cap = compute_pooled_portfolio_cover_capacity(
                inv_l.combo_legs,
                venue=venue,
                owned_inventory=all_pos,
                committed_obligations=(),
                entailment_graph=entailment_graph,
            )
            if tot_pos_cap > 1e-9:
                take_rem = min(rem_q, tot_pos_cap)
                rem_usd = net_s * (take_rem / q_short)
                tot_pos_q = sum(float(abs(l.net_qty)) for l in all_pos)
                if tot_pos_q > 1e-12:
                    for l in all_pos:
                        w = float(abs(l.net_qty)) / tot_pos_q
                        attributed_by_id[id(l)] = attributed_by_id.get(id(l), 0.0) + rem_usd * w

    return attributed_by_id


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


def signed_parent_residual_bounds(
    parent_lots: Sequence[InventoryLot],
    target: Sequence[tuple[str, str]],
    quantity: float,
    books: Mapping[str, OrderBookLadder],
    *,
    owned_inventory: Sequence[InventoryLot],
    committed_obligations: Sequence[CommittedComboObligation] = (),
    entailment_graph: Any | None = None,
) -> tuple[float, float, float] | None:
    """Return model-free pricing-law bounds `(lower, upper)` per unit of `H` and reserved units `a` of `P - H`.

    Works for ANY combo size `k >= 2` (`parent < child`, eliminating the legacy `len == 2` cap)
    and certifies `R(ω) - q H(ω) >= a (P(ω) - H(ω))` across fractional settlement via Lean
    `retained_parent_payoff_iff_joint_delivery` (`a P + (q - a) H <= R`) with full entailment
    & existing-obligation awareness.
    """
    if not parent_lots or quantity <= 0.0:
        return None
    parent = _lot_cover_literal_set(parent_lots[0])
    child = frozenset(target)
    if (
        not parent
        or not (parent < child)
        or len({m for m, _ in target}) != len(target)
        or any(s not in ("SIDE_BUY", "SIDE_SELL") for _, s in target)
        or any(_lot_cover_literal_set(l) != parent for l in parent_lots)
        or sum(float(abs(l.net_qty)) for l in parent_lots) + 1e-9 < quantity
    ):
        return None

    lo: dict[tuple[str, str], float] = {}
    hi: dict[tuple[str, str], float] = {}
    for market, side in child:
        book = books.get(market)
        b = float(book.bids[0].price) if book and book.bids else 0.0
        a = float(book.asks[0].price) if book and book.asks else 1.0
        if not (0.0 <= b <= a <= 1.0):
            return None
        lo[market, side], hi[market, side] = (b, a) if side == "SIDE_BUY" else (1.0 - a, 1.0 - b)

    rest = child - parent
    lower = max(0.0, sum(lo[p] for p in parent) - (len(parent) - 1) - min(hi[r] for r in rest))
    upper = min(min(hi[p] for p in parent), sum(1.0 - lo[r] for r in rest))

    # Certify `R - qH >= a(P - H)` <=> `aP + (q - a)H <= R` (`retained_parent_payoff_iff_joint_delivery`)
    def supported(a_val: float) -> bool:
        remaining = a_val
        exits: list[tuple[str, float]] = []
        for lot in parent_lots:
            take = min(remaining, float(abs(lot.net_qty)))
            if take > 1e-12:
                exits.append((lot.lot_id or f"{lot.venue.value}:{lot.instrument_id}", take))
                remaining -= take
        rem_h = quantity - a_val
        add_shorts = ((target, rem_h),) if rem_h > 1e-12 else ()
        return can_portfolio_support_joint_actions(
            owned_inventory=owned_inventory,
            committed_obligations=committed_obligations,
            additional_short_combos=add_shorts,
            exit_lot_slices=exits,
            entailment_graph=entailment_graph,
        )

    available = quantity
    has_constraints = bool(
        committed_obligations
        or any(l.is_combo and l.net_qty < 0 for l in owned_inventory)
        or (entailment_graph is not None and len(entailment_graph) > 0)
    )
    if has_constraints:
        keys = [l.lot_id or f"{l.venue.value}:{l.instrument_id}" for l in owned_inventory if l.venue == VenueKind.PMUS]
        if len(set(keys)) != len(keys):
            return None
        if not supported(quantity):
            if not supported(0.0):
                return None
            lo_a, hi_a = 0.0, quantity
            while hi_a - lo_a > max(1e-7, quantity * 1e-8):
                mid = (lo_a + hi_a) / 2.0
                if supported(mid):
                    lo_a = mid
                else:
                    hi_a = mid
            available = lo_a

    return lower * available / quantity, upper * available / quantity, available


def price_covered_rfq_two_sided(
    rfq: LiveRFQObservation,
    *,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    leg_l2_books: Mapping[str, OrderBookLadder] | None = None,
    pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
    initial_wealth_usd: float = 155.45,
    capital_shadow_price_lambda: float = 0.0,
    capital_rate: EndogenousCapitalRate | None = None,
    hours_to_settlement: float = 24.0,
    entailment_graph: EntailmentCoverGraph | None = None,
    max_entailment_shortfall_delta: float = 0.0,
    continuation_value_unit: float | None = None,
    continuation_value_bounds: tuple[float, float] | None = None,
    successor_residual_bounds: tuple[float, float] | None = None,
    max_standalone_drawdown_usd: float | None = None,
    expected_second_customer_net_unit: float | None = None,
    fallback_residual_unit: float = 0.0,
    min_profit_margin_per_contract: float | None = None,
    target_maker_bid_price: float | None = None,
    max_bid_side_drawdown_usd: float = 0.25,
    min_quote_tick: float = 0.0001,
    quote_exploration: QuoteExploration | None = None,
) -> CoveredRFQQuotePlan | None:
    """Price a live PMUS RFQ across ALL leg counts (`2..50`) with ZERO invented constants.

    Grounded strictly in Lean Theorems:
    - `synthetic_parent_cover_equivalence` & `complementary_combo_pair_covers_third_claim`:
      economically identical inventory (`10 AB + 10 A(1-B)` vs `10 A`) produces the IDENTICAL
      cover pool, unit cost basis, reservation ask, and settlement floor for `10 AD`!
    - `residual_sale_marginal_floor_and_continuation`: uses ONLY exact unrecovered cost basis,
      exact model-free continuation floor `max(0, frechet_lo)` (or explicit calibrated
      `continuation_value_unit`), and actual supplied/endogenous `capital_shadow_price_lambda`
      (ZERO invented `0.25 * prod(bids)` and ZERO hardcoded `2%` hurdle!).
    - `unhedged_long_combo_settlement_floor_is_full_cost`: the bid-side cash floor is
      `-(q * (maker_bid_px + bid_fee))`. Use the full simplex over possible acceptances and
      report the break-even `breakeven_requester_buy_prob` and the P&L interval.
    """
    n_legs = len(rfq.legs)
    if n_legs < 2:
        return None

    books_map = leg_l2_books or {}
    constituent_ids = tuple(dict.fromkeys(l.market_id for l in rfq.legs if l.market_id))
    constituent_signed = tuple((l.market_id, l.side) for l in rfq.legs if l.market_id)
    req_leg_set = frozenset(constituent_signed)
    req_fixed_map = {m: s for m, s in constituent_signed}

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
    req_qty: float | None = None
    if rfq.order_qty_contracts is not None and rfq.order_qty_contracts > 0:
        req_qty = float(rfq.order_qty_contracts)
    elif rfq.cash_order_qty_usd is not None and rfq.cash_order_qty_usd > 0:
        ref_px = max(0.05, min(0.99, frechet_hi))
        req_qty = max(0.01, float(rfq.cash_order_qty_usd) / ref_px)

    # Admissible continuation-value interval `[v_keep_lo, v_keep_hi]` (`interval_dominant_residual_reservation`):
    # Intersect any supplied evidenced bounds with exact model-free Fréchet `[max(0, frechet_lo), frechet_hi]`.
    # ZERO invented constants (`0.25 * prod`, `2%` hurdle STAY DELETED!):
    # - When `continuation_value_unit` is supplied, the interval collapses to `[v, v]`.
    # - When only an interval `[v_keep_lo, v_keep_hi]` is known on a zero-basis residual (`marginal_basis == 0`),
    #   quoting at `effective_unit_floor = max(marginal_unit_basis, v_keep_hi)` strictly DOMINATES every
    #   admissible `V in [v_keep_lo, v_keep_hi]` immediately (making uncertainty commercially actionable!),
    #   while retaining `v_keep_hi - v_keep_lo` as the exact price-sharpening VoI gap!
    v_keep_lo = max(0.0, frechet_lo)
    v_keep_hi = max(v_keep_lo, min(1.0, frechet_hi))
    if continuation_value_unit is not None:
        v_pt = max(v_keep_lo, min(1.0, float(continuation_value_unit)))
        v_keep_lo = v_pt
        v_keep_hi = v_pt
    elif continuation_value_bounds is not None:
        b_lo = max(0.0, min(1.0, float(continuation_value_bounds[0])))
        b_hi = max(b_lo, min(1.0, float(continuation_value_bounds[1])))
        inter_lo = max(v_keep_lo, b_lo)
        inter_hi = min(v_keep_hi, b_hi)
        if inter_lo <= inter_hi + 1e-9:
            v_keep_lo = inter_lo
            v_keep_hi = max(inter_lo, inter_hi)
        else:
            v_keep_lo = b_lo
            v_keep_hi = b_hi
    continuation_range_width = max(0.0, v_keep_hi - v_keep_lo)
    interval_dominant_quote = False
    #    - Direct single/pooled lots (`10 A`, `6 A + 6 A`)
    #    - Synthetic partition-assembled parents (`10 AB + 10 A(1-B) = 10 A` covering `10 AD`!)
    #    - Generalized governing-evidence entailed parents (`10 (BTC>=100k)` covering `10 (BTC>=110k ∧ D)`!)
    best_owned: CoverCandidate | None = None
    best_owned_lots: tuple[InventoryLot, ...] = ()
    best_owned_enc: LotPortfolioEncumbrance | None = None
    best_owned_marginal_basis: float = 0.0
    best_owned_entailment_delta: float = 0.0
    best_owned_entailment_chain: tuple[str, ...] = ()
    best_owned_entailment_used: bool = False
    pooled_cap_cert: float = 0.0
    pooled_cap_hi: float = 0.0
    succ_res_lo = (
        max(0.0, min(1.0, float(min(successor_residual_bounds[0], successor_residual_bounds[1]))))
        if successor_residual_bounds is not None
        else 0.0
    )
    succ_res_hi = (
        max(succ_res_lo, min(1.0, float(max(successor_residual_bounds[0], successor_residual_bounds[1]))))
        if successor_residual_bounds is not None
        else 0.0
    )
    using_successor_incremental_pricing = bool(
        successor_residual_bounds is not None
        and succ_res_lo > 1e-9
        and max_standalone_drawdown_usd is not None
        and float(max_standalone_drawdown_usd) > 0.0
    )

    chosen_strip: tuple[tuple[tuple[str, str], ...], float] | None = None
    chosen_residual: tuple[float, float] | None = None

    # Build expanded exact-entailment target set (`delta == 0`) + provenance map
    expanded_req_leg_set: set[tuple[str, str]] = set(req_leg_set)
    expanded_req_fixed_map: dict[str, str] = dict(req_fixed_map)
    exact_ent_prov_by_lit: dict[tuple[str, str], tuple[str, ...]] = {}
    cardinality_cover_lots_by_ev: dict[str, list[InventoryLot]] = {}
    if entailment_graph is not None and len(entailment_graph) > 0:
        for t_lit in constituent_signed:
            for cov_lit, match in entailment_graph.exact_covers_of(t_lit).items():
                expanded_req_leg_set.add(cov_lit)
                if cov_lit != t_lit and cov_lit not in exact_ent_prov_by_lit:
                    exact_ent_prov_by_lit[cov_lit] = match.provenance_chain
                if cov_lit[0] not in expanded_req_fixed_map:
                    expanded_req_fixed_map[cov_lit[0]] = cov_lit[1]
            # Any general k-winner cardinality bound touching `t_lit = (m, SIDE_BUY)` lets pools of
            # `k` distinct `NO` lots in the same event synthetically cover `t_lit` (`∑ y_i <= k`)!
            if t_lit[1] == "SIDE_BUY":
                for cb in entailment_graph.cardinality_bounds_for_market(t_lit[0]):
                    if cb.venue != VenueKind.PMUS:
                        continue
                    cb_set = set(cb.market_ids) - {t_lit[0]}
                    for lot in owned_inventory:
                        if lot.venue == VenueKind.PMUS and not lot.is_combo and lot.net_qty < 0 and lot.instrument_id in cb_set:
                            cardinality_cover_lots_by_ev.setdefault(cb.event_id, []).append(lot)
                            exact_ent_prov_by_lit.setdefault(
                                (lot.instrument_id, "SIDE_SELL"),
                                (f"cardinality_k={cb.max_payout_sum_k}:{cb.provenance}",),
                            )

    if req_qty is not None:
        pooled_cap_cert, pooled_cap_hi = compute_post_action_cover_capacity_bounds(
            constituent_signed,
            venue=VenueKind.PMUS,
            owned_inventory=owned_inventory,
            committed_obligations=committed_obligations,
            entailment_graph=entailment_graph,
        )
        pooled_cap = pooled_cap_cert
        if pooled_cap + 1e-9 >= req_qty:
            covering_groups: dict[frozenset[tuple[str, str]], list[InventoryLot]] = {}
            all_direct_lots: list[InventoryLot] = []
            non_contradicting_parent_lots: list[InventoryLot] = []
            by_shared_target_lit: dict[tuple[str, str], list[InventoryLot]] = {}

            for lot in owned_inventory:
                if lot.venue != VenueKind.PMUS or lot.net_qty == 0:
                    continue
                l_set = _lot_cover_literal_set(lot)
                if l_set is None:
                    continue
                if l_set.issubset(expanded_req_leg_set):
                    covering_groups.setdefault(l_set, []).append(lot)
                    all_direct_lots.append(lot)
                ok_compat, _ = _simplify_term_under_fixed(tuple(l_set), expanded_req_fixed_map)
                if ok_compat:
                    non_contradicting_parent_lots.append(lot)
                    for shared_lit in (l_set & expanded_req_leg_set):
                        by_shared_target_lit.setdefault(shared_lit, []).append(lot)

            candidate_pools: list[tuple[tuple[tuple[str, str], ...], list[InventoryLot]]] = [
                (tuple(sorted(l_set)), grp) for l_set, grp in covering_groups.items()
            ]
            if len(covering_groups) > 1 and all_direct_lots:
                union_legs = tuple(sorted({lit for l_set in covering_groups for lit in l_set}))
                candidate_pools.append((union_legs, all_direct_lots))

            # Synthetic assembled parent pools (e.g. `10 AB + 10 A(1-B) = 10 A` sharing literal `("A", BUY)`)!
            seen_pool_sigs: set[tuple[int, ...]] = {
                tuple(sorted(id(l) for l in grp)) for _, grp in candidate_pools
            }
            for shared_lit, syn_lots in by_shared_target_lit.items():
                sig = tuple(sorted(id(l) for l in syn_lots))
                if sig not in seen_pool_sigs:
                    seen_pool_sigs.add(sig)
                    candidate_pools.append(((shared_lit,), syn_lots))
            for cb_ev_id, cb_lots in cardinality_cover_lots_by_ev.items():
                sig_cb = tuple(sorted(id(l) for l in cb_lots))
                if sig_cb not in seen_pool_sigs:
                    seen_pool_sigs.add(sig_cb)
                    cb_lits = tuple(sorted({(l.instrument_id, "SIDE_SELL") for l in cb_lots}))
                    candidate_pools.append((cb_lits, cb_lots))
            if non_contradicting_parent_lots:
                sig_all = tuple(sorted(id(l) for l in non_contradicting_parent_lots))
                if sig_all not in seen_pool_sigs:
                    seen_pool_sigs.add(sig_all)
                    candidate_pools.append((constituent_signed, non_contradicting_parent_lots))

            canonical_prior_net_by_lot_id = _canonical_prior_proceeds_by_lot_id(
                owned_inventory,
                venue=VenueKind.PMUS,
                pmus_fees=pmus_fees,
                entailment_graph=entailment_graph,
            )

            for legs_tuple, grp_lots in candidate_pools:
                # True gross covering capacity of `grp_lots` (direct, pooled, synthetic, or exact-entailed!)
                pool_gross_cap = compute_pooled_portfolio_cover_capacity(
                    constituent_signed,
                    venue=VenueKind.PMUS,
                    owned_inventory=grp_lots,
                    committed_obligations=(),
                    entailment_graph=entailment_graph,
                )
                if pool_gross_cap + 1e-9 < req_qty:
                    continue
                tot_cost_basis = sum(float(l.cost_basis_usd) for l in grp_lots)
                orig_unit_cost = tot_cost_basis / max(1e-9, pool_gross_cap)

                # Exact proceeds-conserving prior executed net proceeds attributed to `grp_lots`
                # (NEVER double-counts a multi-parent combo's proceeds across two overlapping parents!).
                grp_prior_net = sum(canonical_prior_net_by_lot_id.get(id(l), 0.0) for l in grp_lots)

                grp_unrecovered = max(0.0, tot_cost_basis - grp_prior_net)
                grp_cum_floor = grp_prior_net - tot_cost_basis
                avail_for_grp = min(pool_gross_cap, pooled_cap)
                if avail_for_grp + 1e-9 < req_qty:
                    continue

                # Lot-split-invariant marginal slice basis (`single_commitment_lot_split_invariance`
                # + `residual_sale_marginal_floor_and_continuation`):
                # If `Q = q_enc + q_free` where `q_enc` units are already encumbered by prior short combos
                # (with attributed net proceeds `grp_prior_net`) and `q_resid_avail = max(0, avail - q_free)`
                # units of the target ride strictly on that encumbered residual WITHOUT touching `q_free`,
                # then splitting `Q` into `(q_enc, q_free)` assigns unrecovered basis
                # `u_enc = max(0, q_enc * c - grp_prior_net) / q_enc` to `q_from_resid = min(req_qty, q_resid_avail)`
                # and `orig_unit_cost` to `q_from_fresh = req_qty - q_from_resid`!
                if grp_prior_net > 1e-9 and len(legs_tuple) <= 4:
                    q_free_grp = min(
                        pool_gross_cap,
                        compute_pooled_portfolio_cover_capacity(
                            legs_tuple,
                            venue=VenueKind.PMUS,
                            owned_inventory=owned_inventory,
                            committed_obligations=committed_obligations,
                            entailment_graph=entailment_graph,
                        ),
                    )
                    q_enc_grp = max(0.0, pool_gross_cap - q_free_grp)
                    q_resid_avail = max(0.0, avail_for_grp - q_free_grp)
                    if q_enc_grp > 1e-9 and q_resid_avail > 1e-9:
                        u_enc_total = max(0.0, q_enc_grp * orig_unit_cost - grp_prior_net)
                        u_enc_unit = u_enc_total / q_enc_grp
                        q_from_resid = min(req_qty, q_resid_avail)
                        q_from_fresh = max(0.0, req_qty - q_from_resid)
                        marginal_unit_basis = max(
                            0.0,
                            min(
                                orig_unit_cost,
                                (q_from_resid * u_enc_unit + q_from_fresh * orig_unit_cost) / max(1e-9, req_qty),
                            ),
                        )
                    else:
                        marginal_unit_basis = max(
                            0.0,
                            min(orig_unit_cost, grp_unrecovered / max(1e-9, req_qty)),
                        )
                else:
                    marginal_unit_basis = max(
                        0.0,
                        min(orig_unit_cost, grp_unrecovered / max(1e-9, req_qty)),
                    )
                if marginal_unit_basis <= 1e-9 and min_profit_margin_per_contract is None:
                    v_keep_eff = v_keep_hi
                else:
                    v_keep_eff = v_keep_lo
                # Lean `successor_residual_incremental_delivery_pricing` + `retained_parent_payoff_iff_joint_delivery`:
                # When `max_standalone_drawdown_usd > 0`, automatically compute general k-leg
                # `signed_parent_residual_bounds` if no explicit `successor_residual_bounds` was supplied,
                # reserving the exact retained payoff strip `a (P - H)` so concurrent quotes cannot double-spend it!
                pool_strip: tuple[tuple[tuple[str, str], ...], float] | None = None
                pool_bounds: tuple[float, float] | None = successor_residual_bounds
                if (
                    pool_bounds is None
                    and max_standalone_drawdown_usd is not None
                    and float(max_standalone_drawdown_usd) > 0.0
                ):
                    res_val = signed_parent_residual_bounds(
                        grp_lots,
                        constituent_signed,
                        req_qty,
                        books_map,
                        owned_inventory=owned_inventory,
                        committed_obligations=committed_obligations,
                        entailment_graph=entailment_graph,
                    )
                    if res_val is not None and res_val[0] > 1e-9:
                        pool_bounds = (res_val[0], res_val[1])
                        p_lits = _lot_cover_literal_set(grp_lots[0])
                        if p_lits:
                            pool_strip = (tuple(sorted(p_lits)), res_val[2])
                credit = (
                    min(pool_bounds)
                    if (
                        pool_bounds is not None
                        and max_standalone_drawdown_usd is not None
                        and float(max_standalone_drawdown_usd) > 0.0
                        and marginal_unit_basis > 1e-9
                    )
                    else 0.0
                )
                delivery_basis = max(0.0, marginal_unit_basis - credit)
                effective_unit_floor = max(delivery_basis, v_keep_eff)
                pool_ent_chain: tuple[str, ...] = ()
                pool_ent_used = False
                for lit in legs_tuple:
                    if lit in exact_ent_prov_by_lit:
                        pool_ent_chain = exact_ent_prov_by_lit[lit]
                        pool_ent_used = True
                        break
                cand = CoverCandidate(
                    cover_source="preexisting_inventory",
                    cover_legs=legs_tuple,
                    cover_unit_cost_usd=round(effective_unit_floor, 6),
                    available_qty=round(avail_for_grp, 4),
                    is_rule_53n_immediately_quotable=True,
                )
                if best_owned is None or cand.cover_unit_cost_usd < best_owned.cover_unit_cost_usd:
                    best_owned = cand
                    chosen_strip = pool_strip
                    chosen_residual = pool_bounds
                    best_owned_lots = tuple(grp_lots)
                    best_owned_marginal_basis = marginal_unit_basis
                    best_owned_entailment_delta = 0.0
                    best_owned_entailment_chain = pool_ent_chain
                    best_owned_entailment_used = pool_ent_used
                    best_owned_enc = LotPortfolioEncumbrance(
                        lot_qty=round(pool_gross_cap, 6),
                        peak_encumbered_qty=round(max(0.0, pool_gross_cap - avail_for_grp), 6),
                        free_exitable_qty=round(avail_for_grp, 6),
                        unresolved_short_combo_qty=0.0,
                        residual_capacity_for_target=round(avail_for_grp, 6),
                        prior_executed_net_proceeds_usd=round(grp_prior_net, 6),
                        unrecovered_cost_basis_usd=round(grp_unrecovered, 6),
                        cumulative_floor_before_new_sale_usd=round(grp_cum_floor, 6),
                    )

        # Licensed bounded-shortfall (`0 < delta <= max_entailment_shortfall_delta`) entailment cover
        # (Lean `entailment_lifts_to_combo_product`: shortfall `delta` raises required unit floor identically!).
        if (
            entailment_graph is not None
            and len(entailment_graph) > 0
            and max_entailment_shortfall_delta > 1e-12
        ):
            for lot in owned_inventory:
                if lot.venue != VenueKind.PMUS or lot.net_qty == 0:
                    continue
                l_set = _lot_cover_literal_set(lot)
                if l_set is None or len(l_set) != 1:
                    continue
                cov_lit = next(iter(l_set))
                best_match = None
                for t_lit in constituent_signed:
                    m_cand = entailment_graph.best_cover_match(
                        cov_lit,
                        t_lit,
                        max_shortfall_delta=max_entailment_shortfall_delta,
                    )
                    if m_cand is not None and m_cand.total_shortfall_delta > 1e-12:
                        if best_match is None or m_cand.total_shortfall_delta < best_match.total_shortfall_delta:
                            best_match = m_cand
                if best_match is None:
                    continue
                enc_l = compute_lot_encumbrance_and_proceeds(
                    lot,
                    owned_inventory=owned_inventory,
                    committed_obligations=committed_obligations,
                    pmus_fees=pmus_fees,
                    entailment_graph=entailment_graph,
                )
                if enc_l.free_exitable_qty + 1e-9 < req_qty:
                    continue
                orig_unit = float(lot.cost_basis_usd) / max(1e-9, float(abs(lot.net_qty)))
                m_basis = max(0.0, min(orig_unit, enc_l.unrecovered_cost_basis_usd / max(1e-9, req_qty)))
                v_k = v_keep_hi if (m_basis <= 1e-9 and min_profit_margin_per_contract is None) else v_keep_lo
                delta_val = float(best_match.total_shortfall_delta)
                eff_floor = max(m_basis, v_k) + delta_val
                if eff_floor >= 0.999:
                    continue
                cand = CoverCandidate(
                    cover_source="preexisting_inventory",
                    cover_legs=(cov_lit,),
                    cover_unit_cost_usd=round(eff_floor, 6),
                    available_qty=round(enc_l.free_exitable_qty, 4),
                    is_rule_53n_immediately_quotable=True,
                )
                if best_owned is None or cand.cover_unit_cost_usd < best_owned.cover_unit_cost_usd:
                    chosen_strip = None
                    chosen_residual = None
                    best_owned = cand
                    best_owned_lots = (lot,)
                    best_owned_marginal_basis = m_basis
                    best_owned_entailment_delta = delta_val
                    best_owned_entailment_chain = best_match.provenance_chain
                    best_owned_entailment_used = True
                    best_owned_enc = enc_l

    if successor_residual_bounds is None and chosen_residual is not None:
        succ_res_lo, succ_res_hi = chosen_residual
        using_successor_incremental_pricing = bool(
            succ_res_lo > 1e-9
            and max_standalone_drawdown_usd is not None
            and float(max_standalone_drawdown_usd) > 0.0
        )
        successor_residual_bounds = chosen_residual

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

    # Exact horizon-weighted capital shadow-price hurdle from ACTUAL supplied/endogenous `capital_rate`
    # (`rho * hours_to_settlement`!) or explicit `capital_shadow_price_lambda` — ZERO invented heuristics!
    est_unit_bp = max(0.01, 1.0 - active_cover.cover_unit_cost_usd)
    if capital_rate is not None and capital_shadow_price_lambda <= 0.0:
        lam_actual = capital_rate.effective_lambda_for_horizon(hours_to_settlement)
    else:
        lam_actual = max(0.0, float(capital_shadow_price_lambda))
    interval_dominant_quote = bool(
        best_owned is not None
        and best_owned_marginal_basis <= 1e-9
        and min_profit_margin_per_contract is None
        and continuation_range_width > 1e-9
    )
    uncalibrated_zero_basis_residual = False
    margin_hurdle = (
        float(min_profit_margin_per_contract)
        if min_profit_margin_per_contract is not None
        else max(min_quote_tick, lam_actual * est_unit_bp)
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
    # Exact fee-adjusted bid ceiling respecting `max_bid_side_drawdown_usd` (fixes dead `min(min_quote_tick, ...)`!).
    q_frac = Fraction(round(req_qty, 2)).limit_denominator(10_000)
    q_flt = float(q_frac)
    max_unit_cost_budget = float(max_bid_side_drawdown_usd) / max(1e-9, q_flt)
    max_budget_bid_raw = _max_combo_bid_below_frechet_floor(
        max_unit_cost_budget,
        float(pmus_fees.combo_maker_coeff),
    )
    max_budget_bid = max(
        min_quote_tick,
        min(maker_ask_px - min_quote_tick, round(math.floor(max_budget_bid_raw / min_quote_tick) * min_quote_tick, 4)),
    )
    if target_maker_bid_price is not None:
        maker_bid_px = max(
            min_quote_tick,
            min(max_budget_bid, round(math.floor(float(target_maker_bid_price) / min_quote_tick) * min_quote_tick, 4)),
        )
    else:
        # Uncalibrated bid side stays honestly at minimum bounded tick — NEVER represented as a competitive bid!
        maker_bid_px = min_quote_tick

    ask_fee_u = float(pmus_fees.maker_fee(Fraction(maker_ask_px).limit_denominator(10_000), Fraction(1), is_combo=True))
    bid_fee_u = float(pmus_fees.maker_fee(Fraction(maker_bid_px).limit_denominator(10_000), Fraction(1), is_combo=True))

    # Separate TRUE standalone worst-case ask floor (vs actual unrecovered basis + entailment shortfall!)
    # from incremental sequence surplus (crediting evidenced successor residual `V_res_lo`)!
    standalone_unit_basis = (
        best_owned_marginal_basis + best_owned_entailment_delta
        if best_owned is not None
        else active_cover.cover_unit_cost_usd
    )
    standalone_ask_floor_per_unit = maker_ask_px - standalone_unit_basis - ask_fee_u
    standalone_ask_floor_usd = q_flt * standalone_ask_floor_per_unit
    ask_floor_per_unit = maker_ask_px - active_cover.cover_unit_cost_usd - ask_fee_u
    ask_floor_usd = q_flt * ask_floor_per_unit
    incremental_seq_surplus_usd = (
        q_flt * (maker_ask_px - ask_fee_u + succ_res_lo - standalone_unit_basis)
        if using_successor_incremental_pricing and best_owned is not None
        else ask_floor_usd
    )
    is_incremental_below_basis = bool(
        using_successor_incremental_pricing
        and best_owned is not None
        and standalone_ask_floor_per_unit < -1e-9
    )
    # Exact break-even second-customer acceptance probability (`successor_residual_incremental_delivery_pricing`)
    breakeven_c2_accept_prob: float | None = None
    if best_owned is not None and standalone_unit_basis > 1e-9:
        p2_ref = (
            float(expected_second_customer_net_unit)
            if expected_second_customer_net_unit is not None
            else succ_res_hi
        )
        v_fb = max(0.0, float(fallback_residual_unit))
        if p2_ref > v_fb + 1e-9:
            kap1 = lam_actual * max(0.0, 1.0 - maker_ask_px + ask_fee_u)
            num = standalone_unit_basis - (maker_ask_px - ask_fee_u - kap1 + v_fb)
            breakeven_c2_accept_prob = round(max(0.0, min(1.0, num / (p2_ref - v_fb))), 6)
    floor_per_100 = round(100.0 * standalone_ask_floor_per_unit, 4)
    fee_per_100 = round(100.0 * ask_fee_u, 4)
    cumulative_portfolio_floor_usd = (
        round(best_owned_enc.cumulative_floor_before_new_sale_usd + q_flt * (maker_ask_px - ask_fee_u), 6)
        if best_owned_enc is not None
        else round(standalone_ask_floor_usd, 6)
    )

    # Exact settlement worst-case P&L if requester sells combo to us (matches executor post-fill accounting 1-to-1!)
    bid_side_worst_pnl_usd = -q_flt * (maker_bid_px + bid_fee_u)

    # Full two-sided collateral envelope & exact Pillar 8 signed financing transition
    ask_bp_req = q_flt * (1.0 - maker_ask_px + ask_fee_u)
    bid_bp_req = q_flt * (maker_bid_px + bid_fee_u)
    bp_req = max(ask_bp_req, bid_bp_req)
    rfq_financing = compute_rfq_sale_financing(
        quantity=q_flt,
        maker_ask_price=maker_ask_px,
        combo_maker_fee_usd=ask_fee_u * q_flt,
        hours_to_settlement=hours_to_settlement,
        pmus_fees=pmus_fees,
    )

    cover_desc = " * ".join(f"{m}({s})" for m, s in active_cover.cover_legs)
    if best_owned_entailment_used and best_owned_entailment_delta > 1e-12:
        residual_desc = f"[{cover_desc}] - [{rfq.combo_symbol}] >= -{best_owned_entailment_delta:.4f} (entailment)"
    elif best_owned_entailment_used:
        residual_desc = f"[{cover_desc}] - [{rfq.combo_symbol}] >= 0 across Ω_ent (entailment)"
    else:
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
    elif uncalibrated_zero_basis_residual:
        block_reason = "uncalibrated_residual_continuation_value"
        cal_kind = CalibrationKind.UNCALIBRATED_PRIOR
    elif is_incremental_below_basis:
        # The value of a possible second sale is a research input. The first quote carries its own loss.
        cal_kind = CalibrationKind.UNCALIBRATED_PRIOR
        if incremental_seq_surplus_usd <= 1e-6:
            block_reason = "non_positive_incremental_sequence_surplus"
        elif max_standalone_drawdown_usd is None or (-standalone_ask_floor_usd) > float(max_standalone_drawdown_usd) + 1e-6:
            block_reason = (
                f"standalone_drawdown_exceeds_budget:{standalone_ask_floor_usd:.4f}<-{float(max_standalone_drawdown_usd or 0.0):.4f}"
            )
    elif ask_floor_per_unit <= 0.0:
        block_reason = "non_positive_first_sale_floor"
    if block_reason is None and bid_side_worst_pnl_usd < -float(max_bid_side_drawdown_usd) - 1e-6:
        block_reason = f"bid_side_drawdown_exceeds_budget:{bid_side_worst_pnl_usd:.4f}<-{max_bid_side_drawdown_usd:.4f}"

    # Single-Policy Reconstruction over BOTH mandatory sides — ZERO fabricated `(0.5, 0.5)` zero-radius law!
    # True worst-case ask-side settlement floor is `standalone_ask_floor_usd` (strictly honest when below c_A!).
    eval_ask_pnl = standalone_ask_floor_usd if is_incremental_below_basis else ask_floor_usd
    if eval_ask_pnl > bid_side_worst_pnl_usd + 1e-12 and bid_side_worst_pnl_usd < 0.0:
        breakeven_req_buy_prob = round(
            max(0.0, min(1.0, (-bid_side_worst_pnl_usd) / (eval_ask_pnl - bid_side_worst_pnl_usd))),
            6,
        )
    elif bid_side_worst_pnl_usd >= 0.0:
        breakeven_req_buy_prob = 0.0
    else:
        breakeven_req_buy_prob = 1.0

    if cal_kind is CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED and bid_side_worst_pnl_usd < 0:
        cal_kind = CalibrationKind.COVERED_ASK_BOUNDED_BID
    # Accept either side or leave the RFQ unfilled. A successor sale is never owed.
    scen_pnls = (eval_ask_pnl, bid_side_worst_pnl_usd, 0.0)

    policy = FundedPolicy.from_scenario_payoffs(
        policy_id=f"covered_rfq:{rfq.rfq_id}",
        strategy_family="covered_liability_rfq",
        category="cross_category_combo",
        calibration_kind=cal_kind,
        existing_lots=best_owned_lots,
        order_legs=(leg,),
        partial_fill_plan=PartialFillContingency(
            mode="confirm_last_look_only_if_covered",
            max_unhedged_loss_usd=round(
                max(0.0, -bid_side_worst_pnl_usd, -standalone_ask_floor_usd if is_incremental_below_basis else 0.0)
                if best_owned is not None
                else bp_req,
                4,
            ),
            description="Confirm via PUT .../confirm during last-look ONLY if pre-existing cover lot remains intact; bid side bounded by drawdown budget.",
        ),
        scenario_net_pnls_usd=scen_pnls,
        reference_law=None,
        initial_wealth_usd=initial_wealth_usd,
        kl_radius=0.0,
        block_reason=block_reason,
        diagnostics={
            "cover_source": active_cover.cover_source,
            "cover_unit_cost_usd": active_cover.cover_unit_cost_usd,
            "marginal_unrecovered_basis_unit": round(best_owned_marginal_basis, 6),
            "continuation_value_bounds_unit": [round(v_keep_lo, 6), round(v_keep_hi, 6)],
            "continuation_range_width_unit": round(continuation_range_width, 6),
            "interval_dominant_quote": interval_dominant_quote,
            "continuation_point_supplied": continuation_value_unit is not None,
            "capital_shadow_price_lambda": round(lam_actual, 6),
            "prior_executed_net_proceeds_usd": (best_owned_enc.prior_executed_net_proceeds_usd if best_owned_enc is not None else 0.0),
            "unrecovered_cost_basis_usd": (best_owned_enc.unrecovered_cost_basis_usd if best_owned_enc is not None else 0.0),
            "cumulative_portfolio_floor_usd": cumulative_portfolio_floor_usd,
            "maker_bid_price": maker_bid_px,
            "max_budget_bid_price": max_budget_bid,
            "maker_ask_price": maker_ask_px,
            "pmus_api_sellPrice": maker_bid_px,
            "pmus_api_buyPrice": maker_ask_px,
            "ask_side_floor_usd": round(standalone_ask_floor_usd if is_incremental_below_basis else ask_floor_usd, 6),
            "standalone_ask_floor_usd": round(standalone_ask_floor_usd, 6),
            "incremental_sequence_surplus_usd": round(incremental_seq_surplus_usd, 6),
            "successor_incremental_pricing_active": is_incremental_below_basis,
            "retained_payout_strip": chosen_strip if is_incremental_below_basis else None,
            "successor_residual_bounds_unit": [round(succ_res_lo, 6), round(succ_res_hi, 6)] if successor_residual_bounds is not None else None,
            "breakeven_second_customer_acceptance_prob": breakeven_c2_accept_prob,
            "capacity_certified_fractional": round(pooled_cap_cert, 6),
            "capacity_conditioned_upper_bound": round(pooled_cap_hi, 6),
            "capacity_refinement_gap": round(max(0.0, pooled_cap_hi - pooled_cap_cert), 6),
            "bid_side_worst_case_pnl_usd": round(bid_side_worst_pnl_usd, 6),
            "expected_pnl_interval_usd": [
                round(min(eval_ask_pnl, bid_side_worst_pnl_usd), 6),
                round(max(eval_ask_pnl, incremental_seq_surplus_usd, bid_side_worst_pnl_usd), 6),
            ],
            "own_interaction_sample_count": 0,
            "breakeven_requester_buy_prob": breakeven_req_buy_prob,
            "ask_side_bp_usd": round(ask_bp_req, 4),
            "bid_side_bp_usd": round(bid_bp_req, 4),
            "immediate_free_bp_delta_usd": rfq_financing.immediate_free_bp_delta_usd,
            "locked_collateral_delta_usd": rfq_financing.locked_collateral_delta_usd,
            "hours_to_settlement": round(max(0.0, float(hours_to_settlement)), 4),
            "entailment_used": best_owned_entailment_used,
            "entailment_shortfall_delta": round(best_owned_entailment_delta, 6),
            "entailment_provenance_chain": list(best_owned_entailment_chain),
            "first_sale_floor_per_100": floor_per_100,
            "residual": residual_desc,
        },
        quote_exploration=quote_exploration if is_incremental_below_basis else None,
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
    exit_qty: float = 0.0  # Exact unencumbered exitable quantity (`<= free_exitable_qty`)!
    financing: FinancingTransition | None = None
    sequence_value_usd: float = 0.0
    note: str = ""


def evaluate_lot_continuation_actions(
    lot: InventoryLot,
    book: OrderBookLadder | None,
    *,
    fair_prob_estimate: float,
    hours_to_settlement: float,
    fee_schedule: VenueFeeSchedule | None = None,
    matching_covered_rfqs: Sequence[CoveredRFQQuotePlan] = (),
    calibration_kind: CalibrationKind = CalibrationKind.UNCALIBRATED_PRIOR,
    empirical_passive_exit_hours: float | None = None,
    owned_inventory: Sequence[InventoryLot] = (),
    committed_obligations: Sequence[CommittedComboObligation] = (),
    entailment_graph: EntailmentCoverGraph | None = None,
    capital_rate: EndogenousCapitalRate | None = None,
    min_trade_qty: Fraction = Fraction(1, 100),
) -> tuple[LotContinuationOption, ...]:
    """Compare hold, passive exit, immediate cross exit / short buyback, and ALL matching covered RFQs on ONE lot.

    Enforces Lean Pillars 7 & 8:
    - `uncovered_parent_exit_creates_negative_settlement_floor`: disposal strictly capped to `free_exitable_qty`.
    - `gross_rfq_sale_consumes_free_bp`: under PMUS gross collateral, `COVER_CUSTOMER_RFQ` records exact
      NEGATIVE `net_cash_release_usd = -(q*(1-p) + fee)` (never falsely claiming positive immediate cash release!).
    - `short_combo_buyback_releases_collateral`: buying back a short lot/combo releases `q - (q*a + fee)` at `t = 0`.
    - `early_exit_dominates_hold_iff_reinvestment`: ranks every action by exact sequence value incorporating
      endogenous reinvestment gain `+ρ * R_cash * τ_saved - ρ * ΔB_lock * τ`.
    """
    sched = fee_schedule or (PMUS_EMPIRICAL_FEES if lot.venue == VenueKind.PMUS else KALSHI_EMPIRICAL_FEES)
    q = float(abs(lot.net_qty))
    is_long = lot.net_qty > 0
    cost_basis = float(lot.cost_basis_usd)
    p_fair = max(0.0, min(1.0, float(fair_prob_estimate)))
    tau_settle = max(0.0, float(hours_to_settlement))

    eff_rate = capital_rate or EndogenousCapitalRate(
        rho_lo_per_dollar_hour=float(sched.carry_apy) / 8760.0,
        rho_hi_per_dollar_hour=float(sched.carry_apy) / 8760.0,
        rho_clearing_per_dollar_hour=float(sched.carry_apy) / 8760.0,
        venue_carry_floor_by_venue={lot.venue: float(sched.carry_apy) / 8760.0},
        binding_venue_shadow_per_dollar={lot.venue: 0.0},
        source="venue_carry_default",
    )

    enc = compute_lot_encumbrance_and_proceeds(
        lot,
        owned_inventory=owned_inventory,
        committed_obligations=committed_obligations,
        pmus_fees=sched,
        entailment_graph=entailment_graph,
    )
    free_q_frac = _floor_to_step(enc.free_exitable_qty, min_trade_qty)
    free_q = float(free_q_frac)
    free_cost_basis = cost_basis * (free_q / q) if q > 0.0 else 0.0

    options: list[LotContinuationOption] = []

    # 1. HOLD_TO_SETTLEMENT (zero immediate cash delta, zero additional locked BP)
    exp_settle = q * (p_fair if is_long else (1.0 - p_fair))
    hold_fin = FinancingTransition(
        venue=lot.venue,
        action_type="hold",
        immediate_free_bp_delta_usd=0.0,
        locked_collateral_delta_usd=0.0,
        horizon_hours=tau_settle,
        early_cash_released_usd=0.0,
        early_hours_saved=0.0,
        collateral_return_active=sched.collateral_return_enabled,
    )
    hold_base_surplus = (
        (exp_settle - cost_basis)
        if calibration_kind != CalibrationKind.UNCALIBRATED_PRIOR
        else max(-cost_basis, enc.cumulative_floor_before_new_sale_usd)
    )
    hold_iv = evaluate_sequence_action_interval(
        base_surplus_usd=hold_base_surplus,
        financing=(hold_fin,),
        capital_rate=eff_rate,
    )
    hold_note = (
        f"Hold existing lot through terminal settlement (encumbered={enc.peak_encumbered_qty:.4f}, free_exitable={free_q:.4f})."
        if enc.peak_encumbered_qty > 0.0
        else "Hold existing lot through terminal settlement."
    )
    options.append(
        LotContinuationOption(
            action=LotActionKind.HOLD_TO_SETTLEMENT,
            net_cash_release_usd=0.0,
            expected_incremental_pnl_vs_entry_usd=round(exp_settle - cost_basis, 6),
            guaranteed_floor_vs_entry_usd=round(max(-cost_basis, enc.cumulative_floor_before_new_sale_usd), 6),
            estimated_hours_to_cash=tau_settle,
            calibration_kind=calibration_kind,
            exit_qty=0.0,
            financing=hold_fin,
            sequence_value_usd=hold_iv.sequence_value_clearing_usd,
            note=hold_note,
        )
    )

    # 2 & 3. CROSS_EXIT and PASSIVE_EXIT strictly ONLY on genuinely unencumbered `free_q_frac > 0`!
    if book is not None and free_q_frac >= min_trade_qty:
        if is_long:
            if book.bids:
                b_px = book.bids[0].price
                if book.bids[0].quantity >= free_q_frac:
                    fee_u = float(sched.taker_fee_upfront(b_px, free_q_frac))
                    exit_fin = compute_long_exit_financing(
                        venue=lot.venue,
                        quantity=free_q,
                        bid_price=float(b_px),
                        taker_fee_usd=fee_u,
                        hours_to_settlement=tau_settle,
                        collateral_return_active=sched.collateral_return_enabled,
                    )
                    proceeds = exit_fin.immediate_free_bp_delta_usd
                    pnl_exit = proceeds - free_cost_basis
                    exit_iv = evaluate_sequence_action_interval(
                        base_surplus_usd=pnl_exit,
                        financing=(exit_fin,),
                        capital_rate=eff_rate,
                    )
                    options.append(
                        LotContinuationOption(
                            action=LotActionKind.CROSS_EXIT,
                            net_cash_release_usd=round(proceeds, 6),
                            expected_incremental_pnl_vs_entry_usd=round(pnl_exit, 6),
                            guaranteed_floor_vs_entry_usd=round(pnl_exit, 6),
                            estimated_hours_to_cash=0.0,
                            calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                            limit_price=float(b_px),
                            exit_qty=round(free_q, 6),
                            financing=exit_fin,
                            sequence_value_usd=exit_iv.sequence_value_clearing_usd,
                            note=f"Immediate IOC close of unencumbered {free_q:.4f} slice into bid.",
                        )
                    )
            if book.asks:
                a_px = book.asks[0].price
                fee_m = float(sched.maker_fee(a_px, free_q_frac, is_combo=lot.is_combo))
                proceeds = free_q * float(a_px) - fee_m
                est_hrs = (
                    min(tau_settle, float(empirical_passive_exit_hours))
                    if empirical_passive_exit_hours is not None
                    else tau_settle
                )
                pass_fin = FinancingTransition(
                    venue=lot.venue,
                    action_type="passive_long_exit",
                    immediate_free_bp_delta_usd=0.0,
                    locked_collateral_delta_usd=0.0,
                    horizon_hours=est_hrs,
                    early_cash_released_usd=(round(max(0.0, proceeds), 6) if empirical_passive_exit_hours is not None else 0.0),
                    early_hours_saved=max(0.0, tau_settle - est_hrs),
                    collateral_return_active=sched.collateral_return_enabled,
                )
                pass_base = (proceeds - free_cost_basis) if calibration_kind != CalibrationKind.UNCALIBRATED_PRIOR else -free_cost_basis
                pass_iv = evaluate_sequence_action_interval(
                    base_surplus_usd=pass_base,
                    financing=(pass_fin,),
                    capital_rate=eff_rate,
                )
                options.append(
                    LotContinuationOption(
                        action=LotActionKind.PASSIVE_EXIT,
                        net_cash_release_usd=round(proceeds, 6),
                        expected_incremental_pnl_vs_entry_usd=round(proceeds - free_cost_basis, 6),
                        guaranteed_floor_vs_entry_usd=round(-free_cost_basis, 6),
                        estimated_hours_to_cash=est_hrs,
                        calibration_kind=calibration_kind,
                        limit_price=float(a_px),
                        exit_qty=round(free_q, 6),
                        financing=pass_fin,
                        sequence_value_usd=pass_iv.sequence_value_clearing_usd,
                        note=f"Rest 0%-maker post-only exit order on ask for unencumbered {free_q:.4f} slice.",
                    )
                )
        else:
            if book.asks and book.asks[0].quantity >= free_q_frac:
                a_px = book.asks[0].price
                fee_u = float(sched.taker_fee_upfront(a_px, free_q_frac))
                bb_fin = compute_short_buyback_financing(
                    venue=lot.venue,
                    quantity=free_q,
                    ask_price=float(a_px),
                    taker_fee_usd=fee_u,
                    hours_to_settlement=tau_settle,
                    collateral_return_active=sched.collateral_return_enabled,
                )
                cash_rel = bb_fin.immediate_free_bp_delta_usd
                pnl_bb = cash_rel - free_cost_basis
                bb_iv = evaluate_sequence_action_interval(
                    base_surplus_usd=pnl_bb,
                    financing=(bb_fin,),
                    capital_rate=eff_rate,
                )
                options.append(
                    LotContinuationOption(
                        action=LotActionKind.CROSS_EXIT,
                        net_cash_release_usd=round(cash_rel, 6),
                        expected_incremental_pnl_vs_entry_usd=round(pnl_bb, 6),
                        guaranteed_floor_vs_entry_usd=round(pnl_bb, 6),
                        estimated_hours_to_cash=0.0,
                        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                        limit_price=float(a_px),
                        exit_qty=round(free_q, 6),
                        financing=bb_fin,
                        sequence_value_usd=bb_iv.sequence_value_clearing_usd,
                        note=f"Immediate IOC buy-to-cover of short {free_q:.4f} slice (releases ${max(0.0, cash_rel):.2f} collateral).",
                    )
                )
            if book.bids:
                b_px = book.bids[0].price
                fee_m = float(sched.maker_fee(b_px, free_q_frac, is_combo=lot.is_combo))
                cash_rel = free_q - (free_q * float(b_px) + fee_m)
                est_hrs = (
                    min(tau_settle, float(empirical_passive_exit_hours))
                    if empirical_passive_exit_hours is not None
                    else tau_settle
                )
                pass_fin = FinancingTransition(
                    venue=lot.venue,
                    action_type="passive_short_buyback",
                    immediate_free_bp_delta_usd=0.0,
                    locked_collateral_delta_usd=0.0,
                    horizon_hours=est_hrs,
                    early_cash_released_usd=(round(max(0.0, cash_rel), 6) if empirical_passive_exit_hours is not None else 0.0),
                    early_hours_saved=max(0.0, tau_settle - est_hrs),
                    collateral_return_active=sched.collateral_return_enabled,
                )
                pass_base = (cash_rel - free_cost_basis) if calibration_kind != CalibrationKind.UNCALIBRATED_PRIOR else -free_cost_basis
                pass_iv = evaluate_sequence_action_interval(
                    base_surplus_usd=pass_base,
                    financing=(pass_fin,),
                    capital_rate=eff_rate,
                )
                options.append(
                    LotContinuationOption(
                        action=LotActionKind.PASSIVE_EXIT,
                        net_cash_release_usd=round(cash_rel, 6),
                        expected_incremental_pnl_vs_entry_usd=round(cash_rel - free_cost_basis, 6),
                        guaranteed_floor_vs_entry_usd=round(-free_cost_basis, 6),
                        estimated_hours_to_cash=est_hrs,
                        calibration_kind=calibration_kind,
                        limit_price=float(b_px),
                        exit_qty=round(free_q, 6),
                        financing=pass_fin,
                        sequence_value_usd=pass_iv.sequence_value_clearing_usd,
                        note=f"Rest 0%-maker post-only cover on bid for short {free_q:.4f} slice.",
                    )
                )

    # 4. COVER_CUSTOMER_RFQ — evaluate EVERY matching covered RFQ with exact signed financing!
    #    Under PMUS gross collateral (`collateral_return_enabled=False`), selling `-q` combo CONSUMES
    #    `-(q * (1 - p) + fee)` of free BP until settlement (`gross_rfq_sale_consumes_free_bp`!).
    for m_rfq in matching_covered_rfqs:
        if (
            m_rfq.best_preexisting_cover is None
            or m_rfq.first_sale_floor_per_100_usd is None
            or m_rfq.maker_ask_price is None
            or m_rfq.requested_qty_contracts is None
        ):
            continue
        q_use = min(q, m_rfq.requested_qty_contracts)
        floor_usd = q_use * (m_rfq.first_sale_floor_per_100_usd / 100.0)
        fee_u = float(sched.maker_fee(Fraction(m_rfq.maker_ask_price).limit_denominator(10_000), Fraction(1), is_combo=True))
        rfq_fin = compute_rfq_sale_financing(
            quantity=q_use,
            maker_ask_price=m_rfq.maker_ask_price,
            combo_maker_fee_usd=q_use * fee_u,
            hours_to_settlement=tau_settle,
            pmus_fees=sched,
        )
        rfq_iv = evaluate_sequence_action_interval(
            base_surplus_usd=floor_usd,
            financing=(rfq_fin,),
            capital_rate=eff_rate,
        )
        options.append(
            LotContinuationOption(
                action=LotActionKind.COVER_CUSTOMER_RFQ,
                net_cash_release_usd=rfq_fin.immediate_free_bp_delta_usd,
                expected_incremental_pnl_vs_entry_usd=round(floor_usd, 6),
                guaranteed_floor_vs_entry_usd=round(floor_usd, 6),
                estimated_hours_to_cash=tau_settle,
                calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                limit_price=m_rfq.maker_ask_price,
                rfq_id=m_rfq.rfq_id,
                exit_qty=round(q_use, 6),
                financing=rfq_fin,
                sequence_value_usd=rfq_iv.sequence_value_clearing_usd,
                note=(
                    f"Cover RFQ {m_rfq.rfq_id[:10]} with owned lot; "
                    f"immediate_free_bp_delta=${rfq_fin.immediate_free_bp_delta_usd:+.4f}, retain nonnegative residual."
                ),
            )
        )

    options.sort(
        key=lambda o: (
            -o.sequence_value_usd,
            -o.guaranteed_floor_vs_entry_usd,
            -o.expected_incremental_pnl_vs_entry_usd,
            o.estimated_hours_to_cash,
        )
    )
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
