"""Pillar 2 & Pillar 3 Realization: Asynchronous Multi-Leg Execution, Non-Atomic Fill-Coupled
FTAP, Unified Segregated-Collateral Strong Duality, and Canonical 4-Account Treasury Conservation.

Every core primitive and dual certificate in this module is a checkably faithful realization of
the zero-`sorryAx` Lean 4 theorems in:
  - ``lean/SemArb/AsynchronousExecution.lean``
  - ``lean/SemArb/CollateralNetwork.lean``
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from functools import cache, cmp_to_key
from itertools import combinations
from typing import Mapping, Sequence

import numpy as np
from scipy.optimize import linprog

from semarb.core.epistemic import Number, as_fraction

__all__ = [
    "FillInterval",
    "PendingOrder",
    "JointDualOutcomeRisk",
    "joint_mark_to_settlement_pnl",
    "joint_worst_case_pnl",
    "worst_fill_vector",
    "safe_to_unwind_long",
    "ProperSubsetMinResult",
    "exact_proper_subset_min",
    "continuous_partial_fill_corner_min",
    "FragilityLeg",
    "fragility_le",
    "sort_by_fragility_index",
    "dominance_checked_fragility_order",
    "seq_expected_unwind_cost",
    "PrefixUnwindOrder",
    "minimax_prefix_unwind_order",
    "AdaptiveRecourseValue",
    "adaptive_recourse_value",
    "FillCoupledLevel",
    "CollateralFillLevel",
    "FillTiltedDecomposition",
    "fill_tilted_covariance_decomposition",
    "UnifiedExecutionCollateralResult",
    "solve_unified_nonatomic_collateral_lp",
    "TimeExpandedShadowSplit",
    "time_expanded_shadow_decomposition",
    "early_unwind_compression_worthwhile",
    "BridgeDecision",
    "physical_vs_synthetic_bridge_decision",
    "EscrowPhase",
    "EscrowRecord",
    "CanonicalTreasuryLedger",
]


# --------------------------------------------------------------------------- #
# 1. Galois-Monotone Execution Truth & Exact Joint Cash-Inventory Risk (Thm 2.1-2.2)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class FillInterval:
    """Canonical zero-gauge execution state of one pending order: fill lies in `[lo, hi]`."""

    lo: Fraction
    hi: Fraction

    def __init__(self, lo: Number, hi: Number) -> None:
        lo_f = as_fraction(lo)
        hi_f = as_fraction(hi)
        if lo_f < 0:
            raise ValueError(f"FillInterval.lo must be non-negative, got {lo_f}")
        if lo_f > hi_f:
            raise ValueError(f"FillInterval requires lo <= hi, got [{lo_f}, {hi_f}]")
        object.__setattr__(self, "lo", lo_f)
        object.__setattr__(self, "hi", hi_f)

    def refines(self, outer: "FillInterval") -> bool:
        """True iff `[self.lo, self.hi] ⊆ [outer.lo, outer.hi]` (Thm 2.1)."""
        return outer.lo <= self.lo and self.hi <= outer.hi


@dataclass(frozen=True, slots=True)
class PendingOrder:
    """Pending order on `contract_idx` with signed direction (`+1` buy YES, `-1` sell YES),
    limit/execution price `price`, and uncertain fill interval `fills`."""

    contract_idx: int
    sign: Fraction
    price: Fraction
    fills: FillInterval

    def __init__(
        self,
        contract_idx: int,
        sign: Number,
        price: Number,
        fills: FillInterval,
    ) -> None:
        if contract_idx < 0:
            raise ValueError("contract_idx must be non-negative")
        object.__setattr__(self, "contract_idx", int(contract_idx))
        object.__setattr__(self, "sign", as_fraction(sign))
        object.__setattr__(self, "price", as_fraction(price))
        object.__setattr__(self, "fills", fills)


@dataclass(frozen=True, slots=True)
class JointDualOutcomeRisk:
    """Exact per-world worst-case joint cash+inventory mark-to-settlement risk (`jointCashInventory_min_exact`)."""

    worst_pnl: Fraction
    worst_loss: Fraction
    attaining_fills: tuple[Fraction, ...]


def joint_mark_to_settlement_pnl(
    confirmed_qty: Sequence[Number],
    marks: Sequence[Number],
    settlement: Sequence[Number],
    orders: Sequence[PendingOrder],
    realized_fills: Sequence[Number],
) -> Fraction:
    """Exact joint cash+inventory P&L relative to current marks in ONE settlement scenario."""
    if not (len(confirmed_qty) == len(marks) == len(settlement)):
        raise ValueError("confirmed_qty, marks, and settlement must have equal length")
    if len(orders) != len(realized_fills):
        raise ValueError("orders and realized_fills must have equal length")
    y = [as_fraction(v) for v in settlement]
    base = sum(
        (as_fraction(q) * (y_j - as_fraction(m)) for q, m, y_j in zip(confirmed_qty, marks, y)),
        Fraction(0),
    )
    pending = sum(
        (as_fraction(f) * o.sign * (y[o.contract_idx] - o.price) for o, f in zip(orders, realized_fills)),
        Fraction(0),
    )
    return base + pending


def worst_fill_vector(
    settlement: Sequence[Number],
    orders: Sequence[PendingOrder],
) -> tuple[Fraction, ...]:
    """Extreme adversarial fill corner attaining `joint_worst_case_pnl` (`worstFillVector`)."""
    y = [as_fraction(v) for v in settlement]
    out: list[Fraction] = []
    for o in orders:
        coef = o.sign * (y[o.contract_idx] - o.price)
        out.append(o.fills.hi if coef < 0 else o.fills.lo)
    return tuple(out)


def joint_worst_case_pnl(
    confirmed_qty: Sequence[Number],
    marks: Sequence[Number],
    settlement: Sequence[Number],
    orders: Sequence[PendingOrder],
) -> JointDualOutcomeRisk:
    """Exact `O(|I|)` worst-case joint cash+inventory P&L across `∏ [lo_i, hi_i]` (`jointCashInventory_min_exact`)."""
    fills = worst_fill_vector(settlement, orders)
    pnl = joint_mark_to_settlement_pnl(confirmed_qty, marks, settlement, orders, fills)
    return JointDualOutcomeRisk(
        worst_pnl=pnl,
        worst_loss=max(Fraction(0), -pnl),
        attaining_fills=fills,
    )


def safe_to_unwind_long(q_min: Number, q_max: Number) -> Fraction:
    """Exact maximum reducing sell `δ >= 0` preserving nonnegative inventory across `[q_min, q_max]` (`safe_to_unwind_long_iff`)."""
    lo = as_fraction(q_min)
    hi = as_fraction(q_max)
    if lo > hi:
        raise ValueError("q_min must be <= q_max")
    return lo if lo > 0 else Fraction(0)


# --------------------------------------------------------------------------- #
# 2. Exact O(n) Arbitrary-Size Partial-Fill Worst-Case Theorems (Thm 2.3a-2.3b)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class ProperSubsetMinResult:
    """Exact `O(n)` minimum over all `2^n - 2` nonempty proper subsets (`proper_subset_partial_fill_exact`)."""

    min_net_pnl: Fraction
    attaining_indices: tuple[int, ...]


def exact_proper_subset_min(leg_net_pnls: Sequence[Number]) -> ProperSubsetMinResult:
    """Compute exact minimum of `∑_{i ∈ S} r_i` over all `2^n - 2` nonempty proper subsets `S` in `O(n)`.

    Eliminates every exponential `n <= 6` subset-enumeration cutoff (verified in
    `SemArb.proper_subset_partial_fill_exact`).
    """
    n = len(leg_net_pnls)
    if n < 2:
        raise ValueError(f"exact_proper_subset_min requires at least 2 legs, got {n}")
    r = [as_fraction(v) for v in leg_net_pnls]
    neg_idx = [i for i, val in enumerate(r) if val < 0]
    if neg_idx:
        if len(neg_idx) < n:
            return ProperSubsetMinResult(
                min_net_pnl=sum((r[i] for i in neg_idx), Fraction(0)),
                attaining_indices=tuple(neg_idx),
            )
        # All n legs strictly negative -> drop argmax r_i (the least negative leg)
        j_max = max(range(n), key=lambda i: r[i])
        att = tuple(i for i in range(n) if i != j_max)
        return ProperSubsetMinResult(
            min_net_pnl=sum((r[i] for i in att), Fraction(0)),
            attaining_indices=att,
        )
    # All n legs nonnegative -> singleton {argmin r_i}
    j_min = min(range(n), key=lambda i: r[i])
    return ProperSubsetMinResult(min_net_pnl=r[j_min], attaining_indices=(j_min,))


def continuous_partial_fill_corner_min(
    leg_payoffs: Sequence[Number],
    leg_full_costs: Sequence[Number],
) -> tuple[Fraction, tuple[int, ...]]:
    """Exact `O(n)` continuous partial-fill worst case over `[0, 1]^n` for convex book costs `C_i(0)=0`.

    Returns `(min_pnl, binary_corner)` (`continuous_partial_fill_min_at_corners`).
    """
    if len(leg_payoffs) != len(leg_full_costs):
        raise ValueError("leg_payoffs and leg_full_costs must have equal length")
    total = Fraction(0)
    corner: list[int] = []
    for pay, cost in zip(leg_payoffs, leg_full_costs):
        net = as_fraction(pay) - as_fraction(cost)
        if net < 0:
            total += net
            corner.append(1)
        else:
            corner.append(0)
    return total, tuple(corner)


# --------------------------------------------------------------------------- #
# 3. Global n!-Optimal Sequential Execution Fragility Index (Thm 2.4-2.5)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class FragilityLeg:
    """One leg in a sequential execution schedule (`fill_prob ∈ [0, 1]`, `unwind_cost >= 0`)."""

    leg_id: str
    fill_prob: Fraction
    unwind_cost: Fraction

    def __init__(self, leg_id: str, fill_prob: Number, unwind_cost: Number) -> None:
        p = as_fraction(fill_prob)
        u = as_fraction(unwind_cost)
        if p < 0 or p > 1:
            raise ValueError(f"fill_prob must lie in [0, 1], got {p}")
        if u < 0:
            raise ValueError(f"unwind_cost must be non-negative, got {u}")
        object.__setattr__(self, "leg_id", str(leg_id))
        object.__setattr__(self, "fill_prob", p)
        object.__setattr__(self, "unwind_cost", u)


def fragility_le(a: FragilityLeg, b: FragilityLeg) -> bool:
    """Exact division-free Execution Fragility Index preorder: `p_a(1 - p_b)u_a <= p_b(1 - p_a)u_b`."""
    return a.fill_prob * (Fraction(1) - b.fill_prob) * a.unwind_cost <= (
        b.fill_prob * (Fraction(1) - a.fill_prob) * b.unwind_cost
    )


def sort_by_fragility_index(legs: Sequence[FragilityLeg]) -> tuple[FragilityLeg, ...]:
    """Sort legs in global `n!`-optimal sequential execution order (`seqExpectedUnwindCost_global_perm_optimal`).

    Places zero-unwind / zero-prob legs first, interior legs in ascending `(p/(1-p))*u`,
    and certain-fill positive-unwind legs (`p = 1, u > 0`) strictly last. Neutral `(p=1, u=0)`
    legs are partitioned cleanly so the comparator is strictly transitive.
    """
    neutral = [leg for leg in legs if leg.fill_prob == 1 and leg.unwind_cost == 0]
    active = [leg for leg in legs if not (leg.fill_prob == 1 and leg.unwind_cost == 0)]

    def _cmp(a: FragilityLeg, b: FragilityLeg) -> int:
        lhs = a.fill_prob * (Fraction(1) - b.fill_prob) * a.unwind_cost
        rhs = b.fill_prob * (Fraction(1) - a.fill_prob) * b.unwind_cost
        if lhs < rhs:
            return -1
        if lhs > rhs:
            return 1
        return -1 if a.leg_id < b.leg_id else (1 if a.leg_id > b.leg_id else 0)

    ordered = sorted(active, key=cmp_to_key(_cmp)) + neutral
    return tuple(ordered)


def dominance_checked_fragility_order(
    independent_fill_probabilities: Sequence[FillInterval],
    additive_unwind_costs: Sequence[Number],
) -> tuple[int, ...] | None:
    """Use the fragility law when each ordering comparison holds across an independent fill box."""
    bounds = tuple(independent_fill_probabilities)
    costs = tuple(map(as_fraction, additive_unwind_costs))
    if len(bounds) != len(costs) or any(probability.hi > 1 for probability in bounds) or any(cost < 0 for cost in costs):
        raise ValueError("An independent fill box requires a probability interval and unwind cost for each leg")

    def precedes(a: int, b: int) -> bool:
        high, low = bounds[a].hi, bounds[b].lo
        return high * (1 - low) * costs[a] <= low * (1 - high) * costs[b]

    if any(not precedes(a, b) and not precedes(b, a) for a, b in combinations(range(len(bounds)), 2)):
        return None
    # Every pair has a box-wide direction. An interior point selects that direction
    # and the final comparisons guard degenerate ties, including neutral sure fills.
    interior = [FragilityLeg(str(i), (prob.lo + prob.hi) / 2, cost) for i, (prob, cost) in enumerate(zip(bounds, costs))]
    order = tuple(int(leg.leg_id) for leg in sort_by_fragility_index(interior))
    return order if all(precedes(a, b) for a, b in zip(order, order[1:])) else None


@dataclass(frozen=True, slots=True)
class PrefixUnwindOrder:
    leg_indices: tuple[int, ...]
    worst_incomplete_loss_usd: Fraction


def minimax_prefix_unwind_order(
    full_leg_losses_by_world: Sequence[Sequence[Number]],
    partial_leg_losses_by_world: Sequence[Sequence[Number]],
) -> PrefixUnwindOrder:
    """Solve vacuous fill ambiguity exactly for a first-miss contingency.

    A world row holds together every full-leg exposure and the maximum loss on a
    partial fill of the next leg in that same world. Each world and first-miss
    path can carry unit mass. Successful completion is valued by the portfolio.
    """
    full = tuple(tuple(map(as_fraction, row)) for row in full_leg_losses_by_world)
    partial = tuple(tuple(map(as_fraction, row)) for row in partial_leg_losses_by_world)
    if not full or len(full) != len(partial):
        raise ValueError("Full and partial losses must describe the same nonempty set of worlds")
    n = len(full[0])
    if any(len(row) != n for row in (*full, *partial)) or any(x < 0 for row in partial for x in row):
        raise ValueError("Each world needs one full loss and one no-fill-inclusive partial loss per leg")
    if n == 0:
        return PrefixUnwindOrder((), Fraction(0))
    totals = tuple(sum(row) for row in full)
    terminal_miss = tuple(max(t - f[i] + p[i] for t, f, p in zip(totals, full, partial)) for i in range(n))
    if all(0 <= p <= f for a, b in zip(full, partial) for f, p in zip(a, b)):
        # Each earlier failure costs at most the completed prefix before the last leg.
        last = min(range(n), key=lambda i: (terminal_miss[i], -i))
        return PrefixUnwindOrder(tuple(i for i in range(n) if i != last) + (last,), terminal_miss[last])

    done = (1 << n) - 1
    zero = Fraction(0)

    @cache
    def payoff(prefix: int) -> tuple[Fraction, ...]:
        if prefix == 0:
            return (zero,) * len(full)
        last_bit = prefix & -prefix
        index = last_bit.bit_length() - 1
        return tuple(total + row[index] for total, row in zip(payoff(prefix ^ last_bit), full))

    @cache
    def optimum(prefix: int) -> tuple[Fraction, int]:
        if prefix == done:
            return zero, -1
        paid = payoff(prefix)
        remaining = [i for i in range(n) if not (prefix & (1 << i))]
        if len(remaining) == 1:
            i = remaining[0]
            return max(zero, terminal_miss[i]), i
        last_first, last_second = sorted(remaining, key=terminal_miss.__getitem__)[:2]
        bounds = []
        for i in remaining:
            first_miss = max(total + row[i] for total, row in zip(paid, partial))
            terminal_bound = terminal_miss[last_second if i == last_first else last_first]
            bounds.append((max(zero, first_miss, terminal_bound), i))
        value = None
        first = -1
        for optimistic, i in sorted(bounds):
            if value is not None and optimistic >= value:
                break
            candidate = max(optimistic, optimum(prefix | (1 << i))[0])
            if value is None or candidate < value:
                value, first = candidate, i
        assert value is not None
        return value, first

    order = []
    prefix = 0
    while prefix != done:
        _, i = optimum(prefix)
        order.append(i)
        prefix |= 1 << i
    return PrefixUnwindOrder(tuple(order), optimum(0)[0])


def seq_expected_unwind_cost(legs: Sequence[FragilityLeg]) -> Fraction:
    """Exact expected cumulative unwind cost when aborting immediately upon first missed leg."""
    prob_so_far = Fraction(1)
    unwind_so_far = Fraction(0)
    total = Fraction(0)
    for leg in legs:
        total += prob_so_far * (Fraction(1) - leg.fill_prob) * unwind_so_far
        prob_so_far *= leg.fill_prob
        unwind_so_far += leg.unwind_cost
    return total


@dataclass(frozen=True, slots=True)
class AdaptiveRecourseValue:
    """Exact post-Leg-1 adaptive recourse decomposition (`adaptive_recourse_option_identity`)."""

    optimal_pnl: Fraction
    complete_leg2_pnl: Fraction
    hold_exit_pnl: Fraction
    spread_call_option_value: Fraction
    choose_complete: bool


def adaptive_recourse_value(
    leg1_cost: Number,
    post_fill_leg2_ask: Number,
    post_fill_leg1_fair: Number,
) -> AdaptiveRecourseValue:
    """Exact post-Leg-1 recourse `max(1 - c1 - a2', p1' - c1) = (p1' - c1) + max(0, 1 - p1' - a2')`."""
    c1 = as_fraction(leg1_cost)
    a2 = as_fraction(post_fill_leg2_ask)
    p1 = as_fraction(post_fill_leg1_fair)
    comp = Fraction(1) - c1 - a2
    hold = p1 - c1
    opt_val = max(Fraction(0), Fraction(1) - p1 - a2)
    return AdaptiveRecourseValue(
        optimal_pnl=max(comp, hold),
        complete_leg2_pnl=comp,
        hold_exit_pnl=hold,
        spread_call_option_value=opt_val,
        choose_complete=comp >= hold,
    )


# --------------------------------------------------------------------------- #
# 4. Non-Atomic Fill-Coupled FTAP & Unified Pillar 2+3 Strong Duality
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class FillCoupledLevel:
    """Executable order-book level with scenario-coupled fill fraction `phi[s]`, depth, sign,
    limit price, and contract payout `payoff[s]` over finite scenario space `S`."""

    level_id: str
    phi: tuple[Fraction, ...]
    depth: Fraction
    sign: Fraction
    price: Fraction
    payoff: tuple[Fraction, ...]

    def __init__(
        self,
        level_id: str,
        phi: Sequence[Number],
        depth: Number,
        sign: Number,
        price: Number,
        payoff: Sequence[Number],
    ) -> None:
        phi_t = tuple(as_fraction(x) for x in phi)
        pay_t = tuple(as_fraction(x) for x in payoff)
        if len(phi_t) != len(pay_t) or not phi_t:
            raise ValueError("phi and payoff must be non-empty and equal length")
        object.__setattr__(self, "level_id", str(level_id))
        object.__setattr__(self, "phi", phi_t)
        object.__setattr__(self, "depth", as_fraction(depth))
        object.__setattr__(self, "sign", as_fraction(sign))
        object.__setattr__(self, "price", as_fraction(price))
        object.__setattr__(self, "payoff", pay_t)

    def net_profit_vector(self) -> tuple[Fraction, ...]:
        """Scenario-wise realized profit at full submission `u = 1`."""
        return tuple(
            ph * self.depth * self.sign * (y - self.price)
            for ph, y in zip(self.phi, self.payoff)
        )


@dataclass(frozen=True, slots=True)
class CollateralFillLevel:
    """Fill-coupled level carrying an arbitrary signed collateral lockup vector across venue-time nodes `V`
    (positive for locking opens, negative for collateral-releasing unwinds/settlements/bridges)."""

    level: FillCoupledLevel
    lockup: tuple[Fraction, ...]

    def __init__(self, level: FillCoupledLevel, lockup: Sequence[Number]) -> None:
        object.__setattr__(self, "level", level)
        object.__setattr__(self, "lockup", tuple(as_fraction(x) for x in lockup))


@dataclass(frozen=True, slots=True)
class FillTiltedDecomposition:
    """Exact decomposition `E[phi * sign * (Y - price)] = sign * (E[phi]*(E[Y]-price) + Cov(phi, Y))`."""

    expected_unit_profit: Fraction
    expected_fill: Fraction
    expected_payoff: Fraction
    static_edge_component: Fraction
    fill_tilt_covariance_component: Fraction
    fill_tilted_fair_value: Fraction | None


def fill_tilted_covariance_decomposition(
    prob: Sequence[Number],
    level: FillCoupledLevel,
) -> FillTiltedDecomposition:
    """Exact covariance identity (`fill_tilted_covariance_decomposition`)."""
    p = [as_fraction(x) for x in prob]
    if len(p) != len(level.phi):
        raise ValueError("prob length must match scenario count")
    if sum(p, Fraction(0)) != Fraction(1):
        raise ValueError(f"prob must sum to 1, got {sum(p, Fraction(0))}")
    e_phi = sum((ps * ph for ps, ph in zip(p, level.phi)), Fraction(0))
    e_y = sum((ps * y for ps, y in zip(p, level.payoff)), Fraction(0))
    cov = sum(
        (ps * (ph - e_phi) * (y - e_y) for ps, ph, y in zip(p, level.phi, level.payoff)),
        Fraction(0),
    )
    static_comp = level.sign * e_phi * (e_y - level.price)
    cov_comp = level.sign * cov
    e_phi_y = sum((ps * ph * y for ps, ph, y in zip(p, level.phi, level.payoff)), Fraction(0))
    ft_fair = (e_phi_y / e_phi) if e_phi > 0 else None
    return FillTiltedDecomposition(
        expected_unit_profit=static_comp + cov_comp,
        expected_fill=e_phi,
        expected_payoff=e_y,
        static_edge_component=static_comp,
        fill_tilt_covariance_component=cov_comp,
        fill_tilted_fair_value=ft_fair,
    )


@dataclass(frozen=True, slots=True)
class UnifiedExecutionCollateralResult:
    """Primal-dual solution to `unified_nonAtomic_collateral_strong_duality` over convex hull of `laws`."""

    primal_value: float
    dual_value: float
    duality_gap: float
    submissions: tuple[float, ...]
    law_weights: tuple[float, ...]
    worst_case_law: tuple[float, ...]
    venue_shadow_prices: tuple[float, ...]
    level_reduced_profits: tuple[float, ...]
    venue_lockups: tuple[float, ...]


def solve_unified_nonatomic_collateral_lp(
    levels: Sequence[CollateralFillLevel],
    laws: Sequence[Sequence[Number]],
    budgets: Sequence[Number],
) -> UnifiedExecutionCollateralResult:
    """Solve `max_{u ∈ [0,1]^L, M u <= B} min_{P ∈ conv(laws)} ∑_l u_l E_P[netProfit_l]`
    and independently certify the dual upper bound from `unified_nonAtomic_collateral_strong_duality`:
      `∑_w λ_w B_w + ∑_l max(0, E_{P*}[netProfit_l] - ∑_w λ_w m_{l,w})`.
    """
    n_l = len(levels)
    n_p = len(laws)
    n_v = len(budgets)
    if n_p == 0:
        raise ValueError("laws must be non-empty")
    if any(len(lv.lockup) != n_v for lv in levels):
        raise ValueError("every CollateralFillLevel.lockup must match len(budgets)")

    n_s = len(laws[0])
    P_mat = np.array([[float(as_fraction(x)) for x in law] for law in laws], dtype=float)
    B_vec = np.array([float(as_fraction(b)) for b in budgets], dtype=float)

    # Profit matrix Pi[p, l] = E_{P_p}[netProfit_l]
    net_mat = np.array(
        [[float(x) for x in lv.level.net_profit_vector()] for lv in levels],
        dtype=float,
    ) if n_l > 0 else np.zeros((0, n_s), dtype=float)
    Pi = P_mat @ net_mat.T  # shape (n_p, n_l)
    M_mat = np.array(
        [[float(x) for x in lv.lockup] for lv in levels],
        dtype=float,
    ).T if n_l > 0 else np.zeros((n_v, 0), dtype=float)  # shape (n_v, n_l)

    # Primal LP variables: x = [u_0, ..., u_{L-1}, v]
    # Maximize v  <=>  Minimize -v
    # s.t.  v - ∑_l Pi[p, l] u_l <= 0   (for all p)
    #       ∑_l M[w, l] u_l      <= B_w (for all w)
    #       0 <= u_l <= 1, v free
    c_obj = np.zeros(n_l + 1, dtype=float)
    c_obj[n_l] = -1.0

    A_ub = np.zeros((n_p + n_v, n_l + 1), dtype=float)
    b_ub = np.zeros(n_p + n_v, dtype=float)
    A_ub[:n_p, :n_l] = -Pi
    A_ub[:n_p, n_l] = 1.0
    b_ub[:n_p] = 0.0
    if n_v > 0:
        A_ub[n_p:, :n_l] = M_mat
        b_ub[n_p:] = B_vec

    bounds = [(0.0, 1.0)] * n_l + [(None, None)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"Unified execution-collateral LP failed: {res.message}")

    u_star = np.clip(res.x[:n_l], 0.0, 1.0)
    primal_v = float(np.min(Pi @ u_star)) if n_l > 0 else 0.0

    # Extract dual multipliers (note scipy highs convention: marginals <= 0 for <= constraints on min problem)
    marg = -np.asarray(res.ineqlin.marginals, dtype=float)
    alpha = np.maximum(0.0, marg[:n_p])
    s_alpha = float(alpha.sum())
    if s_alpha > 0:
        alpha = alpha / s_alpha
    else:
        alpha = np.full(n_p, 1.0 / n_p)
    lam = np.maximum(0.0, marg[n_p:]) if n_v > 0 else np.zeros(0, dtype=float)

    p_star = alpha @ P_mat  # convex combination in conv(laws)
    e_prof = p_star @ net_mat.T if n_l > 0 else np.zeros(0, dtype=float)
    shadow_cost = (lam @ M_mat) if (n_v > 0 and n_l > 0) else np.zeros(n_l, dtype=float)
    reduced = e_prof - shadow_cost
    dual_v = float(np.dot(lam, B_vec) + np.sum(np.maximum(0.0, reduced)))
    lockups = (M_mat @ u_star) if (n_v > 0 and n_l > 0) else np.zeros(n_v, dtype=float)

    return UnifiedExecutionCollateralResult(
        primal_value=primal_v,
        dual_value=dual_v,
        duality_gap=max(0.0, dual_v - primal_v),
        submissions=tuple(float(x) for x in u_star),
        law_weights=tuple(float(x) for x in alpha),
        worst_case_law=tuple(float(x) for x in p_star),
        venue_shadow_prices=tuple(float(x) for x in lam),
        level_reduced_profits=tuple(float(x) for x in reduced),
        venue_lockups=tuple(float(x) for x in lockups),
    )


# --------------------------------------------------------------------------- #
# 5. Pillar 3 Time-Expanded Teleportation, Early-Unwind, Bridges & 4-Account Treasury
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class TimeExpandedShadowSplit:
    """Exact decomposition (`time_expanded_shadow_identity`)."""

    total_shadow_value: Fraction
    static_spread: Fraction
    synthetic_migration_value: Fraction
    lockup_carry_cost: Fraction


def time_expanded_shadow_decomposition(
    p_win_k: Number,
    c_k: Number,
    c_p: Number,
    lam_k0: Number,
    lam_kt: Number,
    lam_p0: Number,
    lam_pt: Number,
) -> TimeExpandedShadowSplit:
    """Exact identity: `total = static_spread + synthetic_migration_value - lockup_carry_cost`."""
    p = as_fraction(p_win_k)
    ck = as_fraction(c_k)
    cp = as_fraction(c_p)
    lk0, lkt = as_fraction(lam_k0), as_fraction(lam_kt)
    lp0, lpt = as_fraction(lam_p0), as_fraction(lam_pt)
    static_sp = Fraction(1) - ck - cp
    mig = lkt * (p - ck) + lpt * ((Fraction(1) - p) - cp)
    carry = (lk0 - lkt) * ck + (lp0 - lpt) * cp
    return TimeExpandedShadowSplit(
        total_shadow_value=static_sp + mig - carry,
        static_spread=static_sp,
        synthetic_migration_value=mig,
        lockup_carry_cost=carry,
    )


def early_unwind_compression_worthwhile(
    exit_bid: Number,
    lam_now: Number,
    lam_expiry: Number,
) -> tuple[bool, Fraction, Fraction]:
    """Exact early-unwind law (`early_unwind_compression_iff`):
    unwinding guaranteed `$1` expiry at `b` beats holding iff `1 - b < (λ_0 - λ_T)/(1 + λ_0)`.
    Returns `(worthwhile, haircut, threshold)`.
    """
    b = as_fraction(exit_bid)
    l0 = as_fraction(lam_now)
    lt = as_fraction(lam_expiry)
    if Fraction(1) + l0 <= 0:
        raise ValueError("1 + lam_now must be strictly positive")
    haircut = Fraction(1) - b
    threshold = (l0 - lt) / (Fraction(1) + l0)
    return (haircut < threshold, haircut, threshold)


@dataclass(frozen=True, slots=True)
class BridgeDecision:
    """Exact physical vs. zero-latency synthetic bridge comparison (`physical_bridge_shadow_profitable_iff`)."""

    physical_shadow_value: Fraction
    synthetic_shadow_value: Fraction
    physical_profitable: bool
    synthetic_dominates_physical: bool


def physical_vs_synthetic_bridge_decision(
    pi_src: Number,
    pi_dst_now: Number,
    pi_dst_lat: Number,
    amount: Number,
    prop_fee: Number,
    fixed_fee: Number,
    synthetic_spread_cost: Number,
) -> BridgeDecision:
    """Compare physical transfer (with latency potential `pi_dst_lat`) vs. zero-latency synthetic swap."""
    ps = as_fraction(pi_src)
    pd_now = as_fraction(pi_dst_now)
    pd_lat = as_fraction(pi_dst_lat)
    x = as_fraction(amount)
    k = as_fraction(prop_fee)
    f = as_fraction(fixed_fee)
    s = as_fraction(synthetic_spread_cost)
    phys = pd_lat * (Fraction(1) - k) * x - ps * (x + f)
    synth = (pd_now - ps) * x - ps * s * x
    return BridgeDecision(
        physical_shadow_value=phys,
        synthetic_shadow_value=synth,
        physical_profitable=phys > 0,
        synthetic_dominates_physical=synth > phys,
    )


class EscrowPhase(Enum):
    IN_TRANSIT = "in_transit"
    SETTLED = "settled"
    REFUNDED = "refunded"


@dataclass(frozen=True, slots=True)
class EscrowRecord:
    key: str
    src: str
    dst: str
    amount: Fraction
    fee: Fraction
    phase: EscrowPhase


@dataclass
class CanonicalTreasuryLedger:
    """Orthogonal 4-account multi-venue treasury ledger (`treasury_initiate_conservation`,
    `treasury_initiate_idempotent`, `provenance_gated_martingale_drain_impossible`).

    Cleanly decoupled from side-session `semarb/live/treasury_rail.py`.
    """

    cash: dict[str, Fraction]
    inv_equity: Fraction = Fraction(0)
    equity_floor: Fraction = Fraction(0)
    escrow: dict[str, EscrowRecord] = field(default_factory=dict)
    mig_avail: dict[tuple[str, str], Fraction] = field(default_factory=dict)
    total_refilled_to: dict[str, Fraction] = field(default_factory=dict)

    def locked_escrow_total(self) -> Fraction:
        return sum(
            (rec.amount for rec in self.escrow.values() if rec.phase is EscrowPhase.IN_TRANSIT),
            Fraction(0),
        )

    def total_credal_equity(self) -> Fraction:
        return sum(self.cash.values(), Fraction(0)) + self.locked_escrow_total() + self.inv_equity

    def credit_matched_migration(self, src: str, dst: str, amount: Number) -> None:
        """Increment `mig_avail[(src, dst)]` strictly from a verified settled cross-venue bundle."""
        amt = as_fraction(amount)
        if amt < 0:
            raise ValueError("matched migration amount must be non-negative")
        self.mig_avail[(src, dst)] = self.mig_avail.get((src, dst), Fraction(0)) + amt

    def initiate_transfer(
        self,
        key: str,
        src: str,
        dst: str,
        amount: Number,
        fee: Number = Fraction(0),
    ) -> bool:
        """Crash-safe idempotent provenance-gated transfer initiation.

        Returns False (no-op) if `key` already exists; raises `ValueError` if provenance or
        equity-floor guard rejects the transfer. Destination settled cash is NEVER credited here.
        """
        if key in self.escrow:
            return False  # Strict crash-safe idempotency (`treasury_initiate_idempotent`)
        if src == dst:
            raise ValueError("src and dst must be distinct venues")
        amt = as_fraction(amount)
        f = as_fraction(fee)
        if amt < 0 or f < 0:
            raise ValueError("amount and fee must be non-negative")
        avail = self.mig_avail.get((src, dst), Fraction(0))
        if amt > avail:
            raise ValueError(
                f"provenance guard rejected transfer {amt} > matched mig_avail[{src}->{dst}]={avail}"
            )
        if self.total_credal_equity() - f < self.equity_floor:
            raise ValueError("equity floor guard rejected transfer")
        if self.cash.get(src, Fraction(0)) < amt + f:
            raise ValueError(f"insufficient settled cash on {src}")

        self.cash[src] = self.cash.get(src, Fraction(0)) - (amt + f)
        self.escrow[key] = EscrowRecord(key, src, dst, amt, f, EscrowPhase.IN_TRANSIT)
        self.mig_avail[(src, dst)] = avail - amt
        self.total_refilled_to[dst] = self.total_refilled_to.get(dst, Fraction(0)) + amt
        return True

    def settle_transfer(self, key: str) -> bool:
        """Settle exact escrowed principal into `dst` (never a balance-delta sweep)."""
        rec = self.escrow.get(key)
        if rec is None or rec.phase is not EscrowPhase.IN_TRANSIT:
            return False
        self.cash[rec.dst] = self.cash.get(rec.dst, Fraction(0)) + rec.amount
        self.escrow[key] = EscrowRecord(
            rec.key, rec.src, rec.dst, rec.amount, rec.fee, EscrowPhase.SETTLED
        )
        return True

    def refund_transfer(self, key: str) -> bool:
        """Refund exact escrowed principal back to `src` (`treasury_refund_conservation`)."""
        rec = self.escrow.get(key)
        if rec is None or rec.phase is not EscrowPhase.IN_TRANSIT:
            return False
        self.cash[rec.src] = self.cash.get(rec.src, Fraction(0)) + rec.amount
        self.escrow[key] = EscrowRecord(
            rec.key, rec.src, rec.dst, rec.amount, rec.fee, EscrowPhase.REFUNDED
        )
        return True
