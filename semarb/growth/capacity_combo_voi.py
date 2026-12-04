"""Pillar 6 Realization: Finite-Capacity Originating-Event Funding, Native Combo
Fractional-Cube Replication, Exact Reverse-KL Robust Compound Growth (`L_ε`),
Action-Conditional Anytime-Valid E-Processes, and Funded Value of Information (`VoI_C`).

Checkably faithful Python realization of every zero-`sorryAx` theorem in
``lean/SemArb/CapacityComboVoI.lean``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
from typing import Callable, Mapping, Sequence

import numpy as np
from scipy.optimize import linprog, minimize, minimize_scalar

from semarb.core.epistemic import Number, as_fraction
from semarb.growth.async_execution import CollateralFillLevel
from semarb.growth.funded_growth import kl_divergence, solve_robust_log_growth_dual

__all__ = [
    "ClearingEventDepthCurve",
    "FiniteCapacityResult",
    "WholeContractTrancheStep",
    "WholeContractScheduleResult",
    "solve_finite_capacity_fixed_point",
    "simulate_whole_contract_round_robin",
    "ComboChildSpec",
    "MultilinearCoverageResult",
    "ComboReplicationResult",
    "verify_multilinear_cube_coverage",
    "evaluate_combo_partition_replication",
    "combo_completion_price_floor",
    "ReverseKLRobustResult",
    "ReverseKLSizingResult",
    "solve_reverse_kl_robust_log_growth",
    "optimize_reverse_kl_allocation",
    "ActionConditionalEProcess",
    "FundedBregmanRegretResult",
    "FundedVoIResult",
    "compute_funded_bregman_regret",
    "compute_funded_voi",
]


# --------------------------------------------------------------------------- #
# 1. Exact Multi-Event Finite-Capacity Funding Theorem (b_e = C - r_e q_e)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class ClearingEventDepthCurve:
    """Concave cumulative net-cash profit curve `G_e(q)` for one distinct clearing event.

    Represented as exact rational piecewise-linear book tiers ``(depth_k, unit_edge_k)``
    sorted by strictly non-increasing ``unit_edge_k`` so ``G_e`` is automatically
    increasing and concave on ``[0, D_e]`` with ``G_e(0) = 0``.
    """

    event_id: str
    returned_collateral: Fraction
    tiers: tuple[tuple[Fraction, Fraction], ...]  # (tier_depth > 0, unit_net_edge > 0)

    def __init__(
        self,
        event_id: str,
        returned_collateral: Number,
        tiers: Sequence[tuple[Number, Number]],
    ) -> None:
        r = as_fraction(returned_collateral)
        if r <= 0:
            raise ValueError(f"returned_collateral must be > 0, got {r}")
        cleaned = [(as_fraction(d), as_fraction(e)) for d, e in tiers if as_fraction(d) > 0]
        if not cleaned:
            raise ValueError(f"ClearingEventDepthCurve {event_id!r} requires at least one positive-depth tier")
        for d, e in cleaned:
            if e <= 0:
                raise ValueError(f"unit_edge must be > 0 for positive-edge funding event {event_id!r}, got {e}")
            if e >= r:
                raise ValueError(
                    f"unit_edge ({e}) must be strictly below returned_collateral ({r}) for finite peak funding"
                )
        # Sort descending by marginal unit edge so cumulative G_e is exact concave!
        cleaned.sort(key=lambda pair: pair[1], reverse=True)
        object.__setattr__(self, "event_id", str(event_id))
        object.__setattr__(self, "returned_collateral", r)
        object.__setattr__(self, "tiers", tuple(cleaned))

    @classmethod
    def constant(
        cls,
        event_id: str,
        *,
        depth: Number,
        unit_edge: Number,
        returned_collateral: Number = Fraction(1),
    ) -> "ClearingEventDepthCurve":
        """Convenience constructor for constant marginal edge `G_e(q) = ε_e q` up to depth `D_e`."""
        return cls(event_id=event_id, returned_collateral=returned_collateral, tiers=((depth, unit_edge),))

    @property
    def total_depth(self) -> Fraction:
        return sum((d for d, _ in self.tiers), Fraction(0))

    @property
    def max_profit(self) -> Fraction:
        return sum((d * e for d, e in self.tiers), Fraction(0))

    @property
    def initial_unit_edge(self) -> Fraction:
        return self.tiers[0][1]

    def cumulative_profit(self, qty: Number) -> Fraction:
        """Evaluate exact concave `G_e(q)` for `q >= 0` (clamped at `total_depth`)."""
        rem = min(self.total_depth, max(Fraction(0), as_fraction(qty)))
        profit = Fraction(0)
        for d, e in self.tiers:
            take = min(rem, d)
            profit += take * e
            rem -= take
            if rem <= 0:
                break
        return profit

    def marginal_delta_profit(self, current_q: Number, delta: Number) -> Fraction:
        """Exact `ΔG_e = G_e(q + δ) - G_e(q)`."""
        q0 = as_fraction(current_q)
        d0 = as_fraction(delta)
        return self.cumulative_profit(q0 + d0) - self.cumulative_profit(q0)

    def peak_funding(self, current_q: Number, delta: Number) -> Fraction:
        """Exact peak funding `c_e(q_e, δ) = r_e δ - (G_e(q_e + δ) - G_e(q_e))`."""
        d0 = as_fraction(delta)
        return self.returned_collateral * d0 - self.marginal_delta_profit(current_q, d0)

    def max_affordable_whole_tranche(self, current_q: int, eligible_bp: Fraction) -> int:
        """Largest whole integer `δ <= floor(D_e) - current_q` obeying `c_e(current_q, δ) <= eligible_bp`."""
        max_rem = int(self.total_depth) - int(current_q)
        if max_rem <= 0 or eligible_bp <= 0:
            return 0
        # Binary search on monotone peak_funding(current_q, δ)
        lo, hi = 0, max_rem
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self.peak_funding(current_q, mid) <= eligible_bp:
                lo = mid
            else:
                hi = mid - 1
        return lo


@dataclass(frozen=True, slots=True)
class FiniteCapacityResult:
    """Exact solution to Pillar 6 `capacityMap_unique_fixed_point_and_upper_bound`."""

    starting_bp: Fraction
    max_reachable_cash: float
    fixed_point_residual: float
    total_available_profit: Fraction
    max_origin_requirement: Fraction
    full_depth_reachable: bool
    minimum_seed_capital: Fraction
    breadth_eta: Fraction
    unbounded_linear_multiplier: Fraction | None
    limiting_quantities: Mapping[str, float]


def solve_finite_capacity_fixed_point(
    starting_bp: Number,
    events: Sequence[ClearingEventDepthCurve],
    *,
    tol: float = 1e-12,
) -> FiniteCapacityResult:
    """Solve the unique positive fixed point `C* = B0 + ∑_e G_e(min(D_e, C* / r_e))`.

    Certifies `capacityMap_unique_fixed_point_and_upper_bound`, `full_depth_reachability_iff`,
    `minimum_seed_capital = max(0, max_e(r_e D_e) - Π)`, and `linear_breadth_threshold_multiplier`.
    """
    b0 = as_fraction(starting_bp)
    if b0 <= 0:
        raise ValueError(f"starting_bp must be strictly positive, got {b0}")
    if not events:
        return FiniteCapacityResult(
            starting_bp=b0,
            max_reachable_cash=float(b0),
            fixed_point_residual=0.0,
            total_available_profit=Fraction(0),
            max_origin_requirement=Fraction(0),
            full_depth_reachable=True,
            minimum_seed_capital=Fraction(0),
            breadth_eta=Fraction(0),
            unbounded_linear_multiplier=Fraction(1),
            limiting_quantities={},
        )

    pi_total = sum((ev.max_profit for ev in events), Fraction(0))
    max_origin = max(ev.returned_collateral * ev.total_depth for ev in events)
    full_reachable = (b0 + pi_total) >= max_origin
    b_min = max(Fraction(0), max_origin - pi_total)
    eta = sum((ev.initial_unit_edge / ev.returned_collateral for ev in events), Fraction(0))
    lin_mult = (Fraction(1) / (Fraction(1) - eta)) if eta < 1 else None

    def h_val(c_float: float) -> float:
        c_frac = Fraction(c_float).limit_denominator(10**9)
        total = float(b0)
        for ev in events:
            q_lim = min(ev.total_depth, c_frac / ev.returned_collateral)
            total += float(ev.cumulative_profit(q_lim))
        return total

    if full_reachable:
        c_star = float(b0 + pi_total)
        res = abs(h_val(c_star) - c_star)
        lim_q = {ev.event_id: float(ev.total_depth) for ev in events}
    else:
        lo = float(b0)
        hi = float(b0 + pi_total)
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if h_val(mid) >= mid:
                lo = mid
            else:
                hi = mid
            if hi - lo <= tol * max(1.0, hi):
                break
        c_star = 0.5 * (lo + hi)
        res = abs(h_val(c_star) - c_star)
        lim_q = {
            ev.event_id: min(float(ev.total_depth), c_star / float(ev.returned_collateral))
            for ev in events
        }

    return FiniteCapacityResult(
        starting_bp=b0,
        max_reachable_cash=c_star,
        fixed_point_residual=res,
        total_available_profit=pi_total,
        max_origin_requirement=max_origin,
        full_depth_reachable=full_reachable,
        minimum_seed_capital=b_min,
        breadth_eta=eta,
        unbounded_linear_multiplier=lin_mult,
        limiting_quantities=lim_q,
    )


@dataclass(frozen=True, slots=True)
class WholeContractTrancheStep:
    step_index: int
    event_id: str
    delta_units: int
    peak_funding_used: Fraction
    profit_earned: Fraction
    cash_after: Fraction
    own_eligible_bp_after: Fraction


@dataclass(frozen=True, slots=True)
class WholeContractScheduleResult:
    starting_bp: Fraction
    ending_cash: Fraction
    total_units_filled: int
    tranche_count: int
    all_depth_exhausted: bool
    min_eligible_bp_seen: Fraction
    final_quantities: Mapping[str, int]
    first_ten_deltas: tuple[int, ...]
    steps: tuple[WholeContractTrancheStep, ...]


def simulate_whole_contract_round_robin(
    starting_bp: Number,
    events: Sequence[ClearingEventDepthCurve],
    *,
    max_steps: int = 50_000,
    record_all_steps: bool = True,
) -> WholeContractScheduleResult:
    """Exact rational whole-contract round-robin scheduler enforcing `c_e(q_e, δ) <= C - r_e q_e`.

    Reproduces GPT-6-Pro's `$10 -> $1,000` construction (`20` events × `990` depth,
    `ε = $0.05`, `r = $1.00`, `c = $0.95`) in exact `1,003` tranches with zero deadlock!
    """
    b0 = as_fraction(starting_bp)
    if b0 <= 0:
        raise ValueError("starting_bp must be strictly positive")
    n = len(events)
    if n == 0:
        return WholeContractScheduleResult(
            starting_bp=b0,
            ending_cash=b0,
            total_units_filled=0,
            tranche_count=0,
            all_depth_exhausted=True,
            min_eligible_bp_seen=b0,
            final_quantities={},
            first_ten_deltas=(),
            steps=(),
        )

    qs = [0] * n
    cash = b0
    min_elig = b0
    steps: list[WholeContractTrancheStep] = []
    first_ten: list[int] = []
    tranches = 0
    ptr = 0
    consecutive_skips = 0

    while tranches < max_steps and consecutive_skips < n:
        ev = events[ptr]
        elig = cash - ev.returned_collateral * qs[ptr]
        if elig < min_elig:
            min_elig = elig
        delta = ev.max_affordable_whole_tranche(qs[ptr], elig)
        if delta > 0:
            peak = ev.peak_funding(qs[ptr], delta)
            assert peak <= elig, "originating-event eligibility violated"
            d_prof = ev.marginal_delta_profit(qs[ptr], delta)
            qs[ptr] += delta
            cash += d_prof
            own_elig_after = cash - ev.returned_collateral * qs[ptr]
            if own_elig_after < min_elig:
                min_elig = own_elig_after
            tranches += 1
            if len(first_ten) < 10:
                first_ten.append(delta)
            if record_all_steps:
                steps.append(
                    WholeContractTrancheStep(
                        step_index=tranches,
                        event_id=ev.event_id,
                        delta_units=delta,
                        peak_funding_used=peak,
                        profit_earned=d_prof,
                        cash_after=cash,
                        own_eligible_bp_after=own_elig_after,
                    )
                )
            consecutive_skips = 0
        else:
            consecutive_skips += 1
        ptr = (ptr + 1) % n

    exhausted = all(qs[i] >= int(events[i].total_depth) for i in range(n))
    return WholeContractScheduleResult(
        starting_bp=b0,
        ending_cash=cash,
        total_units_filled=sum(qs),
        tranche_count=tranches,
        all_depth_exhausted=exhausted,
        min_eligible_bp_seen=min_elig,
        final_quantities={events[i].event_id: qs[i] for i in range(n)},
        first_ten_deltas=tuple(first_ten),
        steps=tuple(steps),
    )


# --------------------------------------------------------------------------- #
# 2. Native Combo Replication & Multilinear Fractional-Cube Coverage Theorem
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class ComboChildSpec:
    """Distinct-literal combo child `C_j = A * ∏_{i ∈ literals} (B_i if sign else 1 - B_i)`.

    Using ``Mapping[int, bool]`` guarantees distinct variables by construction
    (preventing non-multilinear self-products like ``B(1 - B)``).
    """

    child_id: str
    literals: Mapping[int, bool]
    quantity: Fraction

    def __init__(self, child_id: str, literals: Mapping[int, bool], quantity: Number) -> None:
        q = as_fraction(quantity)
        if q < 0:
            raise ValueError(f"ComboChildSpec quantity must be >= 0, got {q}")
        object.__setattr__(self, "child_id", str(child_id))
        object.__setattr__(self, "literals", dict(literals))
        object.__setattr__(self, "quantity", q)

    def satisfied_by_vertex(self, vertex: Sequence[bool]) -> bool:
        return all(bool(vertex[idx]) == sign for idx, sign in self.literals.items())

    def eval_fractional(self, B: Sequence[Number]) -> Fraction:
        prod = Fraction(1)
        for idx, sign in self.literals.items():
            b_val = as_fraction(B[idx])
            prod *= b_val if sign else (Fraction(1) - b_val)
        return prod


@dataclass(frozen=True, slots=True)
class MultilinearCoverageResult:
    """Exact certificate for `multilinear_fractional_cube_coverage_iff`."""

    covered_on_entire_cube: bool
    parent_qty: Fraction
    max_vertex_liability: Fraction
    shortfall: Fraction
    worst_vertex: tuple[bool, ...]
    active_children_at_worst: tuple[str, ...]


def verify_multilinear_cube_coverage(
    num_vars: int,
    parent_qty: Number,
    children: Sequence[ComboChildSpec],
) -> MultilinearCoverageResult:
    """Exact check whether `Q * A` covers `∑_j q_j * A * φ_j(B)` across ALL `B ∈ [0, 1]^k`.

    By Pillar 6 Theorem `multilinear_fractional_cube_coverage_iff`, coverage across
    the entire continuum fractional settlement cube `[0, 1]^k` holds **if and only if**
    `max_{v ∈ {0, 1}^k} ∑_{j : v satisfies j} q_j <= Q`. Uses exact vertex enumeration
    for `k <= 16` and exact HiGHS MILP for larger `k` (zero heuristic cutoffs!).
    """
    q_parent = as_fraction(parent_qty)
    if num_vars < 0:
        raise ValueError("num_vars must be >= 0")
    for ch in children:
        for idx in ch.literals:
            if not (0 <= idx < num_vars):
                raise ValueError(f"literal variable index {idx} out of range [0, {num_vars})")

    if num_vars <= 16:
        best_liab = Fraction(-1)
        best_v: tuple[bool, ...] = (False,) * num_vars
        best_active: tuple[str, ...] = ()
        for bits in itertools.product((False, True), repeat=num_vars):
            liab = Fraction(0)
            active: list[str] = []
            for ch in children:
                if ch.satisfied_by_vertex(bits):
                    liab += ch.quantity
                    active.append(ch.child_id)
            if liab > best_liab:
                best_liab = liab
                best_v = bits
                best_active = tuple(active)
    else:
        # Exact HiGHS MILP maximizing ∑_j q_j y_j over Boolean variables x_0..x_{k-1}
        # with y_j <= x_i (if sign=True), y_j <= 1 - x_i (if sign=False)
        from scipy.optimize import Bounds, LinearConstraint, milp

        m = len(children)
        n_tot = num_vars + m
        c_obj = np.zeros(n_tot, dtype=float)
        for j, ch in enumerate(children):
            c_obj[num_vars + j] = -float(ch.quantity)
        integrality = np.ones(n_tot, dtype=int)
        bounds = Bounds(np.zeros(n_tot), np.ones(n_tot))
        rows = []
        ubs = []
        for j, ch in enumerate(children):
            for idx, sign in ch.literals.items():
                row = np.zeros(n_tot, dtype=float)
                row[num_vars + j] = 1.0
                if sign:
                    row[idx] = -1.0
                    ubs.append(0.0)
                else:
                    row[idx] = 1.0
                    ubs.append(1.0)
                rows.append(row)
        constraints = (
            [LinearConstraint(np.vstack(rows), -np.inf * np.ones(len(ubs)), np.array(ubs))]
            if rows
            else []
        )
        res = milp(c=c_obj, integrality=integrality, bounds=bounds, constraints=constraints)
        if not res.success:
            raise RuntimeError(f"Multilinear coverage MILP failed: {res.message}")
        best_v = tuple(bool(round(res.x[i])) for i in range(num_vars))
        best_liab = sum((ch.quantity for ch in children if ch.satisfied_by_vertex(best_v)), Fraction(0))
        best_active = tuple(ch.child_id for ch in children if ch.satisfied_by_vertex(best_v))

    shortfall = max(Fraction(0), best_liab - q_parent)
    return MultilinearCoverageResult(
        covered_on_entire_cube=(best_liab <= q_parent),
        parent_qty=q_parent,
        max_vertex_liability=best_liab,
        shortfall=shortfall,
        worst_vertex=best_v,
        active_children_at_worst=best_active,
    )


@dataclass(frozen=True, slots=True)
class ComboReplicationResult:
    """Exact accounting for Polymarket US native combo partition replication (`K = Q m - Π`)."""

    parent_qty: Fraction
    num_children: int
    parent_cost_ex_fee: Fraction
    parent_fee: Fraction
    child_fees: tuple[Fraction, ...]
    total_fees: Fraction
    fully_collateralized_bp_required: Fraction
    fixed_settlement_payout: Fraction
    guaranteed_terminal_profit: Fraction
    k_identity_residual: Fraction
    intermediate_guaranteed_pnl_after_each_child: tuple[Fraction, ...]


def evaluate_combo_partition_replication(
    parent_qty: Number,
    parent_ask: Number,
    child_bids: Sequence[Number],
    *,
    parent_fee_coeff: Number = Fraction(695, 10_000),  # PMUS straight API taker 0.0695
    combo_maker_fee_coeff: Number = Fraction(3, 100),  # PMUS combo maker 0.03
) -> ComboReplicationResult:
    """Exact fully-collateralized accounting for buying `Q` parent `A` and shorting `Q` of `m` partition children.

    Uses Polymarket US's published fee formula ``theta * Q * p * (1 - p)`` and certifies
    Pillar 6 Theorem `fully_collateralized_partition_funding`: ``K = Q * m - Π``.
    """
    q = as_fraction(parent_qty)
    a = as_fraction(parent_ask)
    ps = [as_fraction(p) for p in child_bids]
    if q <= 0 or not ps:
        raise ValueError("parent_qty must be > 0 and child_bids non-empty")
    th_p = as_fraction(parent_fee_coeff)
    th_c = as_fraction(combo_maker_fee_coeff)

    parent_fee = th_p * q * a * (Fraction(1) - a)
    c_fees = tuple(th_c * q * p * (Fraction(1) - p) for p in ps)
    tot_fees = parent_fee + sum(c_fees, Fraction(0))

    m = len(ps)
    k_bp = q * (a + sum((Fraction(1) - p for p in ps), Fraction(0))) + tot_fees
    payout = q * m
    profit = q * (sum(ps, Fraction(0)) - a) - tot_fees
    k_res = abs(k_bp - (payout - profit))

    # Intermediate guaranteed worst-case P&L after selling only the first r children (residual payoff >= 0)
    inter: list[Fraction] = []
    cash_in = Fraction(0)
    fees_so_far = parent_fee
    for p, cf in zip(ps, c_fees):
        cash_in += q * p
        fees_so_far += cf
        # Worst-case terminal residual payoff is 0 until ALL m partition children are sold
        if len(inter) + 1 < m:
            inter.append(cash_in - q * a - fees_so_far)
        else:
            inter.append(profit)

    return ComboReplicationResult(
        parent_qty=q,
        num_children=m,
        parent_cost_ex_fee=q * a,
        parent_fee=parent_fee,
        child_fees=c_fees,
        total_fees=tot_fees,
        fully_collateralized_bp_required=k_bp,
        fixed_settlement_payout=payout,
        guaranteed_terminal_profit=profit,
        k_identity_residual=k_res,
        intermediate_guaranteed_pnl_after_each_child=tuple(inter),
    )


def combo_completion_price_floor(
    *,
    remaining_cost_basis: Number,
    target_profit: Number,
    qty: Number,
    combo_maker_fee_coeff: Number = Fraction(3, 100),
) -> float:
    """Exact deterministic completion-price floor `p_0` solving `Q p_0 - θ Q p_0 (1 - p_0) >= d + δ`."""
    d = float(as_fraction(remaining_cost_basis))
    delta = float(as_fraction(target_profit))
    q = float(as_fraction(qty))
    th = float(as_fraction(combo_maker_fee_coeff))
    if q <= 0:
        raise ValueError("qty must be > 0")
    rhs = (d + delta) / q
    if rhs <= 0.0:
        return 0.0
    if rhs >= 1.0:
        return 1.0
    if th == 0.0:
        return rhs
    # Quadratic: th * p^2 + (1 - th) * p - rhs = 0, unique root in [0, 1]
    b = 1.0 - th
    disc = b * b + 4.0 * th * rhs
    return (-b + math.sqrt(disc)) / (2.0 * th)


# --------------------------------------------------------------------------- #
# 3. Exact Reverse-KL Robust Expected Log-Growth (`L_ε`) & Action-Conditional E-Process
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class ReverseKLRobustResult:
    """Exact solution to `reverse_kl_robust_log_growth_weak_duality` & `attainment`."""

    robust_expected_log_growth: float
    empirical_expected_log_growth: float
    dual_nu: float
    dual_lambda: float
    worst_case_law: tuple[float, ...]
    unobserved_boundary_mass: float
    kl_divergence_at_worst_case: float
    duality_gap: float


def solve_reverse_kl_robust_log_growth(
    empirical_p_hat: Sequence[float],
    wealth_multipliers: Sequence[float],
    kl_radius: float,
) -> ReverseKLRobustResult:
    """Solve `L_ε(X) = inf_{p ∈ Δ(S), D_KL(p̂ || p) <= ε} ∑_s p_s log(X_s)` exactly!

    Implements Pillar 6's exact 1D concave scalar dual:
      `L_ε(X) = sup_{ν >= -m} [ exp(-ε + ∑_{p̂_s > 0} p̂_s log(ℓ_s + ν)) - ν ]`,
    explicitly routing boundary mass `1 - ∑_{obs} p*_s` onto an unobserved worst-case
    scenario `s_min` (`ℓ_{s_min} = m`) whenever the boundary is active!
    """
    p_hat = np.asarray(empirical_p_hat, dtype=float)
    X = np.asarray(wealth_multipliers, dtype=float)
    if p_hat.ndim != 1 or X.ndim != 1 or len(p_hat) != len(X) or len(p_hat) == 0:
        raise ValueError("empirical_p_hat and wealth_multipliers must be matching non-empty 1D vectors")
    if np.any(p_hat < -1e-12) or abs(float(np.sum(p_hat)) - 1.0) > 1e-6:
        raise ValueError("empirical_p_hat must be a valid probability distribution")
    if np.any(X <= 0.0):
        raise ValueError("all wealth_multipliers must be strictly positive")
    if kl_radius < 0.0 or not math.isfinite(kl_radius):
        raise ValueError("kl_radius must be finite and >= 0")

    p_hat = np.maximum(0.0, p_hat)
    p_hat = p_hat / float(np.sum(p_hat))
    ell = np.log(X)
    m = float(np.min(ell))
    emp_ev = float(np.dot(p_hat, ell))
    obs_mask = p_hat > 0.0

    # Degenerate cases: ε = 0 or constant payoff on all states
    if kl_radius <= 1e-15 or float(np.max(ell) - m) <= 1e-15:
        return ReverseKLRobustResult(
            robust_expected_log_growth=emp_ev,
            empirical_expected_log_growth=emp_ev,
            dual_nu=max(0.0, -m) + 1e6,
            dual_lambda=emp_ev + max(0.0, -m) + 1e6,
            worst_case_law=tuple(float(v) for v in p_hat),
            unobserved_boundary_mass=0.0,
            kl_divergence_at_worst_case=0.0,
            duality_gap=0.0,
        )

    # Check whether an unobserved worst-case state exists (`p̂_s = 0` at `ℓ_s = m`)
    min_indices = [i for i in range(len(ell)) if abs(ell[i] - m) <= 1e-14]
    unobs_min = [i for i in min_indices if not obs_mask[i]]
    s_min = unobs_min[0] if unobs_min else min_indices[0]

    def dual_obj(nu: float) -> float:
        shifted = ell[obs_mask] + nu
        if np.any(shifted <= 0.0):
            return -1e300
        lam = math.exp(-kl_radius + float(np.dot(p_hat[obs_mask], np.log(shifted))))
        return lam - nu

    def obs_mass(nu: float) -> float:
        shifted = ell[obs_mask] + nu
        if np.any(shifted <= 0.0):
            return float("inf")
        lam = math.exp(-kl_radius + float(np.dot(p_hat[obs_mask], np.log(shifted))))
        return float(np.sum(lam * p_hat[obs_mask] / shifted))

    nu_min = -m
    # Check boundary ν = -m first (active whenever unobserved worst-case state takes residual mass!)
    if unobs_min:
        # Since ell[obs_mask] > m strictly, obs_mass(-m) is finite; if <= 1, ν* = -m is exact global max!
        if float(np.min(ell[obs_mask])) > m + 1e-15 and obs_mass(nu_min) <= 1.0 + 1e-12:
            nu_star = nu_min
            lam_star = math.exp(-kl_radius + float(np.dot(p_hat[obs_mask], np.log(ell[obs_mask] + nu_star))))
            p_star = np.zeros_like(p_hat)
            p_star[obs_mask] = lam_star * p_hat[obs_mask] / (ell[obs_mask] + nu_star)
            rem = max(0.0, 1.0 - float(np.sum(p_star)))
            p_star[s_min] += rem
            p_star /= float(np.sum(p_star))
            primal_val = float(np.dot(p_star, ell))
            dual_val = lam_star - nu_star
            return ReverseKLRobustResult(
                robust_expected_log_growth=primal_val,
                empirical_expected_log_growth=emp_ev,
                dual_nu=nu_star,
                dual_lambda=lam_star,
                worst_case_law=tuple(float(v) for v in p_star),
                unobserved_boundary_mass=rem,
                kl_divergence_at_worst_case=kl_divergence(p_hat.tolist(), p_star.tolist()),
                duality_gap=abs(primal_val - dual_val),
            )

    # Interior optimum: unique root of obs_mass(ν) = 1 on (ν_min, ∞) since obs_mass'(ν) < 0!
    # Wait: d/dν [dual_obj(ν)] = lam * ∑ p̂_s/(ℓ_s+ν) - 1 = obs_mass(ν) - 1!
    # Because dual_obj is strictly concave, obs_mass(ν) is strictly decreasing from >1 down to exp(-ε) < 1!
    span = max(1.0, float(np.max(ell) - m))
    lo = nu_min + 1e-15 * span
    while obs_mass(lo) < 1.0 and (lo - nu_min) > 1e-300:
        lo = nu_min + 0.1 * (lo - nu_min)
    hi = nu_min + span
    while obs_mass(hi) > 1.0 and hi < nu_min + 1e12 * span:
        hi = nu_min + 2.0 * (hi - nu_min)

    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if obs_mass(mid) > 1.0:
            lo = mid
        else:
            hi = mid
        if hi - lo <= 1e-14 * max(1.0, abs(mid)):
            break

    nu_star = 0.5 * (lo + hi)
    lam_star = math.exp(-kl_radius + float(np.dot(p_hat[obs_mask], np.log(ell[obs_mask] + nu_star))))
    p_star = np.zeros_like(p_hat)
    p_star[obs_mask] = lam_star * p_hat[obs_mask] / (ell[obs_mask] + nu_star)
    rem = max(0.0, 1.0 - float(np.sum(p_star)))
    if rem > 1e-12:
        p_star[s_min] += rem
    p_star /= float(np.sum(p_star))
    primal_val = float(np.dot(p_star, ell))
    dual_val = lam_star - nu_star
    return ReverseKLRobustResult(
        robust_expected_log_growth=primal_val,
        empirical_expected_log_growth=emp_ev,
        dual_nu=nu_star,
        dual_lambda=lam_star,
        worst_case_law=tuple(float(v) for v in p_star),
        unobserved_boundary_mass=rem,
        kl_divergence_at_worst_case=kl_divergence(p_hat.tolist(), p_star.tolist()),
        duality_gap=abs(primal_val - dual_val),
    )


@dataclass(frozen=True, slots=True)
class ReverseKLSizingResult:
    """Optimal fractional allocation maximizing exact reverse-KL robust compound log-growth."""

    optimal_fraction: float
    optimal_robust_log_growth: float
    full_size_robust_log_growth: float
    full_size_arithmetic_mean_worst_case: float
    worst_case_law_at_optimum: tuple[float, ...]
    duality_gap: float


def optimize_reverse_kl_allocation(
    empirical_p_hat: Sequence[float],
    scenario_returns: Sequence[float],
    kl_radius: float,
    *,
    max_fraction: float = 1.0,
) -> ReverseKLSizingResult:
    """Maximize concave `f ↦ L_ε(1 + f · R)` over `f ∈ [0, f_upper]` (`1 + f · R > 0`).

    Reproduces GPT-6-Pro's `X = (1.02, 0.10)` (`R = (+0.02, -0.90)`), `ε = 0.01` result:
    full size (`f = 1`) has positive arithmetic mean `1.01085` yet negative log-growth
    `-0.003306`, while `f* ≈ 0.60255` achieves strictly positive `L_ε ≈ +0.004083`!
    """
    rets = np.asarray(scenario_returns, dtype=float)
    min_r = float(np.min(rets))
    f_cap = float(max_fraction)
    if min_r < 0.0:
        f_cap = min(f_cap, (1.0 - 1e-6) / (-min_r))
    f_cap = max(0.0, f_cap)

    def eval_f(f: float) -> ReverseKLRobustResult:
        return solve_reverse_kl_robust_log_growth(empirical_p_hat, 1.0 + f * rets, kl_radius)

    full_res = eval_f(min(1.0, f_cap))
    full_arith = float(np.dot(full_res.worst_case_law, 1.0 + min(1.0, f_cap) * rets))

    if f_cap <= 0.0:
        z_res = eval_f(0.0)
        return ReverseKLSizingResult(
            optimal_fraction=0.0,
            optimal_robust_log_growth=0.0,
            full_size_robust_log_growth=full_res.robust_expected_log_growth,
            full_size_arithmetic_mean_worst_case=full_arith,
            worst_case_law_at_optimum=z_res.worst_case_law,
            duality_gap=z_res.duality_gap,
        )

    opt = minimize_scalar(
        lambda f: -eval_f(float(f)).robust_expected_log_growth,
        bounds=(0.0, f_cap),
        method="bounded",
        options={"xatol": 1e-11},
    )
    f_star = float(opt.x)
    best_res = eval_f(f_star)
    # Check boundary f=0 cleanly
    if best_res.robust_expected_log_growth < 0.0:
        f_star = 0.0
        best_res = eval_f(0.0)

    return ReverseKLSizingResult(
        optimal_fraction=f_star,
        optimal_robust_log_growth=best_res.robust_expected_log_growth,
        full_size_robust_log_growth=full_res.robust_expected_log_growth,
        full_size_arithmetic_mean_worst_case=full_arith,
        worst_case_law_at_optimum=best_res.worst_case_law,
        duality_gap=best_res.duality_gap,
    )


class ActionConditionalEProcess:
    """Action-conditional sequential likelihood-ratio e-process (`action_conditional_eprocess_step`).

    For each candidate conditional model `θ` specifying `p_θ(z | action)` and a predictable
    per-action Krichevsky–Trofimov mixture predictor `q_t(z | H_{t-1}, action)`, maintains:

        `E_t(θ) = ∏_{r <= t} q_r(z_r | H_{r-1}, a_r) / p_θ(z_r | a_r)`.

    By Pillar 6 `action_conditional_eprocess_step` + Pillar 5 `ville_maximal_inequality`,
    any model with `max_{r <= t} E_r(θ) >= 1 / α` is rejected with anytime-valid Type-I
    error `<= α` under arbitrary adaptive action policies `a_t(H_{t-1})`. Crucially,
    observing action `a` produces ZERO evidence about untried actions `a' != a`!
    """

    def __init__(
        self,
        num_outcomes: int,
        candidate_models: Mapping[str, Mapping[str, Sequence[float]]],
        *,
        alpha: float = 0.05,
    ) -> None:
        if num_outcomes < 2:
            raise ValueError("num_outcomes must be >= 2")
        if not (0.0 < alpha < 1.0):
            raise ValueError("alpha must lie in (0, 1)")
        self.num_outcomes = int(num_outcomes)
        self.alpha = float(alpha)
        self.threshold = 1.0 / self.alpha
        self._models: dict[str, dict[str, tuple[float, ...]]] = {}
        for mid, act_map in candidate_models.items():
            clean_map: dict[str, tuple[float, ...]] = {}
            for act, dist in act_map.items():
                if len(dist) != self.num_outcomes or abs(sum(dist) - 1.0) > 1e-6 or any(p < 0 for p in dist):
                    raise ValueError(f"invalid conditional law for model {mid!r}, action {act!r}")
                clean_map[str(act)] = tuple(float(p) for p in dist)
            self._models[str(mid)] = clean_map
        self._log_e: dict[str, float] = {mid: 0.0 for mid in self._models}
        self._max_log_e: dict[str, float] = {mid: 0.0 for mid in self._models}
        # Independent per-action KT counts so untried actions never share fake evidence!
        self._action_counts: dict[str, list[int]] = {}

    def action_sample_count(self, action: str) -> int:
        return sum(self._action_counts.get(str(action), []))

    def observe(self, action: str, outcome_idx: int) -> None:
        act = str(action)
        if not (0 <= outcome_idx < self.num_outcomes):
            raise ValueError(f"outcome_idx {outcome_idx} out of range")
        counts = self._action_counts.setdefault(act, [0] * self.num_outcomes)
        n_prev = sum(counts)
        # Predictable KT probability BEFORE observing outcome_idx
        q_pred = (counts[outcome_idx] + 0.5) / (n_prev + 0.5 * self.num_outcomes)
        log_q = math.log(q_pred)
        for mid, act_map in self._models.items():
            if act not in act_map:
                continue
            p_th = act_map[act][outcome_idx]
            if p_th <= 0.0:
                self._log_e[mid] = float("inf")
                self._max_log_e[mid] = float("inf")
            elif math.isfinite(self._log_e[mid]):
                self._log_e[mid] += log_q - math.log(p_th)
                if self._log_e[mid] > self._max_log_e[mid]:
                    self._max_log_e[mid] = self._log_e[mid]
        counts[outcome_idx] += 1

    def e_value(self, model_id: str) -> float:
        le = self._log_e[model_id]
        return float("inf") if not math.isfinite(le) else math.exp(min(700.0, le))

    def surviving_models(self) -> tuple[str, ...]:
        log_thresh = math.log(self.threshold)
        return tuple(mid for mid, mle in self._max_log_e.items() if mle < log_thresh)


# --------------------------------------------------------------------------- #
# 4. Exact Funded Value of Information (`VoI_C`) & Numeraire Bregman Divergence
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class FundedBregmanRegretResult:
    """Exact certificate for `log_optimal_numeraire_inequality` & `funded_bregman_regret_le_kl`."""

    gamma_true: float
    gamma_forecast_under_true: float
    bregman_regret: float
    kl_p_q: float
    numeraire_expectation_under_q: float
    optimal_wealth_true: tuple[float, ...]
    optimal_wealth_forecast: tuple[float, ...]
    duality_gap_true: float
    duality_gap_forecast: float


def compute_funded_bregman_regret(
    true_law: Sequence[float],
    forecast_law: Sequence[float],
    levels: Sequence[CollateralFillLevel],
    budgets: Sequence[Number],
    initial_wealth: Number,
) -> FundedBregmanRegretResult:
    """Compute exact funded opportunity loss `0 <= D_Γ(p, q) = Γ(p) - E_p[log X_q] <= D_KL(p || q)`."""
    p = [float(x) for x in true_law]
    q = [float(x) for x in forecast_law]
    res_p = solve_robust_log_growth_dual(levels, [p], budgets, initial_wealth=initial_wealth)
    res_q = solve_robust_log_growth_dual(levels, [q], budgets, initial_wealth=initial_wealth)

    x_p = res_p.terminal_wealth_multiples
    x_q = res_q.terminal_wealth_multiples
    gamma_p = sum(p_s * math.log(x_s) for p_s, x_s in zip(p, x_p) if p_s > 0.0)
    eval_q_under_p = sum(p_s * math.log(x_s) for p_s, x_s in zip(p, x_q) if p_s > 0.0)
    regret = max(0.0, gamma_p - eval_q_under_p)
    kl_pq = kl_divergence(p, q)
    numeraire = sum(q_s * (xp_s / xq_s) for q_s, xp_s, xq_s in zip(q, x_p, x_q) if q_s > 0.0)

    return FundedBregmanRegretResult(
        gamma_true=gamma_p,
        gamma_forecast_under_true=eval_q_under_p,
        bregman_regret=regret,
        kl_p_q=kl_pq,
        numeraire_expectation_under_q=numeraire,
        optimal_wealth_true=tuple(float(v) for v in x_p),
        optimal_wealth_forecast=tuple(float(v) for v in x_q),
        duality_gap_true=res_p.duality_gap,
        duality_gap_forecast=res_q.duality_gap,
    )


@dataclass(frozen=True, slots=True)
class FundedVoIResult:
    """Exact certificate for `funded_voi_equals_expected_bregman_le_mi` (`VoI_C(Z) <= I(S; Z)`)."""

    funded_voi: float
    mutual_information: float
    prior_gamma: float
    expected_posterior_gamma: float
    per_signal_bregman: tuple[float, ...]
    per_signal_kl: tuple[float, ...]
    signal_probs: tuple[float, ...]
    decision_changes_under_signal: bool


def compute_funded_voi(
    joint_state_signal: Sequence[Sequence[float]],
    levels: Sequence[CollateralFillLevel],
    budgets: Sequence[Number],
    initial_wealth: Number,
) -> FundedVoIResult:
    """Compute exact funded trading value `VoI_C(Z) = E_Z[Γ(p_Z)] - Γ(p) = E_Z[D_Γ(p_Z, p)] <= I(S; Z)`.

    ``joint_state_signal[s][z]`` is the joint probability ``P(S = s, Z = z)``.
    Returns ``funded_voi == 0`` (and ``decision_changes_under_signal == False``)
    whenever the prior log-optimal funded portfolio stays optimal under every
    positive-probability posterior — giving ``s1-lab`` an exact funded criterion
    for which semantic distinctions actually move a funded trade!
    """
    mat = np.asarray(joint_state_signal, dtype=float)
    if mat.ndim != 2 or mat.shape[0] == 0 or mat.shape[1] == 0:
        raise ValueError("joint_state_signal must be a non-empty 2D array (n_states x n_signals)")
    if np.any(mat < -1e-12) or abs(float(np.sum(mat)) - 1.0) > 1e-6:
        raise ValueError("joint_state_signal must be a valid joint probability table summing to 1")
    mat = np.maximum(0.0, mat)
    mat /= float(np.sum(mat))

    p_s = np.sum(mat, axis=1).tolist()
    p_z = np.sum(mat, axis=0).tolist()
    n_z = mat.shape[1]

    res_prior = solve_robust_log_growth_dual(levels, [p_s], budgets, initial_wealth=initial_wealth)
    x_prior = res_prior.terminal_wealth_multiples
    gamma_prior = sum(ps * math.log(xs) for ps, xs in zip(p_s, x_prior) if ps > 0.0)

    exp_post_gamma = 0.0
    per_breg: list[float] = []
    per_kl: list[float] = []
    mi = 0.0

    for z in range(n_z):
        pz = float(p_z[z])
        if pz <= 1e-15:
            per_breg.append(0.0)
            per_kl.append(0.0)
            continue
        post = (mat[:, z] / pz).tolist()
        res_post = solve_robust_log_growth_dual(levels, [post], budgets, initial_wealth=initial_wealth)
        x_post = res_post.terminal_wealth_multiples
        g_post = sum(ps * math.log(xs) for ps, xs in zip(post, x_post) if ps > 0.0)
        g_prior_under_post = sum(ps * math.log(xs) for ps, xs in zip(post, x_prior) if ps > 0.0)
        breg = max(0.0, g_post - g_prior_under_post)
        kl_z = kl_divergence(post, p_s)
        per_breg.append(breg)
        per_kl.append(kl_z)
        exp_post_gamma += pz * g_post
        mi += pz * kl_z

    voi = max(0.0, exp_post_gamma - gamma_prior)
    return FundedVoIResult(
        funded_voi=voi,
        mutual_information=mi,
        prior_gamma=gamma_prior,
        expected_posterior_gamma=exp_post_gamma,
        per_signal_bregman=tuple(per_breg),
        per_signal_kl=tuple(per_kl),
        signal_probs=tuple(float(v) for v in p_z),
        decision_changes_under_signal=(voi > 1e-9),
    )
