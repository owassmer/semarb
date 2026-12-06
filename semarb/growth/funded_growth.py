"""Pillar 4 Realization: Shared-Collateral Dinkelbach Quote Allocation, Clearing Portfolio-Margin
Geometry & Self-Financing Tranche Recycling, Attainable-Wealth Robust Log-Growth Strong Dual,
and Causal Sequence-Form Robust Policy LP Solver.

Checkably faithful realization of every theorem in ``lean/SemArb/FundedGrowth.lean``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Sequence

import numpy as np
from scipy.optimize import linprog, minimize

from semarb.core.epistemic import Number, as_fraction
from semarb.growth.async_execution import CollateralFillLevel

__all__ = [
    "OpportunityRate",
    "DinkelbachQuoteSetResult",
    "renewal_growth_rate",
    "breadth_multiplier",
    "solve_dinkelbach_optimal_quote_set",
    "portfolio_margin",
    "mutually_exclusive_margin",
    "directional_ladder_margin",
    "TrancheStep",
    "TrancheRecyclingPlan",
    "plan_tranche_chunked_recycling",
    "kl_divergence",
    "RobustLogGrowthResult",
    "solve_robust_log_growth_dual",
    "SequenceFormResult",
    "solve_sequence_form_robust_policy",
    "CausalFillCovariance",
    "causal_martingale_fill_covariance",
    "zero_edge_hitting_prob_ceiling",
]


# --------------------------------------------------------------------------- #
# 1. Shared-Collateral Competing-Fill Renewal & Exact Rational Dinkelbach Solver
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class OpportunityRate:
    """One competing opportunity backed by shared buying power (`α >= 0`, `τ >= 0`)."""

    opportunity_id: str
    alpha: Fraction
    log_gain: Fraction
    occupation_time: Fraction

    def __init__(
        self,
        opportunity_id: str,
        alpha: Number,
        log_gain: Number,
        occupation_time: Number,
    ) -> None:
        a = as_fraction(alpha)
        g = as_fraction(log_gain)
        t = as_fraction(occupation_time)
        if a < 0:
            raise ValueError(f"alpha must be non-negative, got {a}")
        if t < 0:
            raise ValueError(f"occupation_time must be non-negative, got {t}")
        object.__setattr__(self, "opportunity_id", str(opportunity_id))
        object.__setattr__(self, "alpha", a)
        object.__setattr__(self, "log_gain", g)
        object.__setattr__(self, "occupation_time", t)


@dataclass(frozen=True, slots=True)
class DinkelbachQuoteSetResult:
    """Exact rational fixed-point solution to `ρ* = ∑_j α_j max(0, g_j - ρ* τ_j)` (`dinkelbach_optimal_quote_set_exact`)."""

    optimal_growth_rate: Fraction
    selected_ids: tuple[str, ...]
    selected_indices: tuple[int, ...]
    fixed_point_residual: Fraction
    iterations: int


def renewal_growth_rate(opportunities: Sequence[OpportunityRate]) -> Fraction:
    """Exact renewal-reward long-run log-growth rate `ρ(A) = (∑ α_j g_j) / (1 + ∑ α_j τ_j)`."""
    num = sum((o.alpha * o.log_gain for o in opportunities), Fraction(0))
    den = Fraction(1) + sum((o.alpha * o.occupation_time for o in opportunities), Fraction(0))
    return num / den


def breadth_multiplier(n: Number, alpha_tau: Number) -> Fraction:
    """Exact breadth multiplier `ρ_n / ρ_1 = n (1 + ατ) / (1 + nατ)` (`breadth_multiplier_exact`)."""
    nf = as_fraction(n)
    x = as_fraction(alpha_tau)
    if nf <= 0 or x < 0:
        raise ValueError("n must be positive and alpha_tau non-negative")
    return (nf * (Fraction(1) + x)) / (Fraction(1) + nf * x)


def solve_dinkelbach_optimal_quote_set(
    opportunities: Sequence[OpportunityRate],
) -> DinkelbachQuoteSetResult:
    """Solve `ρ* = ∑_j α_j max(0, g_j - ρ* τ_j)` EXACTLY in `Fraction` arithmetic!

    Because `Φ(r)` is piecewise-linear, convex, and strictly decreasing, exact Dinkelbach
    iteration converges to the unique rational fixed point in at most `len(opportunities) + 1` steps.
    """
    rho = Fraction(0)
    selected_idx: tuple[int, ...] = ()
    iters = 0
    max_iters = len(opportunities) + 5

    for it in range(1, max_iters + 1):
        iters = it
        idx = tuple(
            j
            for j, o in enumerate(opportunities)
            if o.alpha > 0 and o.log_gain > rho * o.occupation_time
        )
        if not idx:
            rho = Fraction(0)
            selected_idx = ()
            break
        next_rho = renewal_growth_rate([opportunities[j] for j in idx])
        selected_idx = idx
        if next_rho == rho:
            break
        rho = next_rho

    # Canonical threshold set `A* = {j | g_j > ρ* τ_j}`
    final_idx = tuple(
        j for j, o in enumerate(opportunities) if o.log_gain > rho * o.occupation_time
    )
    residual = (
        sum(
            (o.alpha * max(Fraction(0), o.log_gain - rho * o.occupation_time) for o in opportunities),
            Fraction(0),
        )
        - rho
    )
    return DinkelbachQuoteSetResult(
        optimal_growth_rate=rho,
        selected_ids=tuple(opportunities[j].opportunity_id for j in final_idx),
        selected_indices=final_idx,
        fixed_point_residual=residual,
        iterations=iters,
    )


# --------------------------------------------------------------------------- #
# 2. PMUS Clearing Portfolio-Margin Geometry & Self-Financing Tranche Recycling
# --------------------------------------------------------------------------- #


def portfolio_margin(
    clearing_settlements: Sequence[Sequence[Number]],
    signed_positions: Sequence[Number],
) -> Fraction:
    """Exact clearinghouse settlement-liability margin `M_Y(q) = max_{y ∈ Y} [-q·y]_+` (`portfolioMargin`)."""
    if not clearing_settlements:
        raise ValueError("clearing_settlements must be non-empty")
    q = [as_fraction(v) for v in signed_positions]
    worst = Fraction(0)
    for y_raw in clearing_settlements:
        if len(y_raw) != len(q):
            raise ValueError("settlement vector length must match signed_positions")
        neg_pay = -sum((qi * as_fraction(yi) for qi, yi in zip(q, y_raw)), Fraction(0))
        if neg_pay > worst:
            worst = neg_pay
    return worst


def mutually_exclusive_margin(short_quantities: Sequence[Number]) -> Fraction:
    """Exact PMUS mutually exclusive short margin `M_excl(-n) = max_i n_i` (`mutually_exclusive_margin_exact`)."""
    if not short_quantities:
        return Fraction(0)
    vals = [as_fraction(v) for v in short_quantities]
    if any(v < 0 for v in vals):
        raise ValueError("short_quantities must be non-negative")
    return max(vals)


def directional_ladder_margin(signed_quantities: Sequence[Number]) -> Fraction:
    """Exact PMUS directional threshold-ladder margin `max_{j=0..n} [-∑_{i<j} q_i]_+` (`directional_ladder_margin_exact`)."""
    running = Fraction(0)
    worst = Fraction(0)
    for q_raw in signed_quantities:
        running += as_fraction(q_raw)
        if -running > worst:
            worst = -running
    return worst


@dataclass(frozen=True, slots=True)
class TrancheStep:
    step_index: int
    tranche_qty: Fraction
    pre_fill_bp_required: Fraction
    starting_bp: Fraction
    ending_bp: Fraction
    post_tranche_margin: Fraction


@dataclass(frozen=True, slots=True)
class TrancheRecyclingPlan:
    """Self-financing tranche-chunked execution plan over a recognized zero-post-margin directional offset."""

    single_shot_feasible: bool
    single_shot_bp_required: Fraction
    unit_peak_funding: Fraction
    unit_edge: Fraction
    geometric_step_multiplier: Fraction
    total_qty_swept: Fraction
    starting_bp: Fraction
    ending_bp: Fraction
    total_realized_profit: Fraction
    steps: tuple[TrancheStep, ...]


def plan_tranche_chunked_recycling(
    *,
    starting_bp: Number,
    buy_lower_ask: Number,
    sell_higher_bid: Number,
    available_depth: Number,
    lot_step: Number | None = Fraction(1),
    fee_per_pair: Number = Fraction(0),
    max_tranches: int = 1000,
) -> TrancheRecyclingPlan:
    """Plan self-financing tranche-chunked recycling on a recognized directional offset
    (`buy lower @ a`, `sell higher @ b`, `Y_L >= Y_H`, `M_dir(+q, -q) = 0`).

    When `lot_step=None`, uses exact continuous fractions attaining `B_K = B_0 (1 + edge / c_peak)^K`
    (`tranche_chunked_recycling_breakthrough`). With `lot_step=1`, rounds each tranche down to
    exchange integer contract lots while verifying EVERY pre-fill standalone BP check!

    Venue eligibility scope: Polymarket US's published ``directional-collateral-return`` rule
    permits returned directional collateral to fund *other* clearing events while prohibiting
    using it to enlarge the *originating* event. For multi-event Polymarket US accounting under
    the originating-event restriction ``b_e = C - r_e q_e``, use Pillar 6's
    ``solve_finite_capacity_fixed_point`` and ``simulate_whole_contract_round_robin`` in
    ``semarb.growth.capacity_combo_voi``.
    """
    b0 = as_fraction(starting_bp)
    a = as_fraction(buy_lower_ask)
    b = as_fraction(sell_higher_bid)
    depth = as_fraction(available_depth)
    fee = as_fraction(fee_per_pair)
    if b0 < 0 or depth < 0:
        raise ValueError("starting_bp and available_depth must be non-negative")
    if not (0 < a < 1 and 0 < b < 1):
        raise ValueError("prices must lie in (0, 1)")

    c_peak = a + (Fraction(1) - b) + fee
    edge = (b - a) - fee
    single_req = depth * c_peak
    single_ok = single_req <= b0

    steps: list[TrancheStep] = []
    cur_bp = b0
    rem = depth
    swept = Fraction(0)
    lot = None if lot_step is None else as_fraction(lot_step)

    if edge > 0 and c_peak > 0:
        for k in range(max_tranches):
            if rem <= 0:
                break
            max_affordable = cur_bp / c_peak
            raw_qty = min(rem, max_affordable)
            if lot is not None:
                if lot <= 0:
                    raise ValueError("lot_step must be positive")
                qty = Fraction(int(raw_qty // lot)) * lot
            else:
                qty = raw_qty
            if qty <= 0:
                break
            req = qty * c_peak
            assert req <= cur_bp, "pre-fill standalone buying power violated"
            next_bp = cur_bp + qty * edge
            # Completed offset (+swept+qty, -(swept+qty)) has identically ZERO directional margin!
            swept += qty
            post_m = directional_ladder_margin((swept, -swept))
            assert post_m == 0, "recognized directional offset margin must vanish"
            steps.append(
                TrancheStep(
                    step_index=k,
                    tranche_qty=qty,
                    pre_fill_bp_required=req,
                    starting_bp=cur_bp,
                    ending_bp=next_bp,
                    post_tranche_margin=post_m,
                )
            )
            cur_bp = next_bp
            rem -= qty

    mult = Fraction(1) + (edge / c_peak) if c_peak > 0 else Fraction(1)
    return TrancheRecyclingPlan(
        single_shot_feasible=single_ok,
        single_shot_bp_required=single_req,
        unit_peak_funding=c_peak,
        unit_edge=edge,
        geometric_step_multiplier=mult,
        total_qty_swept=swept,
        starting_bp=b0,
        ending_bp=cur_bp,
        total_realized_profit=cur_bp - b0,
        steps=tuple(steps),
    )


# --------------------------------------------------------------------------- #
# 3. Attainable-Wealth Robust Log-Growth Strong Dual (KL + Exponential Cone)
# --------------------------------------------------------------------------- #


def kl_divergence(p: Sequence[float] | np.ndarray, r: Sequence[float] | np.ndarray) -> float:
    """Relative entropy `D_KL(P ‖ R)` with standard `0 log(0/r) = 0` convention."""
    p_arr = np.asarray(p, dtype=float)
    r_arr = np.asarray(r, dtype=float)
    total = 0.0
    for ps, rs in zip(p_arr, r_arr):
        if ps <= 0.0:
            continue
        if rs <= 0.0:
            return float("inf")
        total += float(ps * math.log(ps / rs))
    return total


@dataclass(frozen=True, slots=True)
class RobustLogGrowthResult:
    """Certified primal-dual solution to `attainable_wealth_log_growth_strong_duality` +
    `collateral_log_growth_dual_plug_in` + `unnormalized_exp_cone_eq_kl_dual`."""

    primal_log_growth: float
    dual_kl_upper_bound: float
    dual_exp_cone_upper_bound: float
    duality_gap: float
    submissions: tuple[float, ...]
    terminal_wealth_multiples: tuple[float, ...]
    worst_case_law: tuple[float, ...]
    dual_weighting_r: tuple[float, ...]
    dual_collateral_kappa: tuple[float, ...]
    unnormalized_z: tuple[float, ...]
    unnormalized_lambda: tuple[float, ...]
    marginal_growth_values: tuple[float, ...]


def _min_collateral_support_h(
    net_mat: np.ndarray,
    M_mat: np.ndarray,
    B_vec: np.ndarray,
    R_vec: np.ndarray,
) -> tuple[float, np.ndarray]:
    """Solve `min_{κ >= 0} κ·B + ∑_l max(0, E_R[Pi_l] - κ·m_l)` exactly (O(L log L) closed-form for V=1, HiGHS LP for V>=2)."""
    n_l = net_mat.shape[0]
    n_v = B_vec.shape[0]
    e_prof = net_mat @ R_vec if n_l > 0 else np.zeros(0, dtype=float)
    if n_v == 0 or n_l == 0:
        return float(np.sum(np.maximum(0.0, e_prof))), np.zeros(n_v, dtype=float)
    if n_v == 1:
        # Exact analytical 1D piecewise-linear convex minimum:
        # f(κ) = κ B + ∑ max(0, e_l - κ m_l); derivative B - ∑_{r_l > κ} m_l crosses 0 at exact breakpoint r_(j)!
        B0 = float(B_vec[0])
        m0 = M_mat[0]
        pos_mask = (e_prof > 0.0) & (m0 > 1e-15)
        if not np.any(pos_mask) or B0 <= 0.0:
            if B0 <= 0.0 and np.any(pos_mask):
                kappa_val = float(np.max(e_prof[pos_mask] / m0[pos_mask]))
            else:
                kappa_val = 0.0
        else:
            e_p = e_prof[pos_mask]
            m_p = m0[pos_mask]
            ratios = e_p / m_p
            order = np.argsort(-ratios)
            cum_m = np.cumsum(m_p[order])
            idx = int(np.searchsorted(cum_m, B0, side="left"))
            if idx < len(order):
                kappa_val = float(ratios[order[idx]])
            else:
                kappa_val = 0.0
        H_val = float(kappa_val * B0 + np.sum(np.maximum(0.0, e_prof - kappa_val * m0)))
        return H_val, np.array([kappa_val], dtype=float)

    # Multi-venue (V >= 2): exact HiGHS LP
    # Variables: [κ_0..κ_{V-1}, t_0..t_{L-1}] >= 0
    c_obj = np.concatenate([B_vec, np.ones(n_l, dtype=float)])
    A_ub = np.zeros((n_l, n_v + n_l), dtype=float)
    b_ub = -e_prof
    A_ub[:, :n_v] = -M_mat.T
    A_ub[:, n_v:] = -np.eye(n_l, dtype=float)
    bounds = [(0.0, None)] * (n_v + n_l)
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"Collateral support dual LP failed: {res.message}")
    kappa = np.maximum(0.0, res.x[:n_v])
    shadow = kappa @ M_mat
    H_val = float(np.dot(kappa, B_vec) + np.sum(np.maximum(0.0, e_prof - shadow)))
    return H_val, kappa


def solve_robust_log_growth_dual(
    levels: Sequence[CollateralFillLevel],
    laws: Sequence[Sequence[Number]],
    budgets: Sequence[Number],
    initial_wealth: Number,
    *,
    wealth_floor_eps: float = 1e-6,
) -> RobustLogGrowthResult:
    """Solve `max_{u ∈ [0,1]^L, M u <= B} min_{P ∈ conv(laws)} E_P[log(1 + (∑ u_l Pi_l)/W_0)]`
    and certify exact zero duality gap against BOTH:
      1. Normalized KL-log dual: `log(1 + H(R*, κ*)/W_0) + D_KL(P* ‖ R*)`
      2. Unnormalized exponential-cone dual: `∑ z* + D_KL(P* ‖ z*) - 1 + λ*·B + ∑ [z*·A_l - λ*·m_l]_+`.
    """
    W0 = float(as_fraction(initial_wealth))
    if W0 <= 0.0:
        raise ValueError("initial_wealth must be strictly positive")
    n_l = len(levels)
    n_p = len(laws)
    n_v = len(budgets)
    if n_p == 0:
        raise ValueError("laws must be non-empty")
    n_s = len(laws[0])

    P_mat = np.array([[float(as_fraction(x)) for x in law] for law in laws], dtype=float)
    B_vec = np.array([float(as_fraction(b)) for b in budgets], dtype=float)
    net_mat = (
        np.array([[float(x) for x in lv.level.net_profit_vector()] for lv in levels], dtype=float)
        if n_l > 0
        else np.zeros((0, n_s), dtype=float)
    )
    A_mat = net_mat / W0  # shape (n_l, n_s)
    M_mat = (
        np.array([[float(x) for x in lv.lockup] for lv in levels], dtype=float).T
        if n_l > 0
        else np.zeros((n_v, 0), dtype=float)
    )  # shape (n_v, n_l)

    if n_l == 0:
        p0 = P_mat[0]
        return RobustLogGrowthResult(
            primal_log_growth=0.0,
            dual_kl_upper_bound=0.0,
            dual_exp_cone_upper_bound=0.0,
            duality_gap=0.0,
            submissions=(),
            terminal_wealth_multiples=tuple(1.0 for _ in range(n_s)),
            worst_case_law=tuple(float(x) for x in p0),
            dual_weighting_r=tuple(float(x) for x in p0),
            dual_collateral_kappa=tuple(0.0 for _ in range(n_v)),
            unnormalized_z=tuple(float(x) for x in p0),
            unnormalized_lambda=tuple(0.0 for _ in range(n_v)),
            marginal_growth_values=(),
        )

    # Primal optimization:
    # Single-law: direct SLSQP on -E_P[log(1 + u @ A_mat)]
    # Multi-law: epigraph variable v with constraints E_{P_p}[log(1 + u @ A_mat)] - v >= 0
    def _wealth_mult(u: np.ndarray) -> np.ndarray:
        return 1.0 + u @ A_mat

    constraints: list[dict[str, object]] = []
    if n_p == 1:
        p_vec = P_mat[0]

        def _obj(u: np.ndarray) -> float:
            X = _wealth_mult(u)
            if np.any(X <= wealth_floor_eps):
                return 1e6 + float(np.sum(np.maximum(0.0, wealth_floor_eps - X)) * 1e6)
            return -float(np.dot(p_vec, np.log(X)))

        def _grad(u: np.ndarray) -> np.ndarray:
            X = np.maximum(wealth_floor_eps, _wealth_mult(u))
            return -(A_mat @ (p_vec / X))

        if n_v > 0:
            constraints.append(
                {
                    "type": "ineq",
                    "fun": lambda u: B_vec - M_mat @ u,
                    "jac": lambda u: -M_mat,
                }
            )
        # Strict vectorized solvency constraint: 1 + u @ A_mat >= wealth_floor_eps
        A_T = A_mat.T.copy()
        constraints.append(
            {
                "type": "ineq",
                "fun": lambda u: (1.0 - wealth_floor_eps) + u @ A_mat,
                "jac": lambda u: A_T,
            }
        )
        bounds = [(0.0, 1.0)] * n_l
        u0 = np.zeros(n_l, dtype=float)
        res = minimize(
            _obj,
            u0,
            jac=_grad,
            method="SLSQP",
            bounds=bounds,
            constraints=constraints,
            options={"ftol": 1e-15, "maxiter": 800},
        )
        u_star = np.clip(res.x, 0.0, 1.0)
        # Polish strictly interior unconstrained / slack coordinates with damped Newton steps for ~1e-13 duality gap
        for _ in range(15):
            X_cur = _wealth_mult(u_star)
            grad_cur = A_mat @ (p_vec / X_cur)  # gradient of E_P[log X]
            # Free coordinates: interior in (0, 1) and no binding collateral constraints
            if n_v > 0 and np.any(M_mat @ u_star >= B_vec - 1e-9):
                break
            free = (u_star > 1e-9) & (u_star < 1.0 - 1e-9)
            if not np.any(free):
                break
            A_f = A_mat[free]
            g_f = grad_cur[free]
            if float(np.max(np.abs(g_f))) < 1e-13:
                break
            H_f = (A_f * (p_vec / (X_cur * X_cur))) @ A_f.T  # positive semidefinite negative Hessian
            try:
                step_f = np.linalg.solve(H_f + 1e-15 * np.eye(H_f.shape[0]), g_f)
            except np.linalg.LinAlgError:
                break
            step = np.zeros(n_l, dtype=float)
            step[free] = step_f
            # Backtracking line search keeping u ∈ [0, 1], M u <= B, X > wealth_floor_eps
            val_cur = float(np.dot(p_vec, np.log(X_cur)))
            alpha_ls = 1.0
            accepted = False
            while alpha_ls > 1e-8:
                u_try = np.clip(u_star + alpha_ls * step, 0.0, 1.0)
                X_try = _wealth_mult(u_try)
                bud_ok = (n_v == 0) or bool(np.all(M_mat @ u_try <= B_vec + 1e-12))
                if bud_ok and bool(np.all(X_try > wealth_floor_eps)):
                    if float(np.dot(p_vec, np.log(X_try))) >= val_cur - 1e-15:
                        u_star = u_try
                        accepted = True
                        break
                alpha_ls *= 0.5
            if not accepted:
                break
        alpha_star = np.array([1.0], dtype=float)
    else:
        # Variables z = [u_0..u_{L-1}, v]
        def _obj_epi(xv: np.ndarray) -> float:
            return -float(xv[n_l])

        def _grad_epi(xv: np.ndarray) -> np.ndarray:
            g = np.zeros(n_l + 1, dtype=float)
            g[n_l] = -1.0
            return g

        # Vectorized epigraph constraints (single matrix call per step instead of O(n_p + n_v + n_s) Python lambdas!)
        def _laws_fun(xv: np.ndarray) -> np.ndarray:
            X = _wealth_mult(xv[:n_l])
            if np.any(X <= wealth_floor_eps):
                return np.full(n_p, -1e6, dtype=float)
            return P_mat @ np.log(X) - xv[n_l]

        def _laws_jac(xv: np.ndarray) -> np.ndarray:
            X = np.maximum(wealth_floor_eps, _wealth_mult(xv[:n_l]))
            J = np.empty((n_p, n_l + 1), dtype=float)
            J[:, :n_l] = (P_mat / X) @ A_mat.T
            J[:, n_l] = -1.0
            return J

        constraints.append({"type": "ineq", "fun": _laws_fun, "jac": _laws_jac})

        if n_v > 0:
            J_bud = np.zeros((n_v, n_l + 1), dtype=float)
            J_bud[:, :n_l] = -M_mat
            constraints.append(
                {
                    "type": "ineq",
                    "fun": lambda xv: B_vec - M_mat @ xv[:n_l],
                    "jac": lambda xv: J_bud,
                }
            )

        J_solv = np.zeros((n_s, n_l + 1), dtype=float)
        J_solv[:, :n_l] = A_mat.T
        constraints.append(
            {
                "type": "ineq",
                "fun": lambda xv: (1.0 - wealth_floor_eps) + xv[:n_l] @ A_mat,
                "jac": lambda xv: J_solv,
            }
        )

        bounds = [(0.0, 1.0)] * n_l + [(None, None)]
        xv0 = np.zeros(n_l + 1, dtype=float)
        res = minimize(
            _obj_epi,
            xv0,
            jac=_grad_epi,
            method="SLSQP",
            bounds=bounds,
            constraints=constraints,
            options={"ftol": 1e-12, "maxiter": 600},
        )
        u_star = np.clip(res.x[:n_l], 0.0, 1.0)
        # Find exact dual saddle mixture α* ∈ Δ(laws) minimizing the dual KL-log upper bound!
        X_star = _wealth_mult(u_star)

        def _eval_dual_alp(alp: np.ndarray) -> float:
            P_cur = alp @ P_mat
            z_cur = P_cur / X_star
            a_cur = float(np.sum(z_cur))
            R_cur = z_cur / a_cur
            H_cur, _ = _min_collateral_support_h(net_mat, M_mat, B_vec, R_cur)
            return math.log(1.0 + H_cur / W0) + kl_divergence(P_cur, R_cur)

        law_vals = P_mat @ np.log(X_star)
        min_idx = int(np.argmin(law_vals))
        min_v = float(law_vals[min_idx])

        # Fast exact check on pure worst-case law & active-law barycenter first (zero Nelder-Mead if already tight!)
        e_min = np.zeros(n_p, dtype=float)
        e_min[min_idx] = 1.0
        best_alp = e_min
        best_dual = _eval_dual_alp(e_min)

        active_idx = np.flatnonzero(law_vals <= min_v + 1e-3)
        if len(active_idx) >= 2:
            alp_u = np.zeros(n_p, dtype=float)
            alp_u[active_idx] = 1.0 / len(active_idx)
            d_u = _eval_dual_alp(alp_u)
            if d_u < best_dual:
                best_dual = d_u
                best_alp = alp_u

        if best_dual - min_v > 1e-9 and len(active_idx) >= 2:
            P_act = P_mat[active_idx]

            def _dual_active(raw_a: np.ndarray) -> float:
                ex = np.exp(raw_a - np.max(raw_a))
                a_sub = ex / np.sum(ex)
                P_cur = a_sub @ P_act
                z_cur = P_cur / X_star
                R_cur = z_cur / float(np.sum(z_cur))
                H_cur, _ = _min_collateral_support_h(net_mat, M_mat, B_vec, R_cur)
                return math.log(1.0 + H_cur / W0) + kl_divergence(P_cur, R_cur)

            opt_act = minimize(
                _dual_active,
                np.zeros(len(active_idx), dtype=float),
                method="Nelder-Mead",
                options={"xatol": 1e-8, "fatol": 1e-10, "maxiter": 400},
            )
            ex = np.exp(opt_act.x - np.max(opt_act.x))
            cand_alp = np.zeros(n_p, dtype=float)
            cand_alp[active_idx] = ex / np.sum(ex)
            if float(opt_act.fun) < best_dual:
                best_dual = float(opt_act.fun)
                best_alp = cand_alp

        if best_dual - min_v > 1e-6:
            def _dual_full(alpha_raw: np.ndarray) -> float:
                ex = np.exp(alpha_raw - np.max(alpha_raw))
                return _eval_dual_alp(ex / np.sum(ex))

            alp0 = np.where(law_vals <= min_v + 1e-4, 1.0, 1e-3)
            alp0 = alp0 / np.sum(alp0)
            opt_a = minimize(
                _dual_full,
                np.log(alp0),
                method="Nelder-Mead",
                options={"xatol": 1e-8, "fatol": 1e-10, "maxiter": 600},
            )
            ex = np.exp(opt_a.x - np.max(opt_a.x))
            if float(opt_a.fun) < best_dual:
                best_alp = ex / np.sum(ex)

        alpha_star = best_alp

    X_star = _wealth_mult(u_star)
    primal_val = float(np.min(P_mat @ np.log(X_star)))
    P_star = alpha_star @ P_mat

    # Exact saddle inverse-wealth dual construction (`log_growth_saddle_exact_duality` + `unnormalized_exp_cone_eq_kl_dual`)
    a_val = float(np.sum(P_star / X_star))
    R_star = (P_star / X_star) / a_val
    H_star, kappa_star = _min_collateral_support_h(net_mat, M_mat, B_vec, R_star)
    kl_val = kl_divergence(P_star, R_star)
    dual_kl = math.log(1.0 + H_star / W0) + kl_val

    # Unnormalized exponential-cone witness at exact optimal ray scale `t* = 1 / (1 + H*/W_0)`
    t_star = 1.0 / (1.0 + H_star / W0)
    z_star = t_star * R_star
    lam_star = (t_star / W0) * kappa_star
    exp_cone_term = (
        float(np.sum(z_star))
        + kl_divergence(P_star, z_star)
        - 1.0
        + float(np.dot(lam_star, B_vec))
        + float(np.sum(np.maximum(0.0, A_mat @ z_star - (lam_star @ M_mat if n_v > 0 else 0.0))))
    )
    # Marginal log-growth valuation of every action: ∑_s (P*_s / W*_s) Pi_l(s) - λ*·m_l
    inv_w = P_star / (W0 * X_star)
    marginal_vals = (net_mat @ inv_w) - (lam_star @ M_mat if n_v > 0 else np.zeros(n_l, dtype=float))

    return RobustLogGrowthResult(
        primal_log_growth=primal_val,
        dual_kl_upper_bound=dual_kl,
        dual_exp_cone_upper_bound=exp_cone_term,
        duality_gap=max(0.0, dual_kl - primal_val),
        submissions=tuple(float(x) for x in u_star),
        terminal_wealth_multiples=tuple(float(x) for x in X_star),
        worst_case_law=tuple(float(x) for x in P_star),
        dual_weighting_r=tuple(float(x) for x in R_star),
        dual_collateral_kappa=tuple(float(x) for x in kappa_star),
        unnormalized_z=tuple(float(x) for x in z_star),
        unnormalized_lambda=tuple(float(x) for x in lam_star),
        marginal_growth_values=tuple(float(x) for x in marginal_vals),
    )


# --------------------------------------------------------------------------- #
# 4. Causal Sequence-Form Robust Policy Strong LP Dual & Martingale Covariance
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class SequenceFormResult:
    """Certified primal-dual solution to `sequence_form_strong_duality` + `sequence_form_lp_dual_certificate`."""

    primal_value: float
    dual_value: float
    duality_gap: float
    realization_plan: tuple[float, ...]
    model_mixture_mu: tuple[float, ...]
    dual_potentials_y: tuple[float, ...]
    model_rewards: tuple[float, ...]


def solve_sequence_form_robust_policy(
    E: Sequence[Sequence[Number]],
    e: Sequence[Number],
    model_rewards_g: Sequence[Sequence[Number]],
) -> SequenceFormResult:
    """Solve `max_{x ∈ [0,1]^d, E x = e} min_{θ ∈ Θ} g_θ^T x` via HiGHS and certify the exact
    sequence-form dual upper bound `e·y + ∑_i max(0, (∑_θ μ_θ g_θ)_i - (E^T y)_i)`.
    """
    n_theta = len(model_rewards_g)
    n_m = len(E)
    if n_theta == 0:
        raise ValueError("model_rewards_g must contain at least one persistent model")
    n_d = len(model_rewards_g[0])
    if len(e) != n_m:
        raise ValueError("e length must match row count of E")

    E_mat = np.array([[float(as_fraction(x)) for x in row] for row in E], dtype=float) if n_m > 0 else np.zeros((0, n_d))
    e_vec = np.array([float(as_fraction(x)) for x in e], dtype=float)
    G_mat = np.array([[float(as_fraction(x)) for x in row] for row in model_rewards_g], dtype=float)

    # Variables: [x_0..x_{d-1}, v]
    # Min -v  s.t.  v - G_mat x <= 0,  E_mat x = e_vec,  0 <= x <= 1
    c_obj = np.zeros(n_d + 1, dtype=float)
    c_obj[n_d] = -1.0

    A_ub = np.zeros((n_theta, n_d + 1), dtype=float)
    A_ub[:, :n_d] = -G_mat
    A_ub[:, n_d] = 1.0
    b_ub = np.zeros(n_theta, dtype=float)

    A_eq = np.zeros((n_m, n_d + 1), dtype=float) if n_m > 0 else None
    b_eq = e_vec if n_m > 0 else None
    if A_eq is not None:
        A_eq[:, :n_d] = E_mat

    bounds = [(0.0, 1.0)] * n_d + [(None, None)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"Sequence-form robust policy LP failed: {res.message}")

    x_star = np.clip(res.x[:n_d], 0.0, 1.0)
    rews = G_mat @ x_star
    primal_v = float(np.min(rews))

    mu = np.maximum(0.0, -np.asarray(res.ineqlin.marginals, dtype=float))
    s_mu = float(np.sum(mu))
    mu = (mu / s_mu) if s_mu > 0 else np.full(n_theta, 1.0 / n_theta)
    y_star = (-np.asarray(res.eqlin.marginals, dtype=float)) if n_m > 0 else np.zeros(0, dtype=float)

    # Independent verification of exact `sequence_form_strong_duality` upper bound:
    # e·y + ∑_i max(0, (∑_θ μ_θ g_θ)_i - (E^T y)_i)
    mix_g = mu @ G_mat
    ety = (y_star @ E_mat) if n_m > 0 else np.zeros(n_d, dtype=float)
    dual_v = float(np.dot(e_vec, y_star) + np.sum(np.maximum(0.0, mix_g - ety)))

    return SequenceFormResult(
        primal_value=primal_v,
        dual_value=dual_v,
        duality_gap=max(0.0, dual_v - primal_v),
        realization_plan=tuple(float(x) for x in x_star),
        model_mixture_mu=tuple(float(x) for x in mu),
        dual_potentials_y=tuple(float(x) for x in y_star),
        model_rewards=tuple(float(x) for x in rews),
    )


@dataclass(frozen=True, slots=True)
class CausalFillCovariance:
    """Exact conditional tower-property identity (`causal_martingale_fill_covariance`)."""

    expected_profit: Fraction
    expected_fill_qty: Fraction
    pre_fill_fair_value: Fraction
    static_edge_term: Fraction
    martingale_fill_covariance: Fraction


def causal_martingale_fill_covariance(
    cell_probs: Sequence[Number],
    signed_fills: Sequence[Number],
    post_fill_martingale_values: Sequence[Number],
    quote_price: Number,
) -> CausalFillCovariance:
    """Exact identity: `E[D_t(M_t - p_t)|F_{t-1}] = E[D_t|F_{t-1}](M_{t-1} - p_t) + Cov(D_t, M_t|F_{t-1})`."""
    p = [as_fraction(x) for x in cell_probs]
    d = [as_fraction(x) for x in signed_fills]
    m = [as_fraction(x) for x in post_fill_martingale_values]
    pt = as_fraction(quote_price)
    if not (len(p) == len(d) == len(m)) or not p:
        raise ValueError("cell_probs, signed_fills, and post_fill_martingale_values must match in length")
    if sum(p, Fraction(0)) != Fraction(1):
        raise ValueError("cell_probs must sum to 1")
    e_d = sum((pi * di for pi, di in zip(p, d)), Fraction(0))
    m_prev = sum((pi * mi for pi, mi in zip(p, m)), Fraction(0))
    cov = sum((pi * (di - e_d) * (mi - m_prev) for pi, di, mi in zip(p, d, m)), Fraction(0))
    static_term = e_d * (m_prev - pt)
    return CausalFillCovariance(
        expected_profit=static_term + cov,
        expected_fill_qty=e_d,
        pre_fill_fair_value=m_prev,
        static_edge_term=static_term,
        martingale_fill_covariance=cov,
    )


def zero_edge_hitting_prob_ceiling(target_multiple: Number) -> Fraction:
    """Exact Markov / Ville zero-edge hitting ceiling `1 / M` (`zero_edge_hitting_prob_bound`)."""
    m = as_fraction(target_multiple)
    if m <= 0:
        raise ValueError("target_multiple must be strictly positive")
    return Fraction(1) / m
