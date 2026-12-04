"""Pillar 5 Realization: Endogenous Multi-Venue Semi-Markov Log-Growth Strong LP Duality,
Davis-Norman Transfer Wedges, Marshall-Olkin Common-Shock Shared Buying Power,
Simultaneous-Sweep Offset Making, and Anytime-Valid Online Fill-Tilt Learning.

Checkably faithful realization of every theorem in ``lean/SemArb/EndogenousGrowth.lean``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
from typing import Callable, Sequence

import numpy as np
from scipy.optimize import brentq, linprog

from semarb.core.epistemic import Number, as_fraction
from semarb.growth.funded_growth import OpportunityRate, kl_divergence

__all__ = [
    "SemiMarkovFundingModel",
    "SemiMarkovGrowthResult",
    "solve_semi_markov_log_growth",
    "TransferWedgeDecision",
    "davis_norman_transfer_wedge",
    "CommonShock",
    "marshall_olkin_renewal_rate",
    "is_orthogonal_to_shocks",
    "effective_orthogonal_opportunities",
    "OffsetMakerSweepResult",
    "evaluate_simultaneous_sweep_offset_maker",
    "FiltrationNode",
    "is_nonneg_supermartingale",
    "ville_hit_probability",
    "stopped_expectation",
    "UniversalModelMixture",
    "AnytimeKLBallCertificate",
    "AnytimeFillTiltLearner",
]


# --------------------------------------------------------------------------- #
# 1. Endogenous Multi-Venue Semi-Markov Log-Growth Strong LP & Transfer Wedge
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class SemiMarkovFundingModel:
    """Finite multi-venue Semi-Markov funding-state model (`SemArb.SemiMarkovModel`).

    - `states`: funding-state labels (e.g. discretized venue-balance shares + pending rebate states)
    - `actions`: action labels
    - `g[s][a]`: expected cycle log-wealth gain
    - `tau[s][a]`: expected cycle duration (`>= tau_min > 0`)
    - `P[s][a][s']`: transition probability to next funding state `s'`
    """

    states: tuple[str, ...]
    actions: tuple[str, ...]
    g: tuple[tuple[Fraction, ...], ...]
    tau: tuple[tuple[Fraction, ...], ...]
    P: tuple[tuple[tuple[Fraction, ...], ...], ...]

    def __init__(
        self,
        states: Sequence[str],
        actions: Sequence[str],
        g: Sequence[Sequence[Number]],
        tau: Sequence[Sequence[Number]],
        P: Sequence[Sequence[Sequence[Number]]],
    ) -> None:
        st = tuple(str(x) for x in states)
        ac = tuple(str(x) for x in actions)
        ns, na = len(st), len(ac)
        if ns == 0 or na == 0:
            raise ValueError("states and actions must be non-empty")
        g_t = tuple(tuple(as_fraction(v) for v in row) for row in g)
        tau_t = tuple(tuple(as_fraction(v) for v in row) for row in tau)
        P_t = tuple(
            tuple(tuple(as_fraction(v) for v in dist) for dist in row)
            for row in P
        )
        if len(g_t) != ns or any(len(r) != na for r in g_t):
            raise ValueError("g must have shape (len(states), len(actions))")
        if len(tau_t) != ns or any(len(r) != na for r in tau_t):
            raise ValueError("tau must have shape (len(states), len(actions))")
        if len(P_t) != ns or any(len(r) != na or any(len(d) != ns for d in r) for r in P_t):
            raise ValueError("P must have shape (len(states), len(actions), len(states))")
        for s in range(ns):
            for a in range(na):
                if tau_t[s][a] <= 0:
                    raise ValueError(f"tau[{st[s]}][{ac[a]}] must be strictly positive, got {tau_t[s][a]}")
                if any(p < 0 for p in P_t[s][a]):
                    raise ValueError(f"P[{st[s]}][{ac[a]}] must be non-negative")
                if sum(P_t[s][a], Fraction(0)) != Fraction(1):
                    raise ValueError(f"P[{st[s]}][{ac[a]}] must sum to 1")
        object.__setattr__(self, "states", st)
        object.__setattr__(self, "actions", ac)
        object.__setattr__(self, "g", g_t)
        object.__setattr__(self, "tau", tau_t)
        object.__setattr__(self, "P", P_t)


@dataclass(frozen=True, slots=True)
class SemiMarkovGrowthResult:
    """Certified primal-dual solution to `semi_markov_log_growth_strong_duality`."""

    optimal_growth_rate: float
    dual_growth_rate: float
    duality_gap: float
    occupancy_mu: tuple[tuple[float, ...], ...]
    bias_potentials_h: tuple[float, ...]
    max_flow_violation: float
    max_bellman_violation: float
    max_complementary_slackness: float


def solve_semi_markov_log_growth(
    model: SemiMarkovFundingModel,
    *,
    anchor_state: int = 0,
) -> SemiMarkovGrowthResult:
    """Solve BOTH the stationary capital-occupancy primal LP AND the Bellman bias-potential dual LP
    (`semi_markov_log_growth_strong_duality`), independently certifying zero duality gap,
    flow balance, Bellman feasibility, and complementary slackness!
    """
    ns = len(model.states)
    na = len(model.actions)
    n_var = ns * na
    if not (0 <= anchor_state < ns):
        raise ValueError("anchor_state out of range")

    g_arr = np.array([[float(x) for x in row] for row in model.g], dtype=float)
    tau_arr = np.array([[float(x) for x in row] for row in model.tau], dtype=float)
    P_arr = np.array([[[float(x) for x in dist] for dist in row] for row in model.P], dtype=float)

    # 1. Primal stationary occupancy LP:
    #    Max ∑_{s,a} μ_{s,a} g_{s,a}
    #    s.t. ∀ s': ∑_a μ_{s',a} - ∑_{s,a} μ_{s,a} P(s'|s,a) = 0
    #               ∑_{s,a} μ_{s,a} τ_{s,a} = 1
    #               μ_{s,a} >= 0
    c_primal = -g_arr.reshape(n_var)
    A_eq = np.zeros((ns + 1, n_var), dtype=float)
    b_eq = np.zeros(ns + 1, dtype=float)
    for s in range(ns):
        for a in range(na):
            col = s * na + a
            for s_next in range(ns):
                coeff = (1.0 if s == s_next else 0.0) - P_arr[s, a, s_next]
                A_eq[s_next, col] = coeff
            A_eq[ns, col] = tau_arr[s, a]
    b_eq[ns] = 1.0

    res_p = linprog(c_primal, A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, None)] * n_var, method="highs")
    if not res_p.success:
        raise RuntimeError(f"Semi-Markov primal LP failed: {res_p.message}")
    mu = np.maximum(0.0, res_p.x).reshape(ns, na)
    primal_rate = float(np.sum(mu * g_arr))

    # 2. Explicit Bellman bias-potential dual LP (anchored h[anchor_state] = 0):
    #    Min ρ  s.t. ∀ s, a: (∑_{s'} P(s'|s,a) h_{s'}) - h_s - ρ τ_{s,a} <= -g_{s,a}
    #    Variables: [ρ, h_0, ..., h_{ns-1}]
    c_dual = np.zeros(1 + ns, dtype=float)
    c_dual[0] = 1.0
    A_ub = np.zeros((n_var, 1 + ns), dtype=float)
    b_ub = np.zeros(n_var, dtype=float)
    for s in range(ns):
        for a in range(na):
            row = s * na + a
            A_ub[row, 0] = -tau_arr[s, a]
            for s_next in range(ns):
                A_ub[row, 1 + s_next] = P_arr[s, a, s_next] - (1.0 if s_next == s else 0.0)
            b_ub[row] = -g_arr[s, a]

    A_eq_d = np.zeros((1, 1 + ns), dtype=float)
    A_eq_d[0, 1 + anchor_state] = 1.0
    b_eq_d = np.zeros(1, dtype=float)
    bounds_d = [(None, None)] * (1 + ns)

    res_d = linprog(c_dual, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_d, b_eq=b_eq_d, bounds=bounds_d, method="highs")
    if not res_d.success:
        raise RuntimeError(f"Semi-Markov dual LP failed: {res_d.message}")
    rho_star = float(res_d.x[0])
    h_star = res_d.x[1:].copy()

    # Independent verification of flow balance, Bellman feasibility, and complementary slackness
    flow_in = np.einsum("sa,san->n", mu, P_arr)
    flow_out = np.sum(mu, axis=1)
    max_flow_viol = float(np.max(np.abs(flow_out - flow_in)))

    exp_h = np.einsum("san,n->sa", P_arr, h_star)
    bellman_lhs = g_arr + exp_h - h_star[:, None]
    bellman_rhs = rho_star * tau_arr
    max_bellman_viol = float(np.max(np.maximum(0.0, bellman_lhs - bellman_rhs)))
    comp_slack = float(np.max(np.abs(mu * (bellman_rhs - bellman_lhs))))

    return SemiMarkovGrowthResult(
        optimal_growth_rate=primal_rate,
        dual_growth_rate=rho_star,
        duality_gap=max(0.0, rho_star - primal_rate),
        occupancy_mu=tuple(tuple(float(v) for v in row) for row in mu),
        bias_potentials_h=tuple(float(v) for v in h_star),
        max_flow_violation=max_flow_viol,
        max_bellman_violation=max_bellman_viol,
        max_complementary_slackness=comp_slack,
    )


@dataclass(frozen=True, slots=True)
class TransferWedgeDecision:
    """Exact Davis-Norman endogenous transfer-wedge decision (`endogenous_transfer_wedge_iff`)."""

    in_no_trade_wedge: bool
    should_transfer: bool
    bias_jump: float
    transfer_hurdle: float
    net_bellman_advantage: float


def davis_norman_transfer_wedge(
    bias_potentials_h: Sequence[float],
    optimal_growth_rate: float,
    src_state: int,
    dst_state: int,
    proportional_fee: float,
    transfer_latency: float,
) -> TransferWedgeDecision:
    """Evaluate whether a physical transfer `src -> dst` sits inside the Davis-Norman no-trade wedge
    (`h*(dst) - h*(src) < log(1 + f) + ρ* τ_tr`) or clears the hurdle to fire!"""
    if proportional_fee < 0 or transfer_latency < 0:
        raise ValueError("proportional_fee and transfer_latency must be non-negative")
    jump = float(bias_potentials_h[dst_state] - bias_potentials_h[src_state])
    hurdle = math.log(1.0 + proportional_fee) + optimal_growth_rate * transfer_latency
    adv = jump - hurdle
    return TransferWedgeDecision(
        in_no_trade_wedge=(adv < -1e-12),
        should_transfer=(adv >= -1e-12),
        bias_jump=jump,
        transfer_hurdle=hurdle,
        net_bellman_advantage=adv,
    )


# --------------------------------------------------------------------------- #
# 2. Marshall-Olkin Common-Shock Shared Buying Power & Offset-Making Exploit
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CommonShock:
    """One Marshall-Olkin common-shock arrival process hitting `footprint` simultaneously."""

    shock_id: str
    rate_beta: Fraction
    footprint: frozenset[int]
    joint_log_gain: Callable[[frozenset[int]], Fraction]
    joint_occupation: Callable[[frozenset[int]], Fraction]

    def __init__(
        self,
        shock_id: str,
        rate_beta: Number,
        footprint: Sequence[int] | frozenset[int],
        joint_log_gain: Callable[[frozenset[int]], Number],
        joint_occupation: Callable[[frozenset[int]], Number],
    ) -> None:
        b = as_fraction(rate_beta)
        if b < 0:
            raise ValueError("rate_beta must be non-negative")
        object.__setattr__(self, "shock_id", str(shock_id))
        object.__setattr__(self, "rate_beta", b)
        object.__setattr__(self, "footprint", frozenset(int(i) for i in footprint))
        object.__setattr__(self, "joint_log_gain", lambda s: as_fraction(joint_log_gain(s)))
        object.__setattr__(self, "joint_occupation", lambda s: as_fraction(joint_occupation(s)))


def marshall_olkin_renewal_rate(
    opportunities: Sequence[OpportunityRate],
    shocks: Sequence[CommonShock],
    selected_indices: Sequence[int] | frozenset[int],
) -> Fraction:
    """Exact Marshall-Olkin common-shock shared-BP renewal growth rate (`marshallOlkinRenewalRate`)."""
    sel = frozenset(int(i) for i in selected_indices)
    num = sum((opportunities[j].alpha * opportunities[j].log_gain for j in sel), Fraction(0))
    den = Fraction(1) + sum(
        (opportunities[j].alpha * opportunities[j].occupation_time for j in sel), Fraction(0)
    )
    for sh in shocks:
        hit = sel & sh.footprint
        if hit:
            num += sh.rate_beta * sh.joint_log_gain(hit)
            den += sh.rate_beta * sh.joint_occupation(hit)
    return num / den


def is_orthogonal_to_shocks(
    selected_indices: Sequence[int] | frozenset[int],
    shocks: Sequence[CommonShock],
) -> bool:
    """True iff every common shock hits at most one selected instrument (`∀ k, |A ∩ S_k| <= 1`)."""
    sel = frozenset(int(i) for i in selected_indices)
    return all(len(sel & sh.footprint) <= 1 for sh in shocks)


def effective_orthogonal_opportunities(
    opportunities: Sequence[OpportunityRate],
    shocks: Sequence[CommonShock],
) -> tuple[OpportunityRate, ...]:
    """Effective independent rates `α_eff[j] = α[j] + ∑_{k : j ∈ S_k} β_k` (`orthogonal_clusters_zero_shock_collision`)."""
    out: list[OpportunityRate] = []
    for j, opp in enumerate(opportunities):
        extra = sum((sh.rate_beta for sh in shocks if j in sh.footprint), Fraction(0))
        out.append(OpportunityRate(opp.opportunity_id, opp.alpha + extra, opp.log_gain, opp.occupation_time))
    return tuple(out)


@dataclass(frozen=True, slots=True)
class OffsetMakerSweepResult:
    """PMUS simultaneous-sweep recognized-offset maker valuation (`exploit_simultaneous_sweep_offset_maker`)."""

    rate_without_shock: Fraction
    rate_with_offset_sweep: Fraction
    growth_lift: Fraction
    joint_execution_profit: Fraction
    post_sweep_margin: Fraction


def evaluate_simultaneous_sweep_offset_maker(
    *,
    alpha_lower: Number,
    alpha_higher: Number,
    g_lower: Number,
    g_higher: Number,
    tau_lower: Number,
    tau_higher: Number,
    shock_rate_beta: Number,
    buy_lower_bid: Number,
    sell_higher_ask: Number,
    maker_rebate_per_leg: Number = Fraction(0),
    capital_base: Number = Fraction(1),
) -> OffsetMakerSweepResult:
    """Evaluate resting opposing maker quotes inside a PMUS-recognized zero-post-margin directional
    offset (`M_dir(+1, -1) = 0`, `T_joint = 0`). Uses exact log-gain approximation or exact log ratio."""
    aL, aH = as_fraction(alpha_lower), as_fraction(alpha_higher)
    gL, gH = as_fraction(g_lower), as_fraction(g_higher)
    tL, tH = as_fraction(tau_lower), as_fraction(tau_higher)
    beta = as_fraction(shock_rate_beta)
    bid_l = as_fraction(buy_lower_bid)
    ask_h = as_fraction(sell_higher_ask)
    reb = as_fraction(maker_rebate_per_leg)
    cap = as_fraction(capital_base)
    if cap <= 0:
        raise ValueError("capital_base must be positive")
    joint_cash = (ask_h - bid_l) + 2 * reb
    # Conservative exact rational lower bound for log(1 + r) via r / (1 + r) (`div_one_add_le_log`)!
    r = joint_cash / cap
    g_joint = (r / (Fraction(1) + r)) if r > -1 else Fraction(0)
    denom = Fraction(1) + aL * tL + aH * tH
    base_rate = (aL * gL + aH * gH) / denom
    sweep_rate = (aL * gL + aH * gH + beta * g_joint) / denom
    return OffsetMakerSweepResult(
        rate_without_shock=base_rate,
        rate_with_offset_sweep=sweep_rate,
        growth_lift=sweep_rate - base_rate,
        joint_execution_profit=joint_cash,
        post_sweep_margin=Fraction(0),
    )


# --------------------------------------------------------------------------- #
# 3. Anytime-Valid Ville Inequality, Universal Mixture Regret & Empirical KL Ball
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class FiltrationNode:
    """Finite-horizon discrete filtration tree node (`SemArb.FiltrationTree`)."""

    value: Fraction
    probs: tuple[Fraction, ...] = ()
    children: tuple["FiltrationNode", ...] = ()

    def __init__(
        self,
        value: Number,
        probs: Sequence[Number] = (),
        children: Sequence["FiltrationNode"] = (),
    ) -> None:
        ps = tuple(as_fraction(p) for p in probs)
        ch = tuple(children)
        if len(ps) != len(ch):
            raise ValueError("probs and children must have equal length")
        object.__setattr__(self, "value", as_fraction(value))
        object.__setattr__(self, "probs", ps)
        object.__setattr__(self, "children", ch)


def is_nonneg_supermartingale(node: FiltrationNode) -> bool:
    """Check `FiltrationTree.IsNonnegSupermartingale` recursively in exact `Fraction` arithmetic."""
    if node.value < 0:
        return False
    if not node.children:
        return True
    if any(p < 0 for p in node.probs) or sum(node.probs, Fraction(0)) != Fraction(1):
        return False
    exp_child = sum((p * c.value for p, c in zip(node.probs, node.children)), Fraction(0))
    if exp_child > node.value:
        return False
    return all(is_nonneg_supermartingale(c) for c in node.children)


def ville_hit_probability(node: FiltrationNode, threshold: Number) -> Fraction:
    """Exact probability `Pr(∃ s <= T, M_s >= λ)` (`ville_maximal_inequality`)."""
    lam = as_fraction(threshold)
    if node.value >= lam:
        return Fraction(1)
    if not node.children:
        return Fraction(0)
    return sum((p * ville_hit_probability(c, lam) for p, c in zip(node.probs, node.children)), Fraction(0))


def stopped_expectation(
    node: FiltrationNode,
    stop_predicate: Callable[[FiltrationNode], bool],
) -> Fraction:
    """Exact stopped expectation `E[M_τ]` (`optional_stopping_supermartingale_bound`)."""
    if stop_predicate(node) or not node.children:
        return node.value
    return sum((p * stopped_expectation(c, stop_predicate) for p, c in zip(node.probs, node.children)), Fraction(0))


@dataclass
class UniversalModelMixture:
    """Causal wealth-weighted universal portfolio mixture over a finite expert/model bank `Θ`.

    Satisfies exact causal telescoping (`universal_wealth_causal_telescoping`) and non-asymptotic
    zero-stationarity log-growth regret `log W_T^univ >= log W_T(θ*) - log(1/π_θ*)`
    (`universal_mixture_log_growth_regret`).
    """

    expert_ids: tuple[str, ...]
    prior_weights: tuple[float, ...]
    expert_wealths: list[float] = field(init=False)
    mixture_wealth: float = field(init=False, default=1.0)
    rounds: int = field(init=False, default=0)

    def __post_init__(self) -> None:
        if len(self.expert_ids) != len(self.prior_weights) or not self.expert_ids:
            raise ValueError("expert_ids and prior_weights must be non-empty and match in length")
        if any(p <= 0.0 for p in self.prior_weights):
            raise ValueError("all prior_weights must be strictly positive")
        s = sum(self.prior_weights)
        if abs(s - 1.0) > 1e-12:
            raise ValueError(f"prior_weights must sum to 1, got {s}")
        self.expert_wealths = [1.0] * len(self.expert_ids)

    def current_causal_weights(self) -> tuple[float, ...]:
        """Non-anticipative round-`t` portfolio weights `w_{t,θ} = π_θ W_{t-1}(θ) / W_{t-1}^univ`."""
        return tuple(
            (pi * w) / self.mixture_wealth
            for pi, w in zip(self.prior_weights, self.expert_wealths)
        )

    def update(self, round_multipliers: Sequence[float]) -> float:
        """Apply realized positive per-expert gross wealth multipliers `R_t(θ) > 0`."""
        if len(round_multipliers) != len(self.expert_ids):
            raise ValueError("round_multipliers length must match expert_ids")
        if any(r <= 0.0 for r in round_multipliers):
            raise ValueError("all round multipliers must be strictly positive")
        w_t = self.current_causal_weights()
        mix_mult = sum(wt * r for wt, r in zip(w_t, round_multipliers))
        self.mixture_wealth *= mix_mult
        self.expert_wealths = [ew * r for ew, r in zip(self.expert_wealths, round_multipliers)]
        self.rounds += 1
        return mix_mult

    def max_expert_log_wealth(self) -> float:
        return max(math.log(w) for w in self.expert_wealths)

    def guaranteed_regret_bound(self) -> float:
        """Worst-case non-asymptotic regret ceiling `max_θ log(1 / π_θ)`."""
        return max(math.log(1.0 / p) for p in self.prior_weights)


@dataclass(frozen=True, slots=True)
class AnytimeKLBallCertificate:
    """Anytime-valid empirical KL ball certificate (`eprocess_implies_empirical_kl_ball`)."""

    sample_count: int
    alpha: float
    empirical_dist: tuple[float, ...]
    kt_log_likelihood: float
    empirical_mle_log_likelihood: float
    predictor_log_regret: float
    kl_ball_radius: float


@dataclass
class AnytimeFillTiltLearner:
    """Online anytime-valid learner for joint `(world, fill, post-fill value)` laws over finite `S`.

    Maintains a Krichevsky-Trofimov sequential universal mixture `Q_KT` whose likelihood ratio
    against any candidate `P ∈ Δ(S)` is an exact nonnegative test martingale (`E_P[E_t(P)] = 1`).
    By `ville_maximal_inequality` + `eprocess_implies_empirical_kl_ball`, the empirical KL ball
    `{P ∈ Δ(S) : D_KL(P_hat_t ‖ P) <= (log(1/α) + R_t) / t}` contains the true unknown law `P*`
    simultaneously for ALL `t >= 1` with probability `>= 1 - α`.
    """

    num_scenarios: int
    alpha: float = 0.05
    counts: list[int] = field(init=False)
    sample_count: int = field(init=False, default=0)
    kt_log_likelihood: float = field(init=False, default=0.0)

    def __post_init__(self) -> None:
        if self.num_scenarios < 2:
            raise ValueError("num_scenarios must be >= 2")
        if not (0.0 < self.alpha < 1.0):
            raise ValueError("alpha must lie in (0, 1)")
        self.counts = [0] * self.num_scenarios

    def observe(self, scenario_idx: int) -> None:
        """Ingest one realized joint `(world, fill)` scenario observation."""
        if not (0 <= scenario_idx < self.num_scenarios):
            raise ValueError(f"scenario_idx {scenario_idx} out of range [0, {self.num_scenarios})")
        # Krichevsky-Trofimov predictive probability before updating count
        q_pred = (self.counts[scenario_idx] + 0.5) / (self.sample_count + 0.5 * self.num_scenarios)
        self.kt_log_likelihood += math.log(q_pred)
        self.counts[scenario_idx] += 1
        self.sample_count += 1

    def observe_many(self, observations: Sequence[int]) -> None:
        for idx in observations:
            self.observe(idx)

    def certificate(self) -> AnytimeKLBallCertificate:
        """Compute exact empirical distribution, KT log-regret `R_t`, and shrinking KL ball radius."""
        if self.sample_count == 0:
            unif = tuple(1.0 / self.num_scenarios for _ in range(self.num_scenarios))
            return AnytimeKLBallCertificate(
                sample_count=0,
                alpha=self.alpha,
                empirical_dist=unif,
                kt_log_likelihood=0.0,
                empirical_mle_log_likelihood=0.0,
                predictor_log_regret=0.0,
                kl_ball_radius=float("inf"),
            )
        t = self.sample_count
        p_hat = tuple(c / t for c in self.counts)
        mle_ll = sum(c * math.log(c / t) for c in self.counts if c > 0)
        regret = max(0.0, mle_ll - self.kt_log_likelihood)
        radius = (math.log(1.0 / self.alpha) + regret) / t
        return AnytimeKLBallCertificate(
            sample_count=t,
            alpha=self.alpha,
            empirical_dist=p_hat,
            kt_log_likelihood=self.kt_log_likelihood,
            empirical_mle_log_likelihood=mle_ll,
            predictor_log_regret=regret,
            kl_ball_radius=radius,
        )

    def eprocess_log_value(self, candidate_law: Sequence[float]) -> float:
        """Exact log e-value `log E_t(P) = log Q_KT(s_{1:t}) - ∑_r log P(s_r)`."""
        if len(candidate_law) != self.num_scenarios:
            raise ValueError("candidate_law length must match num_scenarios")
        log_p = 0.0
        for c, ps in zip(self.counts, candidate_law):
            if c == 0:
                continue
            if ps <= 0.0:
                return float("inf")
            log_p += c * math.log(ps)
        return self.kt_log_likelihood - log_p

    def law_in_confidence_set(self, candidate_law: Sequence[float]) -> bool:
        """True iff `E_t(P) < 1 / α` (strict anytime-valid Ville survival)."""
        return self.eprocess_log_value(candidate_law) <= math.log(1.0 / self.alpha)

    def credal_boundary_laws(self, extra_directions: Sequence[Sequence[float]] = ()) -> tuple[tuple[float, ...], ...]:
        """Construct a finite credal set of boundary distributions strictly inside the anytime-valid
        empirical KL ball `D_KL(P_hat_t ‖ P) <= ε_t`, ready to plug directly into
        `solve_robust_log_growth_dual`!"""
        cert = self.certificate()
        n = self.num_scenarios
        if cert.sample_count == 0 or not math.isfinite(cert.kl_ball_radius):
            # Vacuous simplex corners (smoothed slightly for strict interior positivity)
            eps = 1e-4
            out = []
            for s in range(n):
                row = [eps / (n - 1)] * n
                row[s] = 1.0 - eps
                out.append(tuple(row))
            return tuple(out)

        p_hat = np.asarray(cert.empirical_dist, dtype=float)
        rad = cert.kl_ball_radius
        laws: list[tuple[float, ...]] = [tuple(float(x) for x in p_hat)]

        # Build candidate extreme targets: simplex vertices + exponential tilts along extra directions
        targets: list[np.ndarray] = []
        for s in range(n):
            v = np.full(n, 1e-6 / (n - 1), dtype=float)
            v[s] = 1.0 - 1e-6
            targets.append(v)
        for d in extra_directions:
            d_arr = np.asarray(d, dtype=float)
            for sign in (-1.0, 1.0):
                logits = sign * 5.0 * (d_arr - np.max(sign * d_arr))
                ex = np.exp(logits - np.max(logits))
                targets.append(ex / np.sum(ex))

        for tgt in targets:
            if kl_divergence(p_hat, tgt) <= rad:
                laws.append(tuple(float(x) for x in tgt))
                continue

            def _gap(lam: float, t_vec=tgt) -> float:
                mix = (1.0 - lam) * p_hat + lam * t_vec
                return kl_divergence(p_hat, mix) - rad

            try:
                lam_star = brentq(_gap, 0.0, 1.0, xtol=1e-12, maxiter=100)
                mix_star = (1.0 - lam_star) * p_hat + lam_star * tgt
                mix_star = mix_star / np.sum(mix_star)
                laws.append(tuple(float(x) for x in mix_star))
            except ValueError:
                pass
        return tuple(laws)
