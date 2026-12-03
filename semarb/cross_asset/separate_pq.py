"""Separate-(P, Q) Cross-Asset Option-Chain, Perp & Event-Market Risk-Transfer Engine (Wave 3B).

Directly formalizes and executes the Stage 10–11 imprecise-probability & cross-asset
breakthroughs inside ``semarb``'s exact verification discipline:

1. **Strict Measure Separation (`mean_es_exact`):**
   Evaluates physical expected P&L, full Expected Shortfall, centered Expected
   Shortfall ``ES_P(ell - E_P[ell])``, and Mean–ES ``rho_eta(ell; P)`` in exact
   rationals without ever silently imposing ``Q = P``.
2. **Model-Free Option-Chain ES Upper Bound (`model_free_option_es_bound`):**
   Given observed put quotes ``(K_m, P_fwd(K_m))`` and Radon–Nikodym ceiling
   ``||dP/dQ||_inf <= lambda_bar``, certifies the nonparametric upper bound
   ``ES_alpha^P(S_0 - S_T) <= min_m { (S_0 - K_m) + (lambda_bar / beta) * P_fwd(K_m) }``
   in exact ``Fraction``s — zero Black–Scholes assumptions.
3. **Floor-Free Forward-Centered Binomial Tree & Adapted Dated American Snell Tree:**
   - ``forward_centered_binomial_put`` removes artificial CRR volatility floors via
     direct ``exp`` nodes (``-K * expm1(...)``) + coherent continuous-American
     zero-volatility boundary ``P_hat_N = max(P_grid, P_0^cont)``.
   - ``adapted_snell_american_put`` enforces nonanticipation before an event
     revelation time ``t_reveal > 0`` (eliminating the clairvoyant-exercise bias
     of averaging per-world American trees).
   - ``survival_deadline_odds`` computes exact survival updating
     ``Q(event | tau > t) = q*(1 - F(t)) / (1 - q*F(t))`` for deadline ladders.
4. **Separated-Measure Saddle-Point & Finite-Depth Conjugate Tier-2 Hedge Optimizer
   (`solve_separated_pq_hedge`):**
   Optimizes multi-instrument hedges over finite-depth order books ``C(h)`` under
   separate physical/pricing credal sets ``(P, Q) in P_set x Q_set`` with exact
   finite-depth conjugate dual upper certificate ``ES_P*(X*) - u^T X* + C*(H^T u)``.
5. **PQD Lower-Bound Theorem & Exact O(n_M log n_X) Product-Profile Integration
   (`pqd_continuous_mark_es_gain`):**
   Computes exact conditional-independence ES improvement (the sharp conservative
   floor over all Positively Quadrant Dependent escalation couplings) for both
   binary expiry settlement and continuous pre-settlement marks ``V_H in [0, 1]``,
   eliminating finite-permutation concavity bias!
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import time
from typing import Sequence

import numpy as np

from semarb.core.clash_duality import OrderBookLadder
from semarb.core.epistemic import Number, as_fraction
from semarb.core.exact_lp import LPStatus, StandardFormLP, check_solution, solve as solve_exact_lp


@dataclass(frozen=True, slots=True)
class MeanESReport:
    """Exact rational physical risk decomposition (never conflating full ES with centered ES)."""

    expected_loss: Fraction
    expected_pnl: Fraction
    full_es: Fraction
    centered_es: Fraction
    mean_es: Fraction  # (1 - eta) * E[loss] + eta * full_es
    var_threshold: Fraction
    tail_weights: tuple[Fraction, ...]  # Exact dual tail weights r in R_{beta, 1}(P)


def mean_es_exact(
    losses: Sequence[Number],
    probs: Sequence[Number],
    *,
    beta: Number = Fraction(1, 20),
    eta: Number = Fraction(1),
) -> MeanESReport:
    """Compute exact rational Expected Loss, full ES, centered ES, and Mean–ES ``rho_eta``.

    Uses exact descending loss sorting to construct the Rockafellar–Uryasev optimal
    tail allocation ``r_w in [0, p_w / beta]`` with ``sum r_w = 1`` in ``O(n log n)``
    with zero floating-point rounding!
    """
    ls = tuple(as_fraction(x) for x in losses)
    ps = tuple(as_fraction(p) for p in probs)
    b = as_fraction(beta)
    e = as_fraction(eta)
    if len(ls) != len(ps) or not ls:
        raise ValueError("losses and probs must be non-empty and equal length")
    if any(p < 0 for p in ps) or sum(ps, Fraction(0)) != 1:
        raise ValueError("probs must be non-negative Fractions summing to 1")
    if not (0 < b <= 1):
        raise ValueError("tail level beta = 1 - alpha must lie in (0, 1]")
    if not (0 <= e <= 1):
        raise ValueError("eta must lie in [0, 1]")

    exp_loss = sum((p * l for p, l in zip(ps, ls)), Fraction(0))
    order = sorted(range(len(ls)), key=lambda i: (-ls[i], i))
    tail_weights = [Fraction(0)] * len(ls)
    rem_mass = b
    var_t = ls[order[0]]
    for idx in order:
        if rem_mass <= 0:
            break
        p_i = ps[idx]
        if p_i <= 0:
            continue
        take = min(p_i, rem_mass)
        tail_weights[idx] = take / b
        rem_mass -= take
        var_t = ls[idx]

    full_es = sum((r * l for r, l in zip(tail_weights, ls)), Fraction(0))
    centered_es = full_es - exp_loss
    mean_es_val = (Fraction(1) - e) * exp_loss + e * full_es
    return MeanESReport(
        expected_loss=exp_loss,
        expected_pnl=-exp_loss,
        full_es=full_es,
        centered_es=centered_es,
        mean_es=mean_es_val,
        var_threshold=var_t,
        tail_weights=tuple(tail_weights),
    )


# --------------------------------------------------------------------------- #
# Model-Free Option-Chain ES Upper Bound (Stage 11 Contribution 11.1)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class OptionQuote:
    """One observed European / forward-equivalent put quote at strike ``K``."""

    strike: Fraction
    forward_put_price: Fraction  # Undiscounted forward put price E_Q[(K - S_T)_+] = P_0 / d_T
    bid: Fraction | None = None
    ask: Fraction | None = None

    def __init__(
        self,
        strike: Number,
        forward_put_price: Number,
        *,
        bid: Number | None = None,
        ask: Number | None = None,
    ) -> None:
        k = as_fraction(strike)
        p = as_fraction(forward_put_price)
        if k < 0 or p < 0:
            raise ValueError("strike and forward_put_price must be non-negative")
        object.__setattr__(self, "strike", k)
        object.__setattr__(self, "forward_put_price", p)
        object.__setattr__(self, "bid", None if bid is None else as_fraction(bid))
        object.__setattr__(self, "ask", None if ask is None else as_fraction(ask))


@dataclass(frozen=True, slots=True)
class OptionChainESBound:
    """Exact nonparametric model-free ES upper bound derived from an observed put strip."""

    spot: Fraction
    beta: Fraction
    lambda_bar: Fraction
    upper_bound_per_share: Fraction
    binding_strike: Fraction
    binding_forward_put: Fraction
    per_strike_bounds: tuple[tuple[Fraction, Fraction], ...]


def model_free_option_es_bound(
    spot: Number,
    put_quotes: Sequence[OptionQuote],
    *,
    beta: Number = Fraction(1, 20),
    lambda_bar: Number = Fraction(1),
) -> OptionChainESBound:
    """Compute exact model-free upper bound on ``ES_{1-beta}^P(S_0 - S_T)`` from observed put prices.

    Under any physical law ``P`` satisfying ``dP/dQ <= lambda_bar``:
      ``ES_{1-beta}^P(S_0 - S_T) <= min_m { (S_0 - K_m) + (lambda_bar / beta) * P_fwd(K_m) }``.
    Pure exact ``Fraction`` arithmetic — zero Black–Scholes or jump-law assumptions!
    """
    s0 = as_fraction(spot)
    b = as_fraction(beta)
    lam = as_fraction(lambda_bar)
    if s0 <= 0 or not (0 < b <= 1) or lam <= 0:
        raise ValueError("spot > 0, beta in (0, 1], and lambda_bar > 0 required")
    if not put_quotes:
        raise ValueError("at least one put quote is required")

    scale = lam / b
    per_strike: list[tuple[Fraction, Fraction]] = []
    best_bound: Fraction | None = None
    best_q: OptionQuote = put_quotes[0]
    for q in put_quotes:
        bound = (s0 - q.strike) + scale * q.forward_put_price
        per_strike.append((q.strike, bound))
        if best_bound is None or bound < best_bound:
            best_bound = bound
            best_q = q
    assert best_bound is not None
    return OptionChainESBound(
        spot=s0,
        beta=b,
        lambda_bar=lam,
        upper_bound_per_share=best_bound,
        binding_strike=best_q.strike,
        binding_forward_put=best_q.forward_put_price,
        per_strike_bounds=tuple(sorted(per_strike, key=lambda kv: kv[0])),
    )


# --------------------------------------------------------------------------- #
# Floor-Free Forward-Centered Binomial Tree & Adapted Dated American Snell Tree
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class BinomialPutResult:
    """Coherent American put price without artificial CRR volatility floors."""

    price: float
    grid_price: float
    continuous_zero_vol_floor: float
    steps: int
    sigma: float


def _continuous_american_zero_vol_put(spot: float, strike: float, r: float, q: float, T: float) -> float:
    """Exact continuous-time zero-volatility American put ``max_{0 <= t <= T} (K e^{-rt} - S e^{-qt})_+``."""
    best = max(0.0, strike - spot, strike * math.exp(-r * T) - spot * math.exp(-q * T))
    # Interior critical point where d/dt (K e^{-rt} - S e^{-qt}) = 0 => (q*S)/(r*K) = e^{(q-r)t}
    if r > 0.0 and q > 0.0 and abs(q - r) > 1e-12:
        ratio = (q * spot) / (r * strike)
        if ratio > 0.0:
            t_star = math.log(ratio) / (q - r)
            if 0.0 < t_star < T:
                cand = strike * math.exp(-r * t_star) - spot * math.exp(-q * t_star)
                if cand > best:
                    best = cand
    return best


def forward_centered_binomial_put(
    spot: float,
    strike: float,
    r: float,
    q: float,
    T: float,
    sigma: float,
    *,
    steps: int = 200,
    american: bool = True,
) -> BinomialPutResult:
    """Floor-free forward-centered binomial put with direct-``exp`` payoffs and coherent zero-vol boundary.

    Uses ``u = exp((r-q)*dt + x), d = exp((r-q)*dt - x), p = 1/(1 + exp(x))`` with
    ``x = sigma * sqrt(dt)``, eliminating CRR's ``p in [0, 1]`` floor for EVERY ``sigma >= 0``
    and clamping coherently against ``P_0^cont(S)`` so volatility monotonicity and
    continuity at ``sigma = 0`` hold identically (``02-mathematics.md §4.3``).
    """
    if spot <= 0 or strike <= 0 or T < 0 or sigma < 0 or steps < 1:
        raise ValueError("invalid option pricing parameters")
    p0_cont = _continuous_american_zero_vol_put(spot, strike, r, q, T) if american else max(
        0.0, strike * math.exp(-r * T) - spot * math.exp(-q * T)
    )
    if T == 0.0:
        val = max(0.0, strike - spot)
        return BinomialPutResult(val, val, val, steps, sigma)

    dt = T / steps
    x = sigma * math.sqrt(dt)
    disc = math.exp(-r * dt)
    # Exact risk-neutral up probability p = 1 / (1 + exp(x)) (always strictly in (0, 0.5] for x >= 0!).
    p_up = 1.0 / (1.0 + math.exp(x))
    p_dn = 1.0 - p_up
    log_s_over_k = math.log(spot / strike)
    drift_dt = (r - q) * dt

    # Terminal payoffs via direct -K * expm1(min(log(S/K), 0)) for maximal cancellation accuracy!
    j = np.arange(steps + 1, dtype=np.float64)
    log_ratio = log_s_over_k + drift_dt * steps + x * (steps - 2.0 * j)
    vals = np.where(log_ratio < 0.0, -strike * np.expm1(log_ratio), 0.0)

    for step in range(steps - 1, -1, -1):
        cont = disc * (p_up * vals[:-1] + p_dn * vals[1:])
        if american:
            jj = np.arange(step + 1, dtype=np.float64)
            lr = log_s_over_k + drift_dt * step + x * (step - 2.0 * jj)
            intr = np.where(lr < 0.0, -strike * np.expm1(lr), 0.0)
            vals = np.maximum(cont, intr)
        else:
            vals = cont

    grid_p = float(vals[0])
    coherent_p = max(grid_p, p0_cont)
    return BinomialPutResult(
        price=coherent_p,
        grid_price=grid_p,
        continuous_zero_vol_floor=p0_cont,
        steps=steps,
        sigma=sigma,
    )


@dataclass(frozen=True, slots=True)
class AdaptedSnellResult:
    """Exact nonanticipative dated American option value vs. clairvoyant per-world average."""

    adapted_snell_value: Fraction
    clairvoyant_world_average: Fraction
    clairvoyant_overstatement: Fraction
    optimal_pre_revelation_exercise: bool
    post_revelation_values: tuple[Fraction, ...]


def adapted_snell_american_put(
    *,
    spot_t0: Number,
    strike: Number,
    world_spots_at_reveal: Sequence[Number],
    world_continuation_at_reveal: Sequence[Number],
    pricing_probs_q: Sequence[Number],
    discount_0_to_reveal: Number = Fraction(1),
) -> AdaptedSnellResult:
    """Exact adapted dated Snell-envelope American put value across a pre-revelation event jump.

    At ``t = 0`` (BEFORE event world ``w`` is revealed), the holder chooses one
    nonanticipative exercise decision:
      ``V_adapted = max( (K - S_0)_+,  d_{0->rev} * sum_w Q(w) * max((K - S_rev(w))_+, V_cont(w)) )``.
    By contrast, averaging per-world American trees (clairvoyant ``SPEC 1.6`` bug)
    computes ``sum_w Q(w) * max((K - S_0)_+, d_{0->rev} * max((K - S_rev(w))_+, V_cont(w))) >= V_adapted``.
    """
    s0 = as_fraction(spot_t0)
    K = as_fraction(strike)
    d = as_fraction(discount_0_to_reveal)
    qs = tuple(as_fraction(q) for q in pricing_probs_q)
    spots_r = tuple(as_fraction(s) for s in world_spots_at_reveal)
    conts_r = tuple(as_fraction(c) for c in world_continuation_at_reveal)
    if not (len(qs) == len(spots_r) == len(conts_r)) or not qs:
        raise ValueError("mismatched world array lengths")
    if any(q < 0 for q in qs) or sum(qs, Fraction(0)) != 1:
        raise ValueError("pricing_probs_q must be a valid probability distribution")

    ex_t0 = max(Fraction(0), K - s0)
    post_vals = tuple(
        d * max(max(Fraction(0), K - sr), cr)
        for sr, cr in zip(spots_r, conts_r)
    )
    cont_t0 = sum((q * pv for q, pv in zip(qs, post_vals)), Fraction(0))
    adapted = max(ex_t0, cont_t0)
    clairvoyant = sum((q * max(ex_t0, pv) for q, pv in zip(qs, post_vals)), Fraction(0))
    return AdaptedSnellResult(
        adapted_snell_value=adapted,
        clairvoyant_world_average=clairvoyant,
        clairvoyant_overstatement=clairvoyant - adapted,
        optimal_pre_revelation_exercise=(ex_t0 >= cont_t0),
        post_revelation_values=post_vals,
    )


def survival_deadline_odds(
    prior_event_prob_q: Number,
    cdf_elapsed_F_t: Number,
) -> Fraction:
    """Exact survival-updating probability ``Q(event | tau > t) = q*(1 - F(t)) / (1 - q*F(t))``
    for a hitting-time deadline ladder when no event has occurred by ``t`` (``02-mathematics.md §4.6``).
    """
    q = as_fraction(prior_event_prob_q)
    Ft = as_fraction(cdf_elapsed_F_t)
    if not (0 <= q <= 1) or not (0 <= Ft <= 1):
        raise ValueError("q and F(t) must lie in [0, 1]")
    denom = Fraction(1) - q * Ft
    if denom == 0:
        return Fraction(0)
    return (q * (Fraction(1) - Ft)) / denom


# --------------------------------------------------------------------------- #
# Separated-Measure (P, Q) Saddle-Point & Finite-Depth Conjugate Hedge Optimizer
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class SeparatedHedgeCertificate:
    """Exact rational Tier-2 robust hedge certificate under separate (P, Q) & finite-depth books."""

    hedge_quantities: tuple[Fraction, ...]
    hedge_fills: tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...]
    hedge_cost: Fraction
    worst_model_index: tuple[int, int]  # (p_idx, q_idx) attaining min improvement
    certified_min_improvement: Fraction
    diagonal_pq_improvement: Fraction | None  # Same hedge evaluated only on P == Q diagonal (if P_set == Q_set)
    conjugate_upper_bound: Fraction  # Exact dual upper certificate ES_P*(X*) - u^T X* + C*(H^T u)
    solve_seconds: float

    @property
    def duality_gap(self) -> Fraction:
        return self.conjugate_upper_bound - self.certified_min_improvement


def _placed_portfolio_losses(
    base_value: Fraction,
    world_relatives: Sequence[Fraction],
    q_weights: Sequence[Fraction],
) -> tuple[Fraction, ...]:
    """SPEC 1.5 placed loss ``ell_0(w; Q) = V * (1 - U_w / E_Q[U])`` under pricing law ``Q``."""
    mu_q = sum((q * u for q, u in zip(q_weights, world_relatives)), Fraction(0))
    if mu_q <= 0:
        raise ValueError("expected relative level E_Q[U] must be strictly positive")
    return tuple(base_value * (Fraction(1) - u / mu_q) for u in world_relatives)


def solve_separated_pq_hedge(
    *,
    base_portfolio_value: Number,
    world_relatives: Sequence[Number],
    hedge_payoffs: Sequence[Sequence[Number]],  # shape [n_hedges][n_worlds]
    hedge_books: Sequence[OrderBookLadder],
    physical_laws_p: Sequence[Sequence[Number]],
    pricing_laws_q: Sequence[Sequence[Number]],
    beta: Number = Fraction(1, 20),
    eta: Number = Fraction(1),
    allow_short_hedges: bool = False,
    diagonal_only: bool = False,
) -> SeparatedHedgeCertificate:
    """Solve exact finite-depth robust Mean–ES hedge sizing over separate credal laws ``P_set x Q_set``.

    Maximizes worst-case Mean–ES improvement:
      ``max_{h in H}  min_{(P, Q) in P_set x Q_set} [ rho_eta(ell_0(Q); P) - rho_eta(ell_0(Q) + C(h) - H h; P) ]``
    via exact rational Rockafellar–Uryasev epigraph LP over finite-depth order books
    ``C(h) = sum_i phi_i(h_i)``, and constructs an independent finite-depth conjugate
    upper bound ``ES_P*(X*) - u^T X* + C*(H^T u)`` at the binding saddle pair ``(P*, Q*)``!
    Set ``diagonal_only=True`` (when ``len(P_set) == len(Q_set)``) to solve the naive
    coupled ``P_i == Q_i`` baseline for measuring diagonal overstatement.
    """
    t0 = time.perf_counter()
    V = as_fraction(base_portfolio_value)
    U = tuple(as_fraction(u) for u in world_relatives)
    n_w = len(U)
    n_h = len(hedge_books)
    if len(hedge_payoffs) != n_h:
        raise ValueError("hedge_payoffs count must match hedge_books")
    H = tuple(tuple(as_fraction(v) for v in row) for row in hedge_payoffs)
    if any(len(row) != n_w for row in H):
        raise ValueError("each hedge payoff row must match world_relatives length")
    P_set = tuple(tuple(as_fraction(x) for x in p) for p in physical_laws_p)
    Q_set = tuple(tuple(as_fraction(x) for x in q) for q in pricing_laws_q)
    b = as_fraction(beta)
    e = as_fraction(eta)
    if diagonal_only and len(P_set) != len(Q_set):
        raise ValueError("diagonal_only=True requires len(physical_laws_p) == len(pricing_laws_q)")

    # Precompute baseline placed losses ell_0(Q) and baseline rho_eta(ell_0(Q); P) for each active (P, Q) pair!
    pairs: list[tuple[int, int, tuple[Fraction, ...], Fraction]] = []
    for qi, q in enumerate(Q_set):
        ell0 = _placed_portfolio_losses(V, U, q)
        for pi, p in enumerate(P_set):
            if diagonal_only and pi != qi:
                continue
            rep0 = mean_es_exact(ell0, p, beta=b, eta=e)
            pairs.append((pi, qi, ell0, rep0.mean_es))

    # Build exact rational Rockafellar–Uryasev master LP:
    # Maximize g (split g_pos - g_neg) over ask/bid fills u_{i,k}, v_{i,l} and per-pair
    # VaR threshold t_m (split t_pos - t_neg) + excess s_{m,w} >= 0:
    #   For each model pair m = (pi, qi):
    #     1) Improvement constraint:
    #        g + (1-e) * sum_w p_w (ell0_w + C - H_w h) + e * (t_m + (1/b) * sum_w p_w s_{m,w}) <= base_rho_m
    #        Wait: notice ell_h(w) = ell0_w + C(h) - sum_i h_i H_{i,w}, and by cash additivity of Mean-ES,
    #        rho_eta(ell0 + C - H h; P) = C(h) + (1-e)*E_P[ell0 - H h] + e*(t_m + (1/b)*E_P[(ell0 - H h - t_m)_+])!
    #        Wait: keeping C(h) directly outside the hinge (since C(h) is deterministic!) makes the hinge
    #        even cleaner and identical by cash additivity:
    #        s_{m,w} >= ell0_w - sum_i h_i H_{i,w} - t_m
    #        g + C(h) - (1-e)*sum_i h_i E_P[H_i] + e*(t_m + (1/b)*sum_w p_w s_{m,w}) <= base_rho_m - (1-e)*E_P[ell0]
    #     2) Book level capacities: 0 <= u_{i,k} <= q_ask, 0 <= v_{i,l} <= q_bid (if allow_short_hedges)
    col_costs: list[Fraction] = [Fraction(-1), Fraction(1)]  # minimize -(g_pos - g_neg)
    buy_cols: list[list[int]] = []
    sell_cols: list[list[int]] = []
    cap_specs: list[tuple[int, Fraction]] = []

    for i, book in enumerate(hedge_books):
        buys: list[int] = []
        sells: list[int] = []
        for lvl in book.asks:
            c = len(col_costs)
            buys.append(c)
            col_costs.append(Fraction(0))
            cap_specs.append((c, lvl.quantity))
        if allow_short_hedges:
            for lvl in book.bids:
                c = len(col_costs)
                sells.append(c)
                col_costs.append(Fraction(0))
                cap_specs.append((c, lvl.quantity))
        buy_cols.append(buys)
        sell_cols.append(sells)

    n_pairs = len(pairs)
    t_pos_cols: list[int] = []
    t_neg_cols: list[int] = []
    s_cols: list[list[int]] = []
    for _ in range(n_pairs):
        tp = len(col_costs); col_costs.append(Fraction(0))
        tn = len(col_costs); col_costs.append(Fraction(0))
        t_pos_cols.append(tp)
        t_neg_cols.append(tn)
        sc = []
        for _w in range(n_w):
            sc.append(len(col_costs))
            col_costs.append(Fraction(0))
        s_cols.append(sc)

    # Rows:
    # [0 .. n_pairs-1]: improvement epigraph rows (<=)
    # [n_pairs .. n_pairs + n_pairs*n_w - 1]: hinge rows -s_{m,w} - sum_i H_{i,w} h_i - t_m <= -ell0_w
    # [offset_cap ..]: capacity upper bounds
    n_hinge = n_pairs * n_w
    n_caps = len(cap_specs)
    n_rows = n_pairs + n_hinge + n_caps
    columns: list[dict[int, Fraction]] = [{} for _ in range(len(col_costs))]
    rhs: list[Fraction] = [Fraction(0)] * n_rows

    for m, (pi, qi, ell0, base_rho) in enumerate(pairs):
        p = P_set[pi]
        exp_ell0 = sum((p[w] * ell0[w] for w in range(n_w)), Fraction(0))
        # Epigraph row m:
        # g_pos - g_neg + sum_i (C_i - (1-e)E_P[H_i]) h_i + e*(t_pos - t_neg) + (e/b)*sum_w p_w s_{m,w} + slack = base_rho - (1-e)*exp_ell0
        columns[0][m] = Fraction(1)
        columns[1][m] = Fraction(-1)
        if e != 0:
            columns[t_pos_cols[m]][m] = e
            columns[t_neg_cols[m]][m] = -e
            for w in range(n_w):
                if p[w] != 0:
                    columns[s_cols[m][w]][m] = (e / b) * p[w]
        for i, book in enumerate(hedge_books):
            exp_hi = sum((p[w] * H[i][w] for w in range(n_w)), Fraction(0))
            for k, c in enumerate(buy_cols[i]):
                coeff = book.asks[k].price - (Fraction(1) - e) * exp_hi
                if coeff != 0:
                    columns[c][m] = coeff
            for l, c in enumerate(sell_cols[i]):
                coeff = -book.bids[l].price + (Fraction(1) - e) * exp_hi
                if coeff != 0:
                    columns[c][m] = coeff
        rhs[m] = base_rho - (Fraction(1) - e) * exp_ell0

        # Hinge rows for each world w:
        #   -s_{m,w} - sum_i H_{i,w} (u_i - v_i) - (t_pos - t_neg) + slack = -ell0_w
        # Wait: rearrange as: -sum_i H_{i,w} u_i + sum_i H_{i,w} v_i - t_pos + t_neg - s_{m,w} + slack = -ell0_w
        # Check: slack >= 0 <=> s_{m,w} >= ell0_w - sum_i H_{i,w} h_i - t_m! Exact!
        for w in range(n_w):
            hr = n_pairs + m * n_w + w
            columns[s_cols[m][w]][hr] = Fraction(-1)
            columns[t_pos_cols[m]][hr] = Fraction(-1)
            columns[t_neg_cols[m]][hr] = Fraction(1)
            for i in range(n_h):
                hw = H[i][w]
                if hw != 0:
                    for c in buy_cols[i]:
                        columns[c][hr] = -hw
                    for c in sell_cols[i]:
                        columns[c][hr] = hw
            rhs[hr] = -ell0[w]

    offset_cap = n_pairs + n_hinge
    for j, (c_idx, cap) in enumerate(cap_specs):
        r = offset_cap + j
        columns[c_idx][r] = Fraction(1)
        rhs[r] = cap

    # Append slacks (cost 0) for all n_rows inequality rows.
    for r in range(n_rows):
        columns.append({r: Fraction(1)})
        col_costs.append(Fraction(0))

    lp = StandardFormLP(n_rows, columns, rhs, col_costs)
    sol = solve_exact_lp(lp)
    if sol.status is not LPStatus.OPTIMAL:
        raise RuntimeError(f"separated (P, Q) hedge LP returned {sol.status.value}")
    check_solution(lp, sol)

    # Extract fills, hedge quantities, and exact book cost.
    fills: list[tuple[tuple[Fraction, ...], tuple[Fraction, ...]]] = []
    h_vec: list[Fraction] = []
    total_cost = Fraction(0)
    for i, book in enumerate(hedge_books):
        af = tuple(sol.x[c] for c in buy_cols[i])
        bf = tuple(sol.x[c] for c in sell_cols[i]) if allow_short_hedges else tuple(Fraction(0) for _ in book.bids)
        pos, cash = book.evaluate_fills(af, bf)
        fills.append((af, bf))
        h_vec.append(pos)
        total_cost += cash

    # Independently evaluate exact worst-case improvement over P_set x Q_set (and diagonal P == Q if applicable).
    worst_imp: Fraction | None = None
    worst_pair = (0, 0)
    worst_ell0: tuple[Fraction, ...] = pairs[0][2]
    worst_base_rho = pairs[0][3]
    diag_imp: Fraction | None = None
    same_sets = (P_set == Q_set)

    for pi, qi, ell0, base_rho in pairs:
        ell_h = tuple(
            ell0[w] + total_cost - sum((h_vec[i] * H[i][w] for i in range(n_h)), Fraction(0))
            for w in range(n_w)
        )
        rep_h = mean_es_exact(ell_h, P_set[pi], beta=b, eta=e)
        imp = base_rho - rep_h.mean_es
        if worst_imp is None or imp < worst_imp:
            worst_imp = imp
            worst_pair = (pi, qi)
            worst_ell0 = ell0
            worst_base_rho = base_rho
        if same_sets and pi == qi:
            if diag_imp is None or imp < diag_imp:
                diag_imp = imp

    assert worst_imp is not None

    # Independent finite-depth conjugate dual upper certificate using the exact LP dual mixture!
    # In min -(g) s.t. epigraph <= rhs, dual weights alpha_m = -sol.y[m] >= 0 satisfy sum_m alpha_m = 1,
    # and the exact conjugate upper bound over the optimal mixture (P_m, Q_m) is:
    #   U = sum_m alpha_m * (base_rho_m - u_m^T ell0_m) + C_H*(sum_m alpha_m * H^T u_m)
    # where u_{m,w} = (1-e) * p_{m,w} + (-sol.y[hinge_{m,w}]) / alpha_m lies in R_{beta, eta}(P_m)!
    # Notice: for any single saddle pair (alpha_m = 1), this reduces directly to Stage 11's exact
    # formula ES_P*(X*) - u^T X* + C_H*(H^T u)!
    mix_base_minus_uX = Fraction(0)
    mix_Hu = [Fraction(0)] * n_h
    for m, (pi, qi, ell0, base_rho) in enumerate(pairs):
        alpha_m = -sol.y[m]
        if alpha_m <= 0:
            continue
        p = P_set[pi]
        # Weighted tail vector w_m[w] = alpha_m * u_{m,w} = alpha_m*(1-e)*p_w + (-sol.y[hinge_{m,w}])
        u_weighted = [
            alpha_m * (Fraction(1) - e) * p[w] + (-sol.y[n_pairs + m * n_w + w])
            for w in range(n_w)
        ]
        mix_base_minus_uX += alpha_m * base_rho - sum((u_weighted[w] * ell0[w] for w in range(n_w)), Fraction(0))
        for i in range(n_h):
            mix_Hu[i] += sum((u_weighted[w] * H[i][w] for w in range(n_w)), Fraction(0))

    conj_term = Fraction(0)
    for i, book in enumerate(hedge_books):
        # Long-only conjugate if allow_short_hedges=False; two-sided conjugate if True!
        for lvl in book.asks:
            if mix_Hu[i] > lvl.price:
                conj_term += lvl.quantity * (mix_Hu[i] - lvl.price)
        if allow_short_hedges:
            for lvl in book.bids:
                if lvl.price > mix_Hu[i]:
                    conj_term += lvl.quantity * (lvl.price - mix_Hu[i])

    upper_bound = mix_base_minus_uX + conj_term

    return SeparatedHedgeCertificate(
        hedge_quantities=tuple(h_vec),
        hedge_fills=tuple(fills),
        hedge_cost=total_cost,
        worst_model_index=worst_pair,
        certified_min_improvement=worst_imp,
        diagonal_pq_improvement=diag_imp,
        conjugate_upper_bound=upper_bound,
        solve_seconds=time.perf_counter() - t0,
    )


# --------------------------------------------------------------------------- #
# PQD Lower-Bound Theorem & Exact O(n_M log n_X) Product-Profile Integration
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class PQDContinuousMarkResult:
    """Exact conditional-independence PQD floor comparing binary expiry vs continuous pre-settlement marks."""

    baseline_es: float
    binary_expiry_es_gain: float
    continuous_mark_es_gain: float
    jensen_lift_ratio: float
    optimal_threshold_binary: float
    optimal_threshold_mark: float


def _sorted_excess_profile(x_sorted: np.ndarray, prefix_sum: np.ndarray, threshold: float) -> float:
    """Exact empirical conditional excess ``g(t) = E[(X - t)_+]`` in ``O(log n_X)`` via binary search."""
    n = x_sorted.shape[0]
    idx = int(np.searchsorted(x_sorted, threshold, side="right"))
    if idx >= n:
        return 0.0
    tail_sum = float(prefix_sum[n] - prefix_sum[idx])
    tail_cnt = n - idx
    return (tail_sum - tail_cnt * threshold) / float(n)


def _exact_es_from_profiles(
    x_sorted_list: list[np.ndarray],
    prefix_list: list[np.ndarray],
    state_probs: np.ndarray,
    mark_grids: list[np.ndarray],
    mark_weights: list[np.ndarray],
    hedge_qty: float,
    hedge_cost: float,
    beta: float,
) -> tuple[float, float]:
    """Exact ``min_t { t + (1/beta) * sum_w p_w * E_M[ g_w(t - C + h*M) ] }`` via convex golden-section search.

    Zero finite-permutation concavity bias! Complexity ``O(n_M log n_X)`` per evaluation.
    """
    all_min = min(float(x[0]) for x in x_sorted_list) + hedge_cost - hedge_qty * max(float(m[-1]) for m in mark_grids)
    all_max = max(float(x[-1]) for x in x_sorted_list) + hedge_cost - hedge_qty * min(float(m[0]) for m in mark_grids)

    def obj(t: float) -> float:
        acc = 0.0
        for w_idx in range(len(x_sorted_list)):
            pw = float(state_probs[w_idx])
            if pw <= 0.0:
                continue
            xs = x_sorted_list[w_idx]
            ps = prefix_list[w_idx]
            mg = mark_grids[w_idx]
            mw = mark_weights[w_idx]
            g_exp = 0.0
            for m_val, m_prob in zip(mg, mw):
                g_exp += float(m_prob) * _sorted_excess_profile(xs, ps, t - hedge_cost + hedge_qty * float(m_val))
            acc += pw * g_exp
        return t + acc / beta

    # Golden-section search over unimodal convex Rockafellar–Uryasev objective.
    lo, hi = all_min - 1.0, all_max + 1.0
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc, fd = obj(c), obj(d)
    for _ in range(70):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - phi * (hi - lo)
            fc = obj(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + phi * (hi - lo)
            fd = obj(d)
    t_star = 0.5 * (lo + hi)
    return obj(t_star), t_star


def pqd_continuous_mark_es_gain(
    *,
    world_loss_draws: Sequence[np.ndarray],
    state_probs: Sequence[float],
    binary_payoff_probs: Sequence[float],
    continuous_mark_grids: Sequence[np.ndarray],
    continuous_mark_weights: Sequence[np.ndarray],
    hedge_qty: float,
    hedge_cost: float,
    beta: float = 0.05,
) -> PQDContinuousMarkResult:
    """Compute exact PQD sharp conservative floor (conditional independence ``X _|_ H | W``)
    comparing holding a binary event hedge to expiry vs. marking/unwinding continuously at ``V_H in [0, 1]``.

    Uses exact ``O(n_M log n_X)`` sorted-prefix product-profile integration (``02-mathematics.md §5.5``),
    eliminating upward finite-permutation concavity bias!
    """
    probs = np.asarray(state_probs, dtype=np.float64)
    if abs(float(np.sum(probs)) - 1.0) > 1e-9:
        raise ValueError("state_probs must sum to 1")

    x_sorted_list: list[np.ndarray] = []
    prefix_list: list[np.ndarray] = []
    for arr in world_loss_draws:
        xs = np.sort(np.asarray(arr, dtype=np.float64))
        ps = np.concatenate(([0.0], np.cumsum(xs)))
        x_sorted_list.append(xs)
        prefix_list.append(ps)

    zero_grids = [np.array([0.0], dtype=np.float64) for _ in world_loss_draws]
    zero_wgts = [np.array([1.0], dtype=np.float64) for _ in world_loss_draws]
    base_es, _ = _exact_es_from_profiles(x_sorted_list, prefix_list, probs, zero_grids, zero_wgts, 0.0, 0.0, beta)

    bin_grids = [np.array([0.0, 1.0], dtype=np.float64) for _ in binary_payoff_probs]
    bin_wgts = [np.array([1.0 - float(a), float(a)], dtype=np.float64) for a in binary_payoff_probs]
    es_bin, t_bin = _exact_es_from_profiles(
        x_sorted_list, prefix_list, probs, bin_grids, bin_wgts, hedge_qty, hedge_cost, beta
    )

    m_grids = [np.asarray(g, dtype=np.float64) for g in continuous_mark_grids]
    m_wgts = [np.asarray(w, dtype=np.float64) for w in continuous_mark_weights]
    es_mark, t_mark = _exact_es_from_profiles(
        x_sorted_list, prefix_list, probs, m_grids, m_wgts, hedge_qty, hedge_cost, beta
    )

    gain_bin = base_es - es_bin
    gain_mark = base_es - es_mark
    lift = gain_mark / gain_bin if gain_bin > 1e-12 else float("inf")
    return PQDContinuousMarkResult(
        baseline_es=base_es,
        binary_expiry_es_gain=gain_bin,
        continuous_mark_es_gain=gain_mark,
        jensen_lift_ratio=lift,
        optimal_threshold_binary=t_bin,
        optimal_threshold_mark=t_mark,
    )
