"""Exact rational (`fractions.Fraction`) three-claim causal OOS calibration with full-population
right-censoring brackets, general Kantorovich-Rubinstein trajectory transport, and taped fill
economics — ZERO hardcoded venue fees, ZERO simulated slip, ZERO arbitrary cutoffs!

Separates the three mathematical claims cleanly (`2026-12-07-dataset-fold.md`, `rust/dataset/src/scoring.rs`):
- **Claim A (Proper Scoring over the FULL Issued Population):**
  Retains EVERY issued OOS posing including right-censored rows (`outcome_y is None`)! Computes
  exact rational Brier score on resolved rows, assumption-free full-denominator censoring brackets
  `[sum_sq / (n_resolved + n_censored), (sum_sq + n_censored) / (n_resolved + n_censored)]`,
  event-clustered paired Brier difference & `t`-statistic, mean log-loss on resolved rows,
  minute-one Brier + censoring bracket, and full `observation_age_ns` quantiles (zero filtering
  away stale or censored rows!).
- **Claim B (Credal & Trajectory-Law Transport Certificates):**
  Exact rational Pinsker outer TV check (`2 * d^2 >= rho`) and general multi-outcome Kantorovich-
  Rubinstein net-cash expectation brackets and worst-prefix downside upper bounds over non-convex
  credal families `K` (matching `rust/dataset/src/scoring.rs::TrajectoryLawTransportCertificate`).
- **Claim C (Taped Realized Fill Economics):**
  Aggregates ONLY actual taped `AssertionContent::FillPosting` records (`fill_price`, `fill_qty`,
  `fee_charged`, `balance_delta`, `currency`) in exact `Fraction` arithmetic — ZERO hardcoded
  Kalshi fee formulas, ZERO simulated crossing slip, and ZERO arbitrary edge/spread cutoffs!
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from model.permitted_dataset import RecordedFillRecord


def rat_from_float(x: float, denom: int = 1_000_000) -> Fraction:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite value for exact rational conversion: {x}")
    return Fraction(int(round(x * denom)), denom)


@dataclass(frozen=True)
class ObservationAgeSummary:
    """Explicit staleness distribution (`issued_wall_ns - last_observation_wall_ns`) across issued rows."""

    count_with_age: int
    count_without_prior_obs: int
    min_age_ns: int | None
    median_age_ns: int | None
    p90_age_ns: int | None
    max_age_ns: int | None


@dataclass(frozen=True)
class TapedFillSummary:
    """Claim C realized cash strictly from taped `AssertionContent::FillPosting` records (never simulated!)."""

    fill_count: int
    currencies: tuple[str, ...]
    total_fees_by_currency: dict[str, Fraction]
    realized_balance_delta_by_currency: dict[str, Fraction]


@dataclass(frozen=True)
class ProperScoreOosReport:
    """Claim A proper-score & censoring report over the FULL issued OOS population."""

    scope_id: str
    population_id: str
    n_oos_issued: int
    n_oos_resolved: int
    n_oos_censored: int
    n_resolved_clusters: int
    model_brier: Fraction | None
    model_brier_censoring_lo: Fraction
    model_brier_censoring_hi: Fraction
    baseline_brier: Fraction | None
    baseline_brier_censoring_lo: Fraction
    baseline_brier_censoring_hi: Fraction
    baseline_const_brier: Fraction | None
    cluster_model_brier: Fraction | None
    cluster_baseline_brier: Fraction | None
    cluster_brier_diff_t_stat: float | None
    minute_one_brier: Fraction | None
    minute_one_brier_censoring_lo: Fraction
    minute_one_brier_censoring_hi: Fraction
    mean_resolved_loglik: float | None
    baseline_mean_resolved_loglik: float | None
    observation_age: ObservationAgeSummary
    taped_fills: TapedFillSummary


@dataclass(frozen=True)
class TrajectoryOutcomeSpec:
    outcome_id: str
    net_cash_payoff: Fraction
    worst_prefix_downside: Fraction
    capital_occupancy_ns: int


@dataclass(frozen=True)
class TrajectoryCredalLawSpec:
    law_id: str
    outcome_probs: tuple[tuple[str, Fraction], ...]


def summarize_observation_ages(ages_ns: Sequence[int | None]) -> ObservationAgeSummary:
    present = sorted(a for a in ages_ns if a is not None)
    missing = len(ages_ns) - len(present)
    if not present:
        return ObservationAgeSummary(0, missing, None, None, None, None)
    n = len(present)
    mid = present[n // 2] if (n % 2 == 1) else (present[n // 2 - 1] + present[n // 2]) // 2
    p90_idx = min(n - 1, int(math.floor(0.9 * (n - 1))))
    return ObservationAgeSummary(
        count_with_age=n,
        count_without_prior_obs=missing,
        min_age_ns=present[0],
        median_age_ns=mid,
        p90_age_ns=present[p90_idx],
        max_age_ns=present[-1],
    )


def summarize_taped_fill_postings(fills: Sequence[RecordedFillRecord]) -> TapedFillSummary:
    """Aggregate Claim C cash & fees strictly from taped `FillPosting` records (zero hardcoded fees!)."""
    fees: dict[str, Fraction] = {}
    deltas: dict[str, Fraction] = {}
    for f in fills:
        fees[f.currency] = fees.get(f.currency, Fraction(0, 1)) + f.fee_charged
        deltas[f.currency] = deltas.get(f.currency, Fraction(0, 1)) + f.balance_delta
    currencies = tuple(sorted(set(fees.keys()) | set(deltas.keys())))
    return TapedFillSummary(
        fill_count=len(fills),
        currencies=currencies,
        total_fees_by_currency=fees,
        realized_balance_delta_by_currency=deltas,
    )


def compute_proper_score_report(
    *,
    probs: Sequence[float],
    minute_one_probs: Sequence[float],
    baseline_prices: Sequence[float | None],
    outcomes: Sequence[float | None],
    clusters: Sequence[str],
    observation_ages_ns: Sequence[int | None],
    taped_fills: Sequence[RecordedFillRecord],
    scope_id: str,
    population_id: str,
    log_eps: float = 1e-6,
) -> ProperScoreOosReport:
    """Compute Claim A proper scores & assumption-free censoring brackets over the FULL issued
    OOS population (retaining every right-censored `outcome is None` row!)."""
    n_total = len(outcomes)
    if not (
        len(probs)
        == len(minute_one_probs)
        == len(baseline_prices)
        == len(clusters)
        == len(observation_ages_ns)
        == n_total
    ):
        raise ValueError("Mismatched OOS array lengths")
    if n_total == 0:
        raise ValueError("Cannot score an empty issued OOS population")

    resolved_idxs = [i for i, y in enumerate(outcomes) if y is not None]
    n_res = len(resolved_idxs)
    n_cens = n_total - n_res

    sum_model_sq = Fraction(0, 1)
    sum_m1_sq = Fraction(0, 1)
    sum_base_sq = Fraction(0, 1)
    n_base_res = 0
    ys_res: list[Fraction] = []
    cluster_model: dict[str, list[Fraction]] = {}
    cluster_base: dict[str, list[Fraction]] = {}
    ll_model = 0.0
    ll_base = 0.0
    n_ll_base = 0

    for i in resolved_idxs:
        y_raw = outcomes[i]
        assert y_raw is not None
        p_hat = rat_from_float(min(max(float(probs[i]), 0.0), 1.0))
        m1_hat = rat_from_float(min(max(float(minute_one_probs[i]), 0.0), 1.0))
        y_rat = rat_from_float(min(max(float(y_raw), 0.0), 1.0))
        ys_res.append(y_rat)

        ms = (p_hat - y_rat) * (p_hat - y_rat)
        m1s = (m1_hat - y_rat) * (m1_hat - y_rat)
        sum_model_sq += ms
        sum_m1_sq += m1s
        cluster_model.setdefault(clusters[i], []).append(ms)

        q = min(max(float(probs[i]), log_eps), 1.0 - log_eps)
        ll_model += float(y_raw) * math.log(q) + (1.0 - float(y_raw)) * math.log(1.0 - q)

        bp = baseline_prices[i]
        if bp is not None:
            b_hat = rat_from_float(min(max(float(bp), 0.0), 1.0))
            bs = (b_hat - y_rat) * (b_hat - y_rat)
            sum_base_sq += bs
            n_base_res += 1
            cluster_base.setdefault(clusters[i], []).append(bs)
            qb = min(max(float(bp), log_eps), 1.0 - log_eps)
            ll_base += float(y_raw) * math.log(qb) + (1.0 - float(y_raw)) * math.log(1.0 - qb)
            n_ll_base += 1

    model_brier = (sum_model_sq / n_res) if n_res > 0 else None
    m1_brier = (sum_m1_sq / n_res) if n_res > 0 else None
    base_brier = (sum_base_sq / n_base_res) if n_base_res > 0 else None

    if n_res > 0:
        emp_rate = sum(ys_res, Fraction(0, 1)) / n_res
        const_brier: Fraction | None = (
            sum(((emp_rate - y) * (emp_rate - y) for y in ys_res), Fraction(0, 1)) / n_res
        )
    else:
        const_brier = None

    # Exact assumption-free censoring brackets over ALL `n_total = n_res + n_cens` issued rows!
    model_cens_lo = sum_model_sq / n_total
    model_cens_hi = (sum_model_sq + n_cens) / n_total
    m1_cens_lo = sum_m1_sq / n_total
    m1_cens_hi = (sum_m1_sq + n_cens) / n_total

    # For baseline, any row lacking either outcome OR baseline price spans worst-case [0, 1].
    n_base_uncertain = n_total - n_base_res
    base_cens_lo = sum_base_sq / n_total
    base_cens_hi = (sum_base_sq + n_base_uncertain) / n_total

    if cluster_model:
        cl_model_brier: Fraction | None = sum(
            (sum(v, Fraction(0, 1)) / len(v) for v in cluster_model.values()), Fraction(0, 1)
        ) / len(cluster_model)
    else:
        cl_model_brier = None

    if cluster_base:
        cl_base_brier: Fraction | None = sum(
            (sum(v, Fraction(0, 1)) / len(v) for v in cluster_base.values()), Fraction(0, 1)
        ) / len(cluster_base)
    else:
        cl_base_brier = None

    common_clusters = sorted(set(cluster_model.keys()) & set(cluster_base.keys()))
    if len(common_clusters) > 1:
        diffs = [
            float(sum(cluster_base[c], Fraction(0, 1)) / len(cluster_base[c]))
            - float(sum(cluster_model[c], Fraction(0, 1)) / len(cluster_model[c]))
            for c in common_clusters
        ]
        mean_d = sum(diffs) / len(diffs)
        var_d = sum((d - mean_d) ** 2 for d in diffs) / (len(diffs) - 1)
        se_d = math.sqrt(var_d / len(diffs))
        t_stat: float | None = round(mean_d / se_d, 4) if se_d > 1e-12 else 0.0
    else:
        t_stat = None

    return ProperScoreOosReport(
        scope_id=scope_id,
        population_id=population_id,
        n_oos_issued=n_total,
        n_oos_resolved=n_res,
        n_oos_censored=n_cens,
        n_resolved_clusters=len(cluster_model),
        model_brier=model_brier,
        model_brier_censoring_lo=model_cens_lo,
        model_brier_censoring_hi=model_cens_hi,
        baseline_brier=base_brier,
        baseline_brier_censoring_lo=base_cens_lo,
        baseline_brier_censoring_hi=base_cens_hi,
        baseline_const_brier=const_brier,
        cluster_model_brier=cl_model_brier,
        cluster_baseline_brier=cl_base_brier,
        cluster_brier_diff_t_stat=t_stat,
        minute_one_brier=m1_brier,
        minute_one_brier_censoring_lo=m1_cens_lo,
        minute_one_brier_censoring_hi=m1_cens_hi,
        mean_resolved_loglik=(ll_model / n_res) if n_res > 0 else None,
        baseline_mean_resolved_loglik=(ll_base / n_ll_base) if n_ll_base > 0 else None,
        observation_age=summarize_observation_ages(observation_ages_ns),
        taped_fills=summarize_taped_fill_postings(taped_fills),
    )


def verify_pinsker_outer_tv_radius(kl_radius_upper_rho: Fraction, tv_outer_radius_d: Fraction) -> bool:
    """Exact certified outward Pinsker check (`2 * d^2 >= rho`, matching `rust/dataset/src/scoring.rs`)."""
    if kl_radius_upper_rho < 0 or tv_outer_radius_d < 0:
        return False
    return Fraction(2, 1) * tv_outer_radius_d * tv_outer_radius_d >= kl_radius_upper_rho


def trajectory_kr_net_cash_bracket(
    outcomes: Sequence[TrajectoryOutcomeSpec],
    credal_laws: Sequence[TrajectoryCredalLawSpec],
    *,
    wasserstein_radius: Fraction,
    payoff_lipschitz: Fraction,
) -> tuple[Fraction, Fraction]:
    """Exact Kantorovich-Rubinstein net-cash expectation bracket over a non-convex credal family `K`
    matching `rust/dataset/src/scoring.rs::TrajectoryLawTransportCertificate::net_cash_expectation_bracket`."""
    if not outcomes or not credal_laws:
        raise ValueError("outcomes and credal_laws must be non-empty")
    if wasserstein_radius < 0 or payoff_lipschitz < 0:
        raise ValueError("wasserstein_radius and payoff_lipschitz must be non-negative")
    payoff_by_id = {o.outcome_id: o.net_cash_payoff for o in outcomes}
    exps: list[Fraction] = []
    for law in credal_laws:
        p_sum = Fraction(0, 1)
        exp_val = Fraction(0, 1)
        for oid, prob in law.outcome_probs:
            if prob < 0 or oid not in payoff_by_id:
                raise ValueError(f"Invalid law {law.law_id} outcome {oid!r} prob {prob}")
            p_sum += prob
            exp_val += prob * payoff_by_id[oid]
        if p_sum != Fraction(1, 1):
            raise ValueError(f"Law {law.law_id} probabilities sum to {p_sum} != 1")
        exps.append(exp_val)
    shift = payoff_lipschitz * wasserstein_radius
    return min(exps) - shift, max(exps) + shift


def trajectory_worst_prefix_downside_upper_bound(
    outcomes: Sequence[TrajectoryOutcomeSpec],
    credal_laws: Sequence[TrajectoryCredalLawSpec],
    *,
    wasserstein_radius: Fraction,
    downside_lipschitz: Fraction,
) -> Fraction:
    """Exact Kantorovich-Rubinstein upper bound on expected worst-prefix downside over `K`."""
    if not outcomes or not credal_laws:
        raise ValueError("outcomes and credal_laws must be non-empty")
    if wasserstein_radius < 0 or downside_lipschitz < 0:
        raise ValueError("wasserstein_radius and downside_lipschitz must be non-negative")
    down_by_id = {o.outcome_id: o.worst_prefix_downside for o in outcomes}
    exps: list[Fraction] = []
    for law in credal_laws:
        p_sum = Fraction(0, 1)
        exp_val = Fraction(0, 1)
        for oid, prob in law.outcome_probs:
            if prob < 0 or oid not in down_by_id:
                raise ValueError(f"Invalid law {law.law_id} outcome {oid!r} prob {prob}")
            p_sum += prob
            exp_val += prob * down_by_id[oid]
        if p_sum != Fraction(1, 1):
            raise ValueError(f"Law {law.law_id} probabilities sum to {p_sum} != 1")
        exps.append(exp_val)
    return max(exps) + downside_lipschitz * wasserstein_radius


def _floor_on_grid(r: Fraction, grid: int) -> Fraction:
    return Fraction((r.numerator * grid) // r.denominator, grid)


def _ceil_on_grid(r: Fraction, grid: int) -> Fraction:
    num = r.numerator * grid
    den = r.denominator
    q = -((-num) // den)
    return Fraction(q, grid)


def _exact_ln_series_near_one(x: Fraction) -> tuple[Fraction, Fraction]:
    """Exact mirror of `rust/dataset/src/scoring.rs::exact_ln_series_near_one` (`x in [1, 5/4]`)."""
    if x == Fraction(1, 1):
        return Fraction(0, 1), Fraction(0, 1)
    g = 1_000_000
    x_lo = max(Fraction(1, 1), _floor_on_grid(x, g))
    x_hi = _ceil_on_grid(x, g)
    t_lo = _floor_on_grid((x_lo - 1) / (x_lo + 1), g)
    t_hi = _ceil_on_grid((x_hi - 1) / (x_hi + 1), g)

    t_lo_3 = _floor_on_grid(t_lo * t_lo * t_lo, g)
    lo = Fraction(2, 1) * (t_lo + _floor_on_grid(t_lo_3 / 3, g))

    t_hi_2 = _ceil_on_grid(t_hi * t_hi, g)
    t_hi_3 = _ceil_on_grid(t_hi_2 * t_hi, g)
    t_hi_5 = _ceil_on_grid(t_hi_3 * t_hi_2, g)
    rem = _ceil_on_grid((Fraction(2, 1) * t_hi_5) / (Fraction(5, 1) * (Fraction(1, 1) - t_hi_2)), g)
    hi = Fraction(2, 1) * (t_hi + _ceil_on_grid(t_hi_3 / 3, g)) + rem
    return _floor_on_grid(lo, g), _ceil_on_grid(hi, g)


def exact_ln_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    """Exact outward-rounded rational bounds `(lo, hi)` with `lo <= ln(x) <= hi`, matching
    `rust/dataset/src/scoring.rs::exact_ln_bounds` bit-for-bit!"""
    if x <= 0:
        raise ValueError(f"exact_ln_bounds requires x > 0, got {x}")
    if x == 1:
        return Fraction(0, 1), Fraction(0, 1)
    if x < 1:
        lo, hi = exact_ln_bounds(Fraction(1, 1) / x)
        return -hi, -lo
    two = Fraction(2, 1)
    five_fourths = Fraction(5, 4)
    k2 = 0
    while x > two:
        x = x / two
        k2 += 1
    k54 = 0
    while x > five_fourths:
        x = x / five_fourths
        k54 += 1
    lo, hi = _exact_ln_series_near_one(x)
    if k54 > 0:
        ln54_lo, ln54_hi = _exact_ln_series_near_one(five_fourths)
        lo += k54 * ln54_lo
        hi += k54 * ln54_hi
    if k2 > 0:
        ln54_lo, ln54_hi = _exact_ln_series_near_one(five_fourths)
        ln128_lo, ln128_hi = _exact_ln_series_near_one(Fraction(128, 125))
        lo += k2 * (3 * ln54_lo + ln128_lo)
        hi += k2 * (3 * ln54_hi + ln128_hi)
    out_grid = 1_000_000_000
    return _floor_on_grid(lo, out_grid), _ceil_on_grid(hi, out_grid)


def compute_exact_grow_escrow_e_value(
    probs: Sequence[float],
    baseline_prices: Sequence[float | None],
    outcomes: Sequence[float | None],
    *,
    grid: int = 1_000_000,
) -> Fraction | None:
    """Exact GROW-optimal Radon-Nikodym likelihood-ratio e-value `prod_t (p_model(y_t) / p_mkt(y_t))`
    over all resolved binary OOS rows with a market touch `p_mkt in (0, 1)` (ZERO arbitrary mixing
    constants: `E_{p_mkt}[p_model(Y) / p_mkt(Y)] == 1` identically!)."""
    wealth = Fraction(1, 1)
    used = 0
    for p_f, b_f, y_f in zip(probs, baseline_prices, outcomes):
        if y_f is None or b_f is None:
            continue
        if y_f not in (0.0, 1.0):
            continue
        p_m = rat_from_float(float(b_f), denom=grid)
        p_q = rat_from_float(float(p_f), denom=grid)
        if not (0 < p_m < 1) or not (0 < p_q < 1):
            continue
        if y_f == 1.0:
            factor = p_q / p_m
        else:
            factor = (Fraction(1, 1) - p_q) / (Fraction(1, 1) - p_m)
        wealth = _floor_on_grid(wealth * factor, grid)
        used += 1
    return wealth if used > 0 else None


def compute_exact_kl_ball_certificate(
    *,
    outcomes: Sequence[float | None],
    pred_yes_probs: Sequence[float],
    scope_id: str,
    population_id: str,
    survival_alpha: Fraction = Fraction(1, 20),
) -> dict[str, object] | None:
    """Mint an observation-verified `LikelihoodKlBallCertificate` payload matching
    `rust/dataset/src/scoring.rs::LikelihoodKlBallCertificate::verified_from_observations`
    inequality-for-inequality!

    Returns `None` honestly whenever the resolved binary cohort has `0` samples, degenerate
    `yes_count in {0, T}`, non-positive likelihoods, or fails the i.i.d. fixed-Bernoulli
    candidate survival check (heterogeneous cohorts NEVER forge a fixed-Bernoulli KL ball!)."""
    if not (0 < survival_alpha < 1) or not scope_id or not population_id:
        return None
    grid = 1_000_000
    bin_outcomes: list[bool] = []
    bin_probs: list[Fraction] = []
    for y_f, p_f in zip(outcomes, pred_yes_probs):
        if y_f is None or y_f not in (0.0, 1.0):
            continue
        p_r = rat_from_float(float(p_f), denom=grid)
        if not (0 < p_r < 1):
            return None
        bin_outcomes.append(bool(y_f == 1.0))
        bin_probs.append(p_r)

    t_count = len(bin_outcomes)
    yes_count = sum(1 for y in bin_outcomes if y)
    if t_count == 0 or yes_count == 0 or yes_count == t_count:
        return None

    cand_yes_prob = Fraction(yes_count, t_count)
    min_lik = Fraction(1, 1)
    log_q_lo = Fraction(0, 1)
    log_q_hi = Fraction(0, 1)
    log_p_lo = Fraction(0, 1)

    for y, p_yes in zip(bin_outcomes, bin_probs):
        q_t = p_yes if y else (Fraction(1, 1) - p_yes)
        p_t = cand_yes_prob if y else (Fraction(1, 1) - cand_yes_prob)
        if q_t <= 0 or p_t <= 0:
            return None
        if q_t < min_lik:
            min_lik = q_t
        lq_lo, lq_hi = exact_ln_bounds(q_t)
        log_q_lo = _floor_on_grid(log_q_lo + lq_lo, grid)
        log_q_hi = _ceil_on_grid(log_q_hi + lq_hi, grid)
        lp_lo, _ = exact_ln_bounds(p_t)
        log_p_lo = _floor_on_grid(log_p_lo + lp_lo, grid)

    no_count = t_count - yes_count
    p_hat_no = Fraction(no_count, t_count)
    _, ln_yes_hi = exact_ln_bounds(cand_yes_prob)
    _, ln_no_hi = exact_ln_bounds(p_hat_no)
    l_emp_hi = _ceil_on_grid(yes_count * ln_yes_hi + no_count * ln_no_hi, grid)

    regret_upper = l_emp_hi - log_q_lo
    log_regret_bound_r = max(Fraction(0, 1), _ceil_on_grid(regret_upper, grid))

    inv_alpha = Fraction(1, 1) / survival_alpha
    ln_inv_alpha_lo, ln_inv_alpha_hi = exact_ln_bounds(inv_alpha)
    if (log_q_hi - log_p_lo) > ln_inv_alpha_lo:
        # Honest refusal: predictor rejected the fixed Bernoulli candidate at level alpha!
        return None

    kl_radius_upper_rho = _ceil_on_grid((ln_inv_alpha_hi + log_regret_bound_r) / t_count, grid)

    def _rstr(r: Fraction) -> str:
        return f"{r.numerator}/{r.denominator}"

    return {
        "outcomes": bin_outcomes,
        "pred_yes_probs": [_rstr(p) for p in bin_probs],
        "cand_yes_prob": _rstr(cand_yes_prob),
        "sample_count_t": t_count,
        "min_observed_likelihood": _rstr(min_lik),
        "log_regret_bound_r": _rstr(log_regret_bound_r),
        "survival_alpha": _rstr(survival_alpha),
        "kl_radius_upper_rho": _rstr(kl_radius_upper_rho),
        "scope_id": scope_id,
        "population_id": population_id,
    }
