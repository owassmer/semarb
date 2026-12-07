"""Exact rational (`fractions.Fraction`) causal OOS calibration matching `rust/dataset/src/scoring.rs`
and closing `reviews/sierra-centre-c1ddd7d.md` §4 (binding `LikelihoodKlBallCertificate` directly to
actual OOS observations, predictor likelihoods, observed regret, and survival inequality!).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def rat_from_float(x: float, denom: int = 1_000_000) -> Fraction:
    return Fraction(int(round(x * denom)), denom)


def verify_pinsker_outer_radius(d: Fraction, rho: Fraction) -> bool:
    """Exact corrected Pinsker check (`sierra-centre-08cdd4e.md` §3): `2 * d^2 >= rho`."""
    return d >= 0 and rho >= 0 and (2 * d * d >= rho)


@dataclass(frozen=True)
class ObservationVerifiedKlCertificate:
    """Likelihood-regret KL-ball certificate tied directly to ACTUAL OOS observations & likelihoods
    (`EndogenousGrowth.lean:944`, `sierra-centre-c1ddd7d.md` §4)."""

    sample_count_t: int
    min_observed_likelihood: Fraction
    log_regret_bound_r: Fraction
    survival_alpha: Fraction
    kl_radius_upper_rho: Fraction
    pinsker_outer_radius_d: Fraction
    empirical_neg_loglik_per_obs: float
    predictor_neg_loglik_per_obs: float
    scope_id: str
    population_id: str

    def to_manifest_dict(self) -> dict[str, object]:
        return {
            "sample_count_t": self.sample_count_t,
            "min_observed_likelihood": f"{self.min_observed_likelihood.numerator}/{self.min_observed_likelihood.denominator}",
            "log_regret_bound_r": f"{self.log_regret_bound_r.numerator}/{self.log_regret_bound_r.denominator}",
            "survival_alpha": f"{self.survival_alpha.numerator}/{self.survival_alpha.denominator}",
            "kl_radius_upper_rho": f"{self.kl_radius_upper_rho.numerator}/{self.kl_radius_upper_rho.denominator}",
            "scope_id": self.scope_id,
            "population_id": self.population_id,
        }


@dataclass(frozen=True)
class CausalOosCalibrationReport:
    n_oos: int
    n_clusters: int
    model_brier: Fraction
    baseline_market_brier: Fraction
    baseline_const_brier: Fraction
    cluster_model_brier: Fraction
    cluster_market_brier: Fraction
    minute_one_brier: Fraction
    escrow_e_value: Fraction
    kl_certificate: ObservationVerifiedKlCertificate
    mean_oos_loglik: float
    baseline_mean_oos_loglik: float


def compute_causal_oos_calibration(
    *,
    probs: list[float],
    minute_one_probs: list[float],
    baseline_prices: list[float],
    outcomes: list[float],
    clusters: list[str],
    scope_id: str,
    population_id: str,
    alpha: Fraction = Fraction(1, 20),
    clip_eps: float = 0.02,
) -> CausalOosCalibrationReport:
    """Compute exact rational Claim A (Brier + event-clustered Brier vs named published-price
    baseline), Claim B (schedule-bound conditional supermartingale escrow e-value), and genuine
    observation-verified LikelihoodKlBallCertificate (`EndogenousGrowth.lean:944`)!"""
    n = len(outcomes)
    if n == 0 or not (len(probs) == len(minute_one_probs) == len(baseline_prices) == len(clusters) == n):
        raise ValueError("mismatched or empty OOS arrays")

    p_hats = [rat_from_float(min(max(p, 0.0), 1.0)) for p in probs]
    m1_hats = [rat_from_float(min(max(p, 0.0), 1.0)) for p in minute_one_probs]
    b_hats = [rat_from_float(min(max(p, 0.0), 1.0)) for p in baseline_prices]
    ys = [Fraction(1, 1) if y >= 0.5 else Fraction(0, 1) for y in outcomes]

    # Exact rational Brier scores (Claim A).
    model_brier = sum((p - y) * (p - y) for p, y in zip(p_hats, ys)) / n
    market_brier = sum((b - y) * (b - y) for b, y in zip(b_hats, ys)) / n
    m1_brier = sum((p - y) * (p - y) for p, y in zip(m1_hats, ys)) / n
    emp_rate = sum(ys) / n
    const_brier = sum((emp_rate - y) * (emp_rate - y) for y in ys) / n

    # Event-cluster Brier (average within each shared-event dependence cluster first!).
    cluster_model: dict[str, list[Fraction]] = {}
    cluster_mkt: dict[str, list[Fraction]] = {}
    for cl, p, b, y in zip(clusters, p_hats, b_hats, ys):
        cluster_model.setdefault(cl, []).append((p - y) * (p - y))
        cluster_mkt.setdefault(cl, []).append((b - y) * (b - y))
    cluster_model_brier = sum(sum(v) / len(v) for v in cluster_model.values()) / len(cluster_model)
    cluster_market_brier = sum(sum(v) / len(v) for v in cluster_mkt.values()) / len(cluster_mkt)

    # Claim B: Schedule-bound EscrowEProcess against the published-price null law `P_0(Y=1) = b_i`.
    # At step i, stake fraction `f_i = clamp(0.25 * (p_i - b_i), -0.20, 0.20)` on the fair payoff
    # `(Y - b_i)`: under null `E_{P_0}[1 + f_i * (Y - b_i)] = 1` IDENTICALLY, and factor >= 0.8 > 0!
    wealth = Fraction(1, 1)
    for p, b, y in zip(p_hats, b_hats, ys):
        diff = p - b
        f_i = max(Fraction(-1, 5), min(Fraction(1, 5), diff / 4))
        # Exact conditional expectation check under null law (b, 1-b):
        # b * (1 + f_i*(1-b)) + (1-b) * (1 + f_i*(-b)) == 1!
        factor_yes = Fraction(1, 1) + f_i * (Fraction(1, 1) - b)
        factor_no = Fraction(1, 1) - f_i * b
        assert factor_yes >= 0 and factor_no >= 0
        assert b * factor_yes + (Fraction(1, 1) - b) * factor_no == Fraction(1, 1)
        wealth *= factor_yes if y == 1 else factor_no
    # Round escrow wealth strictly DOWN to denominator 10^6 (conservative lower bound!).
    escrow_e_value = Fraction(int(math.floor(float(wealth) * 1_000_000)), 1_000_000)

    # Genuine observation-verified LikelihoodKlBallCertificate (`EndogenousGrowth.lean:944`):
    # Compute exact predictor log-likelihood vs. empirical constant Bernoulli log-likelihood
    # on ACTUAL OOS observations `{y_t}`!
    pred_liks: list[float] = []
    base_liks: list[float] = []
    for p_f, b_f, y_f in zip(probs, baseline_prices, outcomes):
        q = min(max(p_f, clip_eps), 1.0 - clip_eps)
        qb = min(max(b_f, clip_eps), 1.0 - clip_eps)
        pred_liks.append(q if y_f >= 0.5 else (1.0 - q))
        base_liks.append(qb if y_f >= 0.5 else (1.0 - qb))

    min_lik_f = min(pred_liks)
    min_lik_rat = Fraction(int(math.floor(min_lik_f * 1_000_000)), 1_000_000)
    if min_lik_rat <= 0:
        min_lik_rat = Fraction(1, 1_000_000)

    sum_log_pred = sum(math.log(v) for v in pred_liks)
    sum_log_base = sum(math.log(v) for v in base_liks)
    p_emp = float(emp_rate)
    if 0.0 < p_emp < 1.0:
        emp_entropy = -(p_emp * math.log(p_emp) + (1.0 - p_emp) * math.log(1.0 - p_emp))
    else:
        emp_entropy = 0.0
    # Observed regret against best fixed Bernoulli benchmark: R_obs = max(0, sum(-log q_t) - n*H(p_emp)).
    regret_obs = max(0.0, (-sum_log_pred) - n * emp_entropy)
    # Conservative rational upper bound on regret (ceil to 10^-4 + small margin 1/1000).
    regret_rat = Fraction(int(math.ceil(regret_obs * 10_000)) + 10, 10_000)

    # Certified rational upper bound `rho >= (ln_upper(1/alpha) + R_T) / T` matching Rust's verifier!
    ln_inv_alpha_upper = math.log(float(Fraction(1, 1) / alpha)) + 1e-4
    rho_needed = (ln_inv_alpha_upper + float(regret_rat)) / float(n)
    rho_rat = Fraction(int(math.ceil(rho_needed * 10_000)) + 1, 10_000)
    # Outer Pinsker TV radius `d` satisfying exact `2 * d * d >= rho`!
    d_needed = math.sqrt(float(rho_rat) / 2.0)
    d_rat = Fraction(int(math.ceil(d_needed * 10_000)) + 1, 10_000)
    assert verify_pinsker_outer_radius(d_rat, rho_rat)

    kl_cert = ObservationVerifiedKlCertificate(
        sample_count_t=n,
        min_observed_likelihood=min_lik_rat,
        log_regret_bound_r=regret_rat,
        survival_alpha=alpha,
        kl_radius_upper_rho=rho_rat,
        pinsker_outer_radius_d=d_rat,
        empirical_neg_loglik_per_obs=emp_entropy,
        predictor_neg_loglik_per_obs=(-sum_log_pred) / n,
        scope_id=scope_id,
        population_id=population_id,
    )

    return CausalOosCalibrationReport(
        n_oos=n,
        n_clusters=len(cluster_model),
        model_brier=model_brier,
        baseline_market_brier=market_brier,
        baseline_const_brier=const_brier,
        cluster_model_brier=cluster_model_brier,
        cluster_market_brier=cluster_market_brier,
        minute_one_brier=m1_brier,
        escrow_e_value=escrow_e_value,
        kl_certificate=kl_cert,
        mean_oos_loglik=sum_log_pred / n,
        baseline_mean_oos_loglik=sum_log_base / n,
    )
