"""Wave 3B Benchmark Suite: Separate-(P, Q) Cross-Asset Risk Transfer, Model-Free Option ES Bounds,
Adapted Dated American Snell Pricing, PQD Continuous-Mark Jensen Lift, and Live 3-Venue Catalog Scan.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import time

import numpy as np

from semarb.bridge import scan_live_catalog
from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.cross_asset import (
    OptionQuote,
    adapted_snell_american_put,
    forward_centered_binomial_put,
    mean_es_exact,
    model_free_option_es_bound,
    pqd_continuous_mark_es_gain,
    solve_separated_pq_hedge,
    survival_deadline_odds,
)


def run_benchmark_1_option_es_bound() -> dict:
    """Model-free option-chain ES upper bound vs. exact physical ES across Radon–Nikodym ceilings."""
    spot = Fraction(100)
    s_t = [
        Fraction(60), Fraction(72), Fraction(80), Fraction(85),
        Fraction(92), Fraction(100), Fraction(108), Fraction(115),
    ]
    q_law = [
        Fraction(1, 100),   # 0.01 -> 60
        Fraction(1, 50),    # 0.02 -> 72
        Fraction(1, 50),    # 0.02 -> 80  (exact 0.05 tail under Q)
        Fraction(1, 20),    # 0.05 -> 85
        Fraction(3, 20),    # 0.15 -> 92
        Fraction(7, 20),    # 0.35 -> 100
        Fraction(1, 4),     # 0.25 -> 108
        Fraction(3, 20),    # 0.15 -> 115
    ]
    assert sum(q_law) == Fraction(1)

    strikes = [Fraction(k) for k in (70, 75, 80, 85, 90, 95, 100, 105, 110)]
    quotes = [
        OptionQuote(
            strike=k,
            forward_put_price=sum((q * max(Fraction(0), k - s) for q, s in zip(q_law, s_t)), Fraction(0)),
        )
        for k in strikes
    ]
    losses = [spot - s for s in s_t]
    beta = Fraction(1, 20)

    # Physical laws with exact ||dP/dQ||_inf in {1.0, 1.25, 1.5}
    p_laws: list[tuple[str, Fraction, list[Fraction]]] = [
        ("RN_1.00_P_eq_Q", Fraction(1), q_law),
        (
            "RN_1.25_mild_stress",
            Fraction(5, 4),
            [
                Fraction(5, 400), Fraction(10, 400), Fraction(10, 400), Fraction(5, 80),
                Fraction(3, 20), Fraction(7, 20), Fraction(1, 4), Fraction(25, 200),
            ],
        ),
        (
            "RN_1.50_tail_stress",
            Fraction(3, 2),
            [
                Fraction(3, 200), Fraction(3, 100), Fraction(3, 100), Fraction(3, 40),
                Fraction(3, 20), Fraction(7, 20), Fraction(1, 4), Fraction(1, 10),
            ],
        ),
    ]

    rows = []
    for label, lam, p_law in p_laws:
        assert sum(p_law) == Fraction(1)
        exact_rn = max(p / q for p, q in zip(p_law, q_law))
        assert exact_rn == lam
        exact_es = mean_es_exact(losses, p_law, beta=beta, eta=Fraction(1))
        bound = model_free_option_es_bound(spot, quotes, beta=beta, lambda_bar=lam)
        per_k = dict(bound.per_strike_bounds)
        rows.append({
            "regime": label,
            "lambda_bar": float(lam),
            "exact_es_per_share": round(float(exact_es.full_es), 6),
            "model_free_upper_bound": round(float(bound.upper_bound_per_share), 6),
            "tightness_ratio": round(float(bound.upper_bound_per_share / exact_es.full_es), 6),
            "binding_otm_strike": float(bound.binding_strike),
            "atm_k100_bound": round(float(per_k[Fraction(100)]), 6),
            "itm_k110_bound": round(float(per_k[Fraction(110)]), 6),
        })
    return {"beta": float(beta), "spot": float(spot), "regimes": rows}


def run_benchmark_2_separated_pq_hedge() -> dict:
    """Separated-(P, Q) vs. naive diagonal Q == P hedge sizing over deep and finite-depth books."""
    V = Fraction(100_000)
    rel = [Fraction(130, 100), Fraction(100, 100), Fraction(85, 100), Fraction(65, 100)]
    l_drift = [Fraction(1, 20), Fraction(7, 10), Fraction(1, 5), Fraction(1, 20)]
    l_barbell = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 20), Fraction(3, 20)]
    laws = [l_drift, l_barbell]
    hedge_payoffs = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1, 5), Fraction(2)],
    ]

    deep_books = [
        OrderBookLadder(
            asks=(PriceLevel(Fraction(15, 100), Fraction(50_000)), PriceLevel(Fraction(22, 100), Fraction(50_000))),
            bids=(PriceLevel(Fraction(12, 100), Fraction(20_000)),),
        ),
        OrderBookLadder(
            asks=(PriceLevel(Fraction(35, 100), Fraction(40_000)), PriceLevel(Fraction(48, 100), Fraction(40_000))),
            bids=(PriceLevel(Fraction(30, 100), Fraction(20_000)),),
        ),
    ]
    thin_books = [
        OrderBookLadder(asks=(PriceLevel(Fraction(15, 100), Fraction(5_000)),), bids=()),
        OrderBookLadder(asks=(PriceLevel(Fraction(35, 100), Fraction(5_000)),), bids=()),
    ]
    beta = Fraction(3, 20)

    cert_sep = solve_separated_pq_hedge(
        base_portfolio_value=V,
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=deep_books,
        physical_laws_p=laws,
        pricing_laws_q=laws,
        beta=beta,
        eta=Fraction(1),
        diagonal_only=False,
    )
    cert_diag = solve_separated_pq_hedge(
        base_portfolio_value=V,
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=deep_books,
        physical_laws_p=laws,
        pricing_laws_q=laws,
        beta=beta,
        eta=Fraction(1),
        diagonal_only=True,
    )
    cert_thin = solve_separated_pq_hedge(
        base_portfolio_value=V,
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=thin_books,
        physical_laws_p=laws,
        pricing_laws_q=laws,
        beta=beta,
        eta=Fraction(1),
        diagonal_only=False,
    )

    # Evaluate naive diagonal hedge h_diag* on worst off-diagonal pair (P=l_drift, Q=l_barbell).
    mu_q1 = sum(q * u for q, u in zip(l_barbell, rel))
    ell0_q1 = [V * (Fraction(1) - u / mu_q1) for u in rel]
    base_01 = mean_es_exact(ell0_q1, l_drift, beta=beta).full_es
    ell_diag_01 = [
        ell0_q1[w] + cert_diag.hedge_cost - sum(cert_diag.hedge_quantities[i] * hedge_payoffs[i][w] for i in range(2))
        for w in range(4)
    ]
    naive_true_worst = base_01 - mean_es_exact(ell_diag_01, l_drift, beta=beta).full_es

    # Calm-only vs Alert-only regime switching
    cert_calm = solve_separated_pq_hedge(
        base_portfolio_value=V,
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=deep_books,
        physical_laws_p=[l_drift],
        pricing_laws_q=[l_drift],
        beta=beta,
    )
    cert_alert = solve_separated_pq_hedge(
        base_portfolio_value=V,
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=deep_books,
        physical_laws_p=[l_barbell],
        pricing_laws_q=[l_barbell],
        beta=beta,
    )

    return {
        "separated_deep": {
            "hedge_quantities": [round(float(x), 4) for x in cert_sep.hedge_quantities],
            "hedge_cost_usd": round(float(cert_sep.hedge_cost), 4),
            "certified_min_improvement_usd": round(float(cert_sep.certified_min_improvement), 4),
            "conjugate_upper_bound_usd": round(float(cert_sep.conjugate_upper_bound), 4),
            "exact_duality_gap_is_zero": cert_sep.duality_gap == Fraction(0),
            "solve_ms": round(cert_sep.solve_seconds * 1000.0, 3),
        },
        "diagonal_naive_deep": {
            "hedge_quantities": [round(float(x), 4) for x in cert_diag.hedge_quantities],
            "hedge_cost_usd": round(float(cert_diag.hedge_cost), 4),
            "claimed_diagonal_improvement_usd": round(float(cert_diag.certified_min_improvement), 4),
            "true_worst_separated_improvement_usd": round(float(naive_true_worst), 4),
            "diagonal_overstatement_usd": round(float(cert_diag.certified_min_improvement - naive_true_worst), 4),
            "diagonal_overstatement_pct": round(
                float((cert_diag.certified_min_improvement - naive_true_worst) / naive_true_worst) * 100.0, 2
            ),
            "separated_robustness_gain_vs_naive_usd": round(
                float(cert_sep.certified_min_improvement - naive_true_worst), 4
            ),
            "cash_saved_by_separated_usd": round(float(cert_diag.hedge_cost - cert_sep.hedge_cost), 4),
            "exact_duality_gap_is_zero": cert_diag.duality_gap == Fraction(0),
        },
        "separated_thin_depth_5000": {
            "hedge_quantities": [round(float(x), 4) for x in cert_thin.hedge_quantities],
            "hedge_cost_usd": round(float(cert_thin.hedge_cost), 4),
            "certified_min_improvement_usd": round(float(cert_thin.certified_min_improvement), 4),
            "conjugate_upper_bound_usd": round(float(cert_thin.conjugate_upper_bound), 4),
            "exact_duality_gap_is_zero": cert_thin.duality_gap == Fraction(0),
        },
        "regime_switching": {
            "calm_only_improvement_usd": round(float(cert_calm.certified_min_improvement), 4),
            "calm_only_cost_usd": round(float(cert_calm.hedge_cost), 4),
            "alert_only_improvement_usd": round(float(cert_alert.certified_min_improvement), 4),
            "alert_only_cost_usd": round(float(cert_alert.hedge_cost), 4),
        },
    }


def run_benchmark_3_snell_binomial_and_pqd() -> dict:
    """Floor-free binomial calibration, adapted Snell vs clairvoyant bias, and PQD continuous-mark Jensen lift."""
    sigmas = [0.0, 1e-6, 0.001, 0.003871, 0.01, 0.05, 0.20]
    binom_curve = []
    for s in sigmas:
        res = forward_centered_binomial_put(500.0, 500.0, 0.05, 0.0, 1.0, s, steps=400, american=True)
        binom_curve.append({
            "sigma": s,
            "price": round(res.price, 6),
            "zero_vol_floor": round(res.continuous_zero_vol_floor, 6),
        })

    # Adapted dated American Snell vs clairvoyant averaging across pre-revelation jumps.
    snell_cases = []
    for jump in (1, 2, 4, 8):
        s_res = adapted_snell_american_put(
            spot_t0=100,
            strike=100 + jump,
            world_spots_at_reveal=[100 - jump, 100 + 3 * jump],
            world_continuation_at_reveal=[2 * jump, 0],
            pricing_probs_q=[Fraction(1, 2), Fraction(1, 2)],
            discount_0_to_reveal=Fraction(1),
        )
        snell_cases.append({
            "jump_size": jump,
            "adapted_snell": float(s_res.adapted_snell_value),
            "clairvoyant_average": float(s_res.clairvoyant_world_average),
            "overstatement_usd": float(s_res.clairvoyant_overstatement),
            "overstatement_pct": round(float(s_res.clairvoyant_overstatement / s_res.adapted_snell_value) * 100.0, 2),
        })

    # Survival deadline updating ladder
    survival_curve = [
        {"F_elapsed": float(f), "Q_remaining": round(float(survival_deadline_odds(Fraction(1, 2), f)), 6)}
        for f in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1))
    ]

    # PQD Continuous-Mark Jensen Lift (n = 8,000 draws per regime, exact O(n_M log n_X) product profile)
    rng = np.random.default_rng(2026)
    t0 = time.perf_counter()
    losses_calm = rng.normal(0.0, 10_000.0, size=8000)
    losses_esc = rng.normal(42_000.0, 18_000.0, size=8000)
    pqd = pqd_continuous_mark_es_gain(
        world_loss_draws=[losses_calm, losses_esc],
        state_probs=[0.80, 0.20],
        binary_payoff_probs=[0.15, 0.70],
        continuous_mark_grids=[
            np.array([0.08, 0.15, 0.22]),
            np.array([0.58, 0.70, 0.82]),
        ],
        continuous_mark_weights=[
            np.array([0.25, 0.50, 0.25]),
            np.array([0.25, 0.50, 0.25]),
        ],
        hedge_qty=45_000.0,
        hedge_cost=45_000.0 * 0.28,
        beta=0.05,
    )
    pqd_ms = (time.perf_counter() - t0) * 1000.0

    return {
        "forward_centered_binomial": binom_curve,
        "adapted_snell_vs_clairvoyant": snell_cases,
        "survival_deadline_curve": survival_curve,
        "pqd_continuous_mark": {
            "draws_per_regime": 8000,
            "baseline_es_usd": round(pqd.baseline_es, 2),
            "binary_expiry_es_gain_usd": round(pqd.binary_expiry_es_gain, 2),
            "continuous_mark_es_gain_usd": round(pqd.continuous_mark_es_gain, 2),
            "jensen_lift_ratio": round(pqd.jensen_lift_ratio, 4),
            "runtime_ms": round(pqd_ms, 2),
        },
    }


def run_benchmark_4_live_catalog(catalog_path: Path | None) -> dict:
    """Read-only 3-venue catalog structural scan (Kalshi + PMUS + PM Intl signal-only)."""
    if catalog_path is None:
        return {"status": "skipped_catalog_unavailable", "db_path": None}
    try:
        if not catalog_path.exists():
            return {"status": "skipped_catalog_unavailable", "db_path": str(catalog_path)}
    except PermissionError:
        return {"status": "skipped_catalog_unavailable", "db_path": str(catalog_path)}
    rep = scan_live_catalog(catalog_path)
    return {
        "status": "ok",
        "db_path": rep.db_path,
        "scan_seconds": rep.scan_seconds,
        "total_events": rep.total_events,
        "executable_events": rep.executable_events,
        "signal_only_events": rep.signal_only_events,
        "range_above_cluster_count": len(rep.range_above_clusters),
        "top_range_above_clusters": [
            {
                "stem": c.stem,
                "end_date": c.end_date,
                "total_legs": c.total_legs,
                "venue": c.venue.value,
            }
            for c in rep.range_above_clusters[:5]
        ],
        "calendar_ladder_count": len(rep.calendar_ladders),
        "top_calendar_ladders": [
            {
                "venue": c.venue.value,
                "series_id": c.series_id,
                "title_sample": c.title_sample,
                "expiry_count": len(c.expiries),
                "total_markets": c.total_markets,
            }
            for c in rep.calendar_ladders[:5]
        ],
        "executable_cross_venue_pair_count": len(rep.executable_cross_venue_pairs),
        "top_executable_cross_venue_pairs": [
            {
                "event_a": f"{p.event_a.venue.value}:{p.event_a.title}",
                "event_b": f"{p.event_b.venue.value}:{p.event_b.title}",
                "token_jaccard": p.token_jaccard,
                "same_end_date": p.same_end_date,
                "both_executable": p.event_a.executable and p.event_b.executable,
            }
            for p in rep.executable_cross_venue_pairs[:5]
        ],
        "signal_cross_venue_pair_count": len(rep.signal_cross_venue_pairs),
        "top_signal_cross_venue_pairs": [
            {
                "event_a": f"{p.event_a.venue.value}:{p.event_a.title}",
                "event_b": f"{p.event_b.venue.value}:{p.event_b.title}",
                "token_jaccard": p.token_jaccard,
                "same_end_date": p.same_end_date,
                "signal_leg_executable": p.event_b.executable,
            }
            for p in rep.signal_cross_venue_pairs[:5]
        ],
        "pm_intl_executable_violations": sum(
            1 for p in rep.signal_cross_venue_pairs if p.event_b.executable
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 3B cross-asset & live catalog benchmark suite.")
    parser.add_argument(
        "--catalog",
        type=Path,
        default=Path("/Users/owenwassmer/dev/scenario-ledger/observations/catalog.sqlite"),
        help="Path to read-only scenario-ledger catalog SQLite database.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "reports" / "wave3b_benchmark.json",
        help="Output JSON report path.",
    )
    args = parser.parse_args()

    report = {
        "benchmark_1_model_free_option_es": run_benchmark_1_option_es_bound(),
        "benchmark_2_separated_pq_hedge": run_benchmark_2_separated_pq_hedge(),
        "benchmark_3_snell_binomial_and_pqd": run_benchmark_3_snell_binomial_and_pqd(),
        "benchmark_4_live_catalog_scan": run_benchmark_4_live_catalog(args.catalog),
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
