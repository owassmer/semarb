"""Wave 3B tests: Separate-(P, Q) cross-asset risk transfer, option ES bounds,
adapted dated American Snell trees, PQD continuous marks, and live catalog scanner.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sqlite3

import numpy as np
import pytest

from semarb.bridge import scan_live_catalog
from semarb.core.clash_duality import PriceLevel, OrderBookLadder
from semarb.dynamic import VenueKind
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


def test_mean_es_exact_and_measure_separation() -> None:
    losses = [Fraction(0), Fraction(100), Fraction(400), Fraction(1000)]
    p_phys = [Fraction(1, 2), Fraction(1, 4), Fraction(3, 20), Fraction(1, 10)]
    beta = Fraction(1, 5)  # 80% ES -> 0.10 mass at 1000 + 0.10 mass at 400
    eta = Fraction(1, 2)

    rep = mean_es_exact(losses, p_phys, beta=beta, eta=eta)
    assert rep.expected_loss == Fraction(185)  # 0 + 25 + 60 + 100
    assert rep.expected_pnl == Fraction(-185)
    assert rep.full_es == Fraction(700)  # (1/2)*1000 + (1/2)*400
    assert rep.centered_es == Fraction(515)  # 700 - 185 (never conflated with full ES!)
    assert rep.mean_es == Fraction(885, 2)  # 0.5*185 + 0.5*700
    assert rep.var_threshold == Fraction(400)
    assert sum(rep.tail_weights) == Fraction(1)
    assert all(Fraction(0) <= r <= p / beta for r, p in zip(rep.tail_weights, p_phys))

    # Strict (P, Q) separation: shifting pricing law Q changes placed losses even when P is fixed.
    q_price = [Fraction(3, 5), Fraction(1, 5), Fraction(3, 20), Fraction(1, 20)]
    rel = [Fraction(105, 100), Fraction(98, 100), Fraction(88, 100), Fraction(70, 100)]
    mu_p = sum(p * u for p, u in zip(p_phys, rel))
    mu_q = sum(q * u for q, u in zip(q_price, rel))
    ell_diag = [Fraction(1000) * (Fraction(1) - u / mu_p) for u in rel]
    ell_sep = [Fraction(1000) * (Fraction(1) - u / mu_q) for u in rel]
    rep_diag = mean_es_exact(ell_diag, p_phys, beta=beta, eta=Fraction(1))
    rep_sep = mean_es_exact(ell_sep, p_phys, beta=beta, eta=Fraction(1))
    assert rep_sep.full_es != rep_diag.full_es
    assert rep_sep.expected_loss != Fraction(0)
    assert rep_diag.expected_loss == Fraction(0)


def test_model_free_option_es_bound() -> None:
    # Discrete terminal prices S_T with E_Q[S_T] = 100.
    spot = Fraction(100)
    s_t = [Fraction(65), Fraction(80), Fraction(90), Fraction(100), Fraction(110), Fraction(115)]
    q_law = [
        Fraction(1, 50),   # 0.02 -> 65
        Fraction(3, 100),  # 0.03 -> 80  (cumulative 0.05 tail under Q!)
        Fraction(1, 10),   # 0.10 -> 90
        Fraction(4, 10),   # 0.40 -> 100
        Fraction(3, 10),   # 0.30 -> 110
        Fraction(3, 20),   # 0.15 -> 115
    ]
    assert sum(q_law) == Fraction(1)
    # Stressed physical law P with max_w P_w / Q_w == 3/2.
    p_stressed = [
        Fraction(3, 100),  # 1.5 * 0.02
        Fraction(9, 200),  # 1.5 * 0.03
        Fraction(1, 10),   # 1.0 * 0.10
        Fraction(4, 10),   # 1.0 * 0.40
        Fraction(11, 40),  # 0.275
        Fraction(3, 20),   # 0.15
    ]
    assert sum(p_stressed) == Fraction(1)
    rn_max = max(p / q for p, q in zip(p_stressed, q_law))
    assert rn_max == Fraction(3, 2)

    strikes = [Fraction(70), Fraction(75), Fraction(80), Fraction(85), Fraction(90), Fraction(95), Fraction(100), Fraction(105)]
    quotes = [
        OptionQuote(
            strike=k,
            forward_put_price=sum((q * max(Fraction(0), k - s) for q, s in zip(q_law, s_t)), Fraction(0)),
        )
        for k in strikes
    ]
    beta = Fraction(1, 20)
    losses = [spot - s for s in s_t]

    # Case 1: P = Q (lambda_bar = 1). Exact VaR strike K = 80 lies in the strip -> exact tightness!
    exact_q = mean_es_exact(losses, q_law, beta=beta, eta=Fraction(1))
    bound_q = model_free_option_es_bound(spot, quotes, beta=beta, lambda_bar=Fraction(1))
    assert bound_q.upper_bound_per_share == exact_q.full_es
    assert bound_q.binding_strike == Fraction(80)
    atm_bound_q = dict(bound_q.per_strike_bounds)[Fraction(100)]
    assert bound_q.upper_bound_per_share < atm_bound_q

    # Case 2: P != Q with ||dP/dQ||_inf = 3/2 -> nonparametric bound strictly dominates exact ES_P!
    exact_p = mean_es_exact(losses, p_stressed, beta=beta, eta=Fraction(1))
    bound_p = model_free_option_es_bound(spot, quotes, beta=beta, lambda_bar=rn_max)
    assert bound_p.upper_bound_per_share >= exact_p.full_es
    assert bound_p.binding_strike < spot
    assert bound_p.upper_bound_per_share < dict(bound_p.per_strike_bounds)[Fraction(100)]


def test_forward_centered_binomial_floor_free_and_coherent_zero_vol() -> None:
    # Calibration well below CRR's artificial stability floor |r-q|*sqrt(T/N) = 0.0025:
    sigmas = [0.0, 1e-6, 0.001, 0.003871, 0.01, 0.05, 0.20]
    results = [
        forward_centered_binomial_put(500.0, 500.0, 0.05, 0.0, 1.0, s, steps=400, american=True)
        for s in sigmas
    ]
    assert results[0].price == pytest.approx(results[0].continuous_zero_vol_floor, abs=1e-12)
    for res in results:
        assert res.price >= res.continuous_zero_vol_floor - 1e-12
    for prev, curr in zip(results, results[1:]):
        assert curr.price >= prev.price - 1e-12
    assert results[-1].price > results[0].price + 10.0

    # Interior continuous-time American zero-vol maximum when q > r > 0:
    res_interior = forward_centered_binomial_put(50.0, 120.0, 0.04, 0.12, 5.0, 0.0, steps=200, american=True)
    end_intrinsic = max(120.0 - 50.0, 120.0 * np.exp(-0.20) - 50.0 * np.exp(-0.60))
    assert res_interior.continuous_zero_vol_floor > end_intrinsic + 0.5
    assert res_interior.price == pytest.approx(res_interior.continuous_zero_vol_floor, abs=1e-12)


def test_adapted_snell_american_put_and_survival_odds() -> None:
    # Exact Stage 11 Theorem 4.6 counterexample: adapted = 1 vs clairvoyant = 3/2!
    res = adapted_snell_american_put(
        spot_t0=100,
        strike=101,
        world_spots_at_reveal=[99, 103],
        world_continuation_at_reveal=[2, 0],
        pricing_probs_q=[Fraction(1, 2), Fraction(1, 2)],
        discount_0_to_reveal=Fraction(1),
    )
    assert res.adapted_snell_value == Fraction(1)
    assert res.clairvoyant_world_average == Fraction(3, 2)
    assert res.clairvoyant_overstatement == Fraction(1, 2)
    assert res.optimal_pre_revelation_exercise is True

    # Survival deadline odds Q(event | tau > t) = q*(1 - F(t)) / (1 - q*F(t))
    odds = [
        survival_deadline_odds(Fraction(1, 2), f)
        for f in (Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1))
    ]
    assert odds == [Fraction(1, 2), Fraction(2, 5), Fraction(1, 4), Fraction(0)]


def test_separated_pq_hedge_zero_gap_diagonal_overstatement_and_depth_cap() -> None:
    # 4 worlds: boom, flat, drift_down (unhedged), event_crash (hedged).
    # Law 0 (drift-heavy, low mean): bad P (event_crash is only 1/3 of beta=0.15 tail), good Q (low mu_0).
    # Law 1 (barbell, high mean): good P (event_crash is 100% of beta=0.15 tail), bad Q (high mu_1 compresses spread).
    # Off-diagonal (P=Law 0, Q=Law 1) combines BOTH worst factors -> strictly harder than diagonal P == Q!
    rel = [Fraction(130, 100), Fraction(100, 100), Fraction(85, 100), Fraction(65, 100)]
    l_drift = [Fraction(1, 20), Fraction(7, 10), Fraction(1, 5), Fraction(1, 20)]
    l_barbell = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 20), Fraction(3, 20)]
    laws = [l_drift, l_barbell]

    # Hedge 0: binary event contract paying [0, 0, 0, 1]; Hedge 1: put-proxy paying [0, 0, 1/5, 2].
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

    cert_deep = solve_separated_pq_hedge(
        base_portfolio_value=Fraction(100_000),
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=deep_books,
        physical_laws_p=laws,
        pricing_laws_q=laws,
        beta=Fraction(3, 20),
        eta=Fraction(1),
        allow_short_hedges=False,
    )
    cert_diag_only = solve_separated_pq_hedge(
        base_portfolio_value=Fraction(100_000),
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=deep_books,
        physical_laws_p=laws,
        pricing_laws_q=laws,
        beta=Fraction(3, 20),
        eta=Fraction(1),
        allow_short_hedges=False,
        diagonal_only=True,
    )
    assert cert_deep.duality_gap == Fraction(0)
    assert cert_diag_only.duality_gap == Fraction(0)
    assert cert_deep.certified_min_improvement > Fraction(0)
    # Naive diagonal Q == P solver over-sizes the hedge and strictly overstates worst-case ES gain!
    assert cert_diag_only.certified_min_improvement > cert_deep.certified_min_improvement
    assert cert_diag_only.hedge_quantities[1] > cert_deep.hedge_quantities[1]
    # Evaluating the naive diagonal hedge on the off-diagonal (P=l_drift, Q=l_barbell) drops BELOW cert_deep!
    mu_q1 = sum(q * u for q, u in zip(l_barbell, rel))
    ell0_q1 = [Fraction(100_000) * (Fraction(1) - u / mu_q1) for u in rel]
    base_es_01 = mean_es_exact(ell0_q1, l_drift, beta=Fraction(3, 20)).full_es
    ell_diag_01 = [
        ell0_q1[w] + cert_diag_only.hedge_cost - sum(cert_diag_only.hedge_quantities[i] * hedge_payoffs[i][w] for i in range(2))
        for w in range(4)
    ]
    naive_true_01 = base_es_01 - mean_es_exact(ell_diag_01, l_drift, beta=Fraction(3, 20)).full_es
    assert naive_true_01 < cert_deep.certified_min_improvement < cert_diag_only.certified_min_improvement

    # Tight finite-depth cap (5,000 units per instrument) -> exact 0 gap and capped position!
    thin_books = [
        OrderBookLadder(asks=(PriceLevel(Fraction(15, 100), Fraction(5_000)),), bids=()),
        OrderBookLadder(asks=(PriceLevel(Fraction(35, 100), Fraction(5_000)),), bids=()),
    ]
    cert_thin = solve_separated_pq_hedge(
        base_portfolio_value=Fraction(100_000),
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=thin_books,
        physical_laws_p=laws,
        pricing_laws_q=laws,
        beta=Fraction(3, 20),
        eta=Fraction(1),
        allow_short_hedges=False,
    )
    assert cert_thin.duality_gap == Fraction(0)
    assert all(Fraction(0) <= q <= Fraction(5_000) for q in cert_thin.hedge_quantities)
    assert cert_thin.certified_min_improvement < cert_deep.certified_min_improvement

    # Two-sided short hedges + Mean-ES blend (eta = 3/4): still exact 0 duality gap!
    cert_two_sided = solve_separated_pq_hedge(
        base_portfolio_value=Fraction(100_000),
        world_relatives=rel,
        hedge_payoffs=hedge_payoffs,
        hedge_books=deep_books,
        physical_laws_p=laws,
        pricing_laws_q=laws,
        beta=Fraction(3, 20),
        eta=Fraction(3, 4),
        allow_short_hedges=True,
    )
    assert cert_two_sided.duality_gap == Fraction(0)
    assert cert_two_sided.certified_min_improvement >= Fraction(0)


def test_pqd_continuous_mark_jensen_lift() -> None:
    rng = np.random.default_rng(42)
    losses_calm = rng.normal(0.0, 10_000.0, size=4000)
    losses_esc = rng.normal(40_000.0, 18_000.0, size=4000)

    # Same conditional mean E[H | W] = (0.15, 0.70), lower conditional dispersion via continuous mark!
    res = pqd_continuous_mark_es_gain(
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
    assert res.binary_expiry_es_gain > 0.0
    assert res.continuous_mark_es_gain > res.binary_expiry_es_gain
    assert res.jensen_lift_ratio > 1.25

    # Exact identity check when continuous mark grid IS the binary {0, 1} distribution.
    res_id = pqd_continuous_mark_es_gain(
        world_loss_draws=[losses_calm, losses_esc],
        state_probs=[0.80, 0.20],
        binary_payoff_probs=[0.15, 0.70],
        continuous_mark_grids=[np.array([0.0, 1.0]), np.array([0.0, 1.0])],
        continuous_mark_weights=[np.array([0.85, 0.15]), np.array([0.30, 0.70])],
        hedge_qty=45_000.0,
        hedge_cost=45_000.0 * 0.28,
        beta=0.05,
    )
    assert res_id.continuous_mark_es_gain == pytest.approx(res_id.binary_expiry_es_gain, abs=1e-9)
    assert res_id.jensen_lift_ratio == pytest.approx(1.0, abs=1e-9)


def test_live_catalog_scanner_fixture(tmp_path: Path) -> None:
    db_path = tmp_path / "catalog.sqlite"
    conn = sqlite3.connect(db_path)
    conn.executescript(
        """
        CREATE TABLE event (
            key TEXT PRIMARY KEY,
            venue TEXT NOT NULL,
            event_id TEXT NOT NULL,
            series_id TEXT NOT NULL,
            title TEXT NOT NULL,
            sub_title TEXT NOT NULL,
            end_date TEXT NOT NULL,
            market_count INTEGER NOT NULL,
            buckets_json TEXT NOT NULL,
            is_excluded_fts INTEGER NOT NULL DEFAULT 0
        );
        CREATE VIRTUAL TABLE event_fts USING fts5(title, sub_title, content='');
        """
    )
    rows = [
        ("pmus:btc-range-wk-2026-12-04", "polymarket_us", "btc-range-wk-2026-12-04", "btc-wk",
         "Bitcoin price range on Dec 4", "Weekly BTC range", "2026-12-04T23:59:00Z", 12, '["Crypto"]'),
        ("pmus:btc-above-wk-2026-12-04", "polymarket_us", "btc-above-wk-2026-12-04", "btc-wk",
         "Bitcoin price above on Dec 4", "Weekly BTC threshold", "2026-12-04T23:59:00Z", 10, '["Crypto"]'),
        ("kalshi:KX10Y-DEC", "kalshi", "KX10Y-DEC", "KX10YRRATEEVENT",
         "10-Year Treasury Yield December 2026", "Rates ladder", "2026-12-31T23:59:00Z", 20, '["Economics"]'),
        ("kalshi:KX10Y-JAN", "kalshi", "KX10Y-JAN", "KX10YRRATEEVENT",
         "10-Year Treasury Yield January 2027", "Rates ladder", "2027-01-31T23:59:00Z", 20, '["Economics"]'),
        ("kalshi:KX10Y-FEB", "kalshi", "KX10Y-FEB", "KX10YRRATEEVENT",
         "10-Year Treasury Yield February 2027", "Rates ladder", "2027-02-28T23:59:00Z", 20, '["Economics"]'),
        ("pmus:us-gas-dec-2026", "polymarket_us", "us-gas-dec-2026", "gas-us",
         "US National Gas Prices December 2026", "Retail gasoline average", "2026-12-31T23:59:00Z", 8, '["Economics"]'),
        ("kalshi:KXGAS-26DEC", "kalshi", "KXGAS-26DEC", "KXGAS",
         "US National Gas Prices December 2026", "Retail gasoline average", "2026-12-31T23:59:00Z", 9, '["Economics"]'),
        ("kalshi:KXCAB-26", "kalshi", "KXCAB-26", "KXCAB",
         "Trump Administration Cabinet Departures 2026", "White House officials", "2026-12-31T23:59:00Z", 15, '["Politics"]'),
        ("pm:trump-cabinet-2026", "polymarket", "trump-cabinet-2026", "pm-cab",
         "Trump Administration Cabinet Departures 2026", "White House officials", "2026-12-31T23:59:00Z", 18, '["Politics"]'),
    ]
    for r in rows:
        cur = conn.execute(
            "INSERT INTO event (key, venue, event_id, series_id, title, sub_title, end_date, market_count, buckets_json) "
            "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            r,
        )
        conn.execute("INSERT INTO event_fts(rowid, title, sub_title) VALUES (?, ?, ?)", (cur.lastrowid, r[4], r[5]))
    conn.commit()
    conn.close()

    rep = scan_live_catalog(db_path)
    assert rep.total_events == 9
    assert rep.executable_events == 8
    assert rep.signal_only_events == 1

    assert len(rep.range_above_clusters) == 1
    assert rep.range_above_clusters[0].total_legs == 22
    assert rep.range_above_clusters[0].venue is VenueKind.PMUS

    assert len(rep.calendar_ladders) == 1
    assert rep.calendar_ladders[0].series_id == "KX10YRRATEEVENT"
    assert rep.calendar_ladders[0].expiries == ("2026-12-31", "2027-01-31", "2027-02-28")
    assert rep.calendar_ladders[0].total_markets == 60

    assert len(rep.executable_cross_venue_pairs) >= 1
    exec_p = rep.executable_cross_venue_pairs[0]
    assert exec_p.event_a.executable is True
    assert exec_p.event_b.executable is True
    assert exec_p.same_end_date is True
    assert exec_p.token_jaccard >= 0.99

    assert len(rep.signal_cross_venue_pairs) >= 1
    sig_p = rep.signal_cross_venue_pairs[0]
    assert sig_p.event_a.venue is VenueKind.KALSHI and sig_p.event_a.executable is True
    assert sig_p.event_b.venue is VenueKind.PM_INTL_SIGNAL and sig_p.event_b.executable is False
