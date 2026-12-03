"""Wave 4B offline unit tests: live digital-option surface & deltas, Coinbase CFM nano perp
delta-hedging, and automated CF Benchmarks / venue settlement reconciliation.
"""

from __future__ import annotations

from fractions import Fraction
import time

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live import (
    AssetPriceTerms,
    CoinbaseCFMPerpHedger,
    LiveBookSnapshot,
    LiveDigitalSurface,
    LiveTradePrint,
    PaperTradingBroker,
    digital_above_price_and_delta,
    reconcile_expiry_settlement,
    terms_fair_prob_and_delta,
)


def test_digital_surface_and_partition_delta_conservation() -> None:
    spot = 56_000.0
    sigma = 0.60
    tau = 1.0 / (365.0 * 24.0)  # 1 hour

    p_lo, d_lo = digital_above_price_and_delta(spot, 55_500.0, sigma, tau)
    p_atm, d_atm = digital_above_price_and_delta(spot, 56_000.0, sigma, tau)
    p_hi, d_hi = digital_above_price_and_delta(spot, 56_500.0, sigma, tau)
    assert p_lo > p_atm > p_hi
    assert 0.48 < p_atm < 0.52
    assert d_atm > d_lo > 0.0 and d_atm > d_hi > 0.0

    # Partition conservation: below 55.5k + range [55.5k, 56.5k] + above 56.5k == (1.0, 0.0 delta)!
    t_below = AssetPriceTerms("below", upper=Fraction(55_500), asset="BTC", index_symbol="BRTI")
    t_band = AssetPriceTerms("range", lower=Fraction(55_500), upper=Fraction(56_500), asset="BTC", index_symbol="BRTI")
    t_above = AssetPriceTerms("above", lower=Fraction(56_500), asset="BTC", index_symbol="BRTI")
    p1, d1 = terms_fair_prob_and_delta(t_below, spot, sigma, tau)
    p2, d2 = terms_fair_prob_and_delta(t_band, spot, sigma, tau)
    p3, d3 = terms_fair_prob_and_delta(t_above, spot, sigma, tau)
    assert p1 + p2 + p3 == pytest.approx(1.0, abs=1e-12)
    assert d1 + d2 + d3 == pytest.approx(0.0, abs=1e-12)

    # EWMA live volatility tracker stays cleanly bounded and reacts to jumps.
    surf = LiveDigitalSurface(default_sigma_ann=0.40, min_sigma_ann=0.20, max_sigma_ann=2.00)
    ts = 1_796_286_900_000
    px = 56_000.0
    for i in range(40):
        px *= 1.0015 if i % 2 == 0 else 0.9985
        surf.update(px, ts + i * 1000)
    assert surf.samples == 39
    assert surf.sigma_ann > 0.80
    assert surf.sigma_ann <= 2.00


def test_coinbase_cfm_perp_hedger_delta_neutralization_and_pnl() -> None:
    spot = Fraction(56_000)
    sigma = 0.55
    tau = 2.0 / (365.0 * 24.0)  # 2 hours

    # Long 500 ATM digital Above(56,000) contracts -> significant positive BTC delta!
    terms = AssetPriceTerms("above", lower=Fraction(56_000), asset="BTC", index_symbol="BRTI")
    key = (VenueKind.PMUS, "btc-above-56k")
    positions = {key: Fraction(500)}
    terms_by_key = {key: terms}

    hedger = CoinbaseCFMPerpHedger(
        product_id="BIP-20DEC30-CDE",
        contract_size_asset=Fraction(1, 100),  # 0.01 BTC/contract (~$560 notional)
        taker_fee_rate=Fraction(6, 10_000),
        deadband_usd=Fraction(100),
        min_binary_exposure_usd=Fraction(250),
        min_tau_seconds_to_hedge=600.0,
        max_abs_contracts=10,
    )
    # Anti-churn regression guard: 1-contract ($1) binary or < 10 min pin window MUST NOT open a $560 perp!
    assert hedger.rebalance_if_needed(
        {key: Fraction(1)}, terms_by_key, spot_price=spot, perp_mark_price=spot, sigma_ann=sigma, tau_years=tau
    ) is None
    assert hedger.rebalance_if_needed(
        positions, terms_by_key, spot_price=spot, perp_mark_price=spot, sigma_ann=sigma, tau_years=120.0 / (365.0 * 86400.0)
    ) is None

    delta_before = hedger.compute_portfolio_delta_asset(positions, terms_by_key, spot=float(spot), sigma_ann=sigma, tau_years=tau)
    assert delta_before > 0.0

    tr = hedger.rebalance_if_needed(
        positions,
        terms_by_key,
        spot_price=spot,
        perp_mark_price=spot,
        sigma_ann=sigma,
        tau_years=tau,
    )
    assert tr is not None
    assert tr.delta_contracts < 0  # Short nano BTC perp to hedge long digital call delta!
    assert abs(tr.portfolio_delta_after_usd) < abs(tr.portfolio_delta_before_usd)
    assert hedger.net_contracts == tr.delta_contracts
    assert tr.fee_usd == abs(Fraction(tr.delta_contracts)) * Fraction(1, 100) * spot * Fraction(6, 10_000)

    # Spot falls by $1,000 -> short perp hedge earns +|contracts| * 0.01 * $1,000 minus round-trip fees!
    n_short = -hedger.net_contracts
    close_tr = hedger.flatten_at_settlement(Fraction(55_000))
    assert close_tr is not None
    assert hedger.net_contracts == 0
    expected_gross = Fraction(n_short) * Fraction(1, 100) * Fraction(1_000)
    assert hedger.realized_pnl_usd == expected_gross
    assert hedger.total_pnl_usd(Fraction(55_000)) == expected_gross - hedger.total_fees_usd


def test_automated_settlement_reconciliation_and_collateral_release() -> None:
    t0 = 100_000_000_000
    exp_a = "2026-12-03T09:00:00Z"
    exp_b = "2026-12-03T22:00:00Z"

    t_win = AssetPriceTerms("above", lower=Fraction(55_500), asset="BTC", index_symbol="BRTI", expiry_iso=exp_a)
    t_lose = AssetPriceTerms("above", lower=Fraction(56_500), asset="BTC", index_symbol="BRTI", expiry_iso=exp_a)
    t_later = AssetPriceTerms("above", lower=Fraction(56_000), asset="BTC", index_symbol="BRTI", expiry_iso=exp_b)

    broker = PaperTradingBroker(
        starting_cash_by_venue={VenueKind.PMUS: Fraction(1_000), VenueKind.KALSHI: Fraction(1_000)}
    )
    # Place & fill two passive quotes on expiry A + one on expiry B:
    # 1) Buy 10 of Above(55,500) at 0.70 (locks $7.00, wins $10.00 -> +$3.00 profit!)
    # 2) Sell 10 of Above(56,500) at 0.25 (locks NO collateral $7.50, YES loses so NO wins $10.00 -> +$2.50 profit!)
    # 3) Buy 5 of later expiry B at 0.50 (locks $2.50, MUST remain untouched at expiry A!)
    b_win = LiveBookSnapshot(VenueKind.PMUS, "m-win", "e-a", "win", OrderBookLadder(asks=(PriceLevel(Fraction(72, 100), Fraction(10)),), bids=()), OrderBookLadder(asks=(PriceLevel(Fraction(72, 100), Fraction(10)),), bids=()), None, 0, t0, True, price_terms=t_win)
    b_lose = LiveBookSnapshot(VenueKind.PMUS, "m-lose", "e-a", "lose", OrderBookLadder(asks=(), bids=(PriceLevel(Fraction(23, 100), Fraction(10)),)), OrderBookLadder(asks=(), bids=(PriceLevel(Fraction(23, 100), Fraction(10)),)), None, 0, t0, True, price_terms=t_lose)
    b_later = LiveBookSnapshot(VenueKind.PMUS, "m-later", "e-b", "later", OrderBookLadder(asks=(PriceLevel(Fraction(52, 100), Fraction(10)),), bids=()), OrderBookLadder(asks=(PriceLevel(Fraction(52, 100), Fraction(10)),), bids=()), None, 0, t0, True, price_terms=t_later)

    broker.place_passive_quote(b_win, side="buy", price=Fraction(70, 100), quantity=Fraction(10), now_mono_ns=t0)
    broker.place_passive_quote(b_lose, side="sell", price=Fraction(25, 100), quantity=Fraction(10), now_mono_ns=t0)
    broker.place_passive_quote(b_later, side="buy", price=Fraction(50, 100), quantity=Fraction(5), now_mono_ns=t0)

    broker.on_live_trade_print(LiveTradePrint(VenueKind.PMUS, "m-win", Fraction(70, 100), Fraction(10), "sell", None, 0, t0))
    broker.on_live_trade_print(LiveTradePrint(VenueKind.PMUS, "m-lose", Fraction(25, 100), Fraction(10), "buy", None, 0, t0))
    broker.on_live_trade_print(LiveTradePrint(VenueKind.PMUS, "m-later", Fraction(50, 100), Fraction(5), "sell", None, 0, t0))

    assert broker.positions[(VenueKind.PMUS, "m-win")] == Fraction(10)
    assert broker.positions[(VenueKind.PMUS, "m-lose")] == Fraction(-10)
    assert broker.positions[(VenueKind.PMUS, "m-later")] == Fraction(5)

    terms_by_key = {
        (VenueKind.PMUS, "m-win"): t_win,
        (VenueKind.PMUS, "m-lose"): t_lose,
        (VenueKind.PMUS, "m-later"): t_later,
    }
    # Reconcile expiry A at official CF Benchmarks 60s average = $56,123.45!
    rep = reconcile_expiry_settlement(
        broker,
        terms_by_key,
        expiry_iso=exp_a,
        settlement_index_avg=Fraction(5612345, 100),
    )
    assert len(rep.settled_legs) == 2
    assert rep.total_event_payout_usd == Fraction(20)  # $10 from long Above(55.5k) + $10 from short Above(56.5k)
    assert broker.positions[(VenueKind.PMUS, "m-win")] == Fraction(0)
    assert broker.positions[(VenueKind.PMUS, "m-lose")] == Fraction(0)
    # Expiry B leg MUST stay open!
    assert broker.positions[(VenueKind.PMUS, "m-later")] == Fraction(5)
    # Net cash change = +$20 payout - $7.00 - $7.50 - $2.50(still locked in expiry B) = +$3.00 cash!
    assert rep.net_settled_cash_pnl_usd == Fraction(3)
