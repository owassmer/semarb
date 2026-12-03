"""Offline deterministic unit tests for Wave 6 Persistent Dual-WS Fast Sniper."""

from __future__ import annotations

from collections import deque
from fractions import Fraction

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.fast_sniper import (
    TrackedContract,
    asian_twap_binary_fair_prob,
    detect_cross_venue_exact_arb,
    evaluate_fast_signals,
)
from semarb.live.feeds import (
    AssetPriceTerms,
    LiveBookSnapshot,
    kalshi_fee_adjusted_ladder,
    pmus_fee_adjusted_ladder,
)


def _snap(
    venue: VenueKind,
    market_id: str,
    event_id: str,
    *,
    bid: float,
    ask: float,
    bid_qty: float = 30.0,
    ask_qty: float = 30.0,
    exchange_index: int = 0,
) -> LiveBookSnapshot:
    raw = OrderBookLadder(
        asks=(PriceLevel(Fraction(str(ask)), Fraction(str(ask_qty))),),
        bids=(PriceLevel(Fraction(str(bid)), Fraction(str(bid_qty))),),
    )
    fee_l = (
        kalshi_fee_adjusted_ladder(raw, Fraction(7, 100))
        if venue is VenueKind.KALSHI
        else pmus_fee_adjusted_ladder(raw, Fraction(95, 1000))
    )
    return LiveBookSnapshot(
        venue=venue,
        market_id=market_id,
        event_id=event_id,
        title=market_id,
        raw_ladder=raw,
        fee_adjusted_ladder=fee_l,
        venue_ts_ms=1_700_000_000_000,
        recv_ts_ms=1_700_000_000_000,
        mono_ns=1,
        executable=True,
        exchange_index=exchange_index,
    )


def test_asian_twap_binary_fair_prob_final_minute_lock() -> None:
    """With 42s of the 60s TWAP locked well above strike, Asian-TWAP probability collapses to >0.98."""
    # Strike 53,457.33; 42 seconds locked at 53,520; current spot slightly pulled back to 53,480 with 18s left.
    p_lock, info = asian_twap_binary_fair_prob(
        strike=53_457.33,
        spot=53_480.0,
        sigma_ann=1.50,
        secs_left=18.0,
        observed_final_60s=[53_520.0] * 42,
    )
    assert info["mode"] == "twap_final_60s"
    assert info["locked_s"] == 42
    assert p_lock > 0.98

    # Outside final 60s, symmetric ATM is ~0.50
    p_atm, info_bs = asian_twap_binary_fair_prob(
        strike=53_500.0,
        spot=53_500.0,
        sigma_ann=1.20,
        secs_left=600.0,
    )
    assert info_bs["mode"] == "bs_twap"
    assert 0.48 <= p_atm <= 0.52


def test_detect_cross_venue_exact_arb_pmus_kalshi_15m() -> None:
    """Identical PMUS 15m + Kalshi 15m contracts with crossed fee-adjusted books emit Tier-1 exact arb."""
    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 420_000
    # Kalshi YES ask @ 0.42 (thin qty=12), PMUS YES bid @ 0.54 (NO cost = 0.46, thick qty=40) -> sum ~0.88 + fees < 0.94!
    c_pmus = TrackedContract(
        venue=VenueKind.PMUS,
        instrument_id="cpc-btc-updown-15m-test",
        event_id="btc-updown-15m",
        asset="BTC",
        horizon_tag="15m",
        strike=53_457.33,
        expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000),
        exchange_index=0,
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-15m-test", "btc-updown-15m", bid=0.54, ask=0.56, bid_qty=40, ask_qty=40),
    )
    c_kalshi = TrackedContract(
        venue=VenueKind.KALSHI,
        instrument_id="KXBTC15M-TEST",
        event_id="KXBTC15M-EV",
        asset="BTC",
        horizon_tag="15m",
        strike=53_457.33,
        expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100),
        exchange_index=2,
        book=_snap(VenueKind.KALSHI, "KXBTC15M-TEST", "KXBTC15M-EV", bid=0.40, ask=0.42, bid_qty=12, ask_qty=12, exchange_index=2),
    )
    sigs = detect_cross_venue_exact_arb(
        [c_pmus, c_kalshi],
        free_cash={VenueKind.PMUS: Fraction(120), VenueKind.KALSHI: Fraction(60)},
        now_ms=now_ms,
    )
    assert len(sigs) == 1
    s = sigs[0]
    assert s.pillar == "tier1_xvenue_arb" and s.tier == 1
    assert len(s.orders) == 2
    # Thinnest leg (Kalshi qty=12) ordered FIRST!
    assert s.orders[0].venue is VenueKind.KALSHI
    assert s.orders[0].exchange_index == 2
    assert s.orders[0].side == "buy_yes"
    assert s.orders[1].venue is VenueKind.PMUS
    assert s.orders[1].side == "sell_yes"
    assert s.orders[0].quantity == s.orders[1].quantity


def test_evaluate_fast_signals_60s_twap_and_stale_spot_guard() -> None:
    """60s TWAP lock fires Tier-1 snipe when fresh; stale 5Hz spot blocks 5m/15m trading cleanly."""
    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 20_000  # 20s left inside final 60s window!
    buf: deque[tuple[int, float]] = deque()
    for i in range(40):
        buf.append((exp_ms - 60_000 + i * 1000, 1545.0))

    c_eth = TrackedContract(
        venue=VenueKind.PMUS,
        instrument_id="cpceth-eth-updown-5m-test",
        event_id="eth-updown-5m",
        asset="ETH",
        horizon_tag="5m",
        strike=1530.84,
        expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000),
        book=_snap(VenueKind.PMUS, "cpceth-eth-updown-5m-test", "eth-updown-5m", bid=0.78, ask=0.82),
    )
    # 1. Fresh 5Hz spot (age = 0.2s) -> triggers Tier-1 60s TWAP collapse snipe!
    sigs_fresh = evaluate_fast_signals(
        contracts=[c_eth],
        live_spots={"ETH": 1542.0},
        live_vols={"ETH": 1.30},
        fresh_spot_mono={"ETH": 100.0},
        twap_1s_buffers={"ETH": buf},
        free_cash={VenueKind.PMUS: Fraction(125)},
        venue_equity={VenueKind.PMUS: Fraction(130)},
        kalshi_shard_cash={2: Fraction(30)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
        now_mono=100.2,
    )
    assert any(s.pillar == "tier1_twap_60s" and s.tier == 1 for s in sigs_fresh)

    # 2. Stale 5Hz spot (age = 12s > 6s) -> strictly skipped!
    sigs_stale = evaluate_fast_signals(
        contracts=[c_eth],
        live_spots={"ETH": 1542.0},
        live_vols={"ETH": 1.30},
        fresh_spot_mono={"ETH": 88.0},
        twap_1s_buffers={"ETH": buf},
        free_cash={VenueKind.PMUS: Fraction(125)},
        venue_equity={VenueKind.PMUS: Fraction(130)},
        kalshi_shard_cash={2: Fraction(30)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
        now_mono=100.2,
    )
    assert sigs_stale == []
