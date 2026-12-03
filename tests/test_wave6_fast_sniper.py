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


def test_dynamic_alpha_exits_edge_flip_kelly_harvest_and_recycle() -> None:
    """Verify all 3 Tier-0 dynamic alpha exits + reduce_only risk bypass."""
    from semarb.live.executors import LiveRiskController, PositionDetail, _build_kalshi_payload
    from semarb.live.fast_sniper import evaluate_dynamic_exits

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 600_000  # 10 min left

    # 1. Edge-Flip +EV Exit: Held SHORT YES (-50 NO @ 0.12); YES ask dropped to 0.40 (NO bid 0.60) while NO fair is ~0.48!
    c_sol = TrackedContract(
        venue=VenueKind.KALSHI,
        instrument_id="KXSOLD-T64.50",
        event_id="KXSOLD-EV",
        asset="SOL",
        horizon_tag="1h",
        strike=64.50,
        expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100),
        exchange_index=2,
        book=_snap(VenueKind.KALSHI, "KXSOLD-T64.50", "KXSOLD-EV", bid=0.38, ask=0.40, ask_qty=80, exchange_index=2),
    )
    pos_sol = PositionDetail(
        venue=VenueKind.KALSHI,
        instrument_id="KXSOLD-T64.50",
        event_id="KXSOLD-EV",
        net_qty=Fraction(-50),
        avg_entry_price=Fraction(12, 100),
        m2m_value_usd=Fraction(30),
        exchange_index=2,
    )
    ex1 = evaluate_dynamic_exits(
        contracts=[c_sol],
        position_details={(VenueKind.KALSHI, "KXSOLD-T64.50"): pos_sol},
        live_spots={"SOL": 64.55},  # Slightly ABOVE 64.50 -> NO fair ~0.45 vs NO proceeds ~0.58 -> massive +EV exit!
        live_vols={"SOL": 1.30},
        twap_1s_buffers={},
        venue_equity={VenueKind.KALSHI: Fraction(100)},
        now_ms=now_ms,
    )
    assert len(ex1) == 1
    assert ex1[0].pillar == "exit_edge_flip" and ex1[0].tier == 0
    assert ex1[0].orders[0].side == "buy_yes"
    assert ex1[0].orders[0].reduce_only is True
    assert ex1[0].orders[0].quantity == Fraction(50)
    # Verify Kalshi V2 payload sets reduce_only=True & exchange_index=2 AND bypasses entry size cap!
    k_pl = _build_kalshi_payload(ex1[0].orders[0], "cid-exit")
    assert k_pl["reduce_only"] is True and k_pl["exchange_index"] == 2
    risk = LiveRiskController({VenueKind.KALSHI: Fraction(100)}, max_single_trade_fraction=Fraction(10, 100))
    ok, reason = risk.check_pre_trade(ex1[0].orders[0], estimated_notional_usd=Fraction(30))
    assert ok is True and reason is None

    # 2. Early Cash Recycle (>= 94c with 10 min left -> 100% close to free cash!)
    c_btc = TrackedContract(
        venue=VenueKind.PMUS,
        instrument_id="cpc-btc-updown-1h-test",
        event_id="btc-1h",
        asset="BTC",
        horizon_tag="1h",
        strike=53_000.0,
        expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000),
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-1h-test", "btc-1h", bid=0.97, ask=0.99, bid_qty=40),
    )
    pos_btc = PositionDetail(
        venue=VenueKind.PMUS,
        instrument_id="cpc-btc-updown-1h-test",
        event_id="btc-1h",
        net_qty=Fraction(20),
        avg_entry_price=Fraction(40, 100),
        m2m_value_usd=Fraction(19),
    )
    ex2 = evaluate_dynamic_exits(
        contracts=[c_btc],
        position_details={(VenueKind.PMUS, "cpc-btc-updown-1h-test"): pos_btc},
        live_spots={"BTC": 54_200.0},
        live_vols={"BTC": 1.30},
        twap_1s_buffers={},
        venue_equity={VenueKind.PMUS: Fraction(130)},
        now_ms=now_ms,
    )
    assert len(ex2) == 1 and ex2[0].pillar == "exit_early_recycle" and ex2[0].orders[0].side == "sell_yes"

    # 3. Kelly Gamma Harvest: Held -100 NO @ 0.12, spiked to 0.42 (3.5x entry, $42 M2M = 42% of equity -> over-Kelly!), fair ~0.43 -> trims excess!
    c_kel = TrackedContract(
        venue=VenueKind.KALSHI,
        instrument_id="KXSOLD-T64.40",
        event_id="KXSOLD-EV",
        asset="SOL",
        horizon_tag="1h",
        strike=64.40,
        expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100),
        exchange_index=2,
        book=_snap(VenueKind.KALSHI, "KXSOLD-T64.40", "KXSOLD-EV", bid=0.54, ask=0.56, ask_qty=100, exchange_index=2),
    )
    pos_kel = PositionDetail(
        venue=VenueKind.KALSHI,
        instrument_id="KXSOLD-T64.40",
        event_id="KXSOLD-EV",
        net_qty=Fraction(-100),
        avg_entry_price=Fraction(12, 100),
        m2m_value_usd=Fraction(42),
        exchange_index=2,
    )
    ex3 = evaluate_dynamic_exits(
        contracts=[c_kel],
        position_details={(VenueKind.KALSHI, "KXSOLD-T64.40"): pos_kel},
        live_spots={"SOL": 64.48},
        live_vols={"SOL": 1.30},
        twap_1s_buffers={},
        venue_equity={VenueKind.KALSHI: Fraction(100)},
        now_ms=now_ms,
    )
    assert len(ex3) == 1 and ex3[0].pillar == "exit_kelly_harvest" and ex3[0].orders[0].quantity >= Fraction(50)


def test_cross_asset_btc_lead_lag_and_fill_qty_extraction() -> None:
    """BTC 5Hz impulse projects lagging alt spot; Kalshi/PMUS fill_count parser prevents Leg-2 skew."""
    from semarb.live.fast_sniper import _extract_filled_qty, compute_cross_asset_lead_lag_spot

    bufs = {
        "BTC": deque([(97.0, 52_800.0), (100.0, 52_960.0)]),  # +30.3 bps 3s BTC jump!
        "XRP": deque([(97.0, 0.8770), (100.0, 0.8770)]),     # XRP hasn't reacted yet!
    }
    proj = compute_cross_asset_lead_lag_spot("XRP", 0.8770, bufs, now_mono=100.0)
    assert proj > 0.8770 * 1.0010  # Conservative forward projection on lagging XRP!
    # BTC itself is untouched
    assert compute_cross_asset_lead_lag_spot("BTC", 52_960.0, bufs, now_mono=100.0) == 52_960.0

    # Exact fill_count extraction for sequential fill-matched Leg-1 -> Leg-2 cross-arb!
    assert _extract_filled_qty(VenueKind.KALSHI, {"fill_count": "6.00"}, Fraction(30)) == Fraction(6)
    assert _extract_filled_qty(VenueKind.KALSHI, {"fill_count": "0.00"}, Fraction(30)) == Fraction(0)
    assert _extract_filled_qty(VenueKind.PMUS, {"cumQuantity": "14"}, Fraction(30)) == Fraction(14)


def test_wave7_model_free_impulse_snipe_and_profit_only_edge_flip() -> None:
    """Static books emit ZERO vol-mismatch churn; live 5Hz impulse fires; losing positions are NEVER edge-flip dumped."""
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import evaluate_dynamic_exits

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 600_000  # 10 min left
    c_btc = TrackedContract(
        venue=VenueKind.KALSHI,
        instrument_id="KXBTC15M-TEST",
        event_id="KXBTC15M-EV",
        asset="BTC",
        horizon_tag="15m",
        strike=53_000.0,
        expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100),
        exchange_index=2,
        book=_snap(VenueKind.KALSHI, "KXBTC15M-TEST", "KXBTC15M-EV", bid=0.49, ask=0.51, exchange_index=2),
        anchor_mid=0.50,
        anchor_spot=53_000.0,
        anchor_mono=98.0,
    )
    # 1. Static spot (spot == anchor_spot) -> ZERO fake 5Hz snipe churn even if vol != market IV!
    sigs_static = evaluate_fast_signals(
        contracts=[c_btc],
        live_spots={"BTC": 53_000.0},
        live_vols={"BTC": 1.20},
        fresh_spot_mono={"BTC": 100.0},
        twap_1s_buffers={},
        free_cash={VenueKind.KALSHI: Fraction(90)},
        venue_equity={VenueKind.KALSHI: Fraction(130)},
        kalshi_shard_cash={2: Fraction(90)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
        now_mono=100.0,
    )
    assert not any(s.pillar == "tier2_5hz_snipe" for s in sigs_static)

    # 2. Live 5Hz BTC jump (+$120 in 2 seconds!) while book still sits at 0.49/0.51 -> FIRES 5Hz IMPULSE SNIPE!
    sigs_jump = evaluate_fast_signals(
        contracts=[c_btc],
        live_spots={"BTC": 53_120.0},
        live_vols={"BTC": 1.20},
        fresh_spot_mono={"BTC": 100.0},
        twap_1s_buffers={},
        free_cash={VenueKind.KALSHI: Fraction(90)},
        venue_equity={VenueKind.KALSHI: Fraction(130)},
        kalshi_shard_cash={2: Fraction(90)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
        now_mono=100.0,
    )
    assert any(s.pillar == "tier2_5hz_snipe" and s.orders[0].side == "buy_yes" for s in sigs_jump)

    # 3. Profit-only exit_edge_flip: NEVER panic-dump a position at 0.60x loss!
    pos_losing = PositionDetail(
        venue=VenueKind.KALSHI,
        instrument_id="KXBTC15M-TEST",
        event_id="KXBTC15M-EV",
        net_qty=Fraction(10),
        avg_entry_price=Fraction(80, 100),  # Paid 80c, now bid is 49c (0.61x cost!)
        m2m_value_usd=Fraction(5),
        exchange_index=2,
    )
    ex_loss = evaluate_dynamic_exits(
        contracts=[c_btc],
        position_details={(VenueKind.KALSHI, "KXBTC15M-TEST"): pos_losing},
        live_spots={"BTC": 52_700.0},  # Model fair ~0.25 vs bid 0.49, yet 0.61x loss -> MUST NOT DUMP!
        live_vols={"BTC": 1.20},
        twap_1s_buffers={},
        venue_equity={VenueKind.KALSHI: Fraction(130)},
        now_ms=now_ms,
    )
    assert ex_loss == []


def test_wave7b_empty_book_pmus_monopoly_mm_anchored_to_kalshi() -> None:
    """When PMUS 15m book is completely empty, quote ±7c around identical live 1c-wide Kalshi 15m fair."""
    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 600_000
    empty_l = OrderBookLadder(asks=(), bids=())
    empty_snap = LiveBookSnapshot(
        venue=VenueKind.PMUS, market_id="cpc-btc-updown-15m-empty", event_id="btc-15m",
        title="btc-15m", raw_ladder=empty_l, fee_adjusted_ladder=empty_l,
        venue_ts_ms=now_ms, recv_ts_ms=now_ms, mono_ns=1, executable=True,
    )
    c_pmus = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-15m-empty", event_id="btc-15m",
        asset="BTC", horizon_tag="15m", strike=52_800.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), book=empty_snap,
    )
    c_kalshi = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-LIVE", event_id="KXBTC15M-EV",
        asset="BTC", horizon_tag="15m", strike=52_800.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2,
        book=_snap(VenueKind.KALSHI, "KXBTC15M-LIVE", "KXBTC15M-EV", bid=0.47, ask=0.49, exchange_index=2),
    )
    sigs = evaluate_fast_signals(
        contracts=[c_pmus, c_kalshi],
        live_spots={"BTC": 52_800.0},
        live_vols={"BTC": 1.05},
        fresh_spot_mono={"BTC": 100.0},
        twap_1s_buffers={},
        free_cash={VenueKind.PMUS: Fraction(145), VenueKind.KALSHI: Fraction(70)},
        venue_equity={VenueKind.PMUS: Fraction(145), VenueKind.KALSHI: Fraction(132)},
        kalshi_shard_cash={2: Fraction(70)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
        now_mono=100.2,
    )
    pmus_mm = [s for s in sigs if s.venue is VenueKind.PMUS and s.pillar == "tier2_maker_mm"]
    assert len(pmus_mm) == 1
    assert pmus_mm[0].orders[0].limit_price == Fraction(41, 100)  # 0.48 - 0.07
    assert pmus_mm[0].orders[1].limit_price == Fraction(55, 100)  # 0.48 + 0.07
