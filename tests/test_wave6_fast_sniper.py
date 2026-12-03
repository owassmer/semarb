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
    trend_buf_w7 = deque((now_ms - (30 - i) * 1000, 52_980.0 + i * 4.5) for i in range(30))
    sigs_jump = evaluate_fast_signals(
        contracts=[c_btc],
        live_spots={"BTC": 53_120.0},
        live_vols={"BTC": 1.20},
        fresh_spot_mono={"BTC": 100.0},
        twap_1s_buffers={"BTC": trend_buf_w7},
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


def test_wave8_kalshi_structural_monotonicity_triangle_and_replication_range() -> None:
    """Verify Wave 8 Kalshi-internal exact structural arbs (S1 mono, S2 3-leg triangle, S3 model-free A1-A2 Range MM)."""
    from semarb.live.fast_sniper import detect_kalshi_structural_arb

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 1_800_000  # 30 min left

    # 1. Exact 3-leg Triangle Arb A: Range[1520,1524.99]@0.13 + Above(1524.99)@0.47 + NO Above(1519.99)@0.32 = $0.92 << $1.00!
    a1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1519.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1519.99", "KXETHD", bid=0.68, ask=0.69, exchange_index=2),
    )
    a2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1524.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1524.99", "KXETHD", bid=0.46, ask=0.47, exchange_index=2),
    )
    r_cheap = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1520.00, cap_strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1522", "KXETH", bid=0.08, ask=0.13, exchange_index=2),
    )
    # 2. Exact Model-Free Replication Range MM: Range[1515,1519.99] book 0.04/0.15 vs exact A0-A1 = 0.815-0.685 = 0.13!
    a0 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1514.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1514.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1514.99", "KXETHD", bid=0.81, ask=0.82, exchange_index=2),
    )
    r_wide = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1517", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1515.00, cap_strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1517", "KXETH", bid=0.04, ask=0.15, exchange_index=2),
    )
    sigs = detect_kalshi_structural_arb(
        [a0, a1, a2, r_cheap, r_wide],
        kalshi_shard_cash={2: Fraction(90)},
        venue_equity={VenueKind.KALSHI: Fraction(120)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
    )
    tri = [s for s in sigs if s.pillar == "tier1_kalshi_triangle"]
    rep = [s for s in sigs if s.pillar == "tier1_replication_range_mm" and s.instrument_id == "KXETH-B1517"]
    assert len(tri) == 1 and len(tri[0].orders) == 3
    assert tri[0].orders[0].instrument_id == "KXETH-B1522"  # Thinnest Range leg FIRST!
    assert len(rep) == 1
    assert rep[0].orders[0].side == "buy_yes" and rep[0].orders[0].limit_price == Fraction(10, 100)  # 0.13 - 0.03 = 0.10!
    assert rep[0].orders[0].post_only is True

    # 3. Exact Monotonicity Violation: Above(1524.99) bid 0.75 > Above(1519.99) ask 0.69 -> risk-free 2-leg arb!
    a2_inv = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1524.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1524.99", "KXETHD", bid=0.76, ask=0.78, exchange_index=2),
    )
    sigs_mono = detect_kalshi_structural_arb(
        [a1, a2_inv],
        kalshi_shard_cash={2: Fraction(90)},
        venue_equity={VenueKind.KALSHI: Fraction(120)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
    )
    assert any(s.pillar == "tier1_kalshi_monotonicity" and len(s.orders) == 2 for s in sigs_mono)


def test_wave9_range_inventory_auto_hedge_exit_mm_and_stale_quote_shield() -> None:
    """Verify Wave 9 Range auto-hedger (H1 locked triangle, H3 0%-fee exit MM, already_locked netting, Range bug fix, and sub-second stale-quote cancel shield)."""
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        _find_range_above_pair,
        evaluate_dynamic_exits,
        evaluate_range_inventory_hedges,
        find_stale_resting_range_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 1_500_000  # 25 min left

    # Exact A1(1519.99) = 0.45/0.46, A2(1524.99) = 0.20/0.21 -> p_rep = 0.25!
    a1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1519.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1519.99", "KXETHD", bid=0.45, ask=0.46, exchange_index=2),
    )
    a2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1524.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1524.99", "KXETHD", bid=0.20, ask=0.21, exchange_index=2),
    )
    r_eth = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1520.00, cap_strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1522", "KXETH", bid=0.09, ask=0.31, exchange_index=2),
    )

    # 1. H1 Risk-Free Triangle Lock: Long +7 Range filled cheap @ 0.19 -> 0.19 + fee_ask(A2~0.221) + NO_fee(A1~0.567) = $0.978 <= $0.992!
    pos_long = PositionDetail(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        net_qty=Fraction(7), avg_entry_price=Fraction(19, 100), m2m_value_usd=Fraction(133, 100), exchange_index=2,
    )
    h1 = evaluate_range_inventory_hedges(
        contracts=[a1, a2, r_eth],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_long},
        positions={(VenueKind.KALSHI, "KXETH-B1522"): Fraction(7)},
        kalshi_shard_cash={2: Fraction(80)},
        now_ms=now_ms,
    )
    assert len(h1) == 1 and h1[0].pillar == "tier0_range_triangle_lock" and len(h1[0].orders) == 2

    # 2. Algebraic already_locked netting: if we ALREADY hold -7 on A1 and +7 on A2 -> ZERO duplicate hedges!
    h1_locked = evaluate_range_inventory_hedges(
        contracts=[a1, a2, r_eth],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_long},
        positions={
            (VenueKind.KALSHI, "KXETH-B1522"): Fraction(7),
            (VenueKind.KALSHI, "KXETHD-T1519.99"): Fraction(-7),
            (VenueKind.KALSHI, "KXETHD-T1524.99"): Fraction(7),
        },
        kalshi_shard_cash={2: Fraction(80)},
        now_ms=now_ms,
    )
    assert h1_locked == []

    # 3. H3 0%-Fee post_only reduce_only Exit MM when A1/A2 taker fees prevent immediate lock:
    # A1=0.41/0.42, A2=0.20/0.21 -> p_rep=0.21; entry=0.19; book=0.09/0.26 -> posts sell_yes 7 @ 0.25 (+6c at 0% fee!)
    a1_tight = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1519.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1519.99", "KXETHD", bid=0.41, ask=0.42, exchange_index=2),
    )
    r_eth_live = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1520.00, cap_strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1522", "KXETH", bid=0.09, ask=0.26, exchange_index=2),
    )
    h3_all = evaluate_range_inventory_hedges(
        contracts=[a1_tight, a2, r_eth_live],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_long},
        positions={(VenueKind.KALSHI, "KXETH-B1522"): Fraction(7)},
        kalshi_shard_cash={2: Fraction(80)},
        now_ms=now_ms,
    )
    h3 = [s for s in h3_all if s.pillar == "tier0_range_exit_mm"]
    assert len(h3) == 1 and h3[0].pillar == "tier0_range_exit_mm"
    assert h3[0].orders[0].side == "sell_yes" and h3[0].orders[0].limit_price == Fraction(25, 100)
    assert h3[0].orders[0].post_only is True and h3[0].orders[0].reduce_only is True

    # 4. Bug #1 fix: evaluate_dynamic_exits MUST skip Range contracts (never misprice them with Above strike!)
    dyn_range = evaluate_dynamic_exits(
        contracts=[r_eth_live],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_long},
        live_spots={"ETH": 1521.0},
        live_vols={"ETH": 1.0},
        twap_1s_buffers={},
        venue_equity={VenueKind.KALSHI: Fraction(120)},
        now_ms=now_ms,
    )
    assert dyn_range == []

    # 5. Sub-Second Adverse-Selection Shield: resting sell_yes @ 0.22 when p_rep jumped to 0.21 (cushion < 1.5c!) -> CANCEL!
    cmap = {(c.venue, c.instrument_id): c for c in (a1_tight, a2, r_eth_live)}
    resting = {
        "ord-adverse": {
            "instrument_id": "KXETH-B1522", "side": "sell_yes", "limit_price": 0.22,
            "exchange_index": 2, "tag": "tier1_replication_range_mm",
            "a1": "KXETHD-T1519.99", "a2": "KXETHD-T1524.99", "created_mono": 95.0,
        },
        "ord-safe": {
            "instrument_id": "KXETH-B1522", "side": "buy_yes", "limit_price": 0.17,
            "exchange_index": 2, "tag": "tier1_replication_range_mm",
            "a1": "KXETHD-T1519.99", "a2": "KXETHD-T1524.99", "created_mono": 95.0,
        },
    }
    stale = find_stale_resting_range_quotes(
        resting_quotes=resting, contracts=cmap, positions={}, now_ms=now_ms, now_mono=100.0,
    )
    stale_ids = {oid for oid, _, _ in stale}
    assert "ord-adverse" in stale_ids and "ord-safe" not in stale_ids

    # 6. Exact 0.0001 quantum pairing on XRP Range [0.88, 0.8999] (never mis-pairs 0.8700!)
    x_wrong = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXXRPD-T0.8699", event_id="KXXRPD",
        asset="XRP", horizon_tag="1h", strike=0.8699, expiry_ms=exp_ms, fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
    )
    x_a1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXXRPD-T0.8799", event_id="KXXRPD",
        asset="XRP", horizon_tag="1h", strike=0.8799, expiry_ms=exp_ms, fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
    )
    x_a2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXXRPD-T0.8999", event_id="KXXRPD",
        asset="XRP", horizon_tag="1h", strike=0.8999, expiry_ms=exp_ms, fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
    )
    x_rng = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXXRP-B0.88995", event_id="KXXRP",
        asset="XRP", horizon_tag="1h", strike=0.8800, cap_strike=0.8999, expiry_ms=exp_ms, fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
    )
    matched = _find_range_above_pair(x_rng, [x_wrong, x_a1, x_a2])
    assert matched is not None and matched[0].instrument_id == "KXXRPD-T0.8799" and matched[1].instrument_id == "KXXRPD-T0.8999"

    # 7. Wave 9B regression fixes: Kalshi GTC post_only payload MUST emit reduce_only=False, AND locked_range_qty prevents 2x over-locking!
    from semarb.live.executors import _build_kalshi_payload

    payload_gtc = _build_kalshi_payload(h3[0].orders[0], "cid-test")
    assert payload_gtc["post_only"] is True and payload_gtc["time_in_force"] == "good_till_canceled" and payload_gtc["reduce_only"] is False
    h1_prev = evaluate_range_inventory_hedges(
        contracts=[a1, a2, r_eth],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_long},
        positions={(VenueKind.KALSHI, "KXETH-B1522"): Fraction(7), (VenueKind.KALSHI, "KXETHD-T1524.99"): Fraction(-2)},
        kalshi_shard_cash={2: Fraction(80)},
        now_ms=now_ms,
        locked_range_qty={"KXETH-B1522": 7},
    )
    assert h1_prev == []


def test_wave10_vector1_regime_gate_maker_lock_and_multibucket_partition() -> None:
    """Verify Wave 10 Vector 1 IN FULL: directional regime kill-switch, 0%-fee maker triangle lock (1-leg & 2-leg), and multi-bucket partition arbs."""
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        compute_kaufman_efficiency,
        detect_kalshi_structural_arb,
        evaluate_range_inventory_hedges,
        find_stale_resting_range_quotes,
        is_directional_regime_allowed,
    )

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 1_500_000  # 25 min left

    # 1. Real-time Kaufman efficiency & directional regime kill-switch
    chop_buf = deque((now_ms - (40 - i) * 1000, 52_800.0 + (15.0 if i % 2 == 0 else -15.0)) for i in range(40))
    trend_buf = deque((now_ms - (40 - i) * 1000, 52_800.0 + i * 5.0) for i in range(40))
    eff_chop = compute_kaufman_efficiency(chop_buf)
    eff_trend = compute_kaufman_efficiency(trend_buf)
    assert eff_chop is not None and eff_chop < 0.05
    assert eff_trend is not None and eff_trend > 0.95
    # Normal vol (<1.15) ALWAYS blocked; choppy blocked EVEN in storm vol (Wave 17!); trending allowed; SPX/NDX allowed >=0.14!
    assert is_directional_regime_allowed(vol=1.02, kaufman_eff=0.80, asset="BTC") is False
    assert is_directional_regime_allowed(vol=1.35, kaufman_eff=eff_chop, asset="BTC") is False
    assert is_directional_regime_allowed(vol=1.35, kaufman_eff=eff_trend, asset="BTC") is True
    assert is_directional_regime_allowed(vol=2.10, kaufman_eff=eff_chop, asset="BTC") is False
    assert is_directional_regime_allowed(vol=2.10, kaufman_eff=eff_trend, asset="BTC") is True
    assert is_directional_regime_allowed(vol=0.22, kaufman_eff=0.05, asset="SPX") is True

    # Verify evaluate_fast_signals blocks tier2_5hz_snipe in normal vol (<1.15) even on big impulse!
    c_norm = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-GATE", event_id="KXBTC15M-EV",
        asset="BTC", horizon_tag="15m", strike=53_000.0, expiry_ms=now_ms + 600_000,
        fee_coeff=Fraction(7, 100), exchange_index=2,
        book=_snap(VenueKind.KALSHI, "KXBTC15M-GATE", "KXBTC15M-EV", bid=0.49, ask=0.51, exchange_index=2),
        anchor_mid=0.50, anchor_spot=53_000.0, anchor_mono=98.0,
    )
    sigs_blocked = evaluate_fast_signals(
        contracts=[c_norm], live_spots={"BTC": 53_150.0}, live_vols={"BTC": 1.02},
        fresh_spot_mono={"BTC": 100.0}, twap_1s_buffers={"BTC": chop_buf},
        free_cash={VenueKind.KALSHI: Fraction(90)}, venue_equity={VenueKind.KALSHI: Fraction(130)},
        kalshi_shard_cash={2: Fraction(90)}, positions={}, event_exposures={},
        now_ms=now_ms, now_mono=100.0,
    )
    assert not any(s.pillar == "tier2_5hz_snipe" for s in sigs_blocked)

    # 2. 0%-Fee Passive Maker Triangle Lock (when taker lock fails after fees, maker lock clears +3c at $0.00 fee!)
    # A1=0.41/0.42 (ask=0.42), A2=0.19/0.20 (bid=0.19), Long Range filled @ 0.19 -> maker profit = 0.42 - 0.19 - 0.19 = +4.0c!
    a1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1519.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1519.99", "KXETHD", bid=0.41, ask=0.42, exchange_index=2),
    )
    a2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1524.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1524.99", "KXETHD", bid=0.19, ask=0.20, exchange_index=2),
    )
    r_eth = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1520.00, cap_strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1522", "KXETH", bid=0.09, ask=0.28, exchange_index=2),
    )
    pos_long = PositionDetail(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        net_qty=Fraction(7), avg_entry_price=Fraction(19, 100), m2m_value_usd=Fraction(133, 100), exchange_index=2,
    )
    sigs_mk = evaluate_range_inventory_hedges(
        contracts=[a1, a2, r_eth],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_long},
        positions={(VenueKind.KALSHI, "KXETH-B1522"): Fraction(7)},
        kalshi_shard_cash={2: Fraction(80)},
        now_ms=now_ms,
    )
    mk_locks = [s for s in sigs_mk if s.pillar == "tier0_range_maker_lock"]
    assert len(mk_locks) == 1 and len(mk_locks[0].orders) == 2
    assert all(o.post_only is True for o in mk_locks[0].orders)

    # Single-leg completion when already short A1 (-6 -> 6 * 0.19 = $1.14 >= $1.05):
    # With tight A2 ask=0.20, 1-leg IOC locks immediately; with wider A2 ask=0.21, 0%-fee 1-leg maker locks!
    a2_mk = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1524.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1524.99", "KXETHD", bid=0.19, ask=0.22, exchange_index=2),
    )
    sigs_1leg = evaluate_range_inventory_hedges(
        contracts=[a1, a2_mk, r_eth],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_long},
        positions={(VenueKind.KALSHI, "KXETH-B1522"): Fraction(7), (VenueKind.KALSHI, "KXETHD-T1519.99"): Fraction(-6)},
        kalshi_shard_cash={2: Fraction(80)},
        now_ms=now_ms,
    )
    mk_1 = [s for s in sigs_1leg if s.pillar == "tier0_range_maker_lock"]
    assert len(mk_1) == 1 and len(mk_1[0].orders) == 1 and mk_1[0].orders[0].instrument_id == "KXETHD-T1524.99"

    # Shield cancels resting maker_lock if Range position closed
    cmap = {(c.venue, c.instrument_id): c for c in (a1, a2, r_eth)}
    stale_mk = find_stale_resting_range_quotes(
        resting_quotes={
            "mk-1": {
                "instrument_id": "KXETHD-T1524.99", "side": "buy_yes", "limit_price": 0.19,
                "exchange_index": 2, "tag": "tier0_range_maker_lock",
                "a1": "KXETHD-T1519.99", "a2": "KXETHD-T1524.99",
                "range_ticker": "KXETH-B1522", "entry_cost": 0.19, "is_long_range": True, "created_mono": 98.0,
            }
        },
        contracts=cmap, positions={}, now_ms=now_ms, now_mono=100.0,
    )
    assert any(oid == "mk-1" and rsn == "range_closed" for oid, _, rsn in stale_mk)

    # 3. Exact Multi-Bucket 2-Span Contiguous Partition Arbitrage: R1[1515,1520) + R2[1520,1525) + Above(1525) + NO Above(1515) == $1.00!
    # Intermediate Above(1520) is intentionally ABSENT -> single-bucket triangles cannot fire, ONLY multi-bucket fires!
    a0 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1514.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1514.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1514.99", "KXETHD", bid=0.72, ask=0.74, exchange_index=2),
    )
    r1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1517", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1515.00, cap_strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1517", "KXETH", bid=0.14, ask=0.18, exchange_index=2),
    )
    r2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1520.00, cap_strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1522", "KXETH", bid=0.14, ask=0.18, exchange_index=2),
    )
    a_hi = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1524.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1524.99", "KXETHD", bid=0.20, ask=0.22, exchange_index=2),
    )
    # Sum A = 0.18 + 0.18 + 0.22 + (1 - 0.72) = 0.86 (+ ~5c fees = 0.91 << $1.00!) -> 4-leg multi-bucket arb!
    sigs_mb = detect_kalshi_structural_arb(
        [a0, r1, r2, a_hi],
        kalshi_shard_cash={2: Fraction(90)},
        venue_equity={VenueKind.KALSHI: Fraction(120)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
    )
    mb_a = [s for s in sigs_mb if s.pillar == "tier1_kalshi_multibucket_arb"]
    assert len(mb_a) == 1 and len(mb_a[0].orders) == 4


def test_wave10_vector3_hourly_boundary_and_spring_coil_wings() -> None:
    """Verify Wave 10 Vector 3 IN FULL: hourly boundary (:50-:00) tightened structural/TWAP thresholds + pre-catalyst 8x-20x spring-coil wings."""
    from datetime import datetime, timezone
    from semarb.live.fast_sniper import detect_kalshi_structural_arb, is_catalyst_spring_coil_window

    # 1. Catalyst window detector (8:30 AM EST macro, 9:30 AM equity open, or OPRA stress >= 1.25)
    assert is_catalyst_spring_coil_window(13.50, 1.0) is True   # 8:30 AM EST macro!
    assert is_catalyst_spring_coil_window(14.50, 1.0) is True   # 9:30 AM EST open!
    assert is_catalyst_spring_coil_window(11.50, 1.35) is True  # Elevated OPRA tail stress!
    assert is_catalyst_spring_coil_window(11.50, 1.00) is False # Quiet non-catalyst hour!

    # 2. Hourly boundary (:55Z -> 5 min left) lowers monotonicity threshold to 0.5c (vs 0.8c mid-hour)
    now_ms = int(datetime(2026, 12, 3, 13, 30, 0, tzinfo=timezone.utc).timestamp() * 1000)  # 13:30 UTC (8:30 AM macro!)
    exp_5m = now_ms + 300_000
    a1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXNASDAQ100U-T27350", event_id="KXNASDAQ100U",
        asset="NDX", horizon_tag="1h", strike=27_350.0, expiry_ms=exp_5m,
        fee_coeff=Fraction(7, 100), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXNASDAQ100U-T27350", "KXNASDAQ100U", bid=0.50, ask=0.51, exchange_index=0),
    )
    a2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXNASDAQ100U-T27400", event_id="KXNASDAQ100U",
        asset="NDX", horizon_tag="1h", strike=27_400.0, expiry_ms=exp_5m,
        fee_coeff=Fraction(7, 100), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXNASDAQ100U-T27400", "KXNASDAQ100U", bid=0.552, ask=0.57, exchange_index=0),
    )
    sigs_hb = detect_kalshi_structural_arb(
        [a1, a2],
        kalshi_shard_cash={0: Fraction(60)},
        venue_equity={VenueKind.KALSHI: Fraction(120)},
        positions={},
        event_exposures={},
        now_ms=now_ms,
    )
    assert any(s.pillar == "tier1_kalshi_monotonicity" for s in sigs_hb)

    # 3. Pre-catalyst 8x-20x spring-coil wing on NDX at 13:30 UTC (ask=0.09, OPRA tail stress=1.40 -> posts 0%-fee wing @ 0.08!)
    c_wing = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXNASDAQ100U-T27550", event_id="KXNASDAQ100U",
        asset="NDX", horizon_tag="1h", strike=27_550.0, expiry_ms=now_ms + 3_600_000,
        fee_coeff=Fraction(7, 100), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXNASDAQ100U-T27550", "KXNASDAQ100U", bid=0.06, ask=0.09, exchange_index=0),
    )
    sigs_w = evaluate_fast_signals(
        contracts=[c_wing], live_spots={"NDX": 27_440.0}, live_vols={"NDX": 0.28},
        fresh_spot_mono={"NDX": 100.0}, twap_1s_buffers={},
        free_cash={VenueKind.KALSHI: Fraction(60)}, venue_equity={VenueKind.KALSHI: Fraction(120)},
        kalshi_shard_cash={0: Fraction(60)}, positions={}, event_exposures={},
        now_ms=now_ms, now_mono=100.0, opra_stress=1.40,
    )
    wings = [s for s in sigs_w if s.pillar == "tier2_spring_coil_wing"]
    assert len(wings) == 1 and wings[0].orders[0].post_only is True and wings[0].orders[0].limit_price == Fraction(8, 100)


def test_wave11_locked_triangle_shield_single_leg_ioc_and_portfolio_delta_hedge() -> None:
    """Verify Wave 11: locked triangle shield blocks dynamic exits from unwinding A1/A2, 1-leg IOC lock priority, and 0%-fee portfolio delta neutralizer."""
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        compute_locked_triangle_quantities,
        evaluate_dynamic_exits,
        evaluate_portfolio_delta_hedges,
        evaluate_range_inventory_hedges,
        find_stale_resting_range_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 1_800_000

    a1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1519.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1519.99", "KXETHD", bid=0.70, ask=0.72, exchange_index=2),
    )
    a2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1524.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1524.99", "KXETHD", bid=0.20, ask=0.21, exchange_index=2),
    )
    r_eth = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1520.00, cap_strike=1524.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1522", "KXETH", bid=0.10, ask=0.28, exchange_index=2),
    )

    # 1. Exact locked triangle ledger: +7 Range, -7 A1, +7 A2 -> ALL 7 locked -> dynamic_exits MUST NOT unwind A1!
    pos_map = {
        (VenueKind.KALSHI, "KXETH-B1522"): Fraction(7),
        (VenueKind.KALSHI, "KXETHD-T1519.99"): Fraction(-7),
        (VenueKind.KALSHI, "KXETHD-T1524.99"): Fraction(7),
    }
    lk_above, lk_range = compute_locked_triangle_quantities([a1, a2, r_eth], pos_map)
    assert lk_range["KXETH-B1522"] == 7 and lk_above["KXETHD-T1519.99"] == 7 and lk_above["KXETHD-T1524.99"] == 7

    pos_a1_short = PositionDetail(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1519.99", event_id="KXETHD",
        net_qty=Fraction(-7), avg_entry_price=Fraction(13, 100), m2m_value_usd=Fraction(200, 100), exchange_index=2,
    )
    # Without shield, NO exit proceeds (~0.27) vs cost (0.13) = 2.08x would fire exit_edge_flip; WITH shield -> ZERO exits!
    ex_shielded = evaluate_dynamic_exits(
        contracts=[a1],
        position_details={(VenueKind.KALSHI, "KXETHD-T1519.99"): pos_a1_short},
        live_spots={"ETH": 1528.0},
        live_vols={"ETH": 1.0},
        twap_1s_buffers={},
        venue_equity={VenueKind.KALSHI: Fraction(100)},
        now_ms=now_ms,
        locked_above_qty=lk_above,
    )
    assert ex_shielded == []

    # 2. Bug-B Fix: Single-leg IOC lock priority when we already hold +7 A2 and need ONLY -7 A1 (never buys 2x A2!)
    pos_r_long = PositionDetail(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1522", event_id="KXETH",
        net_qty=Fraction(7), avg_entry_price=Fraction(19, 100), m2m_value_usd=Fraction(133, 100), exchange_index=2,
    )
    h1_single = evaluate_range_inventory_hedges(
        contracts=[a1, a2, r_eth],
        position_details={(VenueKind.KALSHI, "KXETH-B1522"): pos_r_long},
        positions={(VenueKind.KALSHI, "KXETH-B1522"): Fraction(7), (VenueKind.KALSHI, "KXETHD-T1524.99"): Fraction(7)},
        kalshi_shard_cash={2: Fraction(80)},
        now_ms=now_ms,
    )
    assert len(h1_single) == 1 and h1_single[0].pillar == "tier0_range_triangle_lock"
    assert len(h1_single[0].orders) == 1 and h1_single[0].orders[0].instrument_id == "KXETHD-T1519.99" and h1_single[0].orders[0].side == "sell_yes"

    # 3. Portfolio Delta Neutralizer: heavy unlocked LONG BTC (+40 ATM) -> net delta >> +$10/1% -> posts 0%-fee sell_yes hedge!
    c_btc_atm = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-T52500", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=52_500.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-T52500", "KXBTCD", bid=0.49, ask=0.51, exchange_index=2),
    )
    deltas, d_sigs = evaluate_portfolio_delta_hedges(
        contracts=[c_btc_atm],
        positions={(VenueKind.KALSHI, "KXBTCD-T52500"): Fraction(40)},
        locked_above_qty={},
        locked_range_qty={},
        live_spots={"BTC": 52_500.0},
        live_vols={"BTC": 1.00},
        kalshi_shard_cash={2: Fraction(85)},
        now_ms=now_ms,
    )
    assert deltas.get("BTC", 0.0) >= 10.0
    assert len(d_sigs) == 1 and d_sigs[0].pillar == "tier0_portfolio_delta_hedge"
    assert d_sigs[0].orders[0].side == "sell_yes" and d_sigs[0].orders[0].post_only is True

    # Ensure resting delta-hedge quote is NOT immediately killed by Range anchor_missing check!
    stale_dh = find_stale_resting_range_quotes(
        resting_quotes={
            "dh-1": {
                "instrument_id": "KXBTCD-T52500", "side": "sell_yes", "limit_price": 0.50,
                "exchange_index": 2, "tag": "tier0_portfolio_delta_hedge", "a1": "", "a2": "", "created_mono": 95.0,
            }
        },
        contracts={(VenueKind.KALSHI, "KXBTCD-T52500"): c_btc_atm},
        positions={}, now_ms=now_ms, now_mono=100.0,
    )
    assert stale_dh == []

    # 4. Wave 11B CRITICAL REGRESSION TEST: detect_cross_venue_exact_arb MUST NEVER pair PMUS Above(52300) with Kalshi Range[52300, 52399.99]!
    pmus_above = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52300", event_id="pmus-btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_300.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-52300", "pmus-btc-hr", bid=0.46, ask=0.50),
    )
    kalshi_range_same_floor = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC-B52350", event_id="KXBTC",
        asset="BTC", horizon_tag="1h", strike=52_300.0, cap_strike=52_399.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXBTC-B52350", "KXBTC", bid=0.06, ask=0.08, exchange_index=2),
    )
    false_xarb = detect_cross_venue_exact_arb(
        [pmus_above, kalshi_range_same_floor],
        free_cash={VenueKind.PMUS: Fraction(140), VenueKind.KALSHI: Fraction(90)},
        now_ms=now_ms,
    )
    assert false_xarb == []


def test_wave12_pmus_kalshi_anchored_mm_and_subsecond_cancel_shield() -> None:
    """Verify Wave 12 Vector 2: model-free 0%-fee PMUS MM anchored off Kalshi 1c books (Mode A entry, Mode B exit MM, Range rejection, and sub-second cancel shield)."""
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        detect_pmus_kalshi_anchored_mm,
        find_stale_resting_pmus_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 900_000

    # Wide PMUS 15m book (0.35 / 0.65) vs crisp 1c-wide Kalshi 15m anchor (0.49 / 0.50 -> mid = 0.495)
    p_btc = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-15m-test", event_id="pmus-btc-15m",
        asset="BTC", horizon_tag="15m", strike=51_600.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-15m-test", "pmus-btc-15m", bid=0.35, ask=0.65),
    )
    k_btc = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-TEST", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=51_600.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-TEST", "KXBTC15M", bid=0.49, ask=0.50, exchange_index=2),
    )
    # Kalshi Range with same floor MUST NEVER be used as an Above anchor!
    k_rng = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC-B51650", event_id="KXBTC",
        asset="BTC", horizon_tag="15m", strike=51_600.0, cap_strike=51_699.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXBTC-B51650", "KXBTC", bid=0.10, ask=0.11, exchange_index=2),
    )

    # 0. Range contract alone -> ZERO PMUS quotes (Range-vs-Above safety invariant!)
    assert detect_pmus_kalshi_anchored_mm(
        [p_btc, k_rng],
        free_cash={VenueKind.PMUS: Fraction(60)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms,
    ) == []

    # 1. Mode A Entry: two-sided 0%-fee PMUS GTC quotes at 0.47 / 0.53 (+/-3c in calm vol <1.35 with 5Hz lead shield in Wave 20!)
    sigs_a = detect_pmus_kalshi_anchored_mm(
        [p_btc, k_btc],
        free_cash={VenueKind.PMUS: Fraction(60)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms,
    )
    assert len(sigs_a) == 1 and sigs_a[0].pillar == "tier1_pmus_kalshi_mm" and len(sigs_a[0].orders) == 2
    sides_px = {o.side: o.limit_price for o in sigs_a[0].orders}
    assert sides_px["buy_yes"] == Fraction(47, 100) and sides_px["sell_yes"] == Fraction(53, 100)

    # 2. Mode B Exit MM: holding short -20 PMUS @ NO 0.52 (entry YES=0.48), Kalshi dropped to 0.30/0.31 -> bids 0.26 to take +22c profit!
    k_btc_low = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-TEST", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=51_600.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-TEST", "KXBTC15M", bid=0.30, ask=0.31, exchange_index=2),
    )
    p_btc_wide = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-15m-test", event_id="pmus-btc-15m",
        asset="BTC", horizon_tag="15m", strike=51_600.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-15m-test", "pmus-btc-15m", bid=0.18, ask=0.45),
    )
    pos_short = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-15m-test", event_id="pmus-btc-15m",
        net_qty=Fraction(-20), avg_entry_price=Fraction(52, 100), m2m_value_usd=Fraction(14), exchange_index=0,
    )
    sigs_b = detect_pmus_kalshi_anchored_mm(
        [p_btc_wide, k_btc_low],
        free_cash={VenueKind.PMUS: Fraction(60)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={(VenueKind.PMUS, "cpc-btc-updown-15m-test"): Fraction(-20)},
        position_details={(VenueKind.PMUS, "cpc-btc-updown-15m-test"): pos_short},
        event_exposures={}, now_ms=now_ms,
    )
    assert len(sigs_b) == 1 and sigs_b[0].pillar == "tier0_pmus_kalshi_exit_mm"
    assert sigs_b[0].orders[0].side == "buy_yes" and sigs_b[0].orders[0].limit_price == Fraction(25, 100)

    # 3. Sub-second PMUS cancel shield: resting PMUS bid @ 0.47 when Kalshi anchor drops to 0.305 -> CANCEL IMMEDIATELY!
    cmap = {(VenueKind.PMUS, p_btc_wide.instrument_id): p_btc_wide, (VenueKind.KALSHI, k_btc_low.instrument_id): k_btc_low}
    stale_p = find_stale_resting_pmus_quotes(
        resting_quotes={
            "pm-bad": {
                "instrument_id": p_btc_wide.instrument_id, "side": "buy_yes", "limit_price": 0.47,
                "tag": "tier1_pmus_kalshi_mm", "k_anchor": k_btc_low.instrument_id, "created_mono": 98.0,
            },
            "pm-ok": {
                "instrument_id": p_btc_wide.instrument_id, "side": "sell_yes", "limit_price": 0.36,
                "tag": "tier1_pmus_kalshi_mm", "k_anchor": k_btc_low.instrument_id, "created_mono": 98.0,
            },
        },
        contracts=cmap, positions={}, now_ms=now_ms, now_mono=100.0,
    )
    s_ids = {oid for oid, _, _ in stale_p}
    assert "pm-bad" in s_ids and "pm-ok" not in s_ids


def test_wave13_pmus_monotonicity_5m_mm_and_storm_vol_cushion() -> None:
    """Verify Wave 13 Vector 1: PMUS-internal monotonicity arb, 0%-fee 5m micro-spread MM + 5Hz shield, and storm-vol 4c cushion."""
    from semarb.live.fast_sniper import (
        detect_pmus_kalshi_anchored_mm,
        detect_pmus_monotonicity_and_5m_mm,
        find_stale_resting_pmus_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_1h = now_ms + 1_800_000
    exp_5m = now_ms + 200_000  # 200s left inside [90s, 285s]

    # 1. PMUS-internal risk-free monotonicity violation: Above(1500) ask=0.50 + NO Above(1510) bid=0.56 -> cost=0.94 (+6c before tiny fee!)
    p_lo = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1500", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1500.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1500", "pmus-eth-hr", bid=0.48, ask=0.50),
    )
    p_hi = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1510", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1510.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1510", "pmus-eth-hr", bid=0.57, ask=0.60),
    )
    # 2. PMUS 5m wide-spread contract (0.40 / 0.60, ATM strike=51750, spot=51750 -> model=0.50, mid=0.50, storm vol=2.2 -> posts 0.45 / 0.55!)
    p_5m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-5m-live", event_id="pmus-btc-5m",
        asset="BTC", horizon_tag="5m", strike=51_750.0, expiry_ms=exp_5m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-5m-live", "pmus-btc-5m", bid=0.40, ask=0.60),
    )
    sigs = detect_pmus_monotonicity_and_5m_mm(
        [p_lo, p_hi, p_5m],
        free_cash={VenueKind.PMUS: Fraction(60)},
        venue_equity={VenueKind.PMUS: Fraction(215)},
        positions={},
        event_exposures={},
        live_spots={"BTC": 51_750.0, "ETH": 1505.0},
        live_vols={"BTC": 2.20, "ETH": 2.20},
        fresh_spot_mono={"BTC": 99.0, "ETH": 99.0},
        now_ms=now_ms,
        now_mono=100.0,
    )
    mono = [s for s in sigs if s.pillar == "tier1_pmus_monotonicity"]
    mm5 = [s for s in sigs if s.pillar == "tier1_pmus_5m_mm"]
    assert len(mono) == 1 and len(mono[0].orders) == 2
    assert len(mm5) == 1 and len(mm5[0].orders) == 2
    px5 = {o.side: o.limit_price for o in mm5[0].orders}
    assert px5["buy_yes"] == Fraction(45, 100) and px5["sell_yes"] == Fraction(55, 100)

    # 3. 5m CFB spot cancel shield: BTC drops sharply so model prob < 0.40 -> cancels resting 0.45 bid immediately!
    stale5 = find_stale_resting_pmus_quotes(
        resting_quotes={
            "pm5-bid": {
                "instrument_id": p_5m.instrument_id, "side": "buy_yes", "limit_price": 0.45,
                "tag": "tier1_pmus_5m_mm", "k_anchor": "", "created_mono": 95.0,
            }
        },
        contracts={(VenueKind.PMUS, p_5m.instrument_id): p_5m},
        positions={}, now_ms=now_ms, now_mono=100.0,
        live_spots={"BTC": 51_600.0}, live_vols={"BTC": 2.20},
    )
    assert any(oid == "pm5-bid" and "adverse_5m_bid" in rsn for oid, _, rsn in stale5)

    # 4. Storm-vol adaptive 5c cushion on tier1_pmus_kalshi_mm (vol=2.60 -> quotes 0.45 / 0.55 in Wave 18!)
    k_btc = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-STORM", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=51_750.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-STORM", "KXBTC15M", bid=0.49, ask=0.50, exchange_index=2),
    )
    p_btc = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-storm", event_id="pmus-btc-15m",
        asset="BTC", horizon_tag="15m", strike=51_750.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-storm", "pmus-btc-15m", bid=0.35, ask=0.65),
    )
    sigs_st = detect_pmus_kalshi_anchored_mm(
        [p_btc, k_btc],
        free_cash={VenueKind.PMUS: Fraction(60)}, venue_equity={VenueKind.PMUS: Fraction(215)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"BTC": 2.60},
    )
    assert len(sigs_st) == 1
    st_px = {o.side: o.limit_price for o in sigs_st[0].orders}
    assert st_px["buy_yes"] == Fraction(45, 100) and st_px["sell_yes"] == Fraction(55, 100)


def test_wave14_pmus_delta_hedge_xvenue_lock_shield_and_15m_1h_same_expiry_arb() -> None:
    """Verify Wave 14: PMUS-enabled portfolio delta hedge, cross-venue locked-triangle shield, and exact 15m <-> 1h same-expiry arb."""
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        compute_locked_triangle_quantities,
        detect_same_expiry_15m_1h_arb,
        evaluate_dynamic_exits,
        evaluate_portfolio_delta_hedges,
    )

    now_ms = 1_700_000_000_000
    exp_00 = now_ms + 720_000  # 12 min left (:48 -> :00 overlap!)

    # 1. Cross-Venue Locked-Triangle Shield: -60 PMUS Above(52300) + 60 PMUS Above(52400) + 60 Kalshi Range[52300, 52399.99]
    p_a1 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52300", event_id="pmus-btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_300.0, expiry_ms=exp_00,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-52300", "pmus-btc-hr", bid=0.25, ask=0.30),
    )
    p_a2 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52400", event_id="pmus-btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_400.0, expiry_ms=exp_00,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-52400", "pmus-btc-hr", bid=0.35, ask=0.40),
    )
    k_rng = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC-B52350", event_id="KXBTC",
        asset="BTC", horizon_tag="1h", strike=52_300.0, cap_strike=52_399.99, expiry_ms=exp_00,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXBTC-B52350", "KXBTC", bid=0.08, ask=0.10, exchange_index=2),
    )
    pos_x = {
        (VenueKind.PMUS, "cpc-btc-above-hr-52300"): Fraction(-130),
        (VenueKind.PMUS, "cpc-btc-above-hr-52400"): Fraction(60),
        (VenueKind.KALSHI, "KXBTC-B52350"): Fraction(130),
    }
    lk_ab, lk_rg = compute_locked_triangle_quantities([p_a1, p_a2, k_rng], pos_x)
    assert lk_rg["KXBTC-B52350"] == 60 and lk_ab["cpc-btc-above-hr-52300"] == 60 and lk_ab["cpc-btc-above-hr-52400"] == 60
    # evaluate_dynamic_exits MUST NOT unwind our 60 locked PMUS 52400 contracts!
    pos_a2_det = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52400", event_id="pmus-btc-hr",
        net_qty=Fraction(60), avg_entry_price=Fraction(18, 100), m2m_value_usd=Fraction(21), exchange_index=0,
    )
    assert evaluate_dynamic_exits(
        contracts=[p_a2], position_details={(VenueKind.PMUS, "cpc-btc-above-hr-52400"): pos_a2_det},
        live_spots={"BTC": 51_900.0}, live_vols={"BTC": 2.0}, twap_1s_buffers={},
        venue_equity={VenueKind.PMUS: Fraction(200)}, now_ms=now_ms, locked_above_qty=lk_ab,
    ) == []

    # 2. PMUS-Enabled Portfolio Delta Neutralizer when Kalshi has $1 cash and PMUS has $45 cash (heavy net SHORT BTC -> buys PMUS ATM!)
    p_atm = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-51900", event_id="pmus-btc-hr",
        asset="BTC", horizon_tag="1h", strike=51_900.0, expiry_ms=now_ms + 1_800_000,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-51900", "pmus-btc-hr", bid=0.47, ask=0.53),
    )
    deltas, d_sigs = evaluate_portfolio_delta_hedges(
        contracts=[p_atm],
        positions={(VenueKind.PMUS, "cpc-btc-above-hr-51900"): Fraction(-45)},
        locked_above_qty={}, locked_range_qty={},
        live_spots={"BTC": 51_900.0}, live_vols={"BTC": 2.0},
        kalshi_shard_cash={2: Fraction(1)},
        free_cash={VenueKind.PMUS: Fraction(45), VenueKind.KALSHI: Fraction(1)},
        now_ms=now_ms,
    )
    assert deltas.get("BTC", 0.0) <= -10.0
    assert len(d_sigs) == 1 and d_sigs[0].venue is VenueKind.PMUS
    assert d_sigs[0].orders[0].side == "buy_yes" and d_sigs[0].orders[0].reduce_only is True

    # 3. Exact 15m <-> 1h Same-`:00`-Expiry Monotonicity Arb: PMUS 15m (strike=1505) ask=0.44 + PMUS 1h (strike=1510) bid=0.52 -> cost=0.92 (+8c risk-free!)
    p_15m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-eth-updown-15m-1245z", event_id="pmus-eth-15m",
        asset="ETH", horizon_tag="15m", strike=1505.0, expiry_ms=exp_00,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-eth-updown-15m-1245z", "pmus-eth-15m", bid=0.40, ask=0.44),
    )
    p_1h_hi = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-eth-above-hr-1510", event_id="pmus-eth-1h",
        asset="ETH", horizon_tag="1h", strike=1510.0, expiry_ms=exp_00,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-eth-above-hr-1510", "pmus-eth-1h", bid=0.53, ask=0.57),
    )
    se_sigs = detect_same_expiry_15m_1h_arb(
        [p_15m, p_1h_hi],
        free_cash={VenueKind.PMUS: Fraction(45), VenueKind.KALSHI: Fraction(5)},
        kalshi_shard_cash={2: Fraction(5)},
        now_ms=now_ms,
    )
    assert len(se_sigs) == 1 and se_sigs[0].pillar == "tier1_same_expiry_15m_1h_arb" and len(se_sigs[0].orders) == 2


def test_wave15_ladder_interpolation_mm_and_subsecond_shield() -> None:
    """Verify Wave 15 model-free cross-strike linear-interpolation 0%-fee ladder MM on Kalshi equity (NDX) & PMUS crypto + sub-second cancel shield."""
    from semarb.live.fast_sniper import (
        detect_ladder_interpolation_mm,
        find_stale_resting_pmus_quotes,
        find_stale_resting_range_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 1_800_000

    # 1. Kalshi Nasdaq-100 ladder: K=27050 (0.61/0.63 -> 0.62), K=27060 (wide 0.40/0.60), K=27070 (0.41/0.43 -> 0.42)
    # Exact linear interpolation at K=27060 -> p_interp = 0.52 -> posts 0%-fee post_only quotes at 0.48 / 0.56!
    n_lo = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXNASDAQ100U-T27050", event_id="KXNASDAQ100U",
        asset="NDX", horizon_tag="1h", strike=27_050.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXNASDAQ100U-T27050", "KXNASDAQ100U", bid=0.61, ask=0.63, exchange_index=0),
    )
    n_mid = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXNASDAQ100U-T27060", event_id="KXNASDAQ100U",
        asset="NDX", horizon_tag="1h", strike=27_060.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXNASDAQ100U-T27060", "KXNASDAQ100U", bid=0.40, ask=0.60, exchange_index=0),
    )
    n_hi = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXNASDAQ100U-T27070", event_id="KXNASDAQ100U",
        asset="NDX", horizon_tag="1h", strike=27_070.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXNASDAQ100U-T27070", "KXNASDAQ100U", bid=0.41, ask=0.43, exchange_index=0),
    )
    sigs_eq = detect_ladder_interpolation_mm(
        [n_lo, n_mid, n_hi],
        free_cash={VenueKind.KALSHI: Fraction(40)},
        kalshi_shard_cash={0: Fraction(35)},
        venue_equity={VenueKind.KALSHI: Fraction(100)},
        positions={}, event_exposures={}, live_vols={"NDX": 0.27}, now_ms=now_ms,
    )
    assert len(sigs_eq) == 1 and sigs_eq[0].pillar == "tier1_ladder_interp_mm" and len(sigs_eq[0].orders) == 2
    px_eq = {o.side: o.limit_price for o in sigs_eq[0].orders}
    assert px_eq["buy_yes"] == Fraction(48, 100) and px_eq["sell_yes"] == Fraction(56, 100)
    assert all(o.post_only is True and o.exchange_index == 0 for o in sigs_eq[0].orders)

    # 2. Sub-second shield cancels Kalshi interp bid @ 0.48 if neighbors drop so p_interp = 0.48 (within 1.5c!)
    n_lo_drop = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXNASDAQ100U-T27050", event_id="KXNASDAQ100U",
        asset="NDX", horizon_tag="1h", strike=27_050.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXNASDAQ100U-T27050", "KXNASDAQ100U", bid=0.53, ask=0.55, exchange_index=0),
    )
    cmap_k = {(VenueKind.KALSHI, c.instrument_id): c for c in (n_lo_drop, n_mid, n_hi)}
    stale_k = find_stale_resting_range_quotes(
        resting_quotes={
            "ki-1": {
                "instrument_id": "KXNASDAQ100U-T27060", "side": "buy_yes", "limit_price": 0.48,
                "exchange_index": 0, "tag": "tier1_ladder_interp_mm",
                "lo_id": "KXNASDAQ100U-T27050", "hi_id": "KXNASDAQ100U-T27070", "w_hi": 0.5, "created_mono": 98.0,
            }
        },
        contracts=cmap_k, positions={}, now_ms=now_ms, now_mono=100.0,
    )
    assert any(oid == "ki-1" and "adverse_interp_bid" in rsn for oid, _, rsn in stale_k)

    # 3. Also works on PMUS wide interior strike + PMUS shield cancels on adverse move!
    p_lo = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1500", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1500.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1500", "pmus-eth-hr", bid=0.69, ask=0.71),
    )
    p_mid = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1505", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1505.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1505", "pmus-eth-hr", bid=0.45, ask=0.65),
    )
    p_hi = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1510", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1510.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1510", "pmus-eth-hr", bid=0.49, ask=0.51),
    )
    sigs_p = detect_ladder_interpolation_mm(
        [p_lo, p_mid, p_hi],
        free_cash={VenueKind.PMUS: Fraction(110)}, kalshi_shard_cash={},
        venue_equity={VenueKind.PMUS: Fraction(240)},
        positions={}, event_exposures={}, live_vols={"ETH": 1.50}, now_ms=now_ms,
    )
    assert len(sigs_p) == 1 and sigs_p[0].venue is VenueKind.PMUS
    cmap_p = {(VenueKind.PMUS, c.instrument_id): c for c in (p_lo, p_mid, p_hi)}
    stale_p = find_stale_resting_pmus_quotes(
        resting_quotes={
            "pi-1": {
                "instrument_id": "cpceth-1505", "side": "sell_yes", "limit_price": 0.61,
                "tag": "tier1_ladder_interp_mm", "lo_id": "cpceth-1500", "hi_id": "cpceth-1510", "w_hi": 0.5, "created_mono": 98.0,
            }
        },
        contracts=cmap_p, positions={}, now_ms=now_ms, now_mono=100.0,
    )
    assert any(oid == "pi-1" and "adverse_interp_ask" in rsn for oid, _, rsn in stale_p)


def test_wave16_xvenue_triangle_delta_aware_mm_and_opra_isolation() -> None:
    """Verify Wave 16 Vector 1 + Regression Purge:
    1. Equity OPRA stress (SPY/QQQ=1.67) NEVER triggers tier2_spring_coil_wing on crypto when crypto OPRA=1.0!
    2. Portfolio-delta-aware MM blocks same-sign bids when XRP delta >= +$12/1% while allowing delta-reducing asks!
    3. Emergency |delta| >= $25/1% fires aggressive IOC neutralizer in evaluate_portfolio_delta_hedges!
    4. Cross-venue Kalshi Range[K1, K2) + PMUS Above(K1)/Above(K2) 3-leg exact triangle arb!
    """
    from datetime import datetime, timezone
    from semarb.live.fast_sniper import (
        detect_cross_venue_triangle_arb,
        detect_ladder_interpolation_mm,
        detect_pmus_kalshi_anchored_mm,
        evaluate_fast_signals,
        evaluate_portfolio_delta_hedges,
    )

    now_dt = datetime(2026, 12, 3, 12, 48, 0, tzinfo=timezone.utc)
    now_ms = int(now_dt.timestamp() * 1000)
    exp_ms = now_ms + 720_000  # 12 min left

    # 1. OPRA Isolation: SPY/QQQ opra_stress_equity=1.70 MUST NOT trigger tier2_spring_coil_wing on ETH crypto!
    p_eth_wing = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-eth-above-hr-1515", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1515.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-eth-above-hr-1515", "pmus-eth-hr", bid=0.06, ask=0.09),
    )
    sigs_iso = evaluate_fast_signals(
        contracts=[p_eth_wing],
        live_spots={"ETH": 1502.0},
        live_vols={"ETH": 1.50},
        fresh_spot_mono={"ETH": 100.0},
        twap_1s_buffers={},
        free_cash={VenueKind.PMUS: Fraction(80)},
        venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={},
        positions={},
        event_exposures={},
        now_ms=now_ms,
        now_mono=100.5,
        opra_stress=1.70,
        opra_stress_crypto=1.0,
        opra_stress_equity=1.70,
    )
    assert not any(s.pillar == "tier2_spring_coil_wing" for s in sigs_iso)

    # 2. Portfolio-Delta-Aware MM: XRP delta = +$35/1% -> blocks buy_yes on tier1_pmus_kalshi_mm, ONLY emits sell_yes!
    p_xrp = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpcxrp-xrp-updown-15m", event_id="pmus-xrp-15m",
        asset="XRP", horizon_tag="15m", strike=0.86, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpcxrp-xrp-updown-15m", "pmus-xrp-15m", bid=0.30, ask=0.70),
    )
    k_xrp = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXXRP15M-TEST", event_id="KXXRP15M",
        asset="XRP", horizon_tag="15m", strike=0.86, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXXRP15M-TEST", "KXXRP15M", bid=0.49, ask=0.51, exchange_index=2),
    )
    mm_xrp = detect_pmus_kalshi_anchored_mm(
        [p_xrp, k_xrp],
        free_cash={VenueKind.PMUS: Fraction(80)},
        venue_equity={VenueKind.PMUS: Fraction(210)},
        positions={}, event_exposures={}, now_ms=now_ms,
        live_vols={"XRP": 1.45},
        portfolio_delta_1pct={"XRP": 35.0},
    )
    assert len(mm_xrp) == 1
    assert all(o.side == "sell_yes" for o in mm_xrp[0].orders)

    # 3. Emergency |delta| >= $25/1% fires aggressive IOC neutralizer!
    p_xrp_liq = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpcxrp-xrp-updown-15m", event_id="pmus-xrp-15m",
        asset="XRP", horizon_tag="15m", strike=0.86, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpcxrp-xrp-updown-15m", "pmus-xrp-15m", bid=0.48, ask=0.52),
    )
    deltas, dh_ioc = evaluate_portfolio_delta_hedges(
        contracts=[p_xrp_liq],
        positions={(VenueKind.PMUS, "cpcxrp-xrp-updown-15m"): Fraction(120)},
        locked_above_qty={}, locked_range_qty={},
        live_spots={"XRP": 0.86}, live_vols={"XRP": 1.40},
        kalshi_shard_cash={}, free_cash={VenueKind.PMUS: Fraction(80)},
        now_ms=now_ms,
    )
    assert deltas.get("XRP", 0.0) >= 25.0
    # Wave 18 Regression Purge: urgent delta hedge stays 0%-fee GTC urgent_maker (NEVER crosses wide PMUS spread as 9.5%-fee IOC!)
    assert len(dh_ioc) == 1 and dh_ioc[0].orders[0].time_in_force == "gtc" and dh_ioc[0].metadata.get("mode") == "urgent_maker" and dh_ioc[0].orders[0].side == "sell_yes"

    # 4. Cross-Venue 3-Leg Triangle Arb: Kalshi Range[1510, 1520) @ 0.11 + PMUS A2(1520) @ 0.28 + PMUS NO A1(1510) @ 0.48 = $0.87 gross (+8c net after fees!)
    k_rng = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1515", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1510.0, cap_strike=1519.99, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1515", "KXETH", bid=0.09, ask=0.11, bid_qty=25.0, ask_qty=25.0, exchange_index=2),
    )
    p_a1 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1510", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1510.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1510", "pmus-eth-hr", bid=0.52, ask=0.55, bid_qty=60.0, ask_qty=60.0),
    )
    p_a2 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1520", event_id="pmus-eth-hr",
        asset="ETH", horizon_tag="1h", strike=1520.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1520", "pmus-eth-hr", bid=0.26, ask=0.28, bid_qty=40.0, ask_qty=40.0),
    )
    xtri = detect_cross_venue_triangle_arb(
        [k_rng, p_a1, p_a2],
        free_cash={VenueKind.PMUS: Fraction(100), VenueKind.KALSHI: Fraction(60)},
        kalshi_shard_cash={2: Fraction(60)},
        now_ms=now_ms,
    )
    assert len(xtri) == 1 and xtri[0].pillar == "tier1_xvenue_triangle"
    assert len(xtri[0].orders) == 3
    # Thinnest leg (Kalshi Range, size=25) MUST execute first!
    assert xtri[0].orders[0].instrument_id == "KXETH-B1515" and xtri[0].orders[0].side == "buy_yes"
    assert any(o.venue is VenueKind.PMUS and o.instrument_id == "cpceth-1520" and o.side == "buy_yes" for o in xtri[0].orders)
    assert any(o.venue is VenueKind.PMUS and o.instrument_id == "cpceth-1510" and o.side == "sell_yes" for o in xtri[0].orders)


def test_wave17_avellaneda_skew_cash_scaling_5m_exit_mm_and_range_reserve() -> None:
    """Verify Wave 17 Vector 2 + 2 Surgical Regression Purges:
    1. Avellaneda-Stoikov inventory skew shifts BOTH bid & ask down when net long (+$10/1% -> -2c skew!) & scales qty up to 34 when PMUS cash >= $100!
    2. New tier0_pmus_5m_exit_mm posts 0%-fee profit-taking exit quotes on held 5m PMUS positions + sub-second CFB cancel shield!
    3. Kalshi tier1_replication_range_mm pauses when shard cash < $18 (prevents unhedged Range expiry bleed)!
    """
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        detect_kalshi_structural_arb,
        detect_pmus_kalshi_anchored_mm,
        detect_pmus_monotonicity_and_5m_mm,
        find_stale_resting_pmus_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_15m = now_ms + 720_000
    exp_5m = now_ms + 180_000

    # 1. Avellaneda-Stoikov skew + high-cash edge scaling on PMUS Kalshi-anchored MM
    p_btc = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-15m", event_id="pmus-btc-15m",
        asset="BTC", horizon_tag="15m", strike=51_300.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-15m", "pmus-btc-15m", bid=0.35, ask=0.65),
    )
    k_btc = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-TEST", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=51_300.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-TEST", "KXBTC15M", bid=0.49, ask=0.51, exchange_index=2),
    )
    # Zero delta -> symmetric around k_mid=50c (+/- 4c -> bid=46c, ask=54c in Wave 18!)
    s_flat = detect_pmus_kalshi_anchored_mm(
        [p_btc, k_btc],
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(230)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"BTC": 1.50},
        portfolio_delta_1pct={"BTC": 0.0},
    )
    px_flat = {o.side: o.limit_price for o in s_flat[0].orders}
    assert px_flat["buy_yes"] == Fraction(46, 100) and px_flat["sell_yes"] == Fraction(54, 100)

    # Net long +$11/1% -> skew_c = +2c -> adj_mid = 48c -> bid shifts down to 44c, ask shifts down to 52c (capped <= 14 qty!)
    s_skew = detect_pmus_kalshi_anchored_mm(
        [p_btc, k_btc],
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(230)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"BTC": 1.50},
        portfolio_delta_1pct={"BTC": 11.0},
    )
    px_skew = {o.side: o.limit_price for o in s_skew[0].orders}
    qty_skew = {o.side: int(o.quantity) for o in s_skew[0].orders}
    assert px_skew["buy_yes"] == Fraction(44, 100) and px_skew["sell_yes"] == Fraction(52, 100)
    assert qty_skew["buy_yes"] <= 14  # Wave 18 disciplined storm-safe tranche cap!

    # 2. New tier0_pmus_5m_exit_mm on held 5m PMUS long position + sub-second CFB cancel shield!
    p_sol_5m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpcsol-sol-updown-5m", event_id="pmus-sol-5m",
        asset="SOL", horizon_tag="5m", strike=63.50, expiry_ms=exp_5m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpcsol-sol-updown-5m", "pmus-sol-5m", bid=0.44, ask=0.62),
    )
    pdet_sol = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpcsol-sol-updown-5m", event_id="pmus-sol-5m",
        net_qty=Fraction(30), avg_entry_price=Fraction(46, 100), m2m_value_usd=Fraction(15), exchange_index=0,
    )
    s_5m_ex = detect_pmus_monotonicity_and_5m_mm(
        [p_sol_5m],
        free_cash={VenueKind.PMUS: Fraction(150)}, venue_equity={VenueKind.PMUS: Fraction(230)},
        positions={(VenueKind.PMUS, "cpcsol-sol-updown-5m"): Fraction(30)},
        event_exposures={}, live_spots={"SOL": 63.50}, live_vols={"SOL": 1.45},
        fresh_spot_mono={"SOL": 100.0}, now_ms=now_ms, now_mono=100.5,
        position_details={(VenueKind.PMUS, "cpcsol-sol-updown-5m"): pdet_sol},
    )
    assert len(s_5m_ex) == 1 and s_5m_ex[0].pillar == "tier0_pmus_5m_exit_mm"
    assert s_5m_ex[0].orders[0].side == "sell_yes" and s_5m_ex[0].orders[0].reduce_only is True
    assert s_5m_ex[0].orders[0].limit_price >= Fraction(52, 100)

    # Sub-second CFB cancel shield cancels resting 5m exit ask @ 0.55 if SOL rockets so p_mod > 0.54!
    stale_5m_ex = find_stale_resting_pmus_quotes(
        resting_quotes={
            "ex5m-1": {
                "instrument_id": "cpcsol-sol-updown-5m", "side": "sell_yes", "limit_price": 0.55,
                "tag": "tier0_pmus_5m_exit_mm", "created_mono": 98.0,
            }
        },
        contracts={(VenueKind.PMUS, "cpcsol-sol-updown-5m"): p_sol_5m},
        positions={(VenueKind.PMUS, "cpcsol-sol-updown-5m"): Fraction(30)},
        now_ms=now_ms, now_mono=100.0, live_spots={"SOL": 64.20}, live_vols={"SOL": 1.45},
    )
    assert any(oid == "ex5m-1" and "adverse_5m_ask" in rsn for oid, _, rsn in stale_5m_ex)

    # 3. Kalshi tier1_replication_range_mm pauses when Shard 2 cash < $18 (prevents unhedged Range expiry!)
    a1 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1509.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1509.99, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1509.99", "KXETHD", bid=0.59, ask=0.61, exchange_index=2),
    )
    a2 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-T1519.99", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1519.99, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-T1519.99", "KXETHD", bid=0.39, ask=0.41, exchange_index=2),
    )
    r_w = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH-B1515", event_id="KXETH",
        asset="ETH", horizon_tag="1h", strike=1510.0, cap_strike=1519.99, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="range",
        book=_snap(VenueKind.KALSHI, "KXETH-B1515", "KXETH", bid=0.10, ask=0.30, exchange_index=2),
    )
    low_cash_sigs = detect_kalshi_structural_arb(
        [a1, a2, r_w], kalshi_shard_cash={2: Fraction(10)}, venue_equity={VenueKind.KALSHI: Fraction(30)},
        positions={}, event_exposures={}, now_ms=now_ms,
    )
    assert not any(s.pillar == "tier1_replication_range_mm" for s in low_cash_sigs)


def test_wave18_cfb_5hz_lead_shield_macro_buffer_and_anti_regressions() -> None:
    """Verify Wave 18 Vector 3 + 4 Live Regression Purges:
    1. Universal 5Hz CFB spot lead shield cancels resting PMUS quote BEFORE Kalshi reprices!
    2. 8:30 AM EST macro shock buffer (13:28:30-13:32:30Z) widens PMUS MM cushion to >=+10c!
    3. Correlated-sweep shield caps concurrent entry quotes at <=2 per (asset, side) across 4 strikes!
    4. tier1_pmus_monotonicity NEVER mixes updown-1h with above-hr (purges 13:08Z BTC anti-arb bug)!
    5. Same-expiry 5m <-> 15m cross-horizon arb fires cleanly every 15 minutes!
    """
    from datetime import datetime, timezone
    from semarb.live.fast_sniper import (
        detect_pmus_kalshi_anchored_mm,
        detect_pmus_monotonicity_and_5m_mm,
        detect_same_expiry_15m_1h_arb,
        find_stale_resting_pmus_quotes,
        is_directional_regime_allowed,
        is_macro_shock_buffer_window,
    )

    # 0. Cold-start kaufman_eff=None blocked!
    assert is_directional_regime_allowed(vol=2.10, kaufman_eff=None, asset="BTC") is False

    # 1. Macro shock buffer window (13:30:00Z = 8:30 AM EST!)
    t_macro = int(datetime(2026, 12, 3, 13, 30, 0, tzinfo=timezone.utc).timestamp() * 1000)
    t_calm = int(datetime(2026, 12, 3, 13, 16, 0, tzinfo=timezone.utc).timestamp() * 1000)
    assert is_macro_shock_buffer_window(t_macro) is True
    assert is_macro_shock_buffer_window(t_calm) is False

    exp_ms = t_macro + 1_800_000
    p_btc = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52000", event_id="pmus-btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_000.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-52000", "pmus-btc-hr", bid=0.30, ask=0.70),
    )
    k_btc = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-T52000", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=52_000.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-T52000", "KXBTCD", bid=0.49, ask=0.51, exchange_index=2),
    )
    sigs_macro = detect_pmus_kalshi_anchored_mm(
        [p_btc, k_btc], free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=t_macro, live_vols={"BTC": 1.50},
    )
    assert len(sigs_macro) == 1
    m_px = {o.side: o.limit_price for o in sigs_macro[0].orders}
    assert m_px["buy_yes"] == Fraction(40, 100) and m_px["sell_yes"] == Fraction(60, 100)  # >= +10c panic catcher!

    # 2. Universal 5Hz CFB lead shield cancels resting sell_yes BEFORE Kalshi moves!
    cmap = {(VenueKind.PMUS, p_btc.instrument_id): p_btc, (VenueKind.KALSHI, k_btc.instrument_id): k_btc}
    stale_5hz = find_stale_resting_pmus_quotes(
        resting_quotes={
            "q-ask": {
                "instrument_id": p_btc.instrument_id, "side": "sell_yes", "limit_price": 0.56,
                "tag": "tier1_pmus_kalshi_mm", "k_anchor": k_btc.instrument_id,
                "spot_at_quote": 52_000.0, "created_mono": 99.0,
            }
        },
        contracts=cmap, positions={}, now_ms=t_calm, now_mono=100.0,
        live_spots={"BTC": 52_150.0}, live_vols={"BTC": 1.50},  # Spot ripped +$150 while Kalshi still sits at 0.50!
    )
    assert any(oid == "q-ask" and "cfb_5hz_lead_ask" in rsn for oid, _, rsn in stale_5hz)

    # 3. Max-2 per (asset, side) cap across 4 ETH strikes!
    eth_contracts: list[TrackedContract] = []
    for k_st in (1510.0, 1515.0, 1520.0, 1525.0):
        eth_contracts.append(TrackedContract(
            venue=VenueKind.PMUS, instrument_id=f"cpceth-{int(k_st)}", event_id="pmus-eth-hr",
            asset="ETH", horizon_tag="1h", strike=k_st, expiry_ms=t_calm + 1_800_000,
            fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
            book=_snap(VenueKind.PMUS, f"cpceth-{int(k_st)}", "pmus-eth-hr", bid=0.30, ask=0.70),
        ))
        eth_contracts.append(TrackedContract(
            venue=VenueKind.KALSHI, instrument_id=f"KXETHD-{int(k_st)}", event_id="KXETHD",
            asset="ETH", horizon_tag="1h", strike=k_st, expiry_ms=t_calm + 1_800_000,
            fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
            book=_snap(VenueKind.KALSHI, f"KXETHD-{int(k_st)}", "KXETHD", bid=0.49, ask=0.51, exchange_index=2),
        ))
    sigs_cap = detect_pmus_kalshi_anchored_mm(
        eth_contracts, free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=t_calm, live_vols={"ETH": 1.50},
    )
    buy_ct = sum(1 for s in sigs_cap for o in s.orders if o.side == "buy_yes")
    sell_ct = sum(1 for s in sigs_cap for o in s.orders if o.side == "sell_yes")
    assert buy_ct <= 2 and sell_ct <= 2

    # 4. tier1_pmus_monotonicity MUST NEVER pair updown-1h with above-hr!
    p_ud1h = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-1h-2026-12-03-1300z", event_id="btc-updown-1h",
        asset="BTC", horizon_tag="1h", strike=51_245.81, expiry_ms=t_calm + 1_800_000,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-1h-2026-12-03-1300z", "btc-updown-1h", bid=0.25, ask=0.28),
    )
    p_ab1h = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-2026-12-03-1400z-51300", event_id="btc-above-hr",
        asset="BTC", horizon_tag="1h", strike=51_300.0, expiry_ms=t_calm + 1_800_000,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-2026-12-03-1400z-51300", "btc-above-hr", bid=0.45, ask=0.50),
    )
    mono_bad = detect_pmus_monotonicity_and_5m_mm(
        [p_ud1h, p_ab1h], free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, live_spots={"BTC": 51_400.0}, live_vols={"BTC": 1.80},
        fresh_spot_mono={"BTC": 99.0}, now_ms=t_calm, now_mono=100.0,
    )
    assert not any(s.pillar == "tier1_pmus_monotonicity" for s in mono_bad)

    # 5. Cross-horizon 5m <-> 15m same-expiry arb!
    exp_qtr = t_calm + 240_000
    c5 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-5m-qtr", event_id="pmus-btc-5m",
        asset="BTC", horizon_tag="5m", strike=51_900.0, expiry_ms=exp_qtr,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-5m-qtr", "pmus-btc-5m", bid=0.45, ask=0.48),
    )
    c15 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-QTR", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=51_950.0, expiry_ms=exp_qtr,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-QTR", "KXBTC15M", bid=0.56, ask=0.58, exchange_index=2),
    )
    x515 = detect_same_expiry_15m_1h_arb(
        [c5, c15], free_cash={VenueKind.PMUS: Fraction(100), VenueKind.KALSHI: Fraction(50)},
        kalshi_shard_cash={2: Fraction(50)}, now_ms=t_calm,
    )
    assert len(x515) == 1 and x515[0].pillar == "tier1_same_expiry_15m_1h_arb"


def test_wave19_orphan_reconciler_and_queue_priority_shield() -> None:
    """Verify Wave 19 Vector-1:
    1. find_orphan_exchange_orders catches untracked exchange GTC orders on BOTH PMUS & Kalshi while preserving healthy tracked quotes!
    2. Prunes dead tracked quotes (>12s old & no longer open on exchange) while sparing newly placed quotes (<12s grace)!
    3. Queue-priority age ceiling keeps healthy 5Hz-shielded tier0_pmus_kalshi_exit_mm alive at 60s (vs old 40s nuke) while still cancelling at 125s!
    """
    from datetime import datetime, timezone
    from semarb.live.fast_sniper import (
        find_orphan_exchange_orders,
        find_stale_resting_pmus_quotes,
    )

    now_dt = datetime(2026, 12, 3, 13, 24, 0, tzinfo=timezone.utc)
    now_ms = int(now_dt.timestamp() * 1000)
    exp_ms = now_ms + 1_800_000

    p_btc = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-51800", event_id="pmus-btc-hr",
        asset="BTC", horizon_tag="1h", strike=51_800.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-51800", "pmus-btc-hr", bid=0.40, ask=0.60),
    )
    k_btc = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-T51800", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=51_800.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-T51800", "KXBTCD", bid=0.49, ask=0.51, exchange_index=2),
    )
    cmap = {(VenueKind.PMUS, p_btc.instrument_id): p_btc, (VenueKind.KALSHI, k_btc.instrument_id): k_btc}

    # 1. Orphan detection + dead-quote pruning + fresh-quote grace period
    pm_orph, k_orph, dead_pm, dead_k = find_orphan_exchange_orders(
        open_orders={
            VenueKind.PMUS: [
                {"id": "pm-tracked-live", "marketSlug": p_btc.instrument_id},
                {"id": "pm-orphan-1", "marketSlug": "cpceth-orphan"},
            ],
            VenueKind.KALSHI: [
                {"order_id": "k-tracked-live", "ticker": k_btc.instrument_id},
                {"order_id": "k-orphan-1", "ticker": k_btc.instrument_id},
            ],
        },
        tracked_pmus_quotes={
            "pm-tracked-live": {"created_mono": 50.0},
            "pm-dead-filled": {"created_mono": 70.0},   # 30s old, gone from exchange -> PRUNE!
            "pm-brand-new": {"created_mono": 96.0},     # 4s old -> SPARE (within 12s grace)!
        },
        tracked_kalshi_quotes={
            "k-tracked-live": {"created_mono": 50.0},
            "k-dead-filled": {"created_mono": 60.0},
        },
        contracts=cmap,
        now_mono=100.0,
    )
    assert pm_orph == [("pm-orphan-1", "cpceth-orphan")]
    assert k_orph == [("k-orphan-1", 2)]
    assert dead_pm == ["pm-dead-filled"]
    assert dead_k == ["k-dead-filled"]

    # 2. Healthy 5Hz-shielded tier0_pmus_kalshi_exit_mm survives 60s (keeps front-of-book queue priority!), cancels at 125s!
    stale_60 = find_stale_resting_pmus_quotes(
        resting_quotes={
            "ex-healthy": {
                "instrument_id": p_btc.instrument_id, "side": "sell_yes", "limit_price": 0.56,
                "tag": "tier0_pmus_kalshi_exit_mm", "k_anchor": k_btc.instrument_id,
                "spot_at_quote": 51_800.0, "created_mono": 40.0,
            },
            "ex-old": {
                "instrument_id": p_btc.instrument_id, "side": "sell_yes", "limit_price": 0.56,
                "tag": "tier0_pmus_kalshi_exit_mm", "k_anchor": k_btc.instrument_id,
                "spot_at_quote": 51_800.0, "created_mono": -25.0,
            },
        },
        contracts=cmap,
        positions={(VenueKind.PMUS, p_btc.instrument_id): Fraction(10)},
        now_ms=now_ms, now_mono=100.0, live_spots={"BTC": 51_800.0}, live_vols={"BTC": 1.50},
    )
    stale_ids = {oid for oid, _, _ in stale_60}
    assert "ex-healthy" not in stale_ids and "ex-old" in stale_ids


def test_wave20_pillar_scorecard_circuit_breaker_and_calm_cushion() -> None:
    """Verify Wave 20 Vector-1:
    1. PillarScorecard attributes position fills, scores +60s/+180s markouts, auto-pauses a bleeding pillar for 15m,
       and grants 1.30x sizing boost to a proven >= +2c positive-markout pillar!
    2. NEVER pauses Tier-0 risk-reduction pillars!
    3. Calm-vol (<1.35) shielded cushion tightens to 3c (vs 4c elevated / 5c storm) while respecting size_mult!
    """
    from semarb.live.fast_sniper import PillarScorecard, detect_pmus_kalshi_anchored_mm

    now_ms = 1_700_000_000_000
    exp_ms = now_ms + 1_800_000
    sc = PillarScorecard()

    # 1. Bleeding pillar (tier2_5hz_snipe): 5 buys @ 0.60 whose live mid drops to 0.54 (-6c/contract, -$3.00 total) -> AUTO-PAUSED!
    c_loss = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-loss", event_id="ev-l",
        asset="BTC", horizon_tag="15m", strike=52_000.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-loss", "ev-l", bid=0.53, ask=0.55),
    )
    for i in range(5):
        t0 = 100.0 + i * 2.0
        sc.record_submission(pillar="tier2_5hz_snipe", venue=VenueKind.PMUS, instrument_id="cpc-loss", side="buy_yes", limit_price=0.60, now_mono=t0)
        sc.on_position_delta(venue=VenueKind.PMUS, instrument_id="cpc-loss", prev_qty=float(i * 10), new_qty=float((i + 1) * 10), live_mid=0.60, now_mono=t0 + 1.0)
    sc.evaluate_markouts({(VenueKind.PMUS, "cpc-loss"): c_loss}, now_mono=200.0)
    assert sc.is_pillar_allowed("tier2_5hz_snipe", 205.0) is False
    assert sc.size_multiplier("tier2_5hz_snipe", 205.0) == 0.0
    assert sc.is_pillar_allowed("tier0_pmus_kalshi_exit_mm", 205.0) is True  # Tier-0 NEVER paused!

    # 2. Winning pillar (tier1_pmus_kalshi_mm): 5 buys @ 0.46 whose live mid rises to 0.51 (+5c/contract!) -> 1.30x boost!
    c_win = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-win", event_id="ev-w",
        asset="ETH", horizon_tag="15m", strike=1525.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-win", "ev-w", bid=0.50, ask=0.52),
    )
    for i in range(5):
        t0 = 100.0 + i * 2.0
        sc.record_submission(pillar="tier1_pmus_kalshi_mm", venue=VenueKind.PMUS, instrument_id="cpc-win", side="buy_yes", limit_price=0.46, now_mono=t0)
        sc.on_position_delta(venue=VenueKind.PMUS, instrument_id="cpc-win", prev_qty=float(i * 10), new_qty=float((i + 1) * 10), live_mid=0.46, now_mono=t0 + 1.0)
    sc.evaluate_markouts({(VenueKind.PMUS, "cpc-win"): c_win}, now_mono=200.0)
    assert sc.is_pillar_allowed("tier1_pmus_kalshi_mm", 205.0) is True
    assert sc.size_multiplier("tier1_pmus_kalshi_mm", 205.0) == 1.30
    snap = sc.snapshot(205.0)
    assert snap["tier2_5hz_snipe"]["paused_sec_left"] > 800
    assert snap["tier1_pmus_kalshi_mm"]["mean_markout_c"] >= 4.9

    # 3. Calm-vol (<1.35) 3c cushion + size_mult=0.0 cleanly pauses entry quoting!
    k_eth = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH15M-CALM", event_id="KXETH15M",
        asset="ETH", horizon_tag="15m", strike=1525.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETH15M-CALM", "KXETH15M", bid=0.49, ask=0.51, exchange_index=2),
    )
    p_eth = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-eth-calm", event_id="pmus-eth-15m",
        asset="ETH", horizon_tag="15m", strike=1525.0, expiry_ms=exp_ms,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-eth-calm", "pmus-eth-15m", bid=0.35, ask=0.65),
    )
    s_calm = detect_pmus_kalshi_anchored_mm(
        [p_eth, k_eth], free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"ETH": 1.05}, size_mult=1.30,
    )
    assert len(s_calm) == 1
    c_px = {o.side: o.limit_price for o in s_calm[0].orders}
    assert c_px["buy_yes"] == Fraction(47, 100) and c_px["sell_yes"] == Fraction(53, 100)
    s_paused = detect_pmus_kalshi_anchored_mm(
        [p_eth, k_eth], free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"ETH": 1.05}, size_mult=0.0,
    )
    assert s_paused == []


def test_wave21_twap_multistrike_turbo_deep_winner_recycle_and_scorecard_cushion() -> None:
    """Verify Wave 21 Vector-1:
    1. Multi-strike final-60s TWAP MATH-LOCK (>=98% locked, >=28s observed) lifts event cap to 75% & excludes updown-1h!
    2. Deep-winner 0%-fee cash-recycle exit MM fires on 95-98c ITM longs & 2-5c OTM shorts (previously blocked by 0.08..0.92 gate!).
    3. Closed-loop PillarScorecard feedback automatically widens cushion +1c when size_mult < 1.0!
    """
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import detect_pmus_kalshi_anchored_mm, evaluate_fast_signals

    now_ms = 1_700_000_000_000
    exp_twap = now_ms + 25_000  # 25s left -> 35s observed inside final 60s!
    exp_1h = now_ms + 900_000

    # 1. Final-60s TWAP MATH-LOCK fires even when event already has 45% exposure (up to 75% cap), & skips updown-1h!
    twap_buf = deque((exp_twap - 60_000 + i * 1000, 51_900.0) for i in range(36))
    c_ab = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-51500", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=51_500.0, expiry_ms=exp_twap,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-51500", "btc-hr", bid=0.92, ask=0.95),
    )
    c_ud = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-1h-1300z", event_id="btc-ud",
        asset="BTC", horizon_tag="1h", strike=51_500.0, expiry_ms=exp_twap,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-1h-1300z", "btc-ud", bid=0.92, ask=0.95),
    )
    tw_sigs = evaluate_fast_signals(
        contracts=[c_ab, c_ud],
        live_spots={"BTC": 51_900.0}, live_vols={"BTC": 1.20}, fresh_spot_mono={"BTC": 100.0},
        twap_1s_buffers={"BTC": twap_buf},
        free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={},
        event_exposures={(VenueKind.PMUS, "btc-hr"): Fraction(90)},  # 45% event exposure!
        now_ms=now_ms, now_mono=100.0,
    )
    tw_ids = [s.instrument_id for s in tw_sigs if s.pillar == "tier1_twap_60s"]
    assert "cpc-btc-above-hr-51500" in tw_ids
    assert "cpc-btc-updown-1h-1300z" not in tw_ids

    # 2. Deep-winner 0%-fee cash-recycle exit MM on p_k_mid = 0.96 long (cost 0.55) -> offers 96-98c!
    p_win = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1515", event_id="eth-hr",
        asset="ETH", horizon_tag="1h", strike=1515.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1515", "eth-hr", bid=0.94, ask=0.99),
    )
    k_win = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-1515", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1515.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-1515", "KXETHD", bid=0.95, ask=0.97, exchange_index=2),
    )
    pdet = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpceth-1515", event_id="eth-hr",
        net_qty=Fraction(20), avg_entry_price=Fraction(55, 100), m2m_value_usd=Fraction(19), exchange_index=0,
    )
    ex_deep = detect_pmus_kalshi_anchored_mm(
        [p_win, k_win],
        free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={(VenueKind.PMUS, "cpceth-1515"): Fraction(20)},
        position_details={(VenueKind.PMUS, "cpceth-1515"): pdet},
        event_exposures={}, now_ms=now_ms,
    )
    assert len(ex_deep) == 1 and ex_deep[0].pillar == "tier0_pmus_kalshi_exit_mm"
    assert Fraction(95, 100) <= ex_deep[0].orders[0].limit_price <= Fraction(98, 100)

    # 3. Closed-loop PillarScorecard feedback: size_mult=0.70 widens calm-vol cushion from 3c -> 4c (46c / 54c)!
    p_fb = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1525", event_id="eth-hr",
        asset="ETH", horizon_tag="1h", strike=1525.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1525", "eth-hr", bid=0.35, ask=0.65),
    )
    k_fb = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-1525", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1525.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-1525", "KXETHD", bid=0.49, ask=0.51, exchange_index=2),
    )
    s_fb = detect_pmus_kalshi_anchored_mm(
        [p_fb, k_fb],
        free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"ETH": 1.05}, size_mult=0.70,
    )
    fb_px = {o.side: o.limit_price for o in s_fb[0].orders}
    assert fb_px["buy_yes"] == Fraction(46, 100) and fb_px["sell_yes"] == Fraction(54, 100)


def test_wave22_breakout_pause_correlated_sum_delta_and_horizon_shield() -> None:
    """Verify Wave 22 Vector 1 + Vector 2 Combined:
    1. 5Hz Velocity Breakout Circuit-Breaker pauses sell_yes across ALL correlated cryptos when BTC jumps >= +35bp in 90s!
    2. Correlated cross-asset sum-delta cap blocks sell_yes on ETH even when ETH delta is -$4 if BTC+ETH+SOL sum <= -$12/1%!
    3. Horizon-isolated 1h delta fires hedge when -40 SOL 1h is masked by an expiring +35 SOL 15m long!
    4. Fast 4-markout PillarScorecard circuit-breaker trips on severe -12c/contract adverse selection!
    """
    from semarb.live.fast_sniper import (
        PillarScorecard,
        compute_breakout_pause_sides,
        detect_pmus_kalshi_anchored_mm,
        evaluate_portfolio_delta_hedges,
    )

    now_ms = 1_700_000_000_000
    exp_1h = now_ms + 1_800_000
    exp_15m = now_ms + 180_000

    # 1. BTC jumps +50bp in 60s -> pauses sell_yes across BTC, ETH, SOL, XRP, DOGE!
    btc_rip = deque([(now_ms - 60_000, 52_000.0), (now_ms - 1_000, 52_260.0)])
    p_brk = compute_breakout_pause_sides({"BTC": btc_rip}, now_ms)
    assert "sell_yes" in p_brk.get("BTC", set()) and "sell_yes" in p_brk.get("ETH", set()) and "sell_yes" in p_brk.get("SOL", set())
    assert "buy_yes" not in p_brk.get("ETH", set())

    # 2. Correlated sum-delta (-$16 total across BTC -$7, ETH -$4, SOL -$5) blocks sell_yes on ETH!
    p_eth = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-1550", event_id="eth-hr",
        asset="ETH", horizon_tag="1h", strike=1550.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-1550", "eth-hr", bid=0.35, ask=0.65),
    )
    k_eth = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETHD-1550", event_id="KXETHD",
        asset="ETH", horizon_tag="1h", strike=1550.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETHD-1550", "KXETHD", bid=0.49, ask=0.51, exchange_index=2),
    )
    s_sum = detect_pmus_kalshi_anchored_mm(
        [p_eth, k_eth], free_cash={VenueKind.PMUS: Fraction(100)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"ETH": 1.40},
        portfolio_delta_1pct={"BTC": -7.0, "ETH": -4.0, "SOL": -5.0},
    )
    assert len(s_sum) == 1 and all(o.side == "buy_yes" for o in s_sum[0].orders)

    # 3. Horizon-isolated 1h delta: -40 SOL 1h masked by +15 SOL 15m -> still triggers buy_yes hedge!
    sol_1h = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpcsol-65-1h", event_id="sol-hr",
        asset="SOL", horizon_tag="1h", strike=65.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpcsol-65-1h", "sol-hr", bid=0.48, ask=0.52),
    )
    sol_15m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpcsol-65-15m", event_id="sol-15m",
        asset="SOL", horizon_tag="15m", strike=65.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpcsol-65-15m", "sol-15m", bid=0.48, ask=0.52),
    )
    deltas_h, dh_sigs = evaluate_portfolio_delta_hedges(
        contracts=[sol_1h, sol_15m],
        positions={(VenueKind.PMUS, "cpcsol-65-1h"): Fraction(-60), (VenueKind.PMUS, "cpcsol-65-15m"): Fraction(20)},
        locked_above_qty={}, locked_range_qty={},
        live_spots={"SOL": 65.0}, live_vols={"SOL": 1.50},
        kalshi_shard_cash={}, free_cash={VenueKind.PMUS: Fraction(100)}, now_ms=now_ms,
    )
    assert "CRYPTO_SUM" in deltas_h
    assert len(dh_sigs) == 1 and dh_sigs[0].orders[0].side == "buy_yes"

    # 4. Fast 4-markout PillarScorecard circuit-breaker trips on severe -12c adverse selection!
    sc4 = PillarScorecard()
    c_bad = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-bad4", event_id="ev-b4",
        asset="BTC", horizon_tag="1h", strike=52_500.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-bad4", "ev-b4", bid=0.61, ask=0.63),
    )
    for i in range(4):
        sc4.record_submission(pillar="tier1_ladder_interp_mm", venue=VenueKind.PMUS, instrument_id="cpc-bad4", side="sell_yes", limit_price=0.50, now_mono=100.0 + i)
        sc4.on_position_delta(venue=VenueKind.PMUS, instrument_id="cpc-bad4", prev_qty=float(-i * 10), new_qty=float(-(i + 1) * 10), live_mid=0.50, now_mono=100.5 + i)
    sc4.evaluate_markouts({(VenueKind.PMUS, "cpc-bad4"): c_bad}, now_mono=180.0)
    assert sc4.is_pillar_allowed("tier1_ladder_interp_mm", 185.0) is False


def test_wave23_pmus_kalshi_dislocation_snipe() -> None:
    """Verify Wave 23 Vector-1+2 Unified:
    1. Fires PMUS IOC BUY YES when PMUS ask (0.40) sits >= +5.5c net-of-fee below crisp 1c-wide Kalshi mid (0.50)!
    2. Respects breakout_paused_sides: blocks counter-trend SELL YES dislocation during UP breakout while STILL sniping lagging BUY YES!
    3. Blocks wide Kalshi anchors (>2c spread), >18c glitch asks, and Scorecard size_mult=0.0!
    """
    from semarb.live.fast_sniper import detect_pmus_kalshi_dislocation_snipe

    now_ms = 1_700_000_000_000
    exp_1h = now_ms + 1_800_000

    # Crisp 1c-wide Kalshi mid = 0.505 vs lagging PMUS ask = 0.40 (fee-adj ~0.423 -> +8.2c net edge!)
    k_sol = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXSOLD-T65.5", event_id="KXSOLD",
        asset="SOL", horizon_tag="1h", strike=65.5, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXSOLD-T65.5", "KXSOLD", bid=0.50, ask=0.51, exchange_index=2),
    )
    p_sol_cheap = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpcsol-sol-above-hr-65p5", event_id="pmus-sol-hr",
        asset="SOL", horizon_tag="1h", strike=65.5, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpcsol-sol-above-hr-65p5", "pmus-sol-hr", bid=0.35, ask=0.40),
    )
    sigs = detect_pmus_kalshi_dislocation_snipe(
        [p_sol_cheap, k_sol],
        free_cash={VenueKind.PMUS: Fraction(170)}, venue_equity={VenueKind.PMUS: Fraction(172)},
        positions={}, event_exposures={}, now_ms=now_ms,
        breakout_paused_sides={"SOL": {"sell_yes"}},  # UP breakout pauses sell_yes, ALLOWS riding lagging buy_yes!
    )
    assert len(sigs) == 1 and sigs[0].pillar == "tier1_pmus_kalshi_dislocation_snipe"
    assert sigs[0].orders[0].side == "buy_yes" and sigs[0].orders[0].time_in_force == "ioc"
    assert sigs[0].orders[0].limit_price == Fraction(40, 100)

    # Wide Kalshi anchor (4c spread) -> NO snipe!
    k_wide = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXSOLD-T65.5", event_id="KXSOLD",
        asset="SOL", horizon_tag="1h", strike=65.5, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXSOLD-T65.5", "KXSOLD", bid=0.48, ask=0.52, exchange_index=2),
    )
    assert detect_pmus_kalshi_dislocation_snipe(
        [p_sol_cheap, k_wide],
        free_cash={VenueKind.PMUS: Fraction(170)}, venue_equity={VenueKind.PMUS: Fraction(172)},
        positions={}, event_exposures={}, now_ms=now_ms,
    ) == []

    # Correlated CRYPTO_SUM >= +$12/1% blocks buy_yes dislocation!
    assert detect_pmus_kalshi_dislocation_snipe(
        [p_sol_cheap, k_sol],
        free_cash={VenueKind.PMUS: Fraction(170)}, venue_equity={VenueKind.PMUS: Fraction(172)},
        positions={}, event_exposures={}, now_ms=now_ms,
        portfolio_delta_1pct={"BTC": 8.0, "ETH": 6.0},
    ) == []


def test_wave24_dual_anchor_consensus_eliminates_lagging_kalshi() -> None:
    """Verify Wave 24 Dual-Anchor Consensus (Kalshi Mid + 5Hz CFB Fair!):
    When Kalshi's book lags at 0.50 while live 5Hz CFB spot already surged (p_cfb ~ 0.65),
    detect_pmus_kalshi_anchored_mm anchors sell_yes to max(k_mid, p_cfb) >= 0.65 (NEVER selling cheap at 0.54!)
    while keeping buy_yes conservative at min(k_mid, p_cfb) = 0.50!
    """
    from semarb.live.fast_sniper import detect_pmus_kalshi_anchored_mm

    now_ms = 1_700_000_000_000
    exp_15m = now_ms + 600_000  # 10 min left

    # Strike = 53,000; Kalshi still lags at 0.49/0.51 (mid=0.50), while live 5Hz BTC spot ALREADY jumped to 53,350 (p_cfb >> 0.65!)
    p_btc = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-15m-dual", event_id="pmus-btc-15m",
        asset="BTC", horizon_tag="15m", strike=53_000.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-15m-dual", "pmus-btc-15m", bid=0.35, ask=0.85),
    )
    k_btc_lag = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-LAG", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=53_000.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-LAG", "KXBTC15M", bid=0.49, ask=0.51, exchange_index=2),
    )
    sigs = detect_pmus_kalshi_anchored_mm(
        [p_btc, k_btc_lag],
        free_cash={VenueKind.PMUS: Fraction(140)}, venue_equity={VenueKind.PMUS: Fraction(170)},
        positions={}, event_exposures={}, now_ms=now_ms,
        live_vols={"BTC": 1.40}, live_spots={"BTC": 53_120.0},
    )
    assert len(sigs) == 1
    px = {o.side: o.limit_price for o in sigs[0].orders}
    # Bid stays anchored to min(50c, p_cfb) - 4c = 46c; Ask jumps to max(50c, p_cfb) + 4c >= 65c (NEVER sells cheap at 54c!)
    assert px["buy_yes"] == Fraction(46, 100)
    assert px["sell_yes"] >= Fraction(65, 100)
    # Huge spot rip (53,350 -> p_cfb ~ 0.91 > PMUS ask 0.85) -> completely suppresses sell_yes (NEVER sells below 5Hz fair!)
    sigs_rip = detect_pmus_kalshi_anchored_mm(
        [p_btc, k_btc_lag],
        free_cash={VenueKind.PMUS: Fraction(140)}, venue_equity={VenueKind.PMUS: Fraction(170)},
        positions={}, event_exposures={}, now_ms=now_ms,
        live_vols={"BTC": 1.40}, live_spots={"BTC": 53_350.0},
    )
    assert len(sigs_rip) == 1 and all(o.side == "buy_yes" for o in sigs_rip[0].orders)


def test_wave25_dual_anchor_exits_l2_open_panic_wall_and_twap_notional_cap() -> None:
    """Verify Wave 25 Unified Alpha + Regression Purges + Kalshi Micro-Bankroll Unlock:
    1. Dual-Anchor Consensus protects tier0_pmus_kalshi_exit_mm + Final-5m take-profit decay (+1c lock inside 300s).
    2. Separate tier1_pmus_kalshi_mm_l2 ±11c panic-catcher wall on >=18c wide spreads (preserves L1 invariant!).
    3. Dual-Anchor Consensus on tier1_ladder_interp_mm + excludes single-timestamp BRTI `-updown-1h-`!
    4. Universal 5Hz CFB lead-cancel shield now fires on BOTH tier1_ladder_interp_mm & tier0_portfolio_delta_hedge!
    5. Portfolio delta-hedge excludes 5m pin-gamma positions & refuses to open brand-new `-updown-1h-` hedges!
    6. PillarScorecard discards >360s sleep-gap pending markouts without falsely pausing healthy pillars!
    7. Kalshi $5.38 micro-bankroll unlock passes LiveRiskController (<=3% total equity) & detect_cross_venue_exact_arb!
    """
    from datetime import datetime, timezone
    from semarb.live.executors import LiveOrderRequest, LiveRiskController, PositionDetail
    from semarb.live.fast_sniper import (
        PillarScorecard,
        detect_cross_venue_exact_arb,
        detect_ladder_interpolation_mm,
        detect_pmus_kalshi_anchored_mm,
        evaluate_portfolio_delta_hedges,
        find_stale_resting_pmus_quotes,
        is_equity_open_panic_window,
    )

    t_open = int(datetime(2026, 12, 3, 14, 34, 0, tzinfo=timezone.utc).timestamp() * 1000)
    assert is_equity_open_panic_window(t_open) is True
    exp_1h = t_open + 1_500_000
    exp_4m = t_open + 240_000

    # 1. 9:30 AM EST open L1 + separate L2 deep ±11c panic-catcher wall on wide 25/75 PMUS book!
    p_wide = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52800", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_800.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-52800", "btc-hr", bid=0.25, ask=0.75),
    )
    k_atm = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-T52800", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=52_800.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-T52800", "KXBTCD", bid=0.49, ask=0.51, exchange_index=2),
    )
    sigs_l2 = detect_pmus_kalshi_anchored_mm(
        [p_wide, k_atm], free_cash={VenueKind.PMUS: Fraction(140)}, venue_equity={VenueKind.PMUS: Fraction(170)},
        positions={}, event_exposures={}, now_ms=t_open, live_vols={"BTC": 1.50}, live_spots={"BTC": 52_800.0},
    )
    s_l1 = [s for s in sigs_l2 if s.pillar == "tier1_pmus_kalshi_mm"]
    s_l2 = [s for s in sigs_l2 if s.pillar == "tier1_pmus_kalshi_mm_l2"]
    assert len(s_l1) == 1 and len(s_l2) == 1
    l2_px = {o.side: o.limit_price for o in s_l2[0].orders}
    assert l2_px["buy_yes"] <= Fraction(40, 100) and l2_px["sell_yes"] >= Fraction(60, 100)

    # 2. Final-5m take-profit decay: long cost=0.50, k_mid=0.51 -> offers 0.53 (vs +5c outside)
    p_4m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-4m", event_id="btc-15m",
        asset="BTC", horizon_tag="15m", strike=52_800.0, expiry_ms=exp_4m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-4m", "btc-15m", bid=0.45, ask=0.58),
    )
    k_4m = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-4M", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=52_800.0, expiry_ms=exp_4m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-4M", "KXBTC15M", bid=0.50, ask=0.52, exchange_index=2),
    )
    pdet_4m = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-4m", event_id="btc-15m",
        net_qty=Fraction(10), avg_entry_price=Fraction(50, 100), m2m_value_usd=Fraction(5), exchange_index=0,
    )
    ex_4m = detect_pmus_kalshi_anchored_mm(
        [p_4m, k_4m], free_cash={VenueKind.PMUS: Fraction(140)}, venue_equity={VenueKind.PMUS: Fraction(170)},
        positions={(VenueKind.PMUS, "cpc-btc-4m"): Fraction(10)},
        position_details={(VenueKind.PMUS, "cpc-btc-4m"): pdet_4m},
        event_exposures={}, now_ms=t_open, live_vols={"BTC": 1.40}, live_spots={"BTC": 52_800.0},
    )
    assert len(ex_4m) == 1 and ex_4m[0].orders[0].limit_price == Fraction(53, 100)

    # 3. Dual-Anchor on tier1_ladder_interp_mm + EXCLUDES single-timestamp BRTI `-updown-1h-`!
    p_lo = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-52700", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_700.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-52700", "btc-hr", bid=0.59, ask=0.61),
    )
    p_m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-52800", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_800.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-52800", "btc-hr", bid=0.35, ask=0.80),
    )
    p_updown = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-1h-1500z", event_id="btc-ud",
        asset="BTC", horizon_tag="1h", strike=52_820.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-1h-1500z", "btc-ud", bid=0.30, ask=0.80),
    )
    p_hi = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-52900", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_900.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-52900", "btc-hr", bid=0.39, ask=0.41),
    )
    si = detect_ladder_interpolation_mm(
        [p_lo, p_m, p_updown, p_hi], free_cash={VenueKind.PMUS: Fraction(140)}, kalshi_shard_cash={},
        venue_equity={VenueKind.PMUS: Fraction(170)}, positions={}, event_exposures={},
        live_vols={"BTC": 1.40}, live_spots={"BTC": 53_000.0}, now_ms=t_open,
    )
    assert len(si) == 1 and si[0].orders[0].instrument_id == "cpc-btc-52800"
    ipx = {o.side: o.limit_price for o in si[0].orders}
    assert ipx["sell_yes"] >= Fraction(62, 100)

    # 4. Universal 5Hz CFB lead-cancel shield now fires on BOTH tier1_ladder_interp_mm & tier0_portfolio_delta_hedge!
    stale_5hz = find_stale_resting_pmus_quotes(
        resting_quotes={
            "interp-ask": {"instrument_id": "cpc-btc-52800", "side": "sell_yes", "limit_price": 0.56, "tag": "tier1_ladder_interp_mm", "lo_id": "cpc-btc-52700", "hi_id": "cpc-btc-52900", "w_hi": 0.5, "spot_at_quote": 52_800.0, "created_mono": 95.0},
            "dh-bid": {"instrument_id": "cpc-btc-52800", "side": "buy_yes", "limit_price": 0.48, "tag": "tier0_portfolio_delta_hedge", "spot_at_quote": 52_800.0, "created_mono": 95.0},
        },
        contracts={(VenueKind.PMUS, "cpc-btc-52800"): p_m, (VenueKind.PMUS, "cpc-btc-52700"): p_lo, (VenueKind.PMUS, "cpc-btc-52900"): p_hi},
        positions={}, now_ms=t_open, now_mono=100.0,
        live_spots={"BTC": 53_050.0}, live_vols={"BTC": 1.40},
    )
    assert any(oid == "interp-ask" and "cfb_5hz_lead_ask" in rsn for oid, _, rsn in stale_5hz)

    # 5. Portfolio delta-hedge EXCLUDES 5m pin-gamma positions & refuses to open new `-updown-1h-` hedges!
    p_5m_short = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-5m-1710z", event_id="btc-5m",
        asset="BTC", horizon_tag="5m", strike=52_800.0, expiry_ms=t_open + 100_000,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-5m-1710z", "btc-5m", bid=0.85, ask=0.87),
    )
    d5, s5 = evaluate_portfolio_delta_hedges(
        contracts=[p_5m_short, p_updown],
        positions={(VenueKind.PMUS, "cpc-btc-updown-5m-1710z"): Fraction(-50)},
        locked_above_qty={}, locked_range_qty={}, live_spots={"BTC": 52_800.0}, live_vols={"BTC": 1.50},
        kalshi_shard_cash={}, free_cash={VenueKind.PMUS: Fraction(190)}, now_ms=t_open,
    )
    assert s5 == [] and "BTC" not in d5

    # 6. PillarScorecard sleep-gap protection: 3-hour-old fill discarded without false circuit-breaker trip!
    sc_slp = PillarScorecard()
    for i in range(5):
        sc_slp.record_submission(pillar="tier1_pmus_kalshi_mm", venue=VenueKind.PMUS, instrument_id="cpc-btc-52800", side="sell_yes", limit_price=0.50, now_mono=100.0 + i)
        sc_slp.on_position_delta(venue=VenueKind.PMUS, instrument_id="cpc-btc-52800", prev_qty=float(-i * 10), new_qty=float(-(i + 1) * 10), live_mid=0.50, now_mono=100.5 + i)
    sc_slp.evaluate_markouts({(VenueKind.PMUS, "cpc-btc-52800"): p_m}, now_mono=10_000.0)
    assert sc_slp.is_pillar_allowed("tier1_pmus_kalshi_mm", 10_005.0) is True

    # 7. Kalshi $5.38 micro-bankroll unlock inside $237 multi-venue portfolio!
    rc = LiveRiskController(
        {VenueKind.PMUS: Fraction("211.89"), VenueKind.KALSHI: Fraction("5.38"), VenueKind.PERP: Fraction("20.16")},
        max_single_trade_fraction=Fraction(24, 100),
    )
    ok_k, err_k = rc.check_pre_trade(
        LiveOrderRequest(venue=VenueKind.KALSHI, instrument_id="KXBTCD-T52800", side="buy_yes", quantity=Fraction(4), limit_price=Fraction(50, 100), time_in_force="ioc"),
        estimated_notional_usd=Fraction(2),
    )
    assert ok_k is True and err_k is None
    p_xarb = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-xarb", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_800.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-xarb", "btc-hr", bid=0.58, ask=0.60),
    )
    k_xarb = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-XARB", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=52_800.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-XARB", "KXBTCD", bid=0.34, ask=0.36, exchange_index=2),
    )
    x_micro = detect_cross_venue_exact_arb(
        [p_xarb, k_xarb],
        free_cash={VenueKind.PMUS: Fraction(196), VenueKind.KALSHI: Fraction("3.07")},
        now_ms=t_open,
    )
    assert len(x_micro) == 1 and x_micro[0].pillar == "tier1_xvenue_arb"


def test_wave26_multi_horizon_drift_breaker_low_vol_shield_and_wing_purge() -> None:
    """Verify Wave 26 Vector 1 + Regression Purges:
    1. Multi-horizon 5-minute smooth-drift breaker pauses counter-trend MM on steady -50bp/4m drift even when 90s move < 35bp!
    2. Ultra-low/normal vol (<1.00, 2x higher Black-Scholes binary delta!) widens PMUS MM cushion to 5c & trims max qty to 8!
    3. Crypto tier2_spring_coil_wing is BLOCKED in low/normal vol (<1.60) even if noisy IBIT OPRA stress spikes to 2.18!
    4. Cross-venue exact arb ALWAYS puts Kalshi as Leg 1 (synchronous exact fill_count -> zero unhedged PMUS skew!) and requires >= +2.2c net edge!
    """
    from semarb.live.fast_sniper import (
        compute_breakout_pause_sides,
        detect_cross_venue_exact_arb,
        detect_pmus_kalshi_anchored_mm,
        evaluate_fast_signals,
    )

    now_ms = 1_700_000_000_000
    exp_1h = now_ms + 1_800_000

    # 1. Smooth -55bp drift over 4 minutes (-13bp/min -> 90s move is only -20bp < 35bp!) STILL trips 5m drift breaker!
    drift_buf = deque((now_ms - (240 - i) * 1000, 54_000.0 * (1.0 - 0.0055 * (i / 240.0))) for i in range(241))
    paused = compute_breakout_pause_sides({"BTC": drift_buf}, now_ms)
    assert "buy_yes" in paused.get("BTC", set()) and "buy_yes" in paused.get("SOL", set())
    assert "sell_yes" not in paused.get("BTC", set())

    # 2. Low/normal vol (0.85 < 1.00) widens PMUS MM cushion to 5c (45/55) & caps qty <= 8!
    p_lv = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-lowvol", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=53_400.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-lowvol", "btc-hr", bid=0.35, ask=0.65),
    )
    k_lv = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-LOWVOL", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=53_400.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-LOWVOL", "KXBTCD", bid=0.49, ask=0.51, exchange_index=2),
    )
    s_lv = detect_pmus_kalshi_anchored_mm(
        [p_lv, k_lv], free_cash={VenueKind.PMUS: Fraction(150)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"BTC": 0.85}, live_spots={"BTC": 53_400.0},
    )
    assert len(s_lv) == 1
    lv_px = {o.side: o.limit_price for o in s_lv[0].orders}
    assert lv_px["buy_yes"] == Fraction(45, 100) and lv_px["sell_yes"] == Fraction(55, 100)
    assert all(o.quantity <= Fraction(8) for o in s_lv[0].orders)

    # 3. Noisy IBIT OPRA spike (2.18) in dead 0.85 vol MUST NOT buy crypto spring-coil lottery tickets!
    p_wing = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpcsol-sol-above-hr-69", event_id="sol-hr",
        asset="SOL", horizon_tag="1h", strike=69.5, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpcsol-sol-above-hr-69", "sol-hr", bid=0.06, ask=0.10),
    )
    sigs_w = evaluate_fast_signals(
        contracts=[p_wing], live_spots={"SOL": 68.0}, live_vols={"SOL": 0.85},
        fresh_spot_mono={"SOL": 100.0}, twap_1s_buffers={},
        free_cash={VenueKind.PMUS: Fraction(150)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={}, event_exposures={},
        now_ms=now_ms, now_mono=100.0, opra_stress=2.18, opra_stress_crypto=2.18,
    )
    assert not any(s.pillar == "tier2_spring_coil_wing" for s in sigs_w)

    # 4. Cross-venue exact arb ALWAYS executes Kalshi FIRST even when PMUS book is thinner, & skips 1.5c micro-edge!
    p_thin = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-eth-thin", event_id="eth-15m",
        asset="ETH", horizon_tag="15m", strike=1600.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-eth-thin", "eth-15m", bid=0.60, ask=0.62, bid_qty=5.0, ask_qty=5.0),
    )
    k_thick = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH15M-THICK", event_id="KXETH15M",
        asset="ETH", horizon_tag="15m", strike=1600.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETH15M-THICK", "KXETH15M", bid=0.49, ask=0.51, bid_qty=50.0, ask_qty=50.0, exchange_index=2),
    )
    xs = detect_cross_venue_exact_arb(
        [p_thin, k_thick], free_cash={VenueKind.PMUS: Fraction(150), VenueKind.KALSHI: Fraction(20)}, now_ms=now_ms,
    )
    assert len(xs) == 1 and xs[0].orders[0].venue is VenueKind.KALSHI and xs[0].orders[1].venue is VenueKind.PMUS


def test_wave27_same_expiry_convergence_mm_presettlement_recycle_and_twap_priority() -> None:
    """Verify Wave 27 Vector 1+2 Unified (`17:45Z -> 18:00Z` Convergence & Pre-Settlement Cash Recycler):
    1. 0%-fee detect_same_expiry_convergence_mm quotes PMUS 5m/15m contracts off crisp Kalshi 1h ladder brackets
       (Dual-Anchored with 5Hz CFB spot, excluding -updown-1h-!) AND cancels <150ms on Kalshi 1h bracket or 5Hz move!
    2. Pre-settlement <=600s cash-recycle unlocks 88-92c winners early into liquid cash ahead of :59:25Z TWAP sweep!
    """
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        detect_pmus_kalshi_anchored_mm,
        detect_same_expiry_convergence_mm,
        find_stale_resting_pmus_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_00 = now_ms + 480_000  # 8 min before :00 hourly settlement!

    # Crisp 2c-wide Kalshi 1h ladder bracketing PMUS 5m strike=53,050 (mid interp = 0.50!)
    k_lo = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-53000", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=53_000.0, expiry_ms=exp_00,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-53000", "KXBTCD", bid=0.59, ask=0.61, exchange_index=2),
    )
    k_hi = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-53100", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=53_100.0, expiry_ms=exp_00,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-53100", "KXBTCD", bid=0.39, ask=0.41, exchange_index=2),
    )
    p_5m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-5m-1755z", event_id="btc-5m",
        asset="BTC", horizon_tag="5m", strike=53_050.0, expiry_ms=exp_00,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-5m-1755z", "btc-5m", bid=0.35, ask=0.65),
    )
    conv = detect_same_expiry_convergence_mm(
        [k_lo, k_hi, p_5m],
        free_cash={VenueKind.PMUS: Fraction(160)}, venue_equity={VenueKind.PMUS: Fraction(210)},
        positions={}, event_exposures={}, live_vols={"BTC": 1.20}, live_spots={"BTC": 53_050.0}, now_ms=now_ms,
    )
    assert len(conv) == 1 and conv[0].pillar == "tier1_same_expiry_convergence_mm"
    cpx = {o.side: o.limit_price for o in conv[0].orders}
    assert cpx["buy_yes"] == Fraction(46, 100) and cpx["sell_yes"] == Fraction(54, 100)
    assert conv[0].metadata["lo_venue"] == "kalshi" and conv[0].metadata["hi_venue"] == "kalshi"

    # Sub-second Kalshi-bracket cancel shield cancels resting PMUS 5m bid when Kalshi 1h ladder drops!
    k_lo_dn = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-53000", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=53_000.0, expiry_ms=exp_00,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-53000", "KXBTCD", bid=0.52, ask=0.54, exchange_index=2),
    )
    k_hi_dn = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-53100", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=53_100.0, expiry_ms=exp_00,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-53100", "KXBTCD", bid=0.36, ask=0.38, exchange_index=2),
    )
    stale_c = find_stale_resting_pmus_quotes(
        resting_quotes={
            "conv-bid": {
                "instrument_id": "cpc-btc-updown-5m-1755z", "side": "buy_yes", "limit_price": 0.46,
                "tag": "tier1_same_expiry_convergence_mm", "lo_id": "KXBTCD-53000", "hi_id": "KXBTCD-53100",
                "lo_venue": "kalshi", "hi_venue": "kalshi", "w_hi": 0.5, "spot_at_quote": 53_050.0, "created_mono": 95.0,
            }
        },
        contracts={
            (VenueKind.PMUS, "cpc-btc-updown-5m-1755z"): p_5m,
            (VenueKind.KALSHI, "KXBTCD-53000"): k_lo_dn,
            (VenueKind.KALSHI, "KXBTCD-53100"): k_hi_dn,
        },
        positions={}, now_ms=now_ms, now_mono=100.0, live_spots={"BTC": 53_050.0}, live_vols={"BTC": 1.20},
    )
    assert any(oid == "conv-bid" and "adverse_interp_bid" in rsn for oid, _, rsn in stale_c)

    # 2. Pre-settlement <=600s cash-recycle unlocks 90c ITM winner early (entry 60c -> offers 90-92c vs waiting for 93c!)
    p_8m = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-52800", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_800.0, expiry_ms=exp_00,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-52800", "btc-hr", bid=0.87, ask=0.95),
    )
    k_8m = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-52800", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=52_800.0, expiry_ms=exp_00,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-52800", "KXBTCD", bid=0.89, ask=0.91, exchange_index=2),
    )
    pdet_8m = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-52800", event_id="btc-hr",
        net_qty=Fraction(10), avg_entry_price=Fraction(60, 100), m2m_value_usd=Fraction(9), exchange_index=0,
    )
    ex_8m = detect_pmus_kalshi_anchored_mm(
        [p_8m, k_8m], free_cash={VenueKind.PMUS: Fraction(160)}, venue_equity={VenueKind.PMUS: Fraction(210)},
        positions={(VenueKind.PMUS, "cpc-btc-above-52800"): Fraction(10)},
        position_details={(VenueKind.PMUS, "cpc-btc-above-52800"): pdet_8m},
        event_exposures={}, now_ms=now_ms, live_vols={"BTC": 1.00}, live_spots={"BTC": 53_050.0},
    )
    assert len(ex_8m) == 1 and Fraction(90, 100) <= ex_8m[0].orders[0].limit_price <= Fraction(93, 100)


def test_wave28_rebalance_arb_multilevel_twap_walk_and_standalone_1h_exit_mm() -> None:
    """Verify Wave 28 Items 1-3:
    1. Item 1: Risk-free Cross-Venue Auto-Rebalance Tilt (Kalshi $3 vs PMUS $203 -> tilts >=65%-prob winning leg
       onto Kalshi at >=+1.6c risk-free, works down to $1.46 Kalshi cash, Kalshi-first atomic!) + rebalance telemetry!
    2. Item 2: Multi-Level Book Walking (levels 0..2) on final-34s TWAP Math-Lock sweeps 3 levels (40+ qty vs 10)!
    3. Item 3: Standalone 5Hz-Anchored 0%-Fee Exit MM (`tier0_pmus_1h_standalone_exit_mm`) manages unmatched PMUS
       `-updown-1h-` & off-grid hourly positions + <150ms 5Hz adverse-selection cancel shield!
    """
    from semarb.live.executors import PositionDetail
    from semarb.live.fast_sniper import (
        compute_venue_rebalance_status,
        detect_cross_venue_exact_arb,
        detect_pmus_standalone_exit_mm,
        evaluate_fast_signals,
        find_stale_resting_pmus_quotes,
    )

    now_ms = 1_700_000_000_000
    exp_1h = now_ms + 1_200_000
    exp_twap = now_ms + 25_000

    # 1A. Risk-Free Auto-Rebalance Arb (Kalshi severely underweight $3.06 vs PMUS $203.29!):
    # Kalshi YES ask = 0.72 (>= 0.65 winning leg!), PMUS YES bid = 0.78 (NO cost = 0.22) -> sum ~0.94 + fees (~1.9c net < 2.2c normal!)
    # Because Kalshi holds the 72%-winning leg while underweight, rebalance-tilt accepts it & executes Kalshi FIRST!
    k_reb = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-REB", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=52_600.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-REB", "KXBTC15M", bid=0.70, ask=0.72, bid_qty=30, ask_qty=30, exchange_index=2),
    )
    p_reb = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-15m-reb", event_id="btc-15m",
        asset="BTC", horizon_tag="15m", strike=52_600.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-15m-reb", "btc-15m", bid=0.77, ask=0.79, bid_qty=30, ask_qty=30),
    )
    # Normal balanced venues would skip ~1.8c edge (< 2.2c), whereas Kalshi-underweight rebalance tilt FIRES it!
    xs_bal = detect_cross_venue_exact_arb(
        [p_reb, k_reb],
        free_cash={VenueKind.PMUS: Fraction(100), VenueKind.KALSHI: Fraction(100)},
        venue_equity={VenueKind.PMUS: Fraction(100), VenueKind.KALSHI: Fraction(100)},
        now_ms=now_ms,
    )
    assert xs_bal == []
    xs_reb = detect_cross_venue_exact_arb(
        [p_reb, k_reb],
        free_cash={VenueKind.PMUS: Fraction(192), VenueKind.KALSHI: Fraction("5.00")},
        venue_equity={VenueKind.PMUS: Fraction("203.29"), VenueKind.KALSHI: Fraction("6.00")},
        now_ms=now_ms,
    )
    assert len(xs_reb) == 1
    assert xs_reb[0].orders[0].venue is VenueKind.KALSHI
    assert xs_reb[0].metadata.get("rebalance_to") == "kalshi"
    assert xs_reb[0].velocity_score >= 2400.0

    # 1B. Rebalance status telemetry reports exact Kalshi shortfall & Range-MM unlock state
    reb_st = compute_venue_rebalance_status(
        {VenueKind.PMUS: Fraction("203.29"), VenueKind.KALSHI: Fraction("3.06")},
        {VenueKind.PMUS: Fraction("192.97"), VenueKind.KALSHI: Fraction("2.58")},
        {0: Fraction("1.12"), 2: Fraction("1.46")},
        rebalance_arbs_sent=3,
    )
    assert reb_st["status"] == "SEVERE_KALSHI_UNDERWEIGHT"
    assert reb_st["kalshi_range_mm_unlocked"] is False
    assert reb_st["recommended_transfer_to_kalshi_usd"] >= 75.0
    assert reb_st["rebalance_arbs_sent"] == 3

    # 2. Multi-Level Book Walking (levels 0..2) on Final-34s TWAP Math-Lock!
    raw_3lvl = OrderBookLadder(
        bids=(PriceLevel(Fraction(90, 100), Fraction(20)),),
        asks=(
            PriceLevel(Fraction(92, 100), Fraction(10)),
            PriceLevel(Fraction(94, 100), Fraction(15)),
            PriceLevel(Fraction(95, 100), Fraction(20)),
        ),
    )
    snap_3lvl = LiveBookSnapshot(
        venue=VenueKind.PMUS,
        market_id="cpc-btc-above-hr-52000",
        event_id="btc-hr",
        title="cpc-btc-above-hr-52000",
        raw_ladder=raw_3lvl,
        fee_adjusted_ladder=pmus_fee_adjusted_ladder(raw_3lvl, Fraction(95, 1000)),
        venue_ts_ms=now_ms,
        recv_ts_ms=now_ms,
        mono_ns=1,
        executable=True,
        exchange_index=0,
    )
    c_twap3 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52000", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_000.0, expiry_ms=exp_twap,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=snap_3lvl,
    )
    twap_buf3 = deque((exp_twap - 60_000 + i * 1000, 52_700.0) for i in range(36))
    sigs_tw3 = evaluate_fast_signals(
        contracts=[c_twap3],
        live_spots={"BTC": 52_700.0}, live_vols={"BTC": 1.10}, fresh_spot_mono={"BTC": 100.0},
        twap_1s_buffers={"BTC": twap_buf3},
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(220)},
        kalshi_shard_cash={}, positions={}, event_exposures={}, now_ms=now_ms, now_mono=100.0,
    )
    tw3 = [s for s in sigs_tw3 if s.pillar == "tier1_twap_60s"]
    assert len(tw3) == 1
    assert tw3[0].metadata.get("is_math_lock") is True
    assert tw3[0].metadata.get("levels_walked") == 3
    # Walked all 3 levels (qty >= 40 vs only 10 on asks[0]!) at limit 0.96 (worst 0.95 + 1c)!
    assert tw3[0].orders[0].quantity >= Fraction(40)
    assert tw3[0].orders[0].limit_price == Fraction(96, 100)

    # 3. Standalone 5Hz-Anchored 0%-Fee Exit MM for unmatched PMUS `-updown-1h-` + <150ms 5Hz cancel shield!
    p_ud1h = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-1h-2026-12-03-1800z", event_id="btc-ud1h",
        asset="BTC", horizon_tag="1h", strike=52_600.0, expiry_ms=now_ms + 480_000,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-updown-1h-2026-12-03-1800z", "btc-ud1h", bid=0.52, ask=0.62),
    )
    pdet_ud = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-updown-1h-2026-12-03-1800z", event_id="btc-ud1h",
        net_qty=Fraction(20), avg_entry_price=Fraction(45, 100), m2m_value_usd=Fraction(11), exchange_index=0,
    )
    sa_ex = detect_pmus_standalone_exit_mm(
        [p_ud1h],
        positions={(VenueKind.PMUS, p_ud1h.instrument_id): Fraction(20)},
        position_details={(VenueKind.PMUS, p_ud1h.instrument_id): pdet_ud},
        live_spots={"BTC": 52_650.0}, live_vols={"BTC": 1.00}, fresh_spot_mono={"BTC": 100.0},
        now_ms=now_ms, now_mono=100.0,
    )
    assert len(sa_ex) == 1 and sa_ex[0].pillar == "tier0_pmus_1h_standalone_exit_mm"
    assert sa_ex[0].orders[0].side == "sell_yes" and sa_ex[0].orders[0].reduce_only is True
    assert Fraction(53, 100) <= sa_ex[0].orders[0].limit_price <= Fraction(63, 100)

    # 5Hz spot spikes up -> standalone exit ask is immediately cancelled by 5Hz shield so we never sell cheap!
    stale_sa = find_stale_resting_pmus_quotes(
        resting_quotes={
            "sa-ask": {
                "instrument_id": p_ud1h.instrument_id, "side": "sell_yes",
                "limit_price": float(sa_ex[0].orders[0].limit_price),
                "tag": "tier0_pmus_1h_standalone_exit_mm", "spot_at_quote": 52_650.0, "created_mono": 95.0,
            }
        },
        contracts={(VenueKind.PMUS, p_ud1h.instrument_id): p_ud1h},
        positions={(VenueKind.PMUS, p_ud1h.instrument_id): Fraction(20)},
        now_ms=now_ms, now_mono=100.0,
        live_spots={"BTC": 52_850.0}, live_vols={"BTC": 1.00},
    )
    assert any(oid == "sa-ask" and ("cfb_5hz_lead_ask" in rsn or "adverse_standalone_exit_ask" in rsn) for oid, _, rsn in stale_sa)


def test_wave29_p0_payoff_floor_strict_fill_parser_and_fifo_alpha_cuts() -> None:
    """Verify Wave 29 (Codex P0 Safety + Fill-Proven FIFO Alpha Upgrades):
    1. P0 #1: Exact directional strike verification REJECTS Codex's 53,005 vs 53,000 losing pair (pays $0 at 53,002!),
       while STILL accepting valid Kalshi `.99` strict-> tick equivalents (`52,699.99` == `>= 52,700.00`) & safe one-way pairs!
    2. P0 #2: Strict `_extract_filled_qty` returns `0` on ack-only / unknown responses (NEVER invents full requested_qty!).
    3. P1 #5: LiveRiskController rejects opening entries whose full loss would breach the 25% hard reserve floor!
    4. Codex FIFO Cuts: `35-65c` entry_cost_band blocks 75c passive MM trap while keeping 45/55 ATM; TWAP 3-level book
       walking activates at `p_fair >= 0.94 & locked >= 18s` (where all 7 winning TWAP fills lived!); Kalshi 5Hz snipe blocked
       when `allow_kalshi_snipe=False`; `exit_kelly_harvest` skips premature 1.8x winner dumps (< 3.0x)!
    """
    from semarb.live.executors import LiveOrderRequest, LiveRiskController, PositionDetail
    from semarb.live.fast_sniper import (
        _extract_filled_qty,
        detect_cross_venue_exact_arb,
        detect_pmus_kalshi_anchored_mm,
        evaluate_dynamic_exits,
        evaluate_fast_signals,
    )

    now_ms = 1_700_000_000_000
    exp_1h = now_ms + 1_200_000
    exp_twap = now_ms + 38_000  # 22s locked inside final 60s!

    # 1A. Codex P0 #1 Counterexample: Buy Kalshi YES @ 53,005 + Buy PMUS NO @ 53,000 -> pays $0 at 53,002 -> MUST BE BLOCKED!
    k_53005 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-53005", event_id="KXBTC15M",
        asset="BTC", horizon_tag="15m", strike=53_005.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-53005", "KXBTC15M", bid=0.40, ask=0.42, exchange_index=2),
    )
    p_53000 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-15m-53000", event_id="btc-15m",
        asset="BTC", horizon_tag="15m", strike=53_000.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-15m-53000", "btc-15m", bid=0.55, ask=0.57),
    )
    bad_pair = detect_cross_venue_exact_arb(
        [p_53000, k_53005], free_cash={VenueKind.PMUS: Fraction(150), VenueKind.KALSHI: Fraction(100)}, now_ms=now_ms,
    )
    assert bad_pair == []

    # 1B. Valid Kalshi strict-> `.99` pair (`T52699.99` == `>= 52,700.00`) + PMUS `52,700.00` STILL ACCEPTED!
    k_52699 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-T52699.99", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=52_699.99, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-T52699.99", "KXBTCD", bid=0.40, ask=0.42, exchange_index=2),
    )
    p_52700 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-above-hr-52700", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_700.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-above-hr-52700", "btc-hr", bid=0.55, ask=0.57),
    )
    good_pair = detect_cross_venue_exact_arb(
        [p_52700, k_52699], free_cash={VenueKind.PMUS: Fraction(150), VenueKind.KALSHI: Fraction(100)}, now_ms=now_ms,
    )
    assert len(good_pair) == 1 and good_pair[0].orders[0].venue is VenueKind.KALSHI

    # 2. Codex P0 #2: Ack-only / unknown fill responses MUST return 0 (NEVER invent full requested_qty!)
    assert _extract_filled_qty(VenueKind.PMUS, {"id": "E3ACKONLY", "status": "OPEN"}, Fraction(10)) == Fraction(0)
    assert _extract_filled_qty(VenueKind.KALSHI, {"order": {"order_id": "abc", "status": "resting"}}, Fraction(10)) == Fraction(0)
    assert _extract_filled_qty(VenueKind.KALSHI, {"order": {"initial_count": 10, "remaining_count": 4}}, Fraction(10)) == Fraction(6)

    # 3. P1 #5: LiveRiskController blocks opening entry whose worst-case loss breaches the 25% reserve floor!
    rc_fl = LiveRiskController({VenueKind.PMUS: Fraction(100)})
    rc_fl.update_venue_equity(VenueKind.PMUS, Fraction(30))  # $5 headroom above $25 floor
    ok_fl, err_fl = rc_fl.check_pre_trade(
        LiveOrderRequest(venue=VenueKind.PMUS, instrument_id="cpc-fl", side="buy_yes", quantity=Fraction(12), limit_price=Fraction(50, 100)),
        estimated_notional_usd=Fraction(6),
    )
    assert ok_fl is False and "breaches_floor_headroom" in (err_fl or "")

    # 4A. 35-65c entry_cost_band blocks 75c ITM passive MM trap while keeping 45/55 ATM!
    p_75 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-75", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_000.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-75", "btc-hr", bid=0.68, ask=0.86),
    )
    k_75 = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTCD-75", event_id="KXBTCD",
        asset="BTC", horizon_tag="1h", strike=52_000.0, expiry_ms=exp_1h,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTCD-75", "KXBTCD", bid=0.77, ask=0.79, exchange_index=2),
    )
    s_75 = detect_pmus_kalshi_anchored_mm(
        [p_75, k_75], free_cash={VenueKind.PMUS: Fraction(150)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        positions={}, event_exposures={}, now_ms=now_ms, live_vols={"BTC": 1.10}, live_spots={"BTC": 52_600.0},
        entry_cost_band=(0.35, 0.65),
    )
    assert s_75 == []  # 73c bid (>65c) and 18c NO ask (<35c) both cleanly excluded!

    # 4B. TWAP 3-level book walking now activates at p_fair ~ 0.95 & 22s locked (where all 7 real winners occurred!)
    raw_tw = OrderBookLadder(
        bids=(PriceLevel(Fraction(87, 100), Fraction(20)),),
        asks=(
            PriceLevel(Fraction(89, 100), Fraction(10)),
            PriceLevel(Fraction(91, 100), Fraction(15)),
            PriceLevel(Fraction(92, 100), Fraction(15)),
        ),
    )
    snap_tw = LiveBookSnapshot(
        venue=VenueKind.PMUS, market_id="cpc-btc-5m-95", event_id="btc-5m", title="cpc-btc-5m-95",
        raw_ladder=raw_tw, fee_adjusted_ladder=pmus_fee_adjusted_ladder(raw_tw, Fraction(95, 1000)),
        venue_ts_ms=now_ms, recv_ts_ms=now_ms, mono_ns=1, executable=True, exchange_index=0,
    )
    c_tw95 = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-5m-95", event_id="btc-5m",
        asset="BTC", horizon_tag="5m", strike=52_000.0, expiry_ms=exp_twap,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above", book=snap_tw,
    )
    tw_buf95 = deque((exp_twap - 60_000 + i * 1000, 52_200.0) for i in range(23))
    sigs_tw95 = evaluate_fast_signals(
        contracts=[c_tw95], live_spots={"BTC": 52_200.0}, live_vols={"BTC": 1.10}, fresh_spot_mono={"BTC": 100.0},
        twap_1s_buffers={"BTC": tw_buf95}, free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(220)},
        kalshi_shard_cash={}, positions={}, event_exposures={}, now_ms=now_ms, now_mono=100.0, allow_kalshi_snipe=False,
    )
    tw95 = [s for s in sigs_tw95 if s.pillar == "tier1_twap_60s"]
    assert len(tw95) == 1 and tw95[0].metadata.get("is_math_lock") is True and tw95[0].metadata.get("levels_walked", 0) >= 2

    # 4C. exit_kelly_harvest stops dumping ordinary 1.8x winners (< 3.0x)!
    c_18x = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-18x", event_id="btc-hr",
        asset="BTC", horizon_tag="1h", strike=52_000.0, expiry_ms=now_ms + 600_000,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-18x", "btc-hr", bid=0.82, ask=0.86),
    )
    pos_18x = PositionDetail(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-18x", event_id="btc-hr",
        net_qty=Fraction(30), avg_entry_price=Fraction(45, 100), m2m_value_usd=Fraction(24), exchange_index=0,
    )
    ex_18x = evaluate_dynamic_exits(
        contracts=[c_18x], position_details={(VenueKind.PMUS, "cpc-btc-18x"): pos_18x},
        live_spots={"BTC": 52_400.0}, live_vols={"BTC": 1.00}, twap_1s_buffers={},
        venue_equity={VenueKind.PMUS: Fraction(200)}, now_ms=now_ms,
    )
    assert not any(s.pillar == "exit_kelly_harvest" for s in ex_18x)


def test_wave30_dedicated_cfb_ws_twap_fail_closed_flock_and_crypto_wing_retire(tmp_path: Any) -> None:
    """Verify Wave 30 P0 hotfix IN FULL:
    1. Missing-seconds gap (>2s) in final 60s widens TWAP std AND blocks tier1_twap_60s (prevents -$22.56 ETH 5m bug!).
    2. Staleness guard blocks tier1_twap_60s when spot_age > 2.0s even if missing_s == 0.
    3. Orderbook-sanity gate blocks <72c / >22c model-vs-book disagreement on marginal |z| < 3.5, while allowing valid >=72c locks with 10% risk-tiered cap for |z| < 2.2.
    4. OS fcntl.flock single-instance lock writes os.getpid() and rejects concurrent live instances cleanly.
    5. Crypto tier2_spring_coil_wing is retired even at high vol=2.20 & OPRA=2.50.
    6. Dedicated _cfb_5hz_ws_loop is cleanly isolated from _kalshi_ws_loop (zero cfbenchmarks_value_5hz in _kalshi_ws_loop!).
    """
    import inspect
    import os
    from semarb.live.fast_sniper import (
        FastDualWSSniper,
        acquire_single_instance_lock,
        release_single_instance_lock,
    )

    now_ms = 1_700_000_000_000
    exp_12s = now_ms + 12_000  # 48s elapsed inside final 60s window!

    # 1. Replicate exact ETH 5m 1850z missing-9s scenario: only 39 ticks out of 48 elapsed seconds!
    p_full, info_full = asian_twap_binary_fair_prob(
        strike=1577.70, spot=1576.15, sigma_ann=1.00, secs_left=12.0, observed_final_60s=[1577.50] * 48,
    )
    p_gap, info_gap = asian_twap_binary_fair_prob(
        strike=1577.70, spot=1576.15, sigma_ann=1.00, secs_left=12.0, observed_final_60s=[1577.50] * 39,
    )
    assert info_full["missing_s"] == 0
    assert info_gap["missing_s"] == 9
    assert info_gap["twap_std"] > info_full["twap_std"]  # Missing-second uncertainty widens std in quadrature!

    # Missing 9s buffer -> tier1_twap_60s MUST be hard-blocked!
    gap_buf = deque((exp_12s - 60_000 + (9 + i) * 1000, 1577.50) for i in range(39))
    c_eth_sane = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-eth-updown-5m-gap", event_id="eth-5m",
        asset="ETH", horizon_tag="5m", strike=1577.70, expiry_ms=exp_12s,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-eth-updown-5m-gap", "eth-5m", bid=0.14, ask=0.18),  # NO @ 86c (sane book)
    )
    sigs_gap = evaluate_fast_signals(
        contracts=[c_eth_sane], live_spots={"ETH": 1576.15}, live_vols={"ETH": 1.00},
        fresh_spot_mono={"ETH": 100.0}, twap_1s_buffers={"ETH": gap_buf},
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={}, event_exposures={}, now_ms=now_ms, now_mono=100.1,
    )
    assert not any(s.pillar == "tier1_twap_60s" for s in sigs_gap)

    # 2. Zero-gap buffer (48/48 ticks) with STALE CFB spot (age = 2.4s > 2.0s) -> MUST be blocked!
    full_buf = deque((exp_12s - 60_000 + i * 1000, 1577.50) for i in range(48))
    sigs_stale = evaluate_fast_signals(
        contracts=[c_eth_sane], live_spots={"ETH": 1576.15}, live_vols={"ETH": 1.00},
        fresh_spot_mono={"ETH": 97.6}, twap_1s_buffers={"ETH": full_buf},
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={}, event_exposures={}, now_ms=now_ms, now_mono=100.0,
    )
    assert not any(s.pillar == "tier1_twap_60s" for s in sigs_stale)

    # 3A. Zero-gap fresh buffer on SUSPICIOUS 60c NO book (+37c disagreement, |z| < 3.5) -> MUST be blocked by book-sanity!
    c_eth_bad_book = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-eth-updown-5m-badbook", event_id="eth-5m",
        asset="ETH", horizon_tag="5m", strike=1577.70, expiry_ms=exp_12s,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-eth-updown-5m-badbook", "eth-5m", bid=0.40, ask=0.44),  # NO @ 60c (<72c!)
    )
    sigs_bad_book = evaluate_fast_signals(
        contracts=[c_eth_bad_book], live_spots={"ETH": 1576.95}, live_vols={"ETH": 1.00},
        fresh_spot_mono={"ETH": 100.0}, twap_1s_buffers={"ETH": deque((exp_12s - 60_000 + i * 1000, 1577.52) for i in range(48))},
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={}, event_exposures={}, now_ms=now_ms, now_mono=100.1,
    )
    assert not any(s.pillar == "tier1_twap_60s" for s in sigs_bad_book)

    # 3B. Same zero-gap fresh buffer on SANE 86c NO book -> ALLOWED and risk-tiered to <=10% venue equity when |z| < 2.2!
    c_eth_ok_book = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-eth-updown-5m-okbook", event_id="eth-5m",
        asset="ETH", horizon_tag="5m", strike=1577.70, expiry_ms=exp_12s,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-eth-updown-5m-okbook", "eth-5m", bid=0.14, ask=0.18, bid_qty=50, ask_qty=50),
    )
    sigs_ok_mod = evaluate_fast_signals(
        contracts=[c_eth_ok_book], live_spots={"ETH": 1577.25}, live_vols={"ETH": 1.00},
        fresh_spot_mono={"ETH": 100.0}, twap_1s_buffers={"ETH": deque((exp_12s - 60_000 + i * 1000, 1577.58) for i in range(48))},
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={}, event_exposures={}, now_ms=now_ms, now_mono=100.1,
    )
    tw_mod = [s for s in sigs_ok_mod if s.pillar == "tier1_twap_60s"]
    assert len(tw_mod) == 1
    assert tw_mod[0].metadata.get("missing_s") == 0
    assert abs(float(tw_mod[0].metadata.get("z", 0.0))) < 2.2
    assert tw_mod[0].capital_usd <= 20.5  # <= 10% of $200 equity when |z| < 2.2!

    # 3C. Zero-gap high-conviction |z| >= 2.5 unlocks full 19% tier!
    sigs_ok_hi = evaluate_fast_signals(
        contracts=[c_eth_ok_book], live_spots={"ETH": 1576.95}, live_vols={"ETH": 1.00},
        fresh_spot_mono={"ETH": 100.0}, twap_1s_buffers={"ETH": deque((exp_12s - 60_000 + i * 1000, 1577.52) for i in range(48))},
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={}, event_exposures={}, now_ms=now_ms, now_mono=100.1,
    )
    tw_hi = [s for s in sigs_ok_hi if s.pillar == "tier1_twap_60s"]
    assert len(tw_hi) == 1 and abs(float(tw_hi[0].metadata.get("z", 0.0))) >= 2.5
    assert tw_hi[0].capital_usd >= 35.0  # Up to 19% ($38) on zero-gap |z| >= 2.5!

    # 4. OS fcntl.flock single-instance lock writes PID and rejects second acquisition!
    lock_p = tmp_path / "fast_sniper.lock"
    fd1 = acquire_single_instance_lock(lock_p)
    try:
        assert lock_p.read_text(encoding="ascii").strip() == str(os.getpid())
        try:
            acquire_single_instance_lock(lock_p)
            raise AssertionError("Second concurrent acquire_single_instance_lock MUST fail!")
        except RuntimeError as exc:
            assert str(os.getpid()) in str(exc)
    finally:
        release_single_instance_lock(fd1)
    # After release, re-acquisition succeeds cleanly!
    fd2 = acquire_single_instance_lock(lock_p)
    release_single_instance_lock(fd2)

    # 5. Crypto tier2_spring_coil_wing is RETIRED even at extreme vol=2.20 & OPRA=2.50!
    c_wing_eth = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpceth-eth-above-hr-1700", event_id="eth-hr",
        asset="ETH", horizon_tag="1h", strike=1700.0, expiry_ms=now_ms + 3_000_000,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpceth-eth-above-hr-1700", "eth-hr", bid=0.06, ask=0.09),
    )
    sigs_cw = evaluate_fast_signals(
        contracts=[c_wing_eth], live_spots={"ETH": 1580.0}, live_vols={"ETH": 2.20},
        fresh_spot_mono={"ETH": 100.0}, twap_1s_buffers={},
        free_cash={VenueKind.PMUS: Fraction(200)}, venue_equity={VenueKind.PMUS: Fraction(200)},
        kalshi_shard_cash={}, positions={}, event_exposures={},
        now_ms=now_ms, now_mono=100.0, opra_stress=2.50, opra_stress_crypto=2.50,
    )
    assert not any(s.pillar == "tier2_spring_coil_wing" for s in sigs_cw)

    # 6. Dedicated _cfb_5hz_ws_loop isolation verification!
    cfb_src = inspect.getsource(FastDualWSSniper._cfb_5hz_ws_loop)
    kalshi_src = inspect.getsource(FastDualWSSniper._kalshi_ws_loop)
    assert "cfbenchmarks_value_5hz" in cfb_src
    assert "_kalshi_sub_set" not in cfb_src
    assert "cfbenchmarks_value_5hz" not in kalshi_src


def test_wave31a_positive_drift_skew_bottleneck_ranking_and_leg2_recovery() -> None:
    """Verify Wave 31A IN FULL:
    1. Exact positive-drift rebalance filter (`E[ΔCash_K] = p_fair - c_K >= +0.5c`): rejects rich Kalshi legs
       (`c_K > p_fair`) even when `c_K >= 0.65`, preventing expected cash drain away from Kalshi!
    2. True underpriced cheap Kalshi leg (`c_K ~ 0.30 < p_fair`) triggers `[REBAL->KALSHI]`, outranks an
       equal-edge `$0.72` leg via `net_edge / c_K` bottleneck ROI, and obeys the `<= 25%` per-event Kalshi cap!
    3. Adaptive Leg-2 slippage headroom (`compute_leg2_hedge_limit_price`) widens Leg-2 IOC up to +3c only
       while preserving >= +0.5c guaranteed risk-free floor (fixing the 19:05:47Z +2.8c miss!).
    4. Instant 0%-fee Leg-1 residual recovery (`build_xarb_residual_recovery_order`) posts a strictly passive
       `reduce_only` maker exit on Leg 1 when Leg 2 misses or partials.
    """
    from semarb.live.executors import LiveOrderRequest
    from semarb.live.fast_sniper import (
        build_xarb_residual_recovery_order,
        compute_leg2_hedge_limit_price,
        detect_cross_venue_exact_arb,
    )

    now_ms = 1_700_000_000_000
    exp_15m = now_ms + 900_000

    # 1. Counterexample: Kalshi YES asks rich 0.72 (fee-adj ~0.734), PMUS YES bids 0.77 (NO ~0.247 -> ~1.9c arb < 2.2c),
    #    while live CFB spot is AT strike (p_model_yes ~ 0.50 -> p_fair_yes ~ 0.59 < 0.734 -> E[ΔCash_K] = -14.4c < 0!).
    #    Old Wave 28 tagged this [REBAL->KALSHI] because 0.72 >= 0.65; Wave 31A MUST NOT tag or lower min_edge!
    k_rich = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXBTC15M-RICH", event_id="KXBTC15M-R",
        asset="BTC", horizon_tag="15m", strike=52_000.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXBTC15M-RICH", "KXBTC15M-R", bid=0.70, ask=0.72, bid_qty=40, ask_qty=40, exchange_index=2),
    )
    p_rich = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-btc-15m-rich", event_id="btc-15m-r",
        asset="BTC", horizon_tag="15m", strike=52_000.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-btc-15m-rich", "btc-15m-r", bid=0.77, ask=0.79, bid_qty=40, ask_qty=40),
    )
    sigs_rich = detect_cross_venue_exact_arb(
        [p_rich, k_rich],
        free_cash={VenueKind.PMUS: Fraction(170), VenueKind.KALSHI: Fraction(25)},
        venue_equity={VenueKind.PMUS: Fraction(170), VenueKind.KALSHI: Fraction(25)},
        live_spots={"BTC": 52_000.0}, live_vols={"BTC": 1.10}, now_ms=now_ms,
    )
    assert sigs_rich == []  # Negative expected cash drift to Kalshi -> NOT promoted to 1.6c rebalance!

    # 2. True positive-drift cheap Kalshi leg (30c) vs equal-edge expensive Kalshi leg (70c):
    #    - Cheap pair (ETH): spot at strike (p_fair ~ 0.44), Kalshi YES ask=0.30 (cheap! E[ΔCash_K] > 0), PMUS YES bid=0.36 (NO=0.64 -> ~2.5c arb!)
    #    - Expensive pair (SOL): spot well above strike (p_fair ~ 0.78), Kalshi YES ask=0.70 (E[ΔCash_K] > 0), PMUS YES bid=0.76 (NO=0.24 -> ~2.5c arb!)
    k_cheap = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXETH15M-CHEAP", event_id="KXETH15M-C",
        asset="ETH", horizon_tag="15m", strike=1600.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXETH15M-CHEAP", "KXETH15M-C", bid=0.28, ask=0.30, bid_qty=80, ask_qty=80, exchange_index=2),
    )
    p_cheap = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-eth-15m-cheap", event_id="eth-15m-c",
        asset="ETH", horizon_tag="15m", strike=1600.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-eth-15m-cheap", "eth-15m-c", bid=0.36, ask=0.38, bid_qty=80, ask_qty=80),
    )
    k_exp = TrackedContract(
        venue=VenueKind.KALSHI, instrument_id="KXSOL15M-EXP", event_id="KXSOL15M-E",
        asset="SOL", horizon_tag="15m", strike=66.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(7, 100), exchange_index=2, contract_kind="above",
        book=_snap(VenueKind.KALSHI, "KXSOL15M-EXP", "KXSOL15M-E", bid=0.68, ask=0.70, bid_qty=80, ask_qty=80, exchange_index=2),
    )
    p_exp = TrackedContract(
        venue=VenueKind.PMUS, instrument_id="cpc-sol-15m-exp", event_id="sol-15m-e",
        asset="SOL", horizon_tag="15m", strike=66.0, expiry_ms=exp_15m,
        fee_coeff=Fraction(95, 1000), exchange_index=0, contract_kind="above",
        book=_snap(VenueKind.PMUS, "cpc-sol-15m-exp", "sol-15m-e", bid=0.76, ask=0.78, bid_qty=80, ask_qty=80),
    )
    sigs_rank = detect_cross_venue_exact_arb(
        [p_cheap, k_cheap, p_exp, k_exp],
        free_cash={VenueKind.PMUS: Fraction(170), VenueKind.KALSHI: Fraction(25)},
        venue_equity={VenueKind.PMUS: Fraction(170), VenueKind.KALSHI: Fraction(25)},
        live_spots={"ETH": 1600.0, "SOL": 66.80}, live_vols={"ETH": 1.00, "SOL": 1.00},
        max_trade_frac=0.40,  # Intentionally high to verify <= 25% scarce-venue cap overrides!
        now_ms=now_ms,
    )
    assert len(sigs_rank) == 2
    # Cheap 30c Kalshi leg ranks #1 via bottleneck ROI (`net_edge / c_K`), both tagged positive-drift `[REBAL->KALSHI]`!
    assert sigs_rank[0].instrument_id == "ETH-15m-xarb"
    assert sigs_rank[0].metadata.get("rebalance_to") == "kalshi"
    assert float(sigs_rank[0].metadata.get("expected_drift_per_ct", 0.0)) > 0.0
    assert float(sigs_rank[0].metadata.get("bottleneck_roi", 0.0)) > float(sigs_rank[1].metadata.get("bottleneck_roi", 0.0))
    # Scarce Kalshi leg stake MUST obey <= 25% per-event cap (`<= $6.25` out of $25)!
    kalshi_leg_spend = float(sigs_rank[0].orders[0].quantity * sigs_rank[0].orders[0].limit_price)
    assert kalshi_leg_spend <= 6.25 + 1e-6

    # 3. Adaptive Leg-2 Slippage Headroom (`compute_leg2_hedge_limit_price`)
    leg2_buy = LiveOrderRequest(
        venue=VenueKind.PMUS, instrument_id="cpc-eth-15m", side="buy_yes",
        quantity=Fraction(17), limit_price=Fraction(74, 100), time_in_force="ioc",
    )
    leg2_sell = LiveOrderRequest(
        venue=VenueKind.PMUS, instrument_id="cpc-eth-15m", side="sell_yes",
        quantity=Fraction(17), limit_price=Fraction(26, 100), time_in_force="ioc",
    )
    assert compute_leg2_hedge_limit_price(leg2_buy, net_edge=0.028) == Fraction(76, 100)   # +2c headroom (locks >= +0.8c!)
    assert compute_leg2_hedge_limit_price(leg2_sell, net_edge=0.028) == Fraction(24, 100)  # -2c headroom
    assert compute_leg2_hedge_limit_price(leg2_buy, net_edge=0.007) == Fraction(74, 100)   # +0c (never gives away edge!)
    assert compute_leg2_hedge_limit_price(leg2_buy, net_edge=0.065) == Fraction(77, 100)   # Capped at +3c max!

    # 4. Instant 0%-Fee Leg-1 Residual Recovery Order (`build_xarb_residual_recovery_order`)
    leg1_short = LiveOrderRequest(
        venue=VenueKind.KALSHI, instrument_id="KXETH15M-15", side="sell_yes",
        quantity=Fraction(17), limit_price=Fraction(80, 100), time_in_force="ioc", exchange_index=2,
    )
    k_book = _snap(VenueKind.KALSHI, "KXETH15M-15", "KXETH15M", bid=0.77, ask=0.81, exchange_index=2)
    rec_short = build_xarb_residual_recovery_order(leg1_short, residual_qty=Fraction(17), book=k_book)
    assert rec_short is not None
    assert rec_short.side == "buy_yes" and rec_short.reduce_only is True and rec_short.post_only is True
    assert rec_short.quantity == Fraction(17) and rec_short.limit_price == Fraction(79, 100)  # Passive scratch+1c (< ask 0.81!)

    leg1_long = LiveOrderRequest(
        venue=VenueKind.KALSHI, instrument_id="KXETH15M-15", side="buy_yes",
        quantity=Fraction(10), limit_price=Fraction(30, 100), time_in_force="ioc", exchange_index=2,
    )
    k_book2 = _snap(VenueKind.KALSHI, "KXETH15M-15", "KXETH15M", bid=0.28, ask=0.32, exchange_index=2)
    rec_long = build_xarb_residual_recovery_order(leg1_long, residual_qty=Fraction(6), book=k_book2)
    assert rec_long is not None
    assert rec_long.side == "sell_yes" and rec_long.reduce_only is True and rec_long.post_only is True
    assert rec_long.quantity == Fraction(6) and rec_long.limit_price == Fraction(31, 100)   # Passive scratch+1c (> bid 0.28!)

    # 5. Wave 31B-hotfix (Codex P0 Catch): Three-state fill parser separates unknown (None, False) from confirmed 0 (0, True),
    #    and residual recovery MUST refuse to unwind Leg 1 whenever Leg 2 fill state is unknown!
    from semarb.live.fast_sniper import _parse_filled_qty_strict, should_submit_xarb_residual_recovery

    # Ack-only PMUS POST response -> (None, False) (UNKNOWN, NOT confirmed 0!)
    assert _parse_filled_qty_strict(VenueKind.PMUS, {"id": "E3RCE11G15PB"}, Fraction(37)) == (None, False)
    # Real PMUS GET /v1/order/{id} filled response -> (37, True)!
    assert _parse_filled_qty_strict(
        VenueKind.PMUS,
        {"order": {"id": "E3RCE11G15PB", "quantity": 37, "cumQuantity": 37, "leavesQuantity": 0, "state": "ORDER_STATE_FILLED"}},
        Fraction(37),
    ) == (Fraction(37), True)
    # Real PMUS GET /v1/order/{id} expired unfilled response -> (0, True) (CONFIRMED zero!)
    assert _parse_filled_qty_strict(
        VenueKind.PMUS,
        {"order": {"id": "E3RHERWG15P2", "quantity": 17, "cumQuantity": 0, "leavesQuantity": 0, "state": "ORDER_STATE_EXPIRED"}},
        Fraction(17),
    ) == (Fraction(0), True)
    # Residual recovery gate: Leg 1 confirmed 17 + Leg 2 UNKNOWN -> MUST return 0 (NEVER unwind a possibly completed hedge!)
    assert should_submit_xarb_residual_recovery(Fraction(17), True, None, False) == Fraction(0)
    assert should_submit_xarb_residual_recovery(Fraction(17), True, Fraction(0), False) == Fraction(0)
    # Leg 1 confirmed 17 + Leg 2 confirmed 0 (via GET /v1/order/{id}) -> exact residual 17!
    assert should_submit_xarb_residual_recovery(Fraction(17), True, Fraction(0), True) == Fraction(17)
    # Leg 1 confirmed 17 + Leg 2 confirmed 17 -> completed hedge, residual 0!
    assert should_submit_xarb_residual_recovery(Fraction(17), True, Fraction(17), True) == Fraction(0)






















