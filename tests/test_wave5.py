"""Wave 5 offline unit tests: triple-interlocked live execution routers (PMUS, Kalshi V2,
Coinbase CDP), hard risk & PM_INTL compliance blocks, 0-oracle fast dual-upper pruning,
5-pillar velocity ranking, fractional-Kelly sizing, and PM_INTL lead-lag bridge.
"""

from __future__ import annotations

import base64
from fractions import Fraction
import json
import time

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import ed25519
import httpx
import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live import (
    LIVE_ARM_TOKEN,
    PROFILE_CONFIGS,
    AssetPriceTerms,
    CoinbaseCDPSigner,
    CredentialBundle,
    ExecutionMode,
    KalshiSigner,
    LiveBookSnapshot,
    LiveOrderRequest,
    LiveRiskController,
    PMIntlLeadLagBridge,
    PolymarketUSSigner,
    RiskProfile,
    UnifiedExecutionRouter,
    evaluate_unified_opportunities,
    fast_dual_upper_prune,
    kalshi_fee_adjusted_ladder,
    kelly_binary_stake_usd,
    pmus_fee_adjusted_ladder,
)


def _ephemeral_creds(mode: ExecutionMode = ExecutionMode.PAPER_ONLY) -> CredentialBundle:
    ed = ed25519.Ed25519PrivateKey.generate()
    seed = ed.private_bytes(serialization.Encoding.Raw, serialization.PrivateFormat.Raw, serialization.NoEncryption())
    pub = ed.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    b64_64 = base64.b64encode(seed + pub).decode("ascii")
    pem = ed.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()).decode("utf-8")
    return CredentialBundle(
        pmus=PolymarketUSSigner("pmus-test-id", b64_64),
        kalshi=KalshiSigner("kalshi-test-id", pem),
        coinbase=CoinbaseCDPSigner("organizations/org/apiKeys/key", b64_64),
        execution_mode=mode,
    )


def test_triple_safety_interlock_risk_controller_and_v2_payloads() -> None:
    posted: list[tuple[str, dict, dict]] = []

    def handler(req: httpx.Request) -> httpx.Response:
        if req.method == "POST":
            posted.append((str(req.url), dict(req.headers), json.loads(req.content.decode("utf-8"))))
            return httpx.Response(200, json={"order_id": "ord-123", "id": "ord-123"})
        return httpx.Response(200, json={})

    client = httpx.Client(transport=httpx.MockTransport(handler))
    risk = LiveRiskController(
        starting_equity_by_venue={
            VenueKind.PMUS: Fraction(35),
            VenueKind.KALSHI: Fraction(2485, 100),
            VenueKind.PERP: Fraction(2016, 100),
        },
        reserve_floor_fraction=Fraction(25, 100),
        max_single_trade_fraction=Fraction(25, 100),
    )

    # 1. Unarmed PAPER_ONLY router MUST NEVER fire HTTP POST even if dry_run=False!
    router_safe = UnifiedExecutionRouter(_ephemeral_creds(), risk, execution_mode=ExecutionMode.PAPER_ONLY, client=client)
    req_pmus = LiveOrderRequest(VenueKind.PMUS, "btc-updown-15m-test", "buy_yes", Fraction(10), Fraction(40, 100), "ioc")
    res_safe = router_safe.submit_order(req_pmus, dry_run=False)
    assert res_safe.dry_run is True and res_safe.status == "blocked_not_live_armed"
    assert len(posted) == 0

    # 2. Hard PM_INTL_SIGNAL block raises PermissionError unconditionally!
    req_intl = LiveOrderRequest(VenueKind.PM_INTL_SIGNAL, "pm-intl-1", "buy_yes", Fraction(5), Fraction(50, 100))
    with pytest.raises(PermissionError):
        router_safe.submit_order(req_intl, dry_run=True)
    assert risk.pm_intl_blocked_count == 1

    # 3. Armed LIVE_ARMED router with LIVE_ARM_TOKEN emits exact V2 payloads for ALL 3 venues!
    router_live = UnifiedExecutionRouter(
        _ephemeral_creds(ExecutionMode.LIVE_ARMED),
        risk,
        execution_mode=ExecutionMode.LIVE_ARMED,
        arm_token=LIVE_ARM_TOKEN,
        client=client,
    )
    assert router_live.is_live_armed is True

    # 3A. PMUS POST /v1/orders
    r1 = router_live.submit_order(req_pmus, dry_run=False)
    assert r1.accepted is True and r1.dry_run is False and r1.order_id == "ord-123"
    assert posted[-1][0].endswith("/v1/orders")
    assert posted[-1][2]["intent"] == "ORDER_INTENT_BUY_LONG"
    assert posted[-1][2]["tif"] == "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL"
    assert "x-pm-signature" in {k.lower() for k in posted[-1][1]}

    # 3B. Kalshi V2 POST /trade-api/v2/portfolio/events/orders (0%-fee maker post_only=True!)
    req_k = LiveOrderRequest(VenueKind.KALSHI, "KXBTC-TEST", "buy_yes", Fraction(8), Fraction(50, 100), "gtc", post_only=True)
    r2 = router_live.submit_order(req_k, dry_run=False)
    assert r2.accepted is True
    assert posted[-1][0].endswith("/trade-api/v2/portfolio/events/orders")
    assert posted[-1][2]["post_only"] is True and posted[-1][2]["time_in_force"] == "good_till_canceled"
    assert "kalshi-access-signature" in {k.lower() for k in posted[-1][1]}

    # Invalid Kalshi post_only + IOC raises ValueError cleanly!
    with pytest.raises(ValueError):
        router_live.submit_order(
            LiveOrderRequest(VenueKind.KALSHI, "KXBTC-TEST", "buy_yes", Fraction(8), Fraction(50, 100), "ioc", post_only=True),
            dry_run=True,
        )

    # 3C. Coinbase POST /api/v3/brokerage/orders (maker limit_limit_gtc post_only=True!)
    req_cb = LiveOrderRequest(VenueKind.PERP, "BTC-USDC", "buy", Fraction(1, 10_000), Fraction(40_000), "gtc", post_only=True)
    r3 = router_live.submit_order(req_cb, dry_run=False)
    assert r3.accepted is True
    assert posted[-1][0].endswith("/api/v3/brokerage/orders")
    assert posted[-1][2]["order_configuration"]["limit_limit_gtc"]["post_only"] is True
    assert "authorization" in {k.lower() for k in posted[-1][1]}

    # 3D. Collateral regression guard: selling YES at 0.08 locks $0.92 NO collateral/contract!
    # 15 contracts * $0.92 = $13.80 > 25% of $35 ($8.75) -> MUST be rejected by risk controller!
    req_big_no = LiveOrderRequest(VenueKind.PMUS, "btc-updown-1h", "sell_yes", Fraction(15), Fraction(8, 100), "ioc")
    r_big_no = router_live.submit_order(req_big_no, dry_run=True)
    assert r_big_no.accepted is False and "exceeds_max_trade_notional" in r_big_no.status
    # 7 contracts * $0.92 = $6.44 <= $8.75 -> MUST be accepted!
    req_ok_no = LiveOrderRequest(VenueKind.PMUS, "btc-updown-1h", "sell_yes", Fraction(7), Fraction(8, 100), "ioc")
    r_ok_no = router_live.submit_order(req_ok_no, dry_run=True)
    assert r_ok_no.accepted is True and r_ok_no.status == "dry_run_validated"

    # 4. Equity floor kill switch blocks all further orders immediately!
    risk.update_venue_equity(VenueKind.PMUS, Fraction(5))
    risk.update_venue_equity(VenueKind.KALSHI, Fraction(5))
    risk.update_venue_equity(VenueKind.PERP, Fraction(5))
    assert risk.kill_switch_tripped is True
    r_killed = router_live.submit_order(req_pmus, dry_run=False)
    assert r_killed.accepted is False and "kill_switch" in r_killed.status
    client.close()


def test_fast_dual_upper_pruning_kelly_and_velocity_ranking() -> None:
    now_ns = time.monotonic_ns()
    spot = 56_000.0
    sigma = 0.75
    hrs = 1.0
    t_lo = AssetPriceTerms("above", lower=Fraction(55_500), asset="BTC", index_symbol="BRTI")
    t_hi = AssetPriceTerms("above", lower=Fraction(56_500), asset="BTC", index_symbol="BRTI")

    # 1. Efficient cluster where model fair lies strictly inside [bid, ask] -> 0-oracle PRUNED (0 LP solves)!
    b_lo_eff = LiveBookSnapshot(
        VenueKind.PMUS, "above-55500", "ev", "55.5k",
        OrderBookLadder(asks=(PriceLevel(Fraction(95, 100), Fraction(20)),), bids=(PriceLevel(Fraction(50, 100), Fraction(20)),)),
        OrderBookLadder(asks=(PriceLevel(Fraction(96, 100), Fraction(20)),), bids=(PriceLevel(Fraction(49, 100), Fraction(20)),)),
        None, 0, now_ns, True, price_terms=t_lo,
    )
    b_hi_eff = LiveBookSnapshot(
        VenueKind.PMUS, "above-56500", "ev", "56.5k",
        OrderBookLadder(asks=(PriceLevel(Fraction(50, 100), Fraction(20)),), bids=(PriceLevel(Fraction(5, 100), Fraction(20)),)),
        OrderBookLadder(asks=(PriceLevel(Fraction(51, 100), Fraction(20)),), bids=(PriceLevel(Fraction(4, 100), Fraction(20)),)),
        None, 0, now_ns, True, price_terms=t_hi,
    )
    cands_eff, tel_eff = evaluate_unified_opportunities(
        cluster_books=[b_lo_eff, b_hi_eff],
        cluster_id="eff-cluster",
        spot_price=spot,
        sigma_ann=sigma,
        hours_to_expiry=hrs,
        venue_equity={VenueKind.PMUS: Fraction(35)},
        params=PROFILE_CONFIGS[RiskProfile.AGGRESSIVE],
    )
    assert tel_eff["pruned_0_oracle"] is True
    assert tel_eff["exact_lp_invoked"] is False
    # Still generates zero-fee maker MM candidates inside those wide spreads!
    assert any(c.pillar == "tier2_maker_mm" for c in cands_eff)

    # 2. Mispriced cluster (Above 56.5k bid 0.65 > Above 55.5k ask 0.50!) -> NOT pruned -> Tier-1 exact arb ranked #1!
    b_lo_arb = LiveBookSnapshot(
        VenueKind.PMUS, "above-55500", "ev", "55.5k",
        OrderBookLadder(asks=(PriceLevel(Fraction(50, 100), Fraction(20)),), bids=(PriceLevel(Fraction(48, 100), Fraction(20)),)),
        OrderBookLadder(asks=(PriceLevel(Fraction(50, 100), Fraction(20)),), bids=(PriceLevel(Fraction(48, 100), Fraction(20)),)),
        None, 0, now_ns, True, price_terms=t_lo,
    )
    b_hi_arb = LiveBookSnapshot(
        VenueKind.PMUS, "above-56500", "ev", "56.5k",
        OrderBookLadder(asks=(PriceLevel(Fraction(68, 100), Fraction(20)),), bids=(PriceLevel(Fraction(65, 100), Fraction(20)),)),
        OrderBookLadder(asks=(PriceLevel(Fraction(68, 100), Fraction(20)),), bids=(PriceLevel(Fraction(65, 100), Fraction(20)),)),
        None, 0, now_ns, True, price_terms=t_hi,
    )
    cands_arb, tel_arb = evaluate_unified_opportunities(
        cluster_books=[b_lo_arb, b_hi_arb],
        cluster_id="arb-cluster",
        spot_price=spot,
        sigma_ann=sigma,
        hours_to_expiry=hrs,
        venue_equity={VenueKind.PMUS: Fraction(35)},
        params=PROFILE_CONFIGS[RiskProfile.AGGRESSIVE],
    )
    assert tel_arb["pruned_0_oracle"] is False
    assert tel_arb["exact_lp_invoked"] is True
    assert cands_arb[0].pillar == "tier1_exact_arb" and cands_arb[0].tier == 1

    # 3. Fractional Kelly shrinks strictly under OPRA tail stress and never exceeds cap!
    k_calm = kelly_binary_stake_usd(model_prob=0.60, entry_price=0.45, venue_equity_usd=35.0, kelly_fraction=0.35, max_single_trade_fraction=0.25, opra_tail_stress_mult=1.0)
    k_stress = kelly_binary_stake_usd(model_prob=0.60, entry_price=0.45, venue_equity_usd=35.0, kelly_fraction=0.35, max_single_trade_fraction=0.25, opra_tail_stress_mult=2.0)
    assert 0.0 < k_stress < k_calm <= 35.0 * 0.25 + 1e-9


def test_pm_intl_lead_lag_bridge_and_clarification_dedup() -> None:
    def handler(req: httpx.Request) -> httpx.Response:
        if "/books" in str(req.url):
            return httpx.Response(
                200,
                json=[
                    {"asset_id": "tok-liquid", "bids": [{"price": "0.61", "size": "500"}], "asks": [{"price": "0.63", "size": "500"}]},
                    {"asset_id": "tok-wide", "bids": [{"price": "0.40", "size": "10"}], "asks": [{"price": "0.80", "size": "10"}]},
                ],
            )
        if "/market-clarifications" in str(req.url):
            return httpx.Response(
                200,
                json=[{"id": "c-1", "marketId": "m-1", "eventId": "e-1", "content": "Settles on official BRTI 60s average.", "txTimestamp": 1796289000}],
            )
        return httpx.Response(404)

    client = httpx.Client(transport=httpx.MockTransport(handler))
    bridge = PMIntlLeadLagBridge(client=client)
    now_ns = time.monotonic_ns()
    us_book = LiveBookSnapshot(
        VenueKind.KALSHI, "KX-TEST", "ev", "Test event",
        OrderBookLadder(asks=(PriceLevel(Fraction(54, 100), Fraction(20)),), bids=(PriceLevel(Fraction(50, 100), Fraction(20)),)),
        kalshi_fee_adjusted_ladder(OrderBookLadder(asks=(PriceLevel(Fraction(54, 100), Fraction(20)),), bids=(PriceLevel(Fraction(50, 100), Fraction(20)),))),
        None, 0, now_ns, True,
    )
    divs = bridge.detect_divergences(
        [(us_book, "m-1", "tok-liquid"), (us_book, "m-2", "tok-wide")],
        min_edge=Fraction(3, 100),
    )
    assert len(divs) == 1  # Wide PM Intl spread ignored; liquid 0.62 mid vs ~0.557 fee-ask -> +6.3c edge!
    assert divs[0].us_venue is VenueKind.KALSHI
    assert divs[0].recommended_us_side == "buy_yes"
    assert divs[0].pm_intl_executable is False
    assert divs[0].net_edge_after_fees > Fraction(5, 100)

    # First clarification poll yields 1 alert; second identical poll deduplicates to 0!
    a1 = bridge.poll_new_clarifications(["m-1"])
    a2 = bridge.poll_new_clarifications(["m-1"])
    assert len(a1) == 1 and len(a2) == 0
    client.close()
