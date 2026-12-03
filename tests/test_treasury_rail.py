from __future__ import annotations

from datetime import datetime, timedelta, timezone
from decimal import Decimal
import fcntl
import json
from pathlib import Path

import httpx
import pytest

from semarb.live.auth import CredentialBundle
from semarb.live.treasury_rail import (
    CoinbaseUSDCTreasuryRail,
    MigrationGuardPolicy,
    TreasuryMigrationBaseline,
    TreasuryRailConfig,
    VenueEquitySnapshot,
    advance_baseline_after_refill,
    evaluate_migration_topup,
    fetch_live_venue_snapshot,
    is_valid_evm_address,
    load_migration_baseline,
    load_treasury_config,
    mask_address,
    rolling_24h_sent_usdc,
    save_migration_baseline,
)

VALID_ADDR = "0x1234567890abcdef1234567890abcdef12345678"


class _DummyCBSigner:
    algorithm = "EdDSA"

    def auth_headers(self, method: str, host: str, path: str) -> dict[str, str]:
        return {"Authorization": "Bearer dummy"}


class _DummyVenueSigner:
    def sign_headers(self, method: str, path: str) -> dict[str, str]:
        return {"X-Dummy-Sig": "ok"}


def _snap(
    *,
    ts: str = "2026-12-03T19:00:00Z",
    k_s0: str = "0.00",
    k_s2: str = "40.00",
    k_m2m: str = "0.00",
    p_cash: str = "150.00",
    p_m2m: str = "0.00",
    p_unsettled: str = "0.00",
    cb_usdc: str = "80.00",
    cb_usd: str = "0.16",
) -> VenueEquitySnapshot:
    s0 = Decimal(k_s0)
    s2 = Decimal(k_s2)
    return VenueEquitySnapshot(
        ts_utc=ts,
        kalshi_s0_cash=s0,
        kalshi_s2_cash=s2,
        kalshi_total_cash=s0 + s2,
        kalshi_open_m2m=Decimal(k_m2m),
        pmus_cash=Decimal(p_cash),
        pmus_open_m2m=Decimal(p_m2m),
        pmus_unsettled_usd=Decimal(p_unsettled),
        coinbase_usdc=Decimal(cb_usdc),
        coinbase_usd=Decimal(cb_usd),
    )


def _mock_client(
    usdc_balance: str = "60.00",
    send_status: int = 201,
    *,
    kalshi_status: int = 200,
    pmus_bal_status: int = 200,
    pmus_pos_status: int = 200,
    cb_acct_status: int = 200,
) -> tuple[httpx.Client, list[dict]]:
    sent_payloads: list[dict] = []

    def handler(request: httpx.Request) -> httpx.Response:
        if request.method == "GET" and request.url.path == "/v2/accounts":
            if cb_acct_status != 200:
                return httpx.Response(cb_acct_status, text="cb err")
            return httpx.Response(
                200,
                json={
                    "data": [
                        {"id": "acct-usdc-1", "currency": {"code": "USDC"}, "balance": {"amount": usdc_balance}},
                        {"id": "acct-usd-1", "currency": {"code": "USD"}, "balance": {"amount": "0.16"}},
                    ]
                },
            )
        if request.method == "POST" and request.url.path == "/v2/accounts/acct-usdc-1/transactions":
            body = json.loads(request.content.decode())
            sent_payloads.append(body)
            if send_status in (200, 201):
                return httpx.Response(send_status, json={"data": {"id": "cb-tx-999", "status": "pending"}})
            return httpx.Response(send_status, text="address not allowlisted")
        if request.method == "GET" and request.url.path == "/trade-api/v2/portfolio/balance":
            if kalshi_status != 200:
                return httpx.Response(kalshi_status, text="rate limited")
            return httpx.Response(
                200,
                json={
                    "balance": 2251,
                    "balance_dollars": "22.51",
                    "portfolio_value_dollars": "3.25",
                    "balance_breakdown": [
                        {"exchange_index": 0, "balance": "0.00"},
                        {"exchange_index": 2, "balance": "22.51"},
                    ],
                },
            )
        if request.method == "GET" and request.url.path == "/v1/account/balances":
            if pmus_bal_status != 200:
                return httpx.Response(pmus_bal_status, text="pmus err")
            return httpx.Response(
                200,
                json={
                    "balances": [
                        {
                            "buyingPower": "167.82",
                            "unsettledFunds": "1.50",
                            "pendingCredit": "0.50",
                            "openOrders": "1.25",
                        }
                    ]
                },
            )
        if request.method == "GET" and request.url.path == "/v1/portfolio/positions":
            if pmus_pos_status != 200:
                return httpx.Response(pmus_pos_status, text="pos err")
            return httpx.Response(
                200,
                json={
                    "positions": {
                        "open-1": {"expired": False, "cashValue": {"value": "4.2000", "currency": "USD"}},
                        "open-2": {"expired": False, "cashValue": "0.80"},
                        "old-exp": {"expired": True, "cashValue": {"value": "99.0000", "currency": "USD"}},
                    }
                },
            )
        return httpx.Response(404)

    return httpx.Client(transport=httpx.MockTransport(handler)), sent_payloads


def _cfg(tmp_path: Path, **overrides) -> TreasuryRailConfig:
    base = dict(
        kalshi_usdc_base_address=VALID_ADDR,
        min_coinbase_reserve_usdc=Decimal("20.16"),
        max_single_transfer_usdc=Decimal("50.00"),
        max_daily_transfer_usdc=Decimal("100.00"),
        ledger_path=tmp_path / "treasury.jsonl",
        state_path=tmp_path / "migration_state.json",
        lock_path=tmp_path / "treasury.lock",
    )
    base.update(overrides)
    return TreasuryRailConfig(**base)


def test_treasury_rail_validation_reserve_floor_caps_and_live_send(tmp_path: Path) -> None:
    assert is_valid_evm_address(VALID_ADDR) is True
    assert is_valid_evm_address("0x1234") is False
    assert mask_address(VALID_ADDR) == "0x1234...5678"

    env_file = tmp_path / ".env"
    env_file.write_text(
        f"KALSHI_USDC_BASE_DEPOSIT_ADDRESS={VALID_ADDR}\n"
        "COINBASE_RESERVE_FLOOR_USDC=20.16\n"
        "TREASURY_MAX_TX_USDC=50.00\n"
        "TREASURY_DAILY_CAP_USDC=80.00\n"
    )
    ledger = tmp_path / "treasury.jsonl"
    cfg = load_treasury_config(env_path=env_file, environ={}, ledger_path=ledger)
    assert cfg.kalshi_usdc_base_address == VALID_ADDR
    assert cfg.validate() == (True, None)

    creds = CredentialBundle(coinbase=_DummyCBSigner())  # type: ignore[arg-type]

    # 1. Dry-run succeeds without broadcasting anything
    client, sent = _mock_client(usdc_balance="60.00")
    rail = CoinbaseUSDCTreasuryRail(creds, cfg, http_client=client)
    r_dry = rail.send_usdc_to_kalshi("25.00", dry_run=True, idem_key="idem-1")
    assert r_dry.accepted is True and r_dry.dry_run is True and r_dry.status == "dry_run_ready"
    assert sent == []
    assert r_dry.payload_preview["network"] == "base"
    assert r_dry.payload_preview["to"] == "0x1234...5678"

    # 2. Reserve floor blocks draining below $20.16
    r_floor = rail.send_usdc_to_kalshi("45.00", dry_run=False, idem_key="idem-2")
    assert r_floor.accepted is False and "breaches_coinbase_reserve_floor" in (r_floor.error or "")
    assert sent == []

    # 3. Live send within reserve floor & caps broadcasts exact Base USDC payload and logs to ledger
    r_live = rail.send_usdc_to_kalshi("30.00", dry_run=False, idem_key="idem-3")
    assert r_live.accepted is True and r_live.dry_run is False and r_live.coinbase_tx_id == "cb-tx-999"
    assert len(sent) == 1
    assert sent[0]["type"] == "send" and sent[0]["currency"] == "USDC" and sent[0]["network"] == "base"
    assert sent[0]["to"] == VALID_ADDR and sent[0]["amount"] == "30.00" and sent[0]["idem"] == "idem-3"
    assert rolling_24h_sent_usdc(ledger) == Decimal("30.00")

    # 4. Daily cap ($80) blocks a second transfer that would push 24h total over $80
    client2, sent2 = _mock_client(usdc_balance="200.00")
    rail2 = CoinbaseUSDCTreasuryRail(creds, cfg, http_client=client2)
    r_cap = rail2.send_usdc_to_kalshi("55.00", dry_run=False, idem_key="idem-4")
    assert r_cap.accepted is False and "exceeds_max_single_transfer" in (r_cap.error or "")
    r_day = rail2.send_usdc_to_kalshi("50.00", dry_run=False, idem_key="idem-5")
    assert r_day.accepted is True
    r_over = rail2.send_usdc_to_kalshi("5.00", dry_run=False, idem_key="idem-6")
    assert r_over.accepted is False and "exceeds_24h_daily_cap" in (r_over.error or "")
    assert len(sent2) == 1

    # 5. Missing/invalid address is rejected cleanly
    bad_cfg = TreasuryRailConfig(kalshi_usdc_base_address="", ledger_path=ledger)
    r_bad = CoinbaseUSDCTreasuryRail(creds, bad_cfg, http_client=client2).send_usdc_to_kalshi("10.00", dry_run=True)
    assert r_bad.accepted is False and "invalid_or_missing" in (r_bad.error or "")


def test_migration_guard_blocks_martingale_trading_loss_and_hwm_drawdown(tmp_path: Path) -> None:
    cfg = _cfg(tmp_path)
    policy = MigrationGuardPolicy()
    base = _snap(k_s2="40.00", p_cash="150.00", cb_usdc="80.00")  # pair = $190
    state = TreasuryMigrationBaseline(baseline=base, high_water_pair_equity=base.trading_pair_equity)

    # Case A: Kalshi loses $25 to the market (PMUS unchanged) -> HARD BLOCKED (never Martingale!)
    loss_snap = _snap(k_s2="15.00", p_cash="150.00", cb_usdc="80.00")
    dec_loss = evaluate_migration_topup(
        current=loss_snap, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_loss.approved is False
    assert dec_loss.action == "block_drawdown"
    assert any("pair_equity_drawdown" in r for r in dec_loss.reasons)

    # Case B: Partial migration + net loss ($25 Kalshi drop, only $18 PMUS gain -> -$7 net loss) -> BLOCKED!
    partial_loss = _snap(k_s2="15.00", p_cash="168.00", cb_usdc="80.00")
    dec_partial = evaluate_migration_topup(
        current=partial_loss, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_partial.approved is False
    assert dec_partial.action == "block_drawdown"

    # Case C: Above baseline, but drew down $8 from peak HWM ($210 -> $202 > $5 max HWM drawdown) -> BLOCKED!
    hwm_state = TreasuryMigrationBaseline(baseline=base, high_water_pair_equity=Decimal("210.00"))
    hwm_drop = _snap(k_s2="15.00", p_cash="187.00", cb_usdc="80.00")  # pair = $202 (above $190 base, -$8 vs HWM)
    dec_hwm = evaluate_migration_topup(
        current=hwm_drop, baseline_state=hwm_state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_hwm.approved is False
    assert dec_hwm.action == "block_drawdown"
    assert any("pair_hwm_drawdown" in r for r in dec_hwm.reasons)


def test_migration_guard_holds_open_m2m_and_prefers_free_shard0_route_first(tmp_path: Path) -> None:
    cfg = _cfg(tmp_path)
    policy = MigrationGuardPolicy(kalshi_low_watermark_usd=Decimal("25.00"), kalshi_target_usd=Decimal("50.00"))
    base = _snap(k_s2="40.00", p_cash="150.00", cb_usdc="80.00")
    state = TreasuryMigrationBaseline(baseline=base, high_water_pair_equity=base.trading_pair_equity)

    # 1. Kalshi S2 cash dropped to $10 only because $28 is in live open contracts -> HOLD!
    in_trade = _snap(k_s2="10.00", k_m2m="28.00", p_cash="152.00", cb_usdc="80.00")
    dec_m2m = evaluate_migration_topup(
        current=in_trade, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_m2m.approved is False
    assert dec_m2m.action == "hold"
    assert any("kalshi_open_m2m_active" in r for r in dec_m2m.reasons)

    # 2. Kalshi S2 is $10, open M2M is $0, and Kalshi S0 has $18 -> route S0 -> S2 FIRST (zero Coinbase tx!)
    s0_avail = _snap(k_s0="18.00", k_s2="10.00", k_m2m="0.00", p_cash="162.00", cb_usdc="80.00")
    dec_s0 = evaluate_migration_topup(
        current=s0_avail, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_s0.approved is True
    assert dec_s0.action == "route_shard0_to_shard2"
    assert dec_s0.recommended_amount_usd == Decimal("18.00")

    # 3. If S0 has $80 (more than shortfall $40), only route the shortfall ($40) to protect S0!
    s0_big = _snap(k_s0="80.00", k_s2="10.00", k_m2m="0.00", p_cash="162.00", cb_usdc="80.00")
    dec_s0_cap = evaluate_migration_topup(
        current=s0_big, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_s0_cap.approved is True
    assert dec_s0_cap.action == "route_shard0_to_shard2"
    assert dec_s0_cap.recommended_amount_usd == Decimal("40.00")


def test_migration_guard_end_to_end_live_refill_baseline_advance_and_cooldown(tmp_path: Path) -> None:
    cfg = _cfg(tmp_path)
    policy = MigrationGuardPolicy(
        kalshi_low_watermark_usd=Decimal("25.00"),
        kalshi_target_usd=Decimal("50.00"),
        min_migration_usd=Decimal("10.00"),
        min_migration_ratio=Decimal("0.90"),
        min_cooldown_minutes=30,
    )
    t0 = datetime(2026, 12, 3, 19, 0, 0, tzinfo=timezone.utc)
    base = _snap(ts="2026-12-03T19:00:00Z", k_s2="40.00", p_cash="150.00", cb_usdc="80.00")
    save_migration_baseline(cfg.state_path, TreasuryMigrationBaseline(baseline=base, high_water_pair_equity=Decimal("190.00")))

    # Kalshi drops $25 (40 -> 15) while PMUS rises $27 (150 -> 177): proven migration + $2 arb profit!
    migrated = _snap(ts="2026-12-03T19:35:00Z", k_s2="15.00", p_cash="177.00", cb_usdc="80.00")
    t1 = t0 + timedelta(minutes=35)

    creds = CredentialBundle(coinbase=_DummyCBSigner())  # type: ignore[arg-type]
    client, sent = _mock_client(usdc_balance="80.00")
    rail = CoinbaseUSDCTreasuryRail(creds, cfg, http_client=client)

    # 1. Dry-run evaluates cleanly, sizes to exact proven migration ($25.00), sends 0 HTTP POSTs
    dec_dry, res_dry = rail.execute_migration_guarded_topup(policy=policy, dry_run=True, snapshot=migrated, now_utc=t1)
    assert dec_dry.approved is True and dec_dry.action == "refill_coinbase_to_kalshi"
    assert dec_dry.recommended_amount_usd == Decimal("25.00")
    assert res_dry is not None and res_dry.dry_run is True and res_dry.accepted is True
    assert sent == []

    # 2. Live execution sends exact $25.00, writes migration_audit to ledger, advances baseline atomically
    dec_live, res_live = rail.execute_migration_guarded_topup(
        policy=policy, dry_run=False, snapshot=migrated, now_utc=t1, idem_key="mig-idem-1"
    )
    assert dec_live.approved is True
    assert res_live is not None and res_live.accepted is True and res_live.coinbase_tx_id == "cb-tx-999"
    assert len(sent) == 1 and sent[0]["amount"] == "25.00" and sent[0]["idem"] == "mig-idem-1"

    ledger_rec = json.loads(cfg.ledger_path.read_text().strip().splitlines()[-1])
    assert ledger_rec["migration_audit"]["action"] == "refill_coinbase_to_kalshi"
    assert ledger_rec["migration_audit"]["recommended_amount_usd"] == "25.00"

    new_state = load_migration_baseline(cfg.state_path)
    assert new_state is not None
    assert new_state.refill_count == 1
    assert new_state.baseline.kalshi_s2_cash == Decimal("40.00")
    assert new_state.baseline.pmus_cash == Decimal("177.00")
    assert new_state.baseline.coinbase_usdc == Decimal("55.00")
    assert new_state.high_water_pair_equity == Decimal("217.00")

    # 3. Immediate retry within 30m cooldown is HELD even if another migration occurred
    migrated_again = _snap(ts="2026-12-03T19:45:00Z", k_s2="15.00", p_cash="203.00", cb_usdc="55.00")
    dec_cd, res_cd = rail.execute_migration_guarded_topup(
        policy=policy, dry_run=False, snapshot=migrated_again, now_utc=t1 + timedelta(minutes=10)
    )
    assert dec_cd.approved is False and dec_cd.action == "hold"
    assert any("cooldown_active" in r for r in dec_cd.reasons)
    assert res_cd is None and len(sent) == 1

    # 4. After cooldown expires, a NET LOSS on Kalshi ($40 -> $15, PMUS flat at $177) is HARD BLOCKED!
    post_refill_loss = _snap(ts="2026-12-03T20:15:00Z", k_s2="15.00", p_cash="177.00", cb_usdc="55.00")
    dec_block, res_block = rail.execute_migration_guarded_topup(
        policy=policy, dry_run=False, snapshot=post_refill_loss, now_utc=t1 + timedelta(minutes=40)
    )
    assert dec_block.approved is False and dec_block.action == "block_drawdown"
    assert res_block is None and len(sent) == 1


def test_migration_guard_caps_by_coinbase_float_and_low_migration_ratio(tmp_path: Path) -> None:
    cfg = _cfg(tmp_path, min_coinbase_reserve_usdc=Decimal("20.00"))
    policy = MigrationGuardPolicy(max_net_drawdown_usd=Decimal("5.00"), min_migration_ratio=Decimal("0.90"))
    base = _snap(k_s2="40.00", p_cash="150.00", cb_usdc="25.00")
    state = TreasuryMigrationBaseline(baseline=base, high_water_pair_equity=base.trading_pair_equity)

    # 1. Ratio too low: Kalshi dropped $25, PMUS only gained $21 (ratio=0.84 < 0.90, within $5 drawdown) -> BLOCKED!
    low_ratio = _snap(k_s2="15.00", p_cash="171.00", cb_usdc="60.00")
    dec_ratio = evaluate_migration_topup(
        current=low_ratio, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_ratio.approved is False and dec_ratio.action == "block_no_migration"
    assert any("migration_ratio_too_low" in r for r in dec_ratio.reasons)

    # 2. Proven migration ($25), but Coinbase only has $25.00 above $20.00 reserve -> sized safely to $5.00!
    small_cb = _snap(k_s2="15.00", p_cash="176.00", cb_usdc="25.00")
    dec_small = evaluate_migration_topup(
        current=small_cb, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_small.approved is True and dec_small.recommended_amount_usd == Decimal("5.00")

    # 3. Coinbase at/below reserve floor -> HOLD cleanly (zero error crash)
    empty_cb = _snap(k_s2="15.00", p_cash="176.00", cb_usdc="20.00")
    dec_empty = evaluate_migration_topup(
        current=empty_cb, baseline_state=state, rail_config=cfg, policy=policy, sent_24h_usdc=Decimal("0")
    )
    assert dec_empty.approved is False and dec_empty.action == "hold"
    assert any("coinbase_float_insufficient" in r for r in dec_empty.reasons)


def test_fetch_live_venue_snapshot_parses_all_venues_and_fails_closed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr("semarb.live.treasury_rail.time.sleep", lambda _: None)
    creds = CredentialBundle(
        kalshi=_DummyVenueSigner(),  # type: ignore[arg-type]
        pmus=_DummyVenueSigner(),  # type: ignore[arg-type]
        coinbase=_DummyCBSigner(),  # type: ignore[arg-type]
    )
    client, _ = _mock_client(usdc_balance="42.50")
    snap = fetch_live_venue_snapshot(creds, http_client=client)
    assert snap.kalshi_s0_cash == Decimal("0.00")
    assert snap.kalshi_s2_cash == Decimal("22.51")
    assert snap.kalshi_open_m2m == Decimal("3.25")
    assert snap.kalshi_equity == Decimal("25.76")
    assert snap.pmus_cash == Decimal("167.82")
    assert snap.pmus_open_m2m == Decimal("5.00")  # {"value": "4.2000"} + "0.80", expired ignored!
    assert snap.pmus_unsettled_usd == Decimal("3.25")  # 1.50 + 0.50 + 1.25 openOrders
    assert snap.pmus_equity == Decimal("176.07")
    assert snap.coinbase_usdc == Decimal("42.50")
    assert snap.coinbase_usd == Decimal("0.16")
    assert snap.total_equity == Decimal("244.49")

    # Transient Kalshi 429 recovers on retry
    calls = {"k": 0}
    base_client, _ = _mock_client(usdc_balance="42.50")

    def flaky_handler(request: httpx.Request) -> httpx.Response:
        if request.url.path == "/trade-api/v2/portfolio/balance":
            calls["k"] += 1
            if calls["k"] == 1:
                return httpx.Response(429, text="slow down")
        return base_client._transport.handle_request(request)  # type: ignore[union-attr]

    flaky_client = httpx.Client(transport=httpx.MockTransport(flaky_handler))
    snap_retry = fetch_live_venue_snapshot(creds, http_client=flaky_client)
    assert calls["k"] == 2 and snap_retry.kalshi_s2_cash == Decimal("22.51")

    # Fail-closed on ANY single endpoint error (persistent 429 / 500)
    for bad_kw in (
        {"kalshi_status": 429},
        {"pmus_bal_status": 500},
        {"pmus_pos_status": 503},
        {"cb_acct_status": 500},
    ):
        bad_client, _ = _mock_client(**bad_kw)
        with pytest.raises(RuntimeError, match="snapshot_incomplete"):
            fetch_live_venue_snapshot(creds, http_client=bad_client)


def test_exclusive_lock_blocks_concurrent_live_migration_send(tmp_path: Path) -> None:
    cfg = _cfg(tmp_path)
    policy = MigrationGuardPolicy()
    base = _snap(k_s2="40.00", p_cash="150.00", cb_usdc="80.00")
    save_migration_baseline(cfg.state_path, TreasuryMigrationBaseline(baseline=base, high_water_pair_equity=base.trading_pair_equity))
    migrated = _snap(k_s2="15.00", p_cash="177.00", cb_usdc="80.00")

    creds = CredentialBundle(coinbase=_DummyCBSigner())  # type: ignore[arg-type]
    client, sent = _mock_client(usdc_balance="80.00")
    rail = CoinbaseUSDCTreasuryRail(creds, cfg, http_client=client)

    # Simulate another process holding the OS treasury lock
    cfg.lock_path.parent.mkdir(parents=True, exist_ok=True)
    with cfg.lock_path.open("a+") as holder:
        fcntl.flock(holder.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        try:
            with pytest.raises(RuntimeError, match="treasury_lock_busy"):
                rail.execute_migration_guarded_topup(policy=policy, dry_run=False, snapshot=migrated)
        finally:
            fcntl.flock(holder.fileno(), fcntl.LOCK_UN)
    assert sent == []
