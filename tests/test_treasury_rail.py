from __future__ import annotations

from datetime import datetime, timedelta, timezone
from decimal import Decimal
import json
from pathlib import Path

import httpx

from semarb.live.auth import CredentialBundle
from semarb.live.treasury_rail import (
    CoinbaseUSDCTreasuryRail,
    TreasuryRailConfig,
    is_valid_evm_address,
    load_treasury_config,
    mask_address,
    rolling_24h_sent_usdc,
)


class _DummyCBSigner:
    algorithm = "EdDSA"

    def auth_headers(self, method: str, host: str, path: str) -> dict[str, str]:
        return {"Authorization": "Bearer dummy"}


def _mock_client(usdc_balance: str = "60.00", send_status: int = 201) -> tuple[httpx.Client, list[dict]]:
    sent_payloads: list[dict] = []

    def handler(request: httpx.Request) -> httpx.Response:
        if request.method == "GET" and request.url.path == "/v2/accounts":
            return httpx.Response(
                200,
                json={"data": [{"id": "acct-usdc-1", "currency": {"code": "USDC"}, "balance": {"amount": usdc_balance}}]},
            )
        if request.method == "POST" and request.url.path == "/v2/accounts/acct-usdc-1/transactions":
            body = json.loads(request.content.decode())
            sent_payloads.append(body)
            if send_status in (200, 201):
                return httpx.Response(send_status, json={"data": {"id": "cb-tx-999", "status": "pending"}})
            return httpx.Response(send_status, text="address not allowlisted")
        return httpx.Response(404)

    return httpx.Client(transport=httpx.MockTransport(handler)), sent_payloads


def test_treasury_rail_validation_reserve_floor_caps_and_live_send(tmp_path: Path) -> None:
    valid_addr = "0x1234567890abcdef1234567890abcdef12345678"
    assert is_valid_evm_address(valid_addr) is True
    assert is_valid_evm_address("0x1234") is False
    assert mask_address(valid_addr) == "0x1234...5678"

    # Load from .env file cleanly
    env_file = tmp_path / ".env"
    env_file.write_text(
        f"KALSHI_USDC_BASE_DEPOSIT_ADDRESS={valid_addr}\n"
        "COINBASE_RESERVE_FLOOR_USDC=20.16\n"
        "TREASURY_MAX_TX_USDC=50.00\n"
        "TREASURY_DAILY_CAP_USDC=80.00\n"
    )
    ledger = tmp_path / "treasury.jsonl"
    cfg = load_treasury_config(env_path=env_file, environ={}, ledger_path=ledger)
    assert cfg.kalshi_usdc_base_address == valid_addr
    assert cfg.validate() == (True, None)

    creds = CredentialBundle(coinbase=_DummyCBSigner())  # type: ignore[arg-type]

    # 1. Dry-run succeeds without broadcasting anything!
    client, sent = _mock_client(usdc_balance="60.00")
    rail = CoinbaseUSDCTreasuryRail(creds, cfg, http_client=client)
    r_dry = rail.send_usdc_to_kalshi("25.00", dry_run=True, idem_key="idem-1")
    assert r_dry.accepted is True and r_dry.dry_run is True and r_dry.status == "dry_run_ready"
    assert sent == []
    assert r_dry.payload_preview["network"] == "base"
    assert r_dry.payload_preview["to"] == "0x1234...5678"

    # 2. Reserve floor blocks draining below $20.16 (60 - 45 = 15 < 20.16!)
    r_floor = rail.send_usdc_to_kalshi("45.00", dry_run=False, idem_key="idem-2")
    assert r_floor.accepted is False and "breaches_coinbase_reserve_floor" in (r_floor.error or "")
    assert sent == []

    # 3. Live send within reserve floor & caps broadcasts exact Base USDC payload and logs to ledger!
    r_live = rail.send_usdc_to_kalshi("30.00", dry_run=False, idem_key="idem-3")
    assert r_live.accepted is True and r_live.dry_run is False and r_live.coinbase_tx_id == "cb-tx-999"
    assert len(sent) == 1
    assert sent[0]["type"] == "send" and sent[0]["currency"] == "USDC" and sent[0]["network"] == "base"
    assert sent[0]["to"] == valid_addr and sent[0]["amount"] == "30.00" and sent[0]["idem"] == "idem-3"
    assert rolling_24h_sent_usdc(ledger) == Decimal("30.00")

    # 4. Daily cap ($80) blocks a second transfer that would push 24h total over $80
    client2, sent2 = _mock_client(usdc_balance="200.00")
    rail2 = CoinbaseUSDCTreasuryRail(creds, cfg, http_client=client2)
    r_cap = rail2.send_usdc_to_kalshi("55.00", dry_run=False, idem_key="idem-4")
    assert r_cap.accepted is False and "exceeds_max_single_transfer" in (r_cap.error or "")
    r_day = rail2.send_usdc_to_kalshi("50.00", dry_run=False, idem_key="idem-5")
    assert r_day.accepted is True  # 30 + 50 = 80 <= 80
    r_over = rail2.send_usdc_to_kalshi("5.00", dry_run=False, idem_key="idem-6")
    assert r_over.accepted is False and "exceeds_24h_daily_cap" in (r_over.error or "")
    assert len(sent2) == 1

    # 5. Missing/invalid address is rejected cleanly
    bad_cfg = TreasuryRailConfig(kalshi_usdc_base_address="", ledger_path=ledger)
    r_bad = CoinbaseUSDCTreasuryRail(creds, bad_cfg, http_client=client2).send_usdc_to_kalshi("10.00", dry_run=True)
    assert r_bad.accepted is False and "invalid_or_missing" in (r_bad.error or "")
