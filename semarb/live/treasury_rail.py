"""Coinbase USDC -> Kalshi Base Treasury Rail (Hub-and-Spoke Automated Top-Up).

Sanctioned, compliance-respecting programmatic USDC funding rail:
  1. Reads destination `KALSHI_USDC_BASE_DEPOSIT_ADDRESS` from `.env` (gitignored, never committed).
  2. Authenticates to Coinbase v2 Wallet API (`api.coinbase.com/v2/accounts`) via our existing
     Coinbase Developer Platform (CDP) JWT signer (`CoinbaseCDPSigner`).
  3. Sends USDC on the **Base** network (`$0` Coinbase fee, ~1-3 min settlement) via
     `POST /v2/accounts/{usdc_account_id}/transactions` (`type="send"`, `network="base"`)
     with a deterministic idempotency key (`idem`).
  4. Optionally polls Kalshi balances until credited and routes fresh USD internally from
     Shard 0 (Default) -> Shard 2 (Crypto) via `transfer_kalshi_shard`.

HARD SAFETY GUARDRAILS:
  - `dry_run=True` by default; live broadcast requires explicit dual opt-in (`--execute --confirm-usdc-transfer`).
  - Strict EVM address validation (`0x` + 40 hex chars) — refuses empty, malformed, or unconfigured addresses.
  - Hard Coinbase USDC reserve floor (`$20.16` default) so operational reserve is never accidentally drained.
  - Per-transfer cap (`$50.00` default) and rolling 24h daily cap (`$100.00` default) persisted to
    `data/treasury_transfers.jsonl`.
  - Never prints or logs secret keys; masks destination address in summaries (`0x1234...abcd`).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from decimal import Decimal, InvalidOperation
import json
import os
from pathlib import Path
import re
import time
from typing import Any, Mapping
import uuid

import httpx

from semarb.live.auth import CredentialBundle, _parse_dotenv, load_credentials

_EVM_ADDR_RE = re.compile(r"^0x[0-9a-fA-F]{40}$")
_SUPPORTED_NETWORKS = frozenset({"base", "solana"})
_DEFAULT_ENV_PATH = Path("/Users/owenwassmer/dev/semarb/.env")
_DEFAULT_LEDGER_PATH = Path("/Users/owenwassmer/dev/semarb/data/treasury_transfers.jsonl")
_COINBASE_HOST = "api.coinbase.com"
_COINBASE_BASE = f"https://{_COINBASE_HOST}"


def is_valid_evm_address(addr: str) -> bool:
    return bool(_EVM_ADDR_RE.match(addr.strip()))


def mask_address(addr: str) -> str:
    s = addr.strip()
    if len(s) <= 12:
        return "<invalid>"
    return f"{s[:6]}...{s[-4:]}"


def _dec(val: Any) -> Decimal:
    try:
        return Decimal(str(val).strip())
    except (InvalidOperation, ValueError, TypeError):
        return Decimal("0")


@dataclass(frozen=True)
class TreasuryRailConfig:
    kalshi_usdc_base_address: str
    network: str = "base"
    min_coinbase_reserve_usdc: Decimal = Decimal("20.16")
    max_single_transfer_usdc: Decimal = Decimal("50.00")
    max_daily_transfer_usdc: Decimal = Decimal("100.00")
    min_transfer_usdc: Decimal = Decimal("1.00")
    ledger_path: Path = _DEFAULT_LEDGER_PATH

    def validate(self) -> tuple[bool, str | None]:
        if self.network not in _SUPPORTED_NETWORKS:
            return False, f"unsupported_network:{self.network}"
        if self.network == "base" and not is_valid_evm_address(self.kalshi_usdc_base_address):
            return False, "invalid_or_missing_kalshi_usdc_base_address"
        if self.min_coinbase_reserve_usdc < Decimal("0"):
            return False, "negative_reserve_floor"
        if self.max_single_transfer_usdc <= Decimal("0") or self.max_daily_transfer_usdc <= Decimal("0"):
            return False, "non_positive_transfer_cap"
        return True, None


def load_treasury_config(
    *,
    env_path: Path = _DEFAULT_ENV_PATH,
    environ: Mapping[str, str] | None = None,
    ledger_path: Path = _DEFAULT_LEDGER_PATH,
) -> TreasuryRailConfig:
    merged: dict[str, str] = {}
    try:
        merged.update(_parse_dotenv(env_path))
    except PermissionError:
        pass
    merged.update(os.environ if environ is None else environ)

    addr = merged.get("KALSHI_USDC_BASE_DEPOSIT_ADDRESS", "").strip()
    network = (merged.get("TREASURY_NETWORK", "base").strip().lower() or "base")
    reserve = _dec(merged.get("COINBASE_RESERVE_FLOOR_USDC", "20.16"))
    max_tx = _dec(merged.get("TREASURY_MAX_TX_USDC", "50.00"))
    max_day = _dec(merged.get("TREASURY_DAILY_CAP_USDC", "100.00"))
    return TreasuryRailConfig(
        kalshi_usdc_base_address=addr,
        network=network,
        min_coinbase_reserve_usdc=reserve,
        max_single_transfer_usdc=max_tx,
        max_daily_transfer_usdc=max_day,
        ledger_path=ledger_path,
    )


def rolling_24h_sent_usdc(ledger_path: Path, *, now_utc: datetime | None = None) -> Decimal:
    """Sum live-broadcast USDC transfers within the trailing 24 hours from the local JSONL ledger."""
    if not ledger_path.exists():
        return Decimal("0")
    ref = now_utc or datetime.now(timezone.utc)
    cutoff = ref - timedelta(hours=24)
    total = Decimal("0")
    for raw in ledger_path.read_text(errors="ignore").splitlines():
        raw = raw.strip()
        if not raw:
            continue
        try:
            rec = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if rec.get("dry_run") or not rec.get("accepted"):
            continue
        ts_s = str(rec.get("ts_utc") or "")
        try:
            ts = datetime.fromisoformat(ts_s.replace("Z", "+00:00"))
        except ValueError:
            continue
        if ts >= cutoff:
            total += _dec(rec.get("amount_usdc", "0"))
    return total


def _append_ledger(ledger_path: Path, record: dict[str, Any]) -> None:
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    with ledger_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record) + "\n")


@dataclass(frozen=True)
class TreasuryTransferResult:
    accepted: bool
    dry_run: bool
    status: str
    amount_usdc: Decimal
    network: str
    destination_masked: str
    idem_key: str
    coinbase_usdc_before: Decimal
    coinbase_tx_id: str | None = None
    error: str | None = None
    payload_preview: dict[str, Any] | None = None


class CoinbaseUSDCTreasuryRail:
    """Safe, allowlist-enforced Coinbase v2 USDC -> Kalshi Base top-up client."""

    def __init__(
        self,
        creds: CredentialBundle,
        config: TreasuryRailConfig,
        *,
        http_client: httpx.Client | None = None,
    ) -> None:
        self.creds = creds
        self.config = config
        self._owns_http = http_client is None
        self.http = http_client or httpx.Client(timeout=15.0)

    def close(self) -> None:
        if self._owns_http:
            self.http.close()

    def get_coinbase_usdc_account(self) -> tuple[str, Decimal]:
        """Return `(account_id, available_usdc_amount)` from Coinbase v2 `/v2/accounts`."""
        if self.creds.coinbase is None:
            raise RuntimeError("Coinbase CDP credentials not loaded")
        path = "/v2/accounts"
        hdrs = self.creds.coinbase.auth_headers("GET", _COINBASE_HOST, path)
        resp = self.http.get(f"{_COINBASE_BASE}{path}", headers=hdrs)
        resp.raise_for_status()
        for acct in resp.json().get("data") or []:
            cur = acct.get("currency")
            code = cur.get("code") if isinstance(cur, dict) else cur
            if code == "USDC":
                acct_id = str(acct.get("id") or "")
                bal = acct.get("balance") or {}
                amt = _dec(bal.get("amount", "0"))
                if acct_id:
                    return acct_id, amt
        raise RuntimeError("No USDC wallet account found on Coinbase v2")

    def check_preflight(
        self,
        *,
        amount_usdc: Decimal,
        coinbase_usdc_balance: Decimal,
        sent_24h_usdc: Decimal,
    ) -> tuple[bool, str | None]:
        ok_cfg, err_cfg = self.config.validate()
        if not ok_cfg:
            return False, err_cfg
        if amount_usdc < self.config.min_transfer_usdc:
            return False, f"below_min_transfer:{amount_usdc}<{self.config.min_transfer_usdc}"
        if amount_usdc > self.config.max_single_transfer_usdc:
            return False, f"exceeds_max_single_transfer:{amount_usdc}>{self.config.max_single_transfer_usdc}"
        if sent_24h_usdc + amount_usdc > self.config.max_daily_transfer_usdc:
            return False, f"exceeds_24h_daily_cap:{sent_24h_usdc + amount_usdc}>{self.config.max_daily_transfer_usdc}"
        remaining_after = coinbase_usdc_balance - amount_usdc
        if remaining_after < self.config.min_coinbase_reserve_usdc:
            return (
                False,
                f"breaches_coinbase_reserve_floor:{remaining_after:.2f}<{self.config.min_coinbase_reserve_usdc:.2f}",
            )
        return True, None

    def send_usdc_to_kalshi(
        self,
        amount_usdc: Decimal | float | str,
        *,
        dry_run: bool = True,
        idem_key: str | None = None,
        description: str = "SemArb Kalshi USDC Base top-up",
    ) -> TreasuryTransferResult:
        amt = _dec(amount_usdc).quantize(Decimal("0.01"))
        idem = idem_key or str(uuid.uuid4())
        masked = mask_address(self.config.kalshi_usdc_base_address)

        acct_id, cb_bal = self.get_coinbase_usdc_account()
        sent_24h = rolling_24h_sent_usdc(self.config.ledger_path)
        ok, err = self.check_preflight(
            amount_usdc=amt,
            coinbase_usdc_balance=cb_bal,
            sent_24h_usdc=sent_24h,
        )
        if not ok:
            return TreasuryTransferResult(
                accepted=False,
                dry_run=dry_run,
                status="rejected_preflight",
                amount_usdc=amt,
                network=self.config.network,
                destination_masked=masked,
                idem_key=idem,
                coinbase_usdc_before=cb_bal,
                error=err,
            )

        payload: dict[str, Any] = {
            "type": "send",
            "to": self.config.kalshi_usdc_base_address.strip(),
            "amount": f"{amt:.2f}",
            "currency": "USDC",
            "network": self.config.network,
            "idem": idem,
            "description": description,
        }

        if dry_run:
            preview = {**payload, "to": masked}
            return TreasuryTransferResult(
                accepted=True,
                dry_run=True,
                status="dry_run_ready",
                amount_usdc=amt,
                network=self.config.network,
                destination_masked=masked,
                idem_key=idem,
                coinbase_usdc_before=cb_bal,
                payload_preview=preview,
            )

        if self.creds.coinbase is None:
            return TreasuryTransferResult(
                accepted=False,
                dry_run=False,
                status="rejected_no_creds",
                amount_usdc=amt,
                network=self.config.network,
                destination_masked=masked,
                idem_key=idem,
                coinbase_usdc_before=cb_bal,
                error="Coinbase CDP signer missing",
            )

        path = f"/v2/accounts/{acct_id}/transactions"
        hdrs = {
            **self.creds.coinbase.auth_headers("POST", _COINBASE_HOST, path),
            "Content-Type": "application/json",
        }
        resp = self.http.post(f"{_COINBASE_BASE}{path}", headers=hdrs, json=payload)
        now_iso = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        if resp.status_code in (200, 201):
            data = (resp.json() or {}).get("data") or {}
            tx_id = str(data.get("id") or "") or None
            _append_ledger(
                self.config.ledger_path,
                {
                    "ts_utc": now_iso,
                    "dry_run": False,
                    "accepted": True,
                    "amount_usdc": f"{amt:.2f}",
                    "network": self.config.network,
                    "destination_masked": masked,
                    "idem_key": idem,
                    "coinbase_tx_id": tx_id,
                    "coinbase_usdc_before": f"{cb_bal:.2f}",
                },
            )
            return TreasuryTransferResult(
                accepted=True,
                dry_run=False,
                status="live_submitted",
                amount_usdc=amt,
                network=self.config.network,
                destination_masked=masked,
                idem_key=idem,
                coinbase_usdc_before=cb_bal,
                coinbase_tx_id=tx_id,
            )

        err_msg = f"http_{resp.status_code}:{resp.text[:240]}"
        _append_ledger(
            self.config.ledger_path,
            {
                "ts_utc": now_iso,
                "dry_run": False,
                "accepted": False,
                "amount_usdc": f"{amt:.2f}",
                "network": self.config.network,
                "destination_masked": masked,
                "idem_key": idem,
                "error": err_msg,
            },
        )
        return TreasuryTransferResult(
            accepted=False,
            dry_run=False,
            status="rejected_exchange",
            amount_usdc=amt,
            network=self.config.network,
            destination_masked=masked,
            idem_key=idem,
            coinbase_usdc_before=cb_bal,
            error=err_msg,
        )


def _main() -> None:
    parser = argparse.ArgumentParser(description="Coinbase USDC -> Kalshi Base Treasury Rail (dry-run by default)")
    parser.add_argument("--amount-usdc", type=str, required=True, help="Amount of USDC to send (e.g. 25.00)")
    parser.add_argument("--reserve-floor-usdc", type=str, default=None, help="Override Coinbase USDC reserve floor (default 20.16)")
    parser.add_argument("--execute", action="store_true", help="Arm live Coinbase USDC send (requires --confirm-usdc-transfer)")
    parser.add_argument("--confirm-usdc-transfer", action="store_true", help="Second safety opt-in for live USDC broadcast")
    parser.add_argument("--wait-and-route-shard2", action="store_true", help="After live send, poll Kalshi up to 4 min and route credited S0 -> S2")
    args = parser.parse_args()

    cfg = load_treasury_config()
    if args.reserve_floor_usdc is not None:
        cfg = TreasuryRailConfig(
            kalshi_usdc_base_address=cfg.kalshi_usdc_base_address,
            network=cfg.network,
            min_coinbase_reserve_usdc=_dec(args.reserve_floor_usdc),
            max_single_transfer_usdc=cfg.max_single_transfer_usdc,
            max_daily_transfer_usdc=cfg.max_daily_transfer_usdc,
            min_transfer_usdc=cfg.min_transfer_usdc,
            ledger_path=cfg.ledger_path,
        )

    dry_run = not (args.execute and args.confirm_usdc_transfer)
    creds = load_credentials()
    rail = CoinbaseUSDCTreasuryRail(creds, cfg)
    try:
        res = rail.send_usdc_to_kalshi(args.amount_usdc, dry_run=dry_run)
        print(
            json.dumps(
                {
                    "accepted": res.accepted,
                    "dry_run": res.dry_run,
                    "status": res.status,
                    "amount_usdc": str(res.amount_usdc),
                    "network": res.network,
                    "destination_masked": res.destination_masked,
                    "coinbase_usdc_before": str(res.coinbase_usdc_before),
                    "coinbase_tx_id": res.coinbase_tx_id,
                    "error": res.error,
                    "payload_preview": res.payload_preview,
                },
                indent=2,
            )
        )
        if res.accepted and not res.dry_run and args.wait_and_route_shard2:
            from fractions import Fraction
            from semarb.dynamic.dated_filtration import VenueKind
            from semarb.live.auth import ExecutionMode
            from semarb.live.executors import LIVE_ARM_TOKEN, LiveRiskController, UnifiedExecutionRouter

            live_creds = load_credentials(execution_mode=ExecutionMode.LIVE_ARMED)
            risk = LiveRiskController({VenueKind.KALSHI: Fraction(100)})
            router = UnifiedExecutionRouter(
                live_creds,
                risk,
                execution_mode=ExecutionMode.LIVE_ARMED,
                arm_token=LIVE_ARM_TOKEN,
            )
            try:
                router.sync_live_balances()
                s0_before = float(router.kalshi_shard_balances.get(0, Fraction(0)))
                print(f"[treasury] Polling Kalshi Shard 0 (before=${s0_before:.2f}) up to 240s...")
                for _ in range(24):
                    time.sleep(10)
                    router.sync_live_balances()
                    s0_now = float(router.kalshi_shard_balances.get(0, Fraction(0)))
                    s2_now = float(router.kalshi_shard_balances.get(2, Fraction(0)))
                    delta = s0_now - s0_before
                    print(f"[treasury] Kalshi S0=${s0_now:.2f} (dS0={delta:+.2f}) | S2=${s2_now:.2f}")
                    if delta >= float(res.amount_usdc) * 0.90:
                        ok_tr = router.transfer_kalshi_shard(
                            round(delta, 2),
                            source_shard=0,
                            destination_shard=2,
                            dry_run=False,
                        )
                        print(f"[treasury] Auto-route S0 -> S2 (${delta:.2f}): ok={ok_tr}")
                        break
            finally:
                router.close()
    finally:
        rail.close()


if __name__ == "__main__":
    _main()
