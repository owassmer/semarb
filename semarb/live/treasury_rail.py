"""Coinbase USDC -> Kalshi Base Treasury Rail & Wave 31C Migration-Only Guard.

Sanctioned, compliance-respecting programmatic USDC funding rail:
  1. Reads destination `KALSHI_USDC_BASE_DEPOSIT_ADDRESS` from `.env` (gitignored, never committed).
  2. Authenticates to Coinbase v2 Wallet API (`api.coinbase.com/v2/accounts`) via our existing
     Coinbase Developer Platform (CDP) JWT signer (`CoinbaseCDPSigner`).
  3. Sends USDC on the **Base** network (`$0` Coinbase fee, ~20-25s live settlement) via
     `POST /v2/accounts/{usdc_account_id}/transactions` (`type="send"`, `network="base"`)
     with a deterministic idempotency key (`idem`).
  4. Optionally polls Kalshi balances until credited and routes fresh USD internally from
     Shard 0 (Default) -> Shard 2 (Crypto) via `UnifiedExecutionRouter.transfer_kalshi_shard`.

WAVE 31C — ANTI-MARTINGALE MIGRATION-ONLY GUARD:
  Automated top-ups from Coinbase -> Kalshi S2 MUST NEVER feed net trading losses.
  `evaluate_migration_topup()` enforces 9 fail-closed invariants before approving any refill:
    1. Persisted baseline exists (`data/treasury_migration_state.json`).
    2. Cooldown elapsed since last live refill (default 30m) + OS `flock` single-flight lock.
    3. Kalshi Shard 2 free cash is below `kalshi_low_watermark_usd` (default $25).
    4. Kalshi capital is not merely locked in live open contracts (`kalshi_open_m2m` & `kalshi_equity` check).
    5. Free internal Shard 0 -> Shard 2 routing is checked FIRST before touching Coinbase.
    6. Anti-Martingale portfolio integrity: neither trading-pair equity (`Kalshi + PMUS`) nor
       total equity nor high-water pair equity has breached drawdown limits.
    7. Proven `Kalshi -> PMUS` migration conservation: Kalshi equity dropped by `>= min_migration_usd`
       AND PMUS equity rose by `>= min_migration_ratio * kalshi_equity_drop` (default 90%).
    8. Non-inflating sizing: refill amount is capped at `min(kalshi_drop, pmus_gain, target_shortfall,
       coinbase_above_reserve, max_single_tx, remaining_24h_cap)`.
    9. Full rail preflight (`dry_run=True` default; live broadcast requires `--execute --confirm-usdc-transfer`).

HARD SAFETY GUARDRAILS:
  - Never prints or logs secret keys; masks destination address in summaries (`0x1234...abcd`).
  - Fail-closed live 3-venue snapshot: any non-200 or malformed response from Kalshi, PMUS
    balances/positions, or Coinbase aborts before any decision or transfer.
"""

from __future__ import annotations

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from decimal import Decimal, InvalidOperation, ROUND_DOWN
import fcntl
import json
import os
from pathlib import Path
import re
import time
from typing import Any, Iterator, Mapping
import uuid

import httpx

from semarb.live.auth import CredentialBundle, _parse_dotenv, load_credentials

_EVM_ADDR_RE = re.compile(r"^0x[0-9a-fA-F]{40}$")
_SUPPORTED_NETWORKS = frozenset({"base", "solana"})
_DEFAULT_ENV_PATH = Path("/Users/owenwassmer/dev/semarb/.env")
_DEFAULT_LEDGER_PATH = Path("/Users/owenwassmer/dev/semarb/data/treasury_transfers.jsonl")
_DEFAULT_STATE_PATH = Path("/Users/owenwassmer/dev/semarb/data/treasury_migration_state.json")
_DEFAULT_LOCK_PATH = Path("/Users/owenwassmer/dev/semarb/data/treasury_rail.lock")
_COINBASE_HOST = "api.coinbase.com"
_COINBASE_BASE = f"https://{_COINBASE_HOST}"
_KALSHI_BASE = "https://api.elections.kalshi.com"
_PMUS_BASE = "https://api.polymarket.us"
_USER_AGENT = "SemArb-TreasuryRail/31C"
_CENT = Decimal("0.01")


def is_valid_evm_address(addr: str) -> bool:
    return bool(_EVM_ADDR_RE.match(addr.strip()))


def mask_address(addr: str) -> str:
    s = addr.strip()
    if len(s) <= 12:
        return "<invalid>"
    return f"{s[:6]}...{s[-4:]}"


def _dec(val: Any) -> Decimal:
    if isinstance(val, Mapping) and "value" in val:
        val = val["value"]
    try:
        return Decimal(str(val).strip())
    except (InvalidOperation, ValueError, TypeError):
        return Decimal("0")


def _get_with_429_retry(
    client: httpx.Client,
    url: str,
    headers_fn: Any,
    *,
    max_attempts: int = 3,
    base_backoff_s: float = 0.7,
) -> httpx.Response:
    """GET with fresh-signature backoff on HTTP 429 only; fails closed if retries exhaust."""
    resp: httpx.Response | None = None
    for attempt in range(max_attempts):
        resp = client.get(url, headers=headers_fn())
        if resp.status_code != 429 or attempt + 1 >= max_attempts:
            return resp
        time.sleep(base_backoff_s * (attempt + 1))
    assert resp is not None
    return resp


def _q2(val: Decimal) -> Decimal:
    return val.quantize(_CENT, rounding=ROUND_DOWN)


def _now_iso(now_utc: datetime | None = None) -> str:
    ref = now_utc or datetime.now(timezone.utc)
    return ref.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _parse_iso(ts_s: str | None) -> datetime | None:
    if not ts_s:
        return None
    try:
        return datetime.fromisoformat(str(ts_s).replace("Z", "+00:00"))
    except ValueError:
        return None


@contextmanager
def _exclusive_treasury_lock(lock_path: Path) -> Iterator[None]:
    """Fail-closed non-blocking OS flock preventing concurrent treasury sends."""
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    fh = lock_path.open("a+", encoding="utf-8")
    try:
        try:
            fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise RuntimeError(f"treasury_lock_busy:{lock_path}") from exc
        fh.seek(0)
        fh.truncate()
        fh.write(f"pid={os.getpid()} ts={_now_iso()}\n")
        fh.flush()
        yield
    finally:
        try:
            fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
        finally:
            fh.close()


@dataclass(frozen=True)
class TreasuryRailConfig:
    kalshi_usdc_base_address: str
    network: str = "base"
    min_coinbase_reserve_usdc: Decimal = Decimal("20.16")
    max_single_transfer_usdc: Decimal = Decimal("50.00")
    max_daily_transfer_usdc: Decimal = Decimal("100.00")
    min_transfer_usdc: Decimal = Decimal("1.00")
    ledger_path: Path = _DEFAULT_LEDGER_PATH
    state_path: Path = _DEFAULT_STATE_PATH
    lock_path: Path = _DEFAULT_LOCK_PATH

    def validate(self) -> tuple[bool, str | None]:
        if self.network not in _SUPPORTED_NETWORKS:
            return False, f"unsupported_network:{self.network}"
        if self.network == "base" and not is_valid_evm_address(self.kalshi_usdc_base_address):
            return False, "invalid_or_missing_kalshi_usdc_base_address"
        if self.min_coinbase_reserve_usdc < Decimal("0"):
            return False, "negative_reserve_floor"
        if self.max_single_transfer_usdc <= Decimal("0") or self.max_daily_transfer_usdc <= Decimal("0"):
            return False, "non_positive_transfer_cap"
        if self.min_transfer_usdc <= Decimal("0"):
            return False, "non_positive_min_transfer"
        return True, None


def load_treasury_config(
    *,
    env_path: Path = _DEFAULT_ENV_PATH,
    environ: Mapping[str, str] | None = None,
    ledger_path: Path = _DEFAULT_LEDGER_PATH,
    state_path: Path = _DEFAULT_STATE_PATH,
    lock_path: Path = _DEFAULT_LOCK_PATH,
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
        state_path=state_path,
        lock_path=lock_path,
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
        ts = _parse_iso(str(rec.get("ts_utc") or ""))
        if ts is None:
            continue
        if ts >= cutoff:
            total += _dec(rec.get("amount_usdc", "0"))
    return total


def _append_ledger(ledger_path: Path, record: dict[str, Any]) -> None:
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    with ledger_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record) + "\n")


# ---------------------------------------------------------------------------
# Wave 31C: Multi-Venue Equity Snapshot & Anti-Martingale Migration Guard
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class VenueEquitySnapshot:
    """Authoritative fail-closed 3-venue balance + open-M2M snapshot."""

    ts_utc: str
    kalshi_s0_cash: Decimal
    kalshi_s2_cash: Decimal
    kalshi_total_cash: Decimal
    kalshi_open_m2m: Decimal
    pmus_cash: Decimal
    pmus_open_m2m: Decimal
    pmus_unsettled_usd: Decimal
    coinbase_usdc: Decimal
    coinbase_usd: Decimal

    @property
    def kalshi_equity(self) -> Decimal:
        return self.kalshi_total_cash + self.kalshi_open_m2m

    @property
    def pmus_equity(self) -> Decimal:
        return self.pmus_cash + self.pmus_open_m2m + self.pmus_unsettled_usd

    @property
    def coinbase_equity(self) -> Decimal:
        return self.coinbase_usdc + self.coinbase_usd

    @property
    def trading_pair_equity(self) -> Decimal:
        return self.kalshi_equity + self.pmus_equity

    @property
    def total_equity(self) -> Decimal:
        return self.kalshi_equity + self.pmus_equity + self.coinbase_equity

    @property
    def kalshi_share_of_pair(self) -> Decimal:
        pair = self.trading_pair_equity
        if pair <= Decimal("0"):
            return Decimal("0")
        return (self.kalshi_equity / pair).quantize(Decimal("0.0001"), rounding=ROUND_DOWN)

    def to_dict(self) -> dict[str, Any]:
        return {
            "ts_utc": self.ts_utc,
            "kalshi_s0_cash": f"{self.kalshi_s0_cash:.4f}",
            "kalshi_s2_cash": f"{self.kalshi_s2_cash:.4f}",
            "kalshi_total_cash": f"{self.kalshi_total_cash:.4f}",
            "kalshi_open_m2m": f"{self.kalshi_open_m2m:.4f}",
            "kalshi_equity": f"{self.kalshi_equity:.4f}",
            "pmus_cash": f"{self.pmus_cash:.4f}",
            "pmus_open_m2m": f"{self.pmus_open_m2m:.4f}",
            "pmus_unsettled_usd": f"{self.pmus_unsettled_usd:.4f}",
            "pmus_equity": f"{self.pmus_equity:.4f}",
            "coinbase_usdc": f"{self.coinbase_usdc:.6f}",
            "coinbase_usd": f"{self.coinbase_usd:.4f}",
            "coinbase_equity": f"{self.coinbase_equity:.4f}",
            "trading_pair_equity": f"{self.trading_pair_equity:.4f}",
            "total_equity": f"{self.total_equity:.4f}",
            "kalshi_share_of_pair": f"{self.kalshi_share_of_pair:.4f}",
        }

    @classmethod
    def from_dict(cls, raw: Mapping[str, Any]) -> VenueEquitySnapshot:
        return cls(
            ts_utc=str(raw.get("ts_utc") or ""),
            kalshi_s0_cash=_dec(raw.get("kalshi_s0_cash", "0")),
            kalshi_s2_cash=_dec(raw.get("kalshi_s2_cash", "0")),
            kalshi_total_cash=_dec(raw.get("kalshi_total_cash", "0")),
            kalshi_open_m2m=_dec(raw.get("kalshi_open_m2m", "0")),
            pmus_cash=_dec(raw.get("pmus_cash", "0")),
            pmus_open_m2m=_dec(raw.get("pmus_open_m2m", "0")),
            pmus_unsettled_usd=_dec(raw.get("pmus_unsettled_usd", "0")),
            coinbase_usdc=_dec(raw.get("coinbase_usdc", "0")),
            coinbase_usd=_dec(raw.get("coinbase_usd", "0")),
        )


@dataclass(frozen=True)
class TreasuryMigrationBaseline:
    """Persisted baseline and high-water equity watermark for anti-martingale verification."""

    baseline: VenueEquitySnapshot
    high_water_pair_equity: Decimal
    last_refill_ts_utc: str | None = None
    refill_count: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": 1,
            "baseline": self.baseline.to_dict(),
            "high_water_pair_equity": f"{self.high_water_pair_equity:.4f}",
            "last_refill_ts_utc": self.last_refill_ts_utc,
            "refill_count": int(self.refill_count),
        }

    @classmethod
    def from_dict(cls, raw: Mapping[str, Any]) -> TreasuryMigrationBaseline:
        snap = VenueEquitySnapshot.from_dict(raw["baseline"])
        hwm = _dec(raw.get("high_water_pair_equity", snap.trading_pair_equity))
        return cls(
            baseline=snap,
            high_water_pair_equity=max(hwm, snap.trading_pair_equity),
            last_refill_ts_utc=raw.get("last_refill_ts_utc"),
            refill_count=int(raw.get("refill_count") or 0),
        )


def load_migration_baseline(state_path: Path) -> TreasuryMigrationBaseline | None:
    if not state_path.exists():
        return None
    try:
        raw = json.loads(state_path.read_text(encoding="utf-8"))
        if not isinstance(raw, dict) or not isinstance(raw.get("baseline"), dict):
            return None
        return TreasuryMigrationBaseline.from_dict(raw)
    except (OSError, json.JSONDecodeError, KeyError, TypeError, ValueError):
        return None


def save_migration_baseline(state_path: Path, state: TreasuryMigrationBaseline) -> None:
    """Atomic temp-file + rename persistence so crashes never corrupt baseline state."""
    state_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = state_path.with_suffix(state_path.suffix + f".tmp.{os.getpid()}")
    tmp.write_text(json.dumps(state.to_dict(), indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, state_path)


def advance_baseline_after_refill(
    state: TreasuryMigrationBaseline,
    snapshot_before: VenueEquitySnapshot,
    amount_usdc: Decimal,
    *,
    now_utc: datetime | None = None,
) -> TreasuryMigrationBaseline:
    """Advance baseline & HWM cleanly after a confirmed Coinbase -> Kalshi S2 refill.

    Crucial accounting invariant:
      - `amount_usdc` moved from Coinbase -> Kalshi S2, so new Kalshi S2 baseline increases
        by `+amount_usdc` and Coinbase USDC baseline decreases by `-amount_usdc`.
      - `high_water_pair_equity` shifts up by `+amount_usdc` relative to the current pair equity
        so subsequent net trading losses CANNOT masquerade as migration.
    """
    amt = _q2(amount_usdc)
    ts = _now_iso(now_utc)
    new_snap = VenueEquitySnapshot(
        ts_utc=ts,
        kalshi_s0_cash=snapshot_before.kalshi_s0_cash,
        kalshi_s2_cash=snapshot_before.kalshi_s2_cash + amt,
        kalshi_total_cash=snapshot_before.kalshi_total_cash + amt,
        kalshi_open_m2m=snapshot_before.kalshi_open_m2m,
        pmus_cash=snapshot_before.pmus_cash,
        pmus_open_m2m=snapshot_before.pmus_open_m2m,
        pmus_unsettled_usd=snapshot_before.pmus_unsettled_usd,
        coinbase_usdc=max(Decimal("0"), snapshot_before.coinbase_usdc - amt),
        coinbase_usd=snapshot_before.coinbase_usd,
    )
    new_hwm = max(state.high_water_pair_equity + amt, new_snap.trading_pair_equity)
    return TreasuryMigrationBaseline(
        baseline=new_snap,
        high_water_pair_equity=new_hwm,
        last_refill_ts_utc=ts,
        refill_count=state.refill_count + 1,
    )


def refresh_high_water_if_higher(
    state: TreasuryMigrationBaseline,
    current: VenueEquitySnapshot,
) -> TreasuryMigrationBaseline:
    """Monotonically raise `high_water_pair_equity` when pair equity hits a new peak."""
    if current.trading_pair_equity > state.high_water_pair_equity:
        return TreasuryMigrationBaseline(
            baseline=state.baseline,
            high_water_pair_equity=current.trading_pair_equity,
            last_refill_ts_utc=state.last_refill_ts_utc,
            refill_count=state.refill_count,
        )
    return state


@dataclass(frozen=True)
class MigrationGuardPolicy:
    """Fail-closed policy parameters for Wave 31C Migration-Only Auto-Refill."""

    kalshi_low_watermark_usd: Decimal = Decimal("25.00")
    kalshi_target_usd: Decimal = Decimal("50.00")
    min_migration_usd: Decimal = Decimal("10.00")
    min_migration_ratio: Decimal = Decimal("0.90")  # PMUS gain >= 90% of Kalshi drop
    max_net_drawdown_usd: Decimal = Decimal("2.00")  # pair & total equity loss tolerance vs baseline
    max_hwm_drawdown_usd: Decimal = Decimal("5.00")  # pair equity drawdown tolerance from peak HWM
    max_kalshi_open_m2m_usd: Decimal = Decimal("5.00")  # don't top up while Kalshi cash is in open contracts
    min_cooldown_minutes: int = 30


@dataclass(frozen=True)
class MigrationDecision:
    """Auditable, deterministic output of `evaluate_migration_topup()`."""

    approved: bool
    action: str  # "hold" | "route_shard0_to_shard2" | "refill_coinbase_to_kalshi" | "block_drawdown" | "block_no_migration" | "block_preflight"
    recommended_amount_usd: Decimal
    reasons: tuple[str, ...]
    metrics: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "approved": self.approved,
            "action": self.action,
            "recommended_amount_usd": f"{self.recommended_amount_usd:.2f}",
            "reasons": list(self.reasons),
            "metrics": self.metrics,
        }


def evaluate_migration_topup(
    *,
    current: VenueEquitySnapshot,
    baseline_state: TreasuryMigrationBaseline | None,
    rail_config: TreasuryRailConfig,
    policy: MigrationGuardPolicy,
    sent_24h_usdc: Decimal,
    now_utc: datetime | None = None,
) -> MigrationDecision:
    """Pure, deterministic 9-gate fail-closed evaluator for Wave 31C migration refills."""
    ref_now = now_utc or datetime.now(timezone.utc)
    if baseline_state is None:
        return MigrationDecision(
            approved=False,
            action="hold",
            recommended_amount_usd=Decimal("0.00"),
            reasons=("no_baseline_initialized",),
            metrics={"current": current.to_dict()},
        )

    base = baseline_state.baseline
    kalshi_drop = base.kalshi_equity - current.kalshi_equity
    pmus_gain = current.pmus_equity - base.pmus_equity
    pair_delta = current.trading_pair_equity - base.trading_pair_equity
    total_delta = current.total_equity - base.total_equity
    hwm_effective = max(baseline_state.high_water_pair_equity, base.trading_pair_equity)
    pair_hwm_drawdown = hwm_effective - current.trading_pair_equity
    migration_ratio = (
        (pmus_gain / kalshi_drop).quantize(Decimal("0.0001"), rounding=ROUND_DOWN)
        if kalshi_drop > Decimal("0")
        else Decimal("0")
    )
    shortfall_to_target = max(Decimal("0"), policy.kalshi_target_usd - current.kalshi_s2_cash)
    cb_above_floor = max(Decimal("0"), current.coinbase_usdc - rail_config.min_coinbase_reserve_usdc)
    remaining_24h = max(Decimal("0"), rail_config.max_daily_transfer_usdc - sent_24h_usdc)

    metrics: dict[str, Any] = {
        "kalshi_s0_cash": f"{current.kalshi_s0_cash:.2f}",
        "kalshi_s2_cash": f"{current.kalshi_s2_cash:.2f}",
        "kalshi_open_m2m": f"{current.kalshi_open_m2m:.2f}",
        "kalshi_equity_now": f"{current.kalshi_equity:.2f}",
        "kalshi_equity_baseline": f"{base.kalshi_equity:.2f}",
        "kalshi_equity_drop": f"{kalshi_drop:.2f}",
        "pmus_equity_now": f"{current.pmus_equity:.2f}",
        "pmus_equity_baseline": f"{base.pmus_equity:.2f}",
        "pmus_equity_gain": f"{pmus_gain:.2f}",
        "migration_ratio": f"{migration_ratio:.4f}",
        "pair_equity_delta": f"{pair_delta:.2f}",
        "pair_hwm_equity": f"{hwm_effective:.2f}",
        "pair_hwm_drawdown": f"{pair_hwm_drawdown:.2f}",
        "total_equity_delta": f"{total_delta:.2f}",
        "coinbase_usdc": f"{current.coinbase_usdc:.2f}",
        "coinbase_above_reserve": f"{cb_above_floor:.2f}",
        "remaining_24h_cap": f"{remaining_24h:.2f}",
        "shortfall_to_target": f"{shortfall_to_target:.2f}",
    }

    # Gate 2: Cooldown check
    last_ts = _parse_iso(baseline_state.last_refill_ts_utc)
    if last_ts is not None and policy.min_cooldown_minutes > 0:
        elapsed = ref_now - last_ts
        needed = timedelta(minutes=policy.min_cooldown_minutes)
        if elapsed < needed:
            rem_sec = int((needed - elapsed).total_seconds())
            return MigrationDecision(
                approved=False,
                action="hold",
                recommended_amount_usd=Decimal("0.00"),
                reasons=(f"cooldown_active:{rem_sec}s_remaining",),
                metrics=metrics,
            )

    # Gate 3: Kalshi Shard 2 actually needs liquidity
    if current.kalshi_s2_cash >= policy.kalshi_low_watermark_usd:
        return MigrationDecision(
            approved=False,
            action="hold",
            recommended_amount_usd=Decimal("0.00"),
            reasons=(f"kalshi_s2_above_watermark:{current.kalshi_s2_cash:.2f}>={policy.kalshi_low_watermark_usd:.2f}",),
            metrics=metrics,
        )

    # Gate 4: Don't top up if Kalshi cash is simply tied up in active open contracts
    if current.kalshi_open_m2m > policy.max_kalshi_open_m2m_usd:
        return MigrationDecision(
            approved=False,
            action="hold",
            recommended_amount_usd=Decimal("0.00"),
            reasons=(f"kalshi_open_m2m_active:{current.kalshi_open_m2m:.2f}>{policy.max_kalshi_open_m2m_usd:.2f}",),
            metrics=metrics,
        )

    # Gate 5: Free internal Kalshi Shard 0 -> Shard 2 route BEFORE touching Coinbase!
    if current.kalshi_s0_cash >= rail_config.min_transfer_usdc and shortfall_to_target >= rail_config.min_transfer_usdc:
        route_amt = _q2(min(current.kalshi_s0_cash, shortfall_to_target))
        if route_amt >= rail_config.min_transfer_usdc:
            return MigrationDecision(
                approved=True,
                action="route_shard0_to_shard2",
                recommended_amount_usd=route_amt,
                reasons=("internal_shard0_cash_available_route_first",),
                metrics=metrics,
            )

    if current.kalshi_equity >= policy.kalshi_low_watermark_usd:
        return MigrationDecision(
            approved=False,
            action="hold",
            recommended_amount_usd=Decimal("0.00"),
            reasons=(f"kalshi_total_equity_above_watermark:{current.kalshi_equity:.2f}>={policy.kalshi_low_watermark_usd:.2f}",),
            metrics=metrics,
        )

    # Gate 6: Anti-Martingale Portfolio Integrity Gate (NEVER feed net trading losses!)
    drawdown_reasons: list[str] = []
    if pair_delta < -policy.max_net_drawdown_usd:
        drawdown_reasons.append(f"pair_equity_drawdown:{pair_delta:.2f}<-{policy.max_net_drawdown_usd:.2f}")
    if pair_hwm_drawdown > policy.max_hwm_drawdown_usd:
        drawdown_reasons.append(f"pair_hwm_drawdown:{pair_hwm_drawdown:.2f}>{policy.max_hwm_drawdown_usd:.2f}")
    if total_delta < -policy.max_net_drawdown_usd:
        drawdown_reasons.append(f"total_equity_drawdown:{total_delta:.2f}<-{policy.max_net_drawdown_usd:.2f}")
    if drawdown_reasons:
        return MigrationDecision(
            approved=False,
            action="block_drawdown",
            recommended_amount_usd=Decimal("0.00"),
            reasons=tuple(drawdown_reasons),
            metrics=metrics,
        )

    # Gate 7: Proven Kalshi -> PMUS Migration Conservation Gate
    mig_reasons: list[str] = []
    if kalshi_drop < policy.min_migration_usd:
        mig_reasons.append(f"kalshi_drop_below_min:{kalshi_drop:.2f}<{policy.min_migration_usd:.2f}")
    min_req_pmus_gain = (policy.min_migration_usd * policy.min_migration_ratio).quantize(_CENT, rounding=ROUND_DOWN)
    if pmus_gain < min_req_pmus_gain:
        mig_reasons.append(f"pmus_gain_below_min:{pmus_gain:.2f}<{min_req_pmus_gain:.2f}")
    if kalshi_drop > Decimal("0") and migration_ratio < policy.min_migration_ratio:
        mig_reasons.append(f"migration_ratio_too_low:{migration_ratio:.4f}<{policy.min_migration_ratio:.4f}")
    if mig_reasons:
        return MigrationDecision(
            approved=False,
            action="block_no_migration",
            recommended_amount_usd=Decimal("0.00"),
            reasons=tuple(mig_reasons),
            metrics=metrics,
        )

    # Gate 8: Non-Inflating Exact Refill Sizing
    proven_migrated = min(kalshi_drop, pmus_gain)
    raw_amt = min(
        proven_migrated,
        shortfall_to_target,
        cb_above_floor,
        rail_config.max_single_transfer_usdc,
        remaining_24h,
    )
    amt = _q2(max(Decimal("0"), raw_amt))
    if amt < rail_config.min_transfer_usdc:
        why = (
            f"coinbase_float_insufficient:{cb_above_floor:.2f}<{rail_config.min_transfer_usdc:.2f}"
            if cb_above_floor < rail_config.min_transfer_usdc
            else f"remaining_24h_cap_exhausted:{remaining_24h:.2f}<{rail_config.min_transfer_usdc:.2f}"
            if remaining_24h < rail_config.min_transfer_usdc
            else f"sized_amount_below_min:{amt:.2f}<{rail_config.min_transfer_usdc:.2f}"
        )
        return MigrationDecision(
            approved=False,
            action="hold",
            recommended_amount_usd=Decimal("0.00"),
            reasons=(why,),
            metrics=metrics,
        )

    # Gate 9: Rail config sanity validation
    ok_cfg, err_cfg = rail_config.validate()
    if not ok_cfg:
        return MigrationDecision(
            approved=False,
            action="block_preflight",
            recommended_amount_usd=Decimal("0.00"),
            reasons=(str(err_cfg),),
            metrics=metrics,
        )

    return MigrationDecision(
        approved=True,
        action="refill_coinbase_to_kalshi",
        recommended_amount_usd=amt,
        reasons=(
            f"proven_kalshi_to_pmus_migration:drop={kalshi_drop:.2f},pmus_gain={pmus_gain:.2f},ratio={migration_ratio:.2f}",
        ),
        metrics=metrics,
    )


def fetch_live_venue_snapshot(
    creds: CredentialBundle,
    *,
    http_client: httpx.Client | None = None,
    now_utc: datetime | None = None,
) -> VenueEquitySnapshot:
    """Fail-closed 3-venue read-only snapshot across Kalshi, PMUS, and Coinbase.

    Raises RuntimeError if ANY venue or position endpoint fails so automated treasury
    logic can NEVER act on partial or stale balances.
    """
    if creds.kalshi is None or creds.pmus is None or creds.coinbase is None:
        raise RuntimeError("snapshot_incomplete:missing_kalshi_pmus_or_coinbase_credentials")

    owns = http_client is None
    client = http_client or httpx.Client(timeout=15.0)
    try:
        # 1. Kalshi balance + shard breakdown + open portfolio_value (429-resilient, fail-closed)
        k_path = "/trade-api/v2/portfolio/balance"
        kr = _get_with_429_retry(
            client,
            f"{_KALSHI_BASE}{k_path}",
            lambda: {**creds.kalshi.sign_headers("GET", k_path), "User-Agent": _USER_AGENT},  # type: ignore[union-attr]
        )
        if kr.status_code != 200:
            raise RuntimeError(f"snapshot_incomplete:kalshi_balance_http_{kr.status_code}")
        kd = kr.json() or {}
        if kd.get("balance_dollars") is not None:
            k_total_cash = _dec(kd["balance_dollars"])
        elif kd.get("balance") is not None:
            k_total_cash = _dec(kd["balance"]) / Decimal("100")
        else:
            raise RuntimeError("snapshot_incomplete:kalshi_balance_missing")

        if kd.get("portfolio_value_dollars") is not None:
            k_open_m2m = _dec(kd["portfolio_value_dollars"])
        elif kd.get("portfolio_value") is not None:
            k_open_m2m = _dec(kd["portfolio_value"]) / Decimal("100")
        else:
            k_open_m2m = Decimal("0")

        k_s0 = Decimal("0")
        k_s2 = Decimal("0")
        breakdown = kd.get("balance_breakdown") or []
        if breakdown:
            for item in breakdown:
                if not isinstance(item, dict):
                    continue
                idx = item.get("exchange_index")
                if idx == 0:
                    k_s0 = _dec(item.get("balance", "0"))
                elif idx == 2:
                    k_s2 = _dec(item.get("balance", "0"))
        else:
            k_s0 = k_total_cash

        # 2. PMUS balances (buyingPower + openOrders + unsettledFunds + pendingCredit)
        pb_path = "/v1/account/balances"
        pbr = _get_with_429_retry(
            client,
            f"{_PMUS_BASE}{pb_path}",
            lambda: {**creds.pmus.sign_headers("GET", pb_path), "User-Agent": _USER_AGENT},  # type: ignore[union-attr]
        )
        if pbr.status_code != 200:
            raise RuntimeError(f"snapshot_incomplete:pmus_balances_http_{pbr.status_code}")
        bals = (pbr.json() or {}).get("balances") or []
        if not bals or not isinstance(bals[0], dict):
            raise RuntimeError("snapshot_incomplete:pmus_balances_empty")
        b0 = bals[0]
        pmus_cash = _dec(b0.get("buyingPower", "0"))
        pmus_unsettled = (
            _dec(b0.get("unsettledFunds", "0"))
            + _dec(b0.get("pendingCredit", "0"))
            + _dec(b0.get("openOrders", "0"))
        )

        # 3. PMUS open non-expired positions M2M (handles both {"value": "..."} dicts & scalars)
        pp_path = "/v1/portfolio/positions"
        ppr = _get_with_429_retry(
            client,
            f"{_PMUS_BASE}{pp_path}",
            lambda: {**creds.pmus.sign_headers("GET", pp_path), "User-Agent": _USER_AGENT},  # type: ignore[union-attr]
        )
        if ppr.status_code != 200:
            raise RuntimeError(f"snapshot_incomplete:pmus_positions_http_{ppr.status_code}")
        pmus_open_m2m = Decimal("0")
        raw_pos = (ppr.json() or {}).get("positions") or {}
        if isinstance(raw_pos, dict):
            for entry in raw_pos.values():
                if isinstance(entry, dict) and not entry.get("expired"):
                    cv = _dec(entry.get("cashValue", "0"))
                    if cv > Decimal("0"):
                        pmus_open_m2m += cv

        # 4. Coinbase v2 USDC + USD accounts
        cb_path = "/v2/accounts"
        cbr = _get_with_429_retry(
            client,
            f"{_COINBASE_BASE}{cb_path}?limit=100",
            lambda: {**creds.coinbase.auth_headers("GET", _COINBASE_HOST, cb_path), "User-Agent": _USER_AGENT},  # type: ignore[union-attr]
        )
        if cbr.status_code != 200:
            raise RuntimeError(f"snapshot_incomplete:coinbase_accounts_http_{cbr.status_code}")
        cb_usdc = Decimal("0")
        cb_usd = Decimal("0")
        saw_usdc = False
        for acct in (cbr.json() or {}).get("data") or []:
            cur = acct.get("currency")
            code = cur.get("code") if isinstance(cur, dict) else cur
            bal = _dec((acct.get("balance") or {}).get("amount", "0"))
            if code == "USDC":
                cb_usdc += bal
                saw_usdc = True
            elif code == "USD":
                cb_usd += bal
        if not saw_usdc:
            raise RuntimeError("snapshot_incomplete:coinbase_usdc_account_not_found")

        return VenueEquitySnapshot(
            ts_utc=_now_iso(now_utc),
            kalshi_s0_cash=k_s0,
            kalshi_s2_cash=k_s2,
            kalshi_total_cash=k_total_cash,
            kalshi_open_m2m=k_open_m2m,
            pmus_cash=pmus_cash,
            pmus_open_m2m=pmus_open_m2m,
            pmus_unsettled_usd=pmus_unsettled,
            coinbase_usdc=cb_usdc,
            coinbase_usd=cb_usd,
        )
    finally:
        if owns:
            client.close()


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
        audit_metadata: dict[str, Any] | None = None,
    ) -> TreasuryTransferResult:
        amt = _q2(_dec(amount_usdc))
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
        now_iso = _now_iso()
        if resp.status_code in (200, 201):
            data = (resp.json() or {}).get("data") or {}
            tx_id = str(data.get("id") or "") or None
            rec: dict[str, Any] = {
                "ts_utc": now_iso,
                "dry_run": False,
                "accepted": True,
                "amount_usdc": f"{amt:.2f}",
                "network": self.config.network,
                "destination_masked": masked,
                "idem_key": idem,
                "coinbase_tx_id": tx_id,
                "coinbase_usdc_before": f"{cb_bal:.2f}",
            }
            if audit_metadata:
                rec["migration_audit"] = audit_metadata
            _append_ledger(self.config.ledger_path, rec)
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

    def execute_migration_guarded_topup(
        self,
        *,
        policy: MigrationGuardPolicy,
        dry_run: bool = True,
        snapshot: VenueEquitySnapshot | None = None,
        now_utc: datetime | None = None,
        idem_key: str | None = None,
    ) -> tuple[MigrationDecision, TreasuryTransferResult | None]:
        """Run the full Wave 31C fail-closed migration check + optional guarded Coinbase send.

        Acquires an exclusive OS file lock for live sends and updates the persisted baseline
        atomically after a confirmed refill (or raises HWM if pair equity reached a new peak).
        """
        ref_now = now_utc or datetime.now(timezone.utc)
        def _run_once() -> tuple[MigrationDecision, TreasuryTransferResult | None]:
            snap = snapshot or fetch_live_venue_snapshot(self.creds, http_client=self.http, now_utc=ref_now)
            state = load_migration_baseline(self.config.state_path)
            if state is not None:
                updated_hwm = refresh_high_water_if_higher(state, snap)
                if updated_hwm != state:
                    save_migration_baseline(self.config.state_path, updated_hwm)
                    state = updated_hwm

            sent_24h = rolling_24h_sent_usdc(self.config.ledger_path, now_utc=ref_now)
            decision = evaluate_migration_topup(
                current=snap,
                baseline_state=state,
                rail_config=self.config,
                policy=policy,
                sent_24h_usdc=sent_24h,
                now_utc=ref_now,
            )

            if not decision.approved or decision.action != "refill_coinbase_to_kalshi":
                return decision, None

            res = self.send_usdc_to_kalshi(
                decision.recommended_amount_usd,
                dry_run=dry_run,
                idem_key=idem_key,
                description="SemArb Wave31C migration-guarded Kalshi top-up",
                audit_metadata=decision.to_dict(),
            )
            if not dry_run and res.accepted and state is not None:
                next_state = advance_baseline_after_refill(
                    state,
                    snap,
                    res.amount_usdc,
                    now_utc=ref_now,
                )
                save_migration_baseline(self.config.state_path, next_state)
            return decision, res

        if dry_run:
            return _run_once()
        with _exclusive_treasury_lock(self.config.lock_path):
            return _run_once()


def _route_kalshi_shard0_to_shard2_live(amount_usd: float, *, poll_for_credit: bool = False) -> dict[str, Any]:
    """Route Kalshi Shard 0 USD -> Shard 2 (optionally polling up to 4 min for fresh deposit credit)."""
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
        if not poll_for_credit:
            move_amt = round(min(s0_before, amount_usd), 2)
            if move_amt < 0.01:
                return {"ok": False, "error": f"shard0_insufficient:{s0_before:.2f}"}
            return router.transfer_kalshi_shard(
                move_amt,
                source_shard=0,
                destination_shard=2,
                dry_run=False,
            )

        print(f"[treasury] Polling Kalshi Shard 0 (before=${s0_before:.2f}) up to 240s...")
        for _ in range(24):
            time.sleep(10)
            router.sync_live_balances()
            s0_now = float(router.kalshi_shard_balances.get(0, Fraction(0)))
            s2_now = float(router.kalshi_shard_balances.get(2, Fraction(0)))
            delta = s0_now - s0_before
            print(f"[treasury] Kalshi S0=${s0_now:.2f} (dS0={delta:+.2f}) | S2=${s2_now:.2f}")
            if delta >= float(amount_usd) * 0.90:
                res = router.transfer_kalshi_shard(
                    round(delta, 2),
                    source_shard=0,
                    destination_shard=2,
                    dry_run=False,
                )
                print(f"[treasury] Auto-route S0 -> S2 (${delta:.2f}): ok={res}")
                return res
        return {"ok": False, "error": "timeout_waiting_for_shard0_credit"}
    finally:
        router.close()


def _result_to_dict(res: TreasuryTransferResult) -> dict[str, Any]:
    return {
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
    }


def _main() -> None:
    parser = argparse.ArgumentParser(
        description="Coinbase USDC -> Kalshi Base Treasury Rail & Wave 31C Migration-Only Guard (dry-run by default)"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--amount-usdc", type=str, help="Manual mode: amount of USDC to send (e.g. 10.00)")
    mode.add_argument("--status", action="store_true", help="Read-only live 3-venue snapshot + Wave 31C migration audit")
    mode.add_argument("--init-baseline", action="store_true", help="Save current live 3-venue snapshot as Wave 31C migration baseline")
    mode.add_argument("--migration-topup", action="store_true", help="Wave 31C: evaluate migration guard and (optionally) execute refill")

    parser.add_argument("--reserve-floor-usdc", type=str, default=None, help="Override Coinbase USDC reserve floor (default 20.16)")
    parser.add_argument("--low-watermark-usd", type=str, default="25.00", help="Wave 31C: Kalshi S2 low watermark (default 25.00)")
    parser.add_argument("--target-kalshi-usd", type=str, default="50.00", help="Wave 31C: Kalshi S2 target balance (default 50.00)")
    parser.add_argument("--min-migration-usd", type=str, default="10.00", help="Wave 31C: minimum proven Kalshi->PMUS migration (default 10.00)")
    parser.add_argument("--min-migration-ratio", type=str, default="0.90", help="Wave 31C: minimum PMUS_gain/Kalshi_drop ratio (default 0.90)")
    parser.add_argument("--max-net-drawdown-usd", type=str, default="2.00", help="Wave 31C: max tolerable net equity drop vs baseline (default 2.00)")
    parser.add_argument("--max-hwm-drawdown-usd", type=str, default="5.00", help="Wave 31C: max tolerable pair drawdown from HWM (default 5.00)")
    parser.add_argument("--max-open-m2m-usd", type=str, default="5.00", help="Wave 31C: max Kalshi open M2M before holding refill (default 5.00)")
    parser.add_argument("--cooldown-minutes", type=int, default=30, help="Wave 31C: minimum minutes between live refills (default 30)")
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
            state_path=cfg.state_path,
            lock_path=cfg.lock_path,
        )

    policy = MigrationGuardPolicy(
        kalshi_low_watermark_usd=_dec(args.low_watermark_usd),
        kalshi_target_usd=_dec(args.target_kalshi_usd),
        min_migration_usd=_dec(args.min_migration_usd),
        min_migration_ratio=_dec(args.min_migration_ratio),
        max_net_drawdown_usd=_dec(args.max_net_drawdown_usd),
        max_hwm_drawdown_usd=_dec(args.max_hwm_drawdown_usd),
        max_kalshi_open_m2m_usd=_dec(args.max_open_m2m_usd),
        min_cooldown_minutes=int(args.cooldown_minutes),
    )

    dry_run = not (args.execute and args.confirm_usdc_transfer)
    creds = load_credentials()
    rail = CoinbaseUSDCTreasuryRail(creds, cfg)
    try:
        if args.init_baseline:
            snap = fetch_live_venue_snapshot(creds, http_client=rail.http)
            prev = load_migration_baseline(cfg.state_path)
            state = TreasuryMigrationBaseline(
                baseline=snap,
                high_water_pair_equity=snap.trading_pair_equity,
                last_refill_ts_utc=prev.last_refill_ts_utc if prev else None,
                refill_count=prev.refill_count if prev else 0,
            )
            save_migration_baseline(cfg.state_path, state)
            print(
                json.dumps(
                    {
                        "status": "baseline_initialized",
                        "state_path": str(cfg.state_path),
                        "baseline_state": state.to_dict(),
                    },
                    indent=2,
                )
            )
            return

        if args.status:
            snap = fetch_live_venue_snapshot(creds, http_client=rail.http)
            state = load_migration_baseline(cfg.state_path)
            sent_24h = rolling_24h_sent_usdc(cfg.ledger_path)
            decision = evaluate_migration_topup(
                current=snap,
                baseline_state=state,
                rail_config=cfg,
                policy=policy,
                sent_24h_usdc=sent_24h,
            )
            print(
                json.dumps(
                    {
                        "status": "read_only_audit",
                        "destination_masked": mask_address(cfg.kalshi_usdc_base_address),
                        "coinbase_reserve_floor_usdc": f"{cfg.min_coinbase_reserve_usdc:.2f}",
                        "sent_24h_usdc": f"{sent_24h:.2f}",
                        "snapshot": snap.to_dict(),
                        "baseline": state.to_dict() if state else None,
                        "migration_decision": decision.to_dict(),
                    },
                    indent=2,
                )
            )
            return

        if args.migration_topup:
            decision, res = rail.execute_migration_guarded_topup(policy=policy, dry_run=dry_run)
            out: dict[str, Any] = {
                "dry_run": dry_run,
                "migration_decision": decision.to_dict(),
                "transfer_result": _result_to_dict(res) if res is not None else None,
            }
            if decision.approved and decision.action == "route_shard0_to_shard2" and not dry_run:
                out["shard_route_result"] = _route_kalshi_shard0_to_shard2_live(
                    float(decision.recommended_amount_usd),
                    poll_for_credit=False,
                )
            print(json.dumps(out, indent=2))
            if res is not None and res.accepted and not res.dry_run and args.wait_and_route_shard2:
                _route_kalshi_shard0_to_shard2_live(float(res.amount_usdc), poll_for_credit=True)
            return

        # Manual --amount-usdc mode (100% backwards-compatible)
        res = rail.send_usdc_to_kalshi(args.amount_usdc, dry_run=dry_run)
        print(json.dumps(_result_to_dict(res), indent=2))
        if res.accepted and not res.dry_run and args.wait_and_route_shard2:
            _route_kalshi_shard0_to_shard2_live(float(res.amount_usdc), poll_for_credit=True)
    finally:
        rail.close()


if __name__ == "__main__":
    _main()
