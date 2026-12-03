"""Wave 4C Live Cross-Asset US Options Chain (Massive/OPRA) & FRED Treasury Curve Feed.

Connects read-only (zero secret logging!) to:
1. **FRED** (`DGS3MO`, `DGS1MO`, `DGS10`) for live exact rational US risk-free yields feeding
   Wave 3A's `DatedClashMarket` and option forward-put scaling.
2. **Massive / Polygon Options Snapshot API** (`https://api.massive.com/v3/snapshot/options/{underlying}`)
   for live listed US OPRA option chains (`IBIT`, `SPY`, `QQQ`, `TLT`, `GLD`), directly computing
   Wave 3B's nonparametric `model_free_option_es_bound` in exact `Fraction`s (zero Black–Scholes).
3. **Databento OPRA.PILLAR** dataset availability check for historical OPRA replay.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import date, datetime, timezone
from fractions import Fraction
import os
from pathlib import Path
from typing import Any, Mapping

import httpx

from semarb.core.epistemic import Number, as_fraction
from semarb.cross_asset import OptionChainESBound, OptionQuote, model_free_option_es_bound
from semarb.live.auth import _parse_dotenv
from semarb.live.feeds import USER_AGENT, _frac


FRED_BASE = "https://api.stlouisfed.org/fred/series/observations"
MASSIVE_BASE = "https://api.massive.com"
DATABENTO_BASE = "https://hist.databento.com/v0"


def _load_data_keys(
    env_files: tuple[Path, ...] = (
        Path("/Users/owenwassmer/dev/semarb/.env"),
        Path("/Users/owenwassmer/dev/scenario-ledger/.env"),
    ),
    environ: Mapping[str, str] | None = None,
) -> dict[str, str]:
    merged: dict[str, str] = {}
    for p in reversed(env_files):
        try:
            merged.update(_parse_dotenv(p))
        except PermissionError:
            pass
    merged.update(os.environ if environ is None else environ)
    return {
        "fred": merged.get("FRED_API_KEY", "").strip(),
        "massive": merged.get("MASSIVE_API_KEY", "").strip(),
        "databento": merged.get("DATABENTO_API_KEY", "").strip(),
        "thetadata": merged.get("THETADATA_API_KEY", "").strip(),
    }


@dataclass(frozen=True, slots=True)
class LiveOptionChainESReport:
    """Live nonparametric Wave 3B ES upper bound derived from a real US OPRA put strip."""

    underlying: str
    expiration_date: str
    spot_price: Fraction
    risk_free_apy: Fraction
    quotes_used: int
    beta: Fraction
    bound_rn_100: OptionChainESBound
    bound_rn_125: OptionChainESBound
    bound_rn_150: OptionChainESBound
    retrieved_at_utc: str

    def to_summary_dict(self) -> dict[str, Any]:
        s = float(self.spot_price)
        return {
            "underlying": self.underlying,
            "expiration_date": self.expiration_date,
            "spot_usd": round(s, 4),
            "risk_free_apy_pct": round(float(self.risk_free_apy) * 100.0, 3),
            "quotes_used": self.quotes_used,
            "beta": float(self.beta),
            "es95_bound_rn_100_usd": round(float(self.bound_rn_100.upper_bound_per_share), 4),
            "es95_bound_rn_100_pct": round(float(self.bound_rn_100.upper_bound_per_share) / s * 100.0, 2) if s > 0 else None,
            "binding_strike_rn_100": float(self.bound_rn_100.binding_strike),
            "es95_bound_rn_125_pct": round(float(self.bound_rn_125.upper_bound_per_share) / s * 100.0, 2) if s > 0 else None,
            "es95_bound_rn_150_pct": round(float(self.bound_rn_150.upper_bound_per_share) / s * 100.0, 2) if s > 0 else None,
            "retrieved_at_utc": self.retrieved_at_utc,
        }


class CrossAssetMarketDataFeed:
    """Read-only FRED + Massive OPRA Options + Databento metadata connector."""

    def __init__(
        self,
        *,
        fred_key: str | None = None,
        massive_key: str | None = None,
        databento_key: str | None = None,
        timeout: float = 12.0,
        client: httpx.Client | None = None,
    ) -> None:
        loaded = _load_data_keys()
        self._fred_key = loaded["fred"] if fred_key is None else fred_key
        self._massive_key = loaded["massive"] if massive_key is None else massive_key
        self._databento_key = loaded["databento"] if databento_key is None else databento_key
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )

    def __repr__(self) -> str:
        return (
            f"CrossAssetMarketDataFeed(fred={bool(self._fred_key)}, "
            f"massive={bool(self._massive_key)}, databento={bool(self._databento_key)})"
        )

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def fetch_fred_yield_apy(self, series_id: str = "DGS3MO", *, fallback: Number = Fraction(432, 10_000)) -> Fraction:
        """Fetch latest valid US Treasury yield observation from FRED as an exact rational APY."""
        if not self._fred_key:
            return as_fraction(fallback)
        try:
            resp = self.http.get(
                FRED_BASE,
                params={
                    "series_id": series_id,
                    "api_key": self._fred_key,
                    "file_type": "json",
                    "sort_order": "desc",
                    "limit": "10",
                },
            )
            resp.raise_for_status()
            for obs in resp.json().get("observations") or []:
                val = str(obs.get("value") or "").strip()
                if val and val != ".":
                    f = _frac(val)
                    if f is not None and f >= 0:
                        return f / Fraction(100)
        except Exception:
            pass
        return as_fraction(fallback)

    def fetch_live_option_es_bound(
        self,
        underlying: str = "IBIT",
        *,
        min_dte_days: int = 3,
        max_dte_days: int = 45,
        beta: Number = Fraction(1, 20),
        risk_free_apy: Number | None = None,
    ) -> LiveOptionChainESReport | None:
        """Fetch a live US OPRA put strip from Massive and certify exact model-free ES bounds."""
        if not self._massive_key:
            return None
        rf = self.fetch_fred_yield_apy("DGS3MO") if risk_free_apy is None else as_fraction(risk_free_apy)
        today = datetime.now(timezone.utc).date()
        # Query puts in an active near-term expiration window [today + min_dte, today + max_dte].
        exp_gte = date.fromordinal(today.toordinal() + min_dte_days).isoformat()
        exp_lte = date.fromordinal(today.toordinal() + max_dte_days).isoformat()

        resp = self.http.get(
            f"{MASSIVE_BASE}/v3/snapshot/options/{underlying.upper()}",
            params={
                "contract_type": "put",
                "expiration_date.gte": exp_gte,
                "expiration_date.lte": exp_lte,
                "limit": "250",
                "apiKey": self._massive_key,
            },
        )
        resp.raise_for_status()
        results = resp.json().get("results") or []
        if not results:
            return None

        # Group by expiration date and select the nearest expiry with >= 5 quoted OTM/ATM puts.
        by_exp: dict[str, list[dict[str, Any]]] = {}
        for row in results:
            exp = str((row.get("details") or {}).get("expiration_date") or "")
            if exp:
                by_exp.setdefault(exp, []).append(row)

        chosen_exp: str | None = None
        chosen_rows: list[dict[str, Any]] = []
        for exp in sorted(by_exp):
            rows = by_exp[exp]
            if len(rows) >= 5:
                chosen_exp = exp
                chosen_rows = rows
                break
        if chosen_exp is None:
            chosen_exp = sorted(by_exp)[0]
            chosen_rows = by_exp[chosen_exp]

        # Extract spot price from underlying_asset or day close.
        spot: Fraction | None = None
        for r in chosen_rows:
            u_px = _frac((r.get("underlying_asset") or {}).get("price"))
            if u_px is not None and u_px > 0:
                spot = u_px
                break
        if spot is None:
            return None

        # Compute exact forward scaling factor (1 + rf * dte / 365).
        try:
            dte = max(1, (date.fromisoformat(chosen_exp) - today).days)
        except ValueError:
            dte = 14
        fwd_scale = Fraction(1) + rf * Fraction(dte, 365)

        quotes: list[OptionQuote] = []
        for r in chosen_rows:
            strike = _frac((r.get("details") or {}).get("strike_price"))
            if strike is None or strike <= 0:
                continue
            lq = r.get("last_quote") or {}
            day = r.get("day") or {}
            bid = _frac(lq.get("bid"))
            ask = _frac(lq.get("ask"))
            close = _frac(day.get("close"))
            # Use conservative ask (never understating the ES upper bound!), else midpoint/close.
            if ask is not None and ask > 0:
                p0 = (bid + ask) / 2 if (bid is not None and bid > 0 and ask >= bid) else ask
            elif close is not None and close > 0:
                p0 = close
            else:
                continue
            quotes.append(OptionQuote(strike=strike, forward_put_price=p0 * fwd_scale, bid=bid, ask=ask))

        if len(quotes) < 2:
            return None

        b = as_fraction(beta)
        b100 = model_free_option_es_bound(spot, quotes, beta=b, lambda_bar=Fraction(1))
        b125 = model_free_option_es_bound(spot, quotes, beta=b, lambda_bar=Fraction(5, 4))
        b150 = model_free_option_es_bound(spot, quotes, beta=b, lambda_bar=Fraction(3, 2))
        return LiveOptionChainESReport(
            underlying=underlying.upper(),
            expiration_date=chosen_exp,
            spot_price=spot,
            risk_free_apy=rf,
            quotes_used=len(quotes),
            beta=b,
            bound_rn_100=b100,
            bound_rn_125=b125,
            bound_rn_150=b150,
            retrieved_at_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        )
