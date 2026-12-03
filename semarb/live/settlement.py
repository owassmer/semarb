"""Wave 4B Automated Settlement Reconciler (Real CF Benchmarks 60s Avg + Official Venue Outcomes).

Resolves matured paper positions in `PaperTradingBroker` against actual settlement outcomes:
1. **Official CF Benchmarks 60-second settlement average** (computed directly from live
   1-second ticks captured in the final 60s window or fetched via Kalshi's authenticated
   `/trade-api/v2/cfbenchmarks/values` endpoint) evaluated on exact `AssetPriceTerms`.
2. **Official Venue Settlement APIs** (Polymarket US `/markets/{slug}/settlement`,
   Kalshi `/trade-api/v2/markets/{ticker}` `status == "finalized"`).

Unlocks collateral, credits exact winning payouts in `Fraction`s, flattens associated
Coinbase CFM perp hedges, and produces an ironclad settled cash P&L audit record.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping

from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.feeds import AssetPriceTerms, KalshiFeed, PolymarketUSFeed, _frac
from semarb.live.paper_broker import PaperTradingBroker
from semarb.live.perp_hedger import CoinbaseCFMPerpHedger


@dataclass(frozen=True, slots=True)
class SettledLegAudit:
    venue: VenueKind
    market_id: str
    position: Fraction
    settlement_yes_payout: Fraction  # 1 or 0 (exact Fraction)
    gross_payout_usd: Fraction
    source: str  # "cfbenchmarks_60s_avg" | "pmus_settlement_api" | "kalshi_finalized_api"


@dataclass(frozen=True, slots=True)
class SettlementReconciliationReport:
    expiry_iso: str
    settlement_index_avg: Fraction | None
    settled_legs: tuple[SettledLegAudit, ...]
    total_event_payout_usd: Fraction
    perp_hedge_settled_pnl_usd: Fraction
    starting_cash_total_usd: Fraction
    ending_cash_total_usd: Fraction
    net_settled_cash_pnl_usd: Fraction


def compute_cfbenchmarks_60s_settlement_avg(
    kalshi_feed: KalshiFeed,
    index_id: str,
    expiry_ts_ms: int,
) -> Fraction | None:
    """Fetch exact 1-second CF Benchmarks values via Kalshi REST and average `[expiry-60s, expiry)`."""
    res = kalshi_feed.fetch_cfbenchmarks_rest(index_id)
    if not res.get("ok"):
        return None
    payload = ((res.get("data") or {}).get("data") or {}).get("payload") or []
    start_ms = expiry_ts_ms - 60_000
    vals: list[Fraction] = []
    for row in payload:
        ts = row.get("time")
        v = _frac(row.get("value"))
        if isinstance(ts, (int, float)) and v is not None and start_ms <= int(ts) < expiry_ts_ms:
            vals.append(v)
    if not vals:
        return None
    return sum(vals, Fraction(0)) / Fraction(len(vals))


def fetch_official_venue_settlement(
    venue: VenueKind,
    market_id: str,
    *,
    pmus_feed: PolymarketUSFeed | None = None,
    kalshi_feed: KalshiFeed | None = None,
) -> Fraction | None:
    """Query official venue settlement endpoint if already resolved/finalized."""
    if venue is VenueKind.PMUS and pmus_feed is not None:
        try:
            resp = pmus_feed.http.get(f"https://gateway.polymarket.us/v1/markets/{market_id}/settlement")
            if resp.status_code == 200:
                val = _frac(resp.json().get("settlement"))
                if val in (Fraction(0), Fraction(1)):
                    return val
        except Exception:
            return None
    if venue is VenueKind.KALSHI and kalshi_feed is not None:
        try:
            data = kalshi_feed._get(f"/trade-api/v2/markets/{market_id}", authenticated=False)
            m = data.get("market") or data
            if str(m.get("status") or "").lower() in ("finalized", "determined", "settled"):
                res = str(m.get("result") or "").lower()
                if res == "yes":
                    return Fraction(1)
                if res == "no":
                    return Fraction(0)
        except Exception:
            return None
    return None


def reconcile_expiry_settlement(
    broker: PaperTradingBroker,
    terms_by_key: Mapping[tuple[VenueKind, str], AssetPriceTerms],
    *,
    expiry_iso: str,
    settlement_index_avg: Number | None = None,
    perp_hedger: CoinbaseCFMPerpHedger | None = None,
    perp_settlement_mark: Number | None = None,
    pmus_feed: PolymarketUSFeed | None = None,
    kalshi_feed: KalshiFeed | None = None,
) -> SettlementReconciliationReport:
    """Settle all open paper positions matching `expiry_iso` and release locked collateral."""
    avg_frac = None if settlement_index_avg is None else as_fraction(settlement_index_avg)
    settled: list[SettledLegAudit] = []
    total_payout = Fraction(0)

    for (venue, mid), pos in list(broker.positions.items()):
        if pos == 0:
            continue
        terms = terms_by_key.get((venue, mid))
        if terms is not None and expiry_iso and terms.expiry_iso and terms.expiry_iso[:16] != expiry_iso[:16]:
            continue

        # 1. Prefer official venue API if already finalized; else evaluate exact CF Benchmarks 60s average!
        yes_pay = fetch_official_venue_settlement(venue, mid, pmus_feed=pmus_feed, kalshi_feed=kalshi_feed)
        src = f"{venue.value}_settlement_api"
        if yes_pay is None and avg_frac is not None and terms is not None:
            yes_pay = Fraction(1) if terms.pays_yes(avg_frac) else Fraction(0)
            src = "cfbenchmarks_60s_avg"
        if yes_pay is None:
            continue

        # Long YES (+pos) pays pos * yes_pay; Short YES (-pos = Long NO) pays |pos| * (1 - yes_pay)!
        gross_pay = (pos * yes_pay) if pos > 0 else ((-pos) * (Fraction(1) - yes_pay))
        broker.cash[venue] = broker.cash.get(venue, Fraction(0)) + gross_pay
        broker.positions[(venue, mid)] = Fraction(0)
        total_payout += gross_pay
        settled.append(
            SettledLegAudit(
                venue=venue,
                market_id=mid,
                position=pos,
                settlement_yes_payout=yes_pay,
                gross_payout_usd=gross_pay,
                source=src,
            )
        )

    # Clear locked collateral on venues with zero remaining open positions.
    for v in list(broker.locked_collateral):
        if all(q == 0 for (vk, _), q in broker.positions.items() if vk is v):
            broker.locked_collateral[v] = Fraction(0)

    perp_pnl = Fraction(0)
    if perp_hedger is not None:
        mark = perp_settlement_mark if perp_settlement_mark is not None else avg_frac
        if mark is not None:
            perp_hedger.flatten_at_settlement(mark)
            perp_pnl = perp_hedger.total_pnl_usd(mark)

    start_cash = broker.total_starting_cash()
    end_cash = sum(broker.cash.values(), Fraction(0)) + perp_pnl
    return SettlementReconciliationReport(
        expiry_iso=expiry_iso,
        settlement_index_avg=avg_frac,
        settled_legs=tuple(settled),
        total_event_payout_usd=total_payout,
        perp_hedge_settled_pnl_usd=perp_pnl,
        starting_cash_total_usd=start_cash,
        ending_cash_total_usd=end_cash,
        net_settled_cash_pnl_usd=end_cash - start_cash,
    )
