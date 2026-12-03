"""Strictly Read-Only Live Semantic Observer & Decision-Time Tape Recorder (Sprint 1).

ZERO order-submission POSTs! Connects read-only to Polymarket US + Kalshi, compiles ALL live
contracts into typed `SettlementSpec`s (zero slug regexes!), groups contracts by exact `FixingKey`,
runs `RulebookCompiler` + `solve_clash` to certify complete baskets & every partial-fill contingency,
computes exact venue collateral shadow prices `lambda_Kalshi` & `lambda_PMUS`, and logs every
decision-time snapshot to an `ExecutionTruthLedger` SQLite WAL database for offline replay!
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import json
from pathlib import Path
import time
from typing import Any

from semarb.compiler.live_bridge import (
    CertifiedBasketReport,
    FixingKey,
    SettlementSpec,
    compile_and_certify_portfolio,
    compile_kalshi_contract_spec,
    compile_pmus_contract_spec,
    compute_venue_collateral_shadow_price,
)
from semarb.core.clash_duality import OrderBookLadder
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.execution_state import ExecutionTruthLedger
from semarb.live.executors import LiveRiskController, UnifiedExecutionRouter
from semarb.live.feeds import KalshiFeed, LiveBookSnapshot, PolymarketUSFeed


@dataclass(frozen=True, slots=True)
class ObservationSnapshotSummary:
    ts_utc: str
    compiled_pmus_specs: int
    compiled_kalshi_specs: int
    distinct_fixing_keys: int
    multi_contract_clusters: int
    certified_arb_clusters: int
    total_certified_arb_usd: float
    kalshi_shadow_price_per_dollar: float
    pmus_shadow_price_per_dollar: float
    clusters: tuple[dict[str, Any], ...]


def run_read_only_semantic_observation(
    *,
    db_path: Path = Path("data/semantic_observer.sqlite"),
    max_pmus_events: int = 8,
    kalshi_series: tuple[str, ...] = ("KXBTC15M", "KXETH15M", "KXSOL15M", "KXBTCD", "KXETHD", "KXBTC", "KXETH", "KXINXU", "KXCPI"),
) -> ObservationSnapshotSummary:
    """Execute one strictly read-only live semantic compilation + LP certification pass across PMUS + Kalshi."""
    creds = load_credentials(execution_mode=ExecutionMode.READ_ONLY)
    pmus = PolymarketUSFeed(creds.pmus)
    kalshi = KalshiFeed(creds.kalshi)
    router = UnifiedExecutionRouter(creds, LiveRiskController({}), execution_mode=ExecutionMode.READ_ONLY)
    ledger = ExecutionTruthLedger(db_path)

    try:
        bals = router.sync_live_balances()
        free_cash = dict(router.free_cash_by_venue)

        specs_with_books: list[tuple[SettlementSpec, LiveBookSnapshot]] = []
        n_pmus = 0
        n_kalshi = 0

        # 1. Discover & compile live PMUS contracts via `assetPriceTerms` + rulebook description
        for q in ("btc-updown-15m", "eth-updown-15m", "sol-updown-15m", "btc-above-hr", "eth-above-hr"):
            try:
                evs = pmus.search_events(q, limit=max_pmus_events)
            except Exception:
                continue
            for ev in evs[:3]:
                end_iso = str(ev.get("endDate") or "")
                for m in (ev.get("markets") or [])[:6]:
                    sp = compile_pmus_contract_spec(m, event_end_iso=end_iso)
                    if sp is None:
                        continue
                    try:
                        snap = pmus.fetch_market_book(sp.contract_id, event_id=str(ev.get("slug") or sp.contract_id))
                    except Exception:
                        continue
                    if snap.raw_ladder.asks or snap.raw_ladder.bids:
                        specs_with_books.append((sp, snap))
                        n_pmus += 1

        # 2. Discover & compile live Kalshi contracts across crypto AND non-crypto (SPX, CPI) series!
        kalshi_specs_by_tkr: dict[str, SettlementSpec] = {}
        kalshi_meta_by_tkr: dict[str, dict[str, Any]] = {}
        for ser in kalshi_series:
            try:
                evs = kalshi.fetch_series_events(ser, limit=6)
            except Exception:
                continue
            for ev in evs[:3]:
                for m in (ev.get("markets") or [])[:12]:
                    if str(m.get("status") or "").lower() not in ("active", "open", ""):
                        continue
                    m_copy = dict(m)
                    m_copy.setdefault("series_ticker", ser)
                    sp = compile_kalshi_contract_spec(
                        m_copy,
                        exchange_index=int(m.get("exchange_index") or (2 if ser.startswith(("KXBTC", "KXETH", "KXSOL", "KXXRP", "KXDOGE")) else 0)),
                    )
                    if sp is not None and sp.contract_id not in kalshi_specs_by_tkr:
                        kalshi_specs_by_tkr[sp.contract_id] = sp
                        kalshi_meta_by_tkr[sp.contract_id] = m_copy
        if kalshi_specs_by_tkr:
            all_tkrs = list(kalshi_specs_by_tkr.keys())
            for i in range(0, len(all_tkrs), 80):
                batch = all_tkrs[i : i + 80]
                try:
                    snaps = kalshi.fetch_batch_orderbooks(batch, market_meta=kalshi_meta_by_tkr)
                except Exception:
                    continue
                for snap in snaps:
                    sp = kalshi_specs_by_tkr.get(snap.market_id)
                    if sp is not None and (snap.raw_ladder.asks or snap.raw_ladder.bids):
                        specs_with_books.append((sp, snap))
                        n_kalshi += 1

        # 3. Group strictly by exact FixingKey (zero slug guessing!)
        by_fk: dict[FixingKey, list[tuple[SettlementSpec, LiveBookSnapshot]]] = {}
        seen_cid: set[str] = set()
        for sp, snap in specs_with_books:
            if sp.contract_id in seen_cid:
                continue
            seen_cid.add(sp.contract_id)
            by_fk.setdefault(sp.fixing_key, []).append((sp, snap))

        cluster_summaries: list[dict[str, Any]] = []
        lp_baskets: list[tuple[dict[VenueKind, Fraction], Fraction, Fraction]] = []
        cert_arb_clusters = 0
        total_arb = Fraction(0)
        multi_clusters = 0

        for fk, items in sorted(by_fk.items(), key=lambda kv: (kv[0].fixing_source, kv[0].fixing_end_ms)):
            if len(items) < 2:
                continue
            multi_clusters += 1
            c_specs = [sp for sp, _ in items]
            c_books: list[OrderBookLadder] = [snap.fee_adjusted_ladder for _, snap in items]
            try:
                _mkt, rep = compile_and_certify_portfolio(c_specs, c_books, evaluate_partial_fills=True)
            except Exception as exc:
                cluster_summaries.append({"fixing": fk.var_name, "error": str(exc), "n_contracts": len(items)})
                continue

            if rep.has_certified_arb:
                cert_arb_clusters += 1
                total_arb += rep.complete_net_arb_usd
                # Build unit collateral vector for venue shadow-price LP
                col_by_v: dict[VenueKind, Fraction] = {}
                for sp, snap, pos_q in zip(c_specs, [s for _, s in items], rep.portfolio):
                    if pos_q == 0:
                        continue
                    c_leg = snap.fee_adjusted_ladder.cost(pos_q)
                    if isinstance(c_leg, Fraction):
                        col_by_v[sp.venue] = col_by_v.get(sp.venue, Fraction(0)) + abs(c_leg)
                if col_by_v:
                    lp_baskets.append((col_by_v, rep.complete_net_arb_usd, Fraction(1)))

            cs = {
                "fixing_source": fk.fixing_source,
                "observation_rule": fk.observation_rule.value,
                "fixing_end_ms": fk.fixing_end_ms,
                "n_contracts": len(c_specs),
                "venues": sorted({sp.venue.value for sp in c_specs}),
                "has_certified_arb": rep.has_certified_arb,
                "complete_net_arb_usd": round(float(rep.complete_net_arb_usd), 4),
                "max_partial_fill_loss_usd": round(float(rep.max_partial_fill_loss_usd), 4),
                "active_legs": [
                    {"id": cid, "venue": v.value, "qty": float(q)}
                    for cid, v, q in zip(rep.contract_ids, rep.venues, rep.portfolio)
                    if q != 0
                ],
            }
            cluster_summaries.append(cs)
            ledger.record_decision(
                decision_kind="compiled_fixing_cluster_observation",
                instrument_id=fk.var_name,
                chosen_action="certified_arb" if rep.has_certified_arb else "no_arb",
                books={sp.contract_id: {"best_bid": float(snap.best_bid) if snap.best_bid is not None else None, "best_ask": float(snap.best_ask) if snap.best_ask is not None else None} for sp, snap in items},
                alternatives=[
                    {
                        "filled": list(pc.filled_contract_ids),
                        "missing": list(pc.missing_contract_ids),
                        "worst_net_pnl_usd": round(float(pc.worst_case_net_pnl_usd), 4),
                        "adversarial_world": pc.adversarial_world,
                    }
                    for pc in rep.partial_fill_contingencies
                ],
                metadata=cs,
            )

        sp_k = compute_venue_collateral_shadow_price(
            baskets=lp_baskets,
            venue_budgets=free_cash,
            target_venue=VenueKind.KALSHI,
            delta_usd=Fraction(1),
        )
        sp_p = compute_venue_collateral_shadow_price(
            baskets=lp_baskets,
            venue_budgets=free_cash,
            target_venue=VenueKind.PMUS,
            delta_usd=Fraction(1),
        )
        return ObservationSnapshotSummary(
            ts_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            compiled_pmus_specs=n_pmus,
            compiled_kalshi_specs=n_kalshi,
            distinct_fixing_keys=len(by_fk),
            multi_contract_clusters=multi_clusters,
            certified_arb_clusters=cert_arb_clusters,
            total_certified_arb_usd=round(float(total_arb), 4),
            kalshi_shadow_price_per_dollar=round(float(sp_k.shadow_price_per_dollar), 6),
            pmus_shadow_price_per_dollar=round(float(sp_p.shadow_price_per_dollar), 6),
            clusters=tuple(cluster_summaries),
        )
    finally:
        ledger.close()
        router.close()
        pmus.close()
        kalshi.close()


def main() -> None:
    parser = argparse.ArgumentParser(description="Strictly read-only live semantic compiler & shadow-price observer.")
    parser.add_argument("--db", default="data/semantic_observer.sqlite")
    args = parser.parse_args()
    summary = run_read_only_semantic_observation(db_path=Path(args.db))
    print(json.dumps({
        "ts_utc": summary.ts_utc,
        "compiled_pmus_specs": summary.compiled_pmus_specs,
        "compiled_kalshi_specs": summary.compiled_kalshi_specs,
        "distinct_fixing_keys": summary.distinct_fixing_keys,
        "multi_contract_clusters": summary.multi_contract_clusters,
        "certified_arb_clusters": summary.certified_arb_clusters,
        "total_certified_arb_usd": summary.total_certified_arb_usd,
        "kalshi_shadow_price_per_dollar": summary.kalshi_shadow_price_per_dollar,
        "pmus_shadow_price_per_dollar": summary.pmus_shadow_price_per_dollar,
        "clusters": list(summary.clusters),
    }, indent=2))


if __name__ == "__main__":
    main()
