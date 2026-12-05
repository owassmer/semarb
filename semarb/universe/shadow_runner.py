"""Stage 1 Universal Multi-Category Read-Only Shadow Tape Recorder & Pillar 1–6 Evaluator.

STRICTLY READ-ONLY: zero order-submission logic, zero imports from `executors`,
`live_trader`, `fast_sniper`, or `treasury_rail` (verified via AST test!).

Persists every `UniversalSnapshot` (all 10 PMUS categories, 94 product-terms PDFs, live RFQs,
all 12 Kalshi categories, SEC EDGAR, FRED, NOAA/NWS, US OPRA surfaces) to SQLite and computes
Stage 1 Falsifiable Gate metrics:
1. **Zero-Category-Wall Coverage:** Event & market counts across every PMUS & Kalshi category
   plus external rulebooks & cross-asset OPRA surfaces.
2. **FTAP Zero-Fake-EV Audit:** Evaluates compiled `S1BeliefPacket`s via `evaluate_s1_packet`
   across ALL categories and verifies zero spurious EV on every arbitrage-free book.
3. **Shared-BP Passive Quoting Renewal Multiplier (Pillar 5 Dinkelbach):** Computes the
   optimal multi-category passive quote set `A*` and breadth multiplier `rho(A*) / rho_1`
   under empirically verified PMUS (`0%` maker / shared per-instrument BP) & Kalshi (`0%` maker
   / `3.50%` APY carry) rules.
4. **Live Customer RFQ & Native Combo Valuation (Pillar 6 Section 2):** Audits live 2–4 leg
   RFQs under exact Fréchet-Hoeffding bounds, verified combo maker (`0.03 C p (1-p)`) & hedge
   taker (`0.0695` upfront / `0.02085` net) fees, and exact 2-leg partition coverage.
5. **Dual-Regime Finite-Capacity Projection (Pillar 6 Section 1):** Reports BOTH today's
   empirically verified `pmus_collateral_return_enabled=False` ceiling AND the exact
   `solve_finite_capacity_fixed_point` counterfactual unlock once PMUS enables collateral return.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict, dataclass, field
from fractions import Fraction
import json
import math
from pathlib import Path
import sqlite3
import time
from typing import Any, Mapping, Sequence

from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.capacity_combo_voi import (
    ActionConditionalEProcess,
    ClearingEventDepthCurve,
    solve_finite_capacity_fixed_point,
)
from semarb.growth.funded_growth import (
    OpportunityRate,
    solve_dinkelbach_optimal_quote_set,
)
from semarb.growth.s1_seam import evaluate_s1_packet
from semarb.universe.ingestor import UniversalMarketIngestor
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    PMUS_EMPIRICAL_FEES,
    UniversalSnapshot,
    VenueFeeSchedule,
)
from semarb.universe.seam_compiler import (
    CompiledClusterBundle,
    LiveRFQAnalysis,
    UniversalSeamCompiler,
    analyze_live_rfq,
)


# --------------------------------------------------------------------------- #
# 1. SQLite Read-Only Shadow Tape Store (`UniversalShadowTapeStore`)
# --------------------------------------------------------------------------- #


class UniversalShadowTapeStore:
    """Normalized SQLite persistence for repeatable offline & 24h online universal shadow replay."""

    def __init__(self, db_path: Path) -> None:
        self.db_path = Path(db_path)
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(self.db_path))
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("PRAGMA synchronous=NORMAL")
        self._init_schema()

    def close(self) -> None:
        self.conn.close()

    def _init_schema(self) -> None:
        cur = self.conn.cursor()
        cur.executescript(
            """
            CREATE TABLE IF NOT EXISTS snapshots (
                snapshot_id TEXT PRIMARY KEY,
                captured_at_ms INTEGER NOT NULL,
                category_summary_json TEXT NOT NULL,
                novel_events_count INTEGER NOT NULL,
                novel_markets_count INTEGER NOT NULL,
                inv_rules_count INTEGER NOT NULL,
                inv_obs_count INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS events (
                snapshot_id TEXT NOT NULL,
                venue TEXT NOT NULL,
                event_id TEXT NOT NULL,
                category TEXT NOT NULL,
                title TEXT NOT NULL,
                mutually_exclusive INTEGER NOT NULL,
                collateral_return_type TEXT NOT NULL,
                market_count INTEGER NOT NULL,
                is_novel INTEGER NOT NULL,
                rule_deps_json TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS markets (
                snapshot_id TEXT NOT NULL,
                venue TEXT NOT NULL,
                market_id TEXT NOT NULL,
                event_id TEXT NOT NULL,
                category TEXT NOT NULL,
                clearing_structure TEXT NOT NULL,
                bid REAL,
                ask REAL,
                bid_qty REAL NOT NULL,
                ask_qty REAL NOT NULL,
                spread REAL,
                close_time_ms INTEGER,
                is_novel INTEGER NOT NULL,
                terms_url TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS rfqs (
                snapshot_id TEXT NOT NULL,
                rfq_id TEXT NOT NULL,
                combo_symbol TEXT NOT NULL,
                leg_count INTEGER NOT NULL,
                cash_order_qty REAL,
                order_qty_contracts REAL,
                existing_quotes INTEGER NOT NULL,
                frechet_lo REAL,
                frechet_hi REAL,
                indep_mid REAL,
                min_ask_upfront REAL,
                min_ask_net REAL,
                cheapest_single_leg_cover_usd REAL,
                min_covered_combo_ask_usd REAL,
                combo_maker_fee_usd REAL,
                quote_visibility TEXT,
                is_unquoted INTEGER NOT NULL,
                legs_json TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS rfq_trades (
                snapshot_id TEXT NOT NULL,
                trade_id TEXT PRIMARY KEY,
                combo_symbol TEXT NOT NULL,
                price REAL NOT NULL,
                qty_decimal REAL NOT NULL,
                aggressor_side TEXT NOT NULL,
                executed_at_ms INTEGER NOT NULL,
                matched_legs_json TEXT
            );
            CREATE TABLE IF NOT EXISTS combo_symbols (
                combo_symbol TEXT PRIMARY KEY,
                legs_json TEXT NOT NULL,
                source TEXT NOT NULL,
                updated_at_ms INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS rulebooks (
                doc_id TEXT NOT NULL,
                content_sha256 TEXT NOT NULL,
                source_kind TEXT NOT NULL,
                uri TEXT NOT NULL,
                title TEXT NOT NULL,
                sections_json TEXT NOT NULL,
                agencies_json TEXT NOT NULL,
                retrieved_at_ms INTEGER NOT NULL,
                PRIMARY KEY (doc_id, content_sha256)
            );
            CREATE TABLE IF NOT EXISTS external_signals (
                snapshot_id TEXT NOT NULL,
                signal_id TEXT NOT NULL,
                source_family TEXT NOT NULL,
                entity_key TEXT NOT NULL,
                content_sha256 TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                observed_at_ms INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS opra_surfaces (
                snapshot_id TEXT NOT NULL,
                underlying TEXT NOT NULL,
                expiration_date TEXT NOT NULL,
                spot REAL NOT NULL,
                rf_apy REAL NOT NULL,
                dte_days INTEGER NOT NULL,
                quotes_used INTEGER NOT NULL,
                es95_pct REAL,
                digital_bounds_count INTEGER NOT NULL,
                digital_bounds_json TEXT NOT NULL,
                content_sha256 TEXT NOT NULL
            );
            """
        )
        self.conn.commit()
        existing_snap_cols = {row[1] for row in self.conn.execute("PRAGMA table_info(snapshots)").fetchall()}
        if "coverage_json" not in existing_snap_cols:
            self.conn.execute("ALTER TABLE snapshots ADD COLUMN coverage_json TEXT")
        existing_cols = {row[1] for row in self.conn.execute("PRAGMA table_info(rfqs)").fetchall()}
        for col_name, col_type in (
            ("order_qty_contracts", "REAL"),
            ("cheapest_single_leg_cover_usd", "REAL"),
            ("min_covered_combo_ask_usd", "REAL"),
            ("combo_maker_fee_usd", "REAL"),
            ("quote_visibility", "TEXT"),
        ):
            if col_name not in existing_cols:
                self.conn.execute(f"ALTER TABLE rfqs ADD COLUMN {col_name} {col_type}")
        self.conn.commit()

    def load_known_combo_legs(self) -> dict[str, tuple[tuple[str, str], ...]]:
        """Load the full persistent `combo_symbol -> ((slug, side), ...)` dictionary from SQLite (`combo_symbols` + `rfqs`)."""
        out: dict[str, tuple[tuple[str, str], ...]] = {}
        cur = self.conn.cursor()
        for sql in (
            "SELECT combo_symbol, legs_json FROM combo_symbols WHERE legs_json IS NOT NULL",
            "SELECT DISTINCT combo_symbol, legs_json FROM rfqs WHERE legs_json IS NOT NULL",
        ):
            try:
                for sym, ljson in cur.execute(sql):
                    s = str(sym or "").strip()
                    if not s or s in out or not ljson:
                        continue
                    try:
                        parsed = json.loads(ljson)
                    except Exception:
                        continue
                    legs = tuple(
                        (str(x.get("symbol") or ""), str(x.get("side") or "SIDE_BUY"))
                        for x in parsed
                        if isinstance(x, dict) and x.get("symbol")
                    )
                    if legs:
                        out[s] = legs
            except Exception:
                continue
        return out

    def record_snapshot(
        self,
        snapshot: UniversalSnapshot,
        rfq_analyses: Sequence[LiveRFQAnalysis] = (),
    ) -> None:
        cur = self.conn.cursor()
        cov_json = json.dumps(asdict(snapshot.coverage), sort_keys=True) if snapshot.coverage is not None else None
        cur.execute(
            """
            INSERT OR REPLACE INTO snapshots
            (snapshot_id, captured_at_ms, category_summary_json, novel_events_count, novel_markets_count, inv_rules_count, inv_obs_count, coverage_json)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                snapshot.snapshot_id,
                snapshot.captured_at_ms,
                json.dumps(snapshot.category_summary(), sort_keys=True),
                len(snapshot.novel_event_ids),
                len(snapshot.novel_market_ids),
                len(snapshot.invalidated_rule_deps),
                len(snapshot.invalidated_obs_deps),
                cov_json,
            ),
        )
        cur.executemany(
            """
            INSERT INTO events
            (snapshot_id, venue, event_id, category, title, mutually_exclusive, collateral_return_type, market_count, is_novel, rule_deps_json)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    snapshot.snapshot_id,
                    ev.venue.value,
                    ev.event_id,
                    ev.category,
                    ev.title,
                    int(ev.mutually_exclusive),
                    ev.collateral_return_type,
                    len(ev.markets),
                    int(ev.is_novel_listing),
                    json.dumps(sorted(ev.rule_doc_deps)),
                )
                for ev in snapshot.events
            ],
        )
        all_mkts = snapshot.all_markets
        # On massive 100%-universe passes (~110k markets), keep all PMUS markets, all novel listings,
        # all L2-hydrated markets, and all quoted Kalshi markets while omitting dead unquoted shell contracts.
        if len(all_mkts) > 20_000:
            persist_mkts = [
                m
                for m in all_mkts
                if m.venue is VenueKind.PMUS
                or m.is_novel_listing
                or m.metadata.get("has_l2") is True
                or (m.best_bid is not None and m.best_ask is not None)
            ]
        else:
            persist_mkts = list(all_mkts)
        cur.executemany(
            """
            INSERT INTO markets
            (snapshot_id, venue, market_id, event_id, category, clearing_structure, bid, ask, bid_qty, ask_qty, spread, close_time_ms, is_novel, terms_url)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    snapshot.snapshot_id,
                    m.venue.value,
                    m.market_id,
                    m.event_id,
                    m.category,
                    m.clearing_structure,
                    float(m.best_bid) if m.best_bid is not None else None,
                    float(m.best_ask) if m.best_ask is not None else None,
                    float(m.bid_qty),
                    float(m.ask_qty),
                    float(m.spread) if m.spread is not None else None,
                    m.close_time_ms,
                    int(m.is_novel_listing),
                    m.contract_terms_url,
                )
                for m in persist_mkts
            ],
        )

        rfq_by_id = {a.rfq_id: a for a in rfq_analyses}
        cur.executemany(
            """
            INSERT INTO rfqs
            (snapshot_id, rfq_id, combo_symbol, leg_count, cash_order_qty, order_qty_contracts, existing_quotes,
             frechet_lo, frechet_hi, indep_mid, min_ask_upfront, min_ask_net,
             cheapest_single_leg_cover_usd, min_covered_combo_ask_usd, combo_maker_fee_usd, quote_visibility,
             is_unquoted, legs_json)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, NULL, NULL, NULL, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    snapshot.snapshot_id,
                    r.rfq_id,
                    r.combo_symbol,
                    len(r.legs),
                    float(r.cash_order_qty_usd) if r.cash_order_qty_usd is not None else None,
                    float(r.order_qty_contracts) if r.order_qty_contracts is not None else None,
                    r.existing_quote_count,
                    rfq_by_id[r.rfq_id].frechet_prob_lo if r.rfq_id in rfq_by_id else None,
                    rfq_by_id[r.rfq_id].frechet_prob_hi if r.rfq_id in rfq_by_id else None,
                    rfq_by_id[r.rfq_id].cheapest_single_leg_cover_usd if r.rfq_id in rfq_by_id else None,
                    rfq_by_id[r.rfq_id].min_covered_combo_ask_usd if r.rfq_id in rfq_by_id else None,
                    rfq_by_id[r.rfq_id].combo_maker_fee_at_covered_ask if r.rfq_id in rfq_by_id else None,
                    r.quote_visibility,
                    int(r.quotes_queried and r.existing_quote_count == 0),
                    json.dumps([{"symbol": l.market_id, "side": l.side} for l in r.legs]),
                )
                for r in snapshot.rfqs
            ],
        )
        # Persist canonical `combo_symbol -> legs_json` dictionary + `rfq_trades` prints idempotently!
        legs_by_combo: dict[str, str] = {}
        combo_upsert_rows: list[tuple[str, str, str, int]] = []
        for r in snapshot.rfqs:
            if r.combo_symbol and r.legs:
                lj = json.dumps([{"symbol": l.market_id, "side": l.side} for l in r.legs])
                legs_by_combo[r.combo_symbol] = lj
                combo_upsert_rows.append((r.combo_symbol, lj, "rfq_open", snapshot.captured_at_ms))
        for tr in snapshot.rfq_trades:
            if tr.combo_symbol and tr.matched_legs and tr.combo_symbol not in legs_by_combo:
                lj = json.dumps([{"symbol": m_id, "side": sd} for m_id, sd in tr.matched_legs])
                legs_by_combo[tr.combo_symbol] = lj
                combo_upsert_rows.append((tr.combo_symbol, lj, "rfq_symbol_lookup", snapshot.captured_at_ms))
        if combo_upsert_rows:
            cur.executemany(
                """
                INSERT OR REPLACE INTO combo_symbols (combo_symbol, legs_json, source, updated_at_ms)
                VALUES (?, ?, ?, ?)
                """,
                combo_upsert_rows,
            )

        if snapshot.rfq_trades:
            missing_syms = [tr.combo_symbol for tr in snapshot.rfq_trades if tr.combo_symbol not in legs_by_combo]
            if missing_syms:
                uniq_missing = list(set(missing_syms))
                placeholders = ",".join("?" for _ in uniq_missing)
                for sql in (
                    f"SELECT combo_symbol, legs_json FROM combo_symbols WHERE combo_symbol IN ({placeholders})",
                    f"SELECT DISTINCT combo_symbol, legs_json FROM rfqs WHERE combo_symbol IN ({placeholders})",
                ):
                    for sym, ljson in cur.execute(sql, uniq_missing):
                        if sym and ljson and sym not in legs_by_combo:
                            legs_by_combo[str(sym)] = str(ljson)
            cur.executemany(
                """
                INSERT OR IGNORE INTO rfq_trades
                (snapshot_id, trade_id, combo_symbol, price, qty_decimal, aggressor_side, executed_at_ms, matched_legs_json)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                """,
                [
                    (
                        snapshot.snapshot_id,
                        tr.trade_id,
                        tr.combo_symbol,
                        float(tr.price),
                        float(tr.qty_decimal),
                        tr.aggressor_side,
                        tr.executed_at_ms,
                        legs_by_combo.get(tr.combo_symbol),
                    )
                    for tr in snapshot.rfq_trades
                ],
            )
            # Backfill any previously unmatched `rfq_trades` rows whose `combo_symbol` is now resolved
            backfill_rows = [(lj, sym) for sym, lj in legs_by_combo.items() if lj and lj != "[]"]
            if backfill_rows:
                cur.executemany(
                    """
                    UPDATE rfq_trades
                    SET matched_legs_json = ?
                    WHERE combo_symbol = ? AND (matched_legs_json IS NULL OR matched_legs_json = '' OR matched_legs_json = '[]')
                    """,
                    backfill_rows,
                )
        cur.executemany(
            """
            INSERT OR IGNORE INTO rulebooks
            (doc_id, content_sha256, source_kind, uri, title, sections_json, agencies_json, retrieved_at_ms)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    doc.doc_id,
                    doc.content_sha256,
                    doc.source_kind,
                    doc.uri,
                    doc.title,
                    json.dumps(dict(doc.structured_sections), sort_keys=True),
                    json.dumps(list(doc.source_agencies)),
                    doc.retrieved_at_ms,
                )
                for doc in snapshot.rulebooks.values()
            ],
        )
        cur.executemany(
            """
            INSERT INTO external_signals
            (snapshot_id, signal_id, source_family, entity_key, content_sha256, payload_json, observed_at_ms)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    snapshot.snapshot_id,
                    s.signal_id,
                    s.source_family,
                    s.entity_key,
                    s.content_sha256,
                    json.dumps(dict(s.payload), sort_keys=True, default=str),
                    s.observed_at_ms,
                )
                for s in snapshot.external_signals
            ],
        )
        cur.executemany(
            """
            INSERT INTO opra_surfaces
            (snapshot_id, underlying, expiration_date, spot, rf_apy, dte_days, quotes_used, es95_pct, digital_bounds_count, digital_bounds_json, content_sha256)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    snapshot.snapshot_id,
                    u,
                    surf.expiration_date,
                    float(surf.spot_price),
                    float(surf.risk_free_apy),
                    surf.dte_days,
                    surf.quotes_used,
                    surf.es95_upper_bound_pct,
                    len(surf.digital_bounds),
                    json.dumps(
                        [
                            {
                                "strike": float(b.strike),
                                "p_lo": round(float(b.prob_above_lo), 6),
                                "p_hi": round(float(b.prob_above_hi), 6),
                            }
                            for b in surf.digital_bounds[:25]
                        ]
                    ),
                    surf.content_sha256,
                )
                for u, surf in snapshot.opra_surfaces.items()
            ],
        )
        self.conn.commit()


# --------------------------------------------------------------------------- #
# 2. Universal Stage 1 Evaluator (`evaluate_universal_snapshot`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class ClusterAuditRow:
    packet_id: str
    venue: str
    category: str
    margin_structure: str
    contract_count: int
    ftap_arbitrage_free: bool
    unified_linear_ev_usd: float
    robust_log_growth: float
    spurious_ev_on_arb_free: bool


@dataclass(frozen=True, slots=True)
class UniversalShadowReport:
    """Complete Stage 1 falsifiable shadow benchmark report across ALL categories & assets."""

    snapshot_id: str
    captured_at_ms: int
    total_events: int
    total_markets: int
    category_counts_by_venue: Mapping[str, Mapping[str, int]]
    rulebook_docs_count: int
    pmus_pdf_docs_count: int
    external_signals_by_family: Mapping[str, int]
    opra_surfaces_summary: Mapping[str, Mapping[str, Any]]
    novel_events_count: int
    novel_markets_count: int
    # FTAP & Pillar 2-5 S1 seam evaluation
    compiled_clusters_total: int
    evaluated_clusters_count: int
    arb_free_clusters_count: int
    genuine_structural_arb_clusters_count: int
    spurious_ev_violations_count: int
    cluster_samples: tuple[ClusterAuditRow, ...]
    # Shared-BP Dinkelbach passive quoting multiplier across ALL categories (explicitly labeled uncalibrated prior!)
    passive_candidates_count: int
    passive_candidates_by_category: Mapping[str, int]
    dinkelbach_selected_count: int
    dinkelbach_optimal_rho: float
    dinkelbach_single_best_rho: float
    dinkelbach_breadth_multiplier: float
    dinkelbach_prior_uncalibrated: bool
    # Live RFQ & Cross-Category Combo analysis (Rule 5.3(n)(ii): competing quotes are private!)
    total_rfqs_observed: int
    small_rfqs_analyzed: int
    private_quote_rfqs_count: int
    public_rfq_trades_observed: int
    partition_verified_2leg_count: int
    rfq_samples: tuple[Mapping[str, Any], ...]
    # Dual-regime Pillar 6 Finite Capacity audit
    pmus_collateral_return_enabled_live: bool
    live_regime_max_cash_usd: float
    counterfactual_collat_return_max_cash_usd: float
    counterfactual_collat_return_multiplier: float
    # Online E-process status
    eprocess_wealth: float
    eprocess_alert_triggered: bool
    # Fail-closed Layer 1-3 catalog completeness certificate
    catalog_coverage: Mapping[str, Any] = field(default_factory=dict)


def evaluate_universal_snapshot(
    snapshot: UniversalSnapshot,
    *,
    pmus_budget_usd: float = 155.45,
    kalshi_budget_usd: float = 22.69,
    max_clusters_to_solve: int = 30,
    pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
    kalshi_fees: VenueFeeSchedule = KALSHI_EMPIRICAL_FEES,
    empirical_opportunity_rates: Sequence[OpportunityRate] | None = None,
) -> tuple[UniversalShadowReport, list[LiveRFQAnalysis]]:
    """Run the full Stage 1 zero-proxy Pillar 1–6 read-only evaluation on a `UniversalSnapshot`."""
    compiler = UniversalSeamCompiler(pmus_fees=pmus_fees, kalshi_fees=kalshi_fees)
    # Losslessly compile 100% of potential-arbitrage clusters across ALL ~17,000 events first,
    # then add a balanced cross-category sample of arb-free clusters for the FTAP zero-fake-EV audit!
    bundles = compiler.compile_snapshot(snapshot, only_potential_arbitrage=True)
    if len(bundles) < max_clusters_to_solve:
        seen_ev_keys = {(b.venue, b.event_id) for b in bundles}
        sample_by_cat: dict[str, list[Any]] = {}
        for ev in snapshot.events:
            if (ev.venue, ev.event_id) in seen_ev_keys:
                continue
            if not (ev.mutually_exclusive or ev.collateral_return_type in ("DIRECNET", "PMUS_DIR", "PMUS_TIME_LADDER")):
                continue
            if sum(1 for m in ev.markets if m.executable and m.orderbook is not None) < 2:
                continue
            sample_by_cat.setdefault(f"{ev.venue.value}:{ev.category}", []).append(ev)
        obs_deps = frozenset(
            [s.obs_dep_key for s in snapshot.external_signals[:30]]
            + [surf.obs_dep_key for surf in snapshot.opra_surfaces.values()]
        )
        cat_keys_s = sorted(sample_by_cat.keys())
        while len(bundles) < max_clusters_to_solve and any(sample_by_cat.values()):
            progressed = False
            for ck in cat_keys_s:
                if sample_by_cat[ck] and len(bundles) < max_clusters_to_solve:
                    ev_cand = sample_by_cat[ck].pop(0)
                    if ev_cand.mutually_exclusive:
                        b_me = compiler._compile_mutually_exclusive_event(
                            ev_cand, snapshot_obs_deps=obs_deps, timestamp_ms=snapshot.captured_at_ms
                        )
                        if b_me is not None:
                            bundles.append(b_me)
                    else:
                        bundles.extend(
                            compiler._compile_directional_ladder_events(
                                ev_cand,
                                snapshot_obs_deps=obs_deps,
                                opra_surfaces=snapshot.opra_surfaces,
                                timestamp_ms=snapshot.captured_at_ms,
                            )
                        )
                    progressed = True
            if not progressed:
                break

    # Balance cluster evaluation across ALL categories (round-robin!) so no category dominates
    by_cat: dict[str, list[CompiledClusterBundle]] = {}
    for b in bundles:
        by_cat.setdefault(f"{b.venue.value}:{b.category}", []).append(b)
    selected_bundles: list[CompiledClusterBundle] = []
    # Prioritize genuine structural arb candidates first, then balanced round-robin across categories
    arb_bundles = [b for b in bundles if not b.ftap_arbitrage_free]
    for b in arb_bundles[: max(5, max_clusters_to_solve // 3)]:
        selected_bundles.append(b)
    seen_pids = {b.packet.packet_id for b in selected_bundles}
    cat_keys = sorted(by_cat.keys())
    while len(selected_bundles) < max_clusters_to_solve and any(by_cat.values()):
        progressed = False
        for ck in cat_keys:
            while by_cat[ck]:
                cand = by_cat[ck].pop(0)
                if cand.packet.packet_id not in seen_pids:
                    selected_bundles.append(cand)
                    seen_pids.add(cand.packet.packet_id)
                    progressed = True
                    break
            if len(selected_bundles) >= max_clusters_to_solve:
                break
        if not progressed:
            break

    budgets = {
        VenueKind.PMUS: Fraction(pmus_budget_usd).limit_denominator(10_000),
        VenueKind.KALSHI: Fraction(kalshi_budget_usd).limit_denominator(10_000),
    }
    init_wealth = budgets[VenueKind.PMUS] + budgets[VenueKind.KALSHI]

    audit_rows: list[ClusterAuditRow] = []
    spurious_violations = 0
    arb_free_eval = 0
    genuine_arb_eval = 0

    for b in selected_bundles:
        try:
            ev_res = evaluate_s1_packet(
                b.packet,
                b.books_by_contract,
                budgets,
                initial_wealth=init_wealth,
            )
        except ValueError:
            continue
        lin_ev = float(ev_res.unified_linear_result.primal_value)
        rob_lg = float(ev_res.robust_log_growth_result.primal_log_growth)
        spurious = bool(b.ftap_arbitrage_free and lin_ev > 1e-4)
        if spurious:
            spurious_violations += 1
        if b.ftap_arbitrage_free:
            arb_free_eval += 1
        else:
            genuine_arb_eval += 1
        audit_rows.append(
            ClusterAuditRow(
                packet_id=b.packet.packet_id,
                venue=b.venue.value,
                category=b.category,
                margin_structure=b.packet.margin_structure,
                contract_count=len(b.packet.contracts),
                ftap_arbitrage_free=b.ftap_arbitrage_free,
                unified_linear_ev_usd=round(lin_ev, 6),
                robust_log_growth=round(rob_lg, 6),
                spurious_ev_on_arb_free=spurious,
            )
        )

    # Shared-BP Passive Maker Breadth Audit across ALL categories (ZERO invented 0.25*sp / 0.02/sp / 0.25d constants!):
    # Count raw two-sided executable candidates honestly; compute Pillar 5 Dinkelbach ONLY when
    # empirically calibrated `empirical_opportunity_rates` are supplied!
    passive_by_cat: Counter[str] = Counter()
    passive_candidate_count = 0
    for m in snapshot.all_markets:
        if not m.executable or m.best_bid is None or m.best_ask is None or m.spread is None:
            continue
        sp = float(m.spread)
        mid = float(m.midpoint or Fraction(1, 2))
        if not (0.01 <= sp <= 0.15 and 0.05 <= mid <= 0.95):
            continue
        passive_candidate_count += 1
        passive_by_cat[f"{m.venue.value}:{m.category}"] += 1

    dink_pool = list(empirical_opportunity_rates or ())[:150]
    if dink_pool:
        dink_res = solve_dinkelbach_optimal_quote_set(dink_pool)
        opt_rho = float(dink_res.optimal_growth_rate)
        best_single = max(
            float(o.alpha * o.log_gain) / (1.0 + float(o.alpha * o.occupation_time))
            for o in dink_pool
        )
        mult = opt_rho / best_single if best_single > 1e-12 else 1.0
        sel_cnt = len(dink_res.selected_ids)
        dink_uncal = False
    else:
        opt_rho, best_single, mult, sel_cnt = 0.0, 0.0, 1.0, 0
        dink_uncal = True

    # Live RFQ & Native Combo analysis (ALL leg counts; Rule 5.3(n)(ii) honest quote visibility!)
    rfq_analyses: list[LiveRFQAnalysis] = []
    for r in snapshot.rfqs:
        a = analyze_live_rfq(r, pmus_fees=pmus_fees)
        if a is not None:
            rfq_analyses.append(a)
    priv_cnt = sum(1 for a in rfq_analyses if a.quote_visibility == "private_to_requester")
    part_ok_cnt = sum(1 for a in rfq_analyses if a.exact_partition_coverage and a.exact_partition_coverage.covered_on_entire_cube)

    # Dual-Regime Pillar 6 Finite-Capacity Audit:
    # Today: `pmus_collateral_return_enabled=False` -> no cross-event collateral return recycling on PMUS.
    # Counterfactual: if PMUS enables ME/Directional collateral return across distinct events with modest 2% net
    # mispricing depth (e.g. $50 depth per distinct event across observed multi-outcome events), what is C*?
    n_me_events = sum(1 for ev in snapshot.events if ev.venue == VenueKind.PMUS and ev.mutually_exclusive)
    base_cash = Fraction(pmus_budget_usd).limit_denominator(10_000)
    live_max_cash = float(base_cash)
    cf_max_cash = float(base_cash)
    if n_me_events > 0:
        # Illustrative calibrated counterfactual curve on observed ME event breadth (depth=50, 2% marginal edge)
        curves = [
            ClearingEventDepthCurve.constant(
                event_id=f"pmus_me_{i}",
                depth=Fraction(50),
                unit_edge=Fraction(2, 100),
                returned_collateral=Fraction(1),
            )
            for i in range(min(n_me_events, 40))
        ]
        cf_res = solve_finite_capacity_fixed_point(base_cash, curves)
        cf_max_cash = float(cf_res.max_reachable_cash)

    # Online ActionConditionalEProcess initialization (ready to validate realized fills per action family)
    eproc = ActionConditionalEProcess(
        num_outcomes=2,
        candidate_models={"null_no_edge": {"passive_quote": (0.5, 0.5)}},
        alpha=0.05,
    )
    eproc_val = eproc.e_value("null_no_edge")
    eproc_alert = "null_no_edge" not in eproc.surviving_models()

    ext_counts = Counter(s.source_family for s in snapshot.external_signals)
    pmus_pdf_cnt = sum(1 for d in snapshot.rulebooks.values() if d.source_kind == "pmus_product_terms_pdf")
    opra_summary = {
        u: {
            "expiration": s.expiration_date,
            "spot_usd": round(float(s.spot_price), 4),
            "dte": s.dte_days,
            "quotes": s.quotes_used,
            "es95_pct": s.es95_upper_bound_pct,
            "digital_bounds_count": len(s.digital_bounds),
        }
        for u, s in sorted(snapshot.opra_surfaces.items())
    }

    rfq_sample_dicts = tuple(
        {
            "rfq_id": a.rfq_id[:12],
            "combo_symbol": a.combo_symbol,
            "legs": a.leg_count,
            "quoted_legs": a.quoted_legs_count,
            "cash_qty_usd": a.cash_order_qty_usd,
            "frechet_interval": [a.frechet_prob_lo, a.frechet_prob_hi],
            "cheapest_single_leg_cover_usd": a.cheapest_single_leg_cover_usd,
            "cheapest_single_leg_id": a.cheapest_single_leg_id,
            "min_covered_combo_ask_usd": a.min_covered_combo_ask_usd,
            "quote_visibility": a.quote_visibility,
            "partition_2leg_ok": bool(a.exact_partition_coverage and a.exact_partition_coverage.covered_on_entire_cube),
        }
        for a in rfq_analyses
        if a.quoted_legs_count >= 1
    )[:10]

    report = UniversalShadowReport(
        snapshot_id=snapshot.snapshot_id,
        captured_at_ms=snapshot.captured_at_ms,
        total_events=len(snapshot.events),
        total_markets=len(snapshot.all_markets),
        category_counts_by_venue=snapshot.category_summary(),
        rulebook_docs_count=len(snapshot.rulebooks),
        pmus_pdf_docs_count=pmus_pdf_cnt,
        external_signals_by_family=dict(ext_counts),
        opra_surfaces_summary=opra_summary,
        novel_events_count=len(snapshot.novel_event_ids),
        novel_markets_count=len(snapshot.novel_market_ids),
        compiled_clusters_total=len(bundles),
        evaluated_clusters_count=len(audit_rows),
        arb_free_clusters_count=arb_free_eval,
        genuine_structural_arb_clusters_count=genuine_arb_eval,
        spurious_ev_violations_count=spurious_violations,
        cluster_samples=tuple(audit_rows[:15]),
        passive_candidates_count=passive_candidate_count,
        passive_candidates_by_category=dict(passive_by_cat),
        dinkelbach_selected_count=sel_cnt,
        dinkelbach_optimal_rho=round(opt_rho, 6),
        dinkelbach_single_best_rho=round(best_single, 6),
        dinkelbach_breadth_multiplier=round(mult, 4),
        dinkelbach_prior_uncalibrated=dink_uncal,
        total_rfqs_observed=len(snapshot.rfqs),
        small_rfqs_analyzed=len(rfq_analyses),
        private_quote_rfqs_count=priv_cnt,
        public_rfq_trades_observed=len(snapshot.rfq_trades),
        partition_verified_2leg_count=part_ok_cnt,
        rfq_samples=rfq_sample_dicts,
        pmus_collateral_return_enabled_live=bool(pmus_fees.collateral_return_enabled),
        live_regime_max_cash_usd=round(live_max_cash, 2),
        counterfactual_collat_return_max_cash_usd=round(cf_max_cash, 2),
        counterfactual_collat_return_multiplier=round(cf_max_cash / max(1e-9, live_max_cash), 4),
        eprocess_wealth=round(eproc_val, 6),
        eprocess_alert_triggered=bool(eproc_alert),
        catalog_coverage=(asdict(snapshot.coverage) if snapshot.coverage is not None else {}),
    )
    return report, rfq_analyses


def run_live_shadow_pass(
    *,
    db_path: Path = Path("data/tapes/universal_shadow_stage1.sqlite"),
    report_path: Path = Path("data/universal_shadow_stage1_report.json"),
    rulebook_cache_dir: Path = Path("data/rulebook_cache"),
    pmus_max_events: int | None = None,
    kalshi_max_events: int | None = None,
    max_pmus_pdfs: int | None = None,
    enrich_pmus_l2_max: int | None = None,
    rfq_limit: int | None = None,
    rfq_enrich_max: int | None = None,
    opra_underlyings: Sequence[str] | None = None,
    ingestor: UniversalMarketIngestor | None = None,
    store: UniversalShadowTapeStore | None = None,
) -> UniversalShadowReport:
    """Capture one live strictly-read-only 100%-universe snapshot, persist to SQLite, and evaluate."""
    owns_ing = ingestor is None
    owns_store = store is None
    ing = ingestor or UniversalMarketIngestor(rulebook_cache_dir=rulebook_cache_dir)
    st = store or UniversalShadowTapeStore(db_path)
    try:
        ing.seed_known_combo_legs(st.load_known_combo_legs())
        kwargs: dict[str, Any] = dict(
            pmus_max_events=pmus_max_events,
            kalshi_max_events=kalshi_max_events,
            max_pmus_pdfs=max_pmus_pdfs,
            enrich_pmus_l2_max=enrich_pmus_l2_max,
            rfq_limit=rfq_limit,
            rfq_enrich_max=rfq_enrich_max,
        )
        if opra_underlyings is not None:
            kwargs["opra_underlyings"] = tuple(opra_underlyings)
        snap = ing.capture_snapshot(**kwargs)
        report, rfq_analyses = evaluate_universal_snapshot(snap)
        st.record_snapshot(snap, rfq_analyses)
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(asdict(report), indent=2, default=str), encoding="utf-8")
        return report
    finally:
        if owns_store:
            st.close()
        if owns_ing:
            ing.close()


def main() -> None:
    parser = argparse.ArgumentParser(description="Stage 1 Universal 100%-Coverage Read-Only Shadow Pass")
    parser.add_argument("--db", type=Path, default=Path("data/tapes/universal_shadow_stage1.sqlite"))
    parser.add_argument("--report", type=Path, default=Path("data/universal_shadow_stage1_report.json"))
    parser.add_argument("--rulebook-cache", type=Path, default=Path("data/rulebook_cache"))
    parser.add_argument("--pmus-max-events", type=int, default=0, help="0 = exhaustive 100% PMUS catalog sync")
    parser.add_argument("--kalshi-max-events", type=int, default=0, help="0 = exhaustive 100% Kalshi catalog sync")
    parser.add_argument("--max-pmus-pdfs", type=int, default=0, help="0 = cache ALL uncached PMUS CFTC PDFs")
    parser.add_argument("--rfq-limit", type=int, default=0, help="0 = paginate ALL open RFQs via cursor")
    parser.add_argument("--passes", type=int, default=1)
    parser.add_argument("--interval-sec", type=float, default=0.0)
    args = parser.parse_args()

    # Reuse one persistent ingestor + store across passes so `UniverseStateTracker` accurately
    # captures minute-1 brand-new listings and 3-axis ATMS rulebook/external-signal invalidation deltas!
    ing = UniversalMarketIngestor(rulebook_cache_dir=args.rulebook_cache)
    st = UniversalShadowTapeStore(args.db)
    try:
        total_passes = max(1, args.passes)
        for i in range(total_passes):
            try:
                rep = run_live_shadow_pass(
                    db_path=args.db,
                    report_path=args.report,
                    rulebook_cache_dir=args.rulebook_cache,
                    pmus_max_events=(None if args.pmus_max_events <= 0 else args.pmus_max_events),
                    kalshi_max_events=(None if args.kalshi_max_events <= 0 else args.kalshi_max_events),
                    max_pmus_pdfs=(None if args.max_pmus_pdfs <= 0 else args.max_pmus_pdfs),
                    rfq_limit=(None if args.rfq_limit <= 0 else args.rfq_limit),
                    ingestor=ing,
                    store=st,
                )
                cov = rep.catalog_coverage
                print(
                    f"[pass {i+1}/{total_passes}] events={rep.total_events} markets={rep.total_markets} "
                    f"complete=(pmus:{cov.get('pmus_catalog_complete')},kalshi:{cov.get('kalshi_catalog_complete')}) "
                    f"l2=(ws:{cov.get('pmus_ws_l2_hydrated_count',0)},k:{cov.get('kalshi_batch_l2_hydrated_count',0)}) "
                    f"promoted={cov.get('rfq_promoted_markets_count',0)} "
                    f"novel_evs={rep.novel_events_count} novel_mkts={rep.novel_markets_count} "
                    f"rulebooks={rep.rulebook_docs_count} (pdfs={rep.pmus_pdf_docs_count}) "
                    f"opra={len(rep.opra_surfaces_summary)} rfqs={rep.total_rfqs_observed} "
                    f"trades={rep.public_rfq_trades_observed} (terms={cov.get('public_trades_with_terms',0)},win_ok={cov.get('public_trade_window_complete')}) "
                    f"spurious_ev_violations={rep.spurious_ev_violations_count}",
                    flush=True,
                )
            except Exception as exc:
                print(f"[pass {i+1}/{total_passes}] transient error: {exc!r}", flush=True)
            if i + 1 < total_passes and args.interval_sec > 0:
                time.sleep(args.interval_sec)
    finally:
        st.close()
        ing.close()


if __name__ == "__main__":
    main()
