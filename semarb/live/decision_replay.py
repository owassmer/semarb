"""Run the funded controller on recorded decision inputs and report observed capacity."""

from __future__ import annotations

from collections import Counter
from contextlib import ExitStack, closing
from dataclasses import asdict
from fractions import Fraction
from pathlib import Path
from time import perf_counter
from typing import TYPE_CHECKING, Any, Sequence

from semarb.growth.s1_seam_consumer import S1SettlementInquiryConsumer
from semarb.latent.controller import DecisionActionKind, UniversalBothSidesController
from semarb.universe.shadow_runner import UniversalShadowTapeStore

if TYPE_CHECKING:
    from semarb.growth.s1_workspace_cash import WorkspaceCashReader
    from semarb.live.universal_executor import UniversalExecutionEngine


def replay_funded_decisions(
    paths: Sequence[Path],
    engine: UniversalExecutionEngine,
    controller: UniversalBothSidesController,
    *,
    s1_inquiry_consumer: S1SettlementInquiryConsumer | None = None,
    max_standalone_drawdown_usd: float | None = None,
    s1_cash_reader: WorkspaceCashReader | None = None,
    s1_research_scopes: frozenset[str] = frozenset(),
    s1_valuation_seconds: float = 10.0,
) -> dict[str, Any]:
    """Price each published capture in receipt order against the stated buying power.

    Historical live fills belong to account evidence. The replay writes its
    decisions to the ledger with a replay arm and measures concurrent book depth
    at each capture. A later capture can display the same resting orders.
    """
    reports: list[dict[str, Any]] = []
    input_counts: list[dict[str, Any]] = []
    with ExitStack() as stack:
        captures = []
        for path in paths:
            tape = stack.enter_context(closing(UniversalShadowTapeStore(path, read_only=True)))
            clocks = tape.capture_times()
            prints, premium = tape.conn.execute("SELECT count(*),sum(price * qty_decimal) FROM rfq_trades").fetchone()
            source = {
                "path": str(path), "captures": len(clocks), "without_publication_clock": sum(c is None for _, _, c in clocks),
                "rfq_prints": prints, "rfq_premium_usd": round(premium or 0.0, 6),
                "rfq_observations": tape.conn.execute("SELECT count(*) FROM rfqs").fetchone()[0],
                "priced_captures": 0, "without_versioned_inputs": 0,
            }
            input_counts.append(source)
            captures.extend((c, i, tape, source) for i, _, c in clocks if c is not None)

        for available, capture_id, tape, source in sorted(captures, key=lambda item: (item[0], item[1], str(item[2].db_path))):
            snap = tape.load_decision_snapshot(capture_id, as_of_ms=available)
            if snap is None:
                source["without_versioned_inputs"] += 1
                continue
            started = perf_counter()
            summary, books, _ = engine.price_market_snapshot(
                controller, snap, s1_inquiry_consumer=s1_inquiry_consumer,
                max_standalone_drawdown_usd=max_standalone_drawdown_usd,
            )
            source["priced_captures"] += 1
            selected = set(summary.sequence_allocation.selected_candidate_ids if summary.sequence_allocation else ())
            selected_arbs = [d for d in summary.decisions if d.decision_id in selected
                             and d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB]
            priced_scopes = [d.verified_bracket for d in summary.decisions if d.verified_bracket is not None]
            depth: dict[str, dict[str, Any]] = {}
            markets = Counter(m.venue.value for m in snap.all_markets if m.executable)
            for (venue, _), book in books.items():
                row = depth.setdefault(venue.value, {"books": 0, "levels": 0, "touch_buying_power_usd": Fraction(0),
                                                       "behind_touch_buying_power_usd": Fraction(0)})
                row["books"] += 1
                for levels, buying_yes in ((book.asks, True), (book.bids, False)):
                    row["levels"] += len(levels)
                    for index, level in enumerate(levels):
                        field = "touch_buying_power_usd" if index == 0 else "behind_touch_buying_power_usd"
                        row[field] += level.quantity * (level.price if buying_yes else 1 - level.price)
            for fields in depth.values():
                for field in ("touch_buying_power_usd", "behind_touch_buying_power_usd"):
                    fields[field] = round(float(fields[field]), 6)

            allocations = [{
                "decision_id": d.decision_id, "floor_after_upfront_fees_usd": d.certified_net_surplus_upfront_usd,
                "maximum_incomplete_fill_loss_usd": d.funded_policy.partial_fill_plan.max_unhedged_loss_usd,
                "buying_power_usd": d.funded_policy.incremental_buying_power_usd,
                "legs": [asdict(leg) for leg in d.legs],
            } for d in selected_arbs]
            alternatives = tuple({
                "decision_id": d.decision_id, "action": d.action_kind.value, "query": d.recommended_signal_query,
                "floor_after_upfront_fees_usd": d.certified_net_surplus_upfront_usd,
                "scope_input_digest": d.verified_bracket.input_digest if d.verified_bracket else None,
                **({"scope_supervision": record} if (record := d.diagnostics.get("scope_supervision")) else {}),
            } for d in summary.decisions)
            cash_research = None
            if s1_cash_reader is not None:
                from semarb.live.s1_research import cash_candidates, evaluate_cash_candidate

                candidates = cash_candidates(snap, summary.decisions, {
                    controller.pmus_fees.venue: controller.pmus_fees,
                    controller.kalshi_fees.venue: controller.kalshi_fees,
                })
                cash_research = {"candidates": len(candidates), "buy_baskets": 0, "sell_baskets": 0,
                                 "conditional_buy_touch_surplus_usd": Fraction(0), "reads": []}
                for candidate in candidates:
                    if candidate.signed_quantity > 0:
                        cash_research["buy_baskets"] += 1
                        cash_research["conditional_buy_touch_surplus_usd"] += candidate.modeled_unit_payout_surplus
                    else:
                        cash_research["sell_baskets"] += 1
                    if s1_research_scopes and candidate.event_id not in s1_research_scopes:
                        continue
                    try:
                        read = evaluate_cash_candidate(snap, candidate, s1_cash_reader,
                                                       valuation_seconds=s1_valuation_seconds)
                    except (RuntimeError, ValueError, KeyError) as exc:
                        read = {"venue": candidate.venue.value, "event_id": candidate.event_id,
                                "error": str(exc), "error_kind": type(exc).__name__}
                    cash_research["reads"].append(read)
            journal_id = engine.execution_ledger.record_decision(
                policy="funded_controller", commit_sha="", arm="recorded_inputs", ts_ms=available,
                action={"selected_candidate_ids": sorted(selected), "structural_allocations": allocations},
                state={"snapshot_id": capture_id, "tape": str(tape.db_path), "available_at_ms": available,
                       "free_buying_power_by_venue": {v.value: cash for v, cash in engine.free_bp_by_venue.items()}},
                alternatives=alternatives if cash_research is None else (*alternatives, {"s1_cash_research": cash_research}),
            )
            reports.append({
                "snapshot_id": capture_id, "available_at_ms": available, "events": len(snap.events),
                "executable_listings": dict(markets), "native_depth_by_venue": depth, "rulebooks": len(snap.rulebooks),
                "rfqs": len(snap.rfqs), "signed_public_prints": sum(bool(t.matched_legs) for t in snap.rfq_trades),
                "source_observations": len(snap.visible_external_signals), "option_surfaces": len(snap.opra_surfaces),
                "semantic_search_publication_id": summary.discovery.search_publication_id,
                "s1_publication_error": (s1_inquiry_consumer.publication_store.error
                                         if s1_inquiry_consumer and s1_inquiry_consumer.publication_store else None),
                **({"s1_cash_research": cash_research} if cash_research is not None else {}),
                "s1_scope_publications": [{
                    "scope_id": record["scope_id"],
                    "publication": record["publication"],
                    "input_digest": record["input_digest"],
                    "worlds": len(record["worlds"]),
                    "priced": record["bracket"] is not None,
                    "resolved_payout_inquiries": record["resolved_payout_inquiries"],
                    "payoff_bounds_by_contract": {
                        contract["key"]: [
                            str(min(map(Fraction, contract["payoffs"][0]))),
                            str(max(map(Fraction, contract["payoffs"][1]))),
                        ] for contract in record["contracts"]
                    },
                } for evidence in alternatives if (record := evidence.get("scope_supervision"))],
                "actions": dict(summary.action_counts), "verified_scopes": len(priced_scopes),
                "largest_verified_scope_gross_upper_usd": max((float(s.bracket.upper_bound) for s in priced_scopes), default=None),
                "selected_structural_policies": len(selected_arbs),
                "selected_structural_buying_power_usd": round(sum(a["buying_power_usd"] for a in allocations), 6),
                "selected_structural_floor_usd": round(sum(a["floor_after_upfront_fees_usd"] for a in allocations), 6),
                "selected_structural_allocations": allocations, "decision_ledger_id": journal_id,
                "elapsed_seconds": round(perf_counter() - started, 6),
            })

    return {
        "inputs": input_counts, "captures": reports,
        "buying_power_scenario_usd": {v.value: cash for v, cash in engine.free_bp_by_venue.items()},
        "account_execution_observations": 0, "observed_cash_recovery_hours": None,
    }
