"""Replay S1's governed cash readout against candidate positions and recorded books."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
import json
from time import perf_counter
from typing import Any, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.growth.s1_cash_projection import price_cash_relation
from semarb.growth.s1_seam_consumer import market_to_listing_dict
from semarb.growth.s1_workspace_cash import CASH_COMPILER_MODEL, ListingIdentity, WorkspaceCashReader
from semarb.latent.controller import BothSidesDecision
from semarb.universe.models import UniversalMarket, UniversalSnapshot, sha256_canonical


@dataclass(frozen=True, slots=True)
class CashCandidate:
    venue: str
    event_id: str
    markets: tuple[UniversalMarket, ...]
    signed_quantity: Fraction
    cost_per_unit: Fraction
    touch_quantity: Fraction

    @property
    def modeled_unit_payout_surplus(self) -> Fraction:
        return (self.signed_quantity - self.cost_per_unit) * self.touch_quantity


def cash_candidates(
    snapshot: UniversalSnapshot, decisions: Sequence[BothSidesDecision],
) -> tuple[tuple[CashCandidate, ...], tuple[ListingIdentity, ...]]:
    """Measure both the offered full basket and the controller's proposed short basket."""
    markets = {(market.venue, market.market_id): market for market in snapshot.all_markets}
    candidates = []
    missing_fees: set[ListingIdentity] = set()
    for decision in decisions:
        if decision.strategy_family != "settlement_scope":
            continue
        venue, = decision.venues
        scope = tuple(markets[venue, mid] for mid in decision.diagnostics["market_ids"])
        candidates.append(CashCandidate(
            venue.value, scope[0].event_id, scope, Fraction(-1),
            -Fraction(str(decision.diagnostics["break_even_total_payout"])),
            Fraction(str(decision.diagnostics["equal_quantity"])),
        ))
    for event in snapshot.events:
        if not event.mutually_exclusive or len(event.markets) < 2:
            continue
        if any(not market.executable or market.best_ask is None or market.ask_qty <= 0 for market in event.markets):
            continue
        errors = {(market.venue.value, market.market_id) for market in event.markets
                  if market.fee_schedule is None or market.fee_schedule.venue != market.venue}
        if errors:
            missing_fees.update(errors)
            continue
        cost = sum((market.best_ask + market.fee_schedule.taker_fee_upfront(market.best_ask)
                    for market in event.markets), Fraction(0))
        if cost < 1:
            candidates.append(CashCandidate(event.venue.value, event.event_id, event.markets, Fraction(1), cost,
                                            min(market.ask_qty for market in event.markets)))
    return tuple(candidates), tuple(sorted(missing_fees))


def scope_evidence(
    snapshot: UniversalSnapshot, markets: Sequence[UniversalMarket],
) -> tuple[tuple[dict[str, str], ...], dict[ListingIdentity, tuple[str, ...]]]:
    """Submit exact listing passages and the attached governing and record evidence."""
    dependencies = set().union(*(market.rule_doc_deps for market in markets))
    documents = {
        doc.uri: {"doc_id": doc.uri, "doc_title": doc.title, "text": doc.raw_text}
        for doc in snapshot.rulebooks.values()
        if doc.rule_dep_key in dependencies and doc.retrieved_at_ms <= snapshot.as_of_ms
    } if dependencies else {}
    facts = {}
    observations = {record.obs_dep_key: json.dumps(asdict(record), default=str, sort_keys=True)
                    for record in snapshot.visible_external_signals}
    for market in markets:
        listing = market.venue.value, market.market_id
        doc_id = json.dumps(listing)
        text = market_to_listing_dict(market)["description"] or market.title
        doc = snapshot.rulebooks.get(market.contract_terms_url)
        if doc and doc.retrieved_at_ms <= snapshot.as_of_ms:
            documents[doc.uri] = {"doc_id": doc.uri, "doc_title": doc.title, "text": doc.raw_text}
        if market.rules_text and (doc is None or market.rules_text != doc.raw_text) and market.rules_text != text:
            documents[f"{doc_id}/terms"] = {"doc_id": f"{doc_id}/terms", "doc_title": market.title,
                                              "text": market.rules_text}
        documents[doc_id] = {"doc_id": doc_id, "doc_title": f"Listing {doc_id}", "text": text}
        rows = []
        if record := market.metadata.get("source_observation"):
            # Legacy source rows include a displayed market quote and its refresh
            # clocks. The tape and the book retain these independently of cash evidence.
            record = {key: value for key, value in record.items()
                      if key not in {"outcomePrices", "updatedAt", "updated_time"}}
            if record:
                rows.append(json.dumps({"listing": listing, "venue_record": record}, default=str, sort_keys=True))
        rows.extend(observations[key] for key in sorted(market.external_obs_deps & observations.keys()))
        facts[listing] = tuple(rows)
    return tuple(documents.values()), facts


def evaluate_cash_candidate(
    snapshot: UniversalSnapshot, candidate: CashCandidate, reader: WorkspaceCashReader, *, valuation_seconds: float,
) -> dict[str, Any]:
    instruments = tuple(sorted(candidate.markets, key=lambda market: (market.venue.value, market.market_id)))
    keys = tuple((market.venue.value, market.market_id) for market in instruments)
    started = perf_counter()
    readout = reader.read(keys)
    readout_seconds = perf_counter() - started
    positions = (candidate.signed_quantity,) * len(instruments)
    read = readout.relation.counterexample(positions, candidate.cost_per_unit, timeout_ms=reader.timeout_ms)
    books = tuple(m.orderbook if m.metadata.get("has_l2") is True and m.book_received_at_ms is not None
                  and m.book_received_at_ms <= snapshot.as_of_ms and (m.close_time_ms is None or snapshot.as_of_ms < m.close_time_ms)
                  else None for m in instruments)
    has_native = all(book is not None for book in books)
    proof_started = perf_counter()
    bracket = price_cash_relation(readout.relation, tuple(book or OrderBookLadder() for book in books),
                                  valuation_seconds=valuation_seconds,
                                  total_cash=readout.totality["status"] == "equivalent") if has_native else None
    return {
        "scope_id": sha256_canonical(keys), "event_id": candidate.event_id, "venue": candidate.venue,
        "instruments": keys, "side": "buy" if candidate.signed_quantity > 0 else "sell",
        "touch_quantity": candidate.touch_quantity, "modeled_unit_payout_surplus_usd": candidate.modeled_unit_payout_surplus,
        "conditional_execution_cost_per_unit": candidate.cost_per_unit,
        "native_books": sum(book is not None for book in books),
        "books_as_of_ms": snapshot.as_of_ms, "readout_seconds": readout_seconds,
        "omission_tail_by_publisher": readout.omission_tail_by_publisher,
        "open_dependencies": readout.open_dependencies,
        "cash_totality": dict(readout.totality), "cash_read": asdict(read),
        "conditional_gross_bracket": asdict(bracket) if bracket else None,
        "valuation_seconds": perf_counter() - proof_started,
        "s1_read_trace": readout.read_trace.to_dict(),
        "credal_states": {owner: state.to_dict() for owner, state in readout.credal_states.items()},
        "publications": tuple(pub.to_dict() for pub in readout.publications),
    }


def research_cash_snapshot(
    snapshot: UniversalSnapshot,
    decisions: Sequence[BothSidesDecision],
    reader: WorkspaceCashReader,
    *,
    events: frozenset[str],
    valuation_seconds: float,
) -> dict[str, Any]:
    """Advance the evidence once and price the requested cash projections on these books."""
    candidates, missing_fees = cash_candidates(snapshot, decisions)
    selected = tuple(candidate for candidate in candidates if not events or candidate.event_id in events)
    before = dict(reader.client.requests)
    keys = set(reader.records) | {
        (market.venue.value, market.market_id) for candidate in selected for market in candidate.markets
    }
    documents, records = scope_evidence(snapshot, tuple(
        market for market in snapshot.all_markets if (market.venue.value, market.market_id) in keys
    ))
    reader.observe(documents, records)
    reads = []
    for candidate in selected:
        try:
            read = evaluate_cash_candidate(snapshot, candidate, reader, valuation_seconds=valuation_seconds)
        except (RuntimeError, ValueError, KeyError) as exc:
            read = {"venue": candidate.venue, "event_id": candidate.event_id,
                    "error": str(exc), "error_kind": type(exc).__name__}
        reads.append(read)
    buys = tuple(candidate for candidate in candidates if candidate.signed_quantity > 0)
    return {
        "compiler_model": CASH_COMPILER_MODEL,
        "candidates": len(candidates),
        "buy_baskets": len(buys),
        "sell_baskets": len(candidates) - len(buys),
        "conditional_buy_touch_surplus_usd": sum((c.modeled_unit_payout_surplus for c in buys), Fraction(0)),
        "reads": reads,
        "listings_with_missing_execution_fees": missing_fees,
        "model_requests": {name: count - before[name] for name, count in reader.client.requests.items()},
        "workspace_corpus_version": reader.workspace.corpus_version,
    }
