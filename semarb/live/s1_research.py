"""Replay S1's governed cash readout against candidate positions and recorded books."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
import json
from time import perf_counter
from typing import Any, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_cash_projection import price_cash_relation
from semarb.growth.s1_seam_consumer import market_to_listing_dict
from semarb.growth.s1_workspace_cash import WorkspaceCashReader
from semarb.latent.controller import BothSidesDecision
from semarb.universe.models import UniversalMarket, UniversalSnapshot, VenueFeeSchedule, sha256_canonical


@dataclass(frozen=True, slots=True)
class CashCandidate:
    venue: VenueKind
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
    fee_schedules: dict[VenueKind, VenueFeeSchedule],
) -> tuple[CashCandidate, ...]:
    """Measure both the offered full basket and the controller's proposed short basket."""
    markets = {(market.venue, market.market_id): market for market in snapshot.all_markets}
    candidates = []
    for decision in decisions:
        if decision.strategy_family != "settlement_scope":
            continue
        venue, = decision.venues
        scope = tuple(markets[venue, mid] for mid in decision.diagnostics["market_ids"])
        candidates.append(CashCandidate(
            venue, scope[0].event_id, scope, Fraction(-1),
            -Fraction(str(decision.diagnostics["break_even_total_payout"])),
            Fraction(str(decision.diagnostics["equal_quantity"])),
        ))
    for event in snapshot.events:
        if not event.mutually_exclusive or len(event.markets) < 2:
            continue
        legs = [(market, market.fee_schedule or fee_schedules.get(market.venue)) for market in event.markets]
        if any(not market.executable or market.best_ask is None or market.ask_qty <= 0
               or fees is None or fees.venue is not market.venue for market, fees in legs):
            continue
        cost = sum((market.best_ask + fees.taker_fee_upfront(market.best_ask) for market, fees in legs), Fraction(0))
        if cost < 1:
            candidates.append(CashCandidate(event.venue, event.event_id, event.markets, Fraction(1), cost,
                                            min(market.ask_qty for market in event.markets)))
    return tuple(candidates)


def scope_evidence(
    snapshot: UniversalSnapshot, markets: Sequence[UniversalMarket],
) -> tuple[dict[str, str], tuple[dict[str, str], ...], str]:
    """Submit exact listing passages and the attached governing and record evidence."""
    documents = {}
    coordinates = {}
    facts = []
    observations = frozenset().union(*(m.external_obs_deps for m in markets))
    for market in markets:
        listing = f"{market.venue.value}/{market.market_id}"
        coordinates[listing] = f"cash_{sha256_canonical(listing)[:16]}"
        text = market_to_listing_dict(market)["description"]
        doc = snapshot.rulebooks.get(market.contract_terms_url)
        if doc and doc.retrieved_at_ms <= snapshot.as_of_ms:
            documents[doc.uri] = {"doc_id": doc.uri, "doc_title": doc.title, "text": doc.raw_text}
        if market.rules_text and (doc is None or market.rules_text != doc.raw_text) and market.rules_text != text:
            documents[f"{listing}/terms"] = {"doc_id": f"{listing}/terms", "doc_title": market.title,
                                              "text": market.rules_text}
        documents[listing] = {"doc_id": listing, "doc_title": f"Listing {listing}", "text": text}
        if record := market.metadata.get("source_observation"):
            facts.append({"listing": listing, "venue_record": record})
    for record in snapshot.visible_external_signals:
        if record.obs_dep_key in observations:
            facts.append(asdict(record))
    return coordinates, tuple(documents.values()), "\n".join(json.dumps(fact, default=str) for fact in facts)


def evaluate_cash_candidate(
    snapshot: UniversalSnapshot, candidate: CashCandidate, reader: WorkspaceCashReader, *, valuation_seconds: float,
) -> dict[str, Any]:
    instruments = tuple(sorted(candidate.markets, key=lambda market: (market.venue.value, market.market_id)))
    coordinates, documents, facts = scope_evidence(snapshot, instruments)
    scope_id = sha256_canonical(sorted(coordinates))
    started = perf_counter()
    scope = reader.read(scope_id, coordinates, documents, facts)
    acquired = []
    if scope.artifact.state.omission_tail_bound:
        before = set(scope.artifact.state.store_cids)
        scope = reader.admit_available_governance(scope_id, coordinates)
        acquired = sorted(scope.artifact.state.store_cids - before)
    readout = scope.readout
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
    judgment = scope.workspace.credal_states.get(scope_id)
    return {
        "scope_id": scope_id, "event_id": candidate.event_id, "venue": candidate.venue.value,
        "instruments": tuple(coordinates), "side": "buy" if candidate.signed_quantity > 0 else "sell",
        "touch_quantity": candidate.touch_quantity, "modeled_unit_payout_surplus_usd": candidate.modeled_unit_payout_surplus,
        "conditional_execution_cost_per_unit": candidate.cost_per_unit,
        "native_books": sum(book is not None for book in books),
        "books_as_of_ms": snapshot.as_of_ms, "readout_seconds": readout_seconds,
        "admitted_source_chunks": acquired, "omission_tail_bound": scope.artifact.state.omission_tail_bound,
        "open_dependencies": scope.artifact.program.get("open_dependencies", ()),
        "cash_totality": dict(readout.totality), "cash_read": asdict(read),
        "conditional_gross_bracket": asdict(bracket) if bracket else None,
        "valuation_seconds": perf_counter() - proof_started,
        "s1_read_trace": readout.read_trace.to_dict(), "credal_state": judgment.to_dict() if judgment else None,
        "publications": tuple(pub.to_dict() for pub in readout.publications),
    }
