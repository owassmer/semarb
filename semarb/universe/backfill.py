"""Replay archived public event-catalog JSON lines into the production shadow tape.

Supply the receipt time of the complete archive. Historical quotes and terms become
visible together at that time. First observation in an archive cannot date a listing.
"""

from __future__ import annotations

import argparse
from dataclasses import replace
import gzip
import hashlib
import json
from pathlib import Path
import time

from semarb.live.auth import CredentialBundle
from semarb.universe.ingestor import UniversalMarketIngestor
from semarb.universe.models import CatalogCoverageCertificate, RulebookDocument, UniversalSnapshot, sha256_canonical
from semarb.universe.rulebooks import parse_pmus_product_terms_text
from semarb.universe.shadow_runner import UniversalShadowTapeStore


def _archived_rulebooks(directory: Path, available_at_ms: int) -> dict[str, RulebookDocument]:
    versions: dict[str, RulebookDocument] = {}
    for path in sorted(directory.glob("*.json")):
        record = json.loads(path.read_text())
        if record.get("source_kind") != "pmus_product_terms_pdf":
            continue
        received = record.get("retrieved_at_ms")
        if not received or received > available_at_ms:
            continue
        text = record["raw_text"]
        title, sections, agencies = parse_pmus_product_terms_text(text)
        doc = RulebookDocument(
            doc_id=record["doc_id"], source_kind=record["source_kind"], uri=record["uri"],
            title=title, raw_text=text, content_sha256=record["content_sha256"],
            structured_sections=sections, source_agencies=agencies, retrieved_at_ms=received,
        )
        previous = versions.get(doc.uri)
        if previous and previous.retrieved_at_ms == received and previous != doc:
            raise ValueError(f"conflicting document versions at one receipt time: {doc.uri}")
        if previous is None or previous.retrieved_at_ms < received:
            versions[doc.uri] = doc
    return versions


def backfill_catalogs(
    store: UniversalShadowTapeStore, *, available_at_ms: int,
    pmus: Path | None = None, kalshi: Path | None = None, rulebook_cache: Path | None = None,
) -> str:
    if available_at_ms <= 0 or not (pmus or kalshi):
        raise ValueError("supply a capture completion timestamp and at least one catalog")
    source_hashes = {}
    events = []
    documents = _archived_rulebooks(rulebook_cache, available_at_ms) if rulebook_cache else {}
    source_hashes["archived_terms"] = sha256_canonical([
        (uri, doc.content_sha256, sha256_canonical(doc.raw_text), doc.retrieved_at_ms)
        for uri, doc in sorted(documents.items())
    ])
    ingestor = UniversalMarketIngestor(creds=CredentialBundle(), use_rfq_stream=False)
    try:
        for venue, path in (("pmus", pmus), ("kalshi", kalshi)):
            if path is None:
                continue
            digest = hashlib.sha256()
            opener = gzip.open if path.suffix == ".gz" else open
            with opener(path, "rb") as stream:
                for line in stream:
                    digest.update(line)
                    raw = json.loads(line)
                    if venue == "kalshi":
                        batch, terms = ingestor._build_kalshi_events_from_raw(
                            [raw], l2_map={}, now=available_at_ms, include_inactive=True,
                        )
                        documents.update(terms)
                    else:
                        batch = ingestor._build_pmus_events_from_raw(
                            [raw], rulebooks=documents, l2_map={}, now=available_at_ms, include_inactive=True,
                        )
                    for event in batch:
                        markets = tuple(replace(m, is_novel_listing=False) for m in event.markets)
                        events.append(replace(event, markets=markets, is_novel_listing=False))
            source_hashes[venue] = digest.hexdigest()
    finally:
        ingestor.close()
    identity = sha256_canonical([available_at_ms, source_hashes])
    snapshot = UniversalSnapshot(
        snapshot_id=f"archive_{identity}", captured_at_ms=available_at_ms, available_at_ms=available_at_ms,
        events=tuple(events), rulebooks=documents,
    )
    store.record_snapshot(snapshot)
    return snapshot.snapshot_id


def collect_pm_intl_clarifications(store: UniversalShadowTapeStore) -> str:
    """Archive source bodies with actual receipt times and an explicit pagination result."""
    start = time.time_ns() // 1_000_000
    ingestor = UniversalMarketIngestor(creds=CredentialBundle(), use_rfq_stream=False)
    try:
        records = ingestor.fetch_pm_intl_clarifications()
        source_coverage = dict(ingestor.external_source_coverage)
    finally:
        ingestor.close()
    end = time.time_ns() // 1_000_000
    coverage = CatalogCoverageCertificate(
        pmus_catalog_complete=False, kalshi_catalog_complete=False,
        pmus_pages_fetched=0, kalshi_pages_fetched=0, pmus_total_active_events=0,
        pmus_total_active_markets=0, kalshi_total_active_events=0, kalshi_total_active_markets=0,
        rfqs_paginated_complete=False, rfq_pages_fetched=0, external_source_coverage=source_coverage,
        capture_completed_at_ms=end,
    )
    snapshot = UniversalSnapshot(
        snapshot_id=f"pm_intl_clarifications_{start}", captured_at_ms=start, available_at_ms=end,
        events=(), external_signals=tuple(records), coverage=coverage,
    )
    store.record_snapshot(snapshot)
    if not source_coverage["pm_intl_clarification"]["complete"]:
        raise RuntimeError(f"partial capture {snapshot.snapshot_id}: {source_coverage}")
    return snapshot.snapshot_id


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tape", required=True, type=Path)
    parser.add_argument("--available-at-ms", type=int)
    parser.add_argument("--collect-pm-intl-clarifications", action="store_true")
    parser.add_argument("--pmus", type=Path)
    parser.add_argument("--kalshi", type=Path)
    parser.add_argument("--rulebook-cache", type=Path)
    args = parser.parse_args()
    if args.collect_pm_intl_clarifications and any((args.pmus, args.kalshi, args.rulebook_cache, args.available_at_ms)):
        parser.error("clarification collection records its own receipt times")
    if not args.collect_pm_intl_clarifications and (not args.available_at_ms or not (args.pmus or args.kalshi)):
        parser.error("catalog replay needs --available-at-ms and at least one venue archive")
    store = UniversalShadowTapeStore(args.tape)
    try:
        if args.collect_pm_intl_clarifications:
            print(collect_pm_intl_clarifications(store))
        else:
            print(backfill_catalogs(store, available_at_ms=args.available_at_ms, pmus=args.pmus, kalshi=args.kalshi,
                                   rulebook_cache=args.rulebook_cache))
    finally:
        store.close()


if __name__ == "__main__":
    main()
