import json

import pytest

from semarb.universe.backfill import backfill_catalogs
from semarb.universe.shadow_runner import UniversalShadowTapeStore


def test_archive_replay_binds_each_listing_and_settlement_to_its_receipt(tmp_path):
    source = tmp_path / "kalshi.jsonl"
    prefix = "Contract provision. " * 115
    markets = [
        {"ticker": "A", "status": "active", "title": "First print",
         "rules_primary": prefix + "First print governs.", "rules_secondary": "Exclude revisions.",
         "yes_bid_dollars": "0.4950", "yes_bid_size_fp": "2.37"},
        {"ticker": "B", "status": "finalized", "title": "Final print",
         "rules_primary": prefix + "Final print governs.", "result": "scalar",
         "settlement_value_dollars": "0.4275"},
    ]
    event = {"event_ticker": "SERIES-1", "markets": markets}
    source.write_text(json.dumps(event) + "\n")
    store = UniversalShadowTapeStore(tmp_path / "tape.sqlite")
    try:
        first = backfill_catalogs(store, available_at_ms=1000, kalshi=source)
        assert not list(store.iter_listing_evidence(first, as_of_ms=999))
        a, b = store.iter_listing_evidence(first, as_of_ms=1000)
        assert a["governing_text"].endswith("First print governs.\n\nExclude revisions.")
        assert b["governing_text"].endswith("Final print governs.")
        assert b["source_observation"]["settlement_value_dollars"] == "0.4275"
        assert a["book"]["bids"] == [["99/200", "237/100"]]
        assert a["has_l2"] is False
        assert b["listing"]["executable"] is False
        assert a["document_hash"] != b["document_hash"]
        assert store.load_decision_snapshot(first, as_of_ms=999) is None
        observed = store.load_decision_snapshot(first, as_of_ms=1000)
        assert observed.as_of_ms == 1000
        active, = (market for market in observed.all_markets if market.executable)
        assert str(active.best_bid) == "99/200"
        assert active.orderbook is None
        assert len(observed.rulebooks) == 2
        initial_blobs = store.conn.execute("SELECT count(*) FROM source_bodies").fetchone()[0]
        assert backfill_catalogs(store, available_at_ms=1000, kalshi=source) == first
        assert store.conn.execute("SELECT COUNT(*) FROM markets").fetchone() == (2,)

        markets[0]["rules_secondary"] = "Include revisions."
        source.write_text(json.dumps(event) + "\n")
        second = backfill_catalogs(store, available_at_ms=2000, kalshi=source)
        assert not list(store.iter_listing_evidence(second, as_of_ms=1999))
        new_a, new_b = store.iter_listing_evidence(second, as_of_ms=2000)
        assert new_a["listing_hash"] != a["listing_hash"]
        assert new_b["listing_hash"] == b["listing_hash"]
        assert new_b["document_version"] == b["document_version"]
        assert list(store.iter_listing_evidence(first, as_of_ms=2000))[0] == a
        assert store.conn.execute("SELECT count(*) FROM source_bodies").fetchone()[0] == initial_blobs + 2
        assert store.conn.execute("""SELECT after_bytes.base_digest = before.body_hash
            FROM rulebooks after JOIN source_bodies after_bytes ON after_bytes.digest=after.body_hash
            CROSS JOIN rulebooks before WHERE after.version_id=? AND before.version_id=?""",
            (new_a["document_version"], a["document_version"])).fetchone() == (1,)
    finally:
        store.close()


def test_clarification_publication_and_receipt_clocks_survive_replay(tmp_path):
    import httpx
    from semarb.live.auth import CredentialBundle
    from semarb.universe.ingestor import UniversalMarketIngestor
    from semarb.universe.models import UniversalSnapshot

    body = "Article IV " * 450 + "except after the official first release."
    record = {"id": 7, "marketId": 42, "eventId": 5, "state": "success",
              "txTimestamp": "2026-01-01T00:00:00Z", "content": body}
    def reply(request):
        assert request.url.path == "/market-clarifications"
        assert request.url.params["market_id"] == "42"
        return httpx.Response(200, json=[record])
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        ingestor = UniversalMarketIngestor(creds=CredentialBundle(), client=client)
        try:
            signal, = ingestor.fetch_pm_intl_clarifications(market_id="42")
            assert ingestor.external_source_coverage["pm_intl_clarification"]["complete"]
        finally:
            ingestor.close()
    receipt = signal.observed_at_ms
    store = UniversalShadowTapeStore(tmp_path / "source.sqlite")
    try:
        store.record_snapshot(UniversalSnapshot(
            snapshot_id="source", captured_at_ms=receipt-100, available_at_ms=receipt+100,
            events=(), external_signals=(signal,),
        ))
        assert not list(store.iter_external_evidence("source", as_of_ms=receipt))
        restored, = store.iter_external_evidence("source", as_of_ms=receipt+100)
        assert restored == signal
        assert restored.payload["content"] == body and restored.effective_at_ms is None
        assert restored.published_at_ms == 1767225600000
    finally:
        store.close()


def test_distinct_filings_coexist_and_reordering_preserves_source_dependencies():
    from dataclasses import replace
    from semarb.universe.ingestor import UniverseStateTracker
    from semarb.universe.models import ExternalSignalRecord, UniversalSnapshot, sha256_canonical

    filings = tuple(ExternalSignalRecord(
        signal_id=f"filing:{i}", source_family="sec_edgar", entity_key="issuer",
        content_sha256=sha256_canonical(f"document {i}"), observed_at_ms=10,
    ) for i in range(31))
    snapshot = UniversalSnapshot("sample", 10, (), external_signals=filings)
    assert snapshot.observation_dependencies == {s.obs_dep_key for s in filings}
    tracker = UniverseStateTracker()
    def changed(signals):
        return tracker.register_snapshot_deltas(
            event_ids=(), market_ids=(), rulebooks={}, external_signals=signals,
            opra_surfaces={}, now_ms=10,
        )[3]
    assert not changed(filings)
    assert not changed(filings[::-1] + filings[:2])
    amendment = replace(filings[-1], content_sha256=sha256_canonical("amendment"))
    invalidated = changed(filings[:-1] + (amendment,))
    assert filings[-1].obs_dep_key in invalidated and amendment.obs_dep_key in invalidated


def test_source_bodies_deduplicate_across_captures_and_replay_exact_revisions(tmp_path):
    from dataclasses import replace
    from semarb.universe.models import ExternalSignalRecord, UniversalSnapshot, sha256_canonical

    body = "Section 7 requires the release immediately after the reference clock. " * 70
    original = ExternalSignalRecord("notice-a", "agency", "entity", 1000, sha256_canonical(body),
                                    {"content": body}, published_at_ms=700, effective_at_ms=800)
    revised_body = body + "An appeal stays the release."
    amendment = replace(original, signal_id="notice-b", content_sha256=sha256_canonical(revised_body),
                        payload={"content": revised_body}, revises=("notice-a",),
                        published_at_ms=1400, observed_at_ms=2000, effective_at_ms=800)
    path = tmp_path / "publications.sqlite"
    store = UniversalShadowTapeStore(path)
    try:
        for identity, signal, publication in (("first", original, 1100), ("seen-again", original, 1300), ("amendment", amendment, 2100)):
            store.record_snapshot(UniversalSnapshot(identity, signal.observed_at_ms, (),
                                  external_signals=(signal,), available_at_ms=publication))
        assert store.conn.execute("SELECT count(*) FROM source_bodies").fetchone() == (2,)
        assert store.conn.execute("SELECT count(*) FROM source_bodies WHERE base_digest IS NOT NULL").fetchone() == (1,)
    finally:
        store.close()
    store = UniversalShadowTapeStore(path)
    try:
        assert list(store.iter_external_evidence("first", as_of_ms=2100)) == [original]
        assert list(store.iter_external_evidence("seen-again", as_of_ms=2100)) == [original]
        assert list(store.iter_external_evidence("amendment", as_of_ms=2099)) == []
        assert list(store.iter_external_evidence("amendment", as_of_ms=2100)) == [amendment]
        with pytest.raises(ValueError, match="external evidence received after"):
            store.record_snapshot(UniversalSnapshot("future", 1600, (),
                                  external_signals=(amendment,), available_at_ms=1900))
        assert store.conn.execute("SELECT count(*) FROM snapshots WHERE snapshot_id='future'").fetchone() == (0,)
    finally:
        store.close()
