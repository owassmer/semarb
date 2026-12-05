from fractions import Fraction as F

import pytest

from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.coverable_policy import (
    CalibrationKind,
    ConcreteOrderLeg,
    FundedPolicy,
    PartialFillContingency,
)
from semarb.live.auth import CredentialBundle, ExecutionMode
from semarb.live.universal_executor import UniversalExecutionEngine
from semarb.universe.ingestor import UniversalMarketIngestor, _infer_pmus_event_structure
from semarb.universe.rulebooks import parse_pmus_product_terms_text
from semarb.universe.settlement_bindings import SettlementBound, listing_fingerprint


def test_template_scope_and_subset_invalidation():
    raw = [
        dict(slug="alpha", description="Alpha is recognized", contractTermsUrl="TAC.pdf"),
        dict(slug="beta", description="Beta is recognized", contractTermsUrl="TAC.pdf"),
    ]
    assert _infer_pmus_event_structure({}, raw) == (False, "")
    assert _infer_pmus_event_structure({"mutuallyExclusive": True}, raw) == (True, "PMUS_ME")
    _, sc, _ = parse_pmus_product_terms_text(
        "TITLE AWARD CONTRACTS\nMultiple Participants: In the case of a mutually exclusive Contract iteration multiple participants split the payout."
    )
    assert sc["exclusivity_scope"] == "requires_listing_binding" and "cardinality_k" not in sc
    _, sc, _ = parse_pmus_product_terms_text(
        "ATHLETIC CONTRACTS\nAll outcome contracts for a given {event} are mutually exclusive and collectively exhaustive."
    )
    assert sc["cardinality_k"] == "1"
    b = SettlementBound(2, frozenset(map(listing_fingerprint, raw)), {"TAC.pdf": "h"}, "source")
    assert b.applies(raw[:1], {"TAC.pdf": "h"})
    assert not b.applies(raw, {"TAC.pdf": "new-hash"})
    assert not b.applies([{**raw[0], "description": "Alpha wins"}], {"TAC.pdf": "h"})


def test_cursor_overlap_dedup_retry_and_signed_identity(monkeypatch):
    ing = UniversalMarketIngestor(creds=CredentialBundle(pmus=None, kalshi=None), public_trades_since_ms=100)
    t = dict(
        tradeId="a",
        symbol="combo",
        price={"value": ".15"},
        qtyDecimal="2",
        aggressorSide="SIDE_BUY",
        executedTime="2026-12-05T01:00:00Z",
    )
    replies = iter(
        [
            (200, {"trades": [t], "cursor": "next"}),
            (400, {}),
            (200, {"trades": [t], "cursor": "next"}),
            (503, {}),
            (429, {}),
            (200, {"trades": [t, {**t, "tradeId": "b"}]}),
        ]
    )
    calls = []

    def get(path, params):
        calls.append(dict(params))
        return next(replies)

    monkeypatch.setattr(ing, "_pmus_api_get", get)
    monkeypatch.setattr("semarb.universe.ingestor.time.sleep", lambda delay: None)
    assert len(ing.fetch_pmus_rfq_trades()) == 1
    assert not ing._trade_coverage["public_trade_window_complete"]
    assert ing._trade_since_ms == 100
    trades = ing.fetch_pmus_rfq_trades()
    assert len(trades) == 2 and ing._trade_coverage["public_trade_window_complete"]
    assert calls[0]["startTime"] == calls[2]["startTime"]
    assert calls[3] == calls[4] == calls[5]
    assert calls[2]["endTime"] == calls[5]["endTime"]
    legs = [dict(symbol="market", side="SIDE_SELL")]
    monkeypatch.setattr(
        ing,
        "_pmus_api_get",
        lambda p, q: (200, {"combos": [{"id": "other", "legs": []}, {"id": "combo", "legs": legs}]}),
    )
    assert all(t.signed_legs == (("market", "SIDE_SELL"),) for t in ing.attach_trade_terms(trades, []))
    ing.close()


def test_limit_cash_and_actual_fill_floor():
    leg = ConcreteOrderLeg(
        VenueKind.PMUS,
        "m",
        "sell_yes",
        F(10),
        F("0.4"),
        False,
        buying_power_usd=F(5),
        planned_average_price=F("0.5"),
    )
    policy = FundedPolicy(
        "p",
        "structural",
        "any",
        CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
        (),
        (leg,),
        PartialFillContingency("single_leg_atomic", 0, ""),
        2,
        2,
        0,
        0,
        0,
        5,
        0.4,
        0,
        100,
        True,
    )
    eng = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY, starting_pmus_cash_usd=100, starting_kalshi_cash_usd=0
    )
    eng.free_bp_by_venue[VenueKind.PMUS] = 5.5
    assert eng.validate_funded_policy(policy)[0] is False
    eng.free_bp_by_venue[VenueKind.PMUS] = 10
    rec = eng.execute_subbasket_or_structural_policy(policy, dry_run=True)
    assert rec.accepted and rec.expected_settlement_floor_usd == pytest.approx(1)
    assert rec.buying_power_used_usd == pytest.approx(6)
    assert eng.free_bp_by_venue[VenueKind.PMUS] == pytest.approx(4)


def test_fractional_residual_on_compound_parent_and_outstanding_claims():
    from semarb.growth.coverable_policy import (
        InventoryLot,
        CommittedComboObligation,
        signed_parent_residual_bounds,
    )
    from semarb.core.clash_duality import OrderBookLadder, PriceLevel
    import itertools

    def book(b, a):
        return OrderBookLadder(bids=(PriceLevel(F(b), F(10)),), asks=(PriceLevel(F(a), F(10)),))

    parent = (("a", "SIDE_BUY"), ("b", "SIDE_BUY"))
    child = parent + (("c", "SIDE_BUY"), ("d", "SIDE_SELL"))
    lot = InventoryLot(VenueKind.PMUS, "ab", F(1), F(".75"), True, parent, lot_id="lot")
    books = {"a": book(".9", ".92"), "b": book(".9", ".91"), "c": book(".2", ".25"), "d": book(".3", ".35")}
    lo, hi, n = signed_parent_residual_bounds([lot], child, 1, books, owned_inventory=[lot])
    assert (lo, hi, n) == pytest.approx((0.55, 0.91, 1))
    for a, b, c, d in itertools.product((F(0), F(1, 3), F(1)), repeat=4):
        assert a * b - a * b * c * (1 - d) == a * b * (1 - c) + a * b * c * d
    prior = CommittedComboObligation("prior", "lot", "ab!c", parent + (("c", "SIDE_SELL"),), 0.5)
    lo, hi, n = signed_parent_residual_bounds(
        [lot], child, 1, books, owned_inventory=[lot], committed_obligations=[prior]
    )
    assert (lo, hi, n) == pytest.approx((0.275, 0.455, 0.5), abs=1e-6)


def test_open_inquiries_continue_across_empty_page_with_new_cursor(monkeypatch):
    ing = UniversalMarketIngestor(creds=CredentialBundle(pmus=None, kalshi=None))
    pages = iter([(200, {"rfqs": [], "cursor": "page-two"}), (200, {"rfqs": [{"id": "r"}]})])
    monkeypatch.setattr(ing, "_pmus_api_get", lambda path, params: next(pages))
    monkeypatch.setattr("semarb.universe.ingestor.time.sleep", lambda seconds: None)
    rows, complete, count = ing._fetch_pmus_raw_rfqs_paginated()
    assert (rows, complete, count) == ([{"id": "r"}], True, 2)
    ing.close()
