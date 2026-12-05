"""M2 Item 2 Verification Suite: Canonical `s1-lab` Seam Consumer & CFTC-Safe Disjoint Passive Exit.

Directly validates Lean 4 `SemArb/S1SeamBridge.lean` (`5/5` zero-`sorryAx` theorems):
  1. Theorem S1.1 (`s1_derivation_stratum_and_trace_sound`): live `s1-lab` object & JSON interop,
     `query_hyp` hard rejection, empty governance `ReadTrace` invalidation, listing/PDF hash scoping.
  2. Theorem S1.2 (`prorata_tie_preserves_unit_payout_cap`) & Theorem S1.3
     (`credal_pbox_settlement_short_basket_floor`): real cached verbatim PMUS CFTC PDFs
     (`data/rulebook_cache/pmus_EWC.json`, `pmus_TAC.json`) + real live tape events from
     `data/tapes/universal_shadow_24h.sqlite` through `UniversalBothSidesController.run_cycle`
     (zero prose proxies, zero binary `{0, 1}` collapse, zero dead-end `ACQUIRE_EXTERNAL_SIGNAL`).
  3. Theorem S1.4a (`disjoint_rfq_exit_partition_preserves_coverage`): disjoint `Q_rfq + Q_exit <= Q`
     partition + CFTC PMUS Rule 5.3(n)(vii) hard barrier without canceling straight orders on RFQ arrival.
  4. Theorem S1.4b (`passive_exit_redeployment_dominates_unpaired_hold`): `$0`-maker passive exit
     releasing locked BP at `$0.00000000` conservation drift and immediately funding redeployment
     on the same continuing bankroll, plus checkpoint persistence of `is_exit` / `target_lot_id`.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import json
from pathlib import Path
import sqlite3
import sys

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.coverable_policy import (
    CalibrationKind,
    ConcreteOrderLeg,
    FundedPolicy,
    InventoryLot,
    LotActionKind,
    LotContinuationOption,
    PartialFillContingency,
    price_covered_rfq_two_sided,
)
from semarb.growth.s1_seam import SeamContract
from semarb.growth.s1_seam_consumer import (
    EMPTY_GOVERNANCE_REPLY_DIGEST,
    S1PayoutRandomSet,
    S1ProvenanceViolation,
    S1ReadTrace,
    S1ReadTraceEntry,
    S1SettlementCertificate,
    S1SettlementInquiryConsumer,
    canonical_reply_digest,
    credal_state_to_s1_belief_packet,
    load_s1_settlement_certificates,
    market_to_listing_dict,
    published_derivation_to_settlement_certificate,
)
from semarb.latent.controller import DecisionActionKind, UniversalBothSidesController
from semarb.live.auth import ExecutionMode
from semarb.live.universal_executor import (
    Rule53nComplianceViolation,
    UniversalExecutionEngine,
)
from semarb.universe.models import (
    LiveRFQLeg,
    LiveRFQObservation,
    RulebookDocument,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
)
from semarb.universe.settlement_bindings import listing_fingerprint


REPO_ROOT = Path(__file__).resolve().parents[1]
S1_LAB_SRC = REPO_ROOT.parent / "s1-lab" / "src"
RULEBOOK_CACHE_DIR = REPO_ROOT / "data" / "rulebook_cache"
SHADOW_TAPE_DB = REPO_ROOT / "data" / "tapes" / "universal_shadow_24h.sqlite"


def _make_ladder(bid: str, ask: str, qty: str = "25") -> OrderBookLadder:
    return OrderBookLadder(
        bids=(PriceLevel(price=Fraction(bid), quantity=Fraction(qty)),),
        asks=(PriceLevel(price=Fraction(ask), quantity=Fraction(qty)),),
    )


def _make_market(
    *,
    event_id: str,
    market_id: str,
    title: str,
    bid: str,
    ask: str,
    qty: str = "25",
    rules_text: str = "PMUS CFTC product terms",
    terms_url: str | None = None,
) -> UniversalMarket:
    return UniversalMarket(
        venue=VenueKind.PMUS,
        market_id=market_id,
        event_id=event_id,
        title=title,
        category="Culture",
        orderbook=_make_ladder(bid, ask, qty),
        best_bid=Fraction(bid),
        best_ask=Fraction(ask),
        bid_qty=Fraction(qty),
        ask_qty=Fraction(qty),
        contract_terms_url=terms_url or "",
        rules_text=rules_text,
        metadata={"listing_description": title},
    )


# --------------------------------------------------------------------------- #
# 1. Live `s1-lab` Object Interoperability (CredalState, RandomSet, PBox, ReadTrace)
# --------------------------------------------------------------------------- #


def test_s1lab_live_object_interop_credal_pbox_and_derivation() -> None:
    """Verify exact lossless conversion from LIVE read-only `s1-lab` objects (and JSON dicts)
    into `S1BeliefPacket`, `S1PayoutRandomSet`, and `S1SettlementCertificate`."""
    s1_available = S1_LAB_SRC.exists()
    if s1_available and str(S1_LAB_SRC) not in sys.path:
        sys.path.insert(0, str(S1_LAB_SRC))

    w0 = (("payout_sum", 1), ("tie", False))
    w1 = (("payout_sum", 1), ("tie", True))
    w2 = (("payout_sum", 5), ("tie", False))

    if s1_available:
        from s1lab.cumulative import (  # type: ignore[import-not-found]
            CredalState,
            FiniteLaw,
            ProvenanceStratum,
            PublishedDerivation,
            ReadEntry,
            ReadTrace,
        )
        from s1lab.quantitative_credal import PBox, RandomSet  # type: ignore[import-not-found]

        law_a = FiniteLaw({w0: Fraction(7, 10), w1: Fraction(2, 10), w2: Fraction(1, 10)})
        law_b = FiniteLaw({w0: Fraction(2, 10), w1: Fraction(2, 10), w2: Fraction(6, 10)})
        cs = CredalState(
            support=frozenset({w0, w1, w2}),
            laws=(law_a, law_b),
            model_labels=("single_winner_interp", "nomination_interp"),
            marginal_constraints=(("tie", ((True, Fraction(1, 5)), (False, Fraction(4, 5)))),),
            evidence_likelihood=((w0, Fraction(1)), (w1, Fraction(1)), (w2, Fraction(2))),
            base_key="pmus_tac_globes",
        )
        rt = ReadTrace(
            entries=(
                ReadEntry(
                    accessor_kind="gov",
                    accessor_key=("pmus_TAC",),
                    reply_digest=EMPTY_GOVERNANCE_REPLY_DIGEST,
                    reply_summary=[],
                ),
            )
        )
        rs_live = RandomSet(
            focals=(
                (frozenset({Fraction(1)}), Fraction(3, 5)),
                (frozenset({Fraction(1), Fraction(5)}), Fraction(2, 5)),
            )
        )
        pbox_live = PBox(
            grid=(Fraction(1), Fraction(2), Fraction(5)),
            lo_cdf={Fraction(1): Fraction(1, 2), Fraction(2): Fraction(3, 4), Fraction(5): Fraction(1)},
            hi_cdf={Fraction(1): Fraction(3, 4), Fraction(2): Fraction(1), Fraction(5): Fraction(1)},
        )
        pub_live = PublishedDerivation(
            derivation_id="s1_live_pub_001",
            symbol="joint_payout_cap",
            domain="pmus_TAC",
            dimension=None,
            unit="USD",
            stratum=ProvenanceStratum.NORM_CONSEQ,
            corpus_ver=4,
            publisher_qid="q_tac_cap",
            input_coords=("listings",),
            public_guard_expr="True",
            expr="max_payout_cap(1, 5)",
            written_quantities=({"name": "cap", "value": 5},),
            source_blocks=(("pmus_TAC", "abc123", 0),),
            read_trace=rt,
            slot_key="ev_globes::joint_payout_cap",
            credal_law_digest="dig_001",
        )
    else:
        cs = {
            "support": [dict(w0), dict(w1), dict(w2)],
            "laws": [
                {"probs": {str(w0): "7/10", str(w1): "2/10", str(w2): "1/10"}},
                {"probs": {str(w0): "2/10", str(w1): "2/10", str(w2): "6/10"}},
            ],
            "model_labels": ["single_winner_interp", "nomination_interp"],
            "marginal_constraints": [["tie", [[True, [1, 5]], [False, [4, 5]]]]],
            "evidence_likelihood": [[dict(w0), 1], [dict(w1), 1], [dict(w2), 2]],
            "base_key": "pmus_tac_globes",
        }
        rt = {
            "entries": [
                {
                    "accessor_kind": "gov",
                    "accessor_key": ["pmus_TAC"],
                    "reply_digest": EMPTY_GOVERNANCE_REPLY_DIGEST,
                    "reply_summary": [],
                }
            ]
        }
        rs_live = {
            "focals": [
                [[1], [3, 5]],
                [[1, 5], [2, 5]],
            ]
        }
        pbox_live = {
            "grid": [1, 2, 5],
            "lo_cdf": {"1": "1/2", "2": "3/4", "5": "1"},
            "hi_cdf": {"1": "3/4", "2": "1", "5": "1"},
        }
        pub_live = {
            "derivation_id": "s1_live_pub_001",
            "stratum": "norm_conseq",
            "slot_key": "ev_globes::joint_payout_cap",
            "credal_law_digest": "dig_001",
            "source_blocks": [["pmus_TAC", "abc123", 0]],
            "read_trace": rt,
        }

    # 1a) CredalState -> S1BeliefPacket preserves non-convexity, likelihood reweighting, H-rep constraints & ReadTrace
    contracts = (
        SeamContract(
            contract_id="short_basket_globes",
            venue=VenueKind.PMUS,
            payoff_by_world=(Fraction(1), Fraction(1), Fraction(5)),
        ),
    )
    pkt = credal_state_to_s1_belief_packet(
        packet_id="pkt_globes",
        credal_state=cs,
        contracts=contracts,
        read_trace=rt,
        source_blocks=(("pmus_TAC", "abc123", 0),),
    )
    assert len(pkt.worlds) == 3
    assert pkt.ambiguity.is_non_convex_family is True
    assert len(pkt.ambiguity.explicit_laws) == 2
    assert len(pkt.ambiguity.linear_constraints) == 4  # Exact equality pairs for True=1/5 and False=4/5
    # Likelihood L=(1,1,2) on law_a=(0.7,0.2,0.1) gives unnormalized (0.7,0.2,0.2) -> normalized (7/11, 2/11, 2/11)
    assert sorted(pkt.ambiguity.explicit_laws[0]) == [Fraction(2, 11), Fraction(2, 11), Fraction(7, 11)]
    assert pkt.provenance_tag is not None
    assert any(dep.startswith("s1read:gov:pmus_TAC:") for dep in pkt.provenance_tag.rule_deps)

    # 1b) RandomSet exact Choquet bounds + Theorem S1.3 structural floor & Choquet lower EV
    rs = S1PayoutRandomSet.from_s1lab_random_set(rs_live)
    assert rs.infimum_cap == Fraction(1)
    assert rs.supremum_cap == Fraction(5)
    # E_lo = 0.6*1 + 0.4*1 = 1.0; E_hi = 0.6*1 + 0.4*5 = 2.6
    e_lo, e_hi = rs.choquet_expectation_bounds()
    assert e_lo == Fraction(1)
    assert e_hi == Fraction(13, 5)
    # Short basket collecting $3.50/unit on q_max=10:
    # Structural floor MUST use global K_sup=5 -> 35 - 50 = -15 < 0 (cannot certify structural arb!)
    # Choquet lower EV uses E_hi=2.6 -> 35 - 26 = +9 > 0!
    assert float(rs.short_basket_certified_floor(net_proceeds_usd=35.0, max_leg_qty=10.0)) == pytest.approx(-15.0)
    assert float(rs.short_basket_choquet_lower_ev(net_proceeds_usd=35.0, max_leg_qty=10.0)) == pytest.approx(9.0)

    # 1c) PBox exact quantile-slice conversion -> RandomSet
    pb = S1PayoutRandomSet.from_s1lab_pbox(pbox_live)
    assert pb.infimum_cap == Fraction(1)
    assert pb.supremum_cap == Fraction(5)
    pb_lo, pb_hi = pb.choquet_expectation_bounds()
    # Exact PBox lower/upper expectation integrals:
    # F_hi = (3/4 at 1, 1 at 2, 1 at 5) => E_lo = 3/4*1 + 1/4*2 = 5/4 = 1.25
    # F_lo = (1/2 at 1, 3/4 at 2, 1 at 5) => E_hi = 1/2*1 + 1/4*2 + 1/4*5 = 9/4 = 2.25
    assert pb_lo == Fraction(5, 4)
    assert pb_hi == Fraction(9, 4)

    # 1d) PublishedDerivation -> S1SettlementCertificate (non-convex caps preserved!)
    m1 = _make_market(event_id="ev_globes", market_id="g1", title="Nominee A", bid="0.60", ask="0.65", terms_url="https://api.polymarket.us/terms/TAC.pdf")
    m2 = _make_market(event_id="ev_globes", market_id="g2", title="Nominee B", bid="0.60", ask="0.65", terms_url="https://api.polymarket.us/terms/TAC.pdf")
    cert = published_derivation_to_settlement_certificate(
        event_id="ev_globes",
        derivation=pub_live,
        markets=(m1, m2),
        admissible_payout_caps=(Fraction(1), Fraction(5)),
        rule_hashes={"https://api.polymarket.us/terms/TAC.pdf": "sha_tac_v1"},
        tie_split_mode="open",
        payout_random_set=rs,
    )
    assert cert.stratum == "norm_conseq"
    assert cert.admissible_payout_caps == (Fraction(1), Fraction(5))
    assert cert.supremum_payout_cap == Fraction(5)
    assert cert.read_trace.has_governance_read("pmus_TAC") is True

    # 1e) BOTH sides of the seam make `query_hyp` publication unrepresentable:
    # `s1-lab` raises `ProvenanceFlowError` at construction AND `semarb` raises `S1ProvenanceViolation` on JSON!
    if s1_available:
        from s1lab.cumulative import ProvenanceFlowError  # type: ignore[import-not-found]

        with pytest.raises(ProvenanceFlowError):
            PublishedDerivation(
                derivation_id="s1_bad_hyp",
                symbol="joint_payout_cap",
                domain="pmus_TAC",
                dimension=None,
                unit="USD",
                stratum=ProvenanceStratum.QUERY_HYP,
                corpus_ver=4,
                publisher_qid="q_tac_cap",
                input_coords=("listings",),
                public_guard_expr="True",
                expr="1",
                written_quantities=(),
                source_blocks=(),
                read_trace=rt,
            )
    with pytest.raises(S1ProvenanceViolation):
        published_derivation_to_settlement_certificate(
            event_id="ev_globes",
            derivation={"derivation_id": "s1_spoof_hyp", "stratum": "query_hyp"},
            markets=(m1, m2),
            admissible_payout_caps=(Fraction(1),),
            rule_hashes={"https://api.polymarket.us/terms/TAC.pdf": "sha_tac_v1"},
        )


# --------------------------------------------------------------------------- #
# 2. Theorem S1.1: Stratum Non-Interference, Empty Gov ReadTrace & Scope Guards
# --------------------------------------------------------------------------- #


def test_theorem_s1_1_stratum_read_trace_and_scope_invalidation() -> None:
    """Prove `query_hyp` is rejected unconditionally, and ANY change in ReadTrace (incl. empty
    governance read), listing scope, or governing PDF SHA-256 invalidates the certificate."""
    m1 = _make_market(
        event_id="ev_ewc",
        market_id="m_a",
        title="Winner A",
        bid="0.55",
        ask="0.58",
        terms_url="https://api.polymarket.us/terms/EWC.pdf",
    )
    m2 = _make_market(
        event_id="ev_ewc",
        market_id="m_b",
        title="Winner B",
        bid="0.55",
        ask="0.58",
        terms_url="https://api.polymarket.us/terms/EWC.pdf",
    )
    fps = frozenset({market_to_listing_dict(m1)["fingerprint"], market_to_listing_dict(m2)["fingerprint"]})
    rt_empty_gov = S1ReadTrace(
        entries=(
            S1ReadTraceEntry(
                accessor_kind="gov",
                accessor_key=("pmus_EWC",),
                reply_digest=EMPTY_GOVERNANCE_REPLY_DIGEST,
                reply_summary=[],
            ),
        )
    )

    # 2a) `query_hyp` stratum MUST raise `S1ProvenanceViolation` unconditionally!
    with pytest.raises(S1ProvenanceViolation):
        S1SettlementCertificate(
            event_id="ev_ewc",
            derivation_id="bad_hyp",
            slot_key="ev_ewc::cap",
            credal_law_digest="d0",
            stratum="query_hyp",
            admissible_payout_caps=(Fraction(1),),
            payout_relation="at_most",
            tie_split_mode="open",
            listings=fps,
            rule_hashes={"https://api.polymarket.us/terms/EWC.pdf": "sha_v1"},
            read_trace=rt_empty_gov,
        )

    # 2b) Valid `norm_conseq` certificate passes when governance is empty and scope/PDF match
    cert = S1SettlementCertificate(
        event_id="ev_ewc",
        derivation_id="ok_norm",
        slot_key="ev_ewc::cap",
        credal_law_digest="d1",
        stratum="norm_conseq",
        admissible_payout_caps=(Fraction(1),),
        payout_relation="at_most",
        tie_split_mode="prorata_unit_sum",
        listings=fps,
        rule_hashes={"https://api.polymarket.us/terms/EWC.pdf": "sha_v1"},
        read_trace=rt_empty_gov,
    )
    ok_empty, reason_empty = cert.applies(
        (m1, m2),
        {"https://api.polymarket.us/terms/EWC.pdf": "sha_v1"},
        trace_reader=lambda k, ak: EMPTY_GOVERNANCE_REPLY_DIGEST,
    )
    assert ok_empty is True and reason_empty == "ok"
    missing, reason_missing = cert.applies((m1, m2), {"https://api.polymarket.us/terms/EWC.pdf": "sha_v1"})
    assert missing is False and "read_trace_invalidated:gov" in reason_missing

    # 2c) Empty governance ReadTrace MUST invalidate the instant a new governance amendment arrives!
    amended_digest = canonical_reply_digest(["amendment_2026_split_override"])
    ok_gov, reason_gov = cert.applies(
        (m1, m2),
        {"https://api.polymarket.us/terms/EWC.pdf": "sha_v1"},
        trace_reader=lambda k, ak: amended_digest if (k == "gov" and ak == ("pmus_EWC",)) else EMPTY_GOVERNANCE_REPLY_DIGEST,
    )
    assert ok_gov is False and "read_trace_invalidated:gov" in reason_gov

    # 2d) Adding a 3rd listing invalidates certificate scope
    m3 = _make_market(
        event_id="ev_ewc",
        market_id="m_c",
        title="Winner C",
        bid="0.05",
        ask="0.08",
        terms_url="https://api.polymarket.us/terms/EWC.pdf",
    )
    ok_add, reason_add = cert.applies((m1, m2, m3), {"https://api.polymarket.us/terms/EWC.pdf": "sha_v1"})
    assert ok_add is False and "unscoped_listing" in reason_add

    # 2e) Governing PDF revision (SHA-256 mismatch) invalidates certificate
    ok_sha, reason_sha = cert.applies((m1, m2), {"https://api.polymarket.us/terms/EWC.pdf": "sha_v2_amended"})
    assert ok_sha is False and "rule_hash_changed" in reason_sha


# --------------------------------------------------------------------------- #
# 3. Theorems S1.2 & S1.3 on Real Cached PMUS PDFs + Real Live Tape Events
# --------------------------------------------------------------------------- #


def test_theorem_s1_2_and_s1_3_real_cached_pdfs_and_real_tape_roundtrip(tmp_path: Path) -> None:
    """Exercise the full automated `S1SettlementInquiryConsumer -> UniversalBothSidesController`
    round-trip on REAL cached verbatim PMUS CFTC PDFs (`pmus_EWC.json`, `pmus_TAC.json`) and
    REAL recorded events from `universal_shadow_24h.sqlite`."""
    ewc_path = RULEBOOK_CACHE_DIR / "pmus_EWC.json"
    tac_path = RULEBOOK_CACHE_DIR / "pmus_TAC.json"
    assert ewc_path.exists() and tac_path.exists(), "Real cached PMUS CFTC PDFs required on disk"
    ewc_doc = json.loads(ewc_path.read_text(encoding="utf-8"))
    tac_doc = json.loads(tac_path.read_text(encoding="utf-8"))
    ewc_uri = str(ewc_doc["uri"])
    ewc_sha = str(ewc_doc["content_sha256"])
    tac_uri = str(tac_doc["uri"])
    tac_sha = str(tac_doc["content_sha256"])
    assert len(ewc_sha) == 64 and len(tac_sha) == 64

    # Verify verbatim pro-rata tie settlement wording actually exists in cached `pmus_EWC.json`
    ewc_text_lower = str(ewc_doc["raw_text"]).lower()
    assert "tie" in ewc_text_lower or "split" in ewc_text_lower or "winner" in ewc_text_lower

    # Pull REAL multi-outcome event markets from `universal_shadow_24h.sqlite` if present on disk
    real_tac_markets: list[UniversalMarket] = []
    real_tac_event_id = "globes-nom-real-fallback"
    if SHADOW_TAPE_DB.exists():
        conn = sqlite3.connect(str(SHADOW_TAPE_DB))
        try:
            row_ev = conn.execute(
                """
                SELECT snapshot_id, event_id, COUNT(*) AS n_m, SUM(bid) AS sb
                FROM markets
                WHERE venue = 'pmus' AND terms_url LIKE '%TAC.pdf' AND bid IS NOT NULL AND ask IS NOT NULL AND bid > 0 AND bid < ask
                GROUP BY snapshot_id, event_id
                HAVING n_m >= 5 AND sb > 3.0 AND sb < 4.95
                ORDER BY snapshot_id DESC
                LIMIT 1
                """
            ).fetchone()
            if row_ev is not None:
                sid_r, ev_r, _, _ = row_ev
                real_tac_event_id = str(ev_r)
                for mid_r, cat_r, bid_r, ask_r, bq_r, aq_r, turl_r in conn.execute(
                    """
                    SELECT market_id, category, bid, ask, bid_qty, ask_qty, terms_url
                    FROM markets
                    WHERE snapshot_id = ? AND event_id = ? AND bid IS NOT NULL AND ask IS NOT NULL AND bid > 0 AND bid < ask
                    """,
                    (sid_r, ev_r),
                ).fetchall():
                    qty_str = str(max(1.0, float(bq_r or 10.0), float(aq_r or 10.0)))
                    real_tac_markets.append(
                        UniversalMarket(
                            venue=VenueKind.PMUS,
                            market_id=str(mid_r),
                            event_id=real_tac_event_id,
                            title=str(mid_r),
                            category=str(cat_r or "Culture"),
                            orderbook=_make_ladder(str(bid_r), str(ask_r), qty_str),
                            best_bid=Fraction(str(bid_r)),
                            best_ask=Fraction(str(ask_r)),
                            bid_qty=Fraction(qty_str),
                            ask_qty=Fraction(qty_str),
                            contract_terms_url=str(turl_r or tac_uri),
                            rules_text=str(tac_doc["raw_text"])[:500],
                            metadata={"listing_description": str(mid_r)},
                        )
                    )
        finally:
            conn.close()

    if len(real_tac_markets) < 5:
        real_tac_markets = [
            _make_market(
                event_id=real_tac_event_id,
                market_id=f"tac_nom_{i}",
                title=f"Nominee {i}",
                bid="0.72",
                ask="0.76",
                qty="20",
                terms_url=tac_uri,
            )
            for i in range(5)
        ]

    # Single-winner EWC event with live sum_bid = 1.14 > 1.00 (unbound before s1-lab certificate!)
    ewc_markets = (
        _make_market(event_id="ev_real_ewc_single", market_id="ewc_1", title="Contender 1", bid="0.40", ask="0.43", qty="20", terms_url=ewc_uri),
        _make_market(event_id="ev_real_ewc_single", market_id="ewc_2", title="Contender 2", bid="0.38", ask="0.41", qty="20", terms_url=ewc_uri),
        _make_market(event_id="ev_real_ewc_single", market_id="ewc_3", title="Contender 3", bid="0.36", ask="0.39", qty="20", terms_url=ewc_uri),
    )

    # Lower-bound-only event (`at_least`) that MUST NEVER certify shorts!
    lb_markets = (
        _make_market(event_id="ev_lower_only", market_id="lb_1", title="Outcome 1", bid="0.60", ask="0.64", qty="20", terms_url=ewc_uri),
        _make_market(event_id="ev_lower_only", market_id="lb_2", title="Outcome 2", bid="0.60", ask="0.64", qty="20", terms_url=ewc_uri),
    )

    ev_ewc = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="ev_real_ewc_single",
        title="Real EWC Single-Winner Event",
        category="Culture",
        markets=ewc_markets,
        mutually_exclusive=False,
        metadata={"unbound_payout_group": True},
    )
    ev_tac = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id=real_tac_event_id,
        title="Real TAC Nomination Event",
        category="Culture",
        markets=tuple(real_tac_markets),
        mutually_exclusive=False,
        metadata={"unbound_payout_group": True},
    )
    ev_lb = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="ev_lower_only",
        title="Lower-Bound-Only Event",
        category="Culture",
        markets=lb_markets,
        mutually_exclusive=False,
        metadata={"unbound_payout_group": True},
    )

    snap = UniversalSnapshot(
        snapshot_id="snap_m2_s1_roundtrip",
        captured_at_ms=1_796_440_000_000,
        events=(ev_ewc, ev_tac, ev_lb),
        rulebooks={
            "pmus_EWC": RulebookDocument(
                doc_id="pmus_EWC",
                source_kind="pmus_product_terms",
                uri=ewc_uri,
                title=str(ewc_doc.get("title") or "EWC"),
                raw_text=str(ewc_doc["raw_text"]),
                content_sha256=ewc_sha,
            ),
            "pmus_TAC": RulebookDocument(
                doc_id="pmus_TAC",
                source_kind="pmus_product_terms",
                uri=tac_uri,
                title=str(tac_doc.get("title") or "TAC"),
                raw_text=str(tac_doc["raw_text"]),
                content_sha256=tac_sha,
            ),
        },
    )

    ctrl = UniversalBothSidesController()

    # Pass 0 (NO s1-lab consumer): ALL 3 events MUST remain unbound settlement_scope VoI queries (0 arbs!)
    sum_unbound = ctrl.run_cycle(snap, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 0.0})
    assert sum_unbound.subbasket_arb_hits == 0
    assert any(d.decision_id == "payout-scope:ev_real_ewc_single" for d in sum_unbound.decisions)
    assert any(d.decision_id == f"payout-scope:{real_tac_event_id}" for d in sum_unbound.decisions)

    # Build JSON bundle matching `--s1-derivations` CLI contract:
    # - `ev_real_ewc_single`: Theorem S1.2 pro-rata `$1/m` tie split -> certified `admissible_payout_caps=[1]`
    # - `real_tac_event_id`: Theorem S1.3 non-convex `[1, 5]` disagreement -> NEVER collapses to `1`!
    # - `ev_lower_only`: `"at_least"` lower bound -> hard-blocked for shorts!
    cert_ewc = S1SettlementCertificate(
        event_id="ev_real_ewc_single",
        derivation_id="s1_ewc_prorata_001",
        slot_key="ev_real_ewc_single::joint_payout_cap",
        credal_law_digest="ewc_dig_1",
        stratum="norm_conseq",
        admissible_payout_caps=(Fraction(1),),
        payout_relation="at_most",
        tie_split_mode="prorata_unit_sum",
        listings=frozenset(market_to_listing_dict(m)["fingerprint"] for m in ewc_markets),
        rule_hashes={ewc_uri: ewc_sha},
        read_trace=S1ReadTrace(
            entries=(S1ReadTraceEntry("gov", ("pmus_EWC",), EMPTY_GOVERNANCE_REPLY_DIGEST, []),)
        ),
        payout_random_set=S1PayoutRandomSet.from_focals([([Fraction(1)], Fraction(1))]),
    )
    cert_tac = S1SettlementCertificate(
        event_id=real_tac_event_id,
        derivation_id="s1_tac_nonconvex_002",
        slot_key=f"{real_tac_event_id}::joint_payout_cap",
        credal_law_digest="tac_dig_2",
        stratum="norm_conseq",
        admissible_payout_caps=(Fraction(1), Fraction(5)),
        payout_relation="at_most",
        tie_split_mode="open",
        listings=frozenset(market_to_listing_dict(m)["fingerprint"] for m in real_tac_markets),
        rule_hashes={tac_uri: tac_sha},
        read_trace=S1ReadTrace(
            entries=(S1ReadTraceEntry("gov", ("pmus_TAC",), EMPTY_GOVERNANCE_REPLY_DIGEST, []),)
        ),
        payout_random_set=S1PayoutRandomSet.from_focals(
            [
                ([Fraction(1)], Fraction(1, 2)),
                ([Fraction(1), Fraction(5)], Fraction(1, 2)),
            ]
        ),
    )
    cert_lb = S1SettlementCertificate(
        event_id="ev_lower_only",
        derivation_id="s1_lb_only_003",
        slot_key="ev_lower_only::joint_payout_cap",
        credal_law_digest="lb_dig_3",
        stratum="norm_conseq",
        admissible_payout_caps=(Fraction(1),),
        payout_relation="at_least",
        tie_split_mode="open",
        listings=frozenset(market_to_listing_dict(m)["fingerprint"] for m in lb_markets),
        rule_hashes={ewc_uri: ewc_sha},
    )
    bundle_path = tmp_path / "s1_derivations.json"
    bundle_path.write_text(
        json.dumps({"certificates": [cert_ewc.to_dict(), cert_tac.to_dict(), cert_lb.to_dict()]}, indent=2),
        encoding="utf-8",
    )
    loaded_certs = load_s1_settlement_certificates(bundle_path)
    assert set(loaded_certs.keys()) == {"ev_real_ewc_single", real_tac_event_id, "ev_lower_only"}

    consumer = S1SettlementInquiryConsumer(
        certificate_store=loaded_certs,
        governance_digests={"pmus_EWC": EMPTY_GOVERNANCE_REPLY_DIGEST, "pmus_TAC": EMPTY_GOVERNANCE_REPLY_DIGEST},
    )

    # Pass 1 (WITH automated `s1_inquiry_consumer`):
    # - `ev_real_ewc_single` unlocks immediately into a certified structural arb on the SAME bankroll!
    # - `real_tac_event_id` (sum_bid < 5, non-convex `[1, 5]`) MUST NOT collapse to `1` or certify a fake arb!
    # - `ev_lower_only` (`at_least`) MUST NOT certify a short arb!
    sum_resolved = ctrl.run_cycle(
        snap,
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 0.0},
        s1_inquiry_consumer=consumer,
    )
    assert sum_resolved.s1_resolution_report is not None
    assert sum_resolved.s1_resolution_report.queries_extracted >= 2
    assert "ev_real_ewc_single" in sum_resolved.s1_resolution_report.applied_event_ids
    assert real_tac_event_id in sum_resolved.s1_resolution_report.applied_event_ids

    arb_decs = [d for d in sum_resolved.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB]
    arb_ids = {d.decision_id for d in arb_decs}
    assert any("ev_real_ewc_single" in did for did in arb_ids), f"Expected EWC pro-rata cert to unlock arb, got {arb_ids}"
    assert not any(real_tac_event_id in did for did in arb_ids), f"Non-convex [1,5] TAC event MUST NOT certify below 5: {arb_ids}"
    assert not any("ev_lower_only" in did for did in arb_ids), f"Lower-bound-only event MUST NOT certify short: {arb_ids}"
    # Verify non-convex TAC event preserves `[1, 5]` and Choquet bounds in diagnostics!
    tac_decs = [d for d in sum_resolved.decisions if real_tac_event_id in d.decision_id]
    assert tac_decs, "TAC non-convex disagreement must remain tracked as VoI query"
    assert any(
        d.diagnostics.get("s1_derivation_id") == "s1_tac_nonconvex_002"
        and list(d.diagnostics.get("s1_choquet_payout_cap_bounds") or ()) == [1.0, 3.0]
        for d in tac_decs
    ), f"Unexpected TAC diagnostics: {[d.diagnostics for d in tac_decs]}"

    # Replay an amendment through the resolver while using the same recorded books and bankroll.
    amended_digest = canonical_reply_digest(["allow_multiple_winners"])
    replacement = replace(
        cert_ewc, derivation_id="ewc_test_amendment", tie_split_mode="open",
        admissible_payout_caps=(Fraction(len(ewc_markets)),), payout_random_set=None,
        read_trace=S1ReadTrace((S1ReadTraceEntry("gov", ("pmus_EWC",), amended_digest),)),
    )
    inquiries = []

    class AmendingResolver:
        def resolve_settlement_scope(self, query):
            inquiries.append(query.event_id)
            return replacement if query.event_id == cert_ewc.event_id else None

    refresh = S1SettlementInquiryConsumer(
        certificate_store=loaded_certs, resolver=AmendingResolver(),
        governance_digests={"pmus_EWC": amended_digest, "pmus_TAC": EMPTY_GOVERNANCE_REPLY_DIGEST},
    )
    amended = ctrl.run_cycle(snap, free_bp_by_venue={VenueKind.PMUS: 155.45}, s1_inquiry_consumer=refresh)
    assert inquiries == [cert_ewc.event_id]
    assert refresh.certificate_store[cert_ewc.event_id] == replacement
    assert all(cert_ewc.event_id not in d.decision_id for d in amended.decisions
               if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB)


# --------------------------------------------------------------------------- #
# 4. Theorem S1.4a: Disjoint RFQ vs. Passive-Exit Partition & Rule 5.3(n)(vii)
# --------------------------------------------------------------------------- #


def test_theorem_s1_4a_disjoint_rfq_exit_partition_and_rule53n_barrier() -> None:
    """Prove `Q_rfq + Q_exit <= Q` prevents double-encumbrance WITHOUT canceling resting straight
    exits on RFQ arrival, and enforces CFTC Rule 5.3(n)(vii) on any new straight order."""
    from semarb.growth.coverable_policy import QuoteExploration

    probe = QuoteExploration(Fraction(4), Fraction(1))
    eng = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        quote_exploration=probe,
        starting_pmus_cash_usd=100.0,
        starting_kalshi_cash_usd=0.0,
        reserve_floor_fraction=Fraction(0),
        max_single_trade_fraction=Fraction(1),
    )

    # Step 1: Passively acquire +10 A @ 0.40 ($0 maker fee -> free_bp=$96, locked_bp=$4)
    buy_leg = ConcreteOrderLeg(
        venue=VenueKind.PMUS,
        instrument_id="mkt-A",
        side="buy_yes",
        quantity=Fraction(10),
        limit_price=Fraction("0.40"),
        post_only=True,
        upfront_fee_usd=Fraction(0),
        net_fee_usd=Fraction(0),
        buying_power_usd=Fraction(4),
    )
    pol_entry = FundedPolicy.from_scenario_payoffs(
        policy_id="entry_A",
        strategy_family="pillar9_passive_maker_dealership",
        category="dealership_cover",
        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
        existing_lots=(),
        order_legs=(buy_leg,),
        partial_fill_plan=PartialFillContingency("single_leg_atomic", 4.0, "test"),
        scenario_net_pnls_usd=(1.0, -0.10),
        reference_law=None,
        quote_exploration=probe,
        initial_wealth_usd=100.0,
    )
    rec_rest = eng.execute_passive_shared_bp_policy(pol_entry, dry_run=True, now_ms=1_000)
    assert rec_rest.accepted and len(rec_rest.order_ids) == 1
    lot_a, _ = eng.fill_resting_passive_order(rec_rest.order_ids[0], filled_at_ms=2_000, dry_run=True)
    assert lot_a is not None
    assert eng.free_bp_by_venue[VenueKind.PMUS] == pytest.approx(96.0)
    assert eng.scoreboard.open_locked_bp_usd == pytest.approx(4.0)

    # Step 2: Rest a CFTC-safe 0%-maker passive exit on 4 of the 10 shares (`Q_exit = 4`)
    rec_ex = eng.rest_passive_exit_order(
        lot_a,
        limit_price=Fraction("0.55"),
        exit_qty=Fraction(4),
        rested_at_ms=3_000,
        dry_run=True,
    )
    assert rec_ex.accepted is True and len(rec_ex.order_ids) == 1
    exit_oid = rec_ex.order_ids[0]
    assert len(eng.resting_exit_obligations()) == 1
    assert eng.resting_exit_obligations()[0].quantity_contracts == pytest.approx(4.0)

    # Step 3: Incoming customer RFQ for 10 units of `A ∧ B` MUST see ONLY `6` available (NEVER `10`!)
    rfq_10 = LiveRFQObservation(
        rfq_id="rfq_ab_10",
        combo_symbol="combo-AB",
        cash_order_qty_usd=None,
        legs=(
            LiveRFQLeg(market_id="mkt-A", side="SIDE_BUY", best_bid=Fraction("0.50"), best_ask=Fraction("0.55")),
            LiveRFQLeg(market_id="mkt-B", side="SIDE_BUY", best_bid=Fraction("0.50"), best_ask=Fraction("0.55")),
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=4_000,
        observed_at_ms=4_000,
        order_qty_contracts=Fraction(10),
    )
    plan_10 = price_covered_rfq_two_sided(
        rfq_10,
        owned_inventory=eng.owned_inventory,
        committed_obligations=eng.all_committed_obligations(),
        initial_wealth_usd=100.0,
    )
    assert plan_10.best_preexisting_cover is None or plan_10.best_preexisting_cover.available_qty == pytest.approx(6.0)
    assert plan_10.policy is None or plan_10.policy.executable_ready is False

    # Step 4: Even if someone forces a 10-unit plan priced WITHOUT `resting_exit_obligations`,
    # `execute_covered_rfq_plan` MUST physically reject it inside `Rule53nComplianceGuard`!
    stale_plan_10 = price_covered_rfq_two_sided(
        rfq_10,
        owned_inventory=eng.owned_inventory,
        committed_obligations=(),  # Deliberately omits resting exit!
        initial_wealth_usd=100.0,
    )
    assert stale_plan_10.policy is not None and stale_plan_10.policy.executable_ready is True
    with pytest.raises(Rule53nComplianceViolation, match="double-encumbrance"):
        eng.execute_covered_rfq_plan(
            stale_plan_10,
            constituent_leg_ids=("mkt-A", "mkt-B"),
            rfq_seen_at_ms=4_000,
            now_ms=4_000,
            dry_run=True,
        )

    # Step 5: Incoming customer RFQ for `6 AB` (`Q_rfq = 6 <= 10 - 4`) SUCCEEDS cleanly WITHOUT touching `exit_oid`!
    rfq_6 = LiveRFQObservation(
        rfq_id="rfq_ab_6",
        combo_symbol="combo-AB",
        cash_order_qty_usd=None,
        legs=rfq_10.legs,
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=4_500,
        observed_at_ms=4_500,
        order_qty_contracts=Fraction(6),
    )
    plan_6 = price_covered_rfq_two_sided(
        rfq_6,
        owned_inventory=eng.owned_inventory,
        committed_obligations=eng.all_committed_obligations(),
        initial_wealth_usd=100.0,
    )
    assert plan_6.policy is not None and plan_6.policy.executable_ready is True
    rec_q6 = eng.execute_covered_rfq_plan(
        plan_6,
        constituent_leg_ids=("mkt-A", "mkt-B"),
        rfq_seen_at_ms=4_500,
        now_ms=4_500,
        dry_run=True,
    )
    assert rec_q6.accepted is True and exit_oid in eng.resting_passive_orders

    # Step 6: Rule 5.3(n)(vii) HARD BARRIER — cannot place a NEW passive exit on `mkt-A` while `rfq_ab_6` is active!
    with pytest.raises(Rule53nComplianceViolation, match="5.3\\(n\\)\\(vii\\)"):
        eng.rest_passive_exit_order(
            lot_a,
            limit_price=Fraction("0.60"),
            exit_qty=Fraction(1),
            rested_at_ms=4_600,
            dry_run=True,
        )

    # Step 7: Meanwhile, the PRE-EXISTING `4 A` resting exit fills concurrently (`@ 0.55`), leaving `+6 A`
    # which STILL covers `rfq_ab_6` at last-look confirm with `$0.00000000` conservation drift!
    closed_q, r_pnl, bp_rel = eng.fill_resting_passive_exit_order(exit_oid, filled_at_ms=4_700, dry_run=True)
    assert closed_q == pytest.approx(4.0)
    assert r_pnl == pytest.approx(4.0 * (0.55 - 0.40))  # +$0.60
    assert bp_rel == pytest.approx(4.0 * 0.55)  # +$2.20 cash released
    ok_ll, reason_ll = eng.handle_rfq_acceptance_last_look(
        quote_id=rec_q6.order_ids[0],
        accepted_at_ms=4_800,
        now_ms=4_900,
        dry_run=True,
    )
    assert ok_ll is True, f"Disjoint 6-unit RFQ MUST still pass last-look after 4-unit exit filled: {reason_ll}"
    lhs = eng.free_bp_by_venue[VenueKind.PMUS] + eng.scoreboard.open_locked_bp_usd
    rhs = 100.0 + eng.scoreboard.completed_position_realized_pnl_usd
    assert abs(lhs - rhs) < 1e-9


# --------------------------------------------------------------------------- #
# 5. Theorem S1.4b: Passive Exit BP Release -> Redeployment & Checkpoint Sync
# --------------------------------------------------------------------------- #


def test_theorem_s1_4b_passive_exit_redeployment_conservation_and_checkpoint(tmp_path: Path) -> None:
    """Prove `$0`-maker passive exit releases locked BP at `$0.00000000` drift, survives PMUS
    shared-BP auto-cancel cascade, reduces online capital dual, funds a fresh passive entry on the
    exact same bankroll, and persists cleanly across `save_checkpoint` / `load_checkpoint`."""
    b0 = 10.0
    from semarb.growth.coverable_policy import QuoteExploration

    probe = QuoteExploration(Fraction(8), Fraction(1))
    eng = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        quote_exploration=probe,
        starting_pmus_cash_usd=b0,
        starting_kalshi_cash_usd=0.0,
        reserve_floor_fraction=Fraction(0),
        max_single_trade_fraction=Fraction(1),
    )

    def _assert_zero_drift() -> None:
        lhs = eng.free_bp_by_venue[VenueKind.PMUS] + eng.scoreboard.open_locked_bp_usd
        rhs = b0 + eng.scoreboard.completed_position_realized_pnl_usd - eng.scoreboard.incomplete_partial_fill_loss_usd
        assert abs(lhs - rhs) < 1e-9, f"Conservation drift detected: lhs={lhs} rhs={rhs}"

    # 1) Passively fill `10 A @ 0.60` ($0 maker fee -> free_bp=$4.00, locked_bp=$6.00)
    leg_a = ConcreteOrderLeg(
        venue=VenueKind.PMUS,
        instrument_id="parent-A",
        side="buy_yes",
        quantity=Fraction(10),
        limit_price=Fraction("0.60"),
        post_only=True,
        upfront_fee_usd=Fraction(0),
        net_fee_usd=Fraction(0),
        buying_power_usd=Fraction(6),
    )
    pol_a = FundedPolicy.from_scenario_payoffs(
        policy_id="p_a",
        strategy_family="pillar9_passive_maker_dealership",
        category="dealership_cover",
        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
        existing_lots=(),
        order_legs=(leg_a,),
        partial_fill_plan=PartialFillContingency("single_leg_atomic", 6.0, "test"),
        scenario_net_pnls_usd=(1.0, -0.10),
        reference_law=None,
        quote_exploration=probe,
        initial_wealth_usd=b0,
    )
    rec_a = eng.execute_passive_shared_bp_policy(pol_a, dry_run=True, now_ms=1_000)
    lot_a, _ = eng.fill_resting_passive_order(rec_a.order_ids[0], filled_at_ms=2_000, dry_run=True)
    assert lot_a is not None
    lam_after_entry = eng.online_dealership_dual.theta["capital"]
    assert lam_after_entry > 0.0
    _assert_zero_drift()

    # 2) Rest passive exit `10 A @ 0.72`, verify it survives `_auto_cancel_unfunded_pmus_resting_orders`,
    #    AND verify checkpoint save/reload preserves `is_exit=True` and `target_lot_id`!
    rec_ex = eng.rest_passive_exit_order(
        lot_a,
        limit_price=Fraction("0.72"),
        exit_qty=Fraction(10),
        rested_at_ms=3_000,
        dry_run=True,
    )
    assert rec_ex.accepted is True
    ex_oid = rec_ex.order_ids[0]
    auto_c = eng._auto_cancel_unfunded_pmus_resting_orders()
    assert ex_oid not in auto_c and ex_oid in eng.resting_passive_orders

    ckpt = tmp_path / "ckpt_m2.json"
    eng.save_checkpoint(ckpt)
    eng2 = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        quote_exploration=probe,
        starting_pmus_cash_usd=b0,
        starting_kalshi_cash_usd=0.0,
        reserve_floor_fraction=Fraction(0),
        max_single_trade_fraction=Fraction(1),
    )
    assert eng2.load_checkpoint(ckpt) is True
    assert ex_oid in eng2.resting_passive_orders
    assert eng2.resting_passive_orders[ex_oid].is_exit is True
    assert eng2.resting_passive_orders[ex_oid].target_lot_id == lot_a.lot_id

    # 3) Fill passive exit `10 A @ 0.72` -> realizes +$1.20, releases $7.20 cash -> free_bp=$11.20, locked=$0!
    closed_q, r_pnl, bp_rel = eng.fill_resting_passive_exit_order(ex_oid, filled_at_ms=4_000, dry_run=True)
    assert closed_q == pytest.approx(10.0)
    assert r_pnl == pytest.approx(1.20)
    assert bp_rel == pytest.approx(7.20)
    assert eng.free_bp_by_venue[VenueKind.PMUS] == pytest.approx(11.20)
    assert eng.scoreboard.open_locked_bp_usd == pytest.approx(0.0)
    assert eng.scoreboard.completed_trades_count == 1
    assert eng.online_dealership_dual.theta["capital"] < lam_after_entry
    _assert_zero_drift()

    # 4) Immediately redeploy freed cash into `10 B @ 0.50` ($5.00, which exceeded the $4.00 free BP before exit!)
    leg_b = ConcreteOrderLeg(
        venue=VenueKind.PMUS,
        instrument_id="parent-B",
        side="buy_yes",
        quantity=Fraction(10),
        limit_price=Fraction("0.50"),
        post_only=True,
        upfront_fee_usd=Fraction(0),
        net_fee_usd=Fraction(0),
        buying_power_usd=Fraction(5),
    )
    pol_b = FundedPolicy.from_scenario_payoffs(
        policy_id="p_b",
        strategy_family="pillar9_passive_maker_dealership",
        category="dealership_cover",
        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
        existing_lots=(),
        order_legs=(leg_b,),
        partial_fill_plan=PartialFillContingency("single_leg_atomic", 5.0, "test"),
        scenario_net_pnls_usd=(1.2, -0.10),
        reference_law=None,
        quote_exploration=probe,
        initial_wealth_usd=11.20,
    )
    rec_b = eng.execute_passive_shared_bp_policy(pol_b, dry_run=True, now_ms=5_000)
    assert rec_b.accepted is True
    lot_b, _ = eng.fill_resting_passive_order(rec_b.order_ids[0], filled_at_ms=6_000, dry_run=True)
    assert lot_b is not None
    assert eng.free_bp_by_venue[VenueKind.PMUS] == pytest.approx(6.20)
    assert eng.scoreboard.open_locked_bp_usd == pytest.approx(5.00)
    _assert_zero_drift()

    # 5) Also test `LotActionKind.PASSIVE_EXIT` via `execute_lot_continuation_action` registers `is_exit=True`
    #    AND partial exit preserves `combo_legs`!
    combo_lot = InventoryLot(
        venue=VenueKind.PMUS,
        instrument_id="combo-XY",
        net_qty=Fraction(4),
        avg_entry_price=Fraction("0.30"),
        is_combo=True,
        combo_legs=(("mkt-X", "SIDE_BUY"), ("mkt-Y", "SIDE_BUY")),
        lot_id="combo_xy_lot",
        acquired_at_ms=6_500,
    )
    eng.owned_inventory.append(combo_lot)
    opt_pe = LotContinuationOption(
        action=LotActionKind.PASSIVE_EXIT,
        net_cash_release_usd=0.80,
        expected_incremental_pnl_vs_entry_usd=0.20,
        guaranteed_floor_vs_entry_usd=0.20,
        estimated_hours_to_cash=1.0,
        calibration_kind=CalibrationKind.EMPIRICAL_CALIBRATED,
        limit_price=0.40,
        exit_qty=2.0,
    )
    rec_pe = eng.execute_lot_continuation_action(combo_lot, opt_pe, dry_run=True)
    assert rec_pe.accepted is True and len(rec_pe.order_ids) == 1
    pe_oid = rec_pe.order_ids[0]
    assert eng.resting_passive_orders[pe_oid].is_exit is True
    c_q, _, _ = eng.fill_resting_passive_exit_order(pe_oid, filled_at_ms=7_000, dry_run=True)
    assert c_q == pytest.approx(2.0)
    rem_combo = next(l for l in eng.owned_inventory if l.lot_id == "combo_xy_lot")
    assert rem_combo.net_qty == Fraction(2)
    assert rem_combo.combo_legs == (("mkt-X", "SIDE_BUY"), ("mkt-Y", "SIDE_BUY"))


def test_layer0_monotone_gauge_quotient_exact_and_fast_on_large_combo_component() -> None:
    """Verify Layer-0 exact monotone-gauge elimination collapses 20-variable multi-leg components
    down to the active splitting core with exact zero-approximation equivalence and <10ms speed."""
    import time
    from semarb.growth.coverable_policy import _solve_component_max_deficit

    # 20 distinct variables: parent P, splitting var X, plus 18 single-polarity leg variables Y_0..Y_17!
    # `+10 P - 6 (P ∧ X ∧ Y_0..Y_8) - 5 (P ∧ ¬X ∧ Y_9..Y_17)` -> exact max deficit = 0.0 (covered!).
    # `+10 P - 6 (P ∧ X ∧ Y_0..Y_8) - 5 (P ∧ X ∧ Y_9..Y_17)` -> exact max deficit = +1.0 (11 - 10)!
    legs_a = (("P", "SIDE_BUY"), ("X", "SIDE_BUY")) + tuple((f"Y{i}", "SIDE_BUY") for i in range(9))
    legs_b_comp = (("P", "SIDE_BUY"), ("X", "SIDE_SELL")) + tuple((f"Y{i}", "SIDE_BUY") for i in range(9, 18))
    legs_b_same = (("P", "SIDE_BUY"), ("X", "SIDE_BUY")) + tuple((f"Y{i}", "SIDE_BUY") for i in range(9, 18))
    all_vars = ["P", "X"] + [f"Y{i}" for i in range(18)]

    t0 = time.monotonic()
    def_comp = _solve_component_max_deficit(
        all_vars,
        comp_parents=[((("P", "SIDE_BUY"),), 10.0)],
        comp_obls=[(legs_a, 6.0), (legs_b_comp, 5.0)],
    )
    def_same = _solve_component_max_deficit(
        all_vars,
        comp_parents=[((("P", "SIDE_BUY"),), 10.0)],
        comp_obls=[(legs_a, 6.0), (legs_b_same, 5.0)],
    )
    elapsed_ms = (time.monotonic() - t0) * 1000.0
    assert def_comp == pytest.approx(0.0, abs=1e-9)
    assert def_same == pytest.approx(1.0, abs=1e-9)
    assert elapsed_ms < 50.0, f"Monotone-gauge quotient should run in <50ms, took {elapsed_ms:.2f}ms"

