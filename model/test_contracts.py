"""End-to-end contract tests for the canonical `semarb-zstar-v3` `model/` pipeline:
- Lossless variable-length `semantic_blocks.py` (zero `max_blocks` cap, byte-exact reconstruction);
- Orthogonal lossless `permitted_dataset.py` over `PermittedTransitionBatch` JSONL covering ALL 5
  ingress families (`book` multi-level L2, SHA-256-verified `S1RPLY01` `s1`, arbitrary-arity
  `cash`, `exec`, `ref` + `prov_vec`), chronological `SourceWithdrawal`, general continuous
  `last_quoted_mid in R`, multi-hop bridged clocks with `(0.0, 1.0)` on `Uncomparable`,
  non-backdated `PosingIssuance`, strict `selection_cut` gating, multi-class semantic
  distributions, and retained right-censored OOS rows;
- Exact rational `calibration.py` censoring brackets, Kantorovich-Rubinstein trajectory transport,
  and taped `FillPosting` economics;
- `architecture.py` + `train_and_export.py` live `xent.*` cross-entity universe rollout, windowed
  streaming truncated-BPTT (`train_epoch_windowed`), learned 10-task Kendall-Gal
  `TaskUncertaintyWeights`, **94/94 non-zero gradient coverage across every canonical tensor**,
  94-tensor `semarb-zstar-v3` bundle + parity probe export, and right-censored OOS JSONL export!
"""
from __future__ import annotations

import hashlib
import json
import math
import struct
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

import mlx.core as mx
import mlx.nn as nn
import mlx.optimizers as optim
import numpy as np

from model.architecture import ARCHITECTURE_VERSION, ArchSpec, ZStarModel
from model.calibration import (
    TrajectoryCredalLawSpec,
    TrajectoryOutcomeSpec,
    compute_proper_score_report,
    trajectory_kr_net_cash_bracket,
    trajectory_worst_prefix_downside_upper_bound,
    verify_pinsker_outer_tv_radius,
)
from model.export_gate4_predictions import export_oos_predictions_jsonl
from model.permitted_dataset import (
    CANONICAL_S1_MAGIC,
    decode_s1rply01_payload,
    elapsed_tau_and_sigma,
    extract_typed_ingress,
    load_permitted_dataset,
)
from model.semantic_blocks import (
    DEFAULT_BGE_DIR,
    WordPieceTokenizer,
    compute_blocks_digest,
    extract_utf8_block_spans,
)
from model.train_and_export import (
    NUM_TASKS,
    JointTrainingModule,
    _cross_entity_realization_loss,
    rollout_universe,
    train_epoch_windowed,
    train_from_permitted_export,
)


def _encode_s1rply01_payload(grid: list[Fraction], abstention: Fraction) -> bytes:
    """Canonical `S1RPLY01` wire encoder mirroring `rust/reading/src/client.rs`."""
    buf = bytearray(CANONICAL_S1_MAGIC)
    buf.extend(struct.pack("<Q", len(grid)))
    for r in (*grid, abstention):
        buf.extend(r.numerator.to_bytes(16, byteorder="little", signed=True))
        buf.extend(r.denominator.to_bytes(16, byteorder="little", signed=False))
    return bytes(buf)


class _DeterministicStubEncoder:
    """Fast deterministic variable-length block encoder exercising real lossless UTF-8 spans."""

    def __init__(self, d_sem: int = 16, target_block_bytes: int = 80) -> None:
        self.d_sem = d_sem
        self.target_block_bytes = target_block_bytes
        self.encoder_digest = hashlib.sha256(b"stub-deterministic-lossless-v3").hexdigest()

    def encode_many_texts(self, texts: list[str], **_: Any) -> dict[str, np.ndarray]:
        out: dict[str, np.ndarray] = {}
        for text in texts:
            pdig = hashlib.sha256(text.encode("utf-8")).hexdigest()
            spans = extract_utf8_block_spans(text, target_block_bytes=self.target_block_bytes)
            rows = []
            for sp in spans:
                d = hashlib.sha256(sp.text.encode("utf-8")).digest()
                vec = np.array(
                    [((d[i % 32] / 255.0) * 2.0 - 1.0) for i in range(self.d_sem)],
                    dtype=np.float32,
                )
                norm = float(np.linalg.norm(vec))
                rows.append(vec / max(norm, 1e-6))
            out[pdig] = np.stack(rows, axis=0)
        return out


def _make_sample_export_jsonl(path: Path) -> dict[str, Any]:
    """Write a rich multi-venue `PermittedTransitionBatch` JSONL exercising ALL 5 orthogonal
    ingress families (`book`, `s1`, `cash`, `exec`, `ref`), chronological `SourceWithdrawal`,
    multi-subject posings, multi-class `Distribution`, unbounded graded cash, and right-censoring."""
    long_rule = (
        "Section 1. Primary payout depends on official settlement determination.\n"
        "Section 2. Reference index observation window spans sixty seconds prior to expiry.\n"
        "Section 3. Exchange settlement committee governs market integrity and source outages.\n"
        "Section 4. LATE DISCRETION CLAUSE: If the primary source is unavailable, the exchange "
        "may void the contract at zero payout — full UTF-8 preservation €100 §4.2.\n"
    )
    short_rule = "Graded option vertical pays up to $5.00 per contract at expiry."
    temp_rule = "Temporary preliminary exchange bulletin subject to subsequent withdrawal."
    long_dig = hashlib.sha256(long_rule.encode("utf-8")).hexdigest()
    short_dig = hashlib.sha256(short_rule.encode("utf-8")).hexdigest()
    temp_dig = hashlib.sha256(temp_rule.encode("utf-8")).hexdigest()

    s1_bytes = _encode_s1rply01_payload(
        [Fraction(65, 100), Fraction(25, 100), Fraction(5, 100)], Fraction(5, 100)
    )
    s1_dig = hashlib.sha256(s1_bytes).hexdigest()

    dom_a = {"kind": "OriginClock", "origin": "kalshi", "clock_name": "exchange_utc"}
    dom_b = {"kind": "HostWallUtc", "host": "desk-host"}
    dom_c = {"kind": "OriginClock", "origin": "coinbase", "clock_name": "spot_utc"}
    dom_unbridged = {"kind": "OriginClock", "origin": "ibkr", "clock_name": "unbridged_utc"}

    bridges = [
        {
            "from_domain": dom_a,
            "to_domain": dom_b,
            "min_offset_ns": 100_000_000_000,
            "max_offset_ns": 100_000_000_000,
        },
        {
            "from_domain": dom_b,
            "to_domain": dom_c,
            "min_offset_ns": -40_000_000_000,
            "max_offset_ns": -40_000_000_000,
        },
    ]

    cov = {
        "streams": [
            {
                "projected_stream_id": 0,
                "origin": "kalshi",
                "channel": "ws/v2:trade",
                "has_attested_basis": True,
                "licensed_checkpoints": [{"licenses_whole": True, "breaks": 0}],
            }
        ]
    }

    def cut(n: int) -> dict[str, Any]:
        return {"next": n, "digest": hashlib.sha256(f"cut-{n}".encode()).hexdigest()}

    def p_dig(n: int) -> str:
        return hashlib.sha256(f"proj-{n}".encode()).hexdigest()

    batches: list[dict[str, Any]] = [
        # Cut 1: admit source blobs + bindings + Coinbase ReferenceQuote ($90,000 continuous mid!)
        #        + SystemOneReply (S1RPLY01) + CashCompletion + AccountStatement!
        {
            "tape_cut": cut(1),
            "record_wall_ns": 1_000_000_000_000,
            "permitted_step": 1,
            "projection_digest": p_dig(1),
            "information_term": {"kind": "unrestricted"},
            "coverage": cov,
            "clock_bridges": bridges,
            "source_blobs": [
                {"payload_digest": long_dig, "utf8_text": long_rule},
                {"payload_digest": short_dig, "utf8_text": short_rule},
                {"payload_digest": temp_dig, "utf8_text": temp_rule},
            ],
            "newly_visible": [
                {
                    "projected_index": 0,
                    "exposed_at_permitted_step": 1,
                    "row_id": "src.admit.long",
                    "content": {
                        "kind": "SourceBindingAdmission",
                        "authority": "kalshi",
                        "source_key": "rule-long",
                        "version_id": "v1",
                        "payload_digest": long_dig,
                        "precedence": 10,
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "CorpusDecl",
                    "lineage": ["catalog"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 10_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 1,
                    "exposed_at_permitted_step": 1,
                    "row_id": "src.admit.temp",
                    "content": {
                        "kind": "SourceBindingAdmission",
                        "authority": "kalshi",
                        "source_key": "rule-temp",
                        "version_id": "v1",
                        "payload_digest": temp_dig,
                        "precedence": 5,
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "CorpusDecl",
                    "lineage": ["catalog"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 10_500_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 2,
                    "exposed_at_permitted_step": 1,
                    "row_id": "src.admit.short",
                    "content": {
                        "kind": "SourceBindingAdmission",
                        "authority": "ibkr",
                        "source_key": "rule-short",
                        "version_id": "v1",
                        "payload_digest": short_dig,
                        "precedence": 10,
                    },
                    "authority": "ibkr",
                    "target_mechanism_writer": "ibkr",
                    "force": "Constitutive",
                    "stratum": "CorpusDecl",
                    "lineage": ["catalog"],
                    "subject": {"namespace": "ibkr", "key": "XSP-VERT-TR2"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 11_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 3,
                    "exposed_at_permitted_step": 1,
                    "row_id": "cb.spot",
                    "content": {
                        "kind": "ReferenceQuote",
                        "value": "90000/1",
                        "unit": "USD",
                        "metric_kind": "spot",
                    },
                    "authority": "coinbase",
                    "target_mechanism_writer": "coinbase",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["coinbase:ticker"],
                    "subject": {"namespace": "coinbase", "key": "BTC-USD"},
                    "permitted_source_instant": {
                        "domain": dom_c,
                        "value_ns": 72_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 4,
                    "exposed_at_permitted_step": 1,
                    "row_id": "s1.reply.1",
                    "content": {
                        "kind": "SystemOneReply",
                        "request_digest": hashlib.sha256(b"req-1").hexdigest(),
                        "model_id": "bison-1",
                        "reply_digest": s1_dig,
                        "payload_bytes_hex": s1_bytes.hex(),
                    },
                    "authority": "system_one",
                    "target_mechanism_writer": "system_one",
                    "force": "Reportive",
                    "stratum": "NormConseq",
                    "lineage": ["bison-1"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 12_500_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 5,
                    "exposed_at_permitted_step": 1,
                    "row_id": "cash.comp.1",
                    "content": {
                        "kind": "CashCompletion",
                        "world_id": "w-base",
                        "payout_vector": ["1/1", "7/2", "-1/4"],
                    },
                    "authority": "exact",
                    "target_mechanism_writer": "exact",
                    "force": "Constitutive",
                    "stratum": "DefEq",
                    "lineage": ["exact:seam"],
                    "subject": {"namespace": "ibkr", "key": "XSP-VERT-TR2"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 13_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 6,
                    "exposed_at_permitted_step": 1,
                    "row_id": "acct.stmt.1",
                    "content": {
                        "kind": "AccountStatement",
                        "account_key": "kalshi:main",
                        "free_cash": "2269/100",
                        "reserved_cash": "500/100",
                        "currency": "USD",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:account"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 13_500_000_000,
                        "precision": "Nanoseconds",
                    },
                },
            ],
            "new_posings": [],
            "new_issuances": [],
            "assessments": [],
        },
        # Cut 2: withdraw temporary bulletin + multi-level L2 book + TradePrint + OrderEvent + FillPosting
        #        + Coinbase second tick (exogenous shock!) + PriorToSelectionCut posings 1 (multi-subject!) & 2!
        {
            "tape_cut": cut(2),
            "record_wall_ns": 1_000_005_000_000,
            "permitted_step": 2,
            "projection_digest": p_dig(2),
            "coverage": cov,
            "newly_visible": [
                {
                    "projected_index": 7,
                    "exposed_at_permitted_step": 2,
                    "row_id": "src.withdraw.temp",
                    "content": {
                        "kind": "SourceWithdrawal",
                        "authority": "kalshi",
                        "source_key": "rule-temp",
                        "version_id": "v1",
                        "reason": "superseded by final determination rule",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "CorpusDecl",
                    "lineage": ["catalog"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 14_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 8,
                    "exposed_at_permitted_step": 2,
                    "row_id": "cb.spot.shock",
                    "content": {
                        "kind": "ReferenceQuote",
                        "value": "91250/1",
                        "unit": "USD",
                        "metric_kind": "spot",
                    },
                    "authority": "coinbase",
                    "target_mechanism_writer": "coinbase",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["coinbase:ticker"],
                    "subject": {"namespace": "coinbase", "key": "BTC-USD"},
                    "permitted_source_instant": {
                        "domain": dom_c,
                        "value_ns": 74_500_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 9,
                    "exposed_at_permitted_step": 2,
                    "row_id": "kalshi.tr1",
                    "content": {
                        "kind": "TradePrint",
                        "price": "72/100",
                        "size": "15/1",
                        "aggressor_side": "Buy",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:ws/v2:trade"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 15_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 10,
                    "exposed_at_permitted_step": 2,
                    "row_id": "ibkr.ob2",
                    "content": {
                        "kind": "OrderBookSnapshot",
                        "bids": [["28/100", "40/1"], ["26/100", "120/1"], ["24/100", "300/1"]],
                        "asks": [["32/100", "20/1"], ["35/100", "85/1"]],
                        "unit": "USD",
                    },
                    "authority": "ibkr",
                    "target_mechanism_writer": "ibkr",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["ibkr:l2"],
                    "subject": {"namespace": "ibkr", "key": "XSP-VERT-TR2"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 15_250_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 11,
                    "exposed_at_permitted_step": 2,
                    "row_id": "kalshi.ord1",
                    "content": {
                        "kind": "OrderEvent",
                        "account_key": "kalshi:main",
                        "client_order_id": "cid-tr1",
                        "venue_order_id": "vid-tr1",
                        "instrument_id": "MKT-TR1",
                        "side": "buy",
                        "limit_price": "72/100",
                        "requested_qty": "2/1",
                        "filled_qty": "1/1",
                        "remaining_qty": "1/1",
                        "status": "partially_filled",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:orders"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 15_500_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 12,
                    "exposed_at_permitted_step": 2,
                    "row_id": "kalshi.fill1",
                    "content": {
                        "kind": "FillPosting",
                        "account_key": "kalshi:main",
                        "client_order_id": "cid-tr1",
                        "fill_id": "fill-tr1",
                        "instrument_id": "MKT-TR1",
                        "side": "buy",
                        "fill_price": "72/100",
                        "fill_qty": "1/1",
                        "fee_charged": "141/10000",
                        "balance_delta": "2659/10000",
                        "currency": "USD",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:fills"],
                    "subject": {"namespace": "kalshi", "key": "MKT-TR1"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 16_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
            ],
            "new_posings": [
                {
                    "posing_id": 1,
                    "query_id": "q:tr1_cross_venue",
                    "subjects": [
                        {"namespace": "kalshi", "key": "MKT-TR1"},
                        {"namespace": "coinbase", "key": "BTC-USD"},
                    ],
                    "event_cluster": "EV-TR1",
                    "input_cut": cut(2),
                    "acquisition_cost_usd": 0.0002,
                },
                {
                    "posing_id": 2,
                    "query_id": "q:tr2_graded",
                    "subjects": [{"namespace": "ibkr", "key": "XSP-VERT-TR2"}],
                    "event_cluster": "EV-TR2",
                    "input_cut": cut(2),
                },
            ],
            "new_issuances": [
                {
                    "posing_id": 1,
                    "issued_cut": cut(2),
                    "issued_permitted_step": 2,
                    "issued_wall_ns": 1_000_005_000_000,
                    "last_observation_wall_ns": 1_000_004_000_000,
                },
                {
                    "posing_id": 2,
                    "issued_cut": cut(2),
                    "issued_permitted_step": 2,
                    "issued_wall_ns": 1_000_005_000_000,
                    "last_observation_wall_ns": 1_000_004_500_000,
                },
            ],
            "assessments": [],
        },
        # Cut 3: Resolve posing 1 (Boolean True) and posing 2 (GradedRational $3.50 > 1.0!);
        #        pose posing 3 (late-resolved after cut 5) AND posing 7 (3-class semantic Distribution!).
        {
            "tape_cut": cut(3),
            "record_wall_ns": 1_000_010_000_000,
            "permitted_step": 3,
            "projection_digest": p_dig(3),
            "coverage": cov,
            "newly_visible": [
                {
                    "projected_index": 13,
                    "exposed_at_permitted_step": 3,
                    "row_id": "kalshi.tr3",
                    "content": {
                        "kind": "TradePrint",
                        "price": "55/100",
                        "size": "10/1",
                        "aggressor_side": "Buy",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:ws/v2:trade"],
                    "subject": {"namespace": "kalshi", "key": "MKT-LATE-TR"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 20_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 14,
                    "exposed_at_permitted_step": 3,
                    "row_id": "fomc.dist.quote",
                    "content": {
                        "kind": "OrderBookLevel",
                        "side": "Bid",
                        "price": "40/100",
                        "size": "50/1",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:l2"],
                    "subject": {"namespace": "kalshi", "key": "FOMC-3WAY"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 21_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
            ],
            "new_posings": [
                {
                    "posing_id": 3,
                    "query_id": "q:late_tr",
                    "subjects": [{"namespace": "kalshi", "key": "MKT-LATE-TR"}],
                    "event_cluster": "EV-LATE",
                    "input_cut": cut(3),
                },
                {
                    "posing_id": 7,
                    "query_id": "q:fomc_3way",
                    "subjects": [{"namespace": "kalshi", "key": "FOMC-3WAY"}],
                    "event_cluster": "EV-FOMC",
                    "input_cut": cut(3),
                    "answer_type": {
                        "kind": "Distribution",
                        "labels": ["Rate cut 25bps", "Rates unchanged", "Rate hike 25bps"],
                    },
                },
            ],
            "new_issuances": [
                {
                    "posing_id": 3,
                    "issued_cut": cut(3),
                    "issued_permitted_step": 3,
                    "issued_wall_ns": 1_000_010_000_000,
                    "last_observation_wall_ns": 1_000_009_000_000,
                },
                {
                    "posing_id": 7,
                    "issued_cut": cut(3),
                    "issued_permitted_step": 3,
                    "issued_wall_ns": 1_000_010_000_000,
                    "last_observation_wall_ns": 1_000_009_500_000,
                },
            ],
            "assessments": [
                {
                    "posing_id": 1,
                    "evaluation_cut": cut(3),
                    "support": {"kind": "Established", "value": {"kind": "Boolean", "value": True}},
                    "censoring": {"kind": "Uncensored"},
                },
                {
                    "posing_id": 2,
                    "evaluation_cut": cut(3),
                    "support": {
                        "kind": "Established",
                        "value": {"kind": "GradedRational", "value": "7/2", "unit": "USD"},
                    },
                    "censoring": {"kind": "Uncensored"},
                },
            ],
        },
        # Cut 4: Resolve 3-class semantic distribution posing 7 BEFORE selection_cut=5!
        {
            "tape_cut": cut(4),
            "record_wall_ns": 1_000_015_000_000,
            "permitted_step": 4,
            "projection_digest": p_dig(4),
            "coverage": cov,
            "newly_visible": [],
            "new_posings": [],
            "new_issuances": [],
            "assessments": [
                {
                    "posing_id": 7,
                    "evaluation_cut": cut(4),
                    "support": {
                        "kind": "Established",
                        "value": {
                            "kind": "Distribution",
                            "entries": [
                                {"label": "Rate cut 25bps", "prob": "7/10"},
                                {"label": "Rates unchanged", "prob": "2/10"},
                                {"label": "Rate hike 25bps", "prob": "1/10"},
                            ],
                        },
                    },
                    "censoring": {"kind": "Uncensored"},
                }
            ],
        },
        # Cut 5 (= selection_cut_next): OOS posings 4 (resolved YES + taped fill), 5 (minute-one), 6 (RIGHT-CENSORED!)
        {
            "tape_cut": cut(5),
            "record_wall_ns": 1_000_020_000_000,
            "permitted_step": 5,
            "projection_digest": p_dig(5),
            "coverage": cov,
            "newly_visible": [
                {
                    "projected_index": 15,
                    "exposed_at_permitted_step": 5,
                    "row_id": "src.admit.oos4",
                    "content": {
                        "kind": "SourceBindingAdmission",
                        "authority": "kalshi",
                        "source_key": "rule-long-oos4",
                        "version_id": "v1",
                        "payload_digest": long_dig,
                        "precedence": 10,
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "CorpusDecl",
                    "lineage": ["catalog"],
                    "subject": {"namespace": "kalshi", "key": "MKT-OOS4"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 30_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 16,
                    "exposed_at_permitted_step": 5,
                    "row_id": "kalshi.oos4",
                    "content": {
                        "kind": "TradePrint",
                        "price": "80/100",
                        "size": "30/1",
                        "aggressor_side": "Buy",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:ws/v2:trade"],
                    "subject": {"namespace": "kalshi", "key": "MKT-OOS4"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 35_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 17,
                    "exposed_at_permitted_step": 5,
                    "row_id": "pmus.oos6",
                    "content": {
                        "kind": "OrderBookSnapshot",
                        "bids": [["45/100", "10/1"]],
                        "asks": [["55/100", "10/1"]],
                        "unit": "USD",
                    },
                    "authority": "pmus",
                    "target_mechanism_writer": "pmus",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["pmus:ws/markets:books"],
                    "subject": {"namespace": "pmus", "key": "MKT-OOS6-CENS"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 35_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
                {
                    "projected_index": 18,
                    "exposed_at_permitted_step": 5,
                    "row_id": "desk.fill.oos4",
                    "content": {
                        "kind": "FillPosting",
                        "account_key": "kalshi:main",
                        "client_order_id": "cid-1",
                        "fill_id": "fill-1",
                        "instrument_id": "MKT-OOS4",
                        "side": "buy",
                        "fill_price": "80/100",
                        "fill_qty": "1/1",
                        "fee_charged": "112/10000",
                        "balance_delta": "1888/10000",
                        "currency": "USD",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["kalshi:fills"],
                    "subject": {"namespace": "kalshi", "key": "MKT-OOS4"},
                    "permitted_source_instant": {
                        "domain": dom_a,
                        "value_ns": 36_000_000_000,
                        "precision": "Nanoseconds",
                    },
                },
            ],
            "new_posings": [
                {
                    "posing_id": 4,
                    "query_id": "q:oos4",
                    "subjects": [{"namespace": "kalshi", "key": "MKT-OOS4"}],
                    "event_cluster": "EV-OOS4",
                    "input_cut": cut(5),
                },
                {
                    "posing_id": 5,
                    "query_id": "q:oos5_m1",
                    "subjects": [{"namespace": "ibkr", "key": "MKT-OOS5-MINUTE1"}],
                    "event_cluster": "EV-OOS5",
                    "input_cut": cut(5),
                },
                {
                    "posing_id": 6,
                    "query_id": "q:oos6_cens",
                    "subjects": [{"namespace": "pmus", "key": "MKT-OOS6-CENS"}],
                    "event_cluster": "EV-OOS6",
                    "input_cut": cut(5),
                },
            ],
            "new_issuances": [
                {
                    "posing_id": 4,
                    "issued_cut": cut(5),
                    "issued_permitted_step": 5,
                    "issued_wall_ns": 1_000_020_000_000,
                    "last_observation_wall_ns": 1_000_017_000_000,
                },
                {
                    "posing_id": 5,
                    "issued_cut": cut(5),
                    "issued_permitted_step": 5,
                    "issued_wall_ns": 1_000_020_000_000,
                    "last_observation_wall_ns": None,
                },
                {
                    "posing_id": 6,
                    "issued_cut": cut(5),
                    "issued_permitted_step": 5,
                    "issued_wall_ns": 1_000_020_000_000,
                    "last_observation_wall_ns": 1_000_019_000_000,
                },
            ],
            "assessments": [],
        },
        # Cut 6: Post-selection resolutions
        {
            "tape_cut": cut(6),
            "record_wall_ns": 1_000_030_000_000,
            "permitted_step": 6,
            "projection_digest": p_dig(6),
            "coverage": cov,
            "newly_visible": [],
            "new_posings": [],
            "new_issuances": [],
            "assessments": [
                {
                    "posing_id": 3,
                    "evaluation_cut": cut(6),
                    "support": {"kind": "Established", "value": {"kind": "Boolean", "value": True}},
                    "censoring": {"kind": "Uncensored"},
                },
                {
                    "posing_id": 4,
                    "evaluation_cut": cut(6),
                    "support": {"kind": "Established", "value": {"kind": "Boolean", "value": True}},
                    "censoring": {"kind": "Uncensored"},
                },
                {
                    "posing_id": 5,
                    "evaluation_cut": cut(6),
                    "support": {"kind": "Established", "value": {"kind": "Boolean", "value": False}},
                    "censoring": {"kind": "Uncensored"},
                },
                {
                    "posing_id": 6,
                    "evaluation_cut": cut(6),
                    "support": {"kind": "Enclosure", "lower": "0/1", "upper": "1/1"},
                    "censoring": {"kind": "RightCensored"},
                },
            ],
        },
    ]
    path.write_text("\n".join(json.dumps(b) for b in batches) + "\n", encoding="utf-8")
    return {
        "dom_a": dom_a,
        "dom_b": dom_b,
        "dom_c": dom_c,
        "dom_unbridged": dom_unbridged,
        "bridges": bridges,
        "long_rule": long_rule,
        "temp_dig": temp_dig,
        "s1_bytes": s1_bytes,
    }


class ModelContractsTest(unittest.TestCase):
    def test_lossless_variable_length_semantic_blocks_no_cap(self) -> None:
        long_text = "\n".join(
            [f"Clause {i}: governing payout obligation €{i} §{i}.1 — complete terms." for i in range(40)]
            + ["FINAL CLAUSE 999: Exchange discretion may void payout upon authoritative outage."]
        )
        spans = extract_utf8_block_spans(long_text, target_block_bytes=256)
        self.assertGreater(len(spans), 6, "Must emit > 2 variable-length blocks with zero max_blocks cap")
        self.assertEqual("".join(s.text for s in spans), long_text, "Concatenation must be byte-exact")
        self.assertIn("FINAL CLAUSE 999", spans[-1].text)

        tok_path = DEFAULT_BGE_DIR / "tokenizer.json"
        if tok_path.exists():
            tok = WordPieceTokenizer(tok_path)
            _, tok_blocks = tok.encode_lossless_span_blocks(
                long_text, target_block_bytes=256, max_tokens_per_block=64, stride=48
            )
            self.assertGreater(len(tok_blocks), 6)

    def test_v3_orthogonal_ingress_s1rply01_withdrawal_causality_and_controls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "export.jsonl"
            meta = _make_sample_export_jsonl(p)
            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds = load_permitted_dataset(p, enc, selection_cut_next=5, d_sem=16)

            # Posing 3 resolved AFTER cut 5 -> masked out; posings 1, 2, 7 present!
            self.assertEqual([t.posing_id for t in ds.prior_train], [1, 2, 7])
            tr1, tr2, tr7 = ds.prior_train
            self.assertEqual(tr1.outcome_kind, "boolean")
            self.assertEqual(len(tr1.all_subject_keys), 2)
            self.assertAlmostEqual(tr1.funded_net_cash or 0.0, 0.2659, places=4)
            self.assertAlmostEqual(tr1.incomplete_fill_ratio or 0.0, 0.5, places=6)
            self.assertIsNotNone(tr1.funded_capital_velocity)
            self.assertEqual(tr1.system_one_reply_count, 1)
            self.assertNotIn(
                meta["temp_dig"],
                tr1.source_payload_digests,
                "Withdrawn source MUST disappear from subject active source digests!",
            )

            self.assertEqual(tr2.outcome_kind, "graded_rational")
            self.assertIsNone(tr2.outcome_y)
            self.assertAlmostEqual(tr2.outcome_cash or 0.0, 3.5, places=6)
            self.assertEqual(tr7.outcome_kind, "distribution")
            self.assertEqual(
                tr7.outcome_dist_labels, ("Rate cut 25bps", "Rates unchanged", "Rate hike 25bps")
            )
            for lbl in tr7.outcome_dist_labels or ():
                self.assertIn(lbl, ds.encoded_labels_by_text)

            # Verify chronological SourceWithdrawal removed `temp_dig` from `universe_active_source_digests`!
            cut1_steps = [s for s in ds.universe_timeline if s.tape_cut_next == 1]
            cut2_steps = [s for s in ds.universe_timeline if s.tape_cut_next == 2]
            self.assertIn(meta["temp_dig"], cut1_steps[-1].universe_active_source_digests)
            self.assertNotIn(meta["temp_dig"], cut2_steps[0].universe_active_source_digests)

            # ALL 3 OOS posings retained, including minute-one (id 5) and right-censored (id 6)!
            self.assertEqual([t.posing_id for t in ds.oos_all], [4, 5, 6])
            self.assertEqual([t.posing_id for t in ds.oos_resolved], [4, 5])
            self.assertEqual([t.posing_id for t in ds.oos_censored], [6])
            self.assertGreater(tr1.semantic_blocks.shape[0], 2)
            self.assertEqual(len(compute_blocks_digest(tr1.semantic_blocks)), 64)

            oos4 = ds.oos_all[0]
            self.assertEqual(oos4.issued_wall_ns, 1_000_020_000_000)
            self.assertEqual(oos4.observation_age_ns, 3_000_000)
            self.assertEqual(len(oos4.recorded_fills), 1)
            self.assertEqual(oos4.recorded_fills[0].balance_delta, Fraction(1888, 10000))

            # Multi-hop clock bridge A -> B -> C (+60s) & Uncomparable unit nat `(0.0, 1.0)`!
            inst_a = {"domain": meta["dom_a"], "value_ns": 10_000_000_000, "precision": "Nanoseconds"}
            inst_c = {"domain": meta["dom_c"], "value_ns": 75_000_000_000, "precision": "Nanoseconds"}
            tau, sig = elapsed_tau_and_sigma(inst_a, inst_c, meta["bridges"])
            self.assertAlmostEqual(tau, math.log1p(5.0), places=6)
            self.assertAlmostEqual(sig, 0.0, places=6)
            inst_u = {"domain": meta["dom_unbridged"], "value_ns": 10_000_000_000, "precision": "Nanoseconds"}
            self.assertEqual(elapsed_tau_and_sigma(inst_a, inst_u, meta["bridges"]), (0.0, 1.0))

            # Orthogonal lossless typed ingress checks:
            # 1. Multi-level L2 OrderBookSnapshot retains ALL 5 levels (not truncated to L1!)
            l2_item = extract_typed_ingress(
                {
                    "content": {
                        "kind": "OrderBookSnapshot",
                        "bids": [["28/100", "40/1"], ["26/100", "120/1"], ["24/100", "300/1"]],
                        "asks": [["32/100", "20/1"], ["35/100", "85/1"]],
                        "unit": "USD",
                    },
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                },
                {"streams": []},
            )
            self.assertEqual(l2_item.family, "book")
            self.assertEqual(l2_item.tokens.shape, (5, 5))
            self.assertAlmostEqual(l2_item.quoted_mid or 0.0, 0.30, places=6)

            # 2. ReferenceQuote ($90,000) preserves continuous quoted_mid = 90000.0 (unbounded R!)
            ref_item = extract_typed_ingress(
                {
                    "content": {"kind": "ReferenceQuote", "value": "90000/1", "unit": "USD", "metric_kind": "spot"},
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                },
                {"streams": []},
            )
            self.assertEqual(ref_item.family, "ref")
            self.assertEqual(ref_item.tokens.shape, (10,))
            self.assertAlmostEqual(ref_item.quoted_mid or 0.0, 90000.0, places=2)

            # 3. S1RPLY01 exact decode + SHA-256 tamper refusal!
            grid, abst = decode_s1rply01_payload(meta["s1_bytes"])
            self.assertEqual(len(grid), 3)
            self.assertEqual(abst, Fraction(5, 100))
            with self.assertRaises(ValueError):
                extract_typed_ingress(
                    {
                        "content": {
                            "kind": "SystemOneReply",
                            "request_digest": "0" * 64,
                            "model_id": "bison-1",
                            "reply_digest": "f" * 64,  # tampered digest!
                            "payload_bytes_hex": meta["s1_bytes"].hex(),
                        },
                        "force": "Reportive",
                        "stratum": "NormConseq",
                    },
                    {"streams": []},
                )

            # 4. TradePrint refuses untyped string "yes"
            with self.assertRaises(ValueError):
                extract_typed_ingress(
                    {
                        "content": {"kind": "TradePrint", "price": "50/100", "size": "1/1", "aggressor_side": "yes"},
                        "force": "Constitutive",
                        "stratum": "RecordObs",
                    },
                    {"streams": []},
                )

            # 5. Backdated PosingIssuance and tampered source_blobs MUST be refused!
            bad_p = Path(td) / "bad_backdate.jsonl"
            bad_lines = p.read_text(encoding="utf-8").splitlines()
            b2 = json.loads(bad_lines[1])
            b2["new_issuances"][0]["issued_cut"] = {"next": 1, "digest": hashlib.sha256(b"cut-1").hexdigest()}
            bad_lines[1] = json.dumps(b2)
            bad_p.write_text("\n".join(bad_lines) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                load_permitted_dataset(bad_p, enc, selection_cut_next=5, d_sem=16)

            bad_blob = Path(td) / "bad_blob.jsonl"
            blob_lines = p.read_text(encoding="utf-8").splitlines()
            b0 = json.loads(blob_lines[0])
            b0["source_blobs"][0]["utf8_text"] += " TAMPERED"
            blob_lines[0] = json.dumps(b0)
            bad_blob.write_text("\n".join(blob_lines) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                load_permitted_dataset(bad_blob, enc, selection_cut_next=5, d_sem=16)

    def test_v3_all_94_tensors_live_gradients_windowed_tbptt_and_bundle_export(self) -> None:
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, max_hypotheses=4
        )
        joint_mod = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=7)
        model = joint_mod.zstar
        mx.eval(joint_mod.parameters())
        self.assertEqual(len(model.ordered_named_tensors()), 94)

        # Verify padded variable-length attention matches unpadded single-call Rust parity!
        b_short = np.random.default_rng(1).normal(size=(1, 16)).astype(np.float32)
        b_long = np.random.default_rng(2).normal(size=(5, 16)).astype(np.float32)
        s_short_unpadded = model.encode_source_blocks(mx.array(b_short))
        s_long_unpadded = model.encode_source_blocks(mx.array(b_long))

        padded = np.zeros((2, 5, 16), dtype=np.float32)
        padded[0, :1, :] = b_short
        padded[1, :5, :] = b_long
        mask = np.array([[1, 0, 0, 0, 0], [1, 1, 1, 1, 1]], dtype=np.float32)
        s_batched = model.encode_source_blocks(mx.array(padded), block_mask=mx.array(mask))
        mx.eval(s_short_unpadded, s_long_unpadded, s_batched)
        self.assertLess(float(np.max(np.abs(np.array(s_batched[0]) - np.array(s_short_unpadded)))), 1e-5)
        self.assertLess(float(np.max(np.abs(np.array(s_batched[1]) - np.array(s_long_unpadded)))), 1e-5)

        with tempfile.TemporaryDirectory() as td:
            exp_p = Path(td) / "export.jsonl"
            _make_sample_export_jsonl(exp_p)
            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds = load_permitted_dataset(exp_p, enc, selection_cut_next=5, d_sem=16)

            # Verify cross-entity rollout propagates NON-ZERO `g_t` AND real exogenous shock `delta_g_exog`!
            snaps = rollout_universe(model, ds, max_cut_next=5)
            mx.eval(snaps[1].g_cur, snaps[1].delta_g_exog, snaps[2].delta_g_exog, snaps[4].g_0)
            self.assertGreater(float(np.linalg.norm(np.array(snaps[4].g_0))), 0.0)
            self.assertGreater(
                float(np.linalg.norm(np.array(snaps[1].delta_g_exog)))
                + float(np.linalg.norm(np.array(snaps[2].delta_g_exog))),
                0.0,
                "Real concurrent cross-entity exogenous shock delta_g_exog must be non-zero!",
            )

            # STRICT 94/94 LIVE GRADIENT COVERAGE CHECK: EVERY SINGLE ONE of the 94 canonical tensors
            # AND all 10 Kendall-Gal task uncertainty weights MUST receive finite non-zero gradients!
            loss_and_grad = nn.value_and_grad(joint_mod, _cross_entity_realization_loss)
            loss, grads = loss_and_grad(joint_mod, ds, ds.prior_train)
            mx.eval(loss, grads)
            zero_grad_tensors: list[str] = []
            for tname, _ in model.ordered_named_tensors():
                attr = tname.replace(".", "_")
                g_arr = np.array(grads["zstar"][attr], dtype=np.float32)
                self.assertTrue(np.all(np.isfinite(g_arr)), f"Non-finite gradient in {tname}")
                if float(np.max(np.abs(g_arr))) == 0.0:
                    zero_grad_tensors.append(tname)
            self.assertEqual(
                zero_grad_tensors,
                [],
                f"Every single one of 94 tensors MUST receive live non-zero gradient! Zero-grad: {zero_grad_tensors}",
            )
            # Explicitly verify real exogenous-shock columns of `dyn.hidden.w` AND CEGIS feedback
            # columns of `reas.gate.w` receive strictly non-zero gradients (never dead slices!).
            dyn_w_grad = np.array(grads["zstar"]["dyn_hidden_w"], dtype=np.float32)
            exog_start = spec.d_z + spec.d_g + spec.d_act
            self.assertGreater(
                float(np.max(np.abs(dyn_w_grad[:, exog_start : exog_start + spec.d_exog]))),
                0.0,
                "Exogenous shock columns of dyn.hidden.w MUST receive live non-zero gradient!",
            )
            reas_gate_grad = np.array(grads["zstar"]["reas_gate_w"], dtype=np.float32)
            self.assertGreater(
                float(np.max(np.abs(reas_gate_grad[:, -8:]))),
                0.0,
                "CEGIS feedback columns of reas.gate.w MUST receive live non-zero gradient!",
            )
            tw_grad = np.array(grads["task_weights"]["log_vars"], dtype=np.float32)
            self.assertTrue(np.all(np.isfinite(tw_grad)))
            self.assertEqual(tw_grad.shape, (NUM_TASKS,))
            self.assertGreater(float(np.linalg.norm(tw_grad)), 0.0)

            # Verify multi-window streaming truncated-BPTT (`window_size=4`) updates cleanly!
            opt = optim.AdamW(learning_rate=1e-3, weight_decay=1e-2)
            win_loss = train_epoch_windowed(joint_mod, opt, ds, ds.prior_train, window_size=4)
            self.assertTrue(math.isfinite(win_loss))

            # Full training + 94-tensor v3 bundle & parity probe export + right-censored OOS export!
            out_dir = Path(td) / "bundle"
            report = train_from_permitted_export(
                export_jsonl_path=exp_p,
                selection_cut_next=5,
                out_dir=out_dir,
                encoder=enc,
                spec=spec,
                epochs=2,
                window_size=4,
            )
            self.assertEqual(report["architecture_version"], ARCHITECTURE_VERSION)
            self.assertEqual(report["tensor_count"], 94)
            self.assertEqual(report["n_oos_issued"], 3)
            self.assertEqual(report["n_oos_resolved"], 2)
            self.assertEqual(report["n_oos_censored"], 1)
            self.assertEqual(report["taped_fills"]["fill_count"], 1)
            self.assertEqual(len(report["learned_task_log_vars"]), NUM_TASKS)
            manifest = json.loads((out_dir / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["architecture_version"], "semarb-zstar-v3")
            self.assertEqual(len(manifest["tensors"]), 94)
            self.assertNotIn("d_obs", manifest["spec"])
            self.assertEqual(
                hashlib.sha256((out_dir / "weights.bin").read_bytes()).hexdigest(),
                manifest["weights_sha256"],
            )
            probe = json.loads((out_dir / "parity_probe.json").read_text(encoding="utf-8"))
            for key in (
                "semantic_block",
                "expected_src_vec_z",
                "expected_init_p_yes",
                "expected_stepped_p_yes",
                "semantic_label_blocks",
                "expected_sem_probs",
                "expected_time_horizon_secs",
                "expected_film_world_payouts",
            ):
                self.assertIn(key, probe)

            oos_jsonl = Path(td) / "oos_out.jsonl"
            meta_oos = export_oos_predictions_jsonl(
                export_jsonl_path=exp_p,
                selection_cut_next=5,
                bundle_dir=out_dir,
                out_jsonl_path=oos_jsonl,
                encoder=enc,
            )
            self.assertEqual(meta_oos["total_issued"], 3)
            self.assertEqual(meta_oos["resolved_count"], 2)
            self.assertEqual(meta_oos["right_censored_count"], 1)
            exported_rows = [json.loads(line) for line in oos_jsonl.read_text().splitlines() if line.strip()]
            self.assertEqual(len(exported_rows), 3)
            self.assertIsNone(exported_rows[2]["outcome_y"])
            self.assertEqual(exported_rows[2]["censoring_status"], "right_censored")

    def test_exact_calibration_censoring_and_kr_transport(self) -> None:
        rep = compute_proper_score_report(
            probs=[0.8, 0.2, 0.6],
            minute_one_probs=[0.5, 0.5, 0.5],
            baseline_prices=[0.7, None, 0.5],
            outcomes=[1.0, 0.0, None],
            clusters=["C1", "C2", "C3"],
            observation_ages_ns=[1_000, None, 5_000],
            taped_fills=[],
            scope_id="test",
            population_id="pop",
        )
        self.assertEqual(rep.n_oos_issued, 3)
        self.assertEqual(rep.n_oos_resolved, 2)
        self.assertEqual(rep.n_oos_censored, 1)
        self.assertEqual(rep.model_brier, Fraction(4, 100))
        self.assertEqual(rep.model_brier_censoring_lo, Fraction(8, 300))
        self.assertEqual(rep.model_brier_censoring_hi, Fraction(108, 300))
        self.assertEqual(rep.taped_fills.fill_count, 0)

        self.assertTrue(verify_pinsker_outer_tv_radius(Fraction(1, 2), Fraction(1, 2)))
        self.assertFalse(verify_pinsker_outer_tv_radius(Fraction(1, 2), Fraction(1, 4)))
        outcomes = [
            TrajectoryOutcomeSpec("both_fill", Fraction(1, 1), Fraction(0, 1), 10),
            TrajectoryOutcomeSpec("partial_hedge", Fraction(-1, 2), Fraction(2, 1), 20),
            TrajectoryOutcomeSpec("miss", Fraction(-2, 1), Fraction(10, 1), 30),
        ]
        laws = [
            TrajectoryCredalLawSpec(
                "L1",
                (
                    ("both_fill", Fraction(3, 5)),
                    ("partial_hedge", Fraction(1, 5)),
                    ("miss", Fraction(1, 5)),
                ),
            ),
            TrajectoryCredalLawSpec(
                "L2",
                (
                    ("both_fill", Fraction(4, 5)),
                    ("partial_hedge", Fraction(1, 5)),
                    ("miss", Fraction(0, 1)),
                ),
            ),
        ]
        lo, hi = trajectory_kr_net_cash_bracket(
            outcomes, laws, wasserstein_radius=Fraction(1, 20), payoff_lipschitz=Fraction(2, 1)
        )
        self.assertEqual(lo, Fraction(0, 1))
        self.assertEqual(hi, Fraction(4, 5))
        down_ub = trajectory_worst_prefix_downside_upper_bound(
            outcomes, laws, wasserstein_radius=Fraction(1, 20), downside_lipschitz=Fraction(10, 1)
        )
        self.assertEqual(down_ub, Fraction(29, 10))


if __name__ == "__main__":
    unittest.main()
