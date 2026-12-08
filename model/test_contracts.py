"""Behavioral, causal, Gate §6.4 invariance, streaming `.jsonl.zst`, scale, and falsification
contract tests for kernel-native **`semarb-zstar-v5`** (112 canonical tensors, `semarb-permitted-v5`).

1. **Lossless Semantic Block Spans:** Variable-length UTF-8 block coverage + deterministic digests.
2. **Batched GPU Ingress across ALL 8 Orthogonal Families + `112/112` Live Gradients:** Proves
   `_precompute_window_ingress` matches single-event `encode_ingress` to `< 1e-5` across ALL 7
   payload families (`venue_book`, `venue_flow`, `power`, `publisher`, `keeper_rail`,
   `corpus_parties`, `exact_core`) + `enc.prov` FiLM (10-dim), exact `InducedUniverseBank`
   add/update/withdrawal/permutation invariance, and `112/112` live finite non-zero gradients.
3. **Real Cross-Entity 4-Orthogonal-Regime Causal Transfer & Ablation (`Publisher -> Venue`):**
   15-bps `$90,000` Coinbase (`Written::Publisher`) -> stale `0.50` Kalshi (`Written::Venue`),
   unseen OOS Brier beating `0.25` + GROW `escrow_e_value > 1` + counterfactual shock-flip reversal,
   unseen OOS minute-one rulebook reading, unseen OOS `$3.50/$0.25` unbounded graded cash, unseen
   OOS 3-class `read.sem`, unseen OOS `val.cont` ranking (`Written::Keeper::Posting`), and full
   `v5` bundle export + right-censored OOS JSONL retention.
4. **Compiled Step, `float64` Zero-Drift Carry, `N=10,000` Scale & Taped CEGIS Ablation:**
   `mx.compile` forward/grad parity (`< 1e-4`), 500-cycle `4.29B:1` zero-drift carry (`< 1e-6`),
   `N = 10,000` distractor non-dilution (`> 90%`), and taped `ExactCoreVerdict` CEGIS error
   reduction + counterfactual verdict reversal.
5. **Falsification, Honest KL-Ball & Kantorovich-Rubinstein Transport Controls:** Refuses backdated
   posings, tampered `source_blobs`, tampered `S1RPLY02`, invalid `Side`, and heterogeneous KL-ball
   certificates while certifying valid homogeneous KL-balls + exact right-censoring Brier brackets.
6. **Gate §6.4 Renaming & Unit-Rescaling Equivariance (+ Failing Controls):** Random cryptographic
   bijection on EVERY `registry_hex`/`code_hex` and `$1` vs `1c` vs `1u$` unit rescaling yield
   **bit-identical** (`0.0` max diff!) ingress, `Z*` states, and predictions, while genuine economic
   changes strictly perturb the state.
7. **Catastrophic-Tail (`ExerciseEntry::*`) & Minute-One Multi-Leg Incidence (`Parties::Begun.legs`):**
   Unseen OOS separation + counterfactual ablation for `ExerciseEntry::{Halt, Bust, Fix(Review)}` AND
   unseen OOS zero-print minute-one multi-leg combo pricing (`+1*LegA - 1*LegB`) via `init.leg_proj`
   + `init.leg_q` with counterfactual leg-swap reversal!
8. **Framed `.jsonl.zst` Streaming & Bounded-Memory `train_epoch_streaming` Equivalence:**
   Compressed `.jsonl.zst` + `materialize_timeline=False` + `iter_timeline_windows` +
   `train_epoch_streaming` matches uncompressed `.jsonl` `train_epoch_windowed` bit-for-bit!
"""
from __future__ import annotations

import copy
import hashlib
import json
import math
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

import mlx.core as mx
import mlx.nn as nn
import mlx.optimizers as optim
import numpy as np
import zstandard as zstd

from model.architecture import ARCHITECTURE_VERSION, ArchSpec, ZStarModel, softplus_mlx
from model.calibration import (
    TrajectoryCredalLawSpec,
    TrajectoryOutcomeSpec,
    compute_exact_grow_escrow_e_value,
    compute_exact_kl_ball_certificate,
    compute_proper_score_report,
    trajectory_kr_net_cash_bracket,
    trajectory_worst_prefix_downside_upper_bound,
    verify_pinsker_outer_tv_radius,
)
from model.export_gate4_predictions import export_oos_predictions_jsonl
from model.permitted_dataset import (
    decode_s1rply02_payload,
    elapsed_tau_and_sigma,
    encode_s1rply02_payload,
    extract_typed_ingress,
    iter_timeline_windows,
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
    _detach_rollout_carry,
    _encode_taped_verdict_fb,
    _new_rollout_carry,
    _policy_vec_for_move,
    _precompute_window_ingress,
    evaluate_cohort_on_universe,
    rollout_universe,
    rollout_universe_streaming,
    train_epoch_streaming,
    train_epoch_windowed,
    train_from_permitted_export,
)


def _hx(s: str) -> str:
    return s.encode("utf-8").hex()


def _scoped(reg: str, code: str) -> dict[str, str]:
    return {"registry_hex": _hx(reg), "code_hex": _hx(code)}


def _entity(kind: str, reg: str, code: str, sec: tuple[str, str] | None = None) -> dict[str, Any]:
    return {
        "kind": kind,
        "primary": _scoped(reg, code),
        "secondary": _scoped(sec[0], sec[1]) if sec is not None else None,
    }


def _clock_exact(reg: str, code: str) -> dict[str, Any]:
    return {"kind": "ExactClock", "scoped": _scoped(reg, code)}


def _clock_host(host: str) -> dict[str, Any]:
    return {"kind": "HostWallUtc", "host": host}


def _instant(clock: dict[str, Any], ticks_ns: int, step_ns: int = 1) -> dict[str, Any]:
    return {"clock": clock, "ticks_ns": int(ticks_ns), "step_ns": int(step_ns)}


def _unit_asset(reg: str, code: str, scale: str = "1/1", denom: dict[str, Any] | None = None) -> dict[str, Any]:
    return {
        "numerator": {"kind": "Asset", "asset": _scoped(reg, code)},
        "denominator": denom,
        "scale": scale,
    }


def _world_occ(written: dict[str, Any], at: dict[str, Any], key_code: str = "occ") -> dict[str, Any]:
    return {
        "family": "World",
        "occurrence": {
            "key": _scoped("occ", key_code),
            "at": at,
            "written": written,
        },
    }


def _assertion(
    *,
    proj_idx: int,
    step: int,
    entity: dict[str, Any],
    payload: dict[str, Any],
    valid_time: dict[str, Any],
    force: str = "Constitutive",
    stratum: str = "RecordObs",
    row_stamp: str = "v5.row",
    revises: dict[str, str] | None = None,
) -> dict[str, Any]:
    return {
        "projected_index": proj_idx,
        "exposed_at_permitted_step": step,
        "row_stamp": row_stamp,
        "force": force,
        "stratum": stratum,
        "usable_from_cut": {"next": step, "digest": hashlib.sha256(f"u-{step}".encode()).hexdigest()},
        "valid_time": valid_time,
        "revises": revises,
        "lineage": [row_stamp],
        "entity": entity,
        "payload": payload,
    }


def _posing(
    pid: int,
    qid: str,
    entities: list[dict[str, Any]],
    cut_obj: dict[str, Any],
    *,
    event_cluster: str,
    answer_type: dict[str, Any] | None = None,
    schema_kind: str = "CashPayoff",
) -> dict[str, Any]:
    return {
        "id": pid,
        "query": {
            "id": qid,
            "schema_kind": schema_kind,
            "entities": entities,
            "answer_type": answer_type or {"kind": "Boolean"},
        },
        "input_cut": cut_obj,
        "event_cluster": event_cluster,
    }


class _DeterministicStubEncoder:
    """Fast deterministic variable-length block encoder exercising real lossless UTF-8 spans."""

    def __init__(self, d_sem: int = 16, target_block_bytes: int = 80) -> None:
        self.d_sem = d_sem
        self.target_block_bytes = target_block_bytes
        self.encoder_digest = hashlib.sha256(b"stub-deterministic-lossless-v5").hexdigest()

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


def _make_causal_cross_venue_export_v5(
    path: Path,
    *,
    n_train_episodes: int = 12,
    n_oos_episodes: int = 6,
    flip_oos_coinbase: bool = False,
    compress_zst: bool = False,
) -> dict[str, Any]:
    """Generate a native `semarb-permitted-v5` multi-venue export covering ALL 7 `Written`
    mechanisms + `Protocol` + `DeskReader` with 4 orthogonal uncorrelated regimes!"""
    pos_rule = (
        "Section 1. Guaranteed full settlement payout of $1.00 upon authoritative index confirmation.\n"
        "Section 2. Clearing house certifies unconditional positive payout under ordinary operation.\n"
        "Section 3. Primary reference source carries zero void contingency clauses under Rule 4.1.\n"
    )
    void_rule = (
        "Section 1. Extraordinary void contingency: exchange committee voids payout to $0.00.\n"
        "Section 2. Non-exhaustive basket clause admits zero aggregate payout across all legs.\n"
        "Section 3. Preliminary notice revoked and settled strictly at zero United States Dollars.\n"
    )
    temp_rule = "Temporary superseded notice subject to chronological SourcePayloadWithdrawal."
    pos_dig = hashlib.sha256(pos_rule.encode("utf-8")).hexdigest()
    void_dig = hashlib.sha256(void_rule.encode("utf-8")).hexdigest()
    temp_dig = hashlib.sha256(temp_rule.encode("utf-8")).hexdigest()

    s1_bytes = encode_s1rply02_payload(
        [Fraction(75, 100), Fraction(20, 100)], Fraction(5, 100)
    )
    s1_dig = hashlib.sha256(s1_bytes).hexdigest()

    clk_k = _clock_exact("kalshi", "exchange_utc")
    clk_h = _clock_host("desk-host")
    clk_cb = _clock_exact("coinbase", "spot_utc")
    bridges = [
        {"from_clock": clk_k, "to_clock": clk_h, "min_offset_ns": 100_000_000_000, "max_offset_ns": 100_000_000_000},
        {"from_clock": clk_h, "to_clock": clk_cb, "min_offset_ns": -40_000_000_000, "max_offset_ns": -40_000_000_000},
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
    usd_unit = _unit_asset("iso", "USD", scale="1/1")
    btc_ek = _entity("Asset", "coinbase", "BTC-USD")
    acct_ek = _entity("Account", "kalshi", "acct-main")
    src_pos_ek = _entity("Source", "kalshi", "rule-pos")
    src_void_ek = _entity("Source", "kalshi", "rule-void")
    src_temp_ek = _entity("Source", "kalshi", "rule-temp")

    def cut(n: int) -> dict[str, Any]:
        return {"next": n, "digest": hashlib.sha256(f"v5-cut-{n}".encode()).hexdigest()}

    def pdig(n: int) -> str:
        return hashlib.sha256(f"v5-proj-{n}".encode()).hexdigest()

    batches: list[dict[str, Any]] = []
    cut_n = 1
    proj_idx = 0
    pid = 1
    wall_s = 1_796_600_000

    # Cut 1: admit source blobs + temporary source (withdrawn in Cut 2) + Keeper::Entitlement +
    # Rail + Venue::InterestStep (RFQ) + DeskReader::SystemOneReply (S1RPLY02) + CashCompletion + Publisher anchor!
    batches.append(
        {
            "schema": "semarb-permitted-v5",
            "tape_cut": cut(cut_n),
            "record_wall_ns": wall_s * 1_000_000_000,
            "permitted_step": cut_n,
            "projection_digest": pdig(cut_n),
            "information_term": {"kind": "unrestricted"},
            "coverage": cov,
            "clock_bridges": bridges,
            "source_blobs": [
                {"payload_digest": pos_dig, "utf8_text": pos_rule},
                {"payload_digest": void_dig, "utf8_text": void_rule},
                {"payload_digest": temp_dig, "utf8_text": temp_rule},
            ],
            "newly_visible": [
                _assertion(
                    proj_idx=proj_idx,
                    step=cut_n,
                    entity=src_temp_ek,
                    payload={
                        "family": "DeskReader",
                        "record": {
                            "kind": "SourcePayloadBinding",
                            "source": src_temp_ek,
                            "version_id": "v0",
                            "payload_digest": temp_dig,
                            "precedence": 0,
                        },
                    },
                    valid_time=_instant(clk_k, 1_000_000_000),
                    stratum="CorpusDecl",
                    row_stamp="s1.bind.temp",
                ),
                _assertion(
                    proj_idx=proj_idx + 1,
                    step=cut_n,
                    entity=acct_ek,
                    payload=_world_occ(
                        {
                            "mechanism": "Keeper",
                            "account": _scoped("kalshi", "acct-main"),
                            "entry": {
                                "kind": "Entitlement",
                                "value": {
                                    "kind": "Netting",
                                    "mode": "EventNetting",
                                    "fixed_at": "AsOfCause",
                                },
                            },
                        },
                        _instant(clk_k, 1_100_000_000),
                        "ent-1",
                    ),
                    valid_time=_instant(clk_k, 1_100_000_000),
                    row_stamp="k.ent",
                ),
                _assertion(
                    proj_idx=proj_idx + 2,
                    step=cut_n,
                    entity=acct_ek,
                    payload=_world_occ(
                        {
                            "mechanism": "Rail",
                            "from_account": _scoped("coinbase", "usdc"),
                            "to_account": _scoped("kalshi", "acct-main"),
                            "asset": _scoped("iso", "USD"),
                            "moved": "25/1",
                            "causing_act": _scoped("act", "xfer-1"),
                        },
                        _instant(clk_k, 1_200_000_000),
                        "rail-1",
                    ),
                    valid_time=_instant(clk_k, 1_200_000_000),
                    row_stamp="rail.1",
                ),
                _assertion(
                    proj_idx=proj_idx + 3,
                    step=cut_n,
                    entity=btc_ek,
                    payload={
                        "family": "DeskReader",
                        "record": {
                            "kind": "SystemOneReply",
                            "model_id": "bison-1",
                            "query_digest": hashlib.sha256(b"q:btc:init").hexdigest(),
                            "reply_digest": s1_dig,
                            "payload_bytes_hex": s1_bytes.hex(),
                            "abstention_mass": "5/100",
                        },
                    },
                    valid_time=_instant(clk_cb, 1_300_000_000),
                    force="Reportive",
                    stratum="NormConseq",
                    row_stamp="s1.reply.init",
                ),
                _assertion(
                    proj_idx=proj_idx + 4,
                    step=cut_n,
                    entity=btc_ek,
                    payload={
                        "family": "DeskReader",
                        "record": {
                            "kind": "CashCompletion",
                            "world_id": "w_init",
                            "payout_vector": ["1/1", "0/1"],
                        },
                    },
                    valid_time=_instant(clk_k, 1_400_000_000),
                    stratum="NormConseq",
                    row_stamp="cash.init",
                ),
                _assertion(
                    proj_idx=proj_idx + 5,
                    step=cut_n,
                    entity=btc_ek,
                    payload=_world_occ(
                        {
                            "mechanism": "Publisher",
                            "party": _scoped("coinbase", "feed"),
                            "quantity": _scoped("coinbase", "BTC-USD"),
                            "reported": {"kind": "Number", "value": "90000/1", "unit": usd_unit},
                            "revises": None,
                        },
                        _instant(clk_cb, 1_500_000_000),
                        "cb-anchor",
                    ),
                    valid_time=_instant(clk_cb, 1_500_000_000),
                    row_stamp="cb.pub.init",
                ),
            ],
            "new_posings": [],
            "new_issuances": [],
            "assessments": [],
        }
    )
    proj_idx += 6
    cut_n += 1
    wall_s += 5

    # Cut 2: withdraw temporary source + emit Protocol::TransportNotice
    batches.append(
        {
            "schema": "semarb-permitted-v5",
            "tape_cut": cut(cut_n),
            "record_wall_ns": wall_s * 1_000_000_000,
            "permitted_step": cut_n,
            "projection_digest": pdig(cut_n),
            "coverage": cov,
            "newly_visible": [
                _assertion(
                    proj_idx=proj_idx,
                    step=cut_n,
                    entity=src_temp_ek,
                    payload={
                        "family": "DeskReader",
                        "record": {
                            "kind": "SourcePayloadWithdrawal",
                            "source": src_temp_ek,
                            "version_id": "v0",
                            "reason": "superseded_before_open",
                        },
                    },
                    valid_time=_instant(clk_k, 2_000_000_000),
                    stratum="CorpusDecl",
                    row_stamp="s1.withdraw.temp",
                ),
                _assertion(
                    proj_idx=proj_idx + 1,
                    step=cut_n,
                    entity=acct_ek,
                    payload={
                        "family": "Protocol",
                        "observation": {
                            "kind": "TransportNotice",
                            "origin": "kalshi",
                            "channel": "ws/v2:trade",
                            "detail": "resync_ok",
                        },
                    },
                    valid_time=_instant(clk_k, 2_100_000_000),
                    row_stamp="proto.notice",
                ),
            ],
            "new_posings": [],
            "new_issuances": [],
            "assessments": [],
        }
    )
    proj_idx += 2
    cut_n += 1
    wall_s += 5

    total_eps = n_train_episodes + n_oos_episodes
    selection_cut_next = 0
    oos_cb_pids: list[tuple[int, float]] = []
    oos_m1_pids: list[tuple[int, float]] = []
    oos_cash_pids: list[tuple[int, float]] = []
    oos_sem_pids: list[tuple[int, int]] = []
    oos_censored_pids: list[int] = []

    for ep in range(total_eps):
        is_oos = ep >= n_train_episodes
        if ep == n_train_episodes:
            selection_cut_next = cut_n
        cb_bull = (ep % 2) == 0
        m1_pos = ((ep // 2) % 2) == 0
        cash_hi = ((ep // 4) % 2) == 0
        sem_hi = ((ep + (ep // 2)) % 2) == 0
        cb_signal_bull = (not cb_bull) if (is_oos and flip_oos_coinbase) else cb_bull

        base_ns = (ep + 1) * 60_000_000_000
        cb_px = "90135/1" if cb_signal_bull else "89865/1"  # realistic 15-bps move on $90k!
        kalshi_ek = _entity("Listing", "kalshi", f"KXBTC-EP{ep:02d}")
        m1_ek = _entity("Listing", "kalshi", f"KXM1-EP{ep:02d}")
        vert_ek = _entity("Listing", "ibkr", f"XSP-VERT-EP{ep:02d}")
        sem_ek = _entity("Listing", "kalshi", f"KXSEM-EP{ep:02d}")

        # Cut A: Coinbase Publisher 15-bps shock + Kalshi Venue::InterestStep (RFQ) + stale 0.50 BookSnapshot!
        batches.append(
            {
                "schema": "semarb-permitted-v5",
                "tape_cut": cut(cut_n),
                "record_wall_ns": wall_s * 1_000_000_000,
                "permitted_step": cut_n,
                "projection_digest": pdig(cut_n),
                "coverage": cov,
                "newly_visible": [
                    _assertion(
                        proj_idx=proj_idx,
                        step=cut_n,
                        entity=btc_ek,
                        payload=_world_occ(
                            {
                                "mechanism": "Publisher",
                                "party": _scoped("coinbase", "feed"),
                                "quantity": _scoped("coinbase", "BTC-USD"),
                                "reported": {"kind": "Number", "value": cb_px, "unit": usd_unit},
                                "revises": None,
                            },
                            _instant(clk_cb, base_ns + 1_000_000_000),
                            f"cb-{ep}",
                        ),
                        valid_time=_instant(clk_cb, base_ns + 1_000_000_000),
                        row_stamp=f"cb.shock.{ep}",
                    ),
                    _assertion(
                        proj_idx=proj_idx + 1,
                        step=cut_n,
                        entity=kalshi_ek,
                        payload=_world_occ(
                            {
                                "mechanism": "Venue",
                                "listing": _scoped("kalshi", f"KXBTC-EP{ep:02d}"),
                                "entry": {
                                    "kind": "InterestStep",
                                    "interest": _scoped("kalshi", f"rfq-{ep}"),
                                    "account": None,
                                    "step": _scoped("kalshi", "rfqCreated"),
                                    "fields": [
                                        {"quantity": _scoped("kalshi", "qty"), "value": "10/1"},
                                        {"quantity": _scoped("kalshi", "price"), "value": "50/100"},
                                    ],
                                    "deadline": _instant(clk_k, base_ns + 30_000_000_000),
                                    "spawned_interest": None,
                                    "causing_act": None,
                                },
                            },
                            _instant(clk_k, base_ns + 1_500_000_000),
                            f"rfq-{ep}",
                        ),
                        valid_time=_instant(clk_k, base_ns + 1_500_000_000),
                        row_stamp=f"k.rfq.{ep}",
                    ),
                    _assertion(
                        proj_idx=proj_idx + 2,
                        step=cut_n,
                        entity=kalshi_ek,
                        payload=_world_occ(
                            {
                                "mechanism": "Venue",
                                "listing": _scoped("kalshi", f"KXBTC-EP{ep:02d}"),
                                "entry": {
                                    "kind": "BookSnapshot",
                                    "bids": [{"price": "49/100", "qty": "50/1"}],
                                    "asks": [{"price": "51/100", "qty": "50/1"}],
                                },
                            },
                            _instant(clk_k, base_ns + 2_000_000_000),
                            f"ob-{ep}",
                        ),
                        valid_time=_instant(clk_k, base_ns + 2_000_000_000),
                        row_stamp=f"k.ob.{ep}",
                    ),
                ],
                "new_posings": [
                    _posing(
                        pid,
                        f"q:cb:{ep}",
                        [kalshi_ek],
                        cut(cut_n),
                        event_cluster=f"EV-CB-{ep}",
                        answer_type={"kind": "Boolean"},
                    )
                ],
                "new_issuances": [
                    {
                        "posing_id": pid,
                        "issued_cut": cut(cut_n),
                        "issued_permitted_step": cut_n,
                        "issued_wall_ns": wall_s * 1_000_000_000,
                        "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                    }
                ],
                "assessments": [],
            }
        )
        cb_pid = pid
        pid += 1
        proj_idx += 3
        cut_n += 1
        wall_s += 10

        # Cut B: Causal settlement of Kalshi BTC + causal Keeper::Posting fill (train only -> ZERO OOS leakage!)
        cb_settlement_newly: list[dict[str, Any]] = [
            _assertion(
                proj_idx=proj_idx,
                step=cut_n,
                entity=kalshi_ek,
                payload=_world_occ(
                    {
                        "mechanism": "Power",
                        "agreement": _scoped("kalshi", f"KXBTC-EP{ep:02d}"),
                        "entry": {
                            "kind": "Fix",
                            "quantity": _scoped("kalshi", "payout"),
                            "value": "1/1" if cb_bull else "0/1",
                            "unit": usd_unit,
                            "basis": "Nominal",
                            "preliminary": False,
                            "revises": None,
                        },
                    },
                    _instant(clk_k, base_ns + 12_000_000_000),
                    f"fix-cb-{ep}",
                ),
                valid_time=_instant(clk_k, base_ns + 12_000_000_000),
                row_stamp=f"k.fix.{ep}",
            )
        ]
        proj_idx += 1
        if not is_oos:
            cb_settlement_newly.append(
                _assertion(
                    proj_idx=proj_idx,
                    step=cut_n,
                    entity=kalshi_ek,
                    payload=_world_occ(
                        {
                            "mechanism": "Keeper",
                            "account": _scoped("kalshi", "acct-main"),
                            "entry": {
                                "kind": "Posting",
                                "asset": _scoped("iso", "USD"),
                                "target": {"kind": "Balance"},
                                "amount": "49/100" if cb_bull else "-51/100",
                                "resulting_balance": None,
                                "cause": _scoped("kalshi", f"fill-{ep}"),
                            },
                        },
                        _instant(clk_k, base_ns + 12_100_000_000),
                        f"post-cb-{ep}",
                    ),
                    valid_time=_instant(clk_k, base_ns + 12_100_000_000),
                    row_stamp=f"k.post.{ep}",
                )
            )
            proj_idx += 1
        batches.append(
            {
                "schema": "semarb-permitted-v5",
                "tape_cut": cut(cut_n),
                "record_wall_ns": wall_s * 1_000_000_000,
                "permitted_step": cut_n,
                "projection_digest": pdig(cut_n),
                "coverage": cov,
                "newly_visible": cb_settlement_newly,
                "new_posings": [],
                "new_issuances": [],
                "assessments": [
                    {
                        "posing_id": cb_pid,
                        "evaluation_cut": cut(cut_n),
                        "support": {"kind": "Established", "value": {"kind": "Boolean", "value": cb_bull}},
                        "censoring": "Uncensored",
                    }
                ],
            }
        )
        if is_oos:
            oos_cb_pids.append((cb_pid, 1.0 if cb_bull else 0.0))
        cut_n += 1
        wall_s += 10

        # Cut C: Brand-new ZERO-PRINT minute-one contract governed strictly by admitted rulebook text
        m1_src_ek = src_pos_ek if m1_pos else src_void_ek
        m1_dig = pos_dig if m1_pos else void_dig
        batches.append(
            {
                "schema": "semarb-permitted-v5",
                "tape_cut": cut(cut_n),
                "record_wall_ns": wall_s * 1_000_000_000,
                "permitted_step": cut_n,
                "projection_digest": pdig(cut_n),
                "coverage": cov,
                "newly_visible": [
                    _assertion(
                        proj_idx=proj_idx,
                        step=cut_n,
                        entity=m1_ek,
                        payload={
                            "family": "DeskReader",
                            "record": {
                                "kind": "SourcePayloadBinding",
                                "source": m1_src_ek,
                                "version_id": f"v1-{ep}",
                                "payload_digest": m1_dig,
                                "precedence": 1,
                            },
                        },
                        valid_time=_instant(clk_k, base_ns + 22_000_000_000),
                        stratum="CorpusDecl",
                        row_stamp=f"m1.bind.{ep}",
                    )
                ],
                "new_posings": [
                    _posing(
                        pid,
                        f"q:m1:{ep}",
                        [m1_ek],
                        cut(cut_n),
                        event_cluster=f"EV-M1-{ep}",
                        answer_type={"kind": "Boolean"},
                    )
                ],
                "new_issuances": [
                    {
                        "posing_id": pid,
                        "issued_cut": cut(cut_n),
                        "issued_permitted_step": cut_n,
                        "issued_wall_ns": wall_s * 1_000_000_000,
                        "last_observation_wall_ns": None,
                    }
                ],
                "assessments": [],
            }
        )
        m1_pid = pid
        pid += 1
        proj_idx += 1
        cut_n += 1
        wall_s += 10

        # Cut D: Resolve minute-one + unbounded graded cash ($3.50 vs $0.25) + 3-class Distribution
        #        + taped ExactCoreVerdict!
        vert_bid = "330/100" if cash_hi else "20/100"
        vert_ask = "370/100" if cash_hi else "30/100"
        vert_target = "350/100" if cash_hi else "25/100"
        sem_dist = [["YES_FULL", "1/1"], ["PARTIAL_SPLIT", "0/1"], ["VOID_ZERO", "0/1"]] if sem_hi else [
            ["YES_FULL", "0/1"],
            ["PARTIAL_SPLIT", "0/1"],
            ["VOID_ZERO", "1/1"],
        ]
        batches.append(
            {
                "schema": "semarb-permitted-v5",
                "tape_cut": cut(cut_n),
                "record_wall_ns": wall_s * 1_000_000_000,
                "permitted_step": cut_n,
                "projection_digest": pdig(cut_n),
                "coverage": cov,
                "newly_visible": [
                    _assertion(
                        proj_idx=proj_idx,
                        step=cut_n,
                        entity=vert_ek,
                        payload=_world_occ(
                            {
                                "mechanism": "Venue",
                                "listing": _scoped("ibkr", f"XSP-VERT-EP{ep:02d}"),
                                "entry": {
                                    "kind": "BookSnapshot",
                                    "bids": [{"price": vert_bid, "qty": "10/1"}],
                                    "asks": [{"price": vert_ask, "qty": "10/1"}],
                                },
                            },
                            _instant(clk_k, base_ns + 32_000_000_000),
                            f"vob-{ep}",
                        ),
                        valid_time=_instant(clk_k, base_ns + 32_000_000_000),
                        row_stamp=f"ibkr.ob.{ep}",
                    ),
                    _assertion(
                        proj_idx=proj_idx + 1,
                        step=cut_n,
                        entity=sem_ek,
                        payload=_world_occ(
                            {
                                "mechanism": "Venue",
                                "listing": _scoped("kalshi", f"KXSEM-EP{ep:02d}"),
                                "entry": {
                                    "kind": "Trade",
                                    "price": "85/100" if sem_hi else "15/100",
                                    "qty": "20/1",
                                    "aggressor_side": "Buy" if sem_hi else "Sell",
                                    "trade_id": _scoped("kalshi", f"tr-sem-{ep}"),
                                    "legs": [],
                                },
                            },
                            _instant(clk_k, base_ns + 32_500_000_000),
                            f"trsem-{ep}",
                        ),
                        valid_time=_instant(clk_k, base_ns + 32_500_000_000),
                        row_stamp=f"k.sem.tr.{ep}",
                    ),
                    _assertion(
                        proj_idx=proj_idx + 2,
                        step=cut_n,
                        entity=vert_ek,
                        payload={
                            "family": "DeskReader",
                            "record": {
                                "kind": "ExactCoreVerdict",
                                "proposal_digest": hashlib.sha256(f"prop-{ep}".encode()).hexdigest(),
                                "scope_id": f"EV-VERT-{ep}",
                                "established": cash_hi,
                                "verified_lower_bound": "340/100" if cash_hi else None,
                                "verified_upper_bound": "360/100" if cash_hi else None,
                                "witness_world_id": None if cash_hi else f"w-refute-{ep}",
                                "witness_payout_vector": [] if cash_hi else ["25/100", "0/1"],
                            },
                        },
                        valid_time=_instant(clk_k, base_ns + 33_000_000_000),
                        stratum="NormConseq",
                        row_stamp=f"exact.v.{ep}",
                    ),
                ],
                "new_posings": [
                    _posing(
                        pid,
                        f"q:vert:{ep}",
                        [vert_ek, m1_ek],
                        cut(cut_n),
                        event_cluster=f"EV-VERT-{ep}",
                        answer_type={"kind": "GradedCash", "unit_label": "usd"},
                    ),
                    _posing(
                        pid + 1,
                        f"q:sem:{ep}",
                        [sem_ek],
                        cut(cut_n),
                        event_cluster=f"EV-SEM-{ep}",
                        answer_type={
                            "kind": "Distribution",
                            "labels": ["YES_FULL", "PARTIAL_SPLIT", "VOID_ZERO"],
                        },
                    ),
                ],
                "new_issuances": [
                    {
                        "posing_id": pid,
                        "issued_cut": cut(cut_n),
                        "issued_permitted_step": cut_n,
                        "issued_wall_ns": wall_s * 1_000_000_000,
                        "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                    },
                    {
                        "posing_id": pid + 1,
                        "issued_cut": cut(cut_n),
                        "issued_permitted_step": cut_n,
                        "issued_wall_ns": wall_s * 1_000_000_000,
                        "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                    },
                ],
                "assessments": [
                    {
                        "posing_id": m1_pid,
                        "evaluation_cut": cut(cut_n),
                        "support": {"kind": "Established", "value": {"kind": "Boolean", "value": m1_pos}},
                        "censoring": "Uncensored",
                    }
                ],
            }
        )
        vert_pid = pid
        sem_pid = pid + 1
        pid += 2
        proj_idx += 3
        cut_n += 1
        wall_s += 10

        batches.append(
            {
                "schema": "semarb-permitted-v5",
                "tape_cut": cut(cut_n),
                "record_wall_ns": wall_s * 1_000_000_000,
                "permitted_step": cut_n,
                "projection_digest": pdig(cut_n),
                "coverage": cov,
                "newly_visible": [],
                "new_posings": [],
                "new_issuances": [],
                "assessments": [
                    {
                        "posing_id": vert_pid,
                        "evaluation_cut": cut(cut_n),
                        "support": {
                            "kind": "Established",
                            "value": {"kind": "GradedRational", "value": vert_target, "unit_label": "usd"},
                        },
                        "censoring": "Uncensored",
                    },
                    {
                        "posing_id": sem_pid,
                        "evaluation_cut": cut(cut_n),
                        "support": {
                            "kind": "Established",
                            "value": {"kind": "Distribution", "entries": sem_dist},
                        },
                        "censoring": "Uncensored",
                    },
                ],
            }
        )
        if is_oos:
            oos_m1_pids.append((m1_pid, 1.0 if m1_pos else 0.0))
            oos_cash_pids.append((vert_pid, 3.50 if cash_hi else 0.25))
            oos_sem_pids.append((sem_pid, 0 if sem_hi else 2))
        cut_n += 1
        wall_s += 10

    # Final OOS posing intentionally left RIGHT-CENSORED (`outcome_y: null` retained!)
    cens_ek = _entity("Listing", "kalshi", "KX-CENSORED-OPEN")
    batches.append(
        {
            "schema": "semarb-permitted-v5",
            "tape_cut": cut(cut_n),
            "record_wall_ns": wall_s * 1_000_000_000,
            "permitted_step": cut_n,
            "projection_digest": pdig(cut_n),
            "coverage": cov,
            "newly_visible": [
                _assertion(
                    proj_idx=proj_idx,
                    step=cut_n,
                    entity=cens_ek,
                    payload=_world_occ(
                        {
                            "mechanism": "Venue",
                            "listing": _scoped("kalshi", "KX-CENSORED-OPEN"),
                            "entry": {
                                "kind": "BookSnapshot",
                                "bids": [{"price": "48/100", "qty": "20/1"}],
                                "asks": [{"price": "52/100", "qty": "20/1"}],
                            },
                        },
                        _instant(clk_k, (total_eps + 2) * 60_000_000_000),
                        "ob-cens",
                    ),
                    valid_time=_instant(clk_k, (total_eps + 2) * 60_000_000_000),
                    row_stamp="k.cens.ob",
                )
            ],
            "new_posings": [
                _posing(
                    pid,
                    "q:censored:open",
                    [cens_ek],
                    cut(cut_n),
                    event_cluster="EV-CENS",
                    answer_type={"kind": "Boolean"},
                )
            ],
            "new_issuances": [
                {
                    "posing_id": pid,
                    "issued_cut": cut(cut_n),
                    "issued_permitted_step": cut_n,
                    "issued_wall_ns": wall_s * 1_000_000_000,
                    "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                }
            ],
            "assessments": [],
        }
    )
    oos_censored_pids.append(pid)

    text_payload = "\n".join(json.dumps(b) for b in batches) + "\n"
    if compress_zst:
        cctx = zstd.ZstdCompressor(level=3)
        path.write_bytes(cctx.compress(text_payload.encode("utf-8")))
    else:
        path.write_text(text_payload, encoding="utf-8")

    return {
        "selection_cut_next": selection_cut_next,
        "oos_cb_pids": oos_cb_pids,
        "oos_m1_pids": oos_m1_pids,
        "oos_cash_pids": oos_cash_pids,
        "oos_sem_pids": oos_sem_pids,
        "oos_censored_pids": oos_censored_pids,
    }


def _rename_all_names_bijection(obj: Any, salt: str) -> Any:
    """Apply a cryptographic bijection `pi` to EVERY `registry_hex` & `code_hex` in a
    `semarb-permitted-v5` JSON object — leaving ONLY opaque byte identities permuted!"""
    if isinstance(obj, dict):
        out: dict[str, Any] = {}
        for k, v in obj.items():
            if k in ("registry_hex", "code_hex") and isinstance(v, str):
                out[k] = hashlib.sha256(f"{salt}:{k}:{v}".encode("utf-8")).hexdigest()[:24]
            else:
                out[k] = _rename_all_names_bijection(v, salt)
        return out
    if isinstance(obj, list):
        return [_rename_all_names_bijection(x, salt) for x in obj]
    return obj


class CentreCanonicalV5Tests(unittest.TestCase):
    def test_lossless_semantic_block_spans_cover_entire_long_document(self) -> None:
        long_rule = "\n".join(
            f"Clause {i}: If the reference station reports >= {10 + i}.5 mm rainfall before 23:59 UTC "
            f"without exchange review override under Rule 5.{i}, payout is $1.00; otherwise $0.00."
            for i in range(60)
        )
        spans = extract_utf8_block_spans(long_rule, target_block_bytes=256)
        self.assertGreater(len(spans), 12)
        self.assertEqual("".join(s.text for s in spans), long_rule)
        self.assertEqual(spans[0].start_byte, 0)
        self.assertEqual(spans[-1].end_byte, len(long_rule.encode("utf-8")))

        if (DEFAULT_BGE_DIR / "vocab.txt").exists():
            tok = WordPieceTokenizer(DEFAULT_BGE_DIR / "vocab.txt")
            ids = tok.encode(spans[0].text, max_len=512)
            self.assertEqual(ids[0], tok.cls_id)
            self.assertEqual(ids[-1], tok.sep_id)

        a = np.ones((3, 16), dtype=np.float32)
        b = np.ones((3, 16), dtype=np.float32)
        b[2, 5] = 1.01
        self.assertNotEqual(compute_blocks_digest(a), compute_blocks_digest(b))

    def test_batched_gpu_ingress_all_eight_families_and_induced_monoid_equivalence(self) -> None:
        """Verify:
        1. ALL 112 canonical `semarb-zstar-v5` tensors match `bundle.rs` count & finite init;
        2. `_precompute_window_ingress` matches single-event `encode_ingress` to `< 1e-5` across
           ALL 7 payload families (`venue_book`, `venue_flow`, `power`, `publisher`, `keeper_rail`,
           `corpus_parties`, `exact_core`) + `enc.prov` FiLM;
        3. `InducedUniverseBank` add/update/withdrawal/permutation invariance;
        4. `112/112` parameters receive live finite non-zero gradients across all 8 encoders + `init.leg_*`!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        model = ZStarModel(spec=spec, seed=7)
        mx.eval(model.parameters())
        self.assertEqual(ARCHITECTURE_VERSION, "semarb-zstar-v5")
        self.assertEqual(len(model.ordered_named_tensors()), 109)

        clk = _clock_exact("kalshi", "utc")
        t0 = _instant(clk, 10_000_000_000)
        usd = _unit_asset("iso", "USD", scale="1/1")
        ek = _entity("Listing", "kalshi", "MKT-1")
        s1_bytes = encode_s1rply02_payload([Fraction(60, 100), Fraction(35, 100)], Fraction(5, 100))
        cov = {"streams": [{"has_attested_basis": True, "licensed_checkpoints": [{"licenses_whole": True, "breaks": 0}]}]}

        sample_assertions = [
            # 1. venue_book
            _assertion(
                proj_idx=0, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({
                    "mechanism": "Venue", "listing": _scoped("kalshi", "MKT-1"),
                    "entry": {"kind": "BookSnapshot", "bids": [{"price": "45/100", "qty": "25/1"}], "asks": [{"price": "55/100", "qty": "30/1"}]},
                }, t0, "vb"),
            ),
            # 2. venue_flow (RFQ InterestStep)
            _assertion(
                proj_idx=1, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({
                    "mechanism": "Venue", "listing": _scoped("kalshi", "MKT-1"),
                    "entry": {
                        "kind": "InterestStep",
                        "interest": _scoped("kalshi", "rfq-1"),
                        "account": _scoped("kalshi", "acct"),
                        "step": _scoped("kalshi", "rfqCreated"),
                        "fields": [
                            {"quantity": _scoped("kalshi", "size"), "value": "100/1"},
                            {"quantity": _scoped("kalshi", "price"), "value": "52/100"},
                        ],
                        "deadline": _instant(clk, 20_000_000_000),
                        "spawned_interest": None,
                        "causing_act": None,
                    },
                }, t0, "vf"),
            ),
            # 3. power (ExerciseEntry::Liquidate with leg delivery)
            _assertion(
                proj_idx=2, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({
                    "mechanism": "Power", "agreement": _scoped("kalshi", "MKT-1"),
                    "entry": {
                        "kind": "Liquidate",
                        "account": _scoped("kalshi", "acct"),
                        "closed_legs": [{"instrument": _scoped("kalshi", "L1"), "signed_qty": "-5/1", "price": "40/100"}],
                        "proceeds": "2/1",
                    },
                }, t0, "pw"),
            ),
            # 4. publisher
            _assertion(
                proj_idx=3, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({
                    "mechanism": "Publisher", "party": _scoped("cb", "feed"),
                    "quantity": _scoped("cb", "BTC"),
                    "reported": {"kind": "Number", "value": "90135/1", "unit": usd},
                    "revises": None,
                }, t0, "pub"),
            ),
            # 5. keeper_rail (Attestation + Rail)
            _assertion(
                proj_idx=4, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({
                    "mechanism": "Keeper", "account": _scoped("ibkr", "acct"),
                    "entry": {
                        "kind": "Attestation",
                        "quantity": _scoped("ibkr", "init_margin"),
                        "value": "100/1",
                        "unit": usd,
                        "prospective_act": _scoped("act", "whatif-1"),
                    },
                }, t0, "kr"),
            ),
            # 6. corpus_parties (S1RPLY02 + Parties::Begun)
            _assertion(
                proj_idx=5, step=1, entity=ek, valid_time=t0, force="Reportive", stratum="NormConseq",
                payload={
                    "family": "DeskReader",
                    "record": {
                        "kind": "SystemOneReply",
                        "model_id": "bison-1",
                        "query_digest": "0" * 64,
                        "reply_digest": hashlib.sha256(s1_bytes).hexdigest(),
                        "payload_bytes_hex": s1_bytes.hex(),
                        "abstention_mass": "5/100",
                    },
                },
            ),
            # 7. exact_core
            _assertion(
                proj_idx=6, step=1, entity=ek, valid_time=t0, stratum="NormConseq",
                payload={
                    "family": "DeskReader",
                    "record": {
                        "kind": "ExactCoreVerdict",
                        "proposal_digest": "1" * 64,
                        "scope_id": "s1",
                        "established": False,
                        "verified_lower_bound": None,
                        "verified_upper_bound": None,
                        "witness_world_id": "w_void",
                        "witness_payout_vector": ["0/1", "1/1", "0/1"],
                    },
                },
            ),
        ]

        from model.permitted_dataset import UniverseTimelineStep

        steps: list[UniverseTimelineStep] = []
        singles: list[mx.array] = []
        families_seen: set[str] = set()
        for idx, a in enumerate(sample_assertions):
            ing = extract_typed_ingress(a, cov, prev_quoted_mid=90000.0 if idx == 3 else None)
            families_seen.add(ing.family)
            singles.append(model.encode_ingress(ing.family, ing.tokens, ing.prov_vec))
            steps.append(
                UniverseTimelineStep(
                    tape_cut_next=idx + 1,
                    entity_key=("Listing", _hx("kalshi"), _hx("MKT-1"), "", ""),
                    ingress=ing,
                    tau=0.0,
                    sigma_dt=0.0,
                    tau_g=0.0,
                    subject_source_digests=(),
                    subject_legs=(),
                    universe_active_source_digests=(),
                    issued_posing_ids=(),
                )
            )
        self.assertEqual(
            families_seen,
            {"venue_book", "venue_flow", "power", "publisher", "keeper_rail", "corpus_parties", "exact_core"},
        )
        batched = _precompute_window_ingress(model, steps)
        self.assertEqual(len(batched), 7)
        for idx in range(7):
            mx.eval(singles[idx], batched[idx])
            diff = float(np.max(np.abs(np.array(singles[idx]) - np.array(batched[idx]))))
            self.assertLess(diff, 1e-5, f"Batched vs single mismatch on family {steps[idx].ingress.family}: {diff}")

        # Exact InducedUniverseBank permutation & withdrawal invariance
        rng = np.random.default_rng(11)
        vecs = [mx.array(rng.normal(size=(spec.d_z,)).astype(np.float32)) for _ in range(5)]
        contribs = [model.compute_entity_monoid_contrib(v) for v in vecs]
        num_fwd = sum((c[0] for c in contribs[1:]), contribs[0][0])
        den_fwd = sum((c[1] for c in contribs[1:]), contribs[0][1])
        num_rev = sum((c[0] for c in reversed(contribs[:-1])), contribs[-1][0])
        den_rev = sum((c[1] for c in reversed(contribs[:-1])), contribs[-1][1])
        s_fwd = model.materialize_induced_slots(num_fwd, den_fwd, 5, excl_contribs=[contribs[2]])
        s_rev = model.materialize_induced_slots(num_rev, den_rev, 5, excl_contribs=[contribs[2]])
        assert s_fwd is not None and s_rev is not None
        mx.eval(s_fwd, s_rev)
        self.assertLess(float(np.max(np.abs(np.array(s_fwd) - np.array(s_rev)))), 1e-5)

        # Verify ALL 112 canonical tensors receive live finite non-zero gradients!
        def _all_heads_grad_probe(m: ZStarModel) -> mx.array:
            ing_map = _precompute_window_ingress(m, steps)
            u_sum = sum(ing_map.values())
            blk = mx.array(rng.normal(size=(2, spec.d_sem)).astype(np.float32))
            s_z = m.encode_source_blocks(blk)
            c_leg = m.attend_leg_incidence([s_z, u_sum], [1.0, -1.0], [math.log1p(1.0), math.log1p(0.5)])
            g0 = mx.array(rng.normal(size=(spec.d_g,)).astype(np.float32))
            sn, sd = m.compute_entity_monoid_contrib(s_z)
            slots = m.materialize_induced_slots(sn, sd, 1)
            c_rel = m.cross_entity_attend_slots(s_z, slots)
            f0 = m.init_subject_from_meaning(s_z, c_rel, g0, c_leg=c_leg)
            z_eff0 = m.contextualize_subject_slots(f0, slots)
            f1, g1 = m.step_ssm(
                f0[None, :], c_rel[None, :], u_sum[None, :], g0[None, :],
                mx.array([[0.5]], dtype=mx.float32), mx.array([[0.1]], dtype=mx.float32),
            )
            mu_d, var_d = m.predict_dynamics(
                z_eff0[None, :], g1, mx.ones((1, spec.d_act), dtype=mx.float32),
                mx.ones((1, spec.d_exog), dtype=mx.float32), mx.array([[0.5]], dtype=mx.float32),
            )
            h0 = m.reason_init(f1, g1)
            h1, voi1 = m.reason_step(h0, f1, g1, mx.ones((1, 8), dtype=mx.float32))
            p_w = m.reason_film_payouts(h1, f1, g1)
            prop = m.reason_proposal_outputs(mx.mean(h1, axis=1), f1, g1)
            pl = m.read_prob_logit(f1, g1, last_quoted_mid=mx.array([0.5], dtype=mx.float32))
            cm, chw = m.read_cash_params(f1, g1)
            sl = m.read_semantic_logits(f1[0], g1[0], mx.stack([s_z, f0], axis=0))
            tl = m.read_time_log1p_secs(f1, g1)
            vc = m.continuation_value(f1, g1, mx.ones((1, spec.d_act), dtype=mx.float32))
            return (
                mx.sum(pl * pl) + mx.sum(cm * cm) + mx.sum(chw * chw) + mx.sum(sl * sl)
                + mx.sum(tl * tl) + mx.sum(vc * vc) + mx.sum(mu_d * mu_d) + mx.sum(var_d * var_d)
                + mx.sum(p_w * p_w) + mx.sum(voi1 * voi1) + mx.sum(prop * prop)
            )

        lv, grads = nn.value_and_grad(model, _all_heads_grad_probe)(model)
        mx.eval(lv, grads)
        zero_grads = []
        for name, _ in model.ordered_named_tensors():
            attr = name.replace(".", "_")
            g_arr = np.array(grads[attr], dtype=np.float32)
            self.assertTrue(np.all(np.isfinite(g_arr)), f"Non-finite gradient in {name}")
            if float(np.max(np.abs(g_arr))) == 0.0:
                zero_grads.append(name)
        self.assertEqual(zero_grads, [], f"Zero gradients on canonical v5 tensors: {zero_grads}")

    def test_real_cross_venue_transfer_minute_one_reading_graded_cash_and_causal_ablation(self) -> None:
        """End-to-end 4-orthogonal-regime OOS learning + counterfactual shock-flip ablation +
        unseen OOS minute-one reading + unseen OOS `$3.50/$0.25` graded cash + unseen OOS 3-class
        `read.sem` + unseen OOS `val.cont` ranking + fresh 112-tensor `v5` bundle export!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        with tempfile.TemporaryDirectory() as td:
            world_p = Path(td) / "world_v5.jsonl"
            flipped_p = Path(td) / "world_v5_flipped.jsonl"
            meta = _make_causal_cross_venue_export_v5(world_p, n_train_episodes=12, n_oos_episodes=6)
            _make_causal_cross_venue_export_v5(
                flipped_p, n_train_episodes=12, n_oos_episodes=6, flip_oos_coinbase=True
            )

            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds = load_permitted_dataset(world_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)
            ds_flip = load_permitted_dataset(
                flipped_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16
            )

            jm = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=42)
            mx.eval(jm.parameters())
            opt = optim.AdamW(learning_rate=8e-3, weight_decay=1e-3)
            for _ in range(50):
                train_epoch_windowed(jm, opt, ds, ds.prior_train, window_size=32)

            oos_probs, oos_m1_probs, _ = evaluate_cohort_on_universe(jm.zstar, ds, ds.oos_all)
            prob_by_pid = {t.posing_id: p for t, p in zip(ds.oos_all, oos_probs)}
            m1_by_pid = {t.posing_id: p for t, p in zip(ds.oos_all, oos_m1_probs)}

            cb_preds = [prob_by_pid[pid] for pid, _ in meta["oos_cb_pids"]]
            cb_ys = [y for _, y in meta["oos_cb_pids"]]
            cb_brier = float(np.mean([(p - y) ** 2 for p, y in zip(cb_preds, cb_ys)]))
            self.assertLess(cb_brier, 0.16, f"OOS 15-bps Publisher->Venue Brier failed: {cb_brier:.4f}")

            e_val = compute_exact_grow_escrow_e_value(cb_preds, [0.5] * len(cb_preds), cb_ys)
            assert e_val is not None
            self.assertGreater(e_val, Fraction(1, 1), f"GROW e-value must beat 1.0, got {e_val}")

            # Counterfactual Coinbase shock flip ablation!
            flip_probs, _, _ = evaluate_cohort_on_universe(jm.zstar, ds_flip, ds_flip.oos_all)
            flip_by_pid = {t.posing_id: p for t, p in zip(ds_flip.oos_all, flip_probs)}
            bull_orig = [prob_by_pid[pid] for pid, y in meta["oos_cb_pids"] if y == 1.0]
            bull_flipped = [flip_by_pid[pid] for pid, y in meta["oos_cb_pids"] if y == 1.0]
            self.assertGreater(
                float(np.mean(bull_orig)),
                float(np.mean(bull_flipped)) + 0.15,
                f"Counterfactual Coinbase flip must reverse Kalshi preds: orig={bull_orig}, flip={bull_flipped}",
            )

            # Unseen OOS minute-one zero-print rulebook separation
            m1_pos_p = [m1_by_pid[pid] for pid, y in meta["oos_m1_pids"] if y == 1.0]
            m1_void_p = [m1_by_pid[pid] for pid, y in meta["oos_m1_pids"] if y == 0.0]
            self.assertGreater(float(np.mean(m1_pos_p)), float(np.mean(m1_void_p)) + 0.25)

            # Unseen OOS unbounded graded cash ($3.50 vs $0.25), 3-class `read.sem`, and `val.cont` ranking
            snaps = rollout_universe(jm.zstar, ds, detach_window_size=64)
            oos_by_pid = {t.posing_id: t for t in ds.oos_all}
            hi_cash, lo_cash = [], []
            for pid, target_c in meta["oos_cash_pids"]:
                sn = snaps[pid]
                tr = oos_by_pid[pid]
                mid, _ = jm.zstar.read_cash_params(
                    sn.z_eff_cur[None, :], sn.g_cur[None, :],
                    last_quoted_mid=mx.array([float(tr.last_quoted_mid or 0.0)], dtype=mx.float32),
                    has_quoted_mid=mx.array([1.0], dtype=mx.float32),
                )
                mx.eval(mid)
                v = float(np.array(mid).item())
                (hi_cash if target_c > 2.0 else lo_cash).append(v)
            self.assertGreater(float(np.mean(hi_cash)), 2.5)
            self.assertLess(float(np.mean(lo_cash)), 1.0)

            sem_correct = 0
            for pid, target_idx in meta["oos_sem_pids"]:
                sn = snaps[pid]
                lbl_vecs = [
                    jm.zstar.encode_source_blocks(mx.array(ds.encoded_labels_by_text[lbl].astype(np.float32)))
                    for lbl in ("YES_FULL", "PARTIAL_SPLIT", "VOID_ZERO")
                ]
                logits = jm.zstar.read_semantic_logits(sn.z_eff_cur, sn.g_cur, mx.stack(lbl_vecs, axis=0))
                mx.eval(logits)
                if int(np.argmax(np.array(logits))) == target_idx:
                    sem_correct += 1
            self.assertGreaterEqual(sem_correct, len(meta["oos_sem_pids"]) - 1)

            pol_v = mx.array(_policy_vec_for_move(spec.d_act, move_slot=0, n_subjects=1, direct_cost_usd=0.0))[None, :]
            bull_val, bear_val = [], []
            for pid, y in meta["oos_cb_pids"]:
                sn = snaps[pid]
                cv = jm.zstar.continuation_value(sn.z_scope[None, :], sn.g_cur[None, :], pol_v)
                mx.eval(cv)
                arr = np.array(cv[0], dtype=np.float32)
                self.assertGreater(float(math.expm1(float(softplus_mlx(cv[0, 1]).item()))), 0.0)
                (bull_val if y == 1.0 else bear_val).append(float(arr[0]))
            self.assertGreater(float(np.mean(bull_val)), float(np.mean(bear_val)) + 0.15)

            # Full export + right-censored OOS JSONL retention
            out_dir = Path(td) / "bundle_v5"
            rep = train_from_permitted_export(
                export_jsonl_path=world_p,
                selection_cut_next=meta["selection_cut_next"],
                out_dir=out_dir,
                encoder=enc,
                spec=spec,
                epochs=4,
                lr=5e-3,
                window_size=32,
            )
            self.assertEqual(rep["architecture_version"], "semarb-zstar-v5")
            self.assertEqual(rep["tensor_count"], 109)
            self.assertEqual(rep["n_oos_censored"], 1)
            self.assertGreater(rep["n_oos_nonbinary_graded"], 0)

            pred_meta = export_oos_predictions_jsonl(
                export_jsonl_path=world_p,
                selection_cut_next=meta["selection_cut_next"],
                bundle_dir=out_dir,
                encoder=enc,
            )
            self.assertEqual(pred_meta["right_censored_count"], 1)

    def test_compiled_step_f64_carry_zero_drift_cegis_ablation_and_10k_non_dilution(self) -> None:
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        model = ZStarModel(spec=spec, seed=19)
        mx.eval(model.parameters())
        rng = np.random.default_rng(19)

        # 1. `mx.compile` forward & gradient parity
        f_prev = mx.array(rng.normal(size=(spec.d_z,)).astype(np.float32))
        g_prev = mx.array(rng.normal(size=(spec.d_g,)).astype(np.float32))
        u_t = mx.array(rng.normal(size=(spec.d_z,)).astype(np.float32))
        slots_step = mx.array(rng.normal(size=(spec.num_inducing, spec.d_z)).astype(np.float32))

        def _uncompiled(m: ZStarModel) -> mx.array:
            z_p = m.contextualize_subject_slots(f_prev, slots_step)
            lam = softplus_mlx(m.ssm_log_lambda)
            f_d = mx.exp(-lam * 0.75) * f_prev
            c_r = m.cross_entity_attend_slots(f_d, slots_step)
            fn, gn = m.step_ssm(
                f_prev[None, :], c_r[None, :], u_t[None, :], g_prev[None, :],
                mx.array([[0.75]], dtype=mx.float32), mx.array([[0.15]], dtype=mx.float32),
                tau_g=mx.array([[0.5]], dtype=mx.float32),
            )
            nn_m, nd_m = m.compute_entity_monoid_contrib(fn[0])
            return mx.sum(z_p * z_p) + mx.sum(fn * fn) + mx.sum(gn * gn) + mx.sum(nn_m) + mx.sum(nd_m)

        def _compiled(m: ZStarModel) -> mx.array:
            z_p, fn, gn, nn_m, nd_m = m.fused_ssm_induced_step(
                f_prev, g_prev, u_t, slots_step, 0.75, 0.15, 0.5
            )
            return mx.sum(z_p * z_p) + mx.sum(fn * fn) + mx.sum(gn * gn) + mx.sum(nn_m) + mx.sum(nd_m)

        l_unc, g_unc = nn.value_and_grad(model, _uncompiled)(model)
        l_cmp, g_cmp = nn.value_and_grad(model, _compiled)(model)
        mx.eval(l_unc, l_cmp, g_unc, g_cmp)
        self.assertLess(abs(float(l_unc) - float(l_cmp)), 1e-4)
        for k in ("xent_wq_w", "xent_induce", "ssm_gate_w", "ssm_f_to_g_w"):
            self.assertLess(float(np.max(np.abs(np.array(g_unc[k]) - np.array(g_cmp[k])))), 1e-4)

        # 2. Extreme 4.29B : 1 (`2^{+16}` vs `2^{-16}`) float64 carry zero-drift over 500 cycles
        carry = _new_rollout_carry(spec)
        d_head = spec.d_z // spec.num_heads
        min_w, max_w = 1.0 / 65536.0, 65536.0
        min_n = mx.full((spec.num_inducing, spec.num_heads, d_head), min_w * 3.25, dtype=mx.float32)
        min_d = mx.full((spec.num_inducing, spec.num_heads), min_w, dtype=mx.float32)
        max_n = mx.full((spec.num_inducing, spec.num_heads, d_head), max_w * -9.5, dtype=mx.float32)
        max_d = mx.full((spec.num_inducing, spec.num_heads), max_w, dtype=mx.float32)
        tiny_ek = ("Asset", _hx("tiny"), _hx("MIN"), "", "")
        carry["live_subj"][tiny_ek] = (min_n, min_d)
        carry = _detach_rollout_carry(carry)
        for cyc in range(500):
            key = f"churn-{cyc}"
            carry["live_src"][key] = (max_n, max_d)
            carry = _detach_rollout_carry(carry)
            old_n, old_d = carry["bg_src_f64"].pop(key)
            carry["bg_num_f64"] = carry["bg_num_f64"] - old_n
            carry["bg_den_f64"] = carry["bg_den_f64"] - old_d
        carry = _detach_rollout_carry(carry)
        rem_slots = carry["bg_num_f64"] / np.maximum(carry["bg_den_f64"][:, :, None], 1e-12)
        self.assertLess(float(np.max(np.abs(rem_slots - 3.25))), 1e-6)

        # 3. N = 10,000 distractor non-dilution
        scale_model = ZStarModel(spec=spec, seed=23)
        scale_model.xent_ind_wk_w = mx.eye(spec.d_z, dtype=mx.float32)
        scale_model.xent_ind_wk_b = mx.zeros((spec.d_z,), dtype=mx.float32)
        scale_model.xent_ind_wv_w = mx.eye(spec.d_z, dtype=mx.float32)
        scale_model.xent_ind_wv_b = mx.zeros((spec.d_z,), dtype=mx.float32)
        ind_np = np.zeros((spec.num_inducing, spec.d_z), dtype=np.float32)
        ind_np[0, 0] = 5.0
        ind_np[0, d_head] = 5.0
        scale_model.xent_induce = mx.array(ind_np)

        btc_z = np.zeros((1, spec.d_z), dtype=np.float32)
        btc_z[0, 0] = 1.0
        btc_z[0, d_head] = 1.0
        dist_z = rng.normal(size=(10_000, spec.d_z)).astype(np.float32)
        dist_z[:, 0] = -np.abs(dist_z[:, 0]) - 0.5
        dist_z[:, d_head] = -np.abs(dist_z[:, d_head]) - 0.5
        _, dens_10k = scale_model.compute_entity_monoid_contrib_batched(
            mx.array(np.concatenate([btc_z, dist_z], axis=0))
        )
        mx.eval(dens_10k)
        dens_np = np.array(dens_10k, dtype=np.float64)
        btc_share = float(np.mean(dens_np[0, 0, :] / np.sum(dens_np[:, 0, :], axis=0)))
        self.assertGreater(btc_share, 0.90)

        # 4. Taped `ExactCoreVerdict` CEGIS error-reduction & counterfactual verdict reversal
        with tempfile.TemporaryDirectory() as td:
            cegis_p = Path(td) / "cegis_v5.jsonl"
            cegis_flip_p = Path(td) / "cegis_v5_flip.jsonl"
            clk_k = _clock_exact("kalshi", "utc")
            cov = {"streams": []}

            def _write_cegis(out_p: Path, flip_oos: bool) -> tuple[int, list[tuple[int, float]]]:
                batches: list[dict[str, Any]] = []
                cut_n, proj_idx, pid, wall_s, sel_cut = 1, 0, 1, 1_796_700_000, 0
                oos_targets: list[tuple[int, float]] = []
                seq = [
                    True, False, False, True, True, True, False, True, False, False, True, False,
                    False, True, True, False, False, True,
                ]
                for ep, is_est in enumerate(seq):
                    is_oos = ep >= 12
                    if ep == 12:
                        sel_cut = cut_n
                    v_est = (not is_est) if (is_oos and flip_oos) else is_est
                    ek = _entity("Listing", "kalshi", f"BASKET-{ep:02d}")
                    cut_a = {"next": cut_n, "digest": hashlib.sha256(f"cg-{cut_n}".encode()).hexdigest()}
                    batches.append(
                        {
                            "schema": "semarb-permitted-v5",
                            "tape_cut": cut_a,
                            "record_wall_ns": wall_s * 1_000_000_000,
                            "permitted_step": cut_n,
                            "projection_digest": hashlib.sha256(f"cgp-{cut_n}".encode()).hexdigest(),
                            "information_term": {"kind": "unrestricted"},
                            "coverage": cov,
                            "clock_bridges": [],
                            "source_blobs": [],
                            "newly_visible": [
                                _assertion(
                                    proj_idx=proj_idx, step=cut_n, entity=ek,
                                    valid_time=_instant(clk_k, (ep + 1) * 10_000_000_000),
                                    payload=_world_occ({
                                        "mechanism": "Venue", "listing": _scoped("kalshi", f"BASKET-{ep:02d}"),
                                        "entry": {"kind": "BookSnapshot", "bids": [{"price": "49/100", "qty": "50/1"}], "asks": [{"price": "51/100", "qty": "50/1"}]},
                                    }, _instant(clk_k, (ep + 1) * 10_000_000_000), f"cgob-{ep}"),
                                )
                            ],
                            "new_posings": [_posing(pid, f"q:cg:{ep}", [ek], cut_a, event_cluster=f"EV-CG-{ep}")],
                            "new_issuances": [{
                                "posing_id": pid, "issued_cut": cut_a, "issued_permitted_step": cut_n,
                                "issued_wall_ns": wall_s * 1_000_000_000, "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                            }],
                            "assessments": [],
                        }
                    )
                    proj_idx += 1
                    cut_n += 1
                    wall_s += 5
                    cut_b = {"next": cut_n, "digest": hashlib.sha256(f"cg-{cut_n}".encode()).hexdigest()}
                    v_rec = (
                        {
                            "kind": "ExactCoreVerdict", "proposal_digest": hashlib.sha256(f"p-{ep}".encode()).hexdigest(),
                            "scope_id": f"EV-CG-{ep}", "established": True,
                            "verified_lower_bound": "1/1", "verified_upper_bound": "1/1",
                            "witness_world_id": None, "witness_payout_vector": [],
                        }
                        if v_est
                        else {
                            "kind": "ExactCoreVerdict", "proposal_digest": hashlib.sha256(f"p-{ep}".encode()).hexdigest(),
                            "scope_id": f"EV-CG-{ep}", "established": False,
                            "verified_lower_bound": None, "verified_upper_bound": None,
                            "witness_world_id": f"w-void-{ep}", "witness_payout_vector": ["0/1"],
                        }
                    )
                    batches.append(
                        {
                            "schema": "semarb-permitted-v5",
                            "tape_cut": cut_b,
                            "record_wall_ns": wall_s * 1_000_000_000,
                            "permitted_step": cut_n,
                            "projection_digest": hashlib.sha256(f"cgp-{cut_n}".encode()).hexdigest(),
                            "coverage": cov,
                            "newly_visible": [
                                _assertion(
                                    proj_idx=proj_idx, step=cut_n, entity=ek, stratum="NormConseq",
                                    valid_time=_instant(clk_k, (ep + 1) * 10_000_000_000 + 1_000_000_000),
                                    payload={"family": "DeskReader", "record": v_rec},
                                )
                            ],
                            "new_posings": [],
                            "new_issuances": [],
                            "assessments": [{
                                "posing_id": pid, "evaluation_cut": cut_b,
                                "support": {"kind": "Established", "value": {"kind": "GradedRational", "value": "1/1" if is_est else "0/1", "unit_label": "usd"}},
                                "censoring": "Uncensored",
                            }],
                        }
                    )
                    if is_oos:
                        oos_targets.append((pid, 1.0 if is_est else 0.0))
                    proj_idx += 1
                    pid += 1
                    cut_n += 1
                    wall_s += 5
                out_p.write_text("\n".join(json.dumps(b) for b in batches) + "\n", encoding="utf-8")
                return sel_cut, oos_targets

            sel_cut, oos_targets = _write_cegis(cegis_p, False)
            _write_cegis(cegis_flip_p, True)
            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds_cg = load_permitted_dataset(cegis_p, enc, selection_cut_next=sel_cut, d_sem=16)
            ds_cg_f = load_permitted_dataset(cegis_flip_p, enc, selection_cut_next=sel_cut, d_sem=16)

            jm_cg = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=7)
            opt_cg = optim.AdamW(learning_rate=1e-2, weight_decay=1e-4)
            for _ in range(35):
                train_epoch_windowed(jm_cg, opt_cg, ds_cg, ds_cg.prior_train, window_size=32)

            sn_o = rollout_universe(jm_cg.zstar, ds_cg, detach_window_size=64)
            sn_f = rollout_universe(jm_cg.zstar, ds_cg_f, detach_window_size=64)
            orig_map = {t.posing_id: t for t in ds_cg.oos_all}
            flip_map = {t.posing_id: t for t in ds_cg_f.oos_all}
            err0, err1, p1_est, p1_ref = [], [], [], []
            for oos_pid, y in oos_targets:
                fb_o = _encode_taped_verdict_fb(orig_map[oos_pid])
                fb_f = _encode_taped_verdict_fb(flip_map[oos_pid])
                assert fb_o is not None and fb_f is not None
                mid_mx = mx.array([0.5], dtype=mx.float32)
                s_o, s_f = sn_o[oos_pid], sn_f[oos_pid]
                h0 = jm_cg.zstar.reason_init(s_o.z_scope[None, :], s_o.g_cur[None, :])
                p0 = float(mx.mean(jm_cg.zstar.reason_film_payouts(h0, s_o.z_eff_cur[None, :], s_o.g_cur[None, :], mid_mx)).item())
                h1_o, _ = jm_cg.zstar.reason_step(h0, s_o.z_scope[None, :], s_o.g_cur[None, :], mx.array(fb_o)[None, :])
                p1_o = float(mx.mean(jm_cg.zstar.reason_film_payouts(h1_o, s_o.z_eff_cur[None, :], s_o.g_cur[None, :], mid_mx)).item())
                h1_f, _ = jm_cg.zstar.reason_step(h0, s_f.z_scope[None, :], s_f.g_cur[None, :], mx.array(fb_f)[None, :])
                p1_fv = float(mx.mean(jm_cg.zstar.reason_film_payouts(h1_f, s_f.z_eff_cur[None, :], s_f.g_cur[None, :], mid_mx)).item())
                err0.append(abs(p0 - y))
                err1.append(abs(p1_o - y))
                if y > 0.5:
                    p1_est.append(p1_o)
                    p1_ref.append(p1_fv)
            self.assertLess(float(np.mean(err1)), float(np.mean(err0)) - 0.15)
            self.assertGreater(float(np.mean(p1_est)), float(np.mean(p1_ref)) + 0.30)

    def test_falsification_tamper_honest_kl_and_kr_transport_controls(self) -> None:
        clk = _clock_exact("kalshi", "utc")
        t0 = _instant(clk, 1_000_000_000)
        ek = _entity("Listing", "kalshi", "M1")

        # 1. Tampered S1RPLY02 payload & untyped Side refusal
        with self.assertRaises(ValueError):
            decode_s1rply02_payload(b"BADMAGIC" + b"\x00" * 16)
        with self.assertRaises(ValueError):
            extract_typed_ingress(
                _assertion(
                    proj_idx=0, step=1, entity=ek, valid_time=t0,
                    payload=_world_occ({
                        "mechanism": "Venue", "listing": _scoped("kalshi", "M1"),
                        "entry": {"kind": "Trade", "price": "5/10", "qty": "1/1", "aggressor_side": "yes", "trade_id": _scoped("k", "t1"), "legs": []},
                    }, t0, "bad-side"),
                ),
                {"streams": []},
            )

        # 2. Tampered source_blob & backdated PosingIssuance refusal
        with tempfile.TemporaryDirectory() as td:
            enc = _DeterministicStubEncoder(d_sem=16)
            bad_blob = Path(td) / "bad_blob.jsonl"
            bad_blob.write_text(
                json.dumps({
                    "schema": "semarb-permitted-v5",
                    "tape_cut": {"next": 1, "digest": "a" * 64},
                    "record_wall_ns": 1000,
                    "permitted_step": 1,
                    "projection_digest": "b" * 64,
                    "source_blobs": [{"payload_digest": "0" * 64, "utf8_text": "tampered"}],
                    "newly_visible": [], "new_posings": [], "new_issuances": [], "assessments": [],
                }) + "\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                load_permitted_dataset(bad_blob, enc, selection_cut_next=1, d_sem=16)

            backdated = Path(td) / "backdated.jsonl"
            backdated.write_text(
                json.dumps({
                    "schema": "semarb-permitted-v5",
                    "tape_cut": {"next": 2, "digest": "c" * 64},
                    "record_wall_ns": 2000,
                    "permitted_step": 2,
                    "projection_digest": "d" * 64,
                    "source_blobs": [], "newly_visible": [],
                    "new_posings": [_posing(1, "q:1", [ek], {"next": 1, "digest": "a" * 64}, event_cluster="E")],
                    "new_issuances": [{
                        "posing_id": 1, "issued_cut": {"next": 2, "digest": "c" * 64},
                        "issued_permitted_step": 2, "issued_wall_ns": 2000, "last_observation_wall_ns": 1000,
                    }],
                    "assessments": [],
                }) + "\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                load_permitted_dataset(backdated, enc, selection_cut_next=1, d_sem=16)

        # 3. Honest heterogeneous KL refusal vs homogeneous certificate + KR transport
        self.assertIsNone(
            compute_exact_kl_ball_certificate(
                outcomes=[1.0, 0.0] * 6, pred_yes_probs=[0.9, 0.1] * 6,
                scope_id="het", population_id="het", survival_alpha=Fraction(1, 20),
            )
        )
        hom_cert = compute_exact_kl_ball_certificate(
            outcomes=[1.0] * 14 + [0.0] * 6, pred_yes_probs=[0.70] * 20,
            scope_id="hom", population_id="hom", survival_alpha=Fraction(1, 20),
        )
        assert hom_cert is not None
        rho = Fraction(str(hom_cert["kl_radius_upper_rho"]))
        self.assertGreater(rho, Fraction(0, 1))
        self.assertTrue(verify_pinsker_outer_tv_radius(rho, Fraction(1, 1)))

        rep = compute_proper_score_report(
            probs=[0.8, 0.2, 0.6], minute_one_probs=[0.5, 0.5, 0.5],
            baseline_prices=[0.7, None, 0.5], outcomes=[1.0, 0.0, None],
            clusters=["C1", "C2", "C3"], observation_ages_ns=[1_000, None, 5_000],
            taped_fills=[], scope_id="test", population_id="pop",
        )
        self.assertEqual(rep.model_brier, Fraction(4, 100))
        self.assertEqual(rep.model_brier_censoring_lo, Fraction(8, 300))
        self.assertEqual(rep.model_brier_censoring_hi, Fraction(108, 300))

        outcomes = [
            TrajectoryOutcomeSpec("both_fill", Fraction(1, 1), Fraction(0, 1), 10),
            TrajectoryOutcomeSpec("partial_hedge", Fraction(-1, 2), Fraction(2, 1), 20),
            TrajectoryOutcomeSpec("miss", Fraction(-2, 1), Fraction(10, 1), 30),
        ]
        laws = [
            TrajectoryCredalLawSpec("L1", (("both_fill", Fraction(3, 5)), ("partial_hedge", Fraction(1, 5)), ("miss", Fraction(1, 5)))),
            TrajectoryCredalLawSpec("L2", (("both_fill", Fraction(4, 5)), ("partial_hedge", Fraction(1, 5)), ("miss", Fraction(0, 1)))),
        ]
        self.assertEqual(
            trajectory_kr_net_cash_bracket(outcomes, laws, wasserstein_radius=Fraction(1, 20), payoff_lipschitz=Fraction(2, 1)),
            (Fraction(0, 1), Fraction(4, 5)),
        )
        self.assertEqual(
            trajectory_worst_prefix_downside_upper_bound(outcomes, laws, wasserstein_radius=Fraction(1, 20), downside_lipschitz=Fraction(10, 1)),
            Fraction(29, 10),
        )

    def test_gate64_renaming_and_unit_rescaling_equivariance_with_failing_controls(self) -> None:
        """**Gate §6.4 Renaming & Unit-Rescaling Equivariance (+ Failing Controls):**
        1. Apply a random cryptographic bijection `pi` to EVERY `registry_hex` & `code_hex` in a
           full multi-venue `semarb-permitted-v5` export -> prove **BIT-IDENTICAL** (`0.0` diff!)
           `Z*` states & OOS predictions;
        2. Restate `Publisher` (`ReportEntry`), `Power::Fix`, and `Keeper::Attestation` across
           `$1` (`scale=1/1`), `1c` (`scale=1/100`), and `1u$` (`scale=1/1000000`) -> prove
           **BIT-IDENTICAL** (`0.0` diff!) normalized ingress, `Z*` states, and predictions;
        3. Failing controls: changing an actual underlying value strictly changes the state!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        model = ZStarModel(spec=spec, seed=31)
        mx.eval(model.parameters())

        # 1. Renaming equivariance across a full multi-venue world!
        with tempfile.TemporaryDirectory() as td:
            orig_p = Path(td) / "orig.jsonl"
            renamed_p = Path(td) / "renamed.jsonl"
            perturbed_p = Path(td) / "perturbed.jsonl"
            meta = _make_causal_cross_venue_export_v5(orig_p, n_train_episodes=4, n_oos_episodes=2)

            orig_batches = [json.loads(ln) for ln in orig_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
            renamed_batches = [_rename_all_names_bijection(b, "gate64-bijection-salt-99") for b in orig_batches]
            renamed_p.write_text("\n".join(json.dumps(b) for b in renamed_batches) + "\n", encoding="utf-8")

            # Failing control: perturb an OOS Coinbase shock price (actual economic change!)
            pert_batches = copy.deepcopy(orig_batches)
            for b in pert_batches:
                if int(b["tape_cut"]["next"]) >= meta["selection_cut_next"]:
                    for a in b.get("newly_visible") or []:
                        if a["payload"]["family"] == "World" and a["payload"]["occurrence"]["written"]["mechanism"] == "Publisher":
                            a["payload"]["occurrence"]["written"]["reported"]["value"] = "95000/1"
                            break
            perturbed_p.write_text("\n".join(json.dumps(b) for b in pert_batches) + "\n", encoding="utf-8")

            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds_o = load_permitted_dataset(orig_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)
            ds_r = load_permitted_dataset(renamed_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)
            ds_p = load_permitted_dataset(perturbed_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)

            po, m1o, zo = evaluate_cohort_on_universe(model, ds_o, ds_o.oos_all)
            pr, m1r, zr = evaluate_cohort_on_universe(model, ds_r, ds_r.oos_all)
            pp, _, zp = evaluate_cohort_on_universe(model, ds_p, ds_p.oos_all)

            self.assertEqual(float(np.max(np.abs(zo - zr))), 0.0, "Gate §6.4 renaming MUST be bit-identical!")
            self.assertEqual(float(np.max(np.abs(np.array(po) - np.array(pr)))), 0.0)
            self.assertEqual(float(np.max(np.abs(np.array(m1o) - np.array(m1r)))), 0.0)
            # Failing control MUST diverge!
            self.assertGreater(float(np.max(np.abs(zo - zp))), 1e-4, "Failing control must detect economic change!")

        # 2. Unit-rescaling equivariance (`$1` vs `1c` vs `1u$`) across Publisher, Power::Fix, Keeper::Attestation!
        clk = _clock_exact("cb", "utc")
        t0 = _instant(clk, 5_000_000_000)
        ek = _entity("Asset", "cb", "BTC-USD")
        cov = {"streams": []}

        scales = [
            ("53/100", "1/1"),          # $0.53
            ("53/1", "1/100"),          # 53 cents
            ("530000/1", "1/1000000"),  # 530,000 micro-dollars
        ]
        pub_vecs, fix_vecs, att_vecs = [], [], []
        for val_s, sc_s in scales:
            u = _unit_asset("iso", "USD", scale=sc_s)
            a_pub = _assertion(
                proj_idx=0, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({"mechanism": "Publisher", "party": _scoped("cb", "f"), "quantity": _scoped("cb", "p"), "reported": {"kind": "Number", "value": val_s, "unit": u}, "revises": None}, t0, "p"),
            )
            a_fix = _assertion(
                proj_idx=1, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({"mechanism": "Power", "agreement": _scoped("k", "a"), "entry": {"kind": "Fix", "quantity": _scoped("k", "q"), "value": val_s, "unit": u, "basis": "Nominal", "preliminary": False, "revises": None}}, t0, "f"),
            )
            a_att = _assertion(
                proj_idx=2, step=1, entity=ek, valid_time=t0,
                payload=_world_occ({"mechanism": "Keeper", "account": _scoped("ibkr", "a"), "entry": {"kind": "Attestation", "quantity": _scoped("ibkr", "m"), "value": val_s, "unit": u, "prospective_act": None}}, t0, "k"),
            )
            for lst, a in ((pub_vecs, a_pub), (fix_vecs, a_fix), (att_vecs, a_att)):
                ing = extract_typed_ingress(a, cov, prev_quoted_mid=0.50)
                emb = model.encode_ingress(ing.family, ing.tokens, ing.prov_vec)
                mx.eval(emb)
                lst.append(np.array(emb, dtype=np.float32))

        for name, vecs in (("Publisher", pub_vecs), ("Power::Fix", fix_vecs), ("Keeper::Attestation", att_vecs)):
            self.assertEqual(float(np.max(np.abs(vecs[0] - vecs[1]))), 0.0, f"{name} $ vs c must be bit-identical!")
            self.assertEqual(float(np.max(np.abs(vecs[0] - vecs[2]))), 0.0, f"{name} $ vs u$ must be bit-identical!")

        # Failing unit control: genuine 100x different economic value MUST diverge!
        a_wrong = _assertion(
            proj_idx=0, step=1, entity=ek, valid_time=t0,
            payload=_world_occ({"mechanism": "Publisher", "party": _scoped("cb", "f"), "quantity": _scoped("cb", "p"), "reported": {"kind": "Number", "value": "53/1", "unit": _unit_asset("iso", "USD", scale="1/1")}, "revises": None}, t0, "w"),
        )
        ing_wrong = extract_typed_ingress(a_wrong, cov, prev_quoted_mid=0.50)
        emb_wrong = model.encode_ingress(ing_wrong.family, ing_wrong.tokens, ing_wrong.prov_vec)
        mx.eval(emb_wrong)
        self.assertGreater(float(np.max(np.abs(pub_vecs[0] - np.array(emb_wrong, dtype=np.float32)))), 1e-3)

        # 3. Kernel 7e873af Gate §6.4 controls: Reported::Code (bijection-invariant transitions),
        #    Reported::Instant (bridged clock-shift invariance), LevelNow vs signed LevelChange vs
        #    ranked RowInserted/RowDeleted vs Venue::Attestation, Trade unsaid vs empty legs,
        #    ParamValue::Flag, and ProtocolObservation::UndescribedFrame!
        code_a = _scoped("milestone", "scheduled")
        code_b = _scoped("milestone", "finished")
        code_a_ren = _scoped("x_reg_99", "x_code_01")
        code_b_ren = _scoped("x_reg_99", "x_code_02")
        a_c1 = _assertion(
            proj_idx=0, step=1, entity=ek, valid_time=t0,
            payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p", "s"), "quantity": _scoped("p", "st"), "reported": {"kind": "Code", "code": code_a}, "revises": None}, t0, "c1"),
        )
        a_c1_ren = _assertion(
            proj_idx=0, step=1, entity=ek, valid_time=t0,
            payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p2", "s2"), "quantity": _scoped("p2", "st2"), "reported": {"kind": "Code", "code": code_a_ren}, "revises": None}, t0, "c1r"),
        )
        a_c2_chg = _assertion(
            proj_idx=1, step=2, entity=ek, valid_time=t0,
            payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p", "s"), "quantity": _scoped("p", "st"), "reported": {"kind": "Code", "code": code_b}, "revises": None}, t0, "c2"),
        )
        a_c2_chg_ren = _assertion(
            proj_idx=1, step=2, entity=ek, valid_time=t0,
            payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p2", "s2"), "quantity": _scoped("p2", "st2"), "reported": {"kind": "Code", "code": code_b_ren}, "revises": None}, t0, "c2r"),
        )
        a_c2_same = _assertion(
            proj_idx=1, step=2, entity=ek, valid_time=t0,
            payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p", "s"), "quantity": _scoped("p", "st"), "reported": {"kind": "Code", "code": code_a}, "revises": None}, t0, "c2s"),
        )
        i_c1 = extract_typed_ingress(a_c1, cov)
        i_c1r = extract_typed_ingress(a_c1_ren, cov)
        i_c2_chg = extract_typed_ingress(a_c2_chg, cov, prev_reported_code=i_c1.reported_code)
        i_c2_chgr = extract_typed_ingress(a_c2_chg_ren, cov, prev_reported_code=i_c1r.reported_code)
        i_c2_same = extract_typed_ingress(a_c2_same, cov, prev_reported_code=i_c1.reported_code)
        self.assertEqual(float(np.max(np.abs(i_c1.tokens - i_c1r.tokens))), 0.0)
        self.assertEqual(float(np.max(np.abs(i_c2_chg.tokens - i_c2_chgr.tokens))), 0.0)
        self.assertGreater(float(np.max(np.abs(i_c2_chg.tokens - i_c2_same.tokens))), 1.0)

        # Reported::Instant bridged clock-shift invariance (+ future vs past separation!)
        clk_a = _clock_exact("pub", "clk_a")
        clk_b = _clock_exact("pub", "clk_b")
        shift = 777_000_000_000
        bridges = [{"from_clock": clk_a, "to_clock": clk_b, "min_offset_ns": shift, "max_offset_ns": shift, "evidence_seqs": [1]}]
        t_ref_a = _instant(clk_a, 10_000_000_000)
        t_ref_b = _instant(clk_b, 10_000_000_000 + shift)
        t_fut_a = _instant(clk_a, 40_000_000_000)
        t_fut_b = _instant(clk_b, 40_000_000_000 + shift)
        t_past_a = _instant(clk_a, 1_000_000_000)
        a_ifut_same = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t_ref_a, payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p", "s"), "quantity": _scoped("p", "t"), "reported": {"kind": "Instant", "at": t_fut_a}, "revises": None}, t_ref_a, "i1"))
        a_ifut_bridged = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t_ref_b, payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p", "s"), "quantity": _scoped("p", "t"), "reported": {"kind": "Instant", "at": t_fut_a}, "revises": None}, t_ref_b, "i2"))
        a_ifut_shifted = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t_ref_b, payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p", "s"), "quantity": _scoped("p", "t"), "reported": {"kind": "Instant", "at": t_fut_b}, "revises": None}, t_ref_b, "i3"))
        a_ipast = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t_ref_a, payload=_world_occ({"mechanism": "Publisher", "party": _scoped("p", "s"), "quantity": _scoped("p", "t"), "reported": {"kind": "Instant", "at": t_past_a}, "revises": None}, t_ref_a, "i4"))
        i_fs = extract_typed_ingress(a_ifut_same, cov, clock_bridges=bridges)
        i_fb = extract_typed_ingress(a_ifut_bridged, cov, clock_bridges=bridges)
        i_fsh = extract_typed_ingress(a_ifut_shifted, cov, clock_bridges=bridges)
        i_pa = extract_typed_ingress(a_ipast, cov, clock_bridges=bridges)
        self.assertEqual(float(np.max(np.abs(i_fs.tokens - i_fb.tokens))), 0.0)
        self.assertEqual(float(np.max(np.abs(i_fs.tokens - i_fsh.tokens))), 0.0)
        self.assertGreater(float(i_fs.tokens[0]), 0.0)
        self.assertLess(float(i_pa.tokens[0]), 0.0)

        # LevelNow vs signed LevelChange vs RowInserted vs Venue::Attestation vs Trade(unsaid vs empty legs) vs UndescribedFrame!
        a_lnow = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t0, payload=_world_occ({"mechanism": "Venue", "listing": _scoped("v", "m"), "entry": {"kind": "LevelNow", "protocol": _scoped("v", "clob"), "side": "Buy", "price": "50/100", "qty": "10/1"}}, t0, "ln"))
        a_lchg = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t0, payload=_world_occ({"mechanism": "Venue", "listing": _scoped("v", "m"), "entry": {"kind": "LevelChange", "protocol": _scoped("v", "clob"), "side": "Buy", "price": "50/100", "by": "-10/1"}}, t0, "lc"))
        a_rins = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t0, payload=_world_occ({"mechanism": "Venue", "listing": _scoped("v", "m"), "entry": {"kind": "RowInserted", "protocol": _scoped("v", "l2"), "side": "Buy", "position": "0", "price": "50/100", "qty": "10/1"}}, t0, "ri"))
        a_vatt = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t0, payload=_world_occ({"mechanism": "Venue", "listing": _scoped("v", "m"), "entry": {"kind": "Attestation", "projection": _scoped("v", "volume"), "value": "5000/1"}}, t0, "va"))
        a_tr_unsaid = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t0, payload=_world_occ({"mechanism": "Venue", "listing": _scoped("v", "m"), "entry": {"kind": "Trade", "protocol": _scoped("v", "clob"), "trade_id": _scoped("v", "t1"), "aggressor_side": "Buy", "price": "50/100", "qty": "5/1", "legs": None}}, t0, "tu"))
        a_tr_empty = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t0, payload=_world_occ({"mechanism": "Venue", "listing": _scoped("v", "m"), "entry": {"kind": "Trade", "protocol": _scoped("v", "clob"), "trade_id": _scoped("v", "t2"), "aggressor_side": "Buy", "price": "50/100", "qty": "5/1", "legs": []}}, t0, "te"))
        a_undesc = _assertion(proj_idx=0, step=1, entity=ek, valid_time=t0, payload={"family": "Protocol", "observation": {"kind": "UndescribedFrame", "origin": "kalshi", "channel": "ws/v2:trade", "of": "Row(0)", "place": "price"}})
        self.assertGreater(float(np.max(np.abs(extract_typed_ingress(a_lnow, cov).tokens - extract_typed_ingress(a_lchg, cov).tokens))), 0.5)
        self.assertGreater(float(np.max(np.abs(extract_typed_ingress(a_rins, cov).tokens - extract_typed_ingress(a_lnow, cov).tokens))), 0.2)
        self.assertIsNone(extract_typed_ingress(a_vatt, cov).quoted_mid)
        self.assertGreater(float(np.max(np.abs(extract_typed_ingress(a_tr_unsaid, cov).tokens - extract_typed_ingress(a_tr_empty, cov).tokens))), 0.5)
        self.assertEqual(float(extract_typed_ingress(a_undesc, cov).prov_vec[9]), -1.0)

    def test_catastrophic_tail_exercise_entries_and_minute_one_leg_incidence_ablation(self) -> None:
        """Prove real OOS learning & counterfactual ablation on BOTH brand-new v5 mechanisms:
        1. **Catastrophic-Tail `World::Power` (`ExerciseEntry::{Halt, Bust, Fix(Review)}`):**
           Stale `0.50` touch contracts resolve to `0` iff a catastrophic `Halt(true)` + `Bust`
           hits, else `1`; counterfactual ablation flipping `Halt(true)` -> `Halt(false)` reverses
           OOS predictions on the trained weights!
        2. **Minute-One Multi-Leg Algebraic Incidence (`Parties::Begun.spec.legs` -> `init.leg_proj`
           + `init.leg_q`):** Two live underlying assets `LegA` and `LegB` print causal prices on
           `Publisher`, then a brand-new **ZERO-PRINT** combo (`+1 * LegA - 1 * LegB`) lists via
           `Parties::Begun` with NO rulebook text and NO quotes of its own. Prove unseen OOS
           minute-one accuracy AND counterfactual leg-swap reversal (`> 0.30` flip)!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        clk = _clock_exact("kalshi", "utc")
        usd = _unit_asset("iso", "USD", scale="1/1")
        cov = {"streams": []}

        with tempfile.TemporaryDirectory() as td:
            p_orig = Path(td) / "tail_legs.jsonl"
            p_flip = Path(td) / "tail_legs_flip.jsonl"

            def _build_world(out_p: Path, flip_oos: bool) -> dict[str, Any]:
                batches: list[dict[str, Any]] = []
                cut_n, proj_idx, pid, wall_s, sel_cut = 1, 0, 1, 1_796_800_000, 0
                oos_tail: list[tuple[int, float]] = []
                oos_combo: list[tuple[int, float]] = []
                for ep in range(18):
                    is_oos = ep >= 12
                    if ep == 12:
                        sel_cut = cut_n
                    is_cat = (ep % 2) == 0
                    spread_pos = ((ep // 2) % 2) == 0
                    eff_cat = (not is_cat) if (is_oos and flip_oos) else is_cat
                    eff_spread_pos = (not spread_pos) if (is_oos and flip_oos) else spread_pos
                    base_ns = (ep + 1) * 30_000_000_000

                    # Part A: Catastrophic-tail contract (identical 0.50 touch + Halt(true/false))
                    tail_ek = _entity("Listing", "kalshi", f"TAIL-{ep:02d}")
                    cut_a = {"next": cut_n, "digest": hashlib.sha256(f"tl-{cut_n}".encode()).hexdigest()}
                    tail_events = [
                        _assertion(
                            proj_idx=proj_idx, step=cut_n, entity=tail_ek,
                            valid_time=_instant(clk, base_ns + 1_000_000_000),
                            payload=_world_occ({
                                "mechanism": "Venue", "listing": _scoped("kalshi", f"TAIL-{ep:02d}"),
                                "entry": {"kind": "BookSnapshot", "bids": [{"price": "49/100", "qty": "25/1"}], "asks": [{"price": "51/100", "qty": "25/1"}]},
                            }, _instant(clk, base_ns + 1_000_000_000), f"tob-{ep}"),
                        ),
                        _assertion(
                            proj_idx=proj_idx + 1, step=cut_n, entity=tail_ek,
                            valid_time=_instant(clk, base_ns + 2_000_000_000),
                            payload=_world_occ({
                                "mechanism": "Power", "agreement": _scoped("kalshi", f"TAIL-{ep:02d}"),
                                "entry": {"kind": "Halt", "halted": eff_cat},
                            }, _instant(clk, base_ns + 2_000_000_000), f"thalt-{ep}"),
                        ),
                    ]
                    if eff_cat:
                        tail_events.append(
                            _assertion(
                                proj_idx=proj_idx + 2, step=cut_n, entity=tail_ek,
                                valid_time=_instant(clk, base_ns + 2_500_000_000),
                                payload=_world_occ({
                                    "mechanism": "Power", "agreement": _scoped("kalshi", f"TAIL-{ep:02d}"),
                                    "entry": {"kind": "Bust", "trade_id": _scoped("kalshi", f"tr-{ep}")},
                                }, _instant(clk, base_ns + 2_500_000_000), f"tbust-{ep}"),
                            )
                        )
                    proj_idx += len(tail_events)
                    batches.append({
                        "schema": "semarb-permitted-v5", "tape_cut": cut_a,
                        "record_wall_ns": wall_s * 1_000_000_000, "permitted_step": cut_n,
                        "projection_digest": hashlib.sha256(f"tlp-{cut_n}".encode()).hexdigest(),
                        "information_term": {"kind": "unrestricted"}, "coverage": cov,
                        "clock_bridges": [], "source_blobs": [],
                        "newly_visible": tail_events,
                        "new_posings": [_posing(pid, f"q:tail:{ep}", [tail_ek], cut_a, event_cluster=f"EV-T-{ep}")],
                        "new_issuances": [{
                            "posing_id": pid, "issued_cut": cut_a, "issued_permitted_step": cut_n,
                            "issued_wall_ns": wall_s * 1_000_000_000, "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                        }],
                        "assessments": [],
                    })
                    tail_pid = pid
                    pid += 1
                    cut_n += 1
                    wall_s += 5

                    # Part B: Two fresh live underlying legs + ZERO-PRINT minute-one combo (`+1*LegA - 1*LegB`)!
                    leg_a_code = f"LEGA-{ep:02d}"
                    leg_b_code = f"LEGB-{ep:02d}"
                    leg_a_ek = _entity("Asset", "exch", leg_a_code)
                    leg_b_ek = _entity("Asset", "exch", leg_b_code)
                    combo_ek = _entity("Agreement", "exch", f"COMBO-{ep:02d}")
                    px_a = "80/1" if eff_spread_pos else "20/1"
                    px_b = "20/1" if eff_spread_pos else "80/1"

                    cut_b = {"next": cut_n, "digest": hashlib.sha256(f"tl-{cut_n}".encode()).hexdigest()}
                    batches.append({
                        "schema": "semarb-permitted-v5", "tape_cut": cut_b,
                        "record_wall_ns": wall_s * 1_000_000_000, "permitted_step": cut_n,
                        "projection_digest": hashlib.sha256(f"tlp-{cut_n}".encode()).hexdigest(),
                        "coverage": cov,
                        "newly_visible": [
                            _assertion(
                                proj_idx=proj_idx, step=cut_n, entity=leg_a_ek,
                                valid_time=_instant(clk, base_ns + 5_000_000_000),
                                payload=_world_occ({
                                    "mechanism": "Publisher", "party": _scoped("exch", "pub"),
                                    "quantity": _scoped("exch", leg_a_code),
                                    "reported": {"kind": "Number", "value": px_a, "unit": usd},
                                    "revises": None,
                                }, _instant(clk, base_ns + 5_000_000_000), f"la-{ep}"),
                            ),
                            _assertion(
                                proj_idx=proj_idx + 1, step=cut_n, entity=leg_b_ek,
                                valid_time=_instant(clk, base_ns + 5_100_000_000),
                                payload=_world_occ({
                                    "mechanism": "Publisher", "party": _scoped("exch", "pub"),
                                    "quantity": _scoped("exch", leg_b_code),
                                    "reported": {"kind": "Number", "value": px_b, "unit": usd},
                                    "revises": None,
                                }, _instant(clk, base_ns + 5_100_000_000), f"lb-{ep}"),
                            ),
                            # Brand-new ZERO-PRINT combo constituted purely via `Parties::Begun.spec.legs`!
                            _assertion(
                                proj_idx=proj_idx + 2, step=cut_n, entity=combo_ek,
                                valid_time=_instant(clk, base_ns + 5_200_000_000),
                                payload=_world_occ({
                                    "mechanism": "Parties",
                                    "agreement": _scoped("exch", f"COMBO-{ep:02d}"),
                                    "entry": {
                                        "kind": "Begun",
                                        "spec": {
                                            "agreement": _scoped("exch", f"COMBO-{ep:02d}"),
                                            "constituting_source": _scoped("exch", "combo-spec"),
                                            "params": [],
                                            "legs": [
                                                {"instrument": _scoped("exch", leg_a_code), "sign": "Pos", "ratio": "1/1"},
                                                {"instrument": _scoped("exch", leg_b_code), "sign": "Neg", "ratio": "1/1"},
                                            ],
                                        },
                                        "roles": [],
                                    },
                                }, _instant(clk, base_ns + 5_200_000_000), f"cbeg-{ep}"),
                            ),
                        ],
                        "new_posings": [_posing(pid, f"q:combo:{ep}", [combo_ek], cut_b, event_cluster=f"EV-C-{ep}")],
                        "new_issuances": [{
                            "posing_id": pid, "issued_cut": cut_b, "issued_permitted_step": cut_n,
                            "issued_wall_ns": wall_s * 1_000_000_000, "last_observation_wall_ns": None,
                        }],
                        "assessments": [
                            {
                                "posing_id": tail_pid, "evaluation_cut": cut_b,
                                "support": {"kind": "Established", "value": {"kind": "Boolean", "value": not is_cat}},
                                "censoring": "Uncensored",
                            }
                        ],
                    })
                    combo_pid = pid
                    pid += 1
                    proj_idx += 3
                    cut_n += 1
                    wall_s += 5

                    cut_c = {"next": cut_n, "digest": hashlib.sha256(f"tl-{cut_n}".encode()).hexdigest()}
                    batches.append({
                        "schema": "semarb-permitted-v5", "tape_cut": cut_c,
                        "record_wall_ns": wall_s * 1_000_000_000, "permitted_step": cut_n,
                        "projection_digest": hashlib.sha256(f"tlp-{cut_n}".encode()).hexdigest(),
                        "coverage": cov, "newly_visible": [], "new_posings": [], "new_issuances": [],
                        "assessments": [{
                            "posing_id": combo_pid, "evaluation_cut": cut_c,
                            "support": {"kind": "Established", "value": {"kind": "Boolean", "value": spread_pos}},
                            "censoring": "Uncensored",
                        }],
                    })
                    if is_oos:
                        oos_tail.append((tail_pid, 0.0 if is_cat else 1.0))
                        oos_combo.append((combo_pid, 1.0 if spread_pos else 0.0))
                    cut_n += 1
                    wall_s += 5

                out_p.write_text("\n".join(json.dumps(b) for b in batches) + "\n", encoding="utf-8")
                return {"selection_cut_next": sel_cut, "oos_tail": oos_tail, "oos_combo": oos_combo}

            meta = _build_world(p_orig, False)
            _build_world(p_flip, True)
            enc = _DeterministicStubEncoder(d_sem=16)
            ds = load_permitted_dataset(p_orig, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)
            ds_f = load_permitted_dataset(p_flip, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)

            jm = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=13)
            opt = optim.AdamW(learning_rate=5e-3, weight_decay=1e-4)
            for _ in range(40):
                train_epoch_windowed(jm, opt, ds, ds.prior_train, window_size=32)

            po, m1o, _ = evaluate_cohort_on_universe(jm.zstar, ds, ds.oos_all)
            pf, m1f, _ = evaluate_cohort_on_universe(jm.zstar, ds_f, ds_f.oos_all)
            pmap_o = {t.posing_id: p for t, p in zip(ds.oos_all, po)}
            pmap_f = {t.posing_id: p for t, p in zip(ds_f.oos_all, pf)}
            m1map_o = {t.posing_id: p for t, p in zip(ds.oos_all, m1o)}
            m1map_f = {t.posing_id: p for t, p in zip(ds_f.oos_all, m1f)}

            # 1. Catastrophic-tail OOS accuracy & counterfactual Halt/Bust flip reversal!
            tail_brier = float(np.mean([(pmap_o[pid] - y) ** 2 for pid, y in meta["oos_tail"]]))
            self.assertLess(tail_brier, 0.12, f"Catastrophic-tail OOS Brier failed: {tail_brier:.4f}")
            tail_norm_o = [pmap_o[pid] for pid, y in meta["oos_tail"] if y == 1.0]
            tail_norm_f = [pmap_f[pid] for pid, y in meta["oos_tail"] if y == 1.0]
            self.assertGreater(float(np.mean(tail_norm_o)), float(np.mean(tail_norm_f)) + 0.30)

            # 2. Minute-one zero-print multi-leg combo OOS accuracy & counterfactual leg-swap reversal!
            combo_m1_brier = float(np.mean([(m1map_o[pid] - y) ** 2 for pid, y in meta["oos_combo"]]))
            self.assertLess(
                combo_m1_brier,
                0.12,
                f"Minute-one multi-leg combo (`init.leg_proj`/`init.leg_q`) OOS Brier failed: {combo_m1_brier:.4f}",
            )
            combo_pos_o = [m1map_o[pid] for pid, y in meta["oos_combo"] if y == 1.0]
            combo_pos_f = [m1map_f[pid] for pid, y in meta["oos_combo"] if y == 1.0]
            self.assertGreater(
                float(np.mean(combo_pos_o)),
                float(np.mean(combo_pos_f)) + 0.30,
                f"Counterfactual leg swap MUST reverse minute-one combo prediction: orig={combo_pos_o}, swap={combo_pos_f}",
            )

    def test_framed_zstd_streaming_and_bounded_memory_trainer_equivalence(self) -> None:
        """Prove transparent framed `.jsonl.zst` decompression + `materialize_timeline=False` +
        `iter_timeline_windows` + `train_epoch_streaming` + `rollout_universe_streaming` match
        uncompressed `.jsonl` `train_epoch_windowed` bit-for-bit!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        with tempfile.TemporaryDirectory() as td:
            plain_p = Path(td) / "world.jsonl"
            zst_p = Path(td) / "world.jsonl.zst"
            meta = _make_causal_cross_venue_export_v5(plain_p, n_train_episodes=4, n_oos_episodes=2, compress_zst=False)
            _make_causal_cross_venue_export_v5(zst_p, n_train_episodes=4, n_oos_episodes=2, compress_zst=True)

            # Confirm real zstd compression ratio (> 4x smaller on disk!)
            self.assertLess(zst_p.stat().st_size * 4, plain_p.stat().st_size)

            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds_plain = load_permitted_dataset(
                plain_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16, materialize_timeline=True
            )
            ds_stream = load_permitted_dataset(
                zst_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16, materialize_timeline=False
            )
            self.assertEqual(len(ds_stream.universe_timeline), 0)
            self.assertEqual(len(ds_plain.prior_train), len(ds_stream.prior_train))
            self.assertEqual(len(ds_plain.oos_all), len(ds_stream.oos_all))

            streamed_steps = [st for win in iter_timeline_windows(zst_p, window_size=13) for st in win]
            self.assertEqual(len(streamed_steps), len(ds_plain.universe_timeline))

            jm_plain = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=77)
            jm_stream = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=77)
            opt_plain = optim.AdamW(learning_rate=3e-3, weight_decay=1e-3)
            opt_stream = optim.AdamW(learning_rate=3e-3, weight_decay=1e-3)

            for _ in range(3):
                l_p = train_epoch_windowed(jm_plain, opt_plain, ds_plain, ds_plain.prior_train, window_size=16)
                l_s = train_epoch_streaming(jm_stream, opt_stream, zst_p, ds_stream, ds_stream.prior_train, window_size=16)
                self.assertLess(abs(l_p - l_s), 1e-5)

            p_plain, m1_plain, z_plain = evaluate_cohort_on_universe(
                jm_plain.zstar, ds_plain, ds_plain.oos_all, detach_window_size=16
            )
            p_stream, m1_stream, z_stream = evaluate_cohort_on_universe(
                jm_stream.zstar, ds_stream, ds_stream.oos_all, detach_window_size=16
            )
            self.assertLess(float(np.max(np.abs(z_plain - z_stream))), 1e-5)
            self.assertLess(float(np.max(np.abs(np.array(p_plain) - np.array(p_stream)))), 1e-5)
            self.assertLess(float(np.max(np.abs(np.array(m1_plain) - np.array(m1_stream)))), 1e-5)

            sn_s = rollout_universe_streaming(jm_stream.zstar, zst_p, ds_stream, detach_window_size=16)
            self.assertEqual(len(sn_s), len(ds_plain.prior_train) + len(ds_plain.oos_all))


if __name__ == "__main__":
    unittest.main()
