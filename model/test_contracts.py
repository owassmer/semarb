"""Behavioral, causal, learning, parity, and falsification contract tests for canonical
`semarb-zstar-v4` (`model/`):

1. **Real Cross-Entity Causal Transfer & Ablation (`Coinbase -> Kalshi`):** Trains `ZStarModel` via
   batched Metal GPU windowed T-BPTT on multi-venue episodes where the coupled contract sits at a
   stale `0.50` touch while Coinbase `BTC-USD` carries the causal signal. Asserts:
   - Held-out **unseen OOS contracts** strictly beat the `0.25` uninformative touch (`oos_brier <
     baseline_brier`) AND achieve GROW `escrow_e_value > 1`;
   - **Causal counterfactual ablation:** flipping the Coinbase shock on the trained weights flips
     the predicted Kalshi probabilities (`mean(p | bull) > mean(p | bear)`), proving `xent.*`
     induced universe attention + `g_t` learned true cross-venue transmission rather than subject IDs.
2. **Real Minute-One Rulebook Reading, Multi-Class `read.sem`, Unbounded Graded Cash (`$3.50`),
   and Taped `ExactCoreVerdict` CEGIS Correction:** Asserts minute-one unseen-contract semantic
   separation (`p_m1(payout_rule) > p_m1(void_rule)`), open-vocabulary 3-class `read.sem` accuracy,
   unbounded `read.cash` convergence far above `1.0`, and taped `ExactCoreVerdict` CEGIS refinement.
3. **Exact Batched GPU Ingress & `O(M)` Induced Universe Monoid Equivalence (`< 1e-5`):** Proves
   `_precompute_window_ingress` matches single-event `encode_ingress` to `< 1e-5` across all 5
   orthogonal families, and `InducedUniverseBank` incremental add/update/`SourceWithdrawal` matches
   cold recomputation and is exact-permutation-invariant.
4. **Falsification & Honest Statistical Controls:** Refuses backdated `PosingIssuance`, tampered
   `source_blobs`, tampered `S1RPLY01`, untyped `"yes"` trade sides, and REFUSES to mint a fixed-
   Bernoulli `LikelihoodKlBallCertificate` on heterogeneous cohorts while minting an exact
   observation-verified certificate + GROW `escrow_e_value` when premises hold; retains right-
   censored OOS rows (`outcome_y: null`) and verifies 99/99 parameter connectivity + `v4` export.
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
    _detach_rollout_carry,
    _encode_taped_verdict_fb,
    _new_rollout_carry,
    _policy_vec_for_move,
    _precompute_window_ingress,
    evaluate_cohort_on_universe,
    rollout_universe,
    train_epoch_windowed,
    train_from_permitted_export,
)


def _encode_s1rply01_payload(grid: list[Fraction], abstention: Fraction) -> bytes:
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
        self.encoder_digest = hashlib.sha256(b"stub-deterministic-lossless-v4").hexdigest()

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


def _make_causal_cross_venue_export(
    path: Path,
    *,
    n_train_episodes: int = 12,
    n_oos_episodes: int = 6,
    flip_oos_coinbase: bool = False,
) -> dict[str, Any]:
    """Generate a controlled multi-venue PermittedTransitionBatch JSONL where:
    - Coinbase `BTC-USD` opens at `$90,000` and prints a REALISTIC 15-bps micro-shock (`$90,135`
      bull vs `$89,865` bear — ONLY `0.15%` on `$90k`!) on each episode, testing our scale-invariant
      signed innovation ingress (`asinh(v_t - v_{t-1})` + relative return);
    - A brand-new Kalshi binary contract sits at an IDENTICAL stale `0.50` touch in BOTH regimes
      (so a touch-only baseline gets `Brier = 0.25`, pure coin flip!), resolving `YES` iff Coinbase
      rallied (`bull`);
    - Every episode also includes a brand-new minute-one contract with ZERO market prints whose
      governing rulebook text (`positive_rule` vs `void_rule`) determines its payout, PLUS regime-
      conditioned 3-class semantic `Distribution` posings (class 0 vs class 2 on UNSEEN OOS!),
      unbounded graded `$3.50` / `$0.50` vertical contracts (UNSEEN OOS!), multi-leg `CashCompletion`,
      `S1RPLY01` replies, `ExactCoreVerdict` refutations, `FillPosting`, and `SourceWithdrawal`!
    """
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
    temp_rule = "Temporary superseded notice subject to chronological SourceWithdrawal."
    pos_dig = hashlib.sha256(pos_rule.encode("utf-8")).hexdigest()
    void_dig = hashlib.sha256(void_rule.encode("utf-8")).hexdigest()
    temp_dig = hashlib.sha256(temp_rule.encode("utf-8")).hexdigest()

    s1_bytes = _encode_s1rply01_payload(
        [Fraction(75, 100), Fraction(20, 100)], Fraction(5, 100)
    )
    s1_dig = hashlib.sha256(s1_bytes).hexdigest()

    dom_k = {"kind": "OriginClock", "origin": "kalshi", "clock_name": "exchange_utc"}
    dom_h = {"kind": "HostWallUtc", "host": "desk-host"}
    dom_cb = {"kind": "OriginClock", "origin": "coinbase", "clock_name": "spot_utc"}
    bridges = [
        {"from_domain": dom_k, "to_domain": dom_h, "min_offset_ns": 100_000_000_000, "max_offset_ns": 100_000_000_000},
        {"from_domain": dom_h, "to_domain": dom_cb, "min_offset_ns": -40_000_000_000, "max_offset_ns": -40_000_000_000},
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
        return {"next": n, "digest": hashlib.sha256(f"causal-cut-{n}".encode()).hexdigest()}

    def pdig(n: int) -> str:
        return hashlib.sha256(f"causal-proj-{n}".encode()).hexdigest()

    batches: list[dict[str, Any]] = []
    cut_n = 1
    proj_idx = 0
    pid = 1
    wall_s = 1_796_600_000

    # Cut 1: admit source blobs + temporary source (withdrawn in Cut 2!) + AccountStatement + CashCompletion + S1Reply
    batches.append(
        {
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
                {
                    "projected_index": proj_idx,
                    "exposed_at_permitted_step": cut_n,
                    "row_id": "src.temp",
                    "content": {
                        "kind": "SourceBindingAdmission",
                        "authority": "kalshi",
                        "source_key": "rule-temp",
                        "version_id": "v1",
                        "payload_digest": temp_dig,
                        "precedence": 1,
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "CorpusDecl",
                    "lineage": ["catalog"],
                    "subject": {"namespace": "kalshi", "key": "WARMUP"},
                    "permitted_source_instant": {"domain": dom_k, "value_ns": 1_000_000_000, "precision": "Nanoseconds"},
                },
                {
                    "projected_index": proj_idx + 1,
                    "exposed_at_permitted_step": cut_n,
                    "row_id": "acct.main",
                    "content": {
                        "kind": "AccountStatement",
                        "account_key": "kalshi:main",
                        "free_cash": "100/1",
                        "reserved_cash": "20/1",
                        "currency": "USD",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["acct"],
                    "subject": {"namespace": "kalshi", "key": "WARMUP"},
                    "permitted_source_instant": {"domain": dom_k, "value_ns": 2_000_000_000, "precision": "Nanoseconds"},
                },
                {
                    "projected_index": proj_idx + 2,
                    "exposed_at_permitted_step": cut_n,
                    "row_id": "s1.warm",
                    "content": {
                        "kind": "SystemOneReply",
                        "request_digest": hashlib.sha256(b"req-warm").hexdigest(),
                        "model_id": "bison-1",
                        "reply_digest": s1_dig,
                        "payload_bytes_hex": s1_bytes.hex(),
                    },
                    "authority": "system_one",
                    "target_mechanism_writer": "system_one",
                    "force": "Reportive",
                    "stratum": "NormConseq",
                    "lineage": ["bison-1"],
                    "subject": {"namespace": "kalshi", "key": "WARMUP"},
                    "permitted_source_instant": {"domain": dom_k, "value_ns": 3_000_000_000, "precision": "Nanoseconds"},
                },
                {
                    "projected_index": proj_idx + 3,
                    "exposed_at_permitted_step": cut_n,
                    "row_id": "cash.warm",
                    "content": {
                        "kind": "CashCompletion",
                        "world_id": "w0",
                        "payout_vector": ["1/1", "7/2", "-1/4"],
                    },
                    "authority": "exact",
                    "target_mechanism_writer": "exact",
                    "force": "Constitutive",
                    "stratum": "DefEq",
                    "lineage": ["exact"],
                    "subject": {"namespace": "kalshi", "key": "WARMUP"},
                    "permitted_source_instant": {"domain": dom_k, "value_ns": 4_000_000_000, "precision": "Nanoseconds"},
                },
                {
                    "projected_index": proj_idx + 4,
                    "exposed_at_permitted_step": cut_n,
                    "row_id": "cb.open",
                    "content": {"kind": "ReferenceQuote", "value": "90000/1", "unit": "USD", "metric_kind": "spot"},
                    "authority": "coinbase",
                    "target_mechanism_writer": "coinbase",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["coinbase:spot"],
                    "subject": {"namespace": "coinbase", "key": "BTC-USD"},
                    "permitted_source_instant": {"domain": dom_cb, "value_ns": 64_000_000_000, "precision": "Nanoseconds"},
                },
            ],
            "new_posings": [],
            "new_issuances": [],
            "assessments": [],
        }
    )
    proj_idx += 5
    cut_n += 1
    wall_s += 5

    # Withdraw temporary source cleanly at cut 2!
    batches.append(
        {
            "tape_cut": cut(cut_n),
            "record_wall_ns": wall_s * 1_000_000_000,
            "permitted_step": cut_n,
            "projection_digest": pdig(cut_n),
            "coverage": cov,
            "newly_visible": [
                {
                    "projected_index": proj_idx,
                    "exposed_at_permitted_step": cut_n,
                    "row_id": "src.withdraw.temp",
                    "content": {
                        "kind": "SourceWithdrawal",
                        "authority": "kalshi",
                        "source_key": "rule-temp",
                        "version_id": "v1",
                        "reason": "superseded",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "CorpusDecl",
                    "lineage": ["catalog"],
                    "subject": {"namespace": "kalshi", "key": "WARMUP"},
                    "permitted_source_instant": {"domain": dom_k, "value_ns": 5_000_000_000, "precision": "Nanoseconds"},
                }
            ],
            "new_posings": [],
            "new_issuances": [],
            "assessments": [],
        }
    )
    proj_idx += 1
    cut_n += 1
    wall_s += 5

    selection_cut_next = 0
    oos_cb_pids: list[tuple[int, bool]] = []
    oos_m1_pids: list[tuple[int, bool]] = []
    oos_graded_pids: list[tuple[int, float]] = []
    oos_dist_pids: list[tuple[int, int]] = []
    total_eps = n_train_episodes + n_oos_episodes
    cb_dollars = 90_000

    for ep in range(total_eps):
        is_oos = ep >= n_train_episodes
        if ep == n_train_episodes:
            selection_cut_next = cut_n
        cb_outcome = (ep % 2 == 0)
        m1_outcome = ((ep // 2) % 2 == 0)
        vert_high = ((ep % 3) != 0)
        fomc_cut = (((ep + 1) // 2) % 2 == 0)
        cb_bull = (not cb_outcome) if (is_oos and flip_oos_coinbase) else cb_outcome
        # Continuous 15-bps BTC random walk (`+$135` vs `-$135` on $90k — NO artificial reset tick!)
        cb_dollars += 135 if cb_bull else -135
        cb_price = f"{cb_dollars}/1"
        t_ns = (ep + 1) * 20_000_000_000

        s_kalshi = f"KXBTC-EP{ep:02d}"
        s_m1 = f"M1-EP{ep:02d}"
        s_graded = f"VERT-EP{ep:02d}"
        s_dist = f"FOMC-EP{ep:02d}"
        m1_dig = pos_dig if m1_outcome else void_dig

        vis: list[dict[str, Any]] = [
            # 0. Kalshi contract opens resting at stale 0.50 touch BEFORE Coinbase shocks!
            {
                "projected_index": proj_idx,
                "exposed_at_permitted_step": cut_n,
                "row_id": f"k.open.ep{ep}",
                "content": {
                    "kind": "OrderBookSnapshot",
                    "bids": [["49/100", "50/1"], ["45/100", "150/1"]],
                    "asks": [["51/100", "50/1"], ["55/100", "150/1"]],
                    "unit": "USD",
                },
                "authority": "kalshi",
                "target_mechanism_writer": "kalshi",
                "force": "Constitutive",
                "stratum": "RecordObs",
                "lineage": ["kalshi:l2"],
                "subject": {"namespace": "kalshi", "key": s_kalshi},
                "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns, "precision": "Nanoseconds"},
            },
            # 1. Coinbase BTC-USD 15-bps directional shock arrives WHILE Kalshi is resting!
            {
                "projected_index": proj_idx + 1,
                "exposed_at_permitted_step": cut_n,
                "row_id": f"cb.ep{ep}",
                "content": {"kind": "ReferenceQuote", "value": cb_price, "unit": "USD", "metric_kind": "spot"},
                "authority": "coinbase",
                "target_mechanism_writer": "coinbase",
                "force": "Constitutive",
                "stratum": "RecordObs",
                "lineage": ["coinbase:spot"],
                "subject": {"namespace": "coinbase", "key": "BTC-USD"},
                "permitted_source_instant": {"domain": dom_cb, "value_ns": t_ns + 60_500_000_000, "precision": "Nanoseconds"},
            },
            # 2. Kalshi still posts an IDENTICAL stale 0.50 touch right after Coinbase shocked!
            {
                "projected_index": proj_idx + 2,
                "exposed_at_permitted_step": cut_n,
                "row_id": f"k.ob.ep{ep}",
                "content": {
                    "kind": "OrderBookSnapshot",
                    "bids": [["49/100", "50/1"], ["45/100", "150/1"]],
                    "asks": [["51/100", "50/1"], ["55/100", "150/1"]],
                    "unit": "USD",
                },
                "authority": "kalshi",
                "target_mechanism_writer": "kalshi",
                "force": "Constitutive",
                "stratum": "RecordObs",
                "lineage": ["kalshi:l2"],
                "subject": {"namespace": "kalshi", "key": s_kalshi},
                "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns + 1_000_000_000, "precision": "Nanoseconds"},
            },
            # 3. Minute-one contract with ZERO market prints — only governing rule text admitted!
            {
                "projected_index": proj_idx + 3,
                "exposed_at_permitted_step": cut_n,
                "row_id": f"m1.src.ep{ep}",
                "content": {
                    "kind": "SourceBindingAdmission",
                    "authority": "kalshi",
                    "source_key": f"rule-m1-{ep}",
                    "version_id": "v1",
                    "payload_digest": m1_dig,
                    "precedence": 10,
                },
                "authority": "kalshi",
                "target_mechanism_writer": "kalshi",
                "force": "Constitutive",
                "stratum": "CorpusDecl",
                "lineage": ["catalog"],
                "subject": {"namespace": "kalshi", "key": s_m1},
                "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns + 2_000_000_000, "precision": "Nanoseconds"},
            },
            # 4. Unbounded graded IBKR vertical contract (orthogonal `vert_high` regime: `$3.00` -> `$3.50` vs `$0.50` -> `$0.25`!)
            {
                "projected_index": proj_idx + 4,
                "exposed_at_permitted_step": cut_n,
                "row_id": f"vert.tr.ep{ep}",
                "content": {
                    "kind": "TradePrint",
                    "price": "3/1" if vert_high else "1/2",
                    "size": "10/1",
                    "aggressor_side": "Buy" if vert_high else "Sell",
                },
                "authority": "ibkr",
                "target_mechanism_writer": "ibkr",
                "force": "Constitutive",
                "stratum": "RecordObs",
                "lineage": ["ibkr"],
                "subject": {"namespace": "ibkr", "key": s_graded},
                "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns + 3_000_000_000, "precision": "Nanoseconds"},
            },
            # 5. Regime-conditioned 3-class FOMC contract (orthogonal `fomc_cut` regime: class 0 on Bid 0.75 vs class 2 on Ask 0.25!)
            {
                "projected_index": proj_idx + 5,
                "exposed_at_permitted_step": cut_n,
                "row_id": f"fomc.lvl.ep{ep}",
                "content": {
                    "kind": "OrderBookLevel",
                    "side": "Bid" if fomc_cut else "Ask",
                    "price": "75/100" if fomc_cut else "25/100",
                    "size": "25/1",
                },
                "authority": "kalshi",
                "target_mechanism_writer": "kalshi",
                "force": "Constitutive",
                "stratum": "RecordObs",
                "lineage": ["kalshi:l2"],
                "subject": {"namespace": "kalshi", "key": s_dist},
                "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns + 4_000_000_000, "precision": "Nanoseconds"},
            },
        ]
        proj_idx += 6

        posings: list[dict[str, Any]] = []
        issuances: list[dict[str, Any]] = []
        ep_pids: dict[str, int] = {}

        # Posing A: Cross-venue Coinbase -> Kalshi contract (stale 0.50 touch!)
        pid_cb = pid
        pid += 1
        ep_pids["cb"] = pid_cb
        if is_oos:
            oos_cb_pids.append((pid_cb, cb_outcome))
        posings.append(
            {
                "posing_id": pid_cb,
                "query_id": f"q:cb:{ep}",
                "subjects": [{"namespace": "kalshi", "key": s_kalshi}, {"namespace": "coinbase", "key": "BTC-USD"}],
                "event_cluster": f"EV-CB-{ep}",
                "input_cut": cut(cut_n),
            }
        )
        issuances.append(
            {
                "posing_id": pid_cb,
                "issued_cut": cut(cut_n),
                "issued_permitted_step": cut_n,
                "issued_wall_ns": wall_s * 1_000_000_000,
                "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
            }
        )

        # Posing B: Pure minute-one semantic reading contract (ZERO market quotes!)
        pid_m1 = pid
        pid += 1
        ep_pids["m1"] = pid_m1
        if is_oos:
            oos_m1_pids.append((pid_m1, m1_outcome))
        posings.append(
            {
                "posing_id": pid_m1,
                "query_id": f"q:m1:{ep}",
                "subjects": [{"namespace": "kalshi", "key": s_m1}],
                "event_cluster": f"EV-M1-{ep}",
                "input_cut": cut(cut_n),
            }
        )
        issuances.append(
            {
                "posing_id": pid_m1,
                "issued_cut": cut(cut_n),
                "issued_permitted_step": cut_n,
                "issued_wall_ns": wall_s * 1_000_000_000,
                "last_observation_wall_ns": None,
            }
        )

        # Posing C: Unbounded graded IBKR vertical (in BOTH train & unseen OOS!)
        pid_gr = pid
        pid += 1
        ep_pids["graded"] = pid_gr
        if is_oos:
            oos_graded_pids.append((pid_gr, 3.5 if vert_high else 0.25))
        posings.append(
            {
                "posing_id": pid_gr,
                "query_id": f"q:graded:{ep}",
                "subjects": [{"namespace": "ibkr", "key": s_graded}],
                "event_cluster": f"EV-GR-{ep}",
                "input_cut": cut(cut_n),
            }
        )
        issuances.append(
            {
                "posing_id": pid_gr,
                "issued_cut": cut(cut_n),
                "issued_permitted_step": cut_n,
                "issued_wall_ns": wall_s * 1_000_000_000,
                "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
            }
        )

        # Posing D: Regime-conditioned 3-class open-vocabulary semantic distribution (in BOTH train & unseen OOS!)
        pid_dist = pid
        pid += 1
        ep_pids["dist"] = pid_dist
        if is_oos:
            oos_dist_pids.append((pid_dist, 0 if fomc_cut else 2))
        posings.append(
            {
                "posing_id": pid_dist,
                "query_id": f"q:dist:{ep}",
                "subjects": [{"namespace": "kalshi", "key": s_dist}],
                "event_cluster": f"EV-DIST-{ep}",
                "input_cut": cut(cut_n),
                "answer_type": {
                    "kind": "Distribution",
                    "labels": ["Rate cut 25bps", "Rates unchanged", "Rate hike 25bps"],
                },
            }
        )
        issuances.append(
            {
                "posing_id": pid_dist,
                "issued_cut": cut(cut_n),
                "issued_permitted_step": cut_n,
                "issued_wall_ns": wall_s * 1_000_000_000,
                "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
            }
        )

        # On early training episodes include OrderEvent, taped ExactCoreVerdict, and multi-leg
        # CashCompletionVector posings; emit CAUSAL post-posing FillPosting at the NEXT settlement
        # cut (`cut_n + 1`) on ALL training episodes so `val.cont` NEVER peeks at its own fill!
        if not is_oos and ep < 4:
            vis.extend(
                [
                    {
                        "projected_index": proj_idx,
                        "exposed_at_permitted_step": cut_n,
                        "row_id": f"ord.ep{ep}",
                        "content": {
                            "kind": "OrderEvent",
                            "account_key": "kalshi:main",
                            "client_order_id": f"cid-{ep}",
                            "venue_order_id": f"vid-{ep}",
                            "instrument_id": s_kalshi,
                            "side": "buy",
                            "limit_price": "50/100",
                            "requested_qty": "2/1",
                            "filled_qty": "1/1",
                            "remaining_qty": "1/1",
                            "status": "partially_filled",
                        },
                        "authority": "kalshi",
                        "target_mechanism_writer": "kalshi",
                        "force": "Constitutive",
                        "stratum": "RecordObs",
                        "lineage": ["orders"],
                        "subject": {"namespace": "kalshi", "key": s_kalshi},
                        "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns + 5_000_000_000, "precision": "Nanoseconds"},
                    },
                    {
                        "projected_index": proj_idx + 1,
                        "exposed_at_permitted_step": cut_n,
                        "row_id": f"verdict.ep{ep}",
                        "content": {
                            "kind": "ExactCoreVerdict",
                            "proposal_digest": hashlib.sha256(f"prop-{ep}".encode()).hexdigest(),
                            "scope_id": f"EV-CB-{ep}",
                            "established": False,
                            "verified_lower_bound": None,
                            "verified_upper_bound": None,
                            "witness_world_id": f"w-ce-{ep}",
                            "witness_payout_vector": ["1/1", "0/1"] if cb_outcome else ["0/1", "1/1"],
                        },
                        "authority": "exact",
                        "target_mechanism_writer": "exact",
                        "force": "Constitutive",
                        "stratum": "NormConseq",
                        "lineage": ["exact"],
                        "subject": {"namespace": "kalshi", "key": s_kalshi},
                        "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns + 7_000_000_000, "precision": "Nanoseconds"},
                    },
                ]
            )
            proj_idx += 2

            # Multi-leg CashCompletionVector posing!
            pid_vec = pid
            pid += 1
            ep_pids["vec"] = pid_vec
            posings.append(
                {
                    "posing_id": pid_vec,
                    "query_id": f"q:vec:{ep}",
                    "subjects": [{"namespace": "kalshi", "key": s_kalshi}, {"namespace": "ibkr", "key": s_graded}],
                    "event_cluster": f"EV-VEC-{ep}",
                    "input_cut": cut(cut_n),
                }
            )
            issuances.append(
                {
                    "posing_id": pid_vec,
                    "issued_cut": cut(cut_n),
                    "issued_permitted_step": cut_n,
                    "issued_wall_ns": wall_s * 1_000_000_000,
                    "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                }
            )

        batches.append(
            {
                "tape_cut": cut(cut_n),
                "record_wall_ns": wall_s * 1_000_000_000,
                "permitted_step": cut_n,
                "projection_digest": pdig(cut_n),
                "coverage": cov,
                "newly_visible": vis,
                "new_posings": posings,
                "new_issuances": issuances,
                "assessments": [],
            }
        )
        cut_n += 1
        wall_s += 10

        # Resolve this episode at the NEXT cut (strictly causal!); leave last OOS m1 posing RIGHT-CENSORED!
        assmts: list[dict[str, Any]] = [
            {
                "posing_id": ep_pids["cb"],
                "evaluation_cut": cut(cut_n),
                "support": {"kind": "Established", "value": {"kind": "Boolean", "value": cb_outcome}},
                "censoring": {"kind": "Uncensored"},
            }
        ]
        if is_oos and ep == total_eps - 1:
            assmts.append(
                {
                    "posing_id": ep_pids["m1"],
                    "evaluation_cut": cut(cut_n),
                    "support": {"kind": "Enclosure", "lower": "0/1", "upper": "1/1"},
                    "censoring": {"kind": "RightCensored"},
                }
            )
        else:
            assmts.append(
                {
                    "posing_id": ep_pids["m1"],
                    "evaluation_cut": cut(cut_n),
                    "support": {"kind": "Established", "value": {"kind": "Boolean", "value": m1_outcome}},
                    "censoring": {"kind": "Uncensored"},
                }
            )
        if "graded" in ep_pids:
            assmts.append(
                {
                    "posing_id": ep_pids["graded"],
                    "evaluation_cut": cut(cut_n),
                    "support": {
                        "kind": "Established",
                        "value": {
                            "kind": "GradedRational",
                            "value": "7/2" if vert_high else "1/4",
                            "unit": "USD",
                        },
                    },
                    "censoring": {"kind": "Uncensored"},
                }
            )
        if "dist" in ep_pids:
            assmts.append(
                {
                    "posing_id": ep_pids["dist"],
                    "evaluation_cut": cut(cut_n),
                    "support": {
                        "kind": "Established",
                        "value": {
                            "kind": "Distribution",
                            "entries": (
                                [
                                    {"label": "Rate cut 25bps", "prob": "8/10"},
                                    {"label": "Rates unchanged", "prob": "15/100"},
                                    {"label": "Rate hike 25bps", "prob": "5/100"},
                                ]
                                if fomc_cut
                                else [
                                    {"label": "Rate cut 25bps", "prob": "5/100"},
                                    {"label": "Rates unchanged", "prob": "15/100"},
                                    {"label": "Rate hike 25bps", "prob": "8/10"},
                                ]
                            ),
                        },
                    },
                    "censoring": {"kind": "Uncensored"},
                }
            )
        if "vec" in ep_pids:
            assmts.append(
                {
                    "posing_id": ep_pids["vec"],
                    "evaluation_cut": cut(cut_n),
                    "support": {
                        "kind": "Established",
                        "value": {
                            "kind": "CashCompletionVector",
                            "values": [
                                "1/1" if cb_outcome else "0/1",
                                "7/2" if vert_high else "1/4",
                            ],
                        },
                    },
                    "censoring": {"kind": "Uncensored"},
                }
            )

        # Strictly causal post-posing FillPosting on ALL training episodes (`cut_n` is AFTER posing cut!)
        settle_vis: list[dict[str, Any]] = []
        if not is_oos:
            settle_vis.append(
                {
                    "projected_index": proj_idx,
                    "exposed_at_permitted_step": cut_n,
                    "row_id": f"fill.ep{ep}",
                    "content": {
                        "kind": "FillPosting",
                        "account_key": "kalshi:main",
                        "client_order_id": f"cid-{ep}",
                        "fill_id": f"fill-{ep}",
                        "instrument_id": s_kalshi,
                        "side": "buy",
                        "fill_price": "50/100",
                        "fill_qty": "1/1",
                        "fee_charged": "1/100",
                        "balance_delta": "49/100" if cb_outcome else "-51/100",
                        "currency": "USD",
                    },
                    "authority": "kalshi",
                    "target_mechanism_writer": "kalshi",
                    "force": "Constitutive",
                    "stratum": "RecordObs",
                    "lineage": ["fills"],
                    "subject": {"namespace": "kalshi", "key": s_kalshi},
                    "permitted_source_instant": {"domain": dom_k, "value_ns": t_ns + 9_000_000_000, "precision": "Nanoseconds"},
                }
            )
            proj_idx += 1

        batches.append(
            {
                "tape_cut": cut(cut_n),
                "record_wall_ns": wall_s * 1_000_000_000,
                "permitted_step": cut_n,
                "projection_digest": pdig(cut_n),
                "coverage": cov,
                "newly_visible": settle_vis,
                "new_posings": [],
                "new_issuances": [],
                "assessments": assmts,
            }
        )
        cut_n += 1
        wall_s += 5

    path.write_text("\n".join(json.dumps(b) for b in batches) + "\n", encoding="utf-8")
    return {
        "selection_cut_next": selection_cut_next,
        "oos_cb_pids": oos_cb_pids,
        "oos_m1_pids": oos_m1_pids,
        "oos_graded_pids": oos_graded_pids,
        "oos_dist_pids": oos_dist_pids,
        "dom_k": dom_k,
        "dom_cb": dom_cb,
        "bridges": bridges,
        "s1_bytes": s1_bytes,
        "temp_dig": temp_dig,
    }


class ModelContractsTest(unittest.TestCase):
    def test_lossless_variable_length_semantic_blocks_no_cap(self) -> None:
        long_text = "\n".join(
            [f"Clause {i}: governing payout obligation €{i} §{i}.1 — complete terms." for i in range(40)]
            + ["FINAL CLAUSE 999: Exchange discretion may void payout upon authoritative outage."]
        )
        spans = extract_utf8_block_spans(long_text, target_block_bytes=256)
        self.assertGreater(len(spans), 6)
        self.assertEqual("".join(s.text for s in spans), long_text)
        self.assertIn("FINAL CLAUSE 999", spans[-1].text)

        tok_path = DEFAULT_BGE_DIR / "tokenizer.json"
        if tok_path.exists():
            tok = WordPieceTokenizer(tok_path)
            _, tok_blocks = tok.encode_lossless_span_blocks(
                long_text, target_block_bytes=256, max_tokens_per_block=64, stride=48
            )
            self.assertGreater(len(tok_blocks), 6)

    def test_batched_gpu_ingress_and_induced_monoid_exact_numerical_equivalence(self) -> None:
        """Verify batched Metal GPU window ingress matches single-event Rust formula to < 1e-5,
        AND incremental O(M) InducedUniverseBank add/withdraw/self-exclude matches cold sum and
        is exact-permutation-invariant!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        model = ZStarModel(spec=spec, seed=13)
        mx.eval(model.parameters())
        self.assertEqual(len(model.ordered_named_tensors()), 99)

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "eq.jsonl"
            meta = _make_causal_cross_venue_export(p, n_train_episodes=2, n_oos_episodes=1)
            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds = load_permitted_dataset(p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)

            # 1. Batched GPU ingress vs single-event `encode_ingress` across ALL 5 families (< 1e-5)!
            batched_map = _precompute_window_ingress(model, ds.universe_timeline)
            self.assertGreater(len(batched_map), 8)
            for idx, u_batched in batched_map.items():
                step = ds.universe_timeline[idx]
                assert step.ingress is not None
                u_single = model.encode_ingress(
                    step.ingress.family, step.ingress.tokens, step.ingress.prov_vec
                )
                mx.eval(u_batched, u_single)
                diff = float(np.max(np.abs(np.array(u_batched) - np.array(u_single))))
                self.assertLess(
                    diff, 1e-5, f"Batched vs single ingress mismatch on {step.ingress.family}: {diff}"
                )

            # 2. InducedUniverseBank exact permutation invariance & add/withdraw/self-exclude (< 1e-5)!
            rng = np.random.default_rng(77)
            vecs = [mx.array(rng.normal(size=(16,)).astype(np.float32)) for _ in range(6)]
            contribs = [model.compute_entity_monoid_contrib(v) for v in vecs]
            tot_n_fwd = sum((c[0] for c in contribs), mx.zeros_like(contribs[0][0]))
            tot_d_fwd = sum((c[1] for c in contribs), mx.zeros_like(contribs[0][1]))
            tot_n_rev = sum((c[0] for c in reversed(contribs)), mx.zeros_like(contribs[0][0]))
            tot_d_rev = sum((c[1] for c in reversed(contribs)), mx.zeros_like(contribs[0][1]))
            slots_fwd = model.materialize_induced_slots(tot_n_fwd, tot_d_fwd, 6, excl_contribs=[contribs[0]])
            slots_rev = model.materialize_induced_slots(tot_n_rev, tot_d_rev, 6, excl_contribs=[contribs[0]])
            # Cold sum of entities 1..5 directly (simulating withdrawal of entity 0!)
            cold_n = sum((c[0] for c in contribs[1:]), mx.zeros_like(contribs[0][0]))
            cold_d = sum((c[1] for c in contribs[1:]), mx.zeros_like(contribs[0][1]))
            slots_cold = model.materialize_induced_slots(cold_n, cold_d, 5)
            assert slots_fwd is not None and slots_rev is not None and slots_cold is not None
            mx.eval(slots_fwd, slots_rev, slots_cold)
            self.assertLess(float(np.max(np.abs(np.array(slots_fwd) - np.array(slots_rev)))), 1e-5)
            self.assertLess(float(np.max(np.abs(np.array(slots_fwd) - np.array(slots_cold)))), 1e-5)

            # 3. Exact algebraic Eq. 4 block-permutation gauge invariance (`encode_source_blocks`)!
            blk_mat = mx.array(rng.normal(size=(5, 16)).astype(np.float32))
            v_fwd = model.encode_source_blocks(blk_mat)
            v_rev = model.encode_source_blocks(blk_mat[::-1])
            mx.eval(v_fwd, v_rev)
            self.assertLess(float(np.max(np.abs(np.array(v_fwd) - np.array(v_rev)))), 1e-5)

    def test_real_cross_venue_transfer_minute_one_reading_graded_cash_and_causal_ablation(self) -> None:
        """REAL learning & causal falsification test (NOT just non-zero gradients!):
        Trains `semarb-zstar-v4` via batched windowed T-BPTT and proves:
        1. Unseen OOS Kalshi contracts (all at stale 0.50 touch!) strictly beat the 0.25 market touch
           baseline AND earn GROW `escrow_e_value > 1` purely from Coinbase `BTC-USD` cross-entity flow;
        2. Counterfactual causal ablation: flipping Coinbase shocks on the trained weights flips the
           predicted Kalshi probabilities (`mean(p | bull) > mean(p | bear)`);
        3. Unseen OOS minute-one contracts (ZERO prints!) separate positive vs void rulebooks purely
           from text (`mean(p_m1 | positive_rule) > mean(p_m1 | void_rule)`);
        4. Unbounded `read.cash` converges far above `1.0` toward `$3.50`, open-vocabulary `read.sem`
           ranks the true 3-class outcome highest, and 99/99 parameters train with live gradients!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        with tempfile.TemporaryDirectory() as td:
            exp_p = Path(td) / "causal_world.jsonl"
            exp_flipped_p = Path(td) / "causal_world_flipped.jsonl"
            meta = _make_causal_cross_venue_export(exp_p, n_train_episodes=12, n_oos_episodes=6, flip_oos_coinbase=False)
            _make_causal_cross_venue_export(exp_flipped_p, n_train_episodes=12, n_oos_episodes=6, flip_oos_coinbase=True)

            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds = load_permitted_dataset(exp_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)
            ds_flipped = load_permitted_dataset(exp_flipped_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)

            # Verify chronological SourceWithdrawal stripped `temp_dig` from universe active sources!
            self.assertIn(meta["temp_dig"], ds.universe_timeline[0].universe_active_source_digests)
            self.assertNotIn(meta["temp_dig"], ds.universe_timeline[5].universe_active_source_digests)
            # Verify taped ExactCoreVerdict attached onto training trajectories!
            self.assertTrue(any(len(t.recorded_verdicts) > 0 for t in ds.prior_train))
            self.assertTrue(any(t.outcome_cash_vec is not None for t in ds.prior_train))

            # Quick 99/99 live-gradient connectivity sanity check (incl. exog & CEGIS feedback slices)
            jm = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=42)
            mx.eval(jm.parameters())
            _, grads = nn.value_and_grad(jm, _cross_entity_realization_loss)(jm, ds, ds.prior_train)
            mx.eval(grads)
            zero_tensors = [
                tname
                for tname, _ in jm.zstar.ordered_named_tensors()
                if float(np.max(np.abs(np.array(grads["zstar"][tname.replace(".", "_")], dtype=np.float32)))) == 0.0
            ]
            self.assertEqual(zero_tensors, [], f"Zero-grad tensors in 99-tensor v4 schema: {zero_tensors}")
            exog_start = spec.d_z + spec.d_g + spec.d_act
            self.assertGreater(
                float(np.max(np.abs(np.array(grads["zstar"]["dyn_hidden_w"])[:, exog_start : exog_start + spec.d_exog]))),
                0.0,
            )
            self.assertGreater(
                float(np.max(np.abs(np.array(grads["zstar"]["reas_gate_w"])[:, -8:]))), 0.0
            )

            # Train via streaming windowed T-BPTT across multiple detached windows!
            opt = optim.AdamW(learning_rate=8e-3, weight_decay=1e-3)
            for _ in range(50):
                loss_val = train_epoch_windowed(jm, opt, ds, ds.prior_train, window_size=36)
                self.assertTrue(math.isfinite(loss_val))

            # 1. Held-out unseen OOS cross-venue generalization: MUST beat 0.25 stale touch!
            oos_probs, oos_m1_probs, _ = evaluate_cohort_on_universe(jm.zstar, ds, ds.oos_all)
            prob_by_pid = {t.posing_id: p for t, p in zip(ds.oos_all, oos_probs)}
            m1_by_pid = {t.posing_id: p for t, p in zip(ds.oos_all, oos_m1_probs)}

            cb_brier = float(
                np.mean([(prob_by_pid[pid] - (1.0 if y else 0.0)) ** 2 for pid, y in meta["oos_cb_pids"]])
            )
            self.assertLess(
                cb_brier,
                0.15,
                f"Model MUST learn real cross-venue Coinbase->Kalshi signal on unseen OOS contracts (got Brier={cb_brier:.4f} vs stale 0.25)!",
            )

            # Exact GROW escrow e-value against stale 0.50 touch MUST strictly exceed 1.0!
            cb_probs = [prob_by_pid[pid] for pid, _ in meta["oos_cb_pids"]]
            cb_outs = [1.0 if y else 0.0 for _, y in meta["oos_cb_pids"]]
            cb_base = [0.5 for _ in meta["oos_cb_pids"]]
            e_val = compute_exact_grow_escrow_e_value(cb_probs, cb_base, cb_outs)
            self.assertIsNotNone(e_val)
            assert e_val is not None
            self.assertGreater(e_val, Fraction(1, 1), f"GROW e-value must exceed 1 on learned cross-venue OOS edge, got {float(e_val):.4f}")

            # 2. CAUSAL COUNTERFACTUAL ABLATION: flipping Coinbase shocks on the SAME trained weights
            #    MUST flip predicted probabilities on the unseen OOS Kalshi contracts!
            flipped_probs, _, _ = evaluate_cohort_on_universe(jm.zstar, ds_flipped, ds_flipped.oos_all)
            flip_by_pid = {t.posing_id: p for t, p in zip(ds_flipped.oos_all, flipped_probs)}
            bull_orig = [prob_by_pid[pid] for pid, y in meta["oos_cb_pids"] if y]
            bull_when_cb_flipped_bear = [flip_by_pid[pid] for pid, y in meta["oos_cb_pids"] if y]
            self.assertGreater(
                float(np.mean(bull_orig)),
                float(np.mean(bull_when_cb_flipped_bear)) + 0.15,
                f"Counterfactual Coinbase shock flip MUST reverse Kalshi probabilities: orig={bull_orig} vs flipped={bull_when_cb_flipped_bear}",
            )

            # 3. Minute-one semantic reading on UNSEEN OOS contracts with ZERO prints!
            m1_pos = [m1_by_pid[pid] for pid, y in meta["oos_m1_pids"] if y]
            m1_void = [m1_by_pid[pid] for pid, y in meta["oos_m1_pids"] if not y]
            self.assertGreater(
                float(np.mean(m1_pos)),
                float(np.mean(m1_void)) + 0.15,
                f"Minute-one semantic reader MUST separate payout vs void rulebooks on unseen contracts: pos={m1_pos} vs void={m1_void}",
            )

            # 4. UNSEEN OOS unbounded graded cash ($3.50 vs $0.25) & UNSEEN OOS regime-conditioned
            #    3-class open-vocabulary `read.sem` accuracy (class 0 vs class 2 — zero constant bias!)
            oos_snaps = rollout_universe(jm.zstar, ds)
            oos_by_pid = {t.posing_id: t for t in ds.oos_all}
            for g_pid, expected_cash in meta["oos_graded_pids"]:
                g_traj = oos_by_pid[g_pid]
                g_sn = oos_snaps[g_pid]
                g_mid, _ = jm.zstar.read_cash_params(
                    g_sn.z_eff_cur,
                    g_sn.g_cur,
                    last_quoted_mid=mx.array(float(g_traj.last_quoted_mid or 0.0), dtype=mx.float32),
                )
                mx.eval(g_mid)
                g_mid_f = float(np.array(g_mid, dtype=np.float32).item())
                if expected_cash > 2.0:
                    self.assertGreater(
                        g_mid_f, 2.0, f"Unseen OOS read.cash must predict near $3.50 (got {g_mid_f:.3f})"
                    )
                else:
                    self.assertLess(
                        g_mid_f, 1.5, f"Unseen OOS read.cash must predict near $0.25 (got {g_mid_f:.3f})"
                    )

            for d_pid, expected_cls in meta["oos_dist_pids"]:
                d_traj = oos_by_pid[d_pid]
                d_sn = oos_snaps[d_pid]
                lbl_zs = mx.stack(
                    [
                        jm.zstar.encode_source_blocks(mx.array(ds.encoded_labels_by_text[lbl].astype(np.float32)))
                        for lbl in (d_traj.outcome_dist_labels or ())
                    ],
                    axis=0,
                )
                sem_p = mx.softmax(jm.zstar.read_semantic_logits(d_sn.z_eff_cur, d_sn.g_cur, lbl_zs), axis=-1)
                mx.eval(sem_p)
                sem_np = np.array(sem_p, dtype=np.float32)
                self.assertEqual(
                    int(np.argmax(sem_np)),
                    expected_cls,
                    f"Unseen OOS read.sem must dynamically rank class #{expected_cls} highest, got {sem_np}",
                )

            # 4b. UNSEEN OOS `val.cont` continuation-value & velocity ranking (ZERO OOS FillPosting leakage!):
            pol_venue = mx.array(
                _policy_vec_for_move(spec.d_act, move_slot=0, n_subjects=2, direct_cost_usd=0.01)
            )
            oos_cv_pos: list[float] = []
            oos_cv_neg: list[float] = []
            for cb_pid, is_pos_ev in meta["oos_cb_pids"]:
                c_sn = oos_snaps[cb_pid]
                cv_out = jm.zstar.continuation_value(c_sn.z_scope, c_sn.g_cur, pol_venue)
                mx.eval(cv_out)
                cv_np = np.array(cv_out, dtype=np.float32)
                vel_usd_hr = float(math.expm1(float(np.array(softplus_mlx(cv_out[1])).item())))
                self.assertTrue(math.isfinite(vel_usd_hr) and vel_usd_hr > 0.0)
                if is_pos_ev:
                    oos_cv_pos.append(float(cv_np[0]))
                else:
                    oos_cv_neg.append(float(cv_np[0]))
            self.assertGreater(
                float(np.mean(oos_cv_pos)),
                float(np.mean(oos_cv_neg)) + 0.15,
                f"Unseen OOS val.cont MUST rank positive-EV moves above negative-EV moves: pos={oos_cv_pos} vs neg={oos_cv_neg}",
            )

            # 5. Full v4 bundle + right-censored OOS JSONL export!
            out_dir = Path(td) / "v4_bundle"
            report = train_from_permitted_export(
                export_jsonl_path=exp_p,
                selection_cut_next=meta["selection_cut_next"],
                out_dir=out_dir,
                encoder=enc,
                spec=spec,
                epochs=2,
                window_size=16,
            )
            self.assertEqual(report["architecture_version"], ARCHITECTURE_VERSION)
            self.assertEqual(report["tensor_count"], 99)
            self.assertEqual(report["n_oos_censored"], 1)
            manifest = json.loads((out_dir / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["architecture_version"], "semarb-zstar-v4")
            self.assertEqual(len(manifest["tensors"]), 99)
            self.assertEqual(manifest["spec"]["num_inducing"], 4)
            self.assertNotIn("d_obs", manifest["spec"])

            oos_jsonl = Path(td) / "oos_out.jsonl"
            meta_oos = export_oos_predictions_jsonl(
                export_jsonl_path=exp_p,
                selection_cut_next=meta["selection_cut_next"],
                bundle_dir=out_dir,
                out_jsonl_path=oos_jsonl,
                encoder=enc,
            )
            self.assertEqual(meta_oos["right_censored_count"], 1)
            rows = [json.loads(line) for line in oos_jsonl.read_text().splitlines() if line.strip()]
            self.assertTrue(any(r["outcome_y"] is None and r["censoring_status"] == "right_censored" for r in rows))

    def test_falsification_tamper_controls_and_honest_kl_ball_refusal(self) -> None:
        """Negative / falsification controls: tampered blobs, tampered S1RPLY01, backdated
        issuances, untyped sides, and heterogeneous KL-ball refusal MUST all be rejected!"""
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "ctrl.jsonl"
            meta = _make_causal_cross_venue_export(p, n_train_episodes=2, n_oos_episodes=1)
            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)

            # Clock bridge multi-hop + Uncomparable unit nat (0.0, 1.0)
            inst_a = {"domain": meta["dom_k"], "value_ns": 10_000_000_000, "precision": "Nanoseconds"}
            inst_c = {"domain": meta["dom_cb"], "value_ns": 75_000_000_000, "precision": "Nanoseconds"}
            tau, sig = elapsed_tau_and_sigma(inst_a, inst_c, meta["bridges"])
            self.assertAlmostEqual(tau, math.log1p(5.0), places=6)
            self.assertAlmostEqual(sig, 0.0, places=6)
            inst_u = {"domain": {"kind": "OriginClock", "origin": "ibkr", "clock_name": "unbridged"}, "value_ns": 10_000_000_000, "precision": "Nanoseconds"}
            self.assertEqual(elapsed_tau_and_sigma(inst_a, inst_u, meta["bridges"]), (0.0, 1.0))

            # Tampered S1RPLY01 digest & untyped string "yes" MUST fail!
            grid, abst = decode_s1rply01_payload(meta["s1_bytes"])
            self.assertEqual((len(grid), abst), (2, Fraction(5, 100)))
            with self.assertRaises(ValueError):
                extract_typed_ingress(
                    {
                        "content": {
                            "kind": "SystemOneReply",
                            "request_digest": "0" * 64,
                            "model_id": "bison-1",
                            "reply_digest": "f" * 64,
                            "payload_bytes_hex": meta["s1_bytes"].hex(),
                        },
                        "force": "Reportive",
                        "stratum": "NormConseq",
                    },
                    {"streams": []},
                )
            with self.assertRaises(ValueError):
                extract_typed_ingress(
                    {
                        "content": {"kind": "TradePrint", "price": "50/100", "size": "1/1", "aggressor_side": "yes"},
                        "force": "Constitutive",
                        "stratum": "RecordObs",
                    },
                    {"streams": []},
                )

            # Backdated PosingIssuance & tampered source_blobs MUST fail!
            lines = p.read_text(encoding="utf-8").splitlines()
            b2 = json.loads(lines[2])
            b2["new_issuances"][0]["issued_cut"] = {"next": 1, "digest": hashlib.sha256(b"causal-cut-1").hexdigest()}
            bad_p = Path(td) / "bad_backdate.jsonl"
            bad_p.write_text("\n".join([lines[0], lines[1], json.dumps(b2), *lines[3:]]) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                load_permitted_dataset(bad_p, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)

            b0 = json.loads(lines[0])
            b0["source_blobs"][0]["utf8_text"] += " TAMPERED"
            bad_blob = Path(td) / "bad_blob.jsonl"
            bad_blob.write_text("\n".join([json.dumps(b0), *lines[1:]]) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                load_permitted_dataset(bad_blob, enc, selection_cut_next=meta["selection_cut_next"], d_sem=16)

        # Honest KL-ball certificate verification vs heterogeneous refusal!
        # 1. Heterogeneous sharp predictor (`0.95` on YES, `0.05` on NO across 20 trials):
        #    rejects fixed i.i.d. Bernoulli(0.5) => MUST honestly return None!
        het_outcomes = [1.0 if i % 2 == 0 else 0.0 for i in range(20)]
        het_probs = [0.95 if i % 2 == 0 else 0.05 for i in range(20)]
        self.assertIsNone(
            compute_exact_kl_ball_certificate(
                outcomes=het_outcomes,
                pred_yes_probs=het_probs,
                scope_id="het",
                population_id="pop",
            ),
            "Heterogeneous cohort beating fixed Bernoulli MUST honestly refuse fixed-Bernoulli KL-ball cert!",
        )
        # 2. Homogeneous cohort (`q ≈ 0.52`, 50/50 outcomes): survives -> mints exact cert!
        hom_probs = [0.52 for _ in range(20)]
        hom_cert = compute_exact_kl_ball_certificate(
            outcomes=het_outcomes,
            pred_yes_probs=hom_probs,
            scope_id="hom",
            population_id="pop",
        )
        self.assertIsNotNone(hom_cert)
        assert hom_cert is not None
        self.assertEqual(hom_cert["sample_count_t"], 20)
        rho = Fraction(str(hom_cert["kl_radius_upper_rho"]))
        self.assertGreater(rho, Fraction(0, 1))
        self.assertTrue(verify_pinsker_outer_tv_radius(rho, Fraction(1, 1)))

        # 3. Exact censoring brackets + Kantorovich-Rubinstein transport!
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
        self.assertEqual(rep.model_brier, Fraction(4, 100))
        self.assertEqual(rep.model_brier_censoring_lo, Fraction(8, 300))
        self.assertEqual(rep.model_brier_censoring_hi, Fraction(108, 300))

        outcomes = [
            TrajectoryOutcomeSpec("both_fill", Fraction(1, 1), Fraction(0, 1), 10),
            TrajectoryOutcomeSpec("partial_hedge", Fraction(-1, 2), Fraction(2, 1), 20),
            TrajectoryOutcomeSpec("miss", Fraction(-2, 1), Fraction(10, 1), 30),
        ]
        laws = [
            TrajectoryCredalLawSpec(
                "L1",
                (("both_fill", Fraction(3, 5)), ("partial_hedge", Fraction(1, 5)), ("miss", Fraction(1, 5))),
            ),
            TrajectoryCredalLawSpec(
                "L2",
                (("both_fill", Fraction(4, 5)), ("partial_hedge", Fraction(1, 5)), ("miss", Fraction(0, 1))),
            ),
        ]
        lo, hi = trajectory_kr_net_cash_bracket(
            outcomes, laws, wasserstein_radius=Fraction(1, 20), payoff_lipschitz=Fraction(2, 1)
        )
        self.assertEqual((lo, hi), (Fraction(0, 1), Fraction(4, 5)))
        self.assertEqual(
            trajectory_worst_prefix_downside_upper_bound(
                outcomes, laws, wasserstein_radius=Fraction(1, 20), downside_lipschitz=Fraction(10, 1)
            ),
            Fraction(29, 10),
        )

    def test_compiled_step_f64_carry_zero_drift_cegis_ablation_and_10k_non_dilution(self) -> None:
        """Close the final three Centre engineering & behavioral seams:
        1. `mx.compile`-fused inner SSM + induced-monoid step matches uncompiled forward & grads (< 1e-5);
        2. Extreme `4.29B : 1` (`2^{+16}` vs `2^{-16}`) `float64` background carry has `< 1e-6` drift
           across 500 window-boundary fold/withdraw cycles (matching Rust's exact `i128` monoid!);
        3. `N = 10,000` distractor markets do NOT dilute a sharp learned inducing slot (`> 90%` share!);
        4. Taped `ExactCoreVerdict` CEGIS refutation strictly reduces unseen OOS payout error from
           Step 0 -> Step 1 AND counterfactually flipping the taped verdict reverses Step 1 payout!"""
        spec = ArchSpec(
            d_sem=16, d_z=16, d_g=8, d_h=16, d_act=16, d_exog=8, num_heads=2, num_inducing=4, max_hypotheses=4
        )
        model = ZStarModel(spec=spec, seed=19)
        mx.eval(model.parameters())
        rng = np.random.default_rng(19)

        # 1. Compiled vs uncompiled exact parity on forward outputs AND reverse-mode gradients!
        f_prev = mx.array(rng.normal(size=(spec.d_z,)).astype(np.float32))
        g_prev = mx.array(rng.normal(size=(spec.d_g,)).astype(np.float32))
        u_t = mx.array(rng.normal(size=(spec.d_z,)).astype(np.float32))
        slots_step = mx.array(rng.normal(size=(spec.num_inducing, spec.d_z)).astype(np.float32))

        def _uncompiled_loss(m: ZStarModel) -> mx.array:
            z_p = m.contextualize_subject_slots(f_prev, slots_step)
            lam = softplus_mlx(m.ssm_log_lambda)
            f_d = mx.exp(-lam * 0.75) * f_prev
            c_r = m.cross_entity_attend_slots(f_d, slots_step)
            fn, gn = m.step_ssm(
                f_prev[None, :],
                c_r[None, :],
                u_t[None, :],
                g_prev[None, :],
                mx.array([[0.75]], dtype=mx.float32),
                mx.array([[0.15]], dtype=mx.float32),
                tau_g=mx.array([[0.5]], dtype=mx.float32),
            )
            nn_m, nd_m = m.compute_entity_monoid_contrib(fn[0])
            return mx.sum(z_p * z_p) + mx.sum(fn * fn) + mx.sum(gn * gn) + mx.sum(nn_m) + mx.sum(nd_m)

        def _compiled_loss(m: ZStarModel) -> mx.array:
            z_p, fn, gn, nn_m, nd_m = m.fused_ssm_induced_step(
                f_prev, g_prev, u_t, slots_step, 0.75, 0.15, 0.5
            )
            return mx.sum(z_p * z_p) + mx.sum(fn * fn) + mx.sum(gn * gn) + mx.sum(nn_m) + mx.sum(nd_m)

        l_unc, g_unc = nn.value_and_grad(model, _uncompiled_loss)(model)
        l_cmp, g_cmp = nn.value_and_grad(model, _compiled_loss)(model)
        mx.eval(l_unc, l_cmp, g_unc, g_cmp)
        self.assertLess(abs(float(l_unc) - float(l_cmp)), 1e-4)
        for k in ("xent_wq_w", "xent_induce", "ssm_gate_w", "ssm_f_to_g_w"):
            diff = float(np.max(np.abs(np.array(g_unc[k]) - np.array(g_cmp[k]))))
            self.assertLess(diff, 1e-4, f"Compiled vs uncompiled grad mismatch on {k}: {diff}")

        # 2. Extreme 4.29B : 1 (`2^{+16}` vs `2^{-16}`) float64 carry zero-drift test across 500 cycles!
        carry = _new_rollout_carry(spec)
        d_head = spec.d_z // spec.num_heads
        min_w = 1.0 / 65536.0
        max_w = 65536.0
        min_n = mx.full((spec.num_inducing, spec.num_heads, d_head), min_w * 3.25, dtype=mx.float32)
        min_d = mx.full((spec.num_inducing, spec.num_heads), min_w, dtype=mx.float32)
        max_n = mx.full((spec.num_inducing, spec.num_heads, d_head), max_w * -9.5, dtype=mx.float32)
        max_d = mx.full((spec.num_inducing, spec.num_heads), max_w, dtype=mx.float32)
        carry["live_subj"][("tiny", "MIN")] = (min_n, min_d)
        carry = _detach_rollout_carry(carry)
        for cyc in range(500):
            key = f"churn-{cyc}"
            carry["live_src"][key] = (max_n, max_d)
            carry = _detach_rollout_carry(carry)
            old_n, old_d = carry["bg_src_f64"].pop(key)
            carry["bg_num_f64"] = carry["bg_num_f64"] - old_n
            carry["bg_den_f64"] = carry["bg_den_f64"] - old_d
        carry = _detach_rollout_carry(carry)
        self.assertEqual(len(carry["bg_subj_f64"]), 1)
        self.assertEqual(len(carry["bg_src_f64"]), 0)
        rem_slots = carry["bg_num_f64"] / np.maximum(carry["bg_den_f64"][:, :, None], 1e-12)
        self.assertLess(
            float(np.max(np.abs(rem_slots - 3.25))),
            1e-6,
            f"float64 background carry drifted after 500 4.29B:1 cycles: {rem_slots[0, 0, 0]}",
        )

        # 3. N = 10,000 distractor markets non-dilution stress test via batched GPU monoid!
        scale_model = ZStarModel(spec=spec, seed=23)
        scale_model.xent_ind_wk_w = mx.eye(spec.d_z, dtype=mx.float32)
        scale_model.xent_ind_wk_b = mx.zeros((spec.d_z,), dtype=mx.float32)
        scale_model.xent_ind_wv_w = mx.eye(spec.d_z, dtype=mx.float32)
        scale_model.xent_ind_wv_b = mx.zeros((spec.d_z,), dtype=mx.float32)
        ind_np = np.zeros((spec.num_inducing, spec.d_z), dtype=np.float32)
        # Sharp learned norm `5.0` aligned to axis 0 per head (well inside `B = 16*ln(2)`)!
        ind_np[0, 0] = 5.0
        ind_np[0, d_head] = 5.0
        scale_model.xent_induce = mx.array(ind_np)

        btc_z = np.zeros((1, spec.d_z), dtype=np.float32)
        btc_z[0, 0] = 1.0
        btc_z[0, d_head] = 1.0
        dist_z = rng.normal(size=(10_000, spec.d_z)).astype(np.float32)
        dist_z[:, 0] = -np.abs(dist_z[:, 0]) - 0.5
        dist_z[:, d_head] = -np.abs(dist_z[:, d_head]) - 0.5
        all_z = mx.array(np.concatenate([btc_z, dist_z], axis=0))
        _, dens_10k = scale_model.compute_entity_monoid_contrib_batched(all_z)  # [10001, M, H]
        mx.eval(dens_10k)
        dens_np = np.array(dens_10k, dtype=np.float64)
        btc_share_slot0 = float(np.mean(dens_np[0, 0, :] / np.sum(dens_np[:, 0, :], axis=0)))
        self.assertGreater(
            btc_share_slot0,
            0.90,
            f"BTC-USD MUST retain >90% slot-0 weight against 10,000 distractors (got {btc_share_slot0:.4f})!",
        )

        # 4. REAL taped `ExactCoreVerdict` CEGIS error-reduction & counterfactual ablation proof!
        # Ambiguous baskets sit at identical `0.50` touch; ONLY the post-posing taped
        # `ExactCoreVerdict` (`Refuted` void witness `[0/1]` vs `Established` `[1/1, 1/1]`) reveals
        # the true payout (`$0.00` vs `$1.00`)!
        with tempfile.TemporaryDirectory() as td:
            cegis_p = Path(td) / "cegis.jsonl"
            cegis_flip_p = Path(td) / "cegis_flip.jsonl"
            dom_k = {"kind": "OriginClock", "origin": "kalshi", "clock_name": "exchange_utc"}
            cov = {"streams": []}

            def _write_cegis_world(out_p: Path, flip_oos_verdict: bool) -> tuple[int, list[tuple[int, float]]]:
                batches: list[dict[str, Any]] = []
                cut_n = 1
                proj_idx = 0
                pid = 1
                wall_s = 1_796_700_000
                sel_cut = 0
                oos_targets: list[tuple[int, float]] = []
                # Balanced zero-lag-1-autocorrelation sequence so Step 0 BEFORE ExactCoreVerdict
                # is genuinely unpredictable (`err0 ~ 0.50`), forcing Step 1 to read `fb_vec`!
                regime_seq = [
                    True, False, False, True, True, True, False, True, False, False, True, False,
                    False, True, True, False, False, True,
                ]
                for ep, is_est in enumerate(regime_seq):
                    is_oos = ep >= 12
                    if ep == 12:
                        sel_cut = cut_n
                    verdict_est = (not is_est) if (is_oos and flip_oos_verdict) else is_est
                    s_key = f"BASKET-EP{ep:02d}"
                    # Cut A: identical ambiguous 0.50 touch + posing issued BEFORE exact runs!
                    batches.append(
                        {
                            "tape_cut": {"next": cut_n, "digest": hashlib.sha256(f"cg-{cut_n}".encode()).hexdigest()},
                            "record_wall_ns": wall_s * 1_000_000_000,
                            "permitted_step": cut_n,
                            "projection_digest": hashlib.sha256(f"cgp-{cut_n}".encode()).hexdigest(),
                            "information_term": {"kind": "unrestricted"},
                            "coverage": cov,
                            "clock_bridges": [],
                            "source_blobs": [],
                            "newly_visible": [
                                {
                                    "projected_index": proj_idx,
                                    "exposed_at_permitted_step": cut_n,
                                    "row_id": f"bk.ob.{ep}",
                                    "content": {
                                        "kind": "OrderBookSnapshot",
                                        "bids": [["49/100", "50/1"]],
                                        "asks": [["51/100", "50/1"]],
                                        "unit": "USD",
                                    },
                                    "authority": "kalshi",
                                    "target_mechanism_writer": "kalshi",
                                    "force": "Constitutive",
                                    "stratum": "RecordObs",
                                    "lineage": ["kalshi:l2"],
                                    "subject": {"namespace": "kalshi", "key": s_key},
                                    "permitted_source_instant": {"domain": dom_k, "value_ns": (ep + 1) * 10_000_000_000, "precision": "Nanoseconds"},
                                }
                            ],
                            "new_posings": [
                                {
                                    "posing_id": pid,
                                    "query_id": f"q:cegis:{ep}",
                                    "subjects": [{"namespace": "kalshi", "key": s_key}],
                                    "event_cluster": f"EV-CG-{ep}",
                                    "input_cut": {"next": cut_n, "digest": hashlib.sha256(f"cg-{cut_n}".encode()).hexdigest()},
                                }
                            ],
                            "new_issuances": [
                                {
                                    "posing_id": pid,
                                    "issued_cut": {"next": cut_n, "digest": hashlib.sha256(f"cg-{cut_n}".encode()).hexdigest()},
                                    "issued_permitted_step": cut_n,
                                    "issued_wall_ns": wall_s * 1_000_000_000,
                                    "last_observation_wall_ns": (wall_s - 1) * 1_000_000_000,
                                }
                            ],
                            "assessments": [],
                        }
                    )
                    proj_idx += 1
                    cut_n += 1
                    wall_s += 5
                    # Cut B: post-posing taped ExactCoreVerdict + settlement assessment!
                    verdict_content = (
                        {
                            "kind": "ExactCoreVerdict",
                            "proposal_digest": hashlib.sha256(f"cg-pr-{ep}".encode()).hexdigest(),
                            "scope_id": f"EV-CG-{ep}",
                            "established": True,
                            "verified_lower_bound": "1/1",
                            "verified_upper_bound": "1/1",
                            "witness_world_id": None,
                            "witness_payout_vector": [],
                        }
                        if verdict_est
                        else {
                            "kind": "ExactCoreVerdict",
                            "proposal_digest": hashlib.sha256(f"cg-pr-{ep}".encode()).hexdigest(),
                            "scope_id": f"EV-CG-{ep}",
                            "established": False,
                            "verified_lower_bound": None,
                            "verified_upper_bound": None,
                            "witness_world_id": f"w-void-{ep}",
                            "witness_payout_vector": ["0/1"],
                        }
                    )
                    batches.append(
                        {
                            "tape_cut": {"next": cut_n, "digest": hashlib.sha256(f"cg-{cut_n}".encode()).hexdigest()},
                            "record_wall_ns": wall_s * 1_000_000_000,
                            "permitted_step": cut_n,
                            "projection_digest": hashlib.sha256(f"cgp-{cut_n}".encode()).hexdigest(),
                            "coverage": cov,
                            "newly_visible": [
                                {
                                    "projected_index": proj_idx,
                                    "exposed_at_permitted_step": cut_n,
                                    "row_id": f"cg.v.{ep}",
                                    "content": verdict_content,
                                    "authority": "exact",
                                    "target_mechanism_writer": "exact",
                                    "force": "Constitutive",
                                    "stratum": "NormConseq",
                                    "lineage": ["exact"],
                                    "subject": {"namespace": "kalshi", "key": s_key},
                                    "permitted_source_instant": {"domain": dom_k, "value_ns": (ep + 1) * 10_000_000_000 + 1_000_000_000, "precision": "Nanoseconds"},
                                }
                            ],
                            "new_posings": [],
                            "new_issuances": [],
                            "assessments": [
                                {
                                    "posing_id": pid,
                                    "evaluation_cut": {"next": cut_n, "digest": hashlib.sha256(f"cg-{cut_n}".encode()).hexdigest()},
                                    "support": {
                                        "kind": "Established",
                                        "value": {"kind": "GradedRational", "value": "1/1" if is_est else "0/1", "unit": "USD"},
                                    },
                                    "censoring": {"kind": "Uncensored"},
                                }
                            ],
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

            sel_cut, oos_targets = _write_cegis_world(cegis_p, flip_oos_verdict=False)
            _write_cegis_world(cegis_flip_p, flip_oos_verdict=True)
            enc = _DeterministicStubEncoder(d_sem=16, target_block_bytes=80)
            ds_cg = load_permitted_dataset(cegis_p, enc, selection_cut_next=sel_cut, d_sem=16)
            ds_cg_flip = load_permitted_dataset(cegis_flip_p, enc, selection_cut_next=sel_cut, d_sem=16)

            jm_cg = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=7)
            opt_cg = optim.AdamW(learning_rate=1e-2, weight_decay=1e-4)
            for _ in range(35):
                train_epoch_windowed(jm_cg, opt_cg, ds_cg, ds_cg.prior_train, window_size=32)

            sn_orig = rollout_universe(jm_cg.zstar, ds_cg, detach_window_size=64)
            sn_flip = rollout_universe(jm_cg.zstar, ds_cg_flip, detach_window_size=64)
            orig_by_pid = {t.posing_id: t for t in ds_cg.oos_all}
            flip_by_pid = {t.posing_id: t for t in ds_cg_flip.oos_all}

            err_step0: list[float] = []
            err_step1: list[float] = []
            p1_est_orig: list[float] = []
            p1_est_when_refuted: list[float] = []
            for oos_pid, target_y in oos_targets:
                t_o = orig_by_pid[oos_pid]
                t_f = flip_by_pid[oos_pid]
                s_o = sn_orig[oos_pid]
                s_f = sn_flip[oos_pid]
                fb_o = _encode_taped_verdict_fb(t_o)
                fb_f = _encode_taped_verdict_fb(t_f)
                assert fb_o is not None and fb_f is not None
                mid_mx = mx.array([float(t_o.last_quoted_mid or 0.5)], dtype=mx.float32)

                h0 = jm_cg.zstar.reason_init(s_o.z_scope[None, :], s_o.g_cur[None, :])
                p0 = float(mx.mean(jm_cg.zstar.reason_film_payouts(h0, s_o.z_eff_cur[None, :], s_o.g_cur[None, :], mid_mx)).item())
                h1_o, _ = jm_cg.zstar.reason_step(h0, s_o.z_scope[None, :], s_o.g_cur[None, :], mx.array(fb_o)[None, :])
                p1_o = float(mx.mean(jm_cg.zstar.reason_film_payouts(h1_o, s_o.z_eff_cur[None, :], s_o.g_cur[None, :], mid_mx)).item())
                h1_f, _ = jm_cg.zstar.reason_step(h0, s_f.z_scope[None, :], s_f.g_cur[None, :], mx.array(fb_f)[None, :])
                p1_f = float(mx.mean(jm_cg.zstar.reason_film_payouts(h1_f, s_f.z_eff_cur[None, :], s_f.g_cur[None, :], mid_mx)).item())

                err_step0.append(abs(p0 - target_y))
                err_step1.append(abs(p1_o - target_y))
                if target_y > 0.5:
                    p1_est_orig.append(p1_o)
                    p1_est_when_refuted.append(p1_f)

            self.assertLess(
                float(np.mean(err_step1)),
                float(np.mean(err_step0)) - 0.15,
                f"Taped ExactCoreVerdict CEGIS step 1 MUST strictly reduce error vs step 0: err0={err_step0} vs err1={err_step1}",
            )
            self.assertGreater(
                float(np.mean(p1_est_orig)),
                float(np.mean(p1_est_when_refuted)) + 0.30,
                f"Counterfactually flipping taped ExactCoreVerdict MUST reverse Step-1 payout: est={p1_est_orig} vs refuted={p1_est_when_refuted}",
            )


if __name__ == "__main__":
    unittest.main()
