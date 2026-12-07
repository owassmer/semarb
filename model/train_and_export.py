r"""Apple Silicon Metal GPU (`mlx`) batched cross-entity streaming co-trainer & exporter over
authenticated `semarb-permitted-v5` `.jsonl` and framed `.jsonl.zst` streams from
`rust/dataset/src/export.rs`.

Canonical kernel-native **`semarb-zstar-v5`** (109 gauge-free tensors) invariants:
1. **Batched Metal GPU Windowed Ingress across ALL 8 Orthogonal Families (`_precompute_window_ingress`):**
   - Variable-length set encoders: `venue_book` (7), `venue_flow` (8), `power` (16),
     `corpus_parties` (8), `exact_core` (5);
   - Fixed-dim vector encoders: `publisher` (10), `keeper_rail` (16);
   - Orthogonal `enc.prov` FiLM modulation (10) in one batched GPU launch (`< 1e-5` parity vs Rust!).
2. **Minute-One Algebraic Leg Incidence (`init.leg_proj`, `init.leg_q`, `init.w1`):**
   Initializes multi-leg agreements/combos (`Parties::Begun.spec.legs`, `Venue::ListingTerms.legs`,
   `Power::Amend.updated_legs`) by attending over BOTH `constituting_source` blocks AND live
   contextualized constituent leg states `{(sign_i, ln(1+ratio_i), z_{leg_i})}` at $t = 0$!
3. **Zero-Drift Dual-Precision `InducedUniverseBank` + `mx.compile`-Fused Step Kernel:**
   Exact 53-bit `np.float64` background universe + purely additive live in-window tensors
   (zero `float32` subtraction drift across 50M+ frames!) paired with `mx.compile`-fused SSM +
   learned-sharpness induced-monoid stepping ($B = 16\ln 2$, `4.29B : 1` dynamic selectivity).
4. **Bounded-Memory Streaming T-BPTT (`train_epoch_streaming` & `rollout_universe_streaming`):**
   Streams framed `.jsonl.zst` directly from disk via `iter_timeline_windows` in constant
   $O(\text{active entities} + \text{window\_size})$ RAM for 42M-frame multi-venue tapes!
5. **Strictly Proper Nonnegative CRPS + Exact Unit Inverse-Gamma(1, 1) MAP Weighting + Arbitrary-Precision `Q` Digest:**
   Laplace CRPS (`read.cash`) + Gaussian CRPS (`dyn.*`) + `log1p` velocity + GROW `escrow_e_value` +
   observation-verified `LikelihoodKlBallCertificate` hashed bit-for-bit identically to
   `rust/dataset/src/num_util.rs::hash_q` (arbitrary-precision 64-bit little-endian limbs!).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import struct
import time
from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import mlx.core as mx
import mlx.nn as nn
import mlx.optimizers as optim
import numpy as np

from model.architecture import ARCHITECTURE_VERSION, ArchSpec, ZStarModel, softplus_mlx
from model.calibration import (
    ProperScoreOosReport,
    compute_exact_grow_escrow_e_value,
    compute_exact_kl_ball_certificate,
    compute_proper_score_report,
)
from model.permitted_dataset import (
    EntityKeyTuple,
    LegIncidenceSpec,
    PermittedDataset,
    PermittedTrajectory,
    SemanticEncoderLike,
    UniverseTimelineStep,
    extract_typed_ingress,
    iter_timeline_windows,
    load_permitted_dataset,
)
from model.semantic_blocks import BgeSemanticBlockEncoder

DEFAULT_OUT_DIR = Path(__file__).resolve().parent / "artifacts/first_real_bundle"
NUM_TASKS = 9


class TaskUncertaintyWeights(nn.Module):
    """Exact unit Inverse-Gamma(1, 1) Bayesian MAP homoscedastic multi-task weighting over strictly
    nonnegative proper losses `L_k >= 0`:

        sum_k [ 0.5 * exp(-s_k) * (L_k + 1) + 0.5 * s_k - 0.5 ] >= sum_k 0.5 * ln(1 + L_k) >= 0

    ZERO arbitrary thresholds, ZERO hand-tuned scalar weights, globally strictly convex in `s_k`
    with unique finite optimum `s_k* = ln(1 + L_k) >= 0` (weight `1 / (1 + L_k) in (0, 1]`), so
    masked, satisfied-hinge, or noiseless zero losses NEVER diverge to `s_k -> -inf`!"""

    def __init__(self, num_tasks: int = NUM_TASKS) -> None:
        super().__init__()
        self.log_vars = mx.zeros((num_tasks,), dtype=mx.float32)

    def combine(self, task_losses: list[mx.array]) -> mx.array:
        total = mx.array(0.0, dtype=mx.float32)
        zero = mx.array(0.0, dtype=mx.float32)
        for idx, loss_k in enumerate(task_losses):
            s_k = self.log_vars[idx]
            term = 0.5 * mx.exp(-s_k) * (loss_k + 1.0) + 0.5 * s_k - 0.5
            total = total + mx.where(loss_k > 0.0, term, zero)
        return total


class JointTrainingModule(nn.Module):
    """Pairs canonical 109-tensor gauge-free `semarb-zstar-v5` `ZStarModel` with learned
    `TaskUncertaintyWeights` (only `ZStarModel`'s 109 canonical tensors are exported into `WeightBundle`!)."""

    def __init__(self, spec: ArchSpec = ArchSpec(), num_tasks: int = NUM_TASKS, seed: int = 42) -> None:
        super().__init__()
        self.zstar = ZStarModel(spec=spec, seed=seed)
        self.task_weights = TaskUncertaintyWeights(num_tasks=num_tasks)


@dataclass
class PosingRolloutSnapshot:
    posing_id: int
    s_vec: mx.array  # `[d_z]`
    s_vec_rev: mx.array  # `[d_z]` for exact Eq. 4 block-permutation gauge invariance
    z_eff_0: mx.array  # `[d_z]` live contextualized minute-one latent (source + leg incidence!)
    g_0: mx.array  # `[d_g]`
    z_eff_cur: mx.array  # `[d_z]` live contextualized current latent
    all_subject_z_effs: tuple[mx.array, ...]  # contextualized latent for every leg in `all_entity_keys`
    z_scope: mx.array  # `[d_z]` attention-pooled multi-subject latent
    g_cur: mx.array  # `[d_g]`
    z_eff_prev: mx.array  # `[d_z]` contextualized latent before most recent step
    g_prev: mx.array  # `[d_g]`
    delta_g_exog: mx.array  # `[d_exog]` real concurrent cross-entity shock from other entities
    last_tau: mx.array  # `[1]`


def _project_exog_shock(delta_g: mx.array, d_exog: int) -> mx.array:
    d_g = int(delta_g.shape[-1])
    if d_g == d_exog:
        return delta_g
    if d_g > d_exog:
        return delta_g[:d_exog]
    return mx.concatenate([delta_g, mx.zeros((d_exog - d_g,), dtype=mx.float32)], axis=-1)


def _new_rollout_carry(spec: ArchSpec) -> dict[str, Any]:
    """Initialize a zero-drift dual-precision universe carry keyed by opaque `EntityKeyTuple`."""
    d_head = spec.d_z // spec.num_heads
    return {
        "g_cur": mx.zeros((spec.d_g,), dtype=mx.float32),
        "subject_states": {},
        "bg_num_f64": np.zeros((spec.num_inducing, spec.num_heads, d_head), dtype=np.float64),
        "bg_den_f64": np.zeros((spec.num_inducing, spec.num_heads), dtype=np.float64),
        "bg_src_f64": {},
        "bg_subj_f64": {},
        "live_src": {},
        "live_subj": {},
    }


def _detach_rollout_carry(carry: dict[str, Any]) -> dict[str, Any]:
    """Fold all live in-window monoid contributions into exact 53-bit `np.float64` and re-anchor
    `bg_num_f64` / `bg_den_f64` directly from active entries so ZERO cumulative drift can ever
    survive across T-BPTT window boundaries!"""
    detached_subjs: dict[EntityKeyTuple, dict[str, Any]] = {}
    for ek, st in carry["subject_states"].items():
        detached_subjs[ek] = {
            "pdigs": st["pdigs"],
            "legs": st["legs"],
            "has_quoted_mid": st["has_quoted_mid"],
            "f_0": mx.stop_gradient(st["f_0"]),
            "z_eff_0": mx.stop_gradient(st["z_eff_0"]),
            "g_0": mx.stop_gradient(st["g_0"]),
            "f_cur": mx.stop_gradient(st["f_cur"]),
            "z_eff_prev": mx.stop_gradient(st["z_eff_prev"]),
            "g_prev": mx.stop_gradient(st["g_prev"]),
            "g_after_last_step": mx.stop_gradient(st["g_after_last_step"]),
            "delta_g_exog": mx.stop_gradient(st["delta_g_exog"]),
            "last_tau": mx.stop_gradient(st["last_tau"]),
        }

    live_arrs: list[mx.array] = []
    for n, d in carry["live_src"].values():
        live_arrs.extend([n, d])
    for n, d in carry["live_subj"].values():
        live_arrs.extend([n, d])
    if live_arrs:
        mx.eval(*live_arrs)

    bg_src_f64: dict[str, tuple[np.ndarray, np.ndarray]] = dict(carry["bg_src_f64"])
    for pd, (n, d) in carry["live_src"].items():
        bg_src_f64[pd] = (np.array(n, dtype=np.float64), np.array(d, dtype=np.float64))

    bg_subj_f64: dict[EntityKeyTuple, tuple[np.ndarray, np.ndarray]] = dict(carry["bg_subj_f64"])
    for ek, (n, d) in carry["live_subj"].items():
        bg_subj_f64[ek] = (np.array(n, dtype=np.float64), np.array(d, dtype=np.float64))

    bg_num_f64 = np.zeros_like(carry["bg_num_f64"], dtype=np.float64)
    bg_den_f64 = np.zeros_like(carry["bg_den_f64"], dtype=np.float64)
    for n_arr, d_arr in bg_src_f64.values():
        bg_num_f64 += n_arr
        bg_den_f64 += d_arr
    for n_arr, d_arr in bg_subj_f64.values():
        bg_num_f64 += n_arr
        bg_den_f64 += d_arr

    return {
        "g_cur": mx.stop_gradient(carry["g_cur"]),
        "subject_states": detached_subjs,
        "bg_num_f64": bg_num_f64,
        "bg_den_f64": bg_den_f64,
        "bg_src_f64": bg_src_f64,
        "bg_subj_f64": bg_subj_f64,
        "live_src": {},
        "live_subj": {},
    }


def _eval_rollout_carry(carry: dict[str, Any]) -> None:
    arrs: list[mx.array] = [carry["g_cur"]]
    for st in carry["subject_states"].values():
        arrs.extend(
            [
                st["f_0"],
                st["z_eff_0"],
                st["g_0"],
                st["f_cur"],
                st["z_eff_prev"],
                st["g_prev"],
                st["g_after_last_step"],
                st["delta_g_exog"],
                st["last_tau"],
            ]
        )
    for n, d in carry["live_src"].values():
        arrs.extend([n, d])
    for n, d in carry["live_subj"].values():
        arrs.extend([n, d])
    mx.eval(*arrs)


def _precompute_window_ingress(
    model: ZStarModel, steps: list[UniverseTimelineStep]
) -> dict[int, mx.array]:
    """Batched Metal GPU ingress across an entire T-BPTT window: executes ALL 7 orthogonal v5
    payload families (`venue_book`, `venue_flow`, `power`, `publisher`, `keeper_rail`,
    `corpus_parties`, `exact_core`) + 1 batched `enc.prov` FiLM modulation (`< 1e-5` parity)!"""
    indexed: list[tuple[int, str, np.ndarray, np.ndarray]] = []
    for idx, step in enumerate(steps):
        if step.ingress is not None:
            indexed.append((idx, step.ingress.family, step.ingress.tokens, step.ingress.prov_vec))
    if not indexed:
        return {}

    by_family: dict[str, list[tuple[int, np.ndarray]]] = {
        "venue_book": [],
        "venue_flow": [],
        "power": [],
        "publisher": [],
        "keeper_rail": [],
        "corpus_parties": [],
        "exact_core": [],
    }
    for pos, (_, fam, toks, _) in enumerate(indexed):
        by_family[fam].append((pos, toks))

    u_pay_by_pos: list[mx.array | None] = [None] * len(indexed)

    def _run_varlen(fam: str, feat_dim: int, fn: Any) -> None:
        items = by_family[fam]
        if not items:
            return
        B = len(items)
        max_len = max(int(t.shape[0]) for _, t in items)
        pad = np.zeros((B, max_len, feat_dim), dtype=np.float32)
        mask = np.zeros((B, max_len), dtype=np.float32)
        for bi, (_, toks) in enumerate(items):
            ln = int(toks.shape[0])
            pad[bi, :ln, :] = toks
            mask[bi, :ln] = 1.0
        out = fn(mx.array(pad), mx.array(mask))  # [B, d_z]
        for bi, (pos, _) in enumerate(items):
            u_pay_by_pos[pos] = out[bi]

    _run_varlen("venue_book", 7, model.encode_venue_book_tokens_batched)
    _run_varlen("venue_flow", 8, model.encode_venue_flow_tokens_batched)
    _run_varlen("power", 16, model.encode_power_tokens_batched)
    _run_varlen("corpus_parties", 8, model.encode_corpus_parties_tokens_batched)
    _run_varlen("exact_core", 5, model.encode_exact_core_tokens_batched)

    for fam, fn in (
        ("publisher", model.encode_publisher_vec),
        ("keeper_rail", model.encode_keeper_rail_vec),
    ):
        items = by_family[fam]
        if items:
            mat = np.stack([toks for _, toks in items], axis=0).astype(np.float32)
            out = fn(mx.array(mat))  # [B, d_z]
            for bi, (pos, _) in enumerate(items):
                u_pay_by_pos[pos] = out[bi]

    u_pay_all = mx.stack([u for u in u_pay_by_pos if u is not None], axis=0)  # [N_ing, d_z]
    prov_all = mx.array(np.stack([p for _, _, _, p in indexed], axis=0).astype(np.float32))
    u_mod_all = model.modulate_provenance(u_pay_all, prov_all)  # [N_ing, d_z]
    return {step_idx: u_mod_all[pos] for pos, (step_idx, _, _, _) in enumerate(indexed)}


def _rollout_steps(
    model: ZStarModel,
    dataset: PermittedDataset,
    steps: list[UniverseTimelineStep],
    traj_by_pid: dict[int, PermittedTrajectory],
    carry: dict[str, Any],
) -> tuple[dict[int, PosingRolloutSnapshot], dict[str, Any]]:
    """Run one chronological cross-entity T-BPTT slice using batched GPU ingress across all 8
    `semarb-zstar-v5` encoders, minute-one algebraic leg incidence (`init.leg_proj` + `init.leg_q`),
    `mx.compile`-fused SSM + induced-monoid stepping, and zero-drift `float64` background /
    purely-additive live `InducedUniverseBank` matching `rust/latent/src/engine.rs` (`i128`) 1:1!"""
    spec = model.spec
    g_cur: mx.array = carry["g_cur"]
    subject_states: dict[EntityKeyTuple, dict[str, Any]] = {
        k: dict(v) for k, v in carry["subject_states"].items()
    }
    bg_num_f64: np.ndarray = carry["bg_num_f64"].copy()
    bg_den_f64: np.ndarray = carry["bg_den_f64"].copy()
    bg_src_f64: dict[str, tuple[np.ndarray, np.ndarray]] = dict(carry["bg_src_f64"])
    bg_subj_f64: dict[EntityKeyTuple, tuple[np.ndarray, np.ndarray]] = dict(carry["bg_subj_f64"])
    live_src: dict[str, tuple[mx.array, mx.array]] = dict(carry["live_src"])
    live_subj: dict[EntityKeyTuple, tuple[mx.array, mx.array]] = dict(carry["live_subj"])

    zero_z = mx.zeros((spec.d_z,), dtype=mx.float32)
    zero_exog = mx.zeros((spec.d_exog,), dtype=mx.float32)

    window_u_t = _precompute_window_ingress(model, steps)

    single_src_cache: dict[str, tuple[mx.array, mx.array]] = {}
    multi_src_cache: dict[tuple[str, ...], tuple[mx.array, mx.array]] = {}
    refreshed_src_in_window: set[str] = set()
    precomputed_src_monoid: dict[str, tuple[mx.array, mx.array]] = {}
    snapshots: dict[int, PosingRolloutSnapshot] = {}

    def _encode_single(pd: str) -> tuple[mx.array, mx.array] | None:
        cached = single_src_cache.get(pd)
        if cached is not None:
            return cached
        blk = dataset.encoded_sources_by_digest.get(pd)
        if blk is None:
            return None
        v_fwd = model.encode_source_blocks(mx.array(blk.astype(np.float32)))
        v_rev = model.encode_source_blocks(mx.array(blk[::-1].copy().astype(np.float32)))
        single_src_cache[pd] = (v_fwd, v_rev)
        return v_fwd, v_rev

    window_src_digests: list[str] = []
    seen_win_src: set[str] = set()
    for step in steps:
        for pd in step.universe_active_source_digests:
            if pd not in seen_win_src and pd in dataset.encoded_sources_by_digest:
                seen_win_src.add(pd)
                window_src_digests.append(pd)
    if window_src_digests:
        src_vecs_list: list[mx.array] = []
        valid_pds: list[str] = []
        for pd in window_src_digests:
            enc = _encode_single(pd)
            if enc is not None:
                src_vecs_list.append(enc[0])
                valid_pds.append(pd)
        if src_vecs_list:
            batched_n, batched_d = model.compute_entity_monoid_contrib_batched(
                mx.stack(src_vecs_list, axis=0)
            )
            for bi, pd in enumerate(valid_pds):
                precomputed_src_monoid[pd] = (batched_n[bi], batched_d[bi])

    def _encode_digests(pdigs: tuple[str, ...]) -> tuple[mx.array, mx.array]:
        if not pdigs:
            z_blk = mx.zeros((1, spec.d_sem), dtype=mx.float32)
            v = model.encode_source_blocks(z_blk)
            return v, v
        if len(pdigs) == 1:
            res = _encode_single(pdigs[0])
            if res is not None:
                return res
        cached = multi_src_cache.get(pdigs)
        if cached is not None:
            return cached
        blocks_parts = [
            dataset.encoded_sources_by_digest[pd]
            for pd in pdigs
            if pd in dataset.encoded_sources_by_digest
        ]
        if not blocks_parts:
            z_blk = mx.zeros((1, spec.d_sem), dtype=mx.float32)
            v = model.encode_source_blocks(z_blk)
            return v, v
        full_np = np.concatenate(blocks_parts, axis=0).astype(np.float32)
        v_fwd = model.encode_source_blocks(mx.array(full_np))
        v_rev = model.encode_source_blocks(mx.array(full_np[::-1].copy()))
        multi_src_cache[pdigs] = (v_fwd, v_rev)
        return v_fwd, v_rev

    def _sync_active_sources(active_digests: tuple[str, ...]) -> None:
        nonlocal bg_num_f64, bg_den_f64
        desired = set(active_digests)
        for pd in list(bg_src_f64.keys()):
            if pd not in desired:
                old_n, old_d = bg_src_f64.pop(pd)
                bg_num_f64 = bg_num_f64 - old_n
                bg_den_f64 = bg_den_f64 - old_d
        for pd in list(live_src.keys()):
            if pd not in desired:
                live_src.pop(pd)
        for pd in active_digests:
            if pd not in refreshed_src_in_window:
                new_c = precomputed_src_monoid.get(pd)
                if new_c is None:
                    enc = _encode_single(pd)
                    if enc is not None:
                        new_c = model.compute_entity_monoid_contrib(enc[0])
                if new_c is not None:
                    if pd in bg_src_f64:
                        old_n, old_d = bg_src_f64.pop(pd)
                        bg_num_f64 = bg_num_f64 - old_n
                        bg_den_f64 = bg_den_f64 - old_d
                    live_src[pd] = new_c
                    refreshed_src_in_window.add(pd)

    def _upsert_subject_contrib(ek: EntityKeyTuple, new_c: tuple[mx.array, mx.array]) -> None:
        nonlocal bg_num_f64, bg_den_f64
        if ek in bg_subj_f64:
            old_n, old_d = bg_subj_f64.pop(ek)
            bg_num_f64 = bg_num_f64 - old_n
            bg_den_f64 = bg_den_f64 - old_d
        live_subj[ek] = new_c

    def _slots_excluding(
        *,
        exclude_digests: tuple[str, ...] = (),
        exclude_subject: EntityKeyTuple | None = None,
    ) -> mx.array | None:
        excl_d_set = set(exclude_digests)
        bg_rem_count = len(bg_src_f64) + len(bg_subj_f64)
        bg_n = bg_num_f64
        bg_d = bg_den_f64
        bg_copied = False
        for pd in excl_d_set:
            c_bg = bg_src_f64.get(pd)
            if c_bg is not None:
                if not bg_copied:
                    bg_n = bg_n.copy()
                    bg_d = bg_d.copy()
                    bg_copied = True
                bg_n -= c_bg[0]
                bg_d -= c_bg[1]
                bg_rem_count -= 1
        if exclude_subject is not None:
            c_bg = bg_subj_f64.get(exclude_subject)
            if c_bg is not None:
                if not bg_copied:
                    bg_n = bg_n.copy()
                    bg_d = bg_d.copy()
                    bg_copied = True
                bg_n -= c_bg[0]
                bg_d -= c_bg[1]
                bg_rem_count -= 1

        live_nums: list[mx.array] = []
        live_dens: list[mx.array] = []
        for pd, (cn, cd) in live_src.items():
            if pd not in excl_d_set:
                live_nums.append(cn)
                live_dens.append(cd)
        for sk, (cn, cd) in live_subj.items():
            if sk != exclude_subject:
                live_nums.append(cn)
                live_dens.append(cd)

        if bg_rem_count <= 0 and not live_nums:
            return None

        if live_nums:
            tot_num = mx.sum(mx.stack(live_nums, axis=0), axis=0)
            tot_den = mx.sum(mx.stack(live_dens, axis=0), axis=0)
            if bg_rem_count > 0:
                tot_num = tot_num + mx.array(bg_n.astype(np.float32))
                tot_den = tot_den + mx.array(bg_d.astype(np.float32))
        else:
            tot_num = mx.array(bg_n.astype(np.float32))
            tot_den = mx.array(bg_d.astype(np.float32))

        slots = tot_num / mx.maximum(tot_den[:, :, None], 1e-12)
        return mx.reshape(slots, (spec.num_inducing, spec.d_z))

    def _contextualize_existing_or_zero(ek: EntityKeyTuple) -> mx.array:
        existing = subject_states.get(ek)
        f_l = existing["f_cur"] if existing is not None else zero_z
        slots_l = _slots_excluding(exclude_subject=ek)
        return model.contextualize_subject_slots(f_l, slots_l)

    def _ensure_subject(
        ek: EntityKeyTuple,
        subj_pdigs: tuple[str, ...],
        subj_legs: tuple[LegIncidenceSpec, ...],
        g_now: mx.array,
    ) -> dict[str, Any]:
        existing = subject_states.get(ek)
        needs_leg_composition_init = (
            existing is not None
            and bool(subj_legs)
            and not existing["legs"]
            and not existing["has_quoted_mid"]
        )
        if existing is not None and not needs_leg_composition_init:
            if subj_pdigs and existing["pdigs"] != subj_pdigs:
                existing["pdigs"] = subj_pdigs
            if subj_legs and existing["legs"] != subj_legs:
                existing["legs"] = subj_legs
            return existing

        eff_pdigs = subj_pdigs if subj_pdigs else (existing["pdigs"] if existing is not None else ())
        if eff_pdigs or subj_legs:
            s_new = _encode_digests(eff_pdigs)[0] if eff_pdigs else zero_z
            slots_init = _slots_excluding(exclude_digests=eff_pdigs, exclude_subject=ek)
            c_rel_init = model.cross_entity_attend_slots(s_new, slots_init)
            if subj_legs:
                leg_z_effs = [_contextualize_existing_or_zero(lg.leg_entity_key) for lg in subj_legs]
                c_leg = model.attend_leg_incidence(
                    leg_z_effs,
                    [lg.sign for lg in subj_legs],
                    [lg.log1p_ratio for lg in subj_legs],
                )
            else:
                c_leg = None
            f_0 = model.init_subject_from_meaning(s_new, c_rel_init, g_now, c_leg=c_leg)
        else:
            f_0 = zero_z
        _upsert_subject_contrib(ek, model.compute_entity_monoid_contrib(f_0))
        slots_read_0 = _slots_excluding(exclude_subject=ek)
        z_eff_0 = model.contextualize_subject_slots(f_0, slots_read_0)
        st = {
            "pdigs": eff_pdigs,
            "legs": subj_legs,
            "has_quoted_mid": False,
            "f_0": f_0,
            "z_eff_0": z_eff_0,
            "g_0": g_now,
            "f_cur": f_0,
            "z_eff_prev": z_eff_0,
            "g_prev": g_now,
            "g_after_last_step": g_now,
            "delta_g_exog": zero_exog,
            "last_tau": mx.array([0.0], dtype=mx.float32),
        }
        subject_states[ek] = st
        return st

    for step_idx, step in enumerate(steps):
        _sync_active_sources(step.universe_active_source_digests)
        ek = step.entity_key
        st = _ensure_subject(ek, step.subject_source_digests, step.subject_legs, g_cur)

        if step_idx in window_u_t:
            dg_other = g_cur - st["g_after_last_step"]
            exog_vec = _project_exog_shock(dg_other, spec.d_exog)

            f_prev = st["f_cur"]
            g_prev = g_cur
            slots_step = _slots_excluding(exclude_subject=ek)
            u_t = window_u_t[step_idx]

            z_eff_prev, f_next_v, g_cur, new_n, new_d = model.fused_ssm_induced_step(
                f_prev,
                g_prev,
                u_t,
                slots_step,
                float(step.tau),
                float(step.sigma_dt),
                float(step.tau_g),
            )
            _upsert_subject_contrib(ek, (new_n, new_d))
            st["z_eff_prev"] = z_eff_prev
            st["g_prev"] = g_prev
            st["f_cur"] = f_next_v
            st["g_after_last_step"] = g_cur
            st["delta_g_exog"] = exog_vec
            st["last_tau"] = mx.array([step.tau], dtype=mx.float32)
            if step.ingress is not None and step.ingress.quoted_mid is not None:
                st["has_quoted_mid"] = True

        for pid in step.issued_posing_ids:
            traj = traj_by_pid.get(pid)
            if traj is None:
                continue
            p_ek = traj.entity_key
            p_st = _ensure_subject(p_ek, traj.source_payload_digests, traj.subject_legs, g_cur)
            s_vec, s_rev = _encode_digests(traj.source_payload_digests)
            slots_now = _slots_excluding(exclude_subject=p_ek)
            z_eff_cur = model.contextualize_subject_slots(p_st["f_cur"], slots_now)

            if len(traj.all_entity_keys) <= 1:
                all_z_effs = (z_eff_cur,)
                z_scope = z_eff_cur
            else:
                z_eff_list: list[mx.array] = []
                for oek in traj.all_entity_keys:
                    if oek == p_ek:
                        z_eff_list.append(z_eff_cur)
                    else:
                        ost = _ensure_subject(oek, (), (), g_cur)
                        oslots = _slots_excluding(exclude_subject=oek)
                        z_eff_list.append(model.contextualize_subject_slots(ost["f_cur"], oslots))
                all_z_effs = tuple(z_eff_list)
                z_scope = model.pool_subject_set(z_eff_list)

            snapshots[pid] = PosingRolloutSnapshot(
                posing_id=pid,
                s_vec=s_vec,
                s_vec_rev=s_rev,
                z_eff_0=p_st["z_eff_0"],
                g_0=p_st["g_0"],
                z_eff_cur=z_eff_cur,
                all_subject_z_effs=all_z_effs,
                z_scope=z_scope,
                g_cur=g_cur,
                z_eff_prev=p_st["z_eff_prev"],
                g_prev=p_st["g_prev"],
                delta_g_exog=p_st["delta_g_exog"],
                last_tau=p_st["last_tau"],
            )

    new_carry = {
        "g_cur": g_cur,
        "subject_states": subject_states,
        "bg_num_f64": bg_num_f64,
        "bg_den_f64": bg_den_f64,
        "bg_src_f64": bg_src_f64,
        "bg_subj_f64": bg_subj_f64,
        "live_src": live_src,
        "live_subj": live_subj,
    }
    return snapshots, new_carry


def _traj_map(dataset: PermittedDataset) -> dict[int, PermittedTrajectory]:
    traj_by_pid: dict[int, PermittedTrajectory] = {}
    for coll in (dataset.prior_train, dataset.prior_val, dataset.oos_all):
        for t in coll:
            traj_by_pid[t.posing_id] = t
    return traj_by_pid


def rollout_universe(
    model: ZStarModel,
    dataset: PermittedDataset,
    *,
    max_cut_next: int | None = None,
    detach_window_size: int | None = None,
) -> dict[int, PosingRolloutSnapshot]:
    traj_by_pid = _traj_map(dataset)
    if not dataset.universe_timeline and dataset.export_path:
        return rollout_universe_streaming(
            model,
            dataset.export_path,
            dataset,
            max_cut_next=max_cut_next,
            detach_window_size=detach_window_size or 256,
        )
    steps = [
        s
        for s in dataset.universe_timeline
        if max_cut_next is None or s.tape_cut_next <= max_cut_next
    ]
    if detach_window_size is None or len(steps) <= detach_window_size:
        snaps, _ = _rollout_steps(
            model, dataset, steps, traj_by_pid, _new_rollout_carry(model.spec)
        )
        return snaps
    carry = _new_rollout_carry(model.spec)
    all_snaps: dict[int, PosingRolloutSnapshot] = {}
    for start in range(0, len(steps), detach_window_size):
        win = steps[start : start + detach_window_size]
        snaps, carry = _rollout_steps(model, dataset, win, traj_by_pid, carry)
        all_snaps.update(snaps)
        carry = _detach_rollout_carry(carry)
        _eval_rollout_carry(carry)
    return all_snaps


def rollout_universe_streaming(
    model: ZStarModel,
    export_path: Path | str,
    dataset: PermittedDataset,
    *,
    max_cut_next: int | None = None,
    detach_window_size: int = 256,
) -> dict[int, PosingRolloutSnapshot]:
    """Bounded-memory streaming rollout directly over `.jsonl` or framed `.jsonl.zst` via
    `iter_timeline_windows` — zero whole-tape timeline materialization in RAM!"""
    traj_by_pid = _traj_map(dataset)
    carry = _new_rollout_carry(model.spec)
    all_snaps: dict[int, PosingRolloutSnapshot] = {}
    for win_steps in iter_timeline_windows(
        export_path, window_size=detach_window_size, max_cut_next=max_cut_next
    ):
        snaps, carry = _rollout_steps(model, dataset, win_steps, traj_by_pid, carry)
        all_snaps.update(snaps)
        carry = _detach_rollout_carry(carry)
        _eval_rollout_carry(carry)
    return all_snaps


def _policy_vec_for_move(
    d_act: int,
    *,
    move_slot: int,
    n_subjects: int,
    direct_cost_usd: float,
    incomplete_ratio: float | None = None,
) -> np.ndarray:
    v = np.zeros((d_act,), dtype=np.float32)
    if move_slot < d_act:
        v[move_slot] = 1.0
    if d_act > 5:
        v[5] = math.log1p(max(0, n_subjects))
    if d_act > 7:
        sign = 1.0 if direct_cost_usd >= 0.0 else -1.0
        v[7] = sign * math.log1p(abs(direct_cost_usd))
    if d_act > 9 and incomplete_ratio is not None:
        v[9] = float(incomplete_ratio)
    return v


def _encode_taped_verdict_fb(traj: PermittedTrajectory) -> np.ndarray | None:
    """Encode the latest taped constitutive `RecordedExactVerdict` into the exact 8-channel CEGIS
    feedback layout matching `rust/latent/src/reason.rs::encode_feedback`!"""
    if not traj.recorded_verdicts:
        return None
    v = traj.recorded_verdicts[-1]
    fb = np.zeros((8,), dtype=np.float32)
    fb[0] = math.log(2.0)  # step_index = 1 -> ln(2)
    if v.established:
        fb[1] = 1.0
        if v.verified_lower_bound is not None:
            fb[4] = math.asinh(v.verified_lower_bound)
        if v.verified_upper_bound is not None:
            fb[5] = math.asinh(v.verified_upper_bound)
    else:
        fb[2] = 1.0
        if v.witness_payout_vector:
            asinh_vals = [math.asinh(p) for p in v.witness_payout_vector]
            fb[4] = sum(asinh_vals) / len(asinh_vals)
            fb[5] = min(asinh_vals)
            fb[6] = max(asinh_vals)
            fb[7] = math.log1p(len(asinh_vals))
    return fb


def _compute_realization_loss_from_snapshots(
    joint_mod: JointTrainingModule,
    dataset: PermittedDataset,
    active_items: list[PermittedTrajectory],
    snaps: dict[int, PosingRolloutSnapshot],
) -> mx.array:
    """Compute all 9 active canonical `semarb-zstar-v5` task losses combined via exact unit
    Inverse-Gamma(1, 1) MAP `TaskUncertaintyWeights` (ZERO hand-tuned loss weights, ZERO dead
    gradients, ZERO `s_k -> -inf` singularity!)."""
    if not active_items:
        return mx.array(0.0, dtype=mx.float32)

    model = joint_mod.zstar
    spec = model.spec
    B = len(active_items)

    z_eff_0 = mx.stack([snaps[t.posing_id].z_eff_0 for t in active_items], axis=0)
    g_0 = mx.stack([snaps[t.posing_id].g_0 for t in active_items], axis=0)
    z_eff_cur = mx.stack([snaps[t.posing_id].z_eff_cur for t in active_items], axis=0)
    z_scope = mx.stack([snaps[t.posing_id].z_scope for t in active_items], axis=0)
    g_cur = mx.stack([snaps[t.posing_id].g_cur for t in active_items], axis=0)
    z_eff_prev = mx.stack([snaps[t.posing_id].z_eff_prev for t in active_items], axis=0)
    g_prev = mx.stack([snaps[t.posing_id].g_prev for t in active_items], axis=0)
    delta_g_exog = mx.stack([snaps[t.posing_id].delta_g_exog for t in active_items], axis=0)
    last_tau = mx.stack([snaps[t.posing_id].last_tau for t in active_items], axis=0)

    quoted_mid = mx.array(
        np.array(
            [float(t.last_quoted_mid) if t.last_quoted_mid is not None else 0.0 for t in active_items],
            dtype=np.float32,
        )
    )
    has_mid = mx.array(
        np.array([1.0 if t.last_quoted_mid is not None else 0.0 for t in active_items], dtype=np.float32)
    )
    unit_mid = mx.array(
        np.array(
            [
                float(t.last_quoted_mid)
                if (t.last_quoted_mid is not None and 0.0 < t.last_quoted_mid < 1.0)
                else 0.5
                for t in active_items
            ],
            dtype=np.float32,
        )
    )
    has_unit_mid = mx.array(
        np.array(
            [
                1.0 if (t.last_quoted_mid is not None and 0.0 < t.last_quoted_mid < 1.0) else 0.0
                for t in active_items
            ],
            dtype=np.float32,
        )
    )

    # Task 0 & 1: Proper binary/prob BCE + Brier + minute-one BCE & graded-cash CRPS (`src.*`, `init.leg_*`)
    m1_logits = model.read_prob_logit(z_eff_0, g_0, last_quoted_mid=None)
    final_logits = model.read_prob_logit(
        z_eff_cur, g_cur, last_quoted_mid=unit_mid, has_unit_mid=has_unit_mid
    )
    p_m1 = mx.sigmoid(m1_logits)
    p_final = mx.sigmoid(final_logits)

    y_prob = mx.array(
        np.array(
            [float(t.outcome_y) if t.outcome_y is not None else 0.0 for t in active_items],
            dtype=np.float32,
        )
    )
    prob_mask = mx.array(
        np.array([1.0 if t.outcome_y is not None else 0.0 for t in active_items], dtype=np.float32)
    )
    prob_denom = mx.maximum(mx.sum(prob_mask), 1.0)
    bce_vec = nn.losses.binary_cross_entropy(final_logits, y_prob, with_logits=True, reduction="none")
    brier_vec = (p_final - y_prob) * (p_final - y_prob)
    l_prob = mx.sum(prob_mask * (bce_vec + brier_vec)) / prob_denom

    has_m1_basis = [
        bool(t.has_admitted_source_text or t.subject_legs) for t in active_items
    ]
    m1_mask = mx.array(
        np.array(
            [
                1.0 if (t.outcome_y is not None and has_m1) else 0.0
                for t, has_m1 in zip(active_items, has_m1_basis)
            ],
            dtype=np.float32,
        )
    )
    m1_denom = mx.maximum(mx.sum(m1_mask), 1.0)
    m1_bce_vec = nn.losses.binary_cross_entropy(m1_logits, y_prob, with_logits=True, reduction="none")
    l_m1_prob = mx.sum(m1_mask * m1_bce_vec) / m1_denom

    # Task 2: Strictly proper, strictly nonnegative exact Laplace CRPS (`read.cash`)
    cash_mid, cash_hw = model.read_cash_params(
        z_eff_cur, g_cur, last_quoted_mid=quoted_mid, has_quoted_mid=has_mid
    )
    cash_y = mx.array(
        np.array(
            [float(t.outcome_cash) if t.outcome_cash is not None else 0.0 for t in active_items],
            dtype=np.float32,
        )
    )
    cash_mask = mx.array(
        np.array([1.0 if t.outcome_cash is not None else 0.0 for t in active_items], dtype=np.float32)
    )
    cash_denom = mx.maximum(mx.sum(cash_mask), 1.0)
    cash_err = mx.abs(cash_y - cash_mid)
    safe_hw = mx.maximum(cash_hw, 1e-6)
    cash_crps = cash_err + cash_hw * (mx.exp(-cash_err / safe_hw) - 0.75)
    l_cash = mx.sum(cash_mask * cash_crps) / cash_denom

    # Also train minute-one graded cash on zero-print multi-leg combos / rulebooks!
    m1_cash_mask = mx.array(
        np.array(
            [
                1.0
                if (t.outcome_cash is not None and t.outcome_y is None and has_m1)
                else 0.0
                for t, has_m1 in zip(active_items, has_m1_basis)
            ],
            dtype=np.float32,
        )
    )
    cash_mid_0, cash_hw_0 = model.read_cash_params(z_eff_0, g_0, last_quoted_mid=None)
    cash_err_0 = mx.abs(cash_y - cash_mid_0)
    safe_hw_0 = mx.maximum(cash_hw_0, 1e-6)
    cash_crps_0 = cash_err_0 + cash_hw_0 * (mx.exp(-cash_err_0 / safe_hw_0) - 0.75)
    l_m1_cash = mx.sum(m1_cash_mask * cash_crps_0) / mx.maximum(mx.sum(m1_cash_mask), 1.0)
    l_m1 = l_m1_prob + l_m1_cash

    # Task 3: Open-vocabulary semantic multi-class cross-entropy (`read.sem.{wq, wk}`)
    label_z_cache: dict[str, mx.array] = {}
    sem_losses: list[mx.array] = []
    for idx, traj in enumerate(active_items):
        if traj.outcome_dist_labels and traj.outcome_dist_probs:
            lbl_vecs: list[mx.array] = []
            valid = True
            for lbl in traj.outcome_dist_labels:
                lv = label_z_cache.get(lbl)
                if lv is None:
                    blk = dataset.encoded_labels_by_text.get(lbl)
                    if blk is None:
                        valid = False
                        break
                    lv = model.encode_source_blocks(mx.array(blk.astype(np.float32)))
                    label_z_cache[lbl] = lv
                lbl_vecs.append(lv)
            if valid and len(lbl_vecs) >= 2:
                lbl_mat = mx.stack(lbl_vecs, axis=0)
                logits_c = model.read_semantic_logits(z_eff_cur[idx], g_cur[idx], lbl_mat)
                log_probs_c = logits_c - mx.logsumexp(logits_c, axis=-1, keepdims=True)
                target_p = mx.array(np.array(traj.outcome_dist_probs, dtype=np.float32))
                sem_losses.append(-mx.sum(target_p * log_probs_c))
    l_sem = (
        mx.mean(mx.stack(sem_losses, axis=0))
        if sem_losses
        else mx.array(0.0, dtype=mx.float32)
    )

    # Task 4: Positive time-to-event & capital occupancy horizon loss (`read.time`)
    pred_time_log1p = model.read_time_log1p_secs(z_eff_cur, g_cur)
    time_target = mx.array(
        np.array(
            [
                math.log1p(float(t.capital_occupancy_secs))
                if (t.capital_occupancy_secs is not None and t.capital_occupancy_secs >= 0.0)
                else 0.0
                for t in active_items
            ],
            dtype=np.float32,
        )
    )
    time_mask = mx.array(
        np.array(
            [
                1.0
                if (t.capital_occupancy_secs is not None and t.capital_occupancy_secs >= 0.0)
                else 0.0
                for t in active_items
            ],
            dtype=np.float32,
        )
    )
    l_time = mx.sum(time_mask * ((pred_time_log1p - time_target) ** 2)) / mx.maximum(
        mx.sum(time_mask), 1.0
    )

    # Task 5: Real funded continuation value & `log1p` capital velocity (`val.cont` on `z_scope`)
    venue_pol = mx.array(
        np.stack(
            [
                _policy_vec_for_move(
                    spec.d_act,
                    move_slot=0,
                    n_subjects=len(t.all_entity_keys),
                    direct_cost_usd=float(sum(f.fee_charged for f in t.recorded_fills))
                    if t.recorded_fills
                    else 0.0,
                    incomplete_ratio=t.incomplete_fill_ratio,
                )
                for t in active_items
            ],
            axis=0,
        )
    )
    cont_venue = model.continuation_value(z_scope, g_cur, venue_pol)
    funded_mask = mx.array(
        np.array([1.0 if t.funded_net_cash is not None else 0.0 for t in active_items], dtype=np.float32)
    )
    funded_cash = mx.array(
        np.array(
            [float(t.funded_net_cash) if t.funded_net_cash is not None else 0.0 for t in active_items],
            dtype=np.float32,
        )
    )
    vel_mask = mx.array(
        np.array(
            [1.0 if t.funded_capital_velocity is not None else 0.0 for t in active_items],
            dtype=np.float32,
        )
    )
    funded_vel = mx.array(
        np.array(
            [
                float(t.funded_capital_velocity)
                if t.funded_capital_velocity is not None
                else 0.0
                for t in active_items
            ],
            dtype=np.float32,
        )
    )
    l_funded_cash = mx.sum(funded_mask * ((cont_venue[:, 0] - funded_cash) ** 2)) / mx.maximum(
        mx.sum(funded_mask), 1.0
    )
    pred_vel_log1p = softplus_mlx(cont_venue[:, 1])
    target_vel_log1p = mx.log1p(mx.maximum(funded_vel, 0.0))
    l_funded_vel = mx.sum(vel_mask * ((pred_vel_log1p - target_vel_log1p) ** 2)) / mx.maximum(
        mx.sum(vel_mask), 1.0
    )

    acq_pol = mx.array(
        np.stack(
            [
                _policy_vec_for_move(
                    spec.d_act,
                    move_slot=1,
                    n_subjects=len(t.all_entity_keys),
                    direct_cost_usd=t.acquisition_cost_usd,
                )
                for t in active_items
            ],
            axis=0,
        )
    )
    cont_acq = model.continuation_value(z_eff_0, g_0, acq_pol)
    acq_costs = mx.array(np.array([t.acquisition_cost_usd for t in active_items], dtype=np.float32))
    m1_brier_vec = (p_m1 - y_prob) * (p_m1 - y_prob)
    voi_target = mx.stop_gradient(m1_brier_vec - brier_vec) - acq_costs
    l_acq_voi = mx.sum(prob_mask * ((cont_acq[:, 0] - voi_target) ** 2)) / prob_denom
    l_cont = l_funded_cash + l_funded_vel + l_acq_voi

    # Task 6: Action- & REAL concurrent exogenous-shock-conditioned dynamics exact Gaussian CRPS
    pred_mu, pred_var = model.predict_dynamics(
        z_eff_prev, g_prev, venue_pol, delta_g_exog, last_tau
    )
    target_z = mx.stop_gradient(z_eff_cur)
    dyn_sigma = mx.sqrt(pred_var + 1e-12)
    dyn_z = (target_z - pred_mu) / dyn_sigma
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    sqrt_2_over_pi = math.sqrt(2.0 / math.pi)
    inv_sqrt_pi = 1.0 / math.sqrt(math.pi)
    dyn_crps = dyn_sigma * (
        dyn_z * mx.erf(dyn_z * inv_sqrt2)
        + sqrt_2_over_pi * mx.exp(-0.5 * dyn_z * dyn_z)
        - inv_sqrt_pi
    )
    l_dyn = mx.mean(mx.maximum(dyn_crps, 0.0))

    # Task 7: REAL Differentiable 2-Step FiLM CEGIS Loop driven FIRST by actual taped
    # `DeskReader::ExactCoreVerdict` refutations/brackets, plus multi-leg `outcome_cash_vec`!
    h_0 = model.reason_init(z_scope, g_cur)
    p_0 = model.reason_film_payouts(
        h_0, z_eff_cur, g_cur, last_quoted_mid=quoted_mid, has_quoted_mid=has_mid
    )
    mean_p0 = mx.mean(p_0, axis=1)
    err_0 = mx.stop_gradient(mx.abs(mean_p0 - cash_y))
    hw_det = mx.stop_gradient(cash_hw)
    mid_det = mx.stop_gradient(cash_mid)
    is_refuted = (err_0 > hw_det).astype(mx.float32) * cash_mask
    is_est = (1.0 - is_refuted) * cash_mask
    asinh_y = mx.arcsinh(cash_y)
    asinh_lo = mx.arcsinh(mid_det - hw_det)
    asinh_hi = mx.arcsinh(mid_det + hw_det)
    fallback_fb = mx.stack(
        [
            mx.full((B,), math.log(2.0), dtype=mx.float32),
            is_est,
            is_refuted,
            mx.zeros((B,), dtype=mx.float32),
            is_refuted * asinh_y + is_est * asinh_lo,
            is_refuted * asinh_y + is_est * asinh_hi,
            is_refuted * asinh_y,
            is_refuted * math.log(2.0),
        ],
        axis=-1,
    )

    taped_fb_rows: list[np.ndarray] = []
    has_taped_verdict: list[float] = []
    for t in active_items:
        tfb = _encode_taped_verdict_fb(t)
        if tfb is not None:
            taped_fb_rows.append(tfb)
            has_taped_verdict.append(1.0)
        else:
            taped_fb_rows.append(np.zeros((8,), dtype=np.float32))
            has_taped_verdict.append(0.0)
    taped_fb_mx = mx.array(np.stack(taped_fb_rows, axis=0))
    taped_mask_mx = mx.array(np.array(has_taped_verdict, dtype=np.float32))[:, None]
    fb_vec = taped_mask_mx * taped_fb_mx + (1.0 - taped_mask_mx) * fallback_fb

    h_1, voi_1 = model.reason_step(h_0, z_scope, g_cur, fb_vec)
    p_1 = model.reason_film_payouts(
        h_1, z_eff_cur, g_cur, last_quoted_mid=quoted_mid, has_quoted_mid=has_mid
    )
    mean_p1 = mx.mean(p_1, axis=1)

    l_reas_pay = (
        mx.sum(cash_mask * (((mean_p0 - cash_y) ** 2) + ((mean_p1 - cash_y) ** 2))) / cash_denom
    )

    leg_losses: list[mx.array] = []
    for idx, traj in enumerate(active_items):
        if traj.outcome_cash_vec and len(traj.outcome_cash_vec) >= 2:
            sn = snaps[traj.posing_id]
            n_legs = min(len(traj.outcome_cash_vec), len(sn.all_subject_z_effs))
            for leg_j in range(n_legs):
                leg_z = sn.all_subject_z_effs[leg_j][None, :]
                leg_mid_v = traj.all_subject_quoted_mids[leg_j]
                leg_mid = mx.array([float(leg_mid_v) if leg_mid_v is not None else 0.0], dtype=mx.float32)
                leg_has = mx.array([1.0 if leg_mid_v is not None else 0.0], dtype=mx.float32)
                p_leg = model.reason_film_payouts(
                    h_1[idx : idx + 1], leg_z, g_cur[idx : idx + 1], leg_mid, leg_has
                )
                target_leg = mx.array(float(traj.outcome_cash_vec[leg_j]), dtype=mx.float32)
                leg_losses.append((mx.mean(p_leg) - target_leg) ** 2)
    l_reas_multileg = (
        mx.mean(mx.stack(leg_losses, axis=0))
        if leg_losses
        else mx.array(0.0, dtype=mx.float32)
    )

    reas_err_target = mx.stop_gradient(mx.abs(cash_y - cash_mid))
    reas_voi_pred = mx.mean(softplus_mlx(voi_1[:, :, 0]), axis=1)
    l_reas_voi = mx.sum(cash_mask * ((reas_voi_pred - reas_err_target) ** 2)) / cash_denom

    decay_target = mx.maximum(
        mx.array(
            np.array(
                [
                    math.log1p(float(t.observation_age_ns) / 1e9)
                    if (t.observation_age_ns is not None and t.observation_age_ns >= 0)
                    else 0.0
                    for t in active_items
                ],
                dtype=np.float32,
            )
        ),
        last_tau[:, 0],
    )
    reas_decay_pred = mx.mean(softplus_mlx(voi_1[:, :, 1]), axis=1)
    l_reas_decay = mx.mean((reas_decay_pred - decay_target) ** 2)

    mean_h1 = mx.mean(h_1, axis=1)
    prop_out = model.reason_proposal_outputs(mean_h1, z_eff_cur, g_cur)
    prop_dir_target = mx.tanh(cash_y - mx.where(has_mid > 0.5, quoted_mid, mid_det))
    l_reas_prop = (
        mx.sum(
            cash_mask
            * (
                ((mx.tanh(prop_out[:, 0]) - prop_dir_target) ** 2)
                + ((softplus_mlx(prop_out[:, 1]) - reas_err_target) ** 2)
            )
        )
        / cash_denom
    )
    l_reas = l_reas_pay + l_reas_multileg + l_reas_voi + l_reas_decay + l_reas_prop

    # Task 8: Exact 1-Lipschitz Eq. 3 Funded Bisimulation (`distZ >= |V_i - V_j|`, ZERO magic margin!)
    if B >= 2:
        z_shifted = mx.concatenate([z_eff_cur[1:], z_eff_cur[:1]], axis=0)
        val_anchor = mx.where(
            funded_mask > 0.5,
            funded_cash,
            mx.where(cash_mask > 0.5, cash_y, mx.stop_gradient(cont_venue[:, 0])),
        )
        val_shifted = mx.concatenate([val_anchor[1:], val_anchor[:1]], axis=0)
        diff_val = mx.abs(val_anchor - val_shifted)
        pair_dist = mx.sqrt(mx.sum((z_eff_cur - z_shifted) ** 2, axis=-1) + 1e-6)
        l_eq3 = mx.mean(mx.maximum(0.0, diff_val - pair_dist) ** 2)
    else:
        l_eq3 = mx.array(0.0, dtype=mx.float32)

    return joint_mod.task_weights.combine(
        [l_prob, l_m1, l_cash, l_sem, l_time, l_cont, l_dyn, l_reas, l_eq3]
    )


def _cross_entity_realization_loss(
    joint_mod: JointTrainingModule,
    dataset: PermittedDataset,
    train_items: list[PermittedTrajectory],
) -> mx.array:
    snaps = rollout_universe(joint_mod.zstar, dataset, max_cut_next=dataset.selection_cut_next)
    active_items = [t for t in train_items if t.posing_id in snaps]
    return _compute_realization_loss_from_snapshots(joint_mod, dataset, active_items, snaps)


def _train_over_window_iter(
    joint_mod: JointTrainingModule,
    optimizer: optim.Optimizer,
    dataset: PermittedDataset,
    train_items: list[PermittedTrajectory],
    windows: Iterable[list[UniverseTimelineStep]],
) -> float:
    train_by_pid = {t.posing_id: t for t in train_items}
    all_traj_by_pid = _traj_map(dataset)

    carry = _new_rollout_carry(joint_mod.zstar.spec)
    total_loss = 0.0
    n_updates = 0

    for win_steps in windows:
        if not win_steps:
            continue
        win_train_items: list[PermittedTrajectory] = []
        seen_pids: set[int] = set()
        for st in win_steps:
            for pid in st.issued_posing_ids:
                if pid in train_by_pid and pid not in seen_pids:
                    win_train_items.append(train_by_pid[pid])
                    seen_pids.add(pid)

        carry_detached = _detach_rollout_carry(carry)
        if not win_train_items:
            _, carry = _rollout_steps(
                joint_mod.zstar, dataset, win_steps, all_traj_by_pid, carry_detached
            )
            _eval_rollout_carry(carry)
            continue

        def _win_loss_fn(jm: JointTrainingModule) -> mx.array:
            snaps, _ = _rollout_steps(
                jm.zstar, dataset, win_steps, all_traj_by_pid, carry_detached
            )
            active = [t for t in win_train_items if t.posing_id in snaps]
            return _compute_realization_loss_from_snapshots(jm, dataset, active, snaps)

        loss, grads = nn.value_and_grad(joint_mod, _win_loss_fn)(joint_mod)
        optimizer.update(joint_mod, grads)
        mx.eval(loss, joint_mod.parameters(), optimizer.state)
        total_loss += float(np.array(loss, dtype=np.float32).item())
        n_updates += 1

        _, carry = _rollout_steps(
            joint_mod.zstar, dataset, win_steps, all_traj_by_pid, carry_detached
        )
        _eval_rollout_carry(carry)

    return total_loss / max(1, n_updates)


def train_epoch_windowed(
    joint_mod: JointTrainingModule,
    optimizer: optim.Optimizer,
    dataset: PermittedDataset,
    train_items: list[PermittedTrajectory],
    *,
    window_size: int = 256,
) -> float:
    if window_size <= 0:
        raise ValueError(f"window_size must be positive, got {window_size}")
    if not dataset.universe_timeline and dataset.export_path:
        return train_epoch_streaming(
            joint_mod,
            optimizer,
            dataset.export_path,
            dataset,
            train_items,
            window_size=window_size,
        )
    prior_steps = [
        s for s in dataset.universe_timeline if s.tape_cut_next <= dataset.selection_cut_next
    ]
    windows = (
        prior_steps[start : start + window_size]
        for start in range(0, len(prior_steps), window_size)
    )
    return _train_over_window_iter(joint_mod, optimizer, dataset, train_items, windows)


def train_epoch_streaming(
    joint_mod: JointTrainingModule,
    optimizer: optim.Optimizer,
    export_path: Path | str,
    dataset: PermittedDataset,
    train_items: list[PermittedTrajectory],
    *,
    window_size: int = 256,
) -> float:
    """**Bounded-Memory Streaming T-BPTT Epoch:** streams `.jsonl` or framed `.jsonl.zst` directly
    from disk via `iter_timeline_windows` in $O(\\text{active entities} + \\text{window\\_size})$ RAM!"""
    if window_size <= 0:
        raise ValueError(f"window_size must be positive, got {window_size}")
    windows = iter_timeline_windows(
        export_path,
        window_size=window_size,
        max_cut_next=dataset.selection_cut_next,
    )
    return _train_over_window_iter(joint_mod, optimizer, dataset, train_items, windows)


def evaluate_cohort_on_universe(
    model: ZStarModel,
    dataset: PermittedDataset,
    items: list[PermittedTrajectory],
    *,
    max_cut_next: int | None = None,
    detach_window_size: int = 256,
) -> tuple[list[float], list[float], np.ndarray]:
    if not items:
        return [], [], np.zeros((0, model.spec.d_z), dtype=np.float32)
    snaps = rollout_universe(
        model, dataset, max_cut_next=max_cut_next, detach_window_size=detach_window_size
    )
    probs: list[float] = []
    m1_probs: list[float] = []
    latents: list[np.ndarray] = []
    for t in items:
        sn = snaps[t.posing_id]
        p_m1 = mx.sigmoid(model.read_prob_logit(sn.z_eff_0, sn.g_0, last_quoted_mid=None))
        has_unit_p = t.last_quoted_mid is not None and 0.0 < t.last_quoted_mid < 1.0
        p_f = mx.sigmoid(
            model.read_prob_logit(
                sn.z_eff_cur,
                sn.g_cur,
                last_quoted_mid=mx.array(float(t.last_quoted_mid), dtype=mx.float32)
                if has_unit_p
                else None,
            )
        )
        mx.eval(p_f, p_m1, sn.z_eff_cur)
        probs.append(float(np.array(p_f, dtype=np.float32).item()))
        m1_probs.append(float(np.array(p_m1, dtype=np.float32).item()))
        latents.append(np.array(sn.z_eff_cur, dtype=np.float32))
    return probs, m1_probs, np.stack(latents, axis=0)


def _hash_str(h: Any, s: str) -> None:
    b = s.encode("utf-8")
    h.update(struct.pack("<Q", len(b)))
    h.update(b)


def _hash_mag_int(h: Any, m: int) -> None:
    """Bit-exact mirror of `rust/dataset/src/num_util.rs::hash_mag` (little-endian base-2^64 limbs!)."""
    if m < 0:
        raise ValueError(f"Mag must be non-negative, got {m}")
    if m == 0:
        h.update(struct.pack("<Q", 0))
        return
    limbs: list[int] = []
    cur = m
    while cur > 0:
        limbs.append(cur & 0xFFFFFFFFFFFFFFFF)
        cur >>= 64
    h.update(struct.pack("<Q", len(limbs)))
    for w in limbs:
        h.update(struct.pack("<Q", w))


def _hash_q_str(h: Any, q_str: str) -> None:
    """Bit-exact mirror of `rust/dataset/src/num_util.rs::hash_q` over arbitrary-precision `exact::num::Q`!"""
    f = Fraction(q_str)
    if f == 0:
        h.update(b"\x00")
        return
    h.update(b"\x01" if f > 0 else b"\x02")
    _hash_mag_int(h, abs(f.numerator))
    _hash_mag_int(h, f.denominator)


def compute_canonical_bundle_digest(manifest: dict[str, Any]) -> str:
    """Bit-exact mirror of `rust/latent/src/bundle.rs::compute_bundle_digest` (`semarb-zstar-v5`,
    109 gauge-free tensors, arbitrary-precision `exact::num::Q` limb hashing!)."""
    h = hashlib.sha256()
    _hash_str(h, manifest["architecture_version"])
    _hash_str(h, manifest["model_id"])
    spec = manifest["spec"]
    for k in (
        "d_sem",
        "d_z",
        "d_g",
        "d_h",
        "d_act",
        "d_exog",
        "num_heads",
        "num_inducing",
        "max_hypotheses",
    ):
        h.update(struct.pack("<Q", int(spec[k])))
    h.update(bytes.fromhex(manifest["evaluator_version_digest"]))
    parent = manifest["parent_bundle_digest"]
    if parent is None:
        h.update(b"\x00")
    else:
        h.update(b"\x01")
        h.update(bytes.fromhex(parent))
    term = manifest["information_term"]
    if term["kind"] == "unrestricted":
        h.update(b"\x00")
    else:
        h.update(b"\x01")
        _hash_str(h, term["term_id"])
        _hash_str(h, term["party"])
        _hash_str(h, term["purpose"])
        _hash_str(h, term["source_authority_ref"])
    h.update(bytes.fromhex(manifest["permitted_training_digest"]))
    h.update(bytes.fromhex(manifest["weights_sha256"]))
    tensors = manifest["tensors"]
    h.update(struct.pack("<Q", len(tensors)))
    for t in tensors:
        _hash_str(h, t["name"])
        h.update(struct.pack("<Q", len(t["shape"])))
        for d in t["shape"]:
            h.update(struct.pack("<Q", int(d)))
        h.update(struct.pack("<Q", int(t["offset_floats"])))
        h.update(struct.pack("<Q", int(t["len_floats"])))
    cals = manifest["calibration"]
    h.update(struct.pack("<Q", len(cals)))
    for c in cals:
        _hash_str(h, c["scope_id"])
        _hash_str(h, c["population_id"])
        h.update(struct.pack("<Q", int(c["causal_selected_step"])))
        h.update(struct.pack("<Q", int(c["causal_issued_step"])))
        h.update(struct.pack("<Q", int(c["causal_revealed_step"])))
        for opt_key in ("proper_brier", "escrow_e_value"):
            if c[opt_key] is None:
                h.update(b"\x00")
            else:
                h.update(b"\x01")
                _hash_q_str(h, c[opt_key])
        kl = c["kl_certificate"]
        if kl is None:
            h.update(b"\x00")
        else:
            h.update(b"\x01")
            h.update(struct.pack("<Q", int(kl["sample_count_t"])))
            _hash_q_str(h, kl["min_observed_likelihood"])
            _hash_q_str(h, kl["log_regret_bound_r"])
            _hash_q_str(h, kl["survival_alpha"])
            _hash_q_str(h, kl["kl_radius_upper_rho"])
            _hash_str(h, kl["scope_id"])
            _hash_str(h, kl["population_id"])
        if c["realized_net_cash_usd"] is None:
            h.update(b"\x00")
        else:
            h.update(b"\x01")
            _hash_q_str(h, c["realized_net_cash_usd"])
    return h.hexdigest()


def _snapshot_weights(model: ZStarModel) -> list[tuple[str, np.ndarray]]:
    snap: list[tuple[str, np.ndarray]] = []
    for name, arr in model.ordered_named_tensors():
        mx.eval(arr)
        snap.append((name, np.array(arr, dtype=np.float32).copy()))
    return snap


def _restore_weights(model: ZStarModel, snap: list[tuple[str, np.ndarray]]) -> None:
    attr_map = {name: name.replace(".", "_") for name, _ in model.ordered_named_tensors()}
    for name, arr_np in snap:
        setattr(model, attr_map[name], mx.array(arr_np))


def compute_rust_parity_probe(model: ZStarModel, probe_block: np.ndarray) -> dict[str, Any]:
    """Compute exact `semarb-zstar-v5` (109 gauge-free tensors) Rust-vs-MLX parity probe matching
    `rust/latent/tests/contracts.rs::verify_exported_mlx_bundle_parity_if_present` across
    `src.*`, `xent.induce` / `InducedUniverseBank`, minute-one `init` + **2-leg algebraic
    `init.leg_proj`/`init.leg_q`**, `enc.corpus_parties`, `enc.exact_core`, `enc.prov`,
    `ssm.*`, `read.prob`, `read.sem`, `read.time`, and FiLM `RecurrentReasoner`!"""
    blk_np = probe_block.astype(np.float32)
    blk_mx = mx.array(blk_np)[None, :]
    src_z = model.encode_source_blocks(blk_mx)
    zero_z = mx.zeros((model.spec.d_z,), dtype=mx.float32)
    g_zero = mx.zeros((model.spec.d_g,), dtype=mx.float32)

    # 1. Admit 1 source -> bank has {src_c}; init subj_a excludes src_c -> empty bank -> c_rel = src_z.
    src_c = model.compute_entity_monoid_contrib(src_z)
    f_init = model.init_subject_from_meaning(src_z, src_z, g_zero, c_leg=None)
    f_init_c = model.compute_entity_monoid_contrib(f_init)

    # Bank holds {src_c, f_init_c}; reading or stepping subj_a excludes f_init_c -> slots from {src_c}!
    slots_from_src = model.materialize_induced_slots(
        src_c[0] + f_init_c[0], src_c[1] + f_init_c[1], 2, excl_contribs=[f_init_c]
    )
    z_eff_init = model.contextualize_subject_slots(f_init, slots_from_src)
    init_p = mx.sigmoid(model.read_prob_logit(z_eff_init, g_zero, last_quoted_mid=None))

    # 2. Step subj_a with `DeskReader::Scalar(GradedRational 65/100)` (`enc.corpus_parties` + `enc.prov`).
    scalar_assertion = {
        "payload": {
            "family": "DeskReader",
            "record": {
                "kind": "Scalar",
                "value": {"kind": "GradedRational", "value": "65/100", "unit_label": "usd"},
            },
        },
        "force": "Constitutive",
        "stratum": "RecordObs",
        "revises": None,
    }
    scalar_item = extract_typed_ingress(scalar_assertion, {"streams": []})
    assert scalar_item.quoted_mid is not None
    u_t1 = model.encode_ingress(scalar_item.family, scalar_item.tokens, scalar_item.prov_vec)
    c_rel_s1 = model.cross_entity_attend_slots(f_init, slots_from_src)
    f_s1, g_s1 = model.step_ssm(
        f_init[None, :],
        c_rel_s1[None, :],
        u_t1[None, :],
        g_zero[None, :],
        mx.zeros((1, 1), dtype=mx.float32),
        mx.zeros((1, 1), dtype=mx.float32),
    )
    f_s1_v = f_s1[0]
    g_s1_v = g_s1[0]
    z_eff_s1 = model.contextualize_subject_slots(f_s1_v, slots_from_src)
    stepped_p = mx.sigmoid(
        model.read_prob_logit(
            z_eff_s1,
            g_s1_v,
            last_quoted_mid=mx.array(scalar_item.quoted_mid, dtype=mx.float32),
        )
    )

    # 3. Step subj_a with `DeskReader::ExactCoreVerdict` (`enc.exact_core` + `enc.prov`).
    verdict_assertion = {
        "payload": {
            "family": "DeskReader",
            "record": {
                "kind": "ExactCoreVerdict",
                "proposal_digest": "0" * 64,
                "scope_id": "parity_scope",
                "established": False,
                "verified_lower_bound": "0/1",
                "verified_upper_bound": "1/1",
                "witness_world_id": "w_refute",
                "witness_payout_vector": ["0/1", "1/1"],
            },
        },
        "force": "Constitutive",
        "stratum": "NormConseq",
        "revises": None,
    }
    verdict_item = extract_typed_ingress(verdict_assertion, {"streams": []})
    u_t2 = model.encode_ingress(verdict_item.family, verdict_item.tokens, verdict_item.prov_vec)
    c_rel_s2 = model.cross_entity_attend_slots(f_s1_v, slots_from_src)
    f_s2, g_s2 = model.step_ssm(
        f_s1_v[None, :],
        c_rel_s2[None, :],
        u_t2[None, :],
        g_s1_v[None, :],
        mx.zeros((1, 1), dtype=mx.float32),
        mx.zeros((1, 1), dtype=mx.float32),
    )
    f_s2_v = f_s2[0]
    g_s2_v = g_s2[0]
    f_s2_c = model.compute_entity_monoid_contrib(f_s2_v)
    z_eff_s2 = model.contextualize_subject_slots(f_s2_v, slots_from_src)

    # 4. Minute-one 2-leg algebraic incidence (`init.leg_proj` + `init.leg_q` + `init.w1`):
    #    Bank currently holds {src_c, f_s2_c}. Combo `combo_c` has legs:
    #      Leg 0: subj_a (+1.0, ratio = 1/1 -> log1p(1.0) = ln 2)
    #      Leg 1: unseen subj_b (-1.0, ratio = 1/2 -> log1p(0.5) = ln 1.5)
    slots_all_2 = model.materialize_induced_slots(src_c[0] + f_s2_c[0], src_c[1] + f_s2_c[1], 2)
    c_rel_combo = model.cross_entity_attend_slots(zero_z, slots_all_2)
    z_leg_a = z_eff_s2
    z_leg_b = model.contextualize_subject_slots(zero_z, slots_all_2)
    c_leg = model.attend_leg_incidence(
        [z_leg_a, z_leg_b],
        [1.0, -1.0],
        [math.log1p(1.0), math.log1p(0.5)],
    )
    f_combo = model.init_subject_from_meaning(zero_z, c_rel_combo, g_s2_v, c_leg=c_leg)
    z_eff_combo = model.contextualize_subject_slots(f_combo, slots_all_2)
    combo_m1_p = mx.sigmoid(model.read_prob_logit(z_eff_combo, g_s2_v, last_quoted_mid=None))

    # 5. Semantic distribution, time horizon, and FiLM CEGIS reasoner from `(z_eff_s1, g_s1_v)`
    d_sem = int(blk_np.shape[0])
    cand_blocks: list[np.ndarray] = []
    for cid in range(3):
        rng_c = np.random.default_rng(10_000 + cid)
        vec = rng_c.normal(size=(d_sem,)).astype(np.float32)
        vec /= max(float(np.linalg.norm(vec)), 1e-6)
        cand_blocks.append(vec)
    cand_zs = mx.stack(
        [model.encode_source_blocks(mx.array(c)[None, :]) for c in cand_blocks], axis=0
    )
    sem_probs = mx.softmax(model.read_semantic_logits(z_eff_s1, g_s1_v, cand_zs), axis=-1)
    time_log1p = model.read_time_log1p_secs(z_eff_s1, g_s1_v)

    h_0 = model.reason_init(z_eff_s1[None, :], g_s1_v[None, :])
    film_worlds = model.reason_film_payouts(
        h_0,
        z_eff_s1[None, :],
        g_s1_v[None, :],
        last_quoted_mid=mx.array([scalar_item.quoted_mid], dtype=mx.float32),
    )[0]

    mx.eval(src_z, init_p, stepped_p, combo_m1_p, sem_probs, time_log1p, film_worlds)
    time_secs = float(math.expm1(float(np.array(time_log1p, dtype=np.float32).item())))
    return {
        "semantic_block": [float(v) for v in blk_np.tolist()],
        "expected_src_vec_z": [float(v) for v in np.array(src_z, dtype=np.float32).tolist()],
        "expected_init_p_yes": float(np.array(init_p, dtype=np.float32).item()),
        "expected_stepped_p_yes": float(np.array(stepped_p, dtype=np.float32).item()),
        "expected_combo_m1_p_yes": float(np.array(combo_m1_p, dtype=np.float32).item()),
        "semantic_label_blocks": [[float(v) for v in c.tolist()] for c in cand_blocks],
        "expected_sem_probs": [float(v) for v in np.array(sem_probs, dtype=np.float32).tolist()],
        "expected_time_horizon_secs": time_secs,
        "expected_film_world_payouts": [
            float(v) for v in np.array(film_worlds, dtype=np.float32).tolist()
        ],
    }


def export_verified_bundle(
    model: ZStarModel,
    dataset: PermittedDataset,
    cal: ProperScoreOosReport,
    out_dir: Path,
    probe_block: np.ndarray,
    *,
    escrow_e_value: Fraction | None = None,
    kl_certificate: dict[str, object] | None = None,
    model_id: str = "semarb-zstar-v5-kernel-mlx",
    parent_bundle_digest: str | None = None,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    named = model.ordered_named_tensors()
    flat_chunks: list[np.ndarray] = []
    tensor_meta: list[dict[str, Any]] = []
    offset = 0
    for name, arr in named:
        mx.eval(arr)
        np_arr = np.ascontiguousarray(np.array(arr, dtype=np.float32))
        if not np.all(np.isfinite(np_arr)):
            raise ValueError(f"Non-finite weights in tensor {name}")
        length = int(np_arr.size)
        tensor_meta.append(
            {
                "name": name,
                "shape": [int(d) for d in np_arr.shape],
                "offset_floats": offset,
                "len_floats": length,
            }
        )
        flat_chunks.append(np_arr.reshape(-1))
        offset += length

    all_weights = np.concatenate(flat_chunks, axis=0).astype("<f4")
    weights_bytes = all_weights.tobytes()
    weights_sha256 = hashlib.sha256(weights_bytes).hexdigest()

    eval_digest = hashlib.sha256(b"semarb-permitted-v5-exporter").hexdigest()
    oos_issued_steps = [t.issued_permitted_step for t in dataset.oos_all]
    selected_step = max(
        (t.issued_permitted_step for t in (dataset.prior_val or dataset.prior_train)),
        default=0,
    )
    issued_step = min(oos_issued_steps) if oos_issued_steps else selected_step
    revealed_step = max(dataset.final_permitted_step, issued_step + 1)

    proper_brier_str = (
        f"{cal.model_brier.numerator}/{cal.model_brier.denominator}"
        if cal.model_brier is not None
        else None
    )
    escrow_str = (
        f"{escrow_e_value.numerator}/{escrow_e_value.denominator}"
        if escrow_e_value is not None
        else None
    )
    usd_delta = cal.taped_fills.realized_balance_delta_by_currency.get("USD")
    realized_usd_str = (
        f"{usd_delta.numerator}/{usd_delta.denominator}"
        if (cal.taped_fills.fill_count > 0 and usd_delta is not None)
        else None
    )

    manifest: dict[str, Any] = {
        "architecture_version": ARCHITECTURE_VERSION,
        "model_id": model_id,
        "spec": model.spec.to_dict(),
        "evaluator_version_digest": eval_digest,
        "parent_bundle_digest": parent_bundle_digest,
        "information_term": dataset.information_term,
        "permitted_training_digest": dataset.permitted_training_digest,
        "weights_sha256": weights_sha256,
        "tensors": tensor_meta,
        "calibration": [
            {
                "scope_id": cal.scope_id,
                "population_id": cal.population_id,
                "causal_selected_step": selected_step,
                "causal_issued_step": issued_step,
                "causal_revealed_step": revealed_step,
                "proper_brier": proper_brier_str,
                "escrow_e_value": escrow_str,
                "kl_certificate": kl_certificate,
                "realized_net_cash_usd": realized_usd_str,
            }
        ],
    }
    manifest["bundle_digest"] = compute_canonical_bundle_digest(manifest)

    (out_dir / "weights.bin").write_bytes(weights_bytes)
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    parity_probe = compute_rust_parity_probe(model, probe_block)
    (out_dir / "parity_probe.json").write_text(
        json.dumps(parity_probe, indent=2) + "\n", encoding="utf-8"
    )
    return manifest


def train_from_permitted_export(
    *,
    export_jsonl_path: Path | str,
    selection_cut_next: int,
    validation_cut_next: int | None = None,
    window_end_cut_next: int | None = None,
    out_dir: Path = DEFAULT_OUT_DIR,
    encoder: SemanticEncoderLike | None = None,
    spec: ArchSpec = ArchSpec(),
    epochs: int = 16,
    lr: float = 3.5e-4,
    window_size: int = 256,
    streaming: bool = False,
    kl_survival_alpha: Fraction | None = Fraction(1, 20),
    scope_id: str = "permitted_universe_causal",
    population_id: str = "cut_authenticated_oos_population",
    seed: int = 42,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    enc = BgeSemanticBlockEncoder() if encoder is None else encoder
    ds = load_permitted_dataset(
        export_jsonl_path,
        enc,
        selection_cut_next=selection_cut_next,
        validation_cut_next=validation_cut_next,
        window_end_cut_next=window_end_cut_next,
        d_sem=spec.d_sem,
        materialize_timeline=not streaming,
    )
    if not ds.prior_train:
        raise ValueError("No resolved PriorToSelectionCut training trajectories available")
    if not ds.oos_all:
        raise ValueError("No OutOfSampleFromSelectionCut issued trajectories available")

    joint_mod = JointTrainingModule(spec=spec, num_tasks=NUM_TASKS, seed=seed)
    mx.eval(joint_mod.parameters())
    optimizer = optim.AdamW(learning_rate=lr, weight_decay=8.0e-2)

    val_items = ds.prior_val if ds.prior_val else ds.prior_train

    def _val_score() -> float:
        vp, _, _ = evaluate_cohort_on_universe(
            joint_mod.zstar,
            ds,
            val_items,
            max_cut_next=ds.selection_cut_next,
            detach_window_size=window_size,
        )
        sq = [
            (p - float(t.outcome_y)) ** 2
            for p, t in zip(vp, val_items)
            if t.outcome_y is not None
        ]
        return float(np.mean(sq)) if sq else 0.0

    best_val = _val_score()
    best_epoch = 0
    best_snap = _snapshot_weights(joint_mod.zstar)

    for ep in range(1, epochs + 1):
        if streaming:
            train_epoch_streaming(
                joint_mod,
                optimizer,
                export_jsonl_path,
                ds,
                ds.prior_train,
                window_size=window_size,
            )
        else:
            train_epoch_windowed(
                joint_mod,
                optimizer,
                ds,
                ds.prior_train,
                window_size=window_size,
            )
        vs = _val_score()
        if vs < best_val:
            best_val = vs
            best_epoch = ep
            best_snap = _snapshot_weights(joint_mod.zstar)

    _restore_weights(joint_mod.zstar, best_snap)

    oos_probs_all, oos_m1_probs_all, _ = evaluate_cohort_on_universe(
        joint_mod.zstar, ds, ds.oos_all, detach_window_size=window_size
    )
    all_oos_fills = [f for t in ds.oos_all for f in t.recorded_fills]

    bin_indices = [
        i
        for i, t in enumerate(ds.oos_all)
        if t.outcome_y is not None or t.censoring_status == "right_censored"
    ]
    if not bin_indices:
        bin_indices = list(range(len(ds.oos_all)))
    bin_oos = [ds.oos_all[i] for i in bin_indices]
    oos_probs = [oos_probs_all[i] for i in bin_indices]
    oos_m1_probs = [oos_m1_probs_all[i] for i in bin_indices]
    oos_outcomes = [t.outcome_y for t in bin_oos]
    oos_unit_baselines = [
        t.last_quoted_mid
        if (t.last_quoted_mid is not None and 0.0 < t.last_quoted_mid < 1.0)
        else None
        for t in bin_oos
    ]
    cal = compute_proper_score_report(
        probs=oos_probs,
        minute_one_probs=oos_m1_probs,
        baseline_prices=oos_unit_baselines,
        outcomes=oos_outcomes,
        clusters=[t.event_cluster for t in bin_oos],
        observation_ages_ns=[t.observation_age_ns for t in bin_oos],
        taped_fills=all_oos_fills,
        scope_id=scope_id,
        population_id=population_id,
    )
    n_oos_nonbinary_graded = sum(
        1
        for t in ds.oos_all
        if t.censoring_status != "right_censored"
        and t.outcome_y is None
        and t.outcome_cash is not None
    )
    n_oos_multiclass_dist = sum(
        1
        for t in ds.oos_all
        if t.censoring_status != "right_censored" and t.outcome_dist_probs is not None
    )
    escrow_e_val = compute_exact_grow_escrow_e_value(oos_probs, oos_unit_baselines, oos_outcomes)
    kl_cert = (
        compute_exact_kl_ball_certificate(
            outcomes=oos_outcomes,
            pred_yes_probs=oos_probs,
            scope_id=scope_id,
            population_id=population_id,
            survival_alpha=kl_survival_alpha,
        )
        if kl_survival_alpha is not None
        else None
    )

    probe_item = next((t for t in ds.oos_all if t.has_admitted_source_text), ds.oos_all[0])
    manifest = export_verified_bundle(
        joint_mod.zstar,
        ds,
        cal,
        out_dir,
        probe_item.semantic_blocks[0],
        escrow_e_value=escrow_e_val,
        kl_certificate=kl_cert,
    )

    mx.eval(joint_mod.task_weights.log_vars)
    learned_task_log_vars = [
        round(float(v), 4)
        for v in np.array(joint_mod.task_weights.log_vars, dtype=np.float32).tolist()
    ]

    summary = {
        "architecture_version": ARCHITECTURE_VERSION,
        "tensor_count": len(manifest["tensors"]),
        "device": str(mx.default_device()),
        "streaming": streaming,
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "export_path": ds.export_path,
        "bundle_digest": manifest["bundle_digest"],
        "weights_sha256": manifest["weights_sha256"],
        "permitted_training_digest": ds.permitted_training_digest,
        "selection_cut_next": ds.selection_cut_next,
        "validation_cut_next": ds.validation_cut_next,
        "window_end_cut_next": ds.window_end_cut_next,
        "window_size": window_size,
        "n_prior_train": len(ds.prior_train),
        "n_prior_val": len(ds.prior_val),
        "selected_epoch": best_epoch,
        "learned_task_log_vars": learned_task_log_vars,
        "escrow_e_value": (
            f"{escrow_e_val.numerator}/{escrow_e_val.denominator}"
            if escrow_e_val is not None
            else None
        ),
        "has_verified_kl_certificate": kl_cert is not None,
        "n_oos_issued": cal.n_oos_issued,
        "n_oos_resolved": cal.n_oos_resolved,
        "n_oos_censored": cal.n_oos_censored,
        "n_oos_nonbinary_graded": n_oos_nonbinary_graded,
        "n_oos_multiclass_dist": n_oos_multiclass_dist,
        "n_resolved_clusters": cal.n_resolved_clusters,
        "oos_model_brier": round(float(cal.model_brier), 6) if cal.model_brier is not None else None,
        "oos_model_brier_censoring_bracket": [
            round(float(cal.model_brier_censoring_lo), 6),
            round(float(cal.model_brier_censoring_hi), 6),
        ],
        "oos_baseline_brier": (
            round(float(cal.baseline_brier), 6) if cal.baseline_brier is not None else None
        ),
        "oos_baseline_brier_censoring_bracket": [
            round(float(cal.baseline_brier_censoring_lo), 6),
            round(float(cal.baseline_brier_censoring_hi), 6),
        ],
        "oos_minute_one_brier": (
            round(float(cal.minute_one_brier), 6) if cal.minute_one_brier is not None else None
        ),
        "oos_minute_one_censoring_bracket": [
            round(float(cal.minute_one_brier_censoring_lo), 6),
            round(float(cal.minute_one_brier_censoring_hi), 6),
        ],
        "oos_cluster_model_brier": (
            round(float(cal.cluster_model_brier), 6)
            if cal.cluster_model_brier is not None
            else None
        ),
        "oos_cluster_baseline_brier": (
            round(float(cal.cluster_baseline_brier), 6)
            if cal.cluster_baseline_brier is not None
            else None
        ),
        "oos_cluster_brier_diff_t_stat": cal.cluster_brier_diff_t_stat,
        "oos_mean_resolved_loglik": (
            round(cal.mean_resolved_loglik, 6) if cal.mean_resolved_loglik is not None else None
        ),
        "oos_observation_age_ns": {
            "count_with_age": cal.observation_age.count_with_age,
            "count_without_prior_obs": cal.observation_age.count_without_prior_obs,
            "min": cal.observation_age.min_age_ns,
            "median": cal.observation_age.median_age_ns,
            "p90": cal.observation_age.p90_age_ns,
            "max": cal.observation_age.max_age_ns,
        },
        "taped_fills": {
            "fill_count": cal.taped_fills.fill_count,
            "total_fees_by_currency": {
                k: f"{v.numerator}/{v.denominator}"
                for k, v in cal.taped_fills.total_fees_by_currency.items()
            },
            "realized_balance_delta_by_currency": {
                k: f"{v.numerator}/{v.denominator}"
                for k, v in cal.taped_fills.realized_balance_delta_by_currency.items()
            },
        },
    }
    (out_dir / "training_report.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Batched cross-entity streaming co-trainer & exporter for kernel-native semarb-zstar-v5 WeightBundle"
    )
    parser.add_argument("--export-jsonl", required=True, type=Path)
    parser.add_argument("--selection-cut-next", required=True, type=int)
    parser.add_argument("--validation-cut-next", type=int, default=None)
    parser.add_argument("--window-end-cut-next", type=int, default=None)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--epochs", type=int, default=16)
    parser.add_argument("--lr", type=float, default=3.5e-4)
    parser.add_argument("--window-size", type=int, default=256)
    parser.add_argument("--streaming", action="store_true")
    args = parser.parse_args()

    summary = train_from_permitted_export(
        export_jsonl_path=args.export_jsonl,
        selection_cut_next=args.selection_cut_next,
        validation_cut_next=args.validation_cut_next,
        window_end_cut_next=args.window_end_cut_next,
        out_dir=args.out_dir,
        epochs=args.epochs,
        lr=args.lr,
        window_size=args.window_size,
        streaming=args.streaming,
    )
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
