"""Apple Silicon Metal GPU (`mlx`) cross-entity streaming co-trainer & exporter over authenticated
`PermittedTransitionBatch` streams exported by `rust/dataset/src/export.rs`.

Canonical `semarb-zstar-v3` invariants (`docs/CENTRE_CANONICAL_ARCHITECTURE.md`):
1. **Six orthogonal lossless typed ingress encoders** (`enc.book`, `enc.s1`, `enc.cash`, `enc.exec`,
   `enc.ref`, `enc.prov`) — ZERO `d_obs = 32` overloaded feature tables;
2. **Live bidirectional cross-entity attention (`xent.*`)** on EVERY SSM step (`c_rel`), minute-one
   init, read (`z_eff`), multi-subject `pool_subject_set` (`z_scope`), and `RecurrentReasoner`,
   respecting chronological `SourceWithdrawal` in-step;
3. **Windowed streaming truncated-BPTT (`train_epoch_windowed`)** carrying detached state
   (`mx.stop_gradient`) across bounded windows so memory stays O(window_size) from unit tests to
   50M-frame multi-venue tapes;
4. **100% live gradients across ALL 94 tensors:** real concurrent cross-entity exogenous shocks
   `delta_g_exog` into `predict_dynamics`, real differentiable 2-step CEGIS `Refuted`/`Established`
   feedback loop into `RecurrentReasoner` (`reas.film`, `reas.prop`, `reas.voi`), open-vocabulary
   semantic multi-class scoring (`read.sem`), learned positive time-to-event horizon (`read.time`),
   general continuous `last_quoted_mid` in `R` (`read.prob` + `read.cash`), real taped after-fee
   funded net cash + capital velocity + counterfactual acquisition VoI (`val.cont`), exact
   1-Lipschitz Eq. 3 bisimulation, and Eq. 4 block-permutation invariance — ALL combined via
   learned Kendall-Gal `TaskUncertaintyWeights` (ZERO hand-tuned scalar loss weights, ZERO
   arbitrary thresholds!).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import struct
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import mlx.core as mx
import mlx.nn as nn
import mlx.optimizers as optim
import numpy as np

from model.architecture import ARCHITECTURE_VERSION, ArchSpec, ZStarModel, softplus_mlx
from model.calibration import ProperScoreOosReport, compute_proper_score_report
from model.permitted_dataset import (
    PermittedDataset,
    PermittedTrajectory,
    SemanticEncoderLike,
    UniverseTimelineStep,
    extract_typed_ingress,
    load_permitted_dataset,
)
from model.semantic_blocks import BgeSemanticBlockEncoder

DEFAULT_OUT_DIR = Path(__file__).resolve().parent / "artifacts/first_real_bundle"
NUM_TASKS = 10


class TaskUncertaintyWeights(nn.Module):
    """Homoscedastic multi-task uncertainty weighting (`Kendall, Gal & Cipolla` — ZERO hand-tuned
    scalar loss weights!). All `log_vars` initialize at `0.0` and adapt jointly during optimization."""

    def __init__(self, num_tasks: int = NUM_TASKS) -> None:
        super().__init__()
        self.log_vars = mx.zeros((num_tasks,), dtype=mx.float32)

    def combine(self, task_losses: list[mx.array]) -> mx.array:
        total = mx.array(0.0, dtype=mx.float32)
        for idx, loss_k in enumerate(task_losses):
            s_k = self.log_vars[idx]
            total = total + (0.5 * mx.exp(-s_k) * loss_k + 0.5 * s_k)
        return total


class JointTrainingModule(nn.Module):
    """Pairs canonical 94-tensor `ZStarModel` with learned `TaskUncertaintyWeights` (only
    `ZStarModel`'s 94 canonical tensors are exported into `WeightBundle`!)."""

    def __init__(self, spec: ArchSpec = ArchSpec(), num_tasks: int = NUM_TASKS, seed: int = 42) -> None:
        super().__init__()
        self.zstar = ZStarModel(spec=spec, seed=seed)
        self.task_weights = TaskUncertaintyWeights(num_tasks=num_tasks)


@dataclass
class PosingRolloutSnapshot:
    posing_id: int
    s_vec: mx.array  # `[d_z]`
    s_vec_rev: mx.array  # `[d_z]` for exact Eq. 4 block-permutation gauge invariance
    z_eff_0: mx.array  # `[d_z]` live contextualized minute-one latent
    g_0: mx.array  # `[d_g]`
    z_eff_cur: mx.array  # `[d_z]` live contextualized current latent
    z_scope: mx.array  # `[d_z]` attention-pooled multi-subject latent
    g_cur: mx.array  # `[d_g]`
    z_eff_prev: mx.array  # `[d_z]` contextualized latent before most recent step
    g_prev: mx.array  # `[d_g]`
    delta_g_exog: mx.array  # `[d_exog]` real concurrent cross-entity shock from other entities
    last_tau: mx.array  # `[1]`


def _project_exog_shock(delta_g: mx.array, d_exog: int) -> mx.array:
    """Deterministically project concurrent cross-entity `delta_g in R^{d_g}` into `R^{d_exog}`."""
    d_g = int(delta_g.shape[-1])
    if d_g == d_exog:
        return delta_g
    if d_g > d_exog:
        return delta_g[:d_exog]
    pad = mx.zeros((d_exog - d_g,), dtype=mx.float32)
    return mx.concatenate([delta_g, pad], axis=-1)


def _new_rollout_carry(spec: ArchSpec) -> dict[str, Any]:
    return {
        "g_cur": mx.zeros((spec.d_g,), dtype=mx.float32),
        "subject_states": {},
    }


def _detach_rollout_carry(carry: dict[str, Any]) -> dict[str, Any]:
    """Detach carry tensors across T-BPTT window boundaries so Metal graphs stay O(window_size)."""
    detached_subjs: dict[tuple[str, str], dict[str, Any]] = {}
    for skey, st in carry["subject_states"].items():
        detached_subjs[skey] = {
            "pdigs": st["pdigs"],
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
    return {
        "g_cur": mx.stop_gradient(carry["g_cur"]),
        "subject_states": detached_subjs,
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
    mx.eval(*arrs)


def _rollout_steps(
    model: ZStarModel,
    dataset: PermittedDataset,
    steps: list[UniverseTimelineStep],
    traj_by_pid: dict[int, PermittedTrajectory],
    carry: dict[str, Any],
) -> tuple[dict[int, PosingRolloutSnapshot], dict[str, Any]]:
    """Run one chronological cross-entity slice matching `rust/latent/src/engine.rs` 1:1!"""
    spec = model.spec
    g_cur: mx.array = carry["g_cur"]
    subject_states: dict[tuple[str, str], dict[str, Any]] = {
        k: dict(v) for k, v in carry["subject_states"].items()
    }
    zero_z = mx.zeros((spec.d_z,), dtype=mx.float32)
    zero_exog = mx.zeros((spec.d_exog,), dtype=mx.float32)
    lam_s = softplus_mlx(model.ssm_log_lambda)

    # Window-local source encoding cache so `src.*` receives live gradients inside EVERY window!
    single_src_cache: dict[str, tuple[mx.array, mx.array]] = {}
    multi_src_cache: dict[tuple[str, ...], tuple[mx.array, mx.array]] = {}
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

    def _gather_ctx(
        active_source_digests: tuple[str, ...],
        *,
        exclude_digests: tuple[str, ...] = (),
        exclude_subject: tuple[str, str] | None = None,
    ) -> list[mx.array]:
        ctx: list[mx.array] = []
        excl_set = set(exclude_digests)
        for pd in active_source_digests:
            if pd in excl_set:
                continue
            enc = _encode_single(pd)
            if enc is not None:
                ctx.append(enc[0])
        for other_k in sorted(subject_states.keys()):
            if other_k != exclude_subject:
                ctx.append(subject_states[other_k]["f_cur"])
        return ctx

    def _ensure_subject(
        skey: tuple[str, str],
        subj_pdigs: tuple[str, ...],
        univ_pdigs: tuple[str, ...],
        g_now: mx.array,
    ) -> dict[str, Any]:
        existing = subject_states.get(skey)
        if existing is not None:
            if subj_pdigs and existing["pdigs"] != subj_pdigs:
                existing["pdigs"] = subj_pdigs
            return existing
        s_vec, _ = _encode_digests(subj_pdigs)
        ctx_init = _gather_ctx(univ_pdigs, exclude_digests=subj_pdigs, exclude_subject=skey)
        if subj_pdigs:
            f_0 = model.cross_entity_init_subject(s_vec, ctx_init, g_now)
        else:
            f_0 = zero_z
        ctx_read_0 = _gather_ctx(univ_pdigs, exclude_subject=skey)
        z_eff_0 = model.contextualize_subject(f_0, ctx_read_0)
        st = {
            "pdigs": subj_pdigs,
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
        subject_states[skey] = st
        return st

    for step in steps:
        skey = step.subject_key
        st = _ensure_subject(
            skey, step.subject_source_digests, step.universe_active_source_digests, g_cur
        )

        if step.ingress is not None:
            # Capture REAL concurrent cross-entity exogenous shock caused by OTHER entities!
            dg_other = g_cur - st["g_after_last_step"]
            exog_vec = _project_exog_shock(dg_other, spec.d_exog)

            f_prev = st["f_cur"]
            g_prev = g_cur
            ctx_step = _gather_ctx(step.universe_active_source_digests, exclude_subject=skey)
            z_eff_prev = model.contextualize_subject(f_prev, ctx_step)

            u_t = model.encode_ingress(
                step.ingress.family, step.ingress.tokens, step.ingress.prov_vec
            )
            f_dec = mx.exp(-lam_s * float(step.tau)) * f_prev
            c_rel_step = model.cross_entity_attend(f_dec, ctx_step)

            tau_mx = mx.array([[step.tau]], dtype=mx.float32)
            sig_mx = mx.array([[step.sigma_dt]], dtype=mx.float32)
            tau_g_mx = mx.array([[step.tau_g]], dtype=mx.float32)
            f_next, g_next = model.step_ssm(
                f_prev[None, :],
                c_rel_step[None, :],
                u_t[None, :],
                g_prev[None, :],
                tau_mx,
                sig_mx,
                tau_g=tau_g_mx,
            )
            g_cur = g_next[0]
            st["z_eff_prev"] = z_eff_prev
            st["g_prev"] = g_prev
            st["f_cur"] = f_next[0]
            st["g_after_last_step"] = g_cur
            st["delta_g_exog"] = exog_vec
            st["last_tau"] = mx.array([step.tau], dtype=mx.float32)

        for pid in step.issued_posing_ids:
            traj = traj_by_pid.get(pid)
            if traj is None:
                continue
            p_skey = (traj.subject_namespace, traj.subject_key)
            p_st = _ensure_subject(
                p_skey, traj.source_payload_digests, step.universe_active_source_digests, g_cur
            )
            s_vec, s_rev = _encode_digests(traj.source_payload_digests)
            ctx_now = _gather_ctx(step.universe_active_source_digests, exclude_subject=p_skey)
            z_eff_cur = model.contextualize_subject(p_st["f_cur"], ctx_now)

            # Attention-pooled multi-subject scope latent matching `pool_subject_set_latent`!
            if len(traj.all_subject_keys) <= 1:
                z_scope = z_eff_cur
            else:
                z_eff_list: list[mx.array] = []
                for sk in traj.all_subject_keys:
                    if sk == p_skey:
                        z_eff_list.append(z_eff_cur)
                    else:
                        ost = _ensure_subject(sk, (), step.universe_active_source_digests, g_cur)
                        octx = _gather_ctx(step.universe_active_source_digests, exclude_subject=sk)
                        z_eff_list.append(model.contextualize_subject(ost["f_cur"], octx))
                z_scope = model.pool_subject_set(z_eff_list)

            snapshots[pid] = PosingRolloutSnapshot(
                posing_id=pid,
                s_vec=s_vec,
                s_vec_rev=s_rev,
                z_eff_0=p_st["z_eff_0"],
                g_0=p_st["g_0"],
                z_eff_cur=z_eff_cur,
                z_scope=z_scope,
                g_cur=g_cur,
                z_eff_prev=p_st["z_eff_prev"],
                g_prev=p_st["g_prev"],
                delta_g_exog=p_st["delta_g_exog"],
                last_tau=p_st["last_tau"],
            )

    return snapshots, {"g_cur": g_cur, "subject_states": subject_states}


def rollout_universe(
    model: ZStarModel,
    dataset: PermittedDataset,
    *,
    max_cut_next: int | None = None,
) -> dict[int, PosingRolloutSnapshot]:
    """Full chronological cross-entity universe rollout matching `rust/latent/src/engine.rs` 1:1."""
    traj_by_pid: dict[int, PermittedTrajectory] = {}
    for coll in (dataset.prior_train, dataset.prior_val, dataset.oos_all):
        for t in coll:
            traj_by_pid[t.posing_id] = t
    steps = [
        s
        for s in dataset.universe_timeline
        if max_cut_next is None or s.tape_cut_next <= max_cut_next
    ]
    snaps, _ = _rollout_steps(
        model, dataset, steps, traj_by_pid, _new_rollout_carry(model.spec)
    )
    return snaps


def _policy_vec_for_move(
    d_act: int,
    *,
    move_slot: int,
    n_subjects: int,
    direct_cost_usd: float,
    incomplete_ratio: float | None = None,
) -> np.ndarray:
    """Policy vector matching `rust/latent/src/engine.rs::move_value` channels!"""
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


def _compute_realization_loss_from_snapshots(
    joint_mod: JointTrainingModule,
    dataset: PermittedDataset,
    active_items: list[PermittedTrajectory],
    snaps: dict[int, PosingRolloutSnapshot],
) -> mx.array:
    """Compute all 10 canonical `semarb-zstar-v3` task losses combined via learned Kendall-Gal
    `TaskUncertaintyWeights` (ZERO hand-tuned loss weights, ZERO dead gradients!)."""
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
    s_vec = mx.stack([snaps[t.posing_id].s_vec for t in active_items], axis=0)
    s_rev = mx.stack([snaps[t.posing_id].s_vec_rev for t in active_items], axis=0)

    # Continuous quoted mid in `R` (for `read.cash` & `reas.film`) and unit `(0, 1)` gate (for `read.prob`):
    quoted_mid_np = np.array(
        [float(t.last_quoted_mid) if t.last_quoted_mid is not None else 0.0 for t in active_items],
        dtype=np.float32,
    )
    has_mid_np = np.array(
        [1.0 if t.last_quoted_mid is not None else 0.0 for t in active_items],
        dtype=np.float32,
    )
    unit_mid_np = np.array(
        [
            float(t.last_quoted_mid)
            if (t.last_quoted_mid is not None and 0.0 < t.last_quoted_mid < 1.0)
            else 0.5
            for t in active_items
        ],
        dtype=np.float32,
    )
    has_unit_mid_np = np.array(
        [
            1.0 if (t.last_quoted_mid is not None and 0.0 < t.last_quoted_mid < 1.0) else 0.0
            for t in active_items
        ],
        dtype=np.float32,
    )
    quoted_mid = mx.array(quoted_mid_np)
    has_mid = mx.array(has_mid_np)
    unit_mid = mx.array(unit_mid_np)
    has_unit_mid = mx.array(has_unit_mid_np)

    # Task 0 & 1: Proper binary/prob BCE + Brier + minute-one BCE (`read.prob`)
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

    m1_bce_vec = nn.losses.binary_cross_entropy(m1_logits, y_prob, with_logits=True, reduction="none")
    l_m1 = mx.sum(prob_mask * m1_bce_vec) / prob_denom

    # Task 2: Unbounded graded cash completion Laplace NLL (`read.cash` with continuous `last_quoted_mid`!)
    cash_mid, cash_hw = model.read_cash_params(
        z_eff_cur, g_cur, last_quoted_mid=quoted_mid, has_quoted_mid=has_mid
    )
    cash_y_np = np.array(
        [float(t.outcome_cash) if t.outcome_cash is not None else 0.0 for t in active_items],
        dtype=np.float32,
    )
    cash_mask_np = np.array(
        [1.0 if t.outcome_cash is not None else 0.0 for t in active_items], dtype=np.float32
    )
    cash_y = mx.array(cash_y_np)
    cash_mask = mx.array(cash_mask_np)
    cash_denom = mx.maximum(mx.sum(cash_mask), 1.0)
    safe_hw = mx.maximum(cash_hw, 1e-6)
    l_cash = mx.sum(cash_mask * (mx.abs(cash_y - cash_mid) / safe_hw + mx.log(safe_hw))) / cash_denom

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
                lbl_mat = mx.stack(lbl_vecs, axis=0)  # [C, d_z]
                logits_c = model.read_semantic_logits(z_eff_cur[idx], g_cur[idx], lbl_mat)  # [C]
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
    time_target_np = np.array(
        [
            math.log1p(float(t.capital_occupancy_secs))
            if (t.capital_occupancy_secs is not None and t.capital_occupancy_secs >= 0.0)
            else 0.0
            for t in active_items
        ],
        dtype=np.float32,
    )
    time_mask_np = np.array(
        [
            1.0
            if (t.capital_occupancy_secs is not None and t.capital_occupancy_secs >= 0.0)
            else 0.0
            for t in active_items
        ],
        dtype=np.float32,
    )
    time_target = mx.array(time_target_np)
    time_mask = mx.array(time_mask_np)
    l_time = mx.sum(time_mask * ((pred_time_log1p - time_target) ** 2)) / mx.maximum(
        mx.sum(time_mask), 1.0
    )

    # Task 5: Real funded continuation value & capital velocity (`val.cont` on attention-pooled `z_scope`!)
    venue_pol = mx.array(
        np.stack(
            [
                _policy_vec_for_move(
                    spec.d_act,
                    move_slot=0,
                    n_subjects=len(t.all_subject_keys),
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
    pred_vel = softplus_mlx(cont_venue[:, 1])
    l_funded_vel = mx.sum(vel_mask * ((pred_vel - mx.maximum(funded_vel, 0.0)) ** 2)) / mx.maximum(
        mx.sum(vel_mask), 1.0
    )

    acq_pol = mx.array(
        np.stack(
            [
                _policy_vec_for_move(
                    spec.d_act,
                    move_slot=1,
                    n_subjects=len(t.all_subject_keys),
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

    # Task 6: Action- & REAL concurrent exogenous-shock-conditioned dynamics Gaussian NLL (`dyn.*`)
    pred_mu, pred_var = model.predict_dynamics(
        z_eff_prev, g_prev, venue_pol, delta_g_exog, last_tau
    )
    target_z = mx.stop_gradient(z_eff_cur)
    safe_var = mx.maximum(pred_var, 1e-6)
    l_dyn = 0.5 * mx.mean(((target_z - pred_mu) ** 2) / safe_var + mx.log(safe_var))

    # Task 7: REAL Differentiable 2-Step FiLM CEGIS Refutation Loop (`reas.*`, `reas.film`, `reas.prop`)!
    h_0 = model.reason_init(z_scope, g_cur)
    p_0 = model.reason_film_payouts(
        h_0, z_eff_cur, g_cur, last_quoted_mid=quoted_mid, has_quoted_mid=has_mid
    )  # [B, M]
    mean_p0 = mx.mean(p_0, axis=1)
    err_0 = mx.stop_gradient(mx.abs(mean_p0 - cash_y))
    hw_det = mx.stop_gradient(cash_hw)
    mid_det = mx.stop_gradient(cash_mid)
    is_refuted = (err_0 > hw_det).astype(mx.float32) * cash_mask
    is_est = (1.0 - is_refuted) * cash_mask
    asinh_y = mx.arcsinh(cash_y)
    asinh_lo = mx.arcsinh(mid_det - hw_det)
    asinh_hi = mx.arcsinh(mid_det + hw_det)

    # Exact 8-channel layout matching `rust/latent/src/reason.rs::encode_feedback`!
    fb_0 = mx.full((B,), math.log(2.0), dtype=mx.float32)  # ln(step_index + 1) for step_index = 1
    fb_1 = is_est
    fb_2 = is_refuted
    fb_3 = mx.zeros((B,), dtype=mx.float32)
    fb_4 = is_refuted * asinh_y + is_est * asinh_lo
    fb_5 = is_refuted * asinh_y + is_est * asinh_hi
    fb_6 = is_refuted * asinh_y
    fb_7 = is_refuted * math.log(2.0)
    fb_vec = mx.stack([fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_6, fb_7], axis=-1)  # [B, 8]

    h_1, voi_1 = model.reason_step(h_0, z_scope, g_cur, fb_vec)
    p_1 = model.reason_film_payouts(
        h_1, z_eff_cur, g_cur, last_quoted_mid=quoted_mid, has_quoted_mid=has_mid
    )  # [B, M]
    mean_p1 = mx.mean(p_1, axis=1)

    l_reas_pay = (
        mx.sum(cash_mask * (((mean_p0 - cash_y) ** 2) + ((mean_p1 - cash_y) ** 2))) / cash_denom
    )
    reas_err_target = mx.stop_gradient(mx.abs(cash_y - cash_mid))
    reas_voi_pred = mx.mean(softplus_mlx(voi_1[:, :, 0]), axis=1)
    l_reas_voi = mx.sum(cash_mask * ((reas_voi_pred - reas_err_target) ** 2)) / cash_denom

    # Supervise decay-rate row `voi_1[:, :, 1]` against `ln(1 + obs_age_secs)` (or `last_tau`)!
    decay_target_np = np.array(
        [
            math.log1p(float(t.observation_age_ns) / 1e9)
            if (t.observation_age_ns is not None and t.observation_age_ns >= 0)
            else 0.0
            for t in active_items
        ],
        dtype=np.float32,
    )
    decay_target = mx.maximum(mx.array(decay_target_np), last_tau[:, 0])
    reas_decay_pred = mx.mean(softplus_mlx(voi_1[:, :, 1]), axis=1)
    l_reas_decay = mx.mean((reas_decay_pred - decay_target) ** 2)

    # Supervise claim-conditioned proposal head (`reas.prop` — BOTH rows!)
    mean_h1 = mx.mean(h_1, axis=1)  # [B, d_h]
    prop_out = model.reason_proposal_outputs(mean_h1, z_eff_cur, g_cur)  # [B, 2]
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
    l_reas = l_reas_pay + l_reas_voi + l_reas_decay + l_reas_prop

    # Task 8: Exact 1-Lipschitz Eq. 3 Funded Bisimulation (`distZ >= |V_i - V_j|`, ZERO `0.75` margin!)
    if B >= 2:
        z_shifted = mx.concatenate([z_eff_cur[1:], z_eff_cur[:1]], axis=0)
        val_proxy = mx.stop_gradient(cont_venue[:, 0])
        val_shifted = mx.concatenate([val_proxy[1:], val_proxy[:1]], axis=0)
        diff_val = mx.abs(val_proxy - val_shifted)
        pair_dist = mx.sqrt(mx.sum((z_eff_cur - z_shifted) ** 2, axis=-1) + 1e-6)
        l_eq3 = mx.mean(mx.maximum(0.0, diff_val - pair_dist) ** 2)
    else:
        l_eq3 = mx.array(0.0, dtype=mx.float32)

    # Task 9: Exact Eq. 4 variable-length source block permutation gauge invariance!
    l_eq4 = mx.mean(mx.sum((s_vec - s_rev) ** 2, axis=-1))

    return joint_mod.task_weights.combine(
        [l_prob, l_m1, l_cash, l_sem, l_time, l_cont, l_dyn, l_reas, l_eq3, l_eq4]
    )


def _cross_entity_realization_loss(
    joint_mod: JointTrainingModule,
    dataset: PermittedDataset,
    train_items: list[PermittedTrajectory],
) -> mx.array:
    """Single-window full-prefix loss helper (exact equivalence with 1-window T-BPTT)."""
    snaps = rollout_universe(joint_mod.zstar, dataset, max_cut_next=dataset.selection_cut_next)
    active_items = [t for t in train_items if t.posing_id in snaps]
    return _compute_realization_loss_from_snapshots(joint_mod, dataset, active_items, snaps)


def train_epoch_windowed(
    joint_mod: JointTrainingModule,
    optimizer: optim.Optimizer,
    dataset: PermittedDataset,
    train_items: list[PermittedTrajectory],
    *,
    window_size: int = 256,
) -> float:
    """Streaming truncated-BPTT epoch over chronological windows of `dataset.universe_timeline`
    up to `dataset.selection_cut_next`, detaching `(g_t, F_t)` cleanly at every window boundary!"""
    if window_size <= 0:
        raise ValueError(f"window_size must be positive, got {window_size}")

    prior_steps = [
        s for s in dataset.universe_timeline if s.tape_cut_next <= dataset.selection_cut_next
    ]
    train_by_pid = {t.posing_id: t for t in train_items}
    all_traj_by_pid: dict[int, PermittedTrajectory] = {}
    for coll in (dataset.prior_train, dataset.prior_val, dataset.oos_all):
        for t in coll:
            all_traj_by_pid[t.posing_id] = t

    carry = _new_rollout_carry(joint_mod.zstar.spec)
    total_loss = 0.0
    n_updates = 0

    for start in range(0, len(prior_steps), window_size):
        win_steps = prior_steps[start : start + window_size]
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

        # Advance carry state cleanly with updated parameters for the next window!
        _, carry = _rollout_steps(
            joint_mod.zstar, dataset, win_steps, all_traj_by_pid, carry_detached
        )
        _eval_rollout_carry(carry)

    return total_loss / max(1, n_updates)


def evaluate_cohort_on_universe(
    model: ZStarModel,
    dataset: PermittedDataset,
    items: list[PermittedTrajectory],
    *,
    max_cut_next: int | None = None,
) -> tuple[list[float], list[float], np.ndarray]:
    """Evaluate `items` strictly along the chronological live-`xent` cross-entity universe rollout!"""
    if not items:
        return [], [], np.zeros((0, model.spec.d_z), dtype=np.float32)
    snaps = rollout_universe(model, dataset, max_cut_next=max_cut_next)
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


def _hash_rat_str(h: Any, rat_str: str) -> None:
    parts = rat_str.split("/")
    num = int(parts[0])
    den = int(parts[1]) if len(parts) == 2 else 1
    h.update(num.to_bytes(16, byteorder="little", signed=True))
    h.update(den.to_bytes(16, byteorder="little", signed=False))


def compute_canonical_bundle_digest(manifest: dict[str, Any]) -> str:
    """Bit-exact mirror of `rust/latent/src/bundle.rs::compute_bundle_digest` (`semarb-zstar-v3`,
    8-field `ArchSpec` with ZERO `d_obs`!)."""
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
                _hash_rat_str(h, c[opt_key])
        kl = c["kl_certificate"]
        if kl is None:
            h.update(b"\x00")
        else:
            h.update(b"\x01")
            h.update(struct.pack("<Q", int(kl["sample_count_t"])))
            _hash_rat_str(h, kl["min_observed_likelihood"])
            _hash_rat_str(h, kl["log_regret_bound_r"])
            _hash_rat_str(h, kl["survival_alpha"])
            _hash_rat_str(h, kl["kl_radius_upper_rho"])
            _hash_str(h, kl["scope_id"])
            _hash_str(h, kl["population_id"])
        if c["realized_net_cash_usd"] is None:
            h.update(b"\x00")
        else:
            h.update(b"\x01")
            _hash_rat_str(h, c["realized_net_cash_usd"])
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
    """Compute exact `semarb-zstar-v3` Rust-vs-MLX parity probe matching
    `rust/latent/tests/contracts.rs::verify_exported_mlx_bundle_parity_if_present` across
    `src.*`, minute-one `init` + `xent` contextualized read, orthogonal `enc.book` + live `xent`
    SSM step, `read.sem`, `read.time`, and FiLM `RecurrentReasoner`!"""
    blk_np = probe_block.astype(np.float32)
    blk_mx = mx.array(blk_np)[None, :]
    src_z = model.encode_source_blocks(blk_mx)
    g_zero = mx.zeros((model.spec.d_g,), dtype=mx.float32)

    # Minute-one init: binding itself is excluded from ctx -> empty ctx -> c_rel = src_z.
    f_init = model.init_subject_from_meaning(src_z, src_z, g_zero)
    # Read immediately after init: ctx = [src_z] -> live contextualize_subject!
    z_eff_init = model.contextualize_subject(f_init, [src_z])
    init_p = mx.sigmoid(model.read_prob_logit(z_eff_init, g_zero, last_quoted_mid=None))

    trade_assertion = {
        "content": {
            "kind": "TradePrint",
            "price": "65/100",
            "size": "25/1",
            "aggressor_side": "Buy",
        },
        "force": "Constitutive",
        "stratum": "RecordObs",
    }
    trade_item = extract_typed_ingress(trade_assertion, {"streams": []})
    assert trade_item.quoted_mid is not None
    u_t = model.encode_ingress(trade_item.family, trade_item.tokens, trade_item.prov_vec)
    # tau=0 => f_dec == f_init; ctx = [src_z] => c_rel = cross_entity_attend(f_init, [src_z]).
    c_rel_step = model.cross_entity_attend(f_init, [src_z])
    f_s1, g_s1 = model.step_ssm(
        f_init[None, :],
        c_rel_step[None, :],
        u_t[None, :],
        g_zero[None, :],
        mx.zeros((1, 1), dtype=mx.float32),
        mx.zeros((1, 1), dtype=mx.float32),
    )
    z_eff_s1 = model.contextualize_subject(f_s1[0], [src_z])
    stepped_p = mx.sigmoid(
        model.read_prob_logit(
            z_eff_s1,
            g_s1[0],
            last_quoted_mid=mx.array(trade_item.quoted_mid, dtype=mx.float32),
        )
    )

    # 3 distinct deterministic semantic label candidate blocks (`read.sem` parity)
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
    sem_probs = mx.softmax(model.read_semantic_logits(z_eff_s1, g_s1[0], cand_zs), axis=-1)

    # Learned time-to-event horizon (`read.time` parity)
    time_log1p = model.read_time_log1p_secs(z_eff_s1, g_s1[0])

    # FiLM multi-world `RecurrentReasoner` cash payouts (`reas.film` + `read.cash` parity)
    h_0 = model.reason_init(z_eff_s1[None, :], g_s1[0][None, :])
    film_worlds = model.reason_film_payouts(
        h_0,
        z_eff_s1[None, :],
        g_s1[0][None, :],
        last_quoted_mid=mx.array([trade_item.quoted_mid], dtype=mx.float32),
    )[0]

    mx.eval(src_z, init_p, stepped_p, sem_probs, time_log1p, film_worlds)
    time_secs = float(math.expm1(float(np.array(time_log1p, dtype=np.float32).item())))
    return {
        "semantic_block": [float(v) for v in blk_np.tolist()],
        "expected_src_vec_z": [float(v) for v in np.array(src_z, dtype=np.float32).tolist()],
        "expected_init_p_yes": float(np.array(init_p, dtype=np.float32).item()),
        "expected_stepped_p_yes": float(np.array(stepped_p, dtype=np.float32).item()),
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
    model_id: str = "semarb-zstar-v3-cross-entity-mlx",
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

    eval_digest = hashlib.sha256(b"semarb-permitted-transition-exporter-v3").hexdigest()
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
                "escrow_e_value": None,
                "kl_certificate": None,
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
            joint_mod.zstar, ds, val_items, max_cut_next=ds.selection_cut_next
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

    # Evaluate ALL issued OOS posings chronologically across the full cross-entity universe!
    oos_probs, oos_m1_probs, _ = evaluate_cohort_on_universe(joint_mod.zstar, ds, ds.oos_all)
    all_oos_fills = [f for t in ds.oos_all for f in t.recorded_fills]
    oos_unit_baselines = [
        t.last_quoted_mid
        if (t.last_quoted_mid is not None and 0.0 < t.last_quoted_mid < 1.0)
        else None
        for t in ds.oos_all
    ]
    cal = compute_proper_score_report(
        probs=oos_probs,
        minute_one_probs=oos_m1_probs,
        baseline_prices=oos_unit_baselines,
        outcomes=[t.outcome_y for t in ds.oos_all],
        clusters=[t.event_cluster for t in ds.oos_all],
        observation_ages_ns=[t.observation_age_ns for t in ds.oos_all],
        taped_fills=all_oos_fills,
        scope_id=scope_id,
        population_id=population_id,
    )

    probe_item = next((t for t in ds.oos_all if t.has_admitted_source_text), ds.oos_all[0])
    manifest = export_verified_bundle(
        joint_mod.zstar, ds, cal, out_dir, probe_item.semantic_blocks[0]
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
        "n_oos_issued": cal.n_oos_issued,
        "n_oos_resolved": cal.n_oos_resolved,
        "n_oos_censored": cal.n_oos_censored,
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
        description="Cross-entity co-train and export canonical semarb-zstar-v3 WeightBundle from PermittedTransitionBatch JSONL"
    )
    parser.add_argument("--export-jsonl", required=True, type=Path)
    parser.add_argument("--selection-cut-next", required=True, type=int)
    parser.add_argument("--validation-cut-next", type=int, default=None)
    parser.add_argument("--window-end-cut-next", type=int, default=None)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--epochs", type=int, default=16)
    parser.add_argument("--lr", type=float, default=3.5e-4)
    parser.add_argument("--window-size", type=int, default=256)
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
    )
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
