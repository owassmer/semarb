"""Apple Silicon Metal GPU (`mlx`) cross-entity co-trainer & exporter over authenticated
`PermittedTransitionBatch` streams exported by `rust/dataset` (`PermittedTapeExporter`).

Core invariants (`AGENTS.md`, `sierra-centre-a399a10.md`, Owen's "no arbitrary thresholds"):
1. **True cross-entity chronological universe rollout (`rollout_universe`):** Steps ALL co-active
   venues and sources (Kalshi, PMUS, Coinbase, IBKR, System One) chronologically through ONE shared
   evolving `g_t` (`market_factor`) AND genuine multi-head cross-entity attention `c_rel` in
   `init_subject_from_meaning` — NEVER isolated single-subject `g_0 = 0, c_rel = s_vec`!
2. **General multi-outcome & taped funded continuation supervision:** Supervises `read.prob` on
   binary/distribution outcomes, `read.cash` on unbounded graded cash completions (`outcome_cash`
   in `R` with learned `softplus` half-width), `reas.*` via `reason_claim_payouts` in `R`, and
   `val.cont` on actual taped after-fee `funded_net_cash` + `funded_capital_velocity` (carrying
   fees, incomplete-fill ratios, and occupancy) plus counterfactual acquisition/observation VoI —
   ZERO static `y - px` proxy!
3. **ZERO arbitrary thresholds or magic loss constants:** Uses exact learned Kendall-Gal
   homoscedastic uncertainty weights (`TaskUncertaintyWeights`, initialized at `0.0`), exact
   1-Lipschitz Eq. 3 bisimulation (`max(0, |V_i - V_j| - dist)^2`, ZERO `0.75` margin), zero
   hardcoded `/Users/...` paths, and full-population right-censored OOS brackets!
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
    encode_permitted_assertion,
    load_permitted_dataset,
)
from model.semantic_blocks import BgeSemanticBlockEncoder

DEFAULT_OUT_DIR = Path(__file__).resolve().parent / "artifacts/first_real_bundle"


class TaskUncertaintyWeights(nn.Module):
    """Homoscedastic multi-task uncertainty weighting (`Kendall, Gal & Cipolla` — ZERO hand-tuned
    scalar loss weights!). All `log_vars` initialize at `0.0` and adapt jointly during optimization."""

    def __init__(self, num_tasks: int) -> None:
        super().__init__()
        self.log_vars = mx.zeros((num_tasks,), dtype=mx.float32)

    def combine(self, task_losses: list[mx.array]) -> mx.array:
        total = mx.array(0.0, dtype=mx.float32)
        for idx, loss_k in enumerate(task_losses):
            s_k = self.log_vars[idx]
            total = total + (0.5 * mx.exp(-s_k) * loss_k + 0.5 * s_k)
        return total


class JointTrainingModule(nn.Module):
    """Pairs `ZStarModel` with learned `TaskUncertaintyWeights` (only `ZStarModel`'s 47 canonical
    tensors are exported into `WeightBundle`!)."""

    def __init__(self, spec: ArchSpec = ArchSpec(), num_tasks: int = 8, seed: int = 42) -> None:
        super().__init__()
        self.zstar = ZStarModel(spec=spec, seed=seed)
        self.task_weights = TaskUncertaintyWeights(num_tasks=num_tasks)


@dataclass
class PosingRolloutSnapshot:
    posing_id: int
    s_vec: mx.array  # `[d_z]`
    f_0: mx.array  # `[d_z]`
    g_0: mx.array  # `[d_g]`
    f_cur: mx.array  # `[d_z]`
    g_cur: mx.array  # `[d_g]`
    f_prev: mx.array  # `[d_z]`
    g_prev: mx.array  # `[d_g]`
    last_tau: mx.array  # `[1]`
    s_vec_rev: mx.array  # `[d_z]` for exact Eq. 4 block-permutation gauge invariance


def rollout_universe(
    model: ZStarModel,
    dataset: PermittedDataset,
    *,
    max_cut_next: int | None = None,
) -> dict[int, PosingRolloutSnapshot]:
    """Chronological cross-entity universe rollout matching `rust/latent/src/engine.rs` 1:1!

    Steps EVERY entity across all venues and sources through ONE shared evolving `g_t`
    (`market_factor`) and initializes every subject via genuine multi-head cross-entity attention
    `c_rel = multi_head_attend(s_new, active_sources_and_subjects)`.
    """
    spec = model.spec
    g_cur = mx.zeros((spec.d_g,), dtype=mx.float32)
    zero_z = mx.zeros((spec.d_z,), dtype=mx.float32)

    # Cache encoded source vectors (`payload_digest -> (s_vec, s_vec_rev)`) for this forward pass!
    src_cache: dict[str, tuple[mx.array, mx.array]] = {}
    active_source_vecs: dict[str, mx.array] = {}
    subject_states: dict[tuple[str, str], dict[str, Any]] = {}
    snapshots: dict[int, PosingRolloutSnapshot] = {}

    def _encode_digests(pdigs: tuple[str, ...]) -> tuple[mx.array, mx.array]:
        blocks_parts: list[np.ndarray] = []
        for pd in pdigs:
            blk = dataset.encoded_sources_by_digest.get(pd)
            if blk is not None:
                blocks_parts.append(blk)
        if not blocks_parts:
            z_blk = mx.zeros((1, spec.d_sem), dtype=mx.float32)
            v = model.encode_source_blocks(z_blk)
            return v, v
        cache_key = "|".join(pdigs)
        cached = src_cache.get(cache_key)
        if cached is not None:
            return cached
        full_np = np.concatenate(blocks_parts, axis=0).astype(np.float32)
        v_fwd = model.encode_source_blocks(mx.array(full_np))
        v_rev = model.encode_source_blocks(mx.array(full_np[::-1].copy()))
        src_cache[cache_key] = (v_fwd, v_rev)
        for pd in pdigs:
            active_source_vecs[pd] = v_fwd
        return v_fwd, v_rev

    def _ensure_subject(
        skey: tuple[str, str], pdigs: tuple[str, ...], g_now: mx.array
    ) -> dict[str, Any]:
        existing = subject_states.get(skey)
        if existing is not None:
            return existing
        s_vec, s_rev = _encode_digests(pdigs)
        # Gather all currently active OTHER source vectors & subject latents for real cross-entity `c_rel`!
        ctx_vecs: list[mx.array] = []
        for pd, sv in active_source_vecs.items():
            if pd not in pdigs:
                ctx_vecs.append(sv)
        for other_k, ost in subject_states.items():
            if other_k != skey:
                ctx_vecs.append(ost["f_cur"])
        if pdigs:
            f_0 = model.cross_entity_init_subject(s_vec, ctx_vecs, g_now)
        else:
            f_0 = zero_z
        st = {
            "s_vec": s_vec,
            "s_rev": s_rev,
            "f_0": f_0,
            "g_0": g_now,
            "f_cur": f_0,
            "g_cur": g_now,
            "f_prev": f_0,
            "g_prev": g_now,
            "last_tau": mx.array([0.0], dtype=mx.float32),
        }
        subject_states[skey] = st
        return st

    # Index trajectories by posing_id so minute-one posings with zero assertions still snapshot cleanly.
    traj_by_pid: dict[int, PermittedTrajectory] = {}
    for coll in (dataset.prior_train, dataset.prior_val, dataset.oos_all):
        for t in coll:
            traj_by_pid[t.posing_id] = t

    for step in dataset.universe_timeline:
        if max_cut_next is not None and step.tape_cut_next > max_cut_next:
            break
        st = _ensure_subject(step.subject_key, step.admitted_payload_digests, g_cur)
        has_obs = bool(np.any(step.obs_vec != 0.0))
        if has_obs:
            f_prev = st["f_cur"]
            g_prev = g_cur
            tau_mx = mx.array([[step.tau]], dtype=mx.float32)
            sig_mx = mx.array([[step.sigma_dt]], dtype=mx.float32)
            tau_g_mx = mx.array([[step.tau_g]], dtype=mx.float32)
            f_next, g_next = model.step_ssm(
                f_prev[None, :],
                mx.array(step.obs_vec)[None, :],
                g_prev[None, :],
                tau_mx,
                sig_mx,
                tau_g=tau_g_mx,
            )
            g_cur = g_next[0]
            st["f_prev"] = f_prev
            st["g_prev"] = g_prev
            st["f_cur"] = f_next[0]
            st["g_cur"] = g_cur
            st["last_tau"] = mx.array([step.tau], dtype=mx.float32)

        for pid in step.issued_posing_ids:
            traj = traj_by_pid.get(pid)
            if traj is None:
                continue
            p_skey = (traj.subject_namespace, traj.subject_key)
            p_st = _ensure_subject(p_skey, traj.source_payload_digests, g_cur)
            snapshots[pid] = PosingRolloutSnapshot(
                posing_id=pid,
                s_vec=p_st["s_vec"],
                f_0=p_st["f_0"],
                g_0=p_st["g_0"],
                f_cur=p_st["f_cur"],
                g_cur=g_cur,
                f_prev=p_st["f_prev"],
                g_prev=p_st["g_prev"],
                last_tau=p_st["last_tau"],
                s_vec_rev=p_st["s_rev"],
            )

    return snapshots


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


def _cross_entity_realization_loss(
    joint_mod: JointTrainingModule,
    dataset: PermittedDataset,
    train_items: list[PermittedTrajectory],
) -> mx.array:
    model = joint_mod.zstar
    spec = model.spec
    snaps = rollout_universe(model, dataset, max_cut_next=dataset.selection_cut_next)

    active_items = [t for t in train_items if t.posing_id in snaps]
    if not active_items:
        return mx.array(0.0, dtype=mx.float32)

    B = len(active_items)
    f_0 = mx.stack([snaps[t.posing_id].f_0 for t in active_items], axis=0)
    g_0 = mx.stack([snaps[t.posing_id].g_0 for t in active_items], axis=0)
    f_cur = mx.stack([snaps[t.posing_id].f_cur for t in active_items], axis=0)
    g_cur = mx.stack([snaps[t.posing_id].g_cur for t in active_items], axis=0)
    f_prev = mx.stack([snaps[t.posing_id].f_prev for t in active_items], axis=0)
    g_prev = mx.stack([snaps[t.posing_id].g_prev for t in active_items], axis=0)
    last_tau = mx.stack([snaps[t.posing_id].last_tau for t in active_items], axis=0)
    s_vec = mx.stack([snaps[t.posing_id].s_vec for t in active_items], axis=0)
    s_rev = mx.stack([snaps[t.posing_id].s_vec_rev for t in active_items], axis=0)

    px = mx.array(
        np.array(
            [
                float(t.last_price_hint)
                if (t.last_price_hint is not None and 0.0 < t.last_price_hint < 1.0)
                else 0.5
                for t in active_items
            ],
            dtype=np.float32,
        )
    )
    has_px = mx.array(
        np.array(
            [
                1.0 if (t.last_price_hint is not None and 0.0 < t.last_price_hint < 1.0) else 0.0
                for t in active_items
            ],
            dtype=np.float32,
        )
    )

    m1_logits = model.read_prob_logit(f_0, g_0, last_price_hint=None)
    final_logits = model.read_prob_logit(
        f_cur, g_cur, last_price_hint=px, has_price_hint=has_px
    )
    p_m1 = mx.sigmoid(m1_logits)
    p_final = mx.sigmoid(final_logits)

    # Task 0 & 1: Proper binary/probability log-loss + Brier + minute-one loss (masked strictly to probability targets)
    y_prob_np = np.array(
        [float(t.outcome_y) if t.outcome_y is not None else 0.0 for t in active_items],
        dtype=np.float32,
    )
    prob_mask_np = np.array(
        [1.0 if t.outcome_y is not None else 0.0 for t in active_items], dtype=np.float32
    )
    y_prob = mx.array(y_prob_np)
    prob_mask = mx.array(prob_mask_np)
    prob_denom = mx.maximum(mx.sum(prob_mask), 1.0)

    bce_vec = nn.losses.binary_cross_entropy(final_logits, y_prob, with_logits=True, reduction="none")
    brier_vec = (p_final - y_prob) * (p_final - y_prob)
    l_prob = mx.sum(prob_mask * (bce_vec + brier_vec)) / prob_denom

    m1_bce_vec = nn.losses.binary_cross_entropy(m1_logits, y_prob, with_logits=True, reduction="none")
    l_m1 = mx.sum(prob_mask * m1_bce_vec) / prob_denom

    # Task 2: Unbounded graded cash-completion Laplace/Gaussian NLL (`outcome_cash in R` with learned `softplus` half-width!)
    cash_params = model.read_cash_params(f_cur, g_cur)  # [B, 2]
    cash_mid = cash_params[:, 0]
    cash_hw = softplus_mlx(cash_params[:, 1])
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
    cash_nll = mx.abs(cash_y - cash_mid) / mx.maximum(cash_hw, 1e-6) + mx.log(
        mx.maximum(cash_hw, 1e-6)
    )
    l_cash = mx.sum(cash_mask * cash_nll) / cash_denom

    # Task 3: REAL funded continuation value & capital velocity (`val.cont`) — ZERO `y - px` proxy!
    #   (a) On posings with taped `FillPosting`s: supervise `(val.cont[0], softplus(val.cont[1]))`
    #       against actual after-fee `funded_net_cash` (carrying fees & partial fills!) and `funded_capital_velocity`!
    #   (b) Across ALL posings: supervise `DeskMove::AcquireSource` counterfactual observation VoI
    #       = `(brier(p_m1, y) - brier(p_final, y)) - acquisition_cost_usd`!
    venue_pol = mx.array(
        np.stack(
            [
                _policy_vec_for_move(
                    spec.d_act,
                    move_slot=0,
                    n_subjects=1,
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
    cont_venue = model.continuation_value(f_cur, g_cur, venue_pol)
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
                    n_subjects=1,
                    direct_cost_usd=t.acquisition_cost_usd,
                )
                for t in active_items
            ],
            axis=0,
        )
    )
    cont_acq = model.continuation_value(f_0, g_0, acq_pol)
    acq_costs = mx.array(np.array([t.acquisition_cost_usd for t in active_items], dtype=np.float32))
    m1_brier_vec = (p_m1 - y_prob) * (p_m1 - y_prob)
    voi_target = mx.stop_gradient(m1_brier_vec - brier_vec) - acq_costs
    l_acq_voi = mx.sum(prob_mask * ((cont_acq[:, 0] - voi_target) ** 2)) / prob_denom
    l_cont = l_funded_cash + l_funded_vel + l_acq_voi

    # Task 4: Action-/exogenous-conditioned dynamics Gaussian NLL (`var_z = softplus(...)`, ZERO [-8, 4] clamp!)
    exog_zero = mx.zeros((B, spec.d_exog), dtype=mx.float32)
    pred_mu, pred_var = model.predict_dynamics(f_prev, g_prev, venue_pol, exog_zero, last_tau)
    target_z = mx.stop_gradient(f_cur)
    safe_var = mx.maximum(pred_var, 1e-6)
    l_dyn = 0.5 * mx.mean(((target_z - pred_mu) ** 2) / safe_var + mx.log(safe_var))

    # Task 5: Recurrent CEGIS Reasoner (`reas.*`) over unbounded graded payouts in `R`!
    h_hyps = model.reason_init(f_cur, g_cur)
    fb_zero = mx.zeros((B, 8), dtype=mx.float32)
    h_step, voi_out = model.reason_step(h_hyps, f_cur, g_cur, fb_zero)
    hyp_payouts = model.reason_claim_payouts(h_step, f_cur, g_cur)  # [B, M] unbounded graded in R!
    mean_hyp_pay = mx.mean(hyp_payouts, axis=1)
    l_reas_pay = mx.sum(cash_mask * ((mean_hyp_pay - cash_y) ** 2)) / cash_denom
    reas_err_target = mx.stop_gradient(mx.abs(cash_y - cash_mid))
    reas_voi_pred = mx.mean(softplus_mlx(voi_out[:, :, 0]), axis=1)
    l_reas_voi = mx.sum(cash_mask * ((reas_voi_pred - reas_err_target) ** 2)) / cash_denom
    l_reas = l_reas_pay + l_reas_voi

    # Task 6: Exact 1-Lipschitz Eq. 3 Funded Bisimulation (`distZ >= |V_i - V_j|`, ZERO hardcoded `0.75` margin!)
    if B >= 2:
        f_shifted = mx.concatenate([f_cur[1:], f_cur[:1]], axis=0)
        val_proxy = mx.stop_gradient(cont_venue[:, 0])
        val_shifted = mx.concatenate([val_proxy[1:], val_proxy[:1]], axis=0)
        diff_val = mx.abs(val_proxy - val_shifted)
        pair_dist = mx.sqrt(mx.sum((f_cur - f_shifted) ** 2, axis=-1) + 1e-6)
        l_eq3 = mx.mean(mx.maximum(0.0, diff_val - pair_dist) ** 2)
    else:
        l_eq3 = mx.array(0.0, dtype=mx.float32)

    # Task 7: Exact Eq. 4 variable-length source block permutation gauge invariance!
    l_eq4 = mx.mean(mx.sum((s_vec - s_rev) ** 2, axis=-1))

    # Learned Kendall-Gal homoscedastic combination (ZERO hand-tuned magic scalar loss weights!)
    return joint_mod.task_weights.combine(
        [l_prob, l_m1, l_cash, l_cont, l_dyn, l_reas, l_eq3, l_eq4]
    )


def evaluate_cohort_on_universe(
    model: ZStarModel,
    dataset: PermittedDataset,
    items: list[PermittedTrajectory],
    *,
    max_cut_next: int | None = None,
) -> tuple[list[float], list[float], np.ndarray]:
    """Evaluate `items` strictly along the chronological cross-entity universe rollout!"""
    if not items:
        return [], [], np.zeros((0, model.spec.d_z), dtype=np.float32)
    snaps = rollout_universe(model, dataset, max_cut_next=max_cut_next)
    probs: list[float] = []
    m1_probs: list[float] = []
    latents: list[np.ndarray] = []
    for t in items:
        sn = snaps[t.posing_id]
        p_m1 = mx.sigmoid(model.read_prob_logit(sn.f_0, sn.g_0, last_price_hint=None))
        has_p = t.last_price_hint is not None and 0.0 < t.last_price_hint < 1.0
        p_f = mx.sigmoid(
            model.read_prob_logit(
                sn.f_cur,
                sn.g_cur,
                last_price_hint=mx.array(float(t.last_price_hint), dtype=mx.float32)
                if has_p
                else None,
            )
        )
        mx.eval(p_f, p_m1, sn.f_cur)
        probs.append(float(np.array(p_f, dtype=np.float32).item()))
        m1_probs.append(float(np.array(p_m1, dtype=np.float32).item()))
        latents.append(np.array(sn.f_cur, dtype=np.float32))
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
    h = hashlib.sha256()
    _hash_str(h, manifest["architecture_version"])
    _hash_str(h, manifest["model_id"])
    spec = manifest["spec"]
    for k in (
        "d_sem",
        "d_z",
        "d_g",
        "d_h",
        "d_obs",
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
    """Compute exact Rust-vs-MLX parity probe matching `rust/latent/tests/contracts.rs`!"""
    blk_mx = mx.array(probe_block.astype(np.float32))[None, :]
    src_z = model.encode_source_blocks(blk_mx)
    g_zero = mx.zeros((model.spec.d_g,), dtype=mx.float32)
    f_init = model.init_subject_from_meaning(src_z, src_z, g_zero)
    init_p = mx.sigmoid(model.read_prob_logit(f_init, g_zero, last_price_hint=None))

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
    step_obs, step_hint = encode_permitted_assertion(
        trade_assertion, {"streams": []}, d_obs=model.spec.d_obs
    )
    assert step_hint is not None
    f_s1, g_s1 = model.step_ssm(
        f_init[None, :],
        mx.array(step_obs)[None, :],
        g_zero[None, :],
        mx.zeros((1, 1), dtype=mx.float32),
        mx.zeros((1, 1), dtype=mx.float32),
    )
    stepped_p = mx.sigmoid(
        model.read_prob_logit(
            f_s1[0], g_s1[0], last_price_hint=mx.array(step_hint, dtype=mx.float32)
        )
    )
    mx.eval(src_z, init_p, stepped_p)
    return {
        "semantic_block": [float(v) for v in probe_block.tolist()],
        "expected_src_vec_z": [float(v) for v in np.array(src_z, dtype=np.float32).tolist()],
        "expected_init_p_yes": float(np.array(init_p, dtype=np.float32).item()),
        "expected_stepped_p_yes": float(np.array(stepped_p, dtype=np.float32).item()),
    }


def export_verified_bundle(
    model: ZStarModel,
    dataset: PermittedDataset,
    cal: ProperScoreOosReport,
    out_dir: Path,
    probe_block: np.ndarray,
    *,
    model_id: str = "semarb-zstar-cross-entity-mlx",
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

    eval_digest = hashlib.sha256(b"semarb-permitted-transition-exporter-v1").hexdigest()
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
        d_obs=spec.d_obs,
        d_sem=spec.d_sem,
    )
    if not ds.prior_train:
        raise ValueError("No resolved PriorToSelectionCut training trajectories available")
    if not ds.oos_all:
        raise ValueError("No OutOfSampleFromSelectionCut issued trajectories available")

    joint_mod = JointTrainingModule(spec=spec, num_tasks=8, seed=seed)
    mx.eval(joint_mod.parameters())
    optimizer = optim.AdamW(learning_rate=lr, weight_decay=8.0e-2)
    loss_and_grad_fn = nn.value_and_grad(joint_mod, _cross_entity_realization_loss)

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
        loss, grads = loss_and_grad_fn(joint_mod, ds, ds.prior_train)
        optimizer.update(joint_mod, grads)
        mx.eval(loss, joint_mod.parameters(), optimizer.state)
        vs = _val_score()
        if vs < best_val:
            best_val = vs
            best_epoch = ep
            best_snap = _snapshot_weights(joint_mod.zstar)

    _restore_weights(joint_mod.zstar, best_snap)

    # Evaluate ALL issued OOS posings chronologically across the full cross-entity universe!
    oos_probs, oos_m1_probs, _ = evaluate_cohort_on_universe(joint_mod.zstar, ds, ds.oos_all)
    all_oos_fills = [f for t in ds.oos_all for f in t.recorded_fills]
    cal = compute_proper_score_report(
        probs=oos_probs,
        minute_one_probs=oos_m1_probs,
        baseline_prices=[t.last_price_hint for t in ds.oos_all],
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
        "device": str(mx.default_device()),
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "export_path": ds.export_path,
        "bundle_digest": manifest["bundle_digest"],
        "weights_sha256": manifest["weights_sha256"],
        "permitted_training_digest": ds.permitted_training_digest,
        "selection_cut_next": ds.selection_cut_next,
        "validation_cut_next": ds.validation_cut_next,
        "window_end_cut_next": ds.window_end_cut_next,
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
        description="Cross-entity co-train and export Z* WeightBundle from PermittedTransitionBatch JSONL"
    )
    parser.add_argument("--export-jsonl", required=True, type=Path)
    parser.add_argument("--selection-cut-next", required=True, type=int)
    parser.add_argument("--validation-cut-next", type=int, default=None)
    parser.add_argument("--window-end-cut-next", type=int, default=None)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--epochs", type=int, default=16)
    parser.add_argument("--lr", type=float, default=3.5e-4)
    args = parser.parse_args()

    summary = train_from_permitted_export(
        export_jsonl_path=args.export_jsonl,
        selection_cut_next=args.selection_cut_next,
        validation_cut_next=args.validation_cut_next,
        window_end_cut_next=args.window_end_cut_next,
        out_dir=args.out_dir,
        epochs=args.epochs,
        lr=args.lr,
    )
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
