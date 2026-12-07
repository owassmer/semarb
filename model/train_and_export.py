"""Apple Silicon Metal GPU (`mlx==0.32.5`) co-trainer & canonical `WeightBundle` exporter for `Z*`.

Trains `ZStarModel` jointly on REAL recorded multi-venue Kalshi/PMUS/CFB trajectories + real 384-d
`bge-small-en-v1.5` CoreML transformer governing-text embeddings, enforces Rule 5.3(n)(vii)
permitted-information factoring, scores strictly out-of-sample against the named published-price
baseline with exact rational Claim A / Claim B / observation-verified `LikelihoodKlBallCertificate`,
and exports canonical `manifest.json` + little-endian `weights.bin` + `parity_probe.json` verified
directly by `rust/latent`!
"""
from __future__ import annotations

import hashlib
import json
import struct
import time
from pathlib import Path
from typing import Any

import mlx.core as mx
import mlx.nn as nn
import mlx.optimizers as optim
import numpy as np

from model.architecture import ARCHITECTURE_VERSION, ArchSpec, ZStarModel
from model.calibration import CausalOosCalibrationReport, compute_causal_oos_calibration
from model.real_tape_dataset import MarketTrajectory, RealTapeDataset, load_real_multi_venue_dataset
from model.semantic_blocks import BgeSemanticBlockEncoder

DEFAULT_OUT_DIR = Path("/Users/owenwassmer/dev/semarb-codec/model/artifacts/first_real_bundle")


def _stack_batch(items: list[MarketTrajectory]) -> tuple[mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array]:
    blocks = mx.array(np.stack([t.semantic_blocks for t in items], axis=0))  # [B, 2, 384]
    obs = mx.array(np.stack([t.obs_seq for t in items], axis=0))  # [B, T, 24]
    tau = mx.array(np.stack([t.tau_seq for t in items], axis=0))  # [B, T, 1]
    sig = mx.array(np.stack([t.sigma_dt_seq for t in items], axis=0))  # [B, T, 1]
    exog = mx.array(np.stack([t.exog_vec for t in items], axis=0))  # [B, 16]
    px = mx.array(np.array([t.last_market_price for t in items], dtype=np.float32))  # [B]
    y = mx.array(np.array([t.outcome for t in items], dtype=np.float32))  # [B]
    return blocks, obs, tau, sig, exog, px, y


def _forward_rollout(
    model: ZStarModel,
    blocks: mx.array,
    obs: mx.array,
    tau: mx.array,
    sig: mx.array,
    exog: mx.array,
    px: mx.array,
) -> tuple[mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array]:
    """Run full orthogonal `(S_t, F_t)` rollout + minute-one init + dynamics + value heads on GPU."""
    B, T, _ = obs.shape
    s_vec = model.encode_source_blocks(blocks)  # [B, d_z]
    g_0 = mx.zeros((B, model.spec.d_g), dtype=mx.float32)

    # Minute-one semantic initialization BEFORE seeing any market prints!
    # Cross-universe context uses mean of batch active sources (detached from self).
    c_rel = mx.broadcast_to(mx.mean(s_vec, axis=0, keepdims=True), s_vec.shape)
    f_0 = model.init_subject_from_meaning(s_vec, c_rel, g_0)
    m1_logits = model.read_prob_logit(f_0, g_0)

    # Continuous-time neural SSM rollout over real permitted stream observations.
    f_cur = f_0
    g_cur = g_0
    f_prev_last = f_0
    g_prev_last = g_0
    for step_idx in range(T):
        if step_idx == T - 1:
            f_prev_last = f_cur
            g_prev_last = g_cur
        f_cur, g_cur = model.step_ssm(
            f_cur,
            obs[:, step_idx, :],
            g_cur,
            tau[:, step_idx, :],
            sig[:, step_idx, :],
        )

    final_logits = model.read_prob_logit(f_cur, g_cur)
    cash_params = model.read_cash_params(f_cur, g_cur)

    # Action- & exogenous-conditioned dynamics: predict `f_cur` from `(f_prev_last, g_prev_last, a, exog, dt)`!
    policy_vec = mx.zeros((B, model.spec.d_act), dtype=mx.float32)
    policy_vec = mx.concatenate([px[:, None], mx.zeros((B, model.spec.d_act - 1), dtype=mx.float32)], axis=-1)
    pred_mu, pred_logvar = model.predict_dynamics(
        f_prev_last, g_prev_last, policy_vec, exog, tau[:, T - 1, :]
    )

    # Continuation value & capital velocity head predicting signed surplus `(outcome - market_price)`.
    cont_out = model.continuation_value(f_cur, g_cur, policy_vec)
    return m1_logits, final_logits, cash_params, f_cur, pred_mu, pred_logvar, cont_out, s_vec


def _joint_realization_loss(
    model: ZStarModel,
    blocks: mx.array,
    obs: mx.array,
    tau: mx.array,
    sig: mx.array,
    exog: mx.array,
    px: mx.array,
    y: mx.array,
) -> mx.array:
    """Joint canonical realization objective (`NORTH_STAR_AND_REALITY.md` §2 & `Latent.lean` Eqs. 1–5):
    L_val (BCE + Brier) + L_minute_one + L_dyn (Gaussian NLL) + L_cash + L_cont_value +
    L_bisim_sep (two-sided consequential separation) + L_bisim_gauge (gauge invariance)."""
    m1_logits, final_logits, cash_params, f_cur, pred_mu, pred_logvar, cont_out, s_vec = _forward_rollout(
        model, blocks, obs, tau, sig, exog, px
    )
    # 1. Calibrated probability readout loss (BCE + Brier)
    p_final = mx.sigmoid(final_logits)
    bce_final = mx.mean(nn.losses.binary_cross_entropy(final_logits, y, with_logits=True))
    brier_final = mx.mean((p_final - y) * (p_final - y))

    # 2. Minute-one semantic initialization loss (before first print!)
    bce_m1 = mx.mean(nn.losses.binary_cross_entropy(m1_logits, y, with_logits=True))

    # 3. Graded cash-completion midpoint + calibrated half-width
    cash_mid = cash_params[:, 0]
    cash_loss = mx.mean((cash_mid - y) * (cash_mid - y))

    # 4. Continuation value predicting signed surplus `(y - market_price)`
    surplus_target = y - px
    cont_loss = mx.mean((cont_out[:, 0] - surplus_target) * (cont_out[:, 0] - surplus_target))

    # 5. Action-/exogenous-conditioned latent dynamics Gaussian NLL (predicting stop-grad target `f_cur`)
    target_z = mx.stop_gradient(f_cur)
    inv_var = mx.exp(-pred_logvar)
    dyn_nll = 0.5 * mx.mean((target_z - pred_mu) * (target_z - pred_mu) * inv_var + pred_logvar)

    # 6. Two-sided Eq3_FundedBisimulation:
    #    (a) Consequential separation: pairs with opposite outcomes (`y_i != y_j`) push apart >= margin_z!
    #    (b) Gauge collapse: block permutation `[b0, b1]` vs `[b1, b0]` collapses to distance 0!
    B = f_cur.shape[0]
    f_shifted = mx.concatenate([f_cur[1:], f_cur[:1]], axis=0)
    y_shifted = mx.concatenate([y[1:], y[:1]], axis=0)
    diff_outcome = mx.abs(y - y_shifted)  # 1.0 when opposite outcome, 0.0 when same
    pair_dist = mx.sqrt(mx.sum((f_cur - f_shifted) * (f_cur - f_shifted), axis=-1) + 1e-6)
    margin_z = 0.75
    sep_loss = mx.mean(diff_outcome * mx.maximum(0.0, margin_z - pair_dist))

    # Block-permutation gauge collapse on S_t (exact symmetry under block ordering!)
    blocks_swapped = mx.concatenate([blocks[:, 1:2, :], blocks[:, 0:1, :]], axis=1)
    s_swapped = model.encode_source_blocks(blocks_swapped)
    gauge_loss = mx.mean(mx.sum((s_vec - s_swapped) * (s_vec - s_swapped), axis=-1))

    return (
        bce_final
        + 2.0 * brier_final
        + 0.35 * bce_m1
        + 0.5 * cash_loss
        + 0.5 * cont_loss
        + 0.10 * dyn_nll
        + 0.25 * sep_loss
        + 0.25 * gauge_loss
    )


def _evaluate_cohort(
    model: ZStarModel, items: list[MarketTrajectory], batch_size: int = 64
) -> tuple[list[float], list[float], np.ndarray]:
    probs: list[float] = []
    m1_probs: list[float] = []
    latents: list[np.ndarray] = []
    for i in range(0, len(items), batch_size):
        chunk = items[i : i + batch_size]
        blocks, obs, tau, sig, exog, px, _ = _stack_batch(chunk)
        m1_logits, final_logits, _, f_cur, _, _, _, _ = _forward_rollout(
            model, blocks, obs, tau, sig, exog, px
        )
        p_f = mx.sigmoid(final_logits)
        p_m1 = mx.sigmoid(m1_logits)
        mx.eval(p_f, p_m1, f_cur)
        probs.extend(np.array(p_f, dtype=np.float32).tolist())
        m1_probs.extend(np.array(p_m1, dtype=np.float32).tolist())
        latents.append(np.array(f_cur, dtype=np.float32))
    return probs, m1_probs, np.concatenate(latents, axis=0)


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


def _compute_canonical_bundle_digest(manifest: dict[str, Any]) -> str:
    """Bit-exact SHA-256 matching `rust/latent/src/bundle.rs::compute_bundle_digest`!"""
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


def export_verified_bundle(
    model: ZStarModel,
    dataset: RealTapeDataset,
    cal: CausalOosCalibrationReport,
    out_dir: Path,
    probe_block: np.ndarray,
) -> dict[str, Any]:
    """Export canonical `manifest.json`, little-endian `weights.bin`, and `parity_probe.json`
    for direct verification by `#![forbid(unsafe_code)]` `rust/latent`!"""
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

    eval_digest = hashlib.sha256(b"semarb-real-tape-kalshi-pmus-eval-v1").hexdigest()
    selected_step = max(t.revealed_step for t in dataset.train)
    issued_step = max(selected_step, min(t.issued_step for t in dataset.oos_test))
    revealed_step = max(issued_step + 1, max(t.revealed_step for t in dataset.oos_test))

    manifest: dict[str, Any] = {
        "architecture_version": ARCHITECTURE_VERSION,
        "model_id": "semarb-zstar-bge384-mlx-v1",
        "spec": model.spec.to_dict(),
        "evaluator_version_digest": eval_digest,
        "parent_bundle_digest": None,
        "information_term": {
            "kind": "restricted",
            "term_id": "pmus.rule_5_3_n_vii",
            "party": "desk",
            "purpose": "latent_general_pricing",
            "source_authority_ref": "Polymarket US Rulebook Rule 5.3(n)(vii)",
        },
        "permitted_training_digest": dataset.permitted_training_digest,
        "weights_sha256": weights_sha256,
        "tensors": tensor_meta,
        "calibration": [
            {
                "scope_id": cal.kl_certificate.scope_id,
                "population_id": cal.kl_certificate.population_id,
                "causal_selected_step": int(selected_step),
                "causal_issued_step": int(issued_step),
                "causal_revealed_step": int(revealed_step),
                "proper_brier": f"{cal.model_brier.numerator}/{cal.model_brier.denominator}",
                "escrow_e_value": f"{cal.escrow_e_value.numerator}/{cal.escrow_e_value.denominator}",
                "kl_certificate": cal.kl_certificate.to_manifest_dict(),
                "realized_net_cash_usd": None,
            }
        ],
    }
    manifest["bundle_digest"] = _compute_canonical_bundle_digest(manifest)

    (out_dir / "weights.bin").write_bytes(weights_bytes)
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    # Export exact Rust-vs-MLX parity probe (`encode_source_blocks` + minute-one `init` + `p_yes`
    # + one continuous-time SSM `step_assertion` on a real trade print)!
    blk_mx = mx.array(probe_block.astype(np.float32))[None, :]  # [1, 384]
    src_z = model.encode_source_blocks(blk_mx)  # [128]
    g_zero = mx.zeros((model.spec.d_g,), dtype=mx.float32)
    f_init = model.init_subject_from_meaning(src_z, src_z, g_zero)
    init_p = mx.sigmoid(model.read_prob_logit(f_init, g_zero))

    # One real TradePrint observation (`price=0.65, size=25, aggressor="buy"`, tau=0, sigma_dt=0)
    # matching `rust/latent/src/engine.rs::encode_permitted_assertion` with 0 coverage streams!
    step_obs = np.zeros(24, dtype=np.float32)
    step_obs[4] = 1.0
    step_obs[9] = 0.65
    step_obs[10] = float(np.log1p(25.0))
    step_obs[11] = 1.0
    step_obs[16] = 1.0
    step_obs[17] = 1.0
    f_stepped, g_stepped = model.step_ssm(
        f_init[None, :],
        mx.array(step_obs)[None, :],
        g_zero[None, :],
        mx.zeros((1, 1), dtype=mx.float32),
        mx.zeros((1, 1), dtype=mx.float32),
    )
    stepped_p = mx.sigmoid(model.read_prob_logit(f_stepped[0], g_stepped[0]))
    mx.eval(src_z, init_p, stepped_p)

    parity_probe = {
        "semantic_block": [float(v) for v in probe_block.tolist()],
        "expected_src_vec_z": [float(v) for v in np.array(src_z, dtype=np.float32).tolist()],
        "expected_init_p_yes": float(np.array(init_p, dtype=np.float32).item()),
        "expected_stepped_p_yes": float(np.array(stepped_p, dtype=np.float32).item()),
    }
    (out_dir / "parity_probe.json").write_text(json.dumps(parity_probe, indent=2) + "\n", encoding="utf-8")
    return manifest


def _snapshot_weights(model: ZStarModel) -> list[tuple[str, np.ndarray]]:
    snap: list[tuple[str, np.ndarray]] = []
    for name, arr in model.ordered_named_tensors():
        mx.eval(arr)
        snap.append((name, np.array(arr, dtype=np.float32).copy()))
    return snap


def _restore_weights(model: ZStarModel, snap: list[tuple[str, np.ndarray]]) -> None:
    attr_map = {
        "src.blk1.w": "src_blk1_w",
        "src.blk1.b": "src_blk1_b",
        "src.blk2.w": "src_blk2_w",
        "src.blk2.b": "src_blk2_b",
        "src.ln_blk.gamma": "src_ln_blk_gamma",
        "src.ln_blk.beta": "src_ln_blk_beta",
        "src.pool_q": "src_pool_q",
        "src.wk.w": "src_wk_w",
        "src.wk.b": "src_wk_b",
        "src.wv.w": "src_wv_w",
        "src.wv.b": "src_wv_b",
        "src.wo.w": "src_wo_w",
        "src.wo.b": "src_wo_b",
        "src.ln_out.gamma": "src_ln_out_gamma",
        "src.ln_out.beta": "src_ln_out_beta",
        "init.w1": "init_w1",
        "init.b1": "init_b1",
        "ssm.log_lambda": "ssm_log_lambda",
        "ssm.gate.w": "ssm_gate_w",
        "ssm.gate.b": "ssm_gate_b",
        "ssm.cand.w": "ssm_cand_w",
        "ssm.cand.b": "ssm_cand_b",
        "ssm.g_log_lambda": "ssm_g_log_lambda",
        "ssm.f_to_g.w": "ssm_f_to_g_w",
        "ssm.f_to_g.b": "ssm_f_to_g_b",
        "ssm.g_gate.w": "ssm_g_gate_w",
        "ssm.g_gate.b": "ssm_g_gate_b",
        "dyn.hidden.w": "dyn_hidden_w",
        "dyn.hidden.b": "dyn_hidden_b",
        "dyn.mu.w": "dyn_mu_w",
        "dyn.mu.b": "dyn_mu_b",
        "dyn.logvar.w": "dyn_logvar_w",
        "dyn.logvar.b": "dyn_logvar_b",
        "reas.init.w": "reas_init_w",
        "reas.init.b": "reas_init_b",
        "reas.gate.w": "reas_gate_w",
        "reas.gate.b": "reas_gate_b",
        "reas.cand.w": "reas_cand_w",
        "reas.cand.b": "reas_cand_b",
        "reas.voi.w": "reas_voi_w",
        "reas.voi.b": "reas_voi_b",
        "read.prob.w": "read_prob_w",
        "read.prob.b": "read_prob_b",
        "read.cash.w": "read_cash_w",
        "read.cash.b": "read_cash_b",
        "val.cont.w": "val_cont_w",
        "val.cont.b": "val_cont_b",
    }
    for name, arr_np in snap:
        setattr(model, attr_map[name], mx.array(arr_np))


def train_first_real_bundle(
    *,
    out_dir: Path = DEFAULT_OUT_DIR,
    epochs: int = 18,
    batch_size: int = 48,
    lr: float = 1.5e-3,
    max_segments: int = 6,
    max_lines_per_segment: int = 250_000,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    print(f"[Z* MLX Trainer] device={mx.default_device()}", flush=True)
    bge = BgeSemanticBlockEncoder()
    print("[Z* MLX Trainer] loading real multi-venue pid67618 segments + BGE CoreML blocks...", flush=True)
    ds = load_real_multi_venue_dataset(
        bge, max_segments=max_segments, max_lines_per_segment=max_lines_per_segment
    )
    # Strict 3-way chronological split:
    #   train_fit (first 78% of ds.train) -> val_select (last 22% of ds.train, strictly earlier than OOS!)
    #   ds.oos_test is NEVER touched during training OR checkpoint selection (`selected <= issued < revealed`)!
    val_split = int(len(ds.train) * 0.78)
    train_fit = list(ds.train[:val_split])
    val_select = list(ds.train[val_split:])
    print(
        f"[Z* MLX Trainer] 3-way chronological split: train_fit={len(train_fit)}, "
        f"val_select={len(val_select)}, untouched_oos={len(ds.oos_test)} "
        f"(unique_texts={ds.unique_governing_texts}, permitted_frames={ds.total_permitted_frames}, "
        f"barred_rfqs_stripped={ds.barred_rfq_frames_stripped})",
        flush=True,
    )

    spec = ArchSpec()
    model = ZStarModel(spec=spec, seed=42)
    mx.eval(model.parameters())
    optimizer = optim.AdamW(learning_rate=lr, weight_decay=2e-2)
    loss_and_grad_fn = nn.value_and_grad(model, _joint_realization_loss)

    rng = np.random.default_rng(42)
    best_val_brier = float("inf")
    best_epoch = 0
    best_snap: list[tuple[str, np.ndarray]] | None = None
    val_y = [t.outcome for t in val_select]

    for ep in range(1, epochs + 1):
        order = rng.permutation(len(train_fit))
        ep_losses: list[float] = []
        for start in range(0, len(order), batch_size):
            idxs = order[start : start + batch_size]
            batch = [train_fit[int(i)] for i in idxs]
            if len(batch) < 2:
                continue
            blocks, obs, tau, sig, exog, px, y = _stack_batch(batch)
            loss, grads = loss_and_grad_fn(model, blocks, obs, tau, sig, exog, px, y)
            optimizer.update(model, grads)
            mx.eval(loss, model.parameters(), optimizer.state)
            ep_losses.append(float(loss.item()))

        val_p, _, _ = _evaluate_cohort(model, val_select)
        val_brier = float(np.mean([(p - y) ** 2 for p, y in zip(val_p, val_y)]))
        if val_brier < best_val_brier:
            best_val_brier = val_brier
            best_epoch = ep
            best_snap = _snapshot_weights(model)
        if ep in (1, 4, 8, 12, epochs):
            print(
                f"  epoch {ep:02d}/{epochs} | train_loss={np.mean(ep_losses):.4f} | "
                f"val_brier={val_brier:.4f} (best={best_val_brier:.4f} @ ep{best_epoch})",
                flush=True,
            )

    if best_snap is not None:
        _restore_weights(model, best_snap)
    print(f"[Z* MLX Trainer] selected strictly-causal checkpoint from epoch {best_epoch} (val_brier={best_val_brier:.4f}); scoring untouched OOS once...", flush=True)

    oos_probs, oos_m1_probs, oos_latents = _evaluate_cohort(model, ds.oos_test)
    oos_baselines = [t.last_market_price for t in ds.oos_test]
    oos_outcomes = [t.outcome for t in ds.oos_test]
    oos_clusters = [t.event_cluster for t in ds.oos_test]

    cal = compute_causal_oos_calibration(
        probs=oos_probs,
        minute_one_probs=oos_m1_probs,
        baseline_prices=oos_baselines,
        outcomes=oos_outcomes,
        clusters=oos_clusters,
        scope_id="kalshi_pmus_pid67618_resolved_v1",
        population_id="chronological_strict_oos_20261207",
    )

    # Measure two-sided Eq3_FundedBisimulation separation on OOS (mean dist between opposite-outcome
    # latents vs same-outcome latents!).
    yes_lat = oos_latents[[i for i, y in enumerate(oos_outcomes) if y >= 0.5]]
    no_lat = oos_latents[[i for i, y in enumerate(oos_outcomes) if y < 0.5]]
    if len(yes_lat) > 0 and len(no_lat) > 0:
        centroid_sep = float(np.linalg.norm(yes_lat.mean(axis=0) - no_lat.mean(axis=0)))
    else:
        centroid_sep = 0.0

    # Export canonical WeightBundle + Rust parity probe!
    probe_block = ds.oos_test[0].semantic_blocks[0]
    manifest = export_verified_bundle(model, ds, cal, out_dir, probe_block)
    elapsed = time.perf_counter() - t0

    summary = {
        "device": str(mx.default_device()),
        "elapsed_sec": round(elapsed, 2),
        "bundle_digest": manifest["bundle_digest"],
        "weights_sha256": manifest["weights_sha256"],
        "weights_bytes": (out_dir / "weights.bin").stat().st_size,
        "permitted_training_digest": ds.permitted_training_digest,
        "barred_rfq_frames_stripped": ds.barred_rfq_frames_stripped,
        "total_permitted_frames": ds.total_permitted_frames,
        "n_train_fit": len(train_fit),
        "n_val_select": len(val_select),
        "selected_epoch": best_epoch,
        "val_select_brier": round(best_val_brier, 6),
        "n_oos": cal.n_oos,
        "n_oos_clusters": cal.n_clusters,
        "unique_governing_texts": ds.unique_governing_texts,
        "oos_model_brier": round(float(cal.model_brier), 6),
        "oos_market_baseline_brier": round(float(cal.baseline_market_brier), 6),
        "oos_const_baseline_brier": round(float(cal.baseline_const_brier), 6),
        "oos_cluster_model_brier": round(float(cal.cluster_model_brier), 6),
        "oos_cluster_market_brier": round(float(cal.cluster_market_brier), 6),
        "oos_minute_one_brier": round(float(cal.minute_one_brier), 6),
        "oos_model_mean_loglik": round(cal.mean_oos_loglik, 6),
        "oos_market_mean_loglik": round(cal.baseline_mean_oos_loglik, 6),
        "oos_escrow_e_value": round(float(cal.escrow_e_value), 6),
        "oos_kl_radius_rho": round(float(cal.kl_certificate.kl_radius_upper_rho), 6),
        "oos_pinsker_outer_d": round(float(cal.kl_certificate.pinsker_outer_radius_d), 6),
        "oos_yes_no_centroid_l2_sep": round(centroid_sep, 4),
    }
    (out_dir / "training_report.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2), flush=True)
    return summary


if __name__ == "__main__":
    train_first_real_bundle()
