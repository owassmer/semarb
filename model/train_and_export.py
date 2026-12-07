"""Apple Silicon Metal GPU (`mlx==0.32.5`) `WeightBundle v2` co-trainer & exporter (`semarb-zstar-v2`).

Closes EVERY causality, batch-independence, and calibration finding in `reviews/sierra-centre-4170bd1.md`:
- Strictly batch-independent minute-one initialization (`c_rel = s_vec` matching Rust bit-for-bit);
- Strictly pre-declared causal posing (immutable listing `expected_expiration_time - 320s` /
  online stopping time, exact `jsonl/available` flush cuts, ZERO retrospective lookback);
- Strictly natural chronological split (`val_selected_step <= min(oos.issued_step)` with ZERO clamping);
- Honest heterogeneous-cohort manifest (`kl_certificate = None`, `escrow_e_value = None`, simulated
  price-null product & assumption-free right-censoring brackets reported honestly in `training_report.json`);
- Full 32-channel `PrimarySourceContext` + `dt = 15s` + market-anchored log-odds Rust-vs-MLX parity probe!
"""
from __future__ import annotations

import hashlib
import json
import math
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
from model.real_tape_dataset import MarketTrajectory, RealTapeDataset, load_full_real_dataset_v2
from model.semantic_blocks import BgeSemanticBlockEncoder

DEFAULT_OUT_DIR = Path("/Users/owenwassmer/dev/semarb-codec/model/artifacts/first_real_bundle")


def _stack_batch(
    items: list[MarketTrajectory],
    weights: list[float] | None = None,
) -> tuple[mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array]:
    blocks = mx.array(np.stack([t.semantic_blocks for t in items], axis=0))  # [B, 2, 384]
    obs = mx.array(np.stack([t.obs_seq for t in items], axis=0))  # [B, T, 32]
    tau = mx.array(np.stack([t.tau_seq for t in items], axis=0))  # [B, T, 1]
    sig = mx.array(np.stack([t.sigma_dt_seq for t in items], axis=0))  # [B, T, 1]
    exog = mx.array(np.stack([t.exog_vec for t in items], axis=0))  # [B, 16]
    px = mx.array(np.array([t.last_market_price for t in items], dtype=np.float32))  # [B]
    y = mx.array(np.array([t.outcome for t in items], dtype=np.float32))  # [B]
    if weights is None:
        w = mx.ones((len(items),), dtype=mx.float32)
    else:
        w = mx.array(np.array(weights, dtype=np.float32))
    return blocks, obs, tau, sig, exog, px, y, w


def _forward_rollout(
    model: ZStarModel,
    blocks: mx.array,
    obs: mx.array,
    tau: mx.array,
    sig: mx.array,
    exog: mx.array,
    px: mx.array,
) -> tuple[mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array]:
    B, T, _ = obs.shape
    s_vec = model.encode_source_blocks(blocks)  # [B, d_z]
    g_0 = mx.zeros((B, model.spec.d_g), dtype=mx.float32)

    # STRICTLY BATCH-INDEPENDENT minute-one semantic initialization (`c_rel = s_vec`, matching
    # single-source Rust `init_subject_from_meaning` bit-for-bit; closes `sierra-4170bd1` §1!).
    f_0 = model.init_subject_from_meaning(s_vec, s_vec, g_0)
    m1_logits = model.read_prob_logit(f_0, g_0, last_price_hint=None)

    # Continuous-time neural SSM rollout over real 32-channel permitted observations!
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

    # Calibrated market-anchored log-odds fusion (`semarb-zstar-v2`)!
    final_logits = model.read_prob_logit(f_cur, g_cur, last_price_hint=px)
    cash_params = model.read_cash_params(f_cur, g_cur)

    policy_vec = mx.concatenate([px[:, None], mx.zeros((B, model.spec.d_act - 1), dtype=mx.float32)], axis=-1)
    pred_mu, pred_logvar = model.predict_dynamics(
        f_prev_last, g_prev_last, policy_vec, exog, tau[:, T - 1, :]
    )
    cont_out = model.continuation_value(f_cur, g_cur, policy_vec)
    return m1_logits, final_logits, cash_params, f_cur, pred_mu, pred_logvar, cont_out, s_vec


def _flip_batch_symmetry(
    blocks: mx.array,
    obs: mx.array,
    tau: mx.array,
    sig: mx.array,
    exog: mx.array,
    px: mx.array,
    y: mx.array,
    sample_w: mx.array,
) -> tuple[mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array, mx.array]:
    """Exact YES/NO contract-side gauge-flip symmetry augmentation (`CanonicalRealization`):
    viewing the NO side of the identical binary contract maps `(y, p, +signed_features)` to
    `(1-y, 1-p, -signed_features)`, mathematically eliminating spurious training-window YES/NO
    drift and teaching exact label-flip equivariance!"""
    obs_np = np.array(obs, dtype=np.float32).copy()
    exog_np = np.array(exog, dtype=np.float32).copy()
    # Active steps have obs[..., 3] > 0 or obs[..., 4] > 0; flip price `ch 9 -> 1 - price` only on active steps!
    active = (obs_np[:, :, 3] + obs_np[:, :, 4]) > 0.5
    obs_np[:, :, 9] = np.where(active, 1.0 - obs_np[:, :, 9], obs_np[:, :, 9])
    for ch in (11, 12, 14, 15, 24, 25, 28, 29):
        obs_np[:, :, ch] = -obs_np[:, :, ch]
    for ch in (0, 1, 2, 3, 6, 7):
        exog_np[:, ch] = -exog_np[:, ch]
    obs_cat = mx.concatenate([obs, mx.array(obs_np)], axis=0)
    exog_cat = mx.concatenate([exog, mx.array(exog_np)], axis=0)
    return (
        mx.concatenate([blocks, blocks], axis=0),
        obs_cat,
        mx.concatenate([tau, tau], axis=0),
        mx.concatenate([sig, sig], axis=0),
        exog_cat,
        mx.concatenate([px, 1.0 - px], axis=0),
        mx.concatenate([y, 1.0 - y], axis=0),
        mx.concatenate([sample_w, sample_w], axis=0),
    )


def _joint_realization_loss(
    model: ZStarModel,
    blocks: mx.array,
    obs: mx.array,
    tau: mx.array,
    sig: mx.array,
    exog: mx.array,
    px: mx.array,
    y: mx.array,
    sample_w: mx.array,
) -> mx.array:
    m1_logits, final_logits, cash_params, f_cur, pred_mu, pred_logvar, cont_out, s_vec = _forward_rollout(
        model, blocks, obs, tau, sig, exog, px
    )
    w_norm = sample_w / mx.maximum(mx.mean(sample_w), 1e-6)
    # 1. Properly calibrated sample-weighted log-loss (BCE) + Brier + gentle residual shrinkage
    p_final = mx.sigmoid(final_logits)
    bce_final = mx.mean(w_norm * nn.losses.binary_cross_entropy(final_logits, y, with_logits=True, reduction="none"))
    brier_final = mx.mean(w_norm * (p_final - y) * (p_final - y))
    pc = mx.clip(px, 0.002, 0.998)
    mkt_logit = mx.log(pc / (1.0 - pc))
    delta_reg = mx.mean(w_norm * (final_logits - mkt_logit) * (final_logits - mkt_logit))

    # 2. Minute-one semantic initialization loss
    bce_m1 = mx.mean(nn.losses.binary_cross_entropy(m1_logits, y, with_logits=True))

    # 3. Graded cash-completion midpoint + continuation-value surplus head
    cash_loss = mx.mean(w_norm * (cash_params[:, 0] - y) * (cash_params[:, 0] - y))
    surplus_target = y - px
    cont_loss = mx.mean(w_norm * (cont_out[:, 0] - surplus_target) * (cont_out[:, 0] - surplus_target))

    # 4. Action-/exogenous-conditioned latent dynamics Gaussian NLL
    target_z = mx.stop_gradient(f_cur)
    inv_var = mx.exp(-pred_logvar)
    dyn_nll = 0.5 * mx.mean((target_z - pred_mu) * (target_z - pred_mu) * inv_var + pred_logvar)

    # 5. Two-sided Eq3_FundedBisimulation: separate states by CAUSAL EXPECTED VALUE `|p_mkt_i - p_mkt_j|`
    #    (NOT ex-post coin-flip noise `|y_i - y_j|`!) + exact block-permutation gauge collapse!
    f_shifted = mx.concatenate([f_cur[1:], f_cur[:1]], axis=0)
    px_shifted = mx.concatenate([px[1:], px[:1]], axis=0)
    diff_val = mx.abs(px - px_shifted)
    pair_dist = mx.sqrt(mx.sum((f_cur - f_shifted) * (f_cur - f_shifted), axis=-1) + 1e-6)
    sep_loss = mx.mean(diff_val * mx.maximum(0.0, 0.75 - pair_dist))

    blocks_swapped = mx.concatenate([blocks[:, 1:2, :], blocks[:, 0:1, :]], axis=1)
    s_swapped = model.encode_source_blocks(blocks_swapped)
    gauge_loss = mx.mean(mx.sum((s_vec - s_swapped) * (s_vec - s_swapped), axis=-1))

    return (
        3.0 * bce_final
        + 4.0 * brier_final
        + 0.015 * delta_reg
        + 0.08 * bce_m1
        + 0.15 * cash_loss
        + 0.25 * cont_loss
        + 0.04 * dyn_nll
        + 0.10 * sep_loss
        + 0.12 * gauge_loss
    )


def _evaluate_cohort(
    model: ZStarModel, items: list[MarketTrajectory], batch_size: int = 128
) -> tuple[list[float], list[float], np.ndarray]:
    probs: list[float] = []
    m1_probs: list[float] = []
    latents: list[np.ndarray] = []
    for i in range(0, len(items), batch_size):
        chunk = items[i : i + batch_size]
        blocks, obs, tau, sig, exog, px, _, _ = _stack_batch(chunk)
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


def _rust_obs_parity_vec(
    *,
    price: float,
    size: float,
    side_num: float,
    with_ctx: bool,
) -> np.ndarray:
    """Exact bit-for-bit parity vector matching `rust/latent/tests/contracts.rs` parity controls!"""
    v = np.zeros(32, dtype=np.float32)
    v[4] = 1.0  # TradePrint
    v[9] = price
    v[10] = float(math.log1p(size))
    v[11] = side_num
    v[12] = float(math.log(price / (1.0 - price)) / 6.0)
    v[16] = 1.0  # Constitutive
    v[17] = 1.0  # RecordObs
    if with_ctx:
        v[13] = float(math.log1p(45.0) / 10.0)
        v[14] = 0.18
        v[15] = 0.24
        v[24] = 0.30
        v[25] = 1.75
        v[26] = float(math.log1p(8.5))
        v[27] = 1.0
        v[28] = 0.42
        v[29] = 0.35
        v[30] = 0.12
        v[31] = 1.0
    return v


def export_verified_bundle(
    model: ZStarModel,
    dataset: RealTapeDataset,
    cal: CausalOosCalibrationReport,
    out_dir: Path,
    probe_block: np.ndarray,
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

    eval_digest = hashlib.sha256(b"semarb-real-tape-kalshi-pmus-v2").hexdigest()
    # STRICT NATURAL CAUSAL STEPS — ZERO CLAMPING (`sierra-4170bd1` §1)!
    selected_step = int(dataset.val_selected_step)
    issued_step = int(dataset.oos_min_issued_step)
    revealed_step = int(dataset.oos_max_revealed_step)
    assert selected_step <= issued_step < revealed_step, (
        f"Natural causal step order violated: {selected_step} <= {issued_step} < {revealed_step}"
    )

    manifest: dict[str, Any] = {
        "architecture_version": ARCHITECTURE_VERSION,
        "model_id": "semarb-zstar-bge384-cfb-mlx-v2",
        "spec": model.spec.to_dict(),
        "evaluator_version_digest": eval_digest,
        "parent_bundle_digest": "fef1239c110f443c12399191428f994a79619a983c9979b6a0ad95091c846ba1",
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
                "scope_id": cal.scope_id,
                "population_id": cal.population_id,
                "causal_selected_step": selected_step,
                "causal_issued_step": issued_step,
                "causal_revealed_step": revealed_step,
                "proper_brier": f"{cal.model_brier.numerator}/{cal.model_brier.denominator}",
                # Honest separation (`sierra-4170bd1` §3): neither a shared-escrow Claim B theorem
                # witness nor a single fixed-Bernoulli KL ball applies to heterogeneous cross-market cohorts!
                "escrow_e_value": None,
                "kl_certificate": None,
                "realized_net_cash_usd": None,
            }
        ],
    }
    manifest["bundle_digest"] = _compute_canonical_bundle_digest(manifest)

    (out_dir / "weights.bin").write_bytes(weights_bytes)
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    # Full Rust-vs-MLX parity probe covering:
    # (1) `encode_source_blocks`, (2) minute-one `init_subject_from_meaning` (`last_price_hint=None`),
    # (3) plain `step_assertion` (`price=0.65`, `dt=0`), AND
    # (4) 32-channel `step_assertion_with_context` with real CFB Asian moneyness + `dt = 15s`!
    blk_mx = mx.array(probe_block.astype(np.float32))[None, :]
    src_z = model.encode_source_blocks(blk_mx)
    g_zero = mx.zeros((model.spec.d_g,), dtype=mx.float32)
    f_init = model.init_subject_from_meaning(src_z, src_z, g_zero)
    init_p = mx.sigmoid(model.read_prob_logit(f_init, g_zero, last_price_hint=None))

    step_obs = _rust_obs_parity_vec(price=0.65, size=25.0, side_num=1.0, with_ctx=False)
    f_s1, g_s1 = model.step_ssm(
        f_init[None, :],
        mx.array(step_obs)[None, :],
        g_zero[None, :],
        mx.zeros((1, 1), dtype=mx.float32),
        mx.zeros((1, 1), dtype=mx.float32),
    )
    stepped_p = mx.sigmoid(
        model.read_prob_logit(
            f_s1[0], g_s1[0], last_price_hint=mx.array(0.65, dtype=mx.float32)
        )
    )

    # Context steps matching `contracts.rs`: p0 (`price=0.62`, `dt=0`) -> p1 (`price=0.68`, `dt=15s`)!
    ctx_obs0 = _rust_obs_parity_vec(price=0.62, size=10.0, side_num=1.0, with_ctx=True)
    f_c0, g_c0 = model.step_ssm(
        f_s1,
        mx.array(ctx_obs0)[None, :],
        g_s1,
        mx.zeros((1, 1), dtype=mx.float32),
        mx.zeros((1, 1), dtype=mx.float32),
    )
    ctx_obs1 = _rust_obs_parity_vec(price=0.68, size=35.0, side_num=1.0, with_ctx=True)
    tau_15 = mx.array([[float(math.log1p(15.0))]], dtype=mx.float32)
    f_c1, g_c1 = model.step_ssm(
        f_c0,
        mx.array(ctx_obs1)[None, :],
        g_c0,
        tau_15,
        mx.zeros((1, 1), dtype=mx.float32),
    )
    ctx_step_p = mx.sigmoid(
        model.read_prob_logit(
            f_c1[0], g_c1[0], last_price_hint=mx.array(0.68, dtype=mx.float32)
        )
    )
    mx.eval(src_z, init_p, stepped_p, ctx_step_p)

    parity_probe = {
        "semantic_block": [float(v) for v in probe_block.tolist()],
        "expected_src_vec_z": [float(v) for v in np.array(src_z, dtype=np.float32).tolist()],
        "expected_init_p_yes": float(np.array(init_p, dtype=np.float32).item()),
        "expected_stepped_p_yes": float(np.array(stepped_p, dtype=np.float32).item()),
        "expected_context_step_p_yes": float(np.array(ctx_step_p, dtype=np.float32).item()),
    }
    (out_dir / "parity_probe.json").write_text(json.dumps(parity_probe, indent=2) + "\n", encoding="utf-8")
    return manifest


def _is_liquid_market_price(t: MarketTrajectory) -> bool:
    """True iff `t.last_market_price` comes from a real trade print OR a fresh two-sided quote
    (excludes one-sided empty-book phantom midpoints like `bid=0.0, ask=0.82 -> mid=0.41`)."""
    if float(t.obs_seq[-1, 4]) == 1.0:
        return True
    return (
        t.last_bid is not None
        and t.last_ask is not None
        and 0.01 <= t.last_bid < t.last_ask <= 0.99
        and (t.last_ask - t.last_bid) <= 0.15
    )


def train_weight_bundle_v2(
    *,
    out_dir: Path = DEFAULT_OUT_DIR,
    epochs: int = 16,
    batch_size: int = 64,
    lr: float = 3.5e-4,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    print(f"[Z* v2 MLX Trainer] device={mx.default_device()}", flush=True)
    bge = BgeSemanticBlockEncoder()
    ds = load_full_real_dataset_v2(bge)
    # Keep ALL 5,223 training trajectories with principled liquidity weighting (`1.0` for real trade
    # prints & fresh two-sided books; `0.15` for one-sided empty-book tickers so CFB moneyness
    # physics still trains cleanly without memorizing phantom empty-book midpoints!).
    train_weights = [1.0 if _is_liquid_market_price(t) else 0.15 for t in ds.train_fit]
    val_clean = [t for t in ds.val_select if _is_liquid_market_price(t)]
    print(
        f"[Z* v2 MLX Trainer] strictly causal split (ZERO clamping): "
        f"train_fit={len(ds.train_fit)} (liquid={sum(1 for w in train_weights if w > 0.5)}), "
        f"val_select={len(ds.val_select)} (liquid={len(val_clean)}), "
        f"untouched_oos={len(ds.oos_test)} (oos_censored={ds.oos_censored_count}, "
        f"total_posed={ds.total_posed_count}, total_censored={ds.total_censored_count}, "
        f"verbatim_rules={ds.verbatim_coverage_count}/{len(ds.train_fit)+len(ds.val_select)+len(ds.oos_test)}, "
        f"cfb_linked={ds.cfb_linked_count}, unique_texts={ds.unique_governing_texts}, "
        f"permitted_frames={ds.total_permitted_frames}, barred_rfqs={ds.barred_rfq_frames_stripped})",
        flush=True,
    )

    spec = ArchSpec()
    model = ZStarModel(spec=spec, seed=42)
    mx.eval(model.parameters())
    optimizer = optim.AdamW(learning_rate=lr, weight_decay=8.0e-2)
    loss_and_grad_fn = nn.value_and_grad(model, _joint_realization_loss)

    rng = np.random.default_rng(42)
    val_y = [t.outcome for t in val_clean]
    val_clusters = [t.event_cluster for t in val_clean]
    val_base_px = [t.last_market_price for t in val_clean]
    val_base_brier = float(np.mean([(b - y) ** 2 for b, y in zip(val_base_px, val_y)]))
    val_cl_map_b: dict[str, list[float]] = {}
    for cl, b, y in zip(val_clusters, val_base_px, val_y):
        val_cl_map_b.setdefault(cl, []).append((b - y) ** 2)
    val_base_cl_brier = float(np.mean([np.mean(v) for v in val_cl_map_b.values()]))
    val_base_ll = float(
        np.mean(
            [
                math.log(min(max(b, 0.005), 0.995) if y >= 0.5 else 1.0 - min(max(b, 0.005), 0.995))
                for b, y in zip(val_base_px, val_y)
            ]
        )
    )
    print(
        f"[Z* v2 MLX Trainer] val_select (liquid) market baseline: brier={val_base_brier:.5f}, "
        f"cl_brier={val_base_cl_brier:.5f}, loglik={val_base_ll:.5f}",
        flush=True,
    )

    # Score epoch 0 (market-anchored cold init) so any selected checkpoint MUST beat cold anchor on val_clean!
    val_p0, _, _ = _evaluate_cohort(model, val_clean)
    val_brier0 = float(np.mean([(p - y) ** 2 for p, y in zip(val_p0, val_y)]))
    cl_map0: dict[str, list[float]] = {}
    for cl, p, y in zip(val_clusters, val_p0, val_y):
        cl_map0.setdefault(cl, []).append((p - y) ** 2)
    val_cl_brier0 = float(np.mean([np.mean(v) for v in cl_map0.values()]))
    val_ll0 = float(
        np.mean(
            [
                math.log(min(max(p, 0.005), 0.995) if y >= 0.5 else 1.0 - min(max(p, 0.005), 0.995))
                for p, y in zip(val_p0, val_y)
            ]
        )
    )
    best_val_score = val_brier0 + 0.5 * val_cl_brier0 - 0.25 * val_ll0
    best_epoch = 0
    best_snap = _snapshot_weights(model)
    print(
        f"  ep 00/{epochs} | cold_anchor | val_brier={val_brier0:.5f} | "
        f"val_cl_brier={val_cl_brier0:.5f} | val_ll={val_ll0:.5f}",
        flush=True,
    )

    for ep in range(1, epochs + 1):
        order = rng.permutation(len(ds.train_fit))
        ep_losses: list[float] = []
        for start in range(0, len(order), batch_size):
            idxs = order[start : start + batch_size]
            batch = [ds.train_fit[int(i)] for i in idxs]
            bw = [train_weights[int(i)] for i in idxs]
            if len(batch) < 2:
                continue
            blocks, obs, tau, sig, exog, px, y, sw = _stack_batch(batch, bw)
            blocks, obs, tau, sig, exog, px, y, sw = _flip_batch_symmetry(
                blocks, obs, tau, sig, exog, px, y, sw
            )
            loss, grads = loss_and_grad_fn(model, blocks, obs, tau, sig, exog, px, y, sw)
            optimizer.update(model, grads)
            mx.eval(loss, model.parameters(), optimizer.state)
            ep_losses.append(float(loss.item()))

        val_p, _, _ = _evaluate_cohort(model, val_clean)
        val_brier = float(np.mean([(p - y) ** 2 for p, y in zip(val_p, val_y)]))
        cl_map: dict[str, list[float]] = {}
        for cl, p, y in zip(val_clusters, val_p, val_y):
            cl_map.setdefault(cl, []).append((p - y) ** 2)
        val_cl_brier = float(np.mean([np.mean(v) for v in cl_map.values()]))
        val_ll = float(
            np.mean(
                [
                    math.log(min(max(p, 0.005), 0.995) if y >= 0.5 else 1.0 - min(max(p, 0.005), 0.995))
                    for p, y in zip(val_p, val_y)
                ]
            )
        )
        score = val_brier + 0.5 * val_cl_brier - 0.25 * val_ll
        if score < best_val_score:
            best_val_score = score
            best_epoch = ep
            best_snap = _snapshot_weights(model)
        if ep in (1, 2, 4, 8, 12, epochs):
            print(
                f"  ep {ep:02d}/{epochs} | loss={np.mean(ep_losses):.4f} | "
                f"val_brier={val_brier:.5f} | val_cl_brier={val_cl_brier:.5f} | "
                f"val_ll={val_ll:.5f} (best @ ep{best_epoch})",
                flush=True,
            )

    _restore_weights(model, best_snap)
    print(
        f"[Z* v2 MLX Trainer] frozen strictly-causal checkpoint @ ep{best_epoch}; "
        f"scoring UNTOUCHED OOS once...",
        flush=True,
    )

    oos_probs, oos_m1_probs, oos_latents = _evaluate_cohort(model, ds.oos_test)
    oos_baselines = [t.last_market_price for t in ds.oos_test]
    oos_bids = [t.last_bid for t in ds.oos_test]
    oos_asks = [t.last_ask for t in ds.oos_test]
    oos_last_is_trade = [bool(float(t.obs_seq[-1, 4]) == 1.0) for t in ds.oos_test]
    oos_outcomes = [t.outcome for t in ds.oos_test]
    oos_clusters = [t.event_cluster for t in ds.oos_test]
    oos_has_cfb = [t.has_primary_source_signal for t in ds.oos_test]

    cal = compute_causal_oos_calibration(
        probs=oos_probs,
        minute_one_probs=oos_m1_probs,
        baseline_prices=oos_baselines,
        bids=oos_bids,
        asks=oos_asks,
        last_is_trade=oos_last_is_trade,
        outcomes=oos_outcomes,
        clusters=oos_clusters,
        has_cfb_flags=oos_has_cfb,
        n_oos_censored=ds.oos_censored_count,
        scope_id="kalshi_pmus_all12_predeclared_causal_v2",
        population_id="cluster_disjoint_chronological_oos_20261207",
    )

    yes_lat = oos_latents[[i for i, y in enumerate(oos_outcomes) if y >= 0.5]]
    no_lat = oos_latents[[i for i, y in enumerate(oos_outcomes) if y < 0.5]]
    centroid_sep = (
        float(np.linalg.norm(yes_lat.mean(axis=0) - no_lat.mean(axis=0)))
        if (len(yes_lat) > 0 and len(no_lat) > 0)
        else 0.0
    )

    probe_item = next((t for t in ds.oos_test if t.has_verbatim_rule), ds.oos_test[0])
    manifest = export_verified_bundle(model, ds, cal, out_dir, probe_item.semantic_blocks[0])
    elapsed = time.perf_counter() - t0

    summary = {
        "architecture_version": ARCHITECTURE_VERSION,
        "device": str(mx.default_device()),
        "elapsed_sec": round(elapsed, 2),
        "bundle_digest": manifest["bundle_digest"],
        "weights_sha256": manifest["weights_sha256"],
        "weights_bytes": (out_dir / "weights.bin").stat().st_size,
        "permitted_training_digest": ds.permitted_training_digest,
        "barred_rfq_frames_stripped": ds.barred_rfq_frames_stripped,
        "total_permitted_frames": ds.total_permitted_frames,
        "segments_read_count": len(ds.segments_read),
        "posing_rule": "immutable expected_expiration_time-320s (fixed-schedule) | online_stopping_4obs_60s (variable-close); strictly flush-released available_wall_ns",
        "causal_steps_unclamped": {
            "val_selected_step": ds.val_selected_step,
            "oos_min_issued_step": ds.oos_min_issued_step,
            "oos_max_revealed_step": ds.oos_max_revealed_step,
        },
        "n_train_fit": len(ds.train_fit),
        "n_val_select": len(ds.val_select),
        "selected_epoch": best_epoch,
        "n_oos_resolved": cal.n_oos_resolved,
        "n_oos_censored": cal.n_oos_censored,
        "n_oos_clusters": cal.n_clusters,
        "total_posed_count": ds.total_posed_count,
        "total_censored_count": ds.total_censored_count,
        "verbatim_rules_attached": ds.verbatim_coverage_count,
        "cfb_primary_source_linked": ds.cfb_linked_count,
        "unique_governing_texts": ds.unique_governing_texts,
        "oos_model_brier": round(float(cal.model_brier), 6),
        "oos_model_brier_censoring_bracket": [
            round(float(cal.model_brier_censoring_lo), 6),
            round(float(cal.model_brier_censoring_hi), 6),
        ],
        "oos_market_baseline_brier": round(float(cal.baseline_market_brier), 6),
        "oos_market_brier_censoring_bracket": [
            round(float(cal.baseline_market_brier_censoring_lo), 6),
            round(float(cal.baseline_market_brier_censoring_hi), 6),
        ],
        "oos_const_baseline_brier": round(float(cal.baseline_const_brier), 6),
        "oos_cluster_model_brier": round(float(cal.cluster_model_brier), 6),
        "oos_cluster_market_brier": round(float(cal.cluster_market_brier), 6),
        "oos_minute_one_brier": round(float(cal.minute_one_brier), 6),
        "oos_model_mean_loglik": round(cal.mean_oos_loglik, 6),
        "oos_market_mean_loglik": round(cal.baseline_mean_oos_loglik, 6),
        "oos_liquid_real_trade_prints": {
            "n_markets": cal.trade_print_slice.n_markets,
            "n_clusters": cal.trade_print_slice.n_clusters,
            "model_brier": cal.trade_print_slice.model_brier,
            "market_brier": cal.trade_print_slice.market_brier,
            "cluster_model_brier": cal.trade_print_slice.cluster_model_brier,
            "cluster_market_brier": cal.trade_print_slice.cluster_market_brier,
            "cluster_brier_t_stat": cal.trade_print_slice.cluster_brier_t_stat,
            "model_mean_loglik": cal.trade_print_slice.model_mean_loglik,
            "market_mean_loglik": cal.trade_print_slice.market_mean_loglik,
        },
        "oos_liquid_fresh_two_sided_tickers": {
            "n_markets": cal.fresh_two_sided_slice.n_markets,
            "n_clusters": cal.fresh_two_sided_slice.n_clusters,
            "model_brier": cal.fresh_two_sided_slice.model_brier,
            "market_brier": cal.fresh_two_sided_slice.market_brier,
            "cluster_model_brier": cal.fresh_two_sided_slice.cluster_model_brier,
            "cluster_market_brier": cal.fresh_two_sided_slice.cluster_market_brier,
            "cluster_brier_t_stat": cal.fresh_two_sided_slice.cluster_brier_t_stat,
            "model_mean_loglik": cal.fresh_two_sided_slice.model_mean_loglik,
            "market_mean_loglik": cal.fresh_two_sided_slice.market_mean_loglik,
        },
        "oos_liquid_cfb_trade_prints": (
            {
                "n_markets": cal.cfb_trade_print_slice.n_markets,
                "n_clusters": cal.cfb_trade_print_slice.n_clusters,
                "model_brier": cal.cfb_trade_print_slice.model_brier,
                "market_brier": cal.cfb_trade_print_slice.market_brier,
                "model_mean_loglik": cal.cfb_trade_print_slice.model_mean_loglik,
                "market_mean_loglik": cal.cfb_trade_print_slice.market_mean_loglik,
            }
            if cal.cfb_trade_print_slice is not None
            else None
        ),
        "simulated_price_null_e_product_liquid": round(
            float(cal.simulated_price_null_e_product_liquid), 6
        ),
        "heterogeneous_kl_certificate": None,
        "oos_yes_no_centroid_l2_sep": round(centroid_sep, 4),
        "oos_replay": {
            "grade": cal.replay.grade,
            "full_spread_fresh_ticker_trades": cal.replay.full_spread_trades,
            "full_spread_fresh_ticker_hits": cal.replay.full_spread_hits,
            "full_spread_fresh_ticker_gross_usd": cal.replay.full_spread_gross_usd,
            "full_spread_fresh_ticker_net_centicent_usd": cal.replay.full_spread_net_centicent_usd,
            "full_spread_fresh_ticker_net_cent_usd": cal.replay.full_spread_net_cent_usd,
            "trade_print_1c_slip_trades": cal.replay.trade_print_1c_trades,
            "trade_print_1c_slip_hits": cal.replay.trade_print_1c_hits,
            "trade_print_1c_slip_clusters": cal.replay.trade_print_1c_clusters,
            "trade_print_1c_slip_gross_usd": cal.replay.trade_print_1c_gross_usd,
            "trade_print_1c_slip_fees_centicent_usd": cal.replay.trade_print_1c_fees_centicent_usd,
            "trade_print_1c_slip_net_centicent_usd": cal.replay.trade_print_1c_net_centicent_usd,
            "trade_print_1c_slip_net_cent_usd": cal.replay.trade_print_1c_net_cent_usd,
            "trade_print_1c_slip_cluster_t_stat": cal.replay.trade_print_1c_cluster_t_stat,
            "maker_trades": cal.replay.maker_trades,
            "maker_hits": cal.replay.maker_hits,
            "maker_net_zero_fee_usd": cal.replay.maker_net_zero_fee_usd,
            "bankroll_20_taker_net_usd": cal.replay.bankroll_20_taker_net_usd,
            "bankroll_20_max_drawdown_usd": cal.replay.bankroll_20_max_drawdown_usd,
        },
    }
    (out_dir / "training_report.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2), flush=True)
    return summary


if __name__ == "__main__":
    train_weight_bundle_v2()
