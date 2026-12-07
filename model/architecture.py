"""Apple Silicon Metal GPU (`mlx.core` + `mlx.nn`) realization of `Z*` with EXACT tensor-for-tensor
and formula-for-formula parity against `#![forbid(unsafe_code)]` `rust/latent`!

Zero arbitrary constants:
- Exact unbounded `logit(p)` (no `0.002/0.998` clamp);
- Smooth `tanh` shared market factor `g_t` (no `[-10, 10]` clamp);
- Smooth `softplus` dynamics variance (no `[-8, 4]` clamp);
- Masked variable-length cross-block attention (`S_t`, zero `max_blocks` cap);
- Genuine cross-entity multi-head attention `c_rel` in `init_subject_from_meaning` (matching
  `rust/latent/src/engine.rs::init_subject_from_meaning` across all co-active sources & subjects);
- Learned GRU `RecurrentReasoner` with unbounded `read.cash`-projected graded claim payouts
  (matching `rust/latent/src/reason.rs`, zero `sin()` jitter and zero `[0, 1]` payout clipping!).
"""
from __future__ import annotations

import math
from dataclasses import dataclass

import mlx.core as mx
import mlx.nn as nn
import numpy as np

ARCHITECTURE_VERSION = "semarb-zstar-v2"
LAYER_NORM_EPS = 1e-5


@dataclass(frozen=True)
class ArchSpec:
    d_sem: int = 384
    d_z: int = 128
    d_g: int = 64
    d_h: int = 128
    d_obs: int = 32
    d_act: int = 16
    d_exog: int = 16
    num_heads: int = 4
    max_hypotheses: int = 4

    def to_dict(self) -> dict[str, int]:
        return {
            "d_sem": self.d_sem,
            "d_z": self.d_z,
            "d_g": self.d_g,
            "d_h": self.d_h,
            "d_obs": self.d_obs,
            "d_act": self.d_act,
            "d_exog": self.d_exog,
            "num_heads": self.num_heads,
            "max_hypotheses": self.max_hypotheses,
        }


def gelu_approx_mlx(x: mx.array) -> mx.array:
    """Exact formula parity with `rust/latent/src/math.rs::gelu_scalar`."""
    return 0.5 * x * (1.0 + mx.tanh(0.7978846 * (x + 0.044715 * x * x * x)))


def layer_norm_mlx(
    x: mx.array, gamma: mx.array, beta: mx.array, eps: float = LAYER_NORM_EPS
) -> mx.array:
    """Exact formula parity with `rust/latent/src/math.rs::layer_norm`."""
    mean = mx.mean(x, axis=-1, keepdims=True)
    var = mx.mean((x - mean) * (x - mean), axis=-1, keepdims=True)
    return (x - mean) * mx.rsqrt(var + eps) * gamma + beta


def softplus_mlx(x: mx.array) -> mx.array:
    """Numerically stable softplus matching `rust/latent/src/math.rs::softplus_scalar`."""
    return mx.maximum(x, 0.0) + mx.log(1.0 + mx.exp(-mx.abs(x)))


def linear_mlx(x: mx.array, w: mx.array, b: mx.array) -> mx.array:
    return x @ mx.transpose(w) + b


def multi_head_attend_single(
    q: mx.array, keys: mx.array, values: mx.array, num_heads: int
) -> mx.array:
    """Single-query multi-head attention matching `rust/latent/src/math.rs::multi_head_attend`.

    q: `[d_model]`, keys/values: `[K, d_model]` -> `[d_model]`.
    """
    d_model = q.shape[-1]
    d_head = d_model // num_heads
    scale = 1.0 / math.sqrt(float(d_head))
    qh = mx.reshape(q, (num_heads, 1, d_head))  # [H, 1, d_head]
    kh = mx.transpose(mx.reshape(keys, (-1, num_heads, d_head)), (1, 0, 2))  # [H, K, d_head]
    vh = mx.transpose(mx.reshape(values, (-1, num_heads, d_head)), (1, 0, 2))  # [H, K, d_head]
    scores = mx.matmul(qh, mx.transpose(kh, (0, 2, 1))) * scale  # [H, 1, K]
    weights = mx.softmax(scores, axis=-1)
    out = mx.matmul(weights, vh)  # [H, 1, d_head]
    return mx.reshape(out, (d_model,))


def multi_head_attend_batched(
    q: mx.array,
    keys: mx.array,
    values: mx.array,
    num_heads: int,
    key_mask: mx.array | None = None,
) -> mx.array:
    """Batched single-query multi-head attention supporting arbitrary variable-length block padding."""
    B, K, d_model = keys.shape
    d_head = d_model // num_heads
    scale = 1.0 / math.sqrt(float(d_head))
    if q.ndim == 1:
        q = mx.broadcast_to(q[None, :], (B, d_model))
    qh = mx.reshape(q, (B, num_heads, 1, d_head))
    kh = mx.transpose(mx.reshape(keys, (B, K, num_heads, d_head)), (0, 2, 1, 3))
    vh = mx.transpose(mx.reshape(values, (B, K, num_heads, d_head)), (0, 2, 1, 3))
    scores = mx.matmul(qh, mx.transpose(kh, (0, 1, 3, 2))) * scale  # [B, H, 1, K]
    if key_mask is not None:
        pad_bias = (1.0 - key_mask.astype(mx.float32))[:, None, None, :] * (-1e9)
        scores = scores + pad_bias
    weights = mx.softmax(scores, axis=-1)
    out = mx.matmul(weights, vh)  # [B, H, 1, d_head]
    return mx.reshape(out, (B, d_model))


def _xavier_init(shape: tuple[int, ...], rng: np.random.Generator, gain: float = 0.5) -> mx.array:
    fan_in = shape[1] if len(shape) >= 2 else shape[0]
    bound = math.sqrt(1.0 / max(1, fan_in)) * gain
    return mx.array(rng.uniform(-bound, bound, size=shape).astype(np.float32))


class ZStarModel(nn.Module):
    """Full 6-pillar `Z*` neural architecture in `mlx.nn` with exact 47-tensor Rust parity."""

    def __init__(self, spec: ArchSpec = ArchSpec(), seed: int = 42) -> None:
        super().__init__()
        self.spec = spec
        rng = np.random.default_rng(seed)

        s = spec
        ssm_in = s.d_z + s.d_obs + s.d_g + 2
        g_gate_in = s.d_g + s.d_obs
        init_in = 2 * s.d_z + s.d_g
        dyn_in = s.d_z + s.d_g + s.d_act + s.d_exog + 1
        reas_in = s.d_h + s.d_z + s.d_g + 8
        val_in = s.d_z + s.d_g + s.d_act

        # 1. Source cross-block encoder E_src (S_t)
        self.src_blk1_w = _xavier_init((s.d_z, s.d_sem), rng)
        self.src_blk1_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.src_blk2_w = _xavier_init((s.d_z, s.d_z), rng)
        self.src_blk2_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.src_ln_blk_gamma = mx.ones((s.d_z,), dtype=mx.float32)
        self.src_ln_blk_beta = mx.zeros((s.d_z,), dtype=mx.float32)
        self.src_pool_q = _xavier_init((s.d_z,), rng)
        self.src_wk_w = _xavier_init((s.d_z, s.d_z), rng)
        self.src_wk_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.src_wv_w = _xavier_init((s.d_z, s.d_z), rng)
        self.src_wv_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.src_wo_w = _xavier_init((s.d_z, s.d_z), rng)
        self.src_wo_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.src_ln_out_gamma = mx.ones((s.d_z,), dtype=mx.float32)
        self.src_ln_out_beta = mx.zeros((s.d_z,), dtype=mx.float32)

        # 2. Minute-one semantic initializer (initSubjectFromMeaning)
        self.init_w1 = _xavier_init((s.d_z, init_in), rng)
        self.init_b1 = mx.zeros((s.d_z,), dtype=mx.float32)

        # 3. Continuous-time neural SSM + shared factor g_t (F_t)
        self.ssm_log_lambda = mx.full((s.d_z,), -1.0, dtype=mx.float32)
        self.ssm_gate_w = _xavier_init((s.d_z, ssm_in), rng)
        self.ssm_gate_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.ssm_cand_w = _xavier_init((s.d_z, ssm_in), rng)
        self.ssm_cand_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.ssm_g_log_lambda = mx.full((s.d_g,), -1.0, dtype=mx.float32)
        self.ssm_f_to_g_w = _xavier_init((s.d_g, s.d_z), rng)
        self.ssm_f_to_g_b = mx.zeros((s.d_g,), dtype=mx.float32)
        self.ssm_g_gate_w = _xavier_init((s.d_g, g_gate_in), rng)
        self.ssm_g_gate_b = mx.zeros((s.d_g,), dtype=mx.float32)

        # 4. Action- and exogenous-conditioned dynamics predictor P_phi
        self.dyn_hidden_w = _xavier_init((s.d_z, dyn_in), rng)
        self.dyn_hidden_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.dyn_mu_w = _xavier_init((s.d_z, s.d_z), rng)
        self.dyn_mu_b = mx.zeros((s.d_z,), dtype=mx.float32)
        self.dyn_logvar_w = _xavier_init((s.d_z, s.d_z), rng)
        self.dyn_logvar_b = mx.zeros((s.d_z,), dtype=mx.float32)

        # 5. Recurrent test-time CEGIS reasoner R_psi
        self.reas_init_w = _xavier_init((s.d_h, s.d_z + s.d_g), rng)
        self.reas_init_b = mx.zeros((s.d_h,), dtype=mx.float32)
        self.reas_gate_w = _xavier_init((s.d_h, reas_in), rng)
        self.reas_gate_b = mx.zeros((s.d_h,), dtype=mx.float32)
        self.reas_cand_w = _xavier_init((s.d_h, reas_in), rng)
        self.reas_cand_b = mx.zeros((s.d_h,), dtype=mx.float32)
        self.reas_voi_w = _xavier_init((2, s.d_h), rng)
        self.reas_voi_b = mx.zeros((2,), dtype=mx.float32)

        # 6. Polymorphic readout & unified meta-agency value heads
        self.read_prob_w = _xavier_init((2, s.d_z + s.d_g), rng, gain=0.02)
        self.read_prob_b = mx.array([0.0, 0.0], dtype=mx.float32)
        self.read_cash_w = _xavier_init((2, s.d_z + s.d_g), rng)
        self.read_cash_b = mx.zeros((2,), dtype=mx.float32)
        self.val_cont_w = _xavier_init((2, val_in), rng)
        self.val_cont_b = mx.zeros((2,), dtype=mx.float32)

    # --- Exact neural maps matching `rust/latent/src/{engine,reason}.rs` ---

    def encode_source_blocks(
        self, blocks: mx.array, block_mask: mx.array | None = None
    ) -> mx.array:
        """Encode variable-length `[B, K, d_sem]` (with optional `[B, K]` valid mask) or unbatched
        `[K, d_sem]` pretrained semantic blocks -> `[B, d_z]` or `[d_z]`."""
        unbatched = blocks.ndim == 2
        if unbatched:
            blocks = blocks[None, :, :]
            if block_mask is not None and block_mask.ndim == 1:
                block_mask = block_mask[None, :]
        h1 = gelu_approx_mlx(linear_mlx(blocks, self.src_blk1_w, self.src_blk1_b))
        h2 = linear_mlx(h1, self.src_blk2_w, self.src_blk2_b)
        u = layer_norm_mlx(h2, self.src_ln_blk_gamma, self.src_ln_blk_beta)
        keys = linear_mlx(u, self.src_wk_w, self.src_wk_b)
        vals = linear_mlx(u, self.src_wv_w, self.src_wv_b)
        pooled = multi_head_attend_batched(
            self.src_pool_q, keys, vals, self.spec.num_heads, key_mask=block_mask
        )
        out_proj = linear_mlx(pooled, self.src_wo_w, self.src_wo_b)
        out = layer_norm_mlx(out_proj, self.src_ln_out_gamma, self.src_ln_out_beta)
        return out[0] if unbatched else out

    def init_subject_from_meaning(
        self, s_new: mx.array, c_rel: mx.array, g_t: mx.array
    ) -> mx.array:
        """Batched or single minute-one semantic initialization (`Latent.lean:466`)."""
        inp = mx.concatenate([s_new, c_rel, g_t], axis=-1)
        return mx.tanh(linear_mlx(inp, self.init_w1, self.init_b1))

    def cross_entity_init_subject(
        self,
        s_new: mx.array,
        active_context_vecs: list[mx.array],
        g_t: mx.array,
    ) -> mx.array:
        """Exact parity with `rust/latent/src/engine.rs::init_subject_from_meaning`:
        computes genuine multi-head cross-entity attention `c_rel` over all currently active
        sources and subjects in the universe before initializing `f_init`!"""
        if active_context_vecs:
            ctx = mx.stack(active_context_vecs, axis=0)  # [M, d_z]
            c_rel = multi_head_attend_single(s_new, ctx, ctx, self.spec.num_heads)
        else:
            c_rel = s_new
        return self.init_subject_from_meaning(s_new, c_rel, g_t)

    def step_ssm(
        self,
        f_prev: mx.array,
        x_obs: mx.array,
        g_prev: mx.array,
        tau: mx.array,
        sigma_dt: mx.array,
        tau_g: mx.array | None = None,
    ) -> tuple[mx.array, mx.array]:
        """Exact continuous-time neural SSM + shared factor `g_t` update matching `engine.rs`!"""
        lam = softplus_mlx(self.ssm_log_lambda)
        f_dec = mx.exp(-lam * tau) * f_prev
        ssm_inp = mx.concatenate([f_dec, x_obs, g_prev, tau, sigma_dt], axis=-1)
        gate = mx.sigmoid(linear_mlx(ssm_inp, self.ssm_gate_w, self.ssm_gate_b))
        cand = mx.tanh(linear_mlx(ssm_inp, self.ssm_cand_w, self.ssm_cand_b))
        f_next = (1.0 - gate) * f_dec + gate * cand
        delta_f = f_next - f_prev

        tg = tau if tau_g is None else tau_g
        lam_g = softplus_mlx(self.ssm_g_log_lambda)
        g_dec = mx.exp(-lam_g * tg) * g_prev
        g_upd = mx.tanh(linear_mlx(delta_f, self.ssm_f_to_g_w, self.ssm_f_to_g_b))
        g_gate_inp = mx.concatenate([g_prev, x_obs], axis=-1)
        g_gate = mx.sigmoid(linear_mlx(g_gate_inp, self.ssm_g_gate_w, self.ssm_g_gate_b))
        g_next = mx.tanh(g_dec + g_upd * g_gate)
        return f_next, g_next

    def predict_dynamics(
        self,
        z_subj: mx.array,
        g_t: mx.array,
        policy: mx.array,
        exog: mx.array,
        log1p_horizon: mx.array,
    ) -> tuple[mx.array, mx.array]:
        """Action- & exogenous-conditioned successor distribution `(mean_z, var_z)` matching
        `engine.rs` (`var_z = softplus(raw_logvar) > 0`, ZERO arbitrary `[-8, 4]` clamp!)."""
        inp = mx.concatenate([z_subj, g_t, policy, exog, log1p_horizon], axis=-1)
        hidden = gelu_approx_mlx(linear_mlx(inp, self.dyn_hidden_w, self.dyn_hidden_b))
        delta_mu = linear_mlx(hidden, self.dyn_mu_w, self.dyn_mu_b)
        mean_z = mx.tanh(z_subj + delta_mu)
        var_z = softplus_mlx(linear_mlx(hidden, self.dyn_logvar_w, self.dyn_logvar_b))
        return mean_z, var_z

    def reason_init(self, z_subj: mx.array, g_t: mx.array) -> mx.array:
        """Exact parity with `rust/latent/src/reason.rs::RecurrentReasoner::init` -> `[B, M, d_h]`."""
        B = z_subj.shape[0]
        M = self.spec.max_hypotheses
        zg = mx.concatenate([z_subj, g_t], axis=-1)
        base_h = mx.tanh(linear_mlx(zg, self.reas_init_w, self.reas_init_b))

        slot_vecs = np.zeros((M, 8), dtype=np.float32)
        for idx in range(M):
            slot_vecs[idx, idx % 8] = 1.0
            if idx >= 8:
                slot_vecs[idx, (idx // 8) % 8] += 1.0
        slots = mx.broadcast_to(mx.array(slot_vecs)[None, :, :], (B, M, 8))
        base_exp = mx.broadcast_to(base_h[:, None, :], (B, M, self.spec.d_h))
        zg_exp = mx.broadcast_to(zg[:, None, :], (B, M, self.spec.d_z + self.spec.d_g))
        inp = mx.concatenate([base_exp, zg_exp, slots], axis=-1)
        gate = mx.sigmoid(linear_mlx(inp, self.reas_gate_w, self.reas_gate_b))
        cand = mx.tanh(linear_mlx(inp, self.reas_cand_w, self.reas_cand_b))
        return (1.0 - gate) * base_exp + gate * cand

    def reason_step(
        self, h_hyps: mx.array, z_subj: mx.array, g_t: mx.array, fb_vec: mx.array
    ) -> tuple[mx.array, mx.array]:
        """Exact parity with `rust/latent/src/reason.rs::RecurrentReasoner::step`."""
        B, M, _ = h_hyps.shape
        zg = mx.concatenate([z_subj, g_t], axis=-1)
        zg_exp = mx.broadcast_to(zg[:, None, :], (B, M, self.spec.d_z + self.spec.d_g))
        fb_exp = mx.broadcast_to(fb_vec[:, None, :], (B, M, 8))
        inp = mx.concatenate([h_hyps, zg_exp, fb_exp], axis=-1)
        gate = mx.sigmoid(linear_mlx(inp, self.reas_gate_w, self.reas_gate_b))
        cand = mx.tanh(linear_mlx(inp, self.reas_cand_w, self.reas_cand_b))
        h_next = (1.0 - gate) * h_hyps + gate * cand
        voi_out = linear_mlx(h_next, self.reas_voi_w, self.reas_voi_b)
        return h_next, voi_out

    def reason_claim_payouts(
        self, h_hyps: mx.array, z_subj: mx.array, g_t: mx.array
    ) -> mx.array:
        """Exact parity with `rust/latent/src/reason.rs::hypothesis_claim_payout_f32`:
        projects `(z_subj + h_hyp, g_t)` through `read.cash` row 0 -> unbounded graded payout `[B, M]`!"""
        B, M, d_h = h_hyps.shape
        d_z = self.spec.d_z
        if d_h == d_z:
            h_aligned = h_hyps
        else:
            idxs = mx.array([j % d_h for j in range(d_z)], dtype=mx.int32)
            h_aligned = h_hyps[:, :, idxs]
        z_exp = mx.broadcast_to(z_subj[:, None, :], (B, M, d_z))
        g_exp = mx.broadcast_to(g_t[:, None, :], (B, M, self.spec.d_g))
        zg = mx.concatenate([z_exp + h_aligned, g_exp], axis=-1)
        return linear_mlx(zg, self.read_cash_w, self.read_cash_b)[:, :, 0]

    def read_prob_logit(
        self,
        z_subj: mx.array,
        g_t: mx.array,
        last_price_hint: mx.array | None = None,
        has_price_hint: mx.array | None = None,
    ) -> mx.array:
        """Exact parity with `rust/latent/src/engine.rs::fuse_prob_logit` (ZERO `0.002/0.998` clamp!)."""
        zg = mx.concatenate([z_subj, g_t], axis=-1)
        out = linear_mlx(zg, self.read_prob_w, self.read_prob_b)
        delta_logit = out[..., 0]
        if last_price_hint is None:
            return delta_logit
        gate = 2.0 * mx.sigmoid(out[..., 1])
        # Guard strictly against exact 0.0 / 1.0 IEEE-754 infinity using machine epsilon, NOT arbitrary 0.002!
        eps = float(np.finfo(np.float32).eps)
        p_safe = mx.clip(last_price_hint, eps, 1.0 - eps)
        mkt_logit = mx.log(p_safe / (1.0 - p_safe))
        anchored = gate * mkt_logit + delta_logit
        if has_price_hint is None:
            return anchored
        mask = has_price_hint.astype(mx.float32)
        return mask * anchored + (1.0 - mask) * delta_logit

    def read_cash_params(self, z_subj: mx.array, g_t: mx.array) -> mx.array:
        """Return `(mid, raw_half_width)` where `half_width = softplus(raw_half_width)` (ZERO `* 0.25`!)."""
        zg = mx.concatenate([z_subj, g_t], axis=-1)
        return linear_mlx(zg, self.read_cash_w, self.read_cash_b)

    def continuation_value(self, z_subj: mx.array, g_t: mx.array, policy: mx.array) -> mx.array:
        inp = mx.concatenate([z_subj, g_t, policy], axis=-1)
        return linear_mlx(inp, self.val_cont_w, self.val_cont_b)

    def ordered_named_tensors(self) -> list[tuple[str, mx.array]]:
        """Exact 47 tensors in canonical order matching `rust/latent/src/bundle.rs`!"""
        return [
            ("src.blk1.w", self.src_blk1_w),
            ("src.blk1.b", self.src_blk1_b),
            ("src.blk2.w", self.src_blk2_w),
            ("src.blk2.b", self.src_blk2_b),
            ("src.ln_blk.gamma", self.src_ln_blk_gamma),
            ("src.ln_blk.beta", self.src_ln_blk_beta),
            ("src.pool_q", self.src_pool_q),
            ("src.wk.w", self.src_wk_w),
            ("src.wk.b", self.src_wk_b),
            ("src.wv.w", self.src_wv_w),
            ("src.wv.b", self.src_wv_b),
            ("src.wo.w", self.src_wo_w),
            ("src.wo.b", self.src_wo_b),
            ("src.ln_out.gamma", self.src_ln_out_gamma),
            ("src.ln_out.beta", self.src_ln_out_beta),
            ("init.w1", self.init_w1),
            ("init.b1", self.init_b1),
            ("ssm.log_lambda", self.ssm_log_lambda),
            ("ssm.gate.w", self.ssm_gate_w),
            ("ssm.gate.b", self.ssm_gate_b),
            ("ssm.cand.w", self.ssm_cand_w),
            ("ssm.cand.b", self.ssm_cand_b),
            ("ssm.g_log_lambda", self.ssm_g_log_lambda),
            ("ssm.f_to_g.w", self.ssm_f_to_g_w),
            ("ssm.f_to_g.b", self.ssm_f_to_g_b),
            ("ssm.g_gate.w", self.ssm_g_gate_w),
            ("ssm.g_gate.b", self.ssm_g_gate_b),
            ("dyn.hidden.w", self.dyn_hidden_w),
            ("dyn.hidden.b", self.dyn_hidden_b),
            ("dyn.mu.w", self.dyn_mu_w),
            ("dyn.mu.b", self.dyn_mu_b),
            ("dyn.logvar.w", self.dyn_logvar_w),
            ("dyn.logvar.b", self.dyn_logvar_b),
            ("reas.init.w", self.reas_init_w),
            ("reas.init.b", self.reas_init_b),
            ("reas.gate.w", self.reas_gate_w),
            ("reas.gate.b", self.reas_gate_b),
            ("reas.cand.w", self.reas_cand_w),
            ("reas.cand.b", self.reas_cand_b),
            ("reas.voi.w", self.reas_voi_w),
            ("reas.voi.b", self.reas_voi_b),
            ("read.prob.w", self.read_prob_w),
            ("read.prob.b", self.read_prob_b),
            ("read.cash.w", self.read_cash_w),
            ("read.cash.b", self.read_cash_b),
            ("val.cont.w", self.val_cont_w),
            ("val.cont.b", self.val_cont_b),
        ]
