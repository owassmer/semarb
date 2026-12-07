//! Pure `#![forbid(unsafe_code)]`, zero-`as` IEEE-754 `f32` neural primitives with exact
//! formula-for-formula parity against `model/architecture.py` (`mlx.core` / `mlx.nn`).
//!
//! Includes exact IEEE-754 `f32::to_bits` dyadic conversion to/from [`ExactRat`] so continuous
//! neural outputs enter exact rational verification and KL-ball enclosures with ZERO `as` casts
//! and ZERO hidden truncation.

use dataset::rat::ExactRat;

use crate::LatentError;

/// Convert a `u128` to `f32` via exact 16-bit limbs (zero `as` casts).
pub fn u128_to_f32(mut v: u128) -> f32 {
    if v == 0 {
        return 0.0;
    }
    let mut limbs = [0u16; 8];
    let mut count = 0usize;
    while v > 0 {
        let low = u16::try_from(v & 0xFFFF).expect("masked 16-bit limb fits u16");
        limbs[count] = low;
        count += 1;
        v >>= 16;
    }
    let mut acc = 0.0f32;
    let mut idx = count;
    while idx > 0 {
        idx -= 1;
        acc = acc * 65536.0 + f32::from(limbs[idx]);
    }
    acc
}

/// Convert an `i128` to `f32` via exact 16-bit limbs (zero `as` casts).
pub fn i128_to_f32(v: i128) -> f32 {
    let mag = u128_to_f32(v.unsigned_abs());
    if v < 0 {
        -mag
    } else {
        mag
    }
}

/// Convert a `usize` to `f32` without `as` casts.
pub fn usize_to_f32(v: usize) -> f32 {
    u128_to_f32(u128::try_from(v).expect("usize fits u128"))
}

/// Convert a `u64` to `f32` without `as` casts.
pub fn u64_to_f32(v: u64) -> f32 {
    u128_to_f32(u128::from(v))
}

/// Exact IEEE-754 `f64::to_bits` conversion of `round(v * 2^30)` into `i128` (ZERO `as` casts!).
///
/// Used by [`crate::state::InducedUniverseBank`] so additive monoid accumulation and subtraction
/// across arbitrarily many entities (`N = 180,000+`) is an exact commutative, associative abelian
/// group with ZERO floating-point drift across incremental updates or source permutations.
pub fn f64_to_fixed_i128(v: f64) -> Result<i128, LatentError> {
    if !v.is_finite() {
        return Err(LatentError::NonFiniteValue {
            detail: format!("cannot convert non-finite f64 ({v}) to fixed i128"),
        });
    }
    if v == 0.0 {
        return Ok(0);
    }
    let bits = v.to_bits();
    let neg = (bits >> 63) != 0;
    let exp_bits = (bits >> 52) & 0x7FF;
    let frac_bits = bits & 0x000F_FFFF_FFFF_FFFF;
    if exp_bits == 0 {
        return Ok(0);
    }
    let mant = frac_bits | 0x0010_0000_0000_0000;
    let exp_i = i32::try_from(exp_bits).expect("11-bit exp fits i32");
    // Exact value = (-1)^neg * mant * 2^(exp_i - 1023 - 52), scaled by 2^30 => exp_pow2 = exp_i - 1045.
    let exp_pow2 = exp_i - 1045;
    if exp_pow2 < -60 {
        return Ok(0);
    }
    if exp_pow2 > 70 {
        return Err(LatentError::NonFiniteValue {
            detail: format!("f64 value {v} magnitude exceeds fixed-point i128 range"),
        });
    }
    let base = u128::from(mant);
    let scaled_u: u128 = if exp_pow2 >= 0 {
        let sh = u32::try_from(exp_pow2).expect("non-negative shift");
        base.checked_shl(sh)
            .ok_or_else(|| LatentError::NonFiniteValue {
                detail: format!("fixed-point shift overflow for f64 {v}"),
            })?
    } else {
        let sh = u32::try_from(-exp_pow2).expect("positive shift");
        if sh >= 128 {
            0
        } else {
            let half = 1u128 << (sh - 1);
            match base.checked_add(half) {
                Some(sum) => sum >> sh,
                None => (base >> sh) + 1,
            }
        }
    };
    let scaled_i = i128::try_from(scaled_u).map_err(|_| LatentError::NonFiniteValue {
        detail: format!("scaled f64 {v} exceeds i128"),
    })?;
    Ok(if neg { -scaled_i } else { scaled_i })
}

/// Convert an [`ExactRat`] into a finite `f32` (never returns NaN/Inf on normal market quantities).
pub fn exact_rat_to_f32(r: ExactRat) -> Result<f32, LatentError> {
    let num_f = i128_to_f32(r.num());
    let den_f = u128_to_f32(r.den());
    let val = num_f / den_f;
    if !val.is_finite() {
        return Err(LatentError::NonFiniteValue {
            detail: format!("ExactRat {r} converted to non-finite f32"),
        });
    }
    Ok(val)
}

/// Exact dyadic conversion of any finite `f32` into [`ExactRat`] rounded to nearest grid point
/// `1 / grid_den` via IEEE-754 bit decomposition (`f32::to_bits()`, ZERO `as` casts!).
pub fn f32_to_exact_rat(v: f32, grid_den: u64) -> Result<ExactRat, LatentError> {
    if !v.is_finite() {
        return Err(LatentError::NonFiniteValue {
            detail: format!("cannot convert non-finite f32 ({v}) to ExactRat"),
        });
    }
    if grid_den == 0 {
        return Err(LatentError::QueryError {
            detail: "grid_den cannot be zero".to_owned(),
        });
    }
    if v == 0.0 {
        return Ok(ExactRat::ZERO);
    }
    let bits = v.to_bits();
    let neg = (bits >> 31) != 0;
    let exp_bits = (bits >> 23) & 0xFF;
    let frac_bits = bits & 0x007F_FFFF;

    // Decode exact value = (-1)^neg * mant * 2^exp_pow2.
    let (mant, exp_pow2): (u64, i32) = if exp_bits == 0 {
        // Subnormal: mant * 2^(-149)
        (u64::from(frac_bits), -149)
    } else {
        // Normal: (2^23 + frac) * 2^(exp_bits - 127 - 23)
        let exp_i = i32::try_from(exp_bits).expect("8-bit exp fits i32");
        (u64::from(frac_bits | 0x0080_0000), exp_i - 150)
    };

    // Scale `mant * grid_den * 2^exp_pow2` with nearest-half rounding in exact u128 arithmetic.
    // Clamp extreme small exponents (< -120) directly to 0 on the grid (far below 1/grid_den).
    if exp_pow2 < -120 {
        return Ok(ExactRat::ZERO);
    }
    if exp_pow2 > 60 {
        return Err(LatentError::NonFiniteValue {
            detail: format!("f32 value {v} magnitude too large for grid ExactRat"),
        });
    }
    let base = u128::from(mant)
        .checked_mul(u128::from(grid_den))
        .ok_or_else(|| LatentError::NonFiniteValue {
            detail: format!("overflow scaling f32 {v} onto grid {grid_den}"),
        })?;

    let scaled_u: u128 = if exp_pow2 >= 0 {
        let sh = u32::try_from(exp_pow2).expect("non-negative exp");
        base.checked_shl(sh)
            .ok_or_else(|| LatentError::NonFiniteValue {
                detail: format!("shift overflow for f32 {v}"),
            })?
    } else {
        let sh = u32::try_from(-exp_pow2).expect("positive shift");
        if sh >= 128 {
            0
        } else {
            let half = 1u128 << (sh - 1);
            match base.checked_add(half) {
                Some(sum) => sum >> sh,
                None => (base >> sh) + 1,
            }
        }
    };

    let scaled_i = i128::try_from(scaled_u).map_err(|_| LatentError::NonFiniteValue {
        detail: format!("scaled f32 {v} exceeds i128"),
    })?;
    let signed = if neg { -scaled_i } else { scaled_i };
    let den_i = i128::from(grid_den);
    ExactRat::new(signed, den_i).map_err(LatentError::from)
}

/// Reject any `NaN` or `Inf` inside a slice.
pub fn check_finite(slice: &[f32], label: &str) -> Result<(), LatentError> {
    for (idx, &v) in slice.iter().enumerate() {
        if !v.is_finite() {
            return Err(LatentError::NonFiniteValue {
                detail: format!("non-finite float at {label}[{idx}]: {v}"),
            });
        }
    }
    Ok(())
}

/// Matrix-vector affine projection `y = x W^T + b` where `w` is row-major `[out_dim, in_dim]`.
pub fn linear(x: &[f32], w: &[f32], b: &[f32]) -> Result<Vec<f32>, LatentError> {
    let out_dim = b.len();
    let in_dim = x.len();
    let expected = out_dim
        .checked_mul(in_dim)
        .ok_or_else(|| LatentError::TensorShape {
            detail: "linear weight size overflow".to_owned(),
        })?;
    if w.len() != expected {
        return Err(LatentError::TensorShape {
            detail: format!(
                "linear weight len {} != out_dim({out_dim}) * in_dim({in_dim})",
                w.len()
            ),
        });
    }
    let mut out = Vec::with_capacity(out_dim);
    for o in 0..out_dim {
        let row = &w[o * in_dim..(o + 1) * in_dim];
        let mut acc = b[o];
        for i in 0..in_dim {
            acc += x[i] * row[i];
        }
        out.push(acc);
    }
    Ok(out)
}

/// Exact `mlx.nn.LayerNorm` parity: `(x - mean) / sqrt(var + eps) * gamma + beta` (`eps = 1e-5`).
pub fn layer_norm(
    x: &[f32],
    gamma: &[f32],
    beta: &[f32],
    eps: f32,
) -> Result<Vec<f32>, LatentError> {
    let n = x.len();
    if n == 0 || gamma.len() != n || beta.len() != n {
        return Err(LatentError::TensorShape {
            detail: format!(
                "layer_norm mismatch: x={}, gamma={}, beta={}",
                x.len(),
                gamma.len(),
                beta.len()
            ),
        });
    }
    let n_f = usize_to_f32(n);
    let mut sum = 0.0f32;
    for &v in x {
        sum += v;
    }
    let mean = sum / n_f;
    let mut var_sum = 0.0f32;
    for &v in x {
        let d = v - mean;
        var_sum += d * d;
    }
    let inv_std = 1.0f32 / (var_sum / n_f + eps).sqrt();
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push((x[i] - mean) * inv_std * gamma[i] + beta[i]);
    }
    Ok(out)
}

/// Exact `mlx.nn.gelu_approx`: `0.5 * x * (1 + tanh(sqrt(2/pi) * (x + 0.044715 * x^3)))`.
pub fn gelu_scalar(x: f32) -> f32 {
    const SQRT_2_OVER_PI: f32 = 0.797_884_6;
    const COEFF: f32 = 0.044_715;
    let inner = SQRT_2_OVER_PI * (x + COEFF * x * x * x);
    0.5 * x * (1.0 + inner.tanh())
}

pub fn gelu(xs: &[f32]) -> Vec<f32> {
    xs.iter().map(|&v| gelu_scalar(v)).collect()
}

pub fn sigmoid_scalar(x: f32) -> f32 {
    if x >= 0.0 {
        1.0 / (1.0 + (-x).exp())
    } else {
        let e = x.exp();
        e / (1.0 + e)
    }
}

pub fn sigmoid(xs: &[f32]) -> Vec<f32> {
    xs.iter().map(|&v| sigmoid_scalar(v)).collect()
}

/// Numerically stable `softplus(x) = ln(1 + exp(x))`.
pub fn softplus_scalar(x: f32) -> f32 {
    if x > 20.0 {
        x
    } else if x < -20.0 {
        x.exp()
    } else {
        (1.0 + x.exp()).ln()
    }
}

pub fn softplus(xs: &[f32]) -> Vec<f32> {
    xs.iter().map(|&v| softplus_scalar(v)).collect()
}

pub fn tanh_vec(xs: &[f32]) -> Vec<f32> {
    xs.iter().map(|&v| v.tanh()).collect()
}

pub fn softmax(logits: &[f32]) -> Result<Vec<f32>, LatentError> {
    if logits.is_empty() {
        return Err(LatentError::TensorShape {
            detail: "softmax requires non-empty logits".to_owned(),
        });
    }
    let mut max_v = logits[0];
    for &v in logits.iter().skip(1) {
        if v > max_v {
            max_v = v;
        }
    }
    let mut exps = Vec::with_capacity(logits.len());
    let mut sum = 0.0f32;
    for &v in logits {
        let e = (v - max_v).exp();
        sum += e;
        exps.push(e);
    }
    if sum <= 0.0 || !sum.is_finite() {
        return Err(LatentError::NonFiniteValue {
            detail: "softmax denominator non-positive or non-finite".to_owned(),
        });
    }
    Ok(exps.into_iter().map(|e| e / sum).collect())
}

/// Multi-head scaled dot-product attention from one query vector `q` (`d_model`) over `K` keys
/// and values (each `d_model`), returning BOTH the attended output (`[d_model]`) AND the
/// head-averaged attention weights (`[K]`, summing to `1.0`), matching `model/architecture.py`
/// bit-for-formula!
pub fn multi_head_attend_with_weights(
    q: &[f32],
    keys: &[Vec<f32>],
    values: &[Vec<f32>],
    num_heads: usize,
) -> Result<(Vec<f32>, Vec<f32>), LatentError> {
    let d_model = q.len();
    if num_heads == 0 || d_model == 0 || !d_model.is_multiple_of(num_heads) {
        return Err(LatentError::TensorShape {
            detail: format!(
                "d_model({d_model}) must be a positive multiple of num_heads({num_heads})"
            ),
        });
    }
    if keys.len() != values.len() || keys.is_empty() {
        return Err(LatentError::TensorShape {
            detail: format!(
                "attention keys ({}) and values ({}) must be equal and non-empty",
                keys.len(),
                values.len()
            ),
        });
    }
    let d_head = d_model / num_heads;
    let scale = 1.0f32 / usize_to_f32(d_head).sqrt();
    let inv_heads = 1.0f32 / usize_to_f32(num_heads);
    let mut out = vec![0.0f32; d_model];
    let mut mean_weights = vec![0.0f32; keys.len()];

    for h in 0..num_heads {
        let start = h * d_head;
        let end = start + d_head;
        let q_h = &q[start..end];

        let mut scores = Vec::with_capacity(keys.len());
        for k in keys {
            if k.len() != d_model {
                return Err(LatentError::TensorShape {
                    detail: format!("attention key len {} != d_model {d_model}", k.len()),
                });
            }
            let k_h = &k[start..end];
            let mut dot = 0.0f32;
            for i in 0..d_head {
                dot += q_h[i] * k_h[i];
            }
            scores.push(dot * scale);
        }
        let weights = softmax(&scores)?;
        for (idx, (&w, v)) in weights.iter().zip(values.iter()).enumerate() {
            mean_weights[idx] += w * inv_heads;
            if v.len() != d_model {
                return Err(LatentError::TensorShape {
                    detail: format!("attention value len {} != d_model {d_model}", v.len()),
                });
            }
            let v_h = &v[start..end];
            for i in 0..d_head {
                out[start + i] += w * v_h[i];
            }
        }
    }
    Ok((out, mean_weights))
}

/// Multi-head scaled dot-product attention from one query vector `q` (`d_model`) over `K` keys
/// and values (each `d_model`), matching `model/architecture.py` bit-for-formula!
pub fn multi_head_attend(
    q: &[f32],
    keys: &[Vec<f32>],
    values: &[Vec<f32>],
    num_heads: usize,
) -> Result<Vec<f32>, LatentError> {
    let (out, _) = multi_head_attend_with_weights(q, keys, values, num_heads)?;
    Ok(out)
}

pub fn l2_distance(a: &[f32], b: &[f32]) -> Result<f32, LatentError> {
    if a.len() != b.len() {
        return Err(LatentError::TensorShape {
            detail: format!("l2_distance len mismatch: {} != {}", a.len(), b.len()),
        });
    }
    let mut sum_sq = 0.0f32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let d = x - y;
        sum_sq += d * d;
    }
    Ok(sum_sq.sqrt())
}
