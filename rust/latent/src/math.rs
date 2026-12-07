//! Pure `#![forbid(unsafe_code)]`, zero-`as` IEEE-754 `f32` neural primitives with exact
//! formula-for-formula parity against `model/architecture.py` (`mlx.core` / `mlx.nn`).
//!
//! Holds the **ONE named arbitrary-precision float boundary** in the entire workspace:
//! - [`exact_q_to_f32`] / [`exact_q_to_f64`]: converts arbitrary-precision `exact::num::Q`
//!   (including multi-limb `Mag::Wide` rationals!) using top-limb MSB extraction so even
//!   `(2^512 + 1) / 2^512` converts cleanly with full precision and ZERO overflow!
//! - [`f32_to_exact_q`]: exact dyadic `f32::to_bits` conversion back into arbitrary-precision
//!   `exact::num::Q` on a rational grid `1 / grid_den` with ZERO `as` casts and ZERO `i128` cliff!

use exact::num::{Int, Mag, PosMag, Sign, Q};

use crate::LatentError;

/// Convert a `u64` to `f64` via exact 16-bit limbs (zero `as` casts).
pub fn u64_to_f64(mut v: u64) -> f64 {
    if v == 0 {
        return 0.0;
    }
    let mut limbs = [0u16; 4];
    let mut count = 0usize;
    while v > 0 {
        let low = u16::try_from(v & 0xFFFF).expect("masked 16-bit limb fits u16");
        limbs[count] = low;
        count += 1;
        v >>= 16;
    }
    let mut acc = 0.0f64;
    let mut idx = count;
    while idx > 0 {
        idx -= 1;
        acc = acc * 65536.0 + f64::from(limbs[idx]);
    }
    acc
}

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

/// Exact IEEE-754 round-to-nearest-even narrowing `f64 -> f32` via bit manipulation (ZERO `as`
/// casts!), returning `Err(NonFiniteValue)` iff `v` is non-finite or overflows `f32::MAX`.
pub fn f64_to_f32_checked(v: f64) -> Result<f32, LatentError> {
    if !v.is_finite() {
        return Err(LatentError::NonFiniteValue {
            detail: format!("non-finite f64 ({v}) cannot convert to f32"),
        });
    }
    if v == 0.0 {
        return Ok(if v.is_sign_negative() { -0.0 } else { 0.0 });
    }
    let bits = v.to_bits();
    let sign_bit = u32::try_from((bits >> 63) & 1).expect("1-bit sign fits u32") << 31;
    let exp_raw = i32::try_from((bits >> 52) & 0x7FF).expect("11-bit exp fits i32");
    let frac52 = bits & 0x000F_FFFF_FFFF_FFFF;
    if exp_raw == 0 {
        // Subnormal f64 has magnitude < 2^-1022, which underflows cleanly to signed 0.0 in f32.
        return Ok(f32::from_bits(sign_bit));
    }
    let exp_unbiased = exp_raw - 1023;
    let mant53 = frac52 | 0x0010_0000_0000_0000;

    if exp_unbiased > 127 {
        return Err(LatentError::NonFiniteValue {
            detail: format!("f64 magnitude {v} exceeds f32::MAX"),
        });
    }
    if exp_unbiased >= -126 {
        // Normal f32: keep top 24 bits of mant53 (`>> 29`), round-to-nearest-even on low 29 bits.
        let top24 = mant53 >> 29;
        let rem = mant53 & ((1u64 << 29) - 1);
        let half = 1u64 << 28;
        let round_up = rem > half || (rem == half && (top24 & 1) != 0);
        let mut mant24 = top24 + u64::from(round_up);
        let mut exp_f32 = exp_unbiased + 127;
        if mant24 >= (1u64 << 24) {
            mant24 >>= 1;
            exp_f32 += 1;
            if exp_f32 >= 255 {
                return Err(LatentError::NonFiniteValue {
                    detail: format!("f64 magnitude {v} rounded past f32::MAX"),
                });
            }
        }
        let exp_u32 = u32::try_from(exp_f32).expect("normal f32 exp in 1..254");
        let frac_u32 = u32::try_from(mant24 & 0x007F_FFFF).expect("23-bit frac fits u32");
        Ok(f32::from_bits(sign_bit | (exp_u32 << 23) | frac_u32))
    } else if exp_unbiased >= -150 {
        // Subnormal f32: shift right by `29 + (-126 - exp_unbiased)` in `30..=53`.
        let shift = u32::try_from(29 + (-126 - exp_unbiased)).expect("shift in 30..=53");
        let top = mant53 >> shift;
        let mask = (1u64 << shift) - 1;
        let rem = mant53 & mask;
        let half = 1u64 << (shift - 1);
        let round_up = rem > half || (rem == half && (top & 1) != 0);
        let mant_sub = top + u64::from(round_up);
        let mant_u32 = u32::try_from(mant_sub).expect("subnormal mantissa fits u32");
        Ok(f32::from_bits(sign_bit | mant_u32))
    } else {
        Ok(f32::from_bits(sign_bit))
    }
}

/// Extract normalized `(mantissa in [1.0, 2.0), binary_exponent)` directly from an arbitrary-precision
/// `exact::num::Mag` using its top 2 limbs — works cleanly even on 1024-bit `Mag::Wide`!
fn mag_mantissa_and_exp(m: &Mag) -> Result<(f64, i64), LatentError> {
    let n = m.limb_len();
    if n == 0 {
        return Ok((0.0, 0));
    }
    let hi = m.limb_at(n - 1);
    let lz = hi.leading_zeros();
    let n_minus_1 = i64::try_from(n - 1).map_err(|_| LatentError::NonFiniteValue {
        detail: "Mag limb count overflows i64".to_owned(),
    })?;
    let bit_len = n_minus_1
        .checked_mul(64)
        .and_then(|v| v.checked_add(i64::from(64 - lz)))
        .ok_or_else(|| LatentError::NonFiniteValue {
            detail: "Mag bit length overflows i64".to_owned(),
        })?;
    let top_shifted = hi << lz;
    let next_bits = if n >= 2 && lz > 0 {
        m.limb_at(n - 2) >> (64 - lz)
    } else {
        0
    };
    let sig_u64 = top_shifted | next_bits;
    const TWO_POW_63: f64 = 9_223_372_036_854_775_808.0;
    let mant = u64_to_f64(sig_u64) / TWO_POW_63;
    Ok((mant, bit_len - 1))
}

/// Exact power-of-two `2^exp` multiplier in `f64` for `exp in [-1022, 1023]` (zero `as` casts).
fn f64_pow2(exp: i32) -> f64 {
    let biased = u64::try_from(exp + 1023).expect("biased exponent in 1..=2046");
    f64::from_bits(biased << 52)
}

/// **THE single named arbitrary-precision rational-to-float boundary (`exact::num::Q -> f64`):**
/// preserves full 53-bit relative precision even on huge multi-limb `Mag::Wide` numerators and
/// denominators whose ratio is ordinary (e.g. `(2^512 + 1) / 2^512 -> 1.0`).
pub fn exact_q_to_f64(q: &Q) -> Result<f64, LatentError> {
    match q {
        Q::Zero => Ok(0.0),
        Q::Of { sign, size } => {
            let (nm, ne) = mag_mantissa_and_exp(size.numer().as_mag())?;
            let (dm, de) = mag_mantissa_and_exp(size.denom().as_mag())?;
            let mut ratio = nm / dm;
            let mut exp = ne
                .checked_sub(de)
                .ok_or_else(|| LatentError::NonFiniteValue {
                    detail: "exact::num::Q binary exponent difference overflow".to_owned(),
                })?;
            if ratio >= 2.0 {
                ratio *= 0.5;
                exp += 1;
            } else if ratio < 1.0 {
                ratio *= 2.0;
                exp -= 1;
            }
            if exp > 1023 {
                return Err(LatentError::NonFiniteValue {
                    detail: format!("exact::num::Q exponent 2^{exp} exceeds f64::MAX"),
                });
            }
            let mag_val = if exp >= -1022 {
                let e32 = i32::try_from(exp).expect("exp fits i32");
                ratio * f64_pow2(e32)
            } else if exp >= -1075 {
                let e32 = i32::try_from(exp + 512).expect("shifted exp fits i32");
                (ratio * f64_pow2(e32)) * f64_pow2(-512)
            } else {
                0.0
            };
            if !mag_val.is_finite() {
                return Err(LatentError::NonFiniteValue {
                    detail: "exact::num::Q converted to non-finite f64".to_owned(),
                });
            }
            Ok(match sign {
                Sign::Pos => mag_val,
                Sign::Neg => -mag_val,
            })
        }
    }
}

/// **THE single named neural ingress float boundary (`exact::num::Q -> f32`):**
/// uses arbitrary-precision `Mag::limb_len`/`Mag::limb_at` exponent cancellation and exact
/// IEEE-754 narrowing (ZERO `as` casts, ZERO `i128` overflow cliff!).
pub fn exact_q_to_f32(q: &Q) -> Result<f32, LatentError> {
    let v64 = exact_q_to_f64(q)?;
    f64_to_f32_checked(v64)
}

/// Convert an arbitrary-precision `exact::num::Mag` into finite `f32`.
pub fn exact_mag_to_f32(m: &Mag) -> Result<f32, LatentError> {
    exact_q_to_f32(&Int::of(Sign::Pos, m.clone()).to_q())
}

/// Convert an arbitrary-precision `exact::num::Int` into finite `f32`.
pub fn exact_int_to_f32(x: &Int) -> Result<f32, LatentError> {
    exact_q_to_f32(&x.to_q())
}

/// Compute `2^sh` as arbitrary-precision `exact::num::Mag` (via exact 64-bit limbs, zero overflow!).
fn mag_pow2(sh: u32) -> Mag {
    let limb_idx = usize::try_from(sh / 64).expect("limb index fits usize");
    let bit_idx = sh % 64;
    let mut words = vec![0u64; limb_idx + 1];
    words[limb_idx] = 1u64 << bit_idx;
    Mag::from_limbs(words)
}

/// Exact dyadic conversion of any finite `f32` into arbitrary-precision `exact::num::Q` rounded
/// to nearest grid point `1 / grid_den` via IEEE-754 `f32::to_bits()` (ZERO `as` casts, ZERO
/// `i128` magnitude ceiling!).
pub fn f32_to_exact_q(v: f32, grid_den: u64) -> Result<Q, LatentError> {
    if !v.is_finite() {
        return Err(LatentError::NonFiniteValue {
            detail: format!("cannot convert non-finite f32 ({v}) to exact::num::Q"),
        });
    }
    let Some(pos_grid) = PosMag::from_u64(grid_den) else {
        return Err(LatentError::QueryError {
            detail: "grid_den cannot be zero".to_owned(),
        });
    };
    if v == 0.0 {
        return Ok(Q::zero());
    }
    let bits = v.to_bits();
    let sign = if (bits >> 31) != 0 {
        Sign::Neg
    } else {
        Sign::Pos
    };
    let exp_bits = (bits >> 23) & 0xFF;
    let frac_bits = bits & 0x007F_FFFF;

    // Exact value = sign * mant * 2^exp_pow2.
    let (mant, exp_pow2): (u64, i32) = if exp_bits == 0 {
        (u64::from(frac_bits), -149)
    } else {
        let exp_i = i32::try_from(exp_bits).expect("8-bit exp fits i32");
        (u64::from(frac_bits | 0x0080_0000), exp_i - 150)
    };

    let base = Mag::from_u128(u128::from(mant) * u128::from(grid_den));
    let rounded_num = if exp_pow2 >= 0 {
        let sh = u32::try_from(exp_pow2).expect("non-negative exp");
        base.mul(&mag_pow2(sh))
    } else {
        let sh = u32::try_from(-exp_pow2).expect("positive shift");
        let denom_pow = PosMag::from_mag(mag_pow2(sh)).expect("2^sh > 0");
        let half = mag_pow2(sh - 1);
        let dr = base.add(&half).div_rem(&denom_pow);
        dr.quot
    };
    Ok(Q::from_ratio(sign, rounded_num, pos_grid))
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

/// Matrix-vector gauge-free linear projection `y = x W^T` (zero additive bias, used on softmax
/// attention key projections where additive bias `q · (k + b) = q · k + q · b` is pure gauge!).
pub fn linear_no_bias(x: &[f32], w: &[f32], out_dim: usize) -> Result<Vec<f32>, LatentError> {
    let in_dim = x.len();
    let expected = out_dim
        .checked_mul(in_dim)
        .ok_or_else(|| LatentError::TensorShape {
            detail: "linear_no_bias weight size overflow".to_owned(),
        })?;
    if w.len() != expected {
        return Err(LatentError::TensorShape {
            detail: format!(
                "linear_no_bias weight len {} != out_dim({out_dim}) * in_dim({in_dim})",
                w.len()
            ),
        });
    }
    let mut out = Vec::with_capacity(out_dim);
    for o in 0..out_dim {
        let row = &w[o * in_dim..(o + 1) * in_dim];
        let mut acc = 0.0f32;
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
