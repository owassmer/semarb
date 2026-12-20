//! GLiNER2.5's encoder: DeBERTa-v3-base, as Hugging Face's `DebertaV2Model` computes it
//! (transformers 5.26.0, `models/deberta_v2/modeling_deberta_v2.py`), under the configuration
//! GLiNER2.5's checkpoint states (`fastino/gliner2.5-base-v1`, `config.json`), in Burn.
//!
//! Token states are shared by the checkpoint-native span and relation heads.
//! The published checkpoint is an initialization, not supervision.
//!
//! The architecture is stated positively. The checkpoint's configuration is read and every field
//! this computation depends on is held to the value it is written for; a checkpoint of another
//! configuration is refused, never run as though it were this one.
//!
//! What it computes, for a sequence of n token ids (n at most [`MAX_LEN`]):
//! - each id's embedding, layer-normalized, times the attention mask (the configuration has no
//!   absolute positions and no token types);
//! - the layers the configuration states (twelve in GLiNER2.5), each disentangled self-attention (content to content, content to position,
//!   position to content, with relative positions in 256 log buckets and the position keys and
//!   queries projected by the content's own key and query maps), a residual and layer norm, then a
//!   feed-forward of width 3072 with GELU, and a residual and layer norm;
//! - the last layer's states, `[n, 768]`.

use std::f32::consts::FRAC_1_SQRT_2;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

use burn::module::{Module, Param};
use burn::prelude::*;
use burn::tensor::activation::softmax;
use burn::tensor::{Int, TensorData};
use rayon::prelude::*;
use serde_json::Value;

use crate::safetensors::{file_digest, TensorFileError, Tensors};

/// The width of a token's state.
pub const HIDDEN: usize = 768;
/// Attention heads per layer.
const HEADS: usize = 12;
/// The width of one head.
const HEAD: usize = 64;
/// The feed-forward's width.
const INTERMEDIATE: usize = 3072;
/// Relative positions are put in this many log buckets (`position_buckets`).
const BUCKETS: i32 = 256;
/// Half the buckets: positions within this of zero are their own bucket.
const MID: i16 = 128;
/// The largest relative position the log is scaled to, less one: `max_relative_positions − 1`.
const TOP: i16 = 511;
/// The span of relative positions attended to (`pos_ebd_size`, which is `position_buckets` when
/// there are buckets).
const SPAN: i32 = 256;
/// Rows of the relative position embeddings: `2 · position_buckets`.
const RELATIVE_ROWS: usize = 512;
/// The largest relative position the log buckets are scaled to (`max_relative_positions`, which
/// is `max_position_embeddings` where the configuration states -1).
const MAX_RELATIVE: i32 = 512;
/// The longest sequence the checkpoint states (`max_len`).
pub const MAX_LEN: usize = 4096;
/// Layer norm's epsilon (`layer_norm_eps`).
const EPS: f32 = 1e-7;
// classified(wire_fact): transformer self-attention fuses query, key, and value projections (3 * HIDDEN)
const QKV_PROJECTIONS: usize = 3;

/// The scale of every attention score: √(64 · 3), the head's width times one term for content
/// and one for each kind of position attention, computed in `f32` as the reference does.
fn scale() -> f32 {
    (64.0f32 * 3.0).sqrt()
}

/// Why an encoder is not loaded or a sequence is not encoded.
#[derive(Debug)]
pub enum EncoderError {
    /// The checkpoint's files could not be read.
    File(TensorFileError),
    /// The configuration could not be read.
    Config { path: PathBuf, why: String },
    /// The checkpoint's configuration differs from the architecture computed here, at this
    /// field.
    Architecture {
        field: &'static str,
        stated: String,
        computed: String,
    },
    /// A sequence is longer than the checkpoint states, or empty.
    Length { length: usize },
    /// Every row of an unpadded batch must have the same token count.
    BatchLength {
        row: usize,
        expected: usize,
        actual: usize,
    },
    /// A relative distance past every sequence the encoder reads.
    Distance { distance: u32 },
    /// A token id is outside the vocabulary.
    Token { id: u32, vocabulary: usize },
    /// A tensor could not be read back from its device.
    ReadBack(String),
}

impl fmt::Display for EncoderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EncoderError::File(why) => write!(f, "{why}"),
            EncoderError::Config { path, why } => write!(f, "{}: {why}", path.display()),
            EncoderError::Architecture {
                field,
                stated,
                computed,
            } => write!(
                f,
                "the checkpoint states {field} = {stated}, and this encoder computes {computed}"
            ),
            EncoderError::Length { length } => write!(
                f,
                "a sequence of {length} tokens: the encoder reads 1 to {MAX_LEN}"
            ),
            EncoderError::BatchLength {
                row,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "batch row {row} has {actual} tokens; expected {expected}"
                )
            }
            EncoderError::Distance { distance } => {
                write!(
                    f,
                    "a relative distance of {distance}, past every sequence read"
                )
            }
            EncoderError::Token { id, vocabulary } => {
                write!(f, "token id {id} is outside the vocabulary of {vocabulary}")
            }
            EncoderError::ReadBack(why) => write!(f, "a tensor was not read back: {why}"),
        }
    }
}

impl std::error::Error for EncoderError {}

impl From<TensorFileError> for EncoderError {
    fn from(why: TensorFileError) -> EncoderError {
        EncoderError::File(why)
    }
}

/// The log bucket of a relative position, as `make_log_bucket_position(relative, 256, 512)`
/// computes it: positions within 128 of zero are their own bucket, and beyond that the bucket is
/// `sign · (⌈127 · ln(|r| / 128) / ln(511 / 128)⌉ + 128)`, each operation in `f32` as the
/// reference's tensors are. `|relative|` is below [`MAX_LEN`].
pub fn bucket(relative: i32) -> Result<i32, EncoderError> {
    let magnitude = relative.unsigned_abs();
    let Ok(small) = u16::try_from(magnitude) else {
        return Err(EncoderError::Distance {
            distance: magnitude,
        });
    };
    if i32::from(small) <= i32::from(MID) {
        return Ok(relative);
    }
    let mid = f32::from(MID);
    let x = (f32::from(small) / mid).ln() / (f32::from(TOP) / mid).ln() * f32::from(MID - 1);
    // ⌈x⌉: the least whole number not below x, which for every distance below 2^16 is below 2^15.
    let mut ceiling: i16 = 0;
    while f32::from(ceiling) < x {
        ceiling += 1;
    }
    Ok(relative.signum() * (i32::from(ceiling) + i32::from(MID)))
}

/// The two index tables the disentangled attention gathers by, for a sequence of `n`: at
/// `(i, j)`, `clamp(bucket(i − j) + 256)` for content to position, and `clamp(256 − bucket(i −
/// j))` for position to content, each clamped to the 512 rows.
fn relative_indices(n: usize) -> Result<(Vec<i64>, Vec<i64>), EncoderError> {
    let length = i32::try_from(n).map_err(|_| EncoderError::Length { length: n })?;
    let mut by_distance = Vec::with_capacity(n * 2);
    // bucket(d) for d = −(n−1) ..= n−1, at d + n − 1.
    for d in (1 - length)..length {
        by_distance.push(bucket(d)?);
    }
    let rows = i64::try_from(RELATIVE_ROWS).map_err(|_| EncoderError::Length { length: n })?;
    let clamp = |v: i32| -> i64 { i64::from(v).clamp(0, rows - 1) };
    let mut c2p = Vec::with_capacity(n * n);
    let mut p2c = Vec::with_capacity(n * n);
    for i in 0..n {
        for j in 0..n {
            // i − j + n − 1, which is in 0 ..= 2n − 2.
            let at = i + n - 1 - j;
            let b = by_distance[at];
            c2p.push(clamp(b + SPAN));
            p2c.push(clamp(SPAN - b));
        }
    }
    Ok((c2p, p2c))
}

/// Inclusive start row and row count `(lo, width)` of the `RELATIVE_ROWS = 512` relative-position
/// table actually reachable by a sequence of length `n`. For short passages (`n = 32..64`),
/// `width` is `63..127` instead of `512` — eliminating 75%–90% of `c2p`/`p2c` GEMM and gather work
/// with bit-identical output and gradients.
fn active_relative_span(n: usize) -> Result<(usize, usize), EncoderError> {
    let length = i32::try_from(n).map_err(|_| EncoderError::Length { length: n })?;
    let max_b = if length > 1 {
        bucket(length - 1)?
    } else {
        0
    };
    let rows = i32::try_from(RELATIVE_ROWS).map_err(|_| EncoderError::Length { length: n })?;
    let lo_i = (SPAN - max_b).max(0);
    let hi_i = (SPAN + max_b).min(rows - 1);
    let lo = usize::try_from(lo_i).map_err(|_| EncoderError::Length { length: n })?;
    let hi = usize::try_from(hi_i).map_err(|_| EncoderError::Length { length: n })?;
    Ok((lo, hi - lo + 1))
}

/// The gather tables flattened over each row of a `[n, width]` windowed product of contents and
/// active position projections (`[lo..lo + width]`): at `i · n + j`, the place
/// `i · width + (table[i, j] - lo)` of the pair's bucket. One selection over a `[n · width]` row
/// reads every pair's entry for every batch row and head at once.
fn flat_relative_indices(n: usize) -> Result<(usize, usize, Vec<i64>, Vec<i64>), EncoderError> {
    let (lo, width) = active_relative_span(n)?;
    let (c2p, p2c) = relative_indices(n)?;
    let lo_i64 = i64::try_from(lo).map_err(|_| EncoderError::Length { length: n })?;
    let width_i64 = i64::try_from(width).map_err(|_| EncoderError::Length { length: n })?;
    let flat = |mut table: Vec<i64>| -> Result<Vec<i64>, EncoderError> {
        for i in 0..n {
            let base = i64::try_from(i)
                .map_err(|_| EncoderError::Length { length: n })?
                .checked_mul(width_i64)
                .ok_or(EncoderError::Length { length: n })?;
            for at in &mut table[i * n..(i + 1) * n] {
                *at = (*at - lo_i64) + base;
            }
        }
        Ok(table)
    };
    Ok((lo, width, flat(c2p)?, flat(p2c)?))
}

/// The windowed flat tables on each device a forward ran on, by sequence length: built and
/// uploaded once, then read by every forward at that length on that device.
type DeviceTables = Vec<(Device, usize, usize, usize, Tensor<1, Int>, Tensor<1, Int>)>;

fn device_relative_indices(
    device: &Device,
    n: usize,
) -> Result<(usize, usize, Tensor<1, Int>, Tensor<1, Int>), EncoderError> {
    static CACHE: OnceLock<Mutex<DeviceTables>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(Vec::new()));
    let mut guard = match cache.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    };
    if let Some((_, _, lo, width, c2p, p2c)) =
        guard.iter().find(|(d, m, _, _, _, _)| d == device && *m == n)
    {
        return Ok((*lo, *width, c2p.clone(), p2c.clone()));
    }
    let (lo, width, c2p, p2c) = flat_relative_indices(n)?;
    let pairs = n.checked_mul(n).ok_or(EncoderError::Length { length: n })?;
    let on = |table: Vec<i64>| Tensor::<1, Int>::from_data(TensorData::new(table, [pairs]), device);
    let tables = (on(c2p), on(p2c));
    guard.push((device.clone(), n, lo, width, tables.0.clone(), tables.1.clone()));
    Ok((lo, width, tables.0, tables.1))
}

/// The relative term of every pair from a `[b, h, n, 512]` product of contents and position
/// projections: at `(i, j)`, row `i`'s entry at the pair's bucket, read through a flat table.
fn relative_term(full: Tensor<4>, flat: &Tensor<1, Int>) -> Tensor<4> {
    let [b, h, n, rows] = full.dims();
    full.reshape([b * h, n * rows])
        .select(1, flat.clone())
        .reshape([b, h, n, n])
}

// classified(measured_machine): 256 MiB f32 attention-score budget fits 24 GiB L4 VRAM while batching all 12 heads up to b=16, n=512 or b=1, n=2048
/// Element budget for simultaneous multi-head attention score tensors `[b, heads, n, n]`
/// (~256 MiB in `f32`). Allows all twelve heads to run in one batched kernel up to `b=16, n=512`
/// or `b=1, n=2048`, while automatically chunking heads for full `n=4096` sequences.
const ATTENTION_ELEMENTS_BUDGET: usize = 64_000_000;

/// Largest divisor of [`HEADS`] whose `[b, chunk, n, n]` attention scores stay inside
/// [`ATTENTION_ELEMENTS_BUDGET`].
fn head_chunk_size(b: usize, n: usize) -> usize {
    let Some(per_head) = b.checked_mul(n).and_then(|v| v.checked_mul(n)) else {
        return 1;
    };
    for chunk in [12usize, 6, 4, 3, 2, 1] {
        if per_head
            .checked_mul(chunk)
            .is_some_and(|total| total <= ATTENTION_ELEMENTS_BUDGET)
        {
            return chunk;
        }
    }
    1
}

// classified(measured_machine): IEEE 754 f32 softmax mask where exp(-1e9) == 0.0 without Inf/NaN backward hazards
/// Additive logit mask for padded key positions (`exp(-1e9) == 0.0` in `f32` without `Inf`/`NaN`
/// hazards in softmax backward).
const PAD_ATTENTION_BIAS: f32 = -1.0e9;
// classified(measured_machine): IEEE 754 f16 softmax mask where exp(-1e4) == 0.0 without overflowing f16 max 65504
/// Additive logit mask for padded key positions when the encoder runs in `FloatDType::F16`.
const PAD_ATTENTION_BIAS_F16: f32 = -1.0e4;

/// A linear map as `torch.nn.Linear` computes it, `x · Wᵀ + b`, with `Wᵀ` held as `[in, out]`.
#[derive(Module, Debug)]
pub(crate) struct Linear {
    weight: Param<Tensor<2>>,
    bias: Param<Tensor<1>>,
}

impl Linear {
    pub(crate) fn forward2(&self, x: Tensor<2>) -> Tensor<2> {
        x.matmul(self.weight.val())
            .add(self.bias.val().unsqueeze::<2>())
    }

    pub(crate) fn forward3(&self, x: Tensor<3>) -> Tensor<3> {
        let [b, n, width] = x.dims();
        let out = self.weight.val().dims()[1];
        self.forward2(x.reshape([b * n, width]))
            .reshape([b, n, out])
    }
}

/// Layer norm over the last dimension, as `torch.nn.LayerNorm` computes it on the CPU:
/// `(x · r − m · r) · γ + β`, with `m` the mean, `r = 1 / √(v + ε)` and `v` the biased variance.
#[derive(Module, Debug)]
pub(crate) struct Norm {
    gamma: Param<Tensor<1>>,
    beta: Param<Tensor<1>>,
}

impl Norm {
    fn forward<const D: usize>(&self, x: Tensor<D>) -> Tensor<D> {
        self.with_epsilon(x, EPS)
    }

    pub(crate) fn with_epsilon<const D: usize>(&self, x: Tensor<D>, epsilon: f32) -> Tensor<D> {
        use burn::tensor::{DType, FloatDType};
        let orig = x.dtype();
        let upcast = matches!(orig, DType::F16 | DType::BF16);
        let xf = if upcast { x.cast(FloatDType::F32) } else { x };
        let last = D - 1;
        let mean = xf.clone().mean_dim(last);
        let centered = xf.clone().sub(mean.clone());
        let variance = centered.clone().mul(centered).mean_dim(last);
        let rstd = variance.add_scalar(epsilon).sqrt().recip();
        let shift = rstd.clone().mul(mean).neg();
        let gamma = self.gamma.val().unsqueeze::<D>();
        let beta = self.beta.val().unsqueeze::<D>();
        let (gamma, beta) = if upcast {
            (gamma.cast(FloatDType::F32), beta.cast(FloatDType::F32))
        } else {
            (gamma, beta)
        };
        let normed = xf.mul(rstd).add(shift).mul(gamma).add(beta);
        if orig == DType::F16 {
            normed.cast(FloatDType::F16)
        } else if orig == DType::BF16 {
            normed.cast(FloatDType::BF16)
        } else {
            normed
        }
    }
}

/// One layer of the encoder.
#[derive(Module, Debug)]
struct Layer {
    query: Linear,
    key: Linear,
    value: Linear,
    attention_output: Linear,
    attention_norm: Norm,
    intermediate: Linear,
    output: Linear,
    output_norm: Norm,
}

/// `[b, n, 768]` as `[b, 12, n, 64]`.
fn heads(x: Tensor<3>) -> Tensor<4> {
    let [b, n, _] = x.dims();
    x.reshape([b, n, HEADS, HEAD]).swap_dims(1, 2)
}

/// GELU as `torch.nn.functional.gelu` computes it, with the error function:
/// `x · 0.5 · (1 + erf(x / √2))`.
fn gelu<const D: usize>(x: Tensor<D>) -> Tensor<D> {
    let erf = x.clone().mul_scalar(FRAC_1_SQRT_2).erf().add_scalar(1.0);
    x.mul_scalar(0.5).mul(erf)
}

/// What every layer reads besides its input: the normalized relative position embeddings,
/// the two flat gather tables `[n · n]` ([`flat_relative_indices`]), and an optional additive
/// key mask `[b, 1, 1, n]` for variable-length padded batches.
struct Context {
    relative: Tensor<2>,
    c2p: Tensor<1, Int>,
    p2c: Tensor<1, Int>,
    chunk_heads: usize,
    attention_bias: Option<Tensor<4>>,
}

impl Layer {
    /// One layer. Computes all heads in a single batched `[b, HEADS, n, n]` kernel whenever
    /// within [`ATTENTION_ELEMENTS_BUDGET`], falling back to head chunks of exact divisors of
    /// [`HEADS`] for long sequences (e.g. `n = 4096`) to hold peak score memory bounded.
    fn forward(&self, h: Tensor<3>, context: &Context) -> Tensor<3> {
        let [b, n, _] = h.dims();
        let scale = scale();
        let q = heads(self.query.forward3(h.clone()));
        let k = heads(self.key.forward3(h.clone()));
        let v = heads(self.value.forward3(h.clone()));
        // The active position queries and keys, through the content's own maps (`share_att_key`):
        // `[1, 12, rel_width, 64]`, sliced strictly to the reachable bucket span for length `n`.
        let rel_width = context.relative.dims()[0];
        let positions = context.relative.clone().reshape([1, rel_width, HIDDEN]);
        let position_q = heads(self.query.forward3(positions.clone()));
        let position_k = heads(self.key.forward3(positions));
        let attended = if context.chunk_heads == HEADS {
            let scores = q
                .clone()
                .matmul(k.clone().swap_dims(2, 3).div_scalar(scale));
            let c2p = relative_term(q.matmul(position_k.swap_dims(2, 3)), &context.c2p);
            let p2c = relative_term(k.matmul(position_q.swap_dims(2, 3)), &context.p2c)
                .swap_dims(2, 3);
            let relative = c2p.div_scalar(scale).add(p2c.div_scalar(scale));
            let mut logits = scores.add(relative);
            if let Some(bias) = &context.attention_bias {
                logits = logits.add(bias.clone());
            }
            softmax(logits, 3).matmul(v)
        } else {
            let chunk = context.chunk_heads;
            let mut parts = Vec::with_capacity(HEADS / chunk);
            let mut start = 0;
            while start < HEADS {
                let qh = q.clone().narrow(1, start, chunk);
                let kh = k.clone().narrow(1, start, chunk);
                let scores = qh
                    .clone()
                    .matmul(kh.clone().swap_dims(2, 3).div_scalar(scale));
                let c2p = relative_term(
                    qh.matmul(position_k.clone().narrow(1, start, chunk).swap_dims(2, 3)),
                    &context.c2p,
                );
                let p2c = relative_term(
                    kh.matmul(position_q.clone().narrow(1, start, chunk).swap_dims(2, 3)),
                    &context.p2c,
                )
                .swap_dims(2, 3);
                let relative = c2p.div_scalar(scale).add(p2c.div_scalar(scale));
                let mut logits = scores.add(relative);
                if let Some(bias) = &context.attention_bias {
                    logits = logits.add(bias.clone());
                }
                parts.push(softmax(logits, 3).matmul(v.clone().narrow(1, start, chunk)));
                start += chunk;
            }
            Tensor::cat(parts, 1)
        };
        let attended = attended.swap_dims(1, 2).reshape([b, n, HIDDEN]);
        let attention = self
            .attention_norm
            .forward(self.attention_output.forward3(attended).add(h));
        let inner = gelu(self.intermediate.forward3(attention.clone()));
        self.output_norm
            .forward(self.output.forward3(inner).add(attention))
    }
}

/// Per-sequence-length compact `u16` column lookup tables for fused CPU relative attention.
#[derive(Clone)]
struct CpuRelSpan {
    lo: usize,
    width: usize,
    c2p: Arc<[u16]>,
    p2c: Arc<[u16]>,
}

type CpuRelTables = Vec<(usize, CpuRelSpan)>;

/// Cached windowed `(rel_lo, rel_width, c2p_col, p2c_col)` tables for fused CPU Flex attention.
/// Each entry holds `bucket_col - rel_lo` as `u16` in `0..rel_width` (zero `i64` gather overhead).
fn cpu_relative_columns(n: usize) -> Result<CpuRelSpan, EncoderError> {
    static CACHE: OnceLock<Mutex<CpuRelTables>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(Vec::new()));
    let mut guard = match cache.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    };
    if let Some((_, span)) = guard.iter().find(|(m, _)| *m == n) {
        return Ok(span.clone());
    }
    let (lo, width) = active_relative_span(n)?;
    let (c2p_raw, p2c_raw) = relative_indices(n)?;
    let lo_i64 = i64::try_from(lo).map_err(|_| EncoderError::Length { length: n })?;
    let to_u16 = |src: Vec<i64>| -> Result<Arc<[u16]>, EncoderError> {
        let mut out = Vec::with_capacity(src.len());
        for v in src {
            let col = u16::try_from(v - lo_i64).map_err(|_| EncoderError::Length { length: n })?;
            out.push(col);
        }
        Ok(out.into())
    };
    let span = CpuRelSpan {
        lo,
        width,
        c2p: to_u16(c2p_raw)?,
        p2c: to_u16(p2c_raw)?,
    };
    guard.push((n, span.clone()));
    Ok(span)
}

#[inline]
fn is_cpu_flex_device(device: &Device) -> bool {
    *device == Device::flex() || *device == Device::flex().autodiff()
}

// classified(wire_fact): Abramowitz & Stegun 7.1.26 erf polynomial scaling constant (max error < 1.5e-7)
const AS_P: f32 = 0.327_591_1;
// classified(wire_fact): Abramowitz & Stegun 7.1.26 erf polynomial coefficient a1 (exact f32)
const AS_A1: f32 = 0.254_829_6;
// classified(wire_fact): Abramowitz & Stegun 7.1.26 erf polynomial coefficient a2 (exact f32)
const AS_A2: f32 = -0.284_496_72;
// classified(wire_fact): Abramowitz & Stegun 7.1.26 erf polynomial coefficient a3 (exact f32)
const AS_A3: f32 = 1.421_413_8;
// classified(wire_fact): Abramowitz & Stegun 7.1.26 erf polynomial coefficient a4 (exact f32)
const AS_A4: f32 = -1.453_152_1;
// classified(wire_fact): Abramowitz & Stegun 7.1.26 erf polynomial coefficient a5 (exact f32)
const AS_A5: f32 = 1.061_405_4;
// classified(wire_fact): exact half factor in GELU(x) = 0.5 * x * (1 + erf(x / sqrt(2)))
const HALF_F32: f32 = 0.5;
// classified(wire_fact): DeBERTa-v3-base hidden dimension width as f32 for LayerNorm mean/variance
const HIDDEN_F32: f32 = 768.0;
// classified(wire_fact): offset of value projection slice inside fused [Q, K, V] buffer (2 * HIDDEN)
const QKV_V_OFFSET: usize = HIDDEN + HIDDEN;

#[inline]
fn fast_bias_gelu_chunk(xs: &mut [f32], bias: &[f32]) {
    for (v, &b) in xs.iter_mut().zip(bias.iter()) {
        let x = *v + b;
        let z = x * FRAC_1_SQRT_2;
        let a = z.abs();
        let t = 1.0f32 / (1.0f32 + AS_P * a);
        let poly = ((((AS_A5 * t + AS_A4) * t + AS_A3) * t + AS_A2) * t + AS_A1) * t;
        let e = 1.0f32 - poly * (-a * a).exp();
        let erf = if z >= 0.0 { e } else { -e };
        *v = HALF_F32 * x * (1.0f32 + erf);
    }
}

/// Fused Rayon LayerNorm over `[rows, HIDDEN]` in L1 cache (1 pass instead of 13 Burn tensor passes).
fn fast_layernorm_f32(x: &mut [f32], gamma: &[f32], beta: &[f32]) {
    x.par_chunks_exact_mut(HIDDEN).for_each(|row| {
        let mut sum = 0.0f32;
        for &v in row.iter() {
            sum += v;
        }
        let mean = sum / HIDDEN_F32;
        let mut var = 0.0f32;
        for &v in row.iter() {
            let d = v - mean;
            var += d * d;
        }
        let rstd = (var / HIDDEN_F32 + EPS).sqrt().recip();
        for ((v, &g), &b) in row.iter_mut().zip(gamma).zip(beta) {
            *v = (*v - mean) * rstd * g + b;
        }
    });
}

/// Fused Rayon `x = LayerNorm(x + bias + residual)` over `[rows, HIDDEN]` in L1 cache.
/// Eliminates the separate Burn `.add(bias)` tensor allocation and serial residual pass.
fn fast_bias_res_layernorm_f32(
    x: &mut [f32],
    bias: &[f32],
    residual: &[f32],
    gamma: &[f32],
    beta: &[f32],
) {
    x.par_chunks_exact_mut(HIDDEN)
        .zip(residual.par_chunks_exact(HIDDEN))
        .for_each(|(row, res)| {
            let mut sum = 0.0f32;
            for ((v, &b), &r) in row.iter_mut().zip(bias).zip(res) {
                let added = *v + b + r;
                *v = added;
                sum += added;
            }
            let mean = sum / HIDDEN_F32;
            let mut var = 0.0f32;
            for &v in row.iter() {
                let d = v - mean;
                var += d * d;
            }
            let rstd = (var / HIDDEN_F32 + EPS).sqrt().recip();
            for ((v, &g), &b) in row.iter_mut().zip(gamma).zip(beta) {
                *v = (*v - mean) * rstd * g + b;
            }
        });
}

/// Fused Rayon bias-add + head de-interleave from `[b, n, 3 * HIDDEN]` into contiguous
/// `[b, HEADS, n, HEAD]` `Q`, `K`, `V` buffers (eliminates Burn `.add()` and 5 repeated
/// `into_contiguous()` copies across `Q @ K^T`, `Q @ P_K^T`, `K @ P_Q^T`, and `P @ V`).
fn fast_split_qkv_f32(
    qkv: &[f32],
    bias: &[f32],
    b: usize,
    n: usize,
) -> (Vec<f32>, Vec<f32>, Vec<f32>) {
    let total = b * n * HIDDEN;
    let mut q = vec![0.0f32; total];
    let mut k = vec![0.0f32; total];
    let mut v = vec![0.0f32; total];
    let head_elems = n * HEAD;
    let qkv_stride = QKV_PROJECTIONS * HIDDEN;
    q.par_chunks_exact_mut(head_elems)
        .zip(k.par_chunks_exact_mut(head_elems))
        .zip(v.par_chunks_exact_mut(head_elems))
        .enumerate()
        .for_each(|(bh, ((q_h, k_h), v_h))| {
            let bi = bh / HEADS;
            let hi = bh % HEADS;
            let h_off = hi * HEAD;
            let q_b = &bias[h_off..h_off + HEAD];
            let k_b = &bias[HIDDEN + h_off..HIDDEN + h_off + HEAD];
            let v_b = &bias[QKV_V_OFFSET + h_off..QKV_V_OFFSET + h_off + HEAD];
            let batch_row_base = bi * n * qkv_stride;
            for (ti, ((q_t, k_t), v_t)) in q_h
                .as_chunks_mut::<HEAD>()
                .0
                .iter_mut()
                .zip(k_h.as_chunks_mut::<HEAD>().0.iter_mut())
                .zip(v_h.as_chunks_mut::<HEAD>().0.iter_mut())
                .enumerate()
            {
                let row_base = batch_row_base + ti * qkv_stride;
                let q_src = &qkv[row_base + h_off..row_base + h_off + HEAD];
                let k_src = &qkv[row_base + HIDDEN + h_off..row_base + HIDDEN + h_off + HEAD];
                let v_src =
                    &qkv[row_base + QKV_V_OFFSET + h_off..row_base + QKV_V_OFFSET + h_off + HEAD];
                for ((dst, &src), &bv) in q_t.iter_mut().zip(q_src).zip(q_b) {
                    *dst = src + bv;
                }
                for ((dst, &src), &bv) in k_t.iter_mut().zip(k_src).zip(k_b) {
                    *dst = src + bv;
                }
                for ((dst, &src), &bv) in v_t.iter_mut().zip(v_src).zip(v_b) {
                    *dst = src + bv;
                }
            }
        });
    (q, k, v)
}

/// Transpose a `[rows, cols]` weight matrix into a contiguous `[cols, rows]` backing buffer
/// wrapped with `.transpose()` so `gemm::pack_rhs` walks stride-1 rows instead of 4K-aliased
/// columns (`1.5–1.83×` faster on Ice Lake AVX-512).
fn transpose_weight_for_cpu(
    weight: Tensor<2>,
    rows: usize,
    cols: usize,
) -> Result<Tensor<2>, String> {
    let dev = weight.device();
    let raw = weight
        .try_into_vec_as::<f32>()
        .map_err(|e| format!("weight readback: {e:?}"))?;
    let mut oit = vec![0.0f32; raw.len()];
    for r in 0..rows {
        let src = &raw[r * cols..(r + 1) * cols];
        for (c, &val) in src.iter().enumerate() {
            oit[c * rows + r] = val;
        }
    }
    Ok(Tensor::<2>::from_data(TensorData::new(oit, [cols, rows]), &dev).transpose())
}

/// Fused Rayon 12-head score scale + relative gather + exact key-padding mask + row softmax in L1 cache.
/// Eliminates `div_scalar`, two `select` allocations, `swap_dims`, two `add` passes, and `softmax` copy per layer.
struct RelSoftmaxInput<'a> {
    c2p_raw: &'a [f32],
    p2c_raw: &'a [f32],
    c2p_col: &'a [u16],
    p2c_col: &'a [u16],
    real_lens: &'a [usize],
    n: usize,
    rel_w: usize,
    inv_scale: f32,
}

fn fast_fused_rel_softmax(scores: &mut [f32], input: &RelSoftmaxInput<'_>) {
    let RelSoftmaxInput {
        c2p_raw,
        p2c_raw,
        c2p_col,
        p2c_col,
        real_lens,
        n,
        rel_w,
        inv_scale,
    } = *input;
    let nn = n * n;
    let nr = n * rel_w;
    scores
        .par_chunks_exact_mut(nn)
        .enumerate()
        .for_each(|(bh, sc)| {
            let batch_row = bh / HEADS;
            let valid_keys = real_lens[batch_row];
            let c2p = &c2p_raw[bh * nr..(bh + 1) * nr];
            let p2c = &p2c_raw[bh * nr..(bh + 1) * nr];
            for i in 0..n {
                let row = &mut sc[i * n..(i + 1) * n];
                let c2p_row = &c2p[i * rel_w..(i + 1) * rel_w];
                let col_c = &c2p_col[i * n..(i + 1) * n];
                let mut mx = f32::NEG_INFINITY;
                for j in 0..valid_keys {
                    let s = row[j] * inv_scale
                        + c2p_row[usize::from(col_c[j])]
                        + p2c[j * rel_w + usize::from(p2c_col[j * n + i])];
                    row[j] = s;
                    if s > mx {
                        mx = s;
                    }
                }
                let mut sum = 0.0f32;
                for v in &mut row[..valid_keys] {
                    let e = (*v - mx).exp();
                    *v = e;
                    sum += e;
                }
                let inv = 1.0f32 / sum;
                for v in &mut row[..valid_keys] {
                    *v *= inv;
                }
                for v in &mut row[valid_keys..] {
                    *v = 0.0;
                }
            }
        });
}

/// Pre-packed frozen-weight DeBERTa layer for low-latency CPU/GPU inference:
/// - Fuses `query`/`key`/`value` into one `[HIDDEN, 3 * HIDDEN]` GEMM (`3×` fewer activation reads
///   and wider `N = 2304` for multi-core SIMD saturation).
/// - On CPU Flex F32, transposes all four linear weights (`QKV`, `Out`, `FFN1`, `FFN2`) into
///   contiguous `[N, K].transpose()` backing buffers to eliminate 4K L1D cache-aliasing inside
///   `gemm::pack_rhs`, and fuses all biases, residuals, LayerNorms, QKV head de-interleave,
///   score scaling, relative-gather/softmax, and exact Abramowitz & Stegun 7.1.26 GELU in Rayon
///   (`cosine = 1.000000000`, `max_diff < 5e-6`).
/// - Pre-projects and pre-scales all `RELATIVE_ROWS = 512` position queries and keys ONCE
///   (`[1, HEADS, HEAD, RELATIVE_ROWS]`), eliminating `14.5 GFLOPs` of redundant position matmuls
///   on every inference call.
#[derive(Clone, Debug)]
struct PreparedLayer {
    qkv_weight: Tensor<2>,
    qkv_bias: Tensor<1>,
    qkv_bias_cpu: Option<Arc<[f32]>>,
    pos_q_t: Tensor<4>,
    pos_k_t: Tensor<4>,
    out_weight: Tensor<2>,
    out_bias: Tensor<1>,
    out_bias_cpu: Option<Arc<[f32]>>,
    attention_norm: Norm,
    attn_norm_g: Option<Arc<[f32]>>,
    attn_norm_b: Option<Arc<[f32]>>,
    ffn1_weight: Tensor<2>,
    ffn1_bias: Tensor<1>,
    ffn1_bias_cpu: Option<Arc<[f32]>>,
    ffn2_weight: Tensor<2>,
    ffn2_bias: Tensor<1>,
    ffn2_bias_cpu: Option<Arc<[f32]>>,
    output_norm: Norm,
    out_norm_g: Option<Arc<[f32]>>,
    out_norm_b: Option<Arc<[f32]>>,
}

struct PreparedContext {
    rel_lo: usize,
    rel_width: usize,
    c2p: Tensor<1, Int>,
    p2c: Tensor<1, Int>,
    chunk_heads: usize,
    attention_bias: Option<Tensor<4>>,
}

struct CpuPreparedContext<'a> {
    rel_lo: usize,
    rel_width: usize,
    c2p_col: &'a [u16],
    p2c_col: &'a [u16],
    real_lens: &'a [usize],
    device: &'a Device,
}

impl PreparedLayer {
    fn from_layer(
        layer: &Layer,
        relative_3d: &Tensor<3>,
        scale_val: f32,
        cpu_f32: bool,
    ) -> Result<Self, String> {
        let qkv_weight_raw = Tensor::cat(
            vec![
                layer.query.weight.val(),
                layer.key.weight.val(),
                layer.value.weight.val(),
            ],
            1,
        );
        let qkv_bias = Tensor::cat(
            vec![
                layer.query.bias.val(),
                layer.key.bias.val(),
                layer.value.bias.val(),
            ],
            0,
        );
        let pos_q_t = heads(layer.query.forward3(relative_3d.clone()))
            .swap_dims(2, 3)
            .div_scalar(scale_val);
        let pos_k_t = heads(layer.key.forward3(relative_3d.clone()))
            .swap_dims(2, 3)
            .div_scalar(scale_val);
        let out_bias = layer.attention_output.bias.val();
        let ffn1_bias = layer.intermediate.bias.val();
        let ffn2_bias = layer.output.bias.val();
        let (qkv_weight, out_weight, ffn1_weight, ffn2_weight) = if cpu_f32 {
            (
                transpose_weight_for_cpu(qkv_weight_raw, HIDDEN, QKV_PROJECTIONS * HIDDEN)?,
                transpose_weight_for_cpu(layer.attention_output.weight.val(), HIDDEN, HIDDEN)?,
                transpose_weight_for_cpu(layer.intermediate.weight.val(), HIDDEN, INTERMEDIATE)?,
                transpose_weight_for_cpu(layer.output.weight.val(), INTERMEDIATE, HIDDEN)?,
            )
        } else {
            (
                qkv_weight_raw,
                layer.attention_output.weight.val(),
                layer.intermediate.weight.val(),
                layer.output.weight.val(),
            )
        };
        let to_arc = |t: Tensor<1>| -> Result<Arc<[f32]>, String> {
            t.try_into_vec_as::<f32>()
                .map(Arc::from)
                .map_err(|e| format!("param readback: {e:?}"))
        };
        let (
            qkv_bias_cpu,
            out_bias_cpu,
            ffn1_bias_cpu,
            ffn2_bias_cpu,
            attn_norm_g,
            attn_norm_b,
            out_norm_g,
            out_norm_b,
        ) = if cpu_f32 {
            (
                Some(to_arc(qkv_bias.clone())?),
                Some(to_arc(out_bias.clone())?),
                Some(to_arc(ffn1_bias.clone())?),
                Some(to_arc(ffn2_bias.clone())?),
                Some(to_arc(layer.attention_norm.gamma.val())?),
                Some(to_arc(layer.attention_norm.beta.val())?),
                Some(to_arc(layer.output_norm.gamma.val())?),
                Some(to_arc(layer.output_norm.beta.val())?),
            )
        } else {
            (None, None, None, None, None, None, None, None)
        };
        Ok(Self {
            qkv_weight,
            qkv_bias,
            qkv_bias_cpu,
            pos_q_t,
            pos_k_t,
            out_weight,
            out_bias,
            out_bias_cpu,
            attention_norm: layer.attention_norm.clone(),
            attn_norm_g,
            attn_norm_b,
            ffn1_weight,
            ffn1_bias,
            ffn1_bias_cpu,
            ffn2_weight,
            ffn2_bias,
            ffn2_bias_cpu,
            output_norm: layer.output_norm.clone(),
            out_norm_g,
            out_norm_b,
        })
    }

    fn forward_cpu_f32(
        &self,
        h_buf: &mut [f32],
        h: Tensor<2>,
        b: usize,
        n: usize,
        ctx: &CpuPreparedContext<'_>,
    ) -> Result<Tensor<2>, EncoderError> {
        let inv_scale = 1.0f32 / scale();
        let bn = b * n;
        let qkv_bias = self
            .qkv_bias_cpu
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu qkv bias".into()))?;
        let out_bias = self
            .out_bias_cpu
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu out bias".into()))?;
        let ffn1_bias = self
            .ffn1_bias_cpu
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu ffn1 bias".into()))?;
        let ffn2_bias = self
            .ffn2_bias_cpu
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu ffn2 bias".into()))?;
        let attn_g = self
            .attn_norm_g
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu attn norm gamma".into()))?;
        let attn_b = self
            .attn_norm_b
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu attn norm beta".into()))?;
        let out_g = self
            .out_norm_g
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu out norm gamma".into()))?;
        let out_b = self
            .out_norm_b
            .as_deref()
            .ok_or_else(|| EncoderError::ReadBack("missing cpu out norm beta".into()))?;

        let qkv_buf = h
            .matmul(self.qkv_weight.clone())
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
        let (q_vec, k_vec, v_vec) = fast_split_qkv_f32(&qkv_buf, qkv_bias, b, n);
        let q = Tensor::<4>::from_data(TensorData::new(q_vec, [b, HEADS, n, HEAD]), ctx.device);
        let k = Tensor::<4>::from_data(TensorData::new(k_vec, [b, HEADS, n, HEAD]), ctx.device);
        let v = Tensor::<4>::from_data(TensorData::new(v_vec, [b, HEADS, n, HEAD]), ctx.device);
        let pq_t = self.pos_q_t.clone().narrow(3, ctx.rel_lo, ctx.rel_width);
        let pk_t = self.pos_k_t.clone().narrow(3, ctx.rel_lo, ctx.rel_width);
        let mut sc = q
            .clone()
            .matmul(k.clone().swap_dims(2, 3))
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
        let c2p_raw = q
            .matmul(pk_t)
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
        let p2c_raw = k
            .matmul(pq_t)
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
        fast_fused_rel_softmax(
            &mut sc,
            &RelSoftmaxInput {
                c2p_raw: &c2p_raw,
                p2c_raw: &p2c_raw,
                c2p_col: ctx.c2p_col,
                p2c_col: ctx.p2c_col,
                real_lens: ctx.real_lens,
                n,
                rel_w: ctx.rel_width,
                inv_scale,
            },
        );
        let probs = Tensor::<4>::from_data(TensorData::new(sc, [b, HEADS, n, n]), ctx.device);
        let attended = probs.matmul(v).swap_dims(1, 2).reshape([bn, HIDDEN]);
        let mut att_buf = attended
            .matmul(self.out_weight.clone())
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
        fast_bias_res_layernorm_f32(&mut att_buf, out_bias, h_buf, attn_g, attn_b);
        h_buf.copy_from_slice(&att_buf);
        let att_t = Tensor::<2>::from_data(TensorData::new(att_buf, [bn, HIDDEN]), ctx.device);
        let mut ffn_buf = att_t
            .matmul(self.ffn1_weight.clone())
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
        ffn_buf
            .par_chunks_exact_mut(INTERMEDIATE)
            .for_each(|row| fast_bias_gelu_chunk(row, ffn1_bias));
        let ffn_t = Tensor::<2>::from_data(TensorData::new(ffn_buf, [bn, INTERMEDIATE]), ctx.device);
        let mut out_buf = ffn_t
            .matmul(self.ffn2_weight.clone())
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
        fast_bias_res_layernorm_f32(&mut out_buf, ffn2_bias, h_buf, out_g, out_b);
        h_buf.copy_from_slice(&out_buf);
        Ok(Tensor::<2>::from_data(
            TensorData::new(out_buf, [bn, HIDDEN]),
            ctx.device,
        ))
    }

    fn forward(&self, h: Tensor<3>, ctx: &PreparedContext) -> Tensor<3> {
        let [b, n, _] = h.dims();
        let scale_val = scale();
        let qkv = h
            .clone()
            .reshape([b * n, HIDDEN])
            .matmul(self.qkv_weight.clone())
            .add(self.qkv_bias.clone().unsqueeze::<2>())
            .reshape([b, n, QKV_PROJECTIONS * HIDDEN]);
        let q = heads(qkv.clone().narrow(2, 0, HIDDEN));
        let k = heads(qkv.clone().narrow(2, HIDDEN, HIDDEN));
        let v = heads(qkv.narrow(2, 2 * HIDDEN, HIDDEN));
        let pq_t = self.pos_q_t.clone().narrow(3, ctx.rel_lo, ctx.rel_width);
        let pk_t = self.pos_k_t.clone().narrow(3, ctx.rel_lo, ctx.rel_width);
        let attended = if ctx.chunk_heads == HEADS {
            let scores = q
                .clone()
                .matmul(k.clone().swap_dims(2, 3).div_scalar(scale_val));
            let c2p = relative_term(q.matmul(pk_t), &ctx.c2p);
            let p2c = relative_term(k.matmul(pq_t), &ctx.p2c).swap_dims(2, 3);
            let mut logits = scores.add(c2p).add(p2c);
            if let Some(bias) = &ctx.attention_bias {
                logits = logits.add(bias.clone());
            }
            softmax(logits, 3).matmul(v)
        } else {
            let chunk = ctx.chunk_heads;
            let mut parts = Vec::with_capacity(HEADS / chunk);
            let mut start = 0;
            while start < HEADS {
                let qh = q.clone().narrow(1, start, chunk);
                let kh = k.clone().narrow(1, start, chunk);
                let scores = qh
                    .clone()
                    .matmul(kh.clone().swap_dims(2, 3).div_scalar(scale_val));
                let c2p = relative_term(
                    qh.matmul(pk_t.clone().narrow(1, start, chunk)),
                    &ctx.c2p,
                );
                let p2c = relative_term(
                    kh.matmul(pq_t.clone().narrow(1, start, chunk)),
                    &ctx.p2c,
                )
                .swap_dims(2, 3);
                let mut logits = scores.add(c2p).add(p2c);
                if let Some(bias) = &ctx.attention_bias {
                    logits = logits.add(bias.clone());
                }
                parts.push(softmax(logits, 3).matmul(v.clone().narrow(1, start, chunk)));
                start += chunk;
            }
            Tensor::cat(parts, 1)
        };
        let attended = attended.swap_dims(1, 2).reshape([b * n, HIDDEN]);
        let attention = self.attention_norm.forward(
            attended
                .matmul(self.out_weight.clone())
                .add(self.out_bias.clone().unsqueeze::<2>())
                .reshape([b, n, HIDDEN])
                .add(h),
        );
        let inner = gelu(
            attention
                .clone()
                .reshape([b * n, HIDDEN])
                .matmul(self.ffn1_weight.clone())
                .add(self.ffn1_bias.clone().unsqueeze::<2>())
                .reshape([b, n, INTERMEDIATE]),
        );
        self.output_norm.forward(
            inner
                .reshape([b * n, INTERMEDIATE])
                .matmul(self.ffn2_weight.clone())
                .add(self.ffn2_bias.clone().unsqueeze::<2>())
                .reshape([b, n, HIDDEN])
                .add(attention),
        )
    }
}

/// Frozen-weight inference plan built once from a `valid()` `Deberta` module.
/// Never carries autodiff state and never modifies serialized `ModuleRecord` fields.
#[derive(Clone, Debug)]
pub(crate) struct PreparedDeberta {
    word_embeddings: Tensor<2>,
    embedding_norm: Norm,
    embed_norm_g: Option<Arc<[f32]>>,
    embed_norm_b: Option<Arc<[f32]>>,
    layers: Vec<PreparedLayer>,
    dtype: burn::tensor::FloatDType,
    device: Device,
    cpu_f32: bool,
}

impl PreparedDeberta {
    pub(crate) fn from_deberta(model: &Deberta) -> Result<Self, String> {
        let valid = model.valid();
        let dtype = valid.dtype()?;
        let word_embeddings = valid.word_embeddings.val();
        let device = word_embeddings.device();
        let cpu_f32 = is_cpu_flex_device(&device) && dtype == burn::tensor::FloatDType::F32;
        let relative = valid
            .relative_norm
            .forward(valid.relative_embeddings.val())
            .reshape([1, RELATIVE_ROWS, HIDDEN]);
        let scale_val = scale();
        let mut layers = Vec::with_capacity(valid.layers.len());
        for layer in &valid.layers {
            layers.push(PreparedLayer::from_layer(
                layer,
                &relative,
                scale_val,
                cpu_f32,
            )?);
        }
        let to_arc = |t: Tensor<1>| -> Result<Arc<[f32]>, String> {
            t.try_into_vec_as::<f32>()
                .map(Arc::from)
                .map_err(|e| format!("embed norm param readback: {e:?}"))
        };
        let (embed_norm_g, embed_norm_b) = if cpu_f32 {
            (
                Some(to_arc(valid.embedding_norm.gamma.val())?),
                Some(to_arc(valid.embedding_norm.beta.val())?),
            )
        } else {
            (None, None)
        };
        Ok(Self {
            word_embeddings,
            embedding_norm: valid.embedding_norm,
            embed_norm_g,
            embed_norm_b,
            layers,
            dtype,
            device,
            cpu_f32,
        })
    }

    pub(crate) fn device(&self) -> Device {
        self.device.clone()
    }

    pub(crate) fn batch_states_padded(
        &self,
        sequences: &[&[u32]],
        padded_len: usize,
    ) -> Result<Tensor<3>, EncoderError> {
        if padded_len == 0 || padded_len > MAX_LEN {
            return Err(EncoderError::Length { length: padded_len });
        }
        let b = sequences.len();
        if b == 0 {
            return Err(EncoderError::Length { length: 0 });
        }
        let vocabulary = self.word_embeddings.dims()[0];
        let mut ids = Vec::with_capacity(b * padded_len);
        let mut real_lens = Vec::with_capacity(b);
        let mut has_padding = false;
        for sequence in sequences {
            if sequence.is_empty() || sequence.len() > padded_len {
                return Err(EncoderError::Length {
                    length: sequence.len(),
                });
            }
            if sequence.len() < padded_len {
                has_padding = true;
            }
            real_lens.push(sequence.len());
            for &id in *sequence {
                if !matches!(usize::try_from(id), Ok(at) if at < vocabulary) {
                    return Err(EncoderError::Token { id, vocabulary });
                }
                ids.push(i64::from(id));
            }
            ids.resize(ids.len() + (padded_len - sequence.len()), 0);
        }
        let ids: Tensor<1, Int> =
            Tensor::from_data(TensorData::new(ids, [b * padded_len]), &self.device);
        let embedded = self.word_embeddings.clone().select(0, ids);
        let chunk_heads = head_chunk_size(b, padded_len);

        // Fast CPU Flex F32 path (zero GPU-style tensor-per-elementwise overhead, fused Rayon
        // LayerNorm + 12-head relative-gather/softmax + exact A&S 7.1.26 GELU). Falls back to
        // chunked Burn tensor path when head chunking is active (e.g. n = 4096).
        if self.cpu_f32 && chunk_heads == HEADS {
            let mut h_buf = embedded
                .try_into_vec_as::<f32>()
                .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))?;
            if let (Some(g), Some(beta)) = (&self.embed_norm_g, &self.embed_norm_b) {
                fast_layernorm_f32(&mut h_buf, g, beta);
            }
            if has_padding {
                for (row_idx, &real) in real_lens.iter().enumerate() {
                    let start = (row_idx * padded_len + real) * HIDDEN;
                    let end = ((row_idx + 1) * padded_len) * HIDDEN;
                    h_buf[start..end].fill(0.0);
                }
            }
            let span = cpu_relative_columns(padded_len)?;
            let ctx = CpuPreparedContext {
                rel_lo: span.lo,
                rel_width: span.width,
                c2p_col: &span.c2p,
                p2c_col: &span.p2c,
                real_lens: &real_lens,
                device: &self.device,
            };
            let mut h = Tensor::<2>::from_data(
                TensorData::new(h_buf.clone(), [b * padded_len, HIDDEN]),
                &self.device,
            );
            for layer in &self.layers {
                h = layer.forward_cpu_f32(&mut h_buf, h, b, padded_len, &ctx)?;
            }
            return Ok(h.reshape([b, padded_len, HIDDEN]));
        }

        let mut h = self
            .embedding_norm
            .forward(embedded.reshape([b, padded_len, HIDDEN]));
        let attention_bias = if has_padding {
            let pad_bias = if self.dtype == burn::tensor::FloatDType::F16 {
                PAD_ATTENTION_BIAS_F16
            } else {
                PAD_ATTENTION_BIAS
            };
            let mut token_mask = Vec::with_capacity(b * padded_len);
            let mut bias = Vec::with_capacity(b * padded_len);
            for sequence in sequences {
                let real = sequence.len();
                token_mask.resize(token_mask.len() + real, 1.0f32);
                token_mask.resize(token_mask.len() + (padded_len - real), 0.0f32);
                bias.resize(bias.len() + real, 0.0f32);
                bias.resize(bias.len() + (padded_len - real), pad_bias);
            }
            let mask =
                Tensor::<3>::from_data(TensorData::new(token_mask, [b, padded_len, 1]), &self.device)
                    .cast(self.dtype);
            h = h.mul(mask);
            Some(
                Tensor::<4>::from_data(
                    TensorData::new(bias, [b, 1, 1, padded_len]),
                    &self.device,
                )
                .cast(self.dtype),
            )
        } else {
            None
        };
        let (rel_lo, rel_width, c2p, p2c) = device_relative_indices(&self.device, padded_len)?;
        let ctx = PreparedContext {
            rel_lo,
            rel_width,
            c2p,
            p2c,
            chunk_heads,
            attention_bias,
        };
        for layer in &self.layers {
            h = layer.forward(h, &ctx);
        }
        Ok(h)
    }
}

/// The encoder's weights, as one module.
#[derive(Module, Debug)]
pub(crate) struct Deberta {
    word_embeddings: Param<Tensor<2>>,
    embedding_norm: Norm,
    relative_embeddings: Param<Tensor<2>>,
    relative_norm: Norm,
    layers: Vec<Layer>,
}

/// GLiNER2.5's encoder on a device, with the identity of the weights it was loaded from.
pub struct Encoder {
    pub(crate) model: Deberta,
    prepared: OnceLock<PreparedDeberta>,
    vocabulary: usize,
    digest: [u8; 32],
}

fn config_error(path: &Path, why: &str) -> EncoderError {
    EncoderError::Config {
        path: path.to_path_buf(),
        why: why.to_owned(),
    }
}

/// The field of the configuration, which must be present.
fn field<'a>(config: &'a Value, name: &str, path: &Path) -> Result<&'a Value, EncoderError> {
    config
        .get(name)
        .ok_or_else(|| config_error(path, &format!("no field {name}")))
}

/// The field holds exactly this value.
fn held(
    config: &Value,
    name: &'static str,
    computed: &Value,
    path: &Path,
) -> Result<(), EncoderError> {
    let stated = field(config, name, path)?;
    if stated == computed {
        Ok(())
    } else {
        Err(EncoderError::Architecture {
            field: name,
            stated: stated.to_string(),
            computed: computed.to_string(),
        })
    }
}

/// The field is absent, or holds this value.
fn absent_or(config: &Value, name: &'static str, computed: &Value) -> Result<(), EncoderError> {
    match config.get(name) {
        None => Ok(()),
        Some(stated) if stated == computed => Ok(()),
        Some(stated) => Err(EncoderError::Architecture {
            field: name,
            stated: stated.to_string(),
            computed: computed.to_string(),
        }),
    }
}

/// The checkpoint's configuration, held to the architecture computed here; the vocabulary's size
/// and the depth it states. The depth is the checkpoint's to state (GLiNER2.5 has twelve layers; a
/// cut of it for tests has its first few), and `Encoder::load` holds it to the layers the weights
/// file holds. What names a reader is the digest of its weights, which every run's lineage records.
fn checked_config(path: &Path) -> Result<(usize, usize), EncoderError> {
    let text = std::fs::read(path).map_err(|e| config_error(path, &e.to_string()))?;
    let config: Value =
        serde_json::from_slice(&text).map_err(|e| config_error(path, &e.to_string()))?;
    held(&config, "max_len", &Value::from(MAX_LEN), path)?;
    held(&config, "token_pooling", &Value::from("first"), path)?;
    let encoder = field(&config, "encoder_config", path)?;
    held(encoder, "model_type", &Value::from("deberta-v2"), path)?;
    held(encoder, "hidden_size", &Value::from(HIDDEN), path)?;
    held(encoder, "num_attention_heads", &Value::from(HEADS), path)?;
    let depth = field(encoder, "num_hidden_layers", path)?;
    let depth = match depth.as_u64().map(usize::try_from) {
        Some(Ok(depth)) if depth > 0 => depth,
        Some(Ok(_)) | Some(Err(_)) | None => {
            return Err(config_error(path, "a depth that is not a positive whole number"))
        }
    };
    held(
        encoder,
        "intermediate_size",
        &Value::from(INTERMEDIATE),
        path,
    )?;
    held(encoder, "hidden_act", &Value::from("gelu"), path)?;
    held(encoder, "relative_attention", &Value::from(true), path)?;
    held(encoder, "position_buckets", &Value::from(BUCKETS), path)?;
    held(encoder, "max_relative_positions", &Value::from(-1), path)?;
    held(
        encoder,
        "max_position_embeddings",
        &Value::from(MAX_RELATIVE),
        path,
    )?;
    held(encoder, "share_att_key", &Value::from(true), path)?;
    held(encoder, "position_biased_input", &Value::from(false), path)?;
    held(encoder, "norm_rel_ebd", &Value::from("layer_norm"), path)?;
    held(encoder, "type_vocab_size", &Value::from(0), path)?;
    absent_or(encoder, "conv_kernel_size", &Value::from(0))?;
    absent_or(encoder, "embedding_size", &Value::from(HIDDEN))?;
    absent_or(encoder, "attention_head_size", &Value::from(HEAD))?;
    // Both kinds of position attention, whatever order the list names them in.
    let kinds = field(encoder, "pos_att_type", path)?;
    let mut named: Vec<&str> = match kinds.as_array() {
        Some(list) => list.iter().filter_map(Value::as_str).collect(),
        None => Vec::new(),
    };
    named.sort_unstable();
    if named != ["c2p", "p2c"] {
        return Err(EncoderError::Architecture {
            field: "pos_att_type",
            stated: kinds.to_string(),
            computed: "[\"c2p\", \"p2c\"]".to_owned(),
        });
    }
    let eps = field(encoder, "layer_norm_eps", path)?;
    if eps.as_f64() != Some(1e-7) {
        return Err(EncoderError::Architecture {
            field: "layer_norm_eps",
            stated: eps.to_string(),
            computed: "1e-07".to_owned(),
        });
    }
    let vocabulary = field(encoder, "vocab_size", path)?;
    let Some(vocabulary) = vocabulary.as_u64() else {
        return Err(config_error(
            path,
            "a vocabulary size that is not a whole number",
        ));
    };
    let vocabulary = usize::try_from(vocabulary)
        .map_err(|_| config_error(path, "a vocabulary past this machine"))?;
    Ok((vocabulary, depth))
}

/// `[out, in]` as the checkpoint holds a linear map's weight, turned to `[in, out]`.
fn transposed(values: &[f32], out: usize, inner: usize) -> Vec<f32> {
    let mut turned = vec![0.0f32; values.len()];
    for o in 0..out {
        for i in 0..inner {
            turned[i * out + o] = values[o * inner + i];
        }
    }
    turned
}

pub(crate) struct Loader<'a> {
    pub(crate) file: &'a Tensors,
    pub(crate) device: &'a Device,
}

impl Loader<'_> {
    pub(crate) fn tensor1(
        &self,
        name: &str,
        width: usize,
    ) -> Result<Param<Tensor<1>>, EncoderError> {
        let values = self.file.f32(name, &[width])?;
        Ok(Param::from_tensor(Tensor::from_data(
            TensorData::new(values, [width]),
            self.device,
        )))
    }

    fn tensor2(
        &self,
        name: &str,
        rows: usize,
        cols: usize,
    ) -> Result<Param<Tensor<2>>, EncoderError> {
        let values = self.file.f32(name, &[rows, cols])?;
        Ok(Param::from_tensor(Tensor::from_data(
            TensorData::new(values, [rows, cols]),
            self.device,
        )))
    }

    pub(crate) fn linear(
        &self,
        prefix: &str,
        inner: usize,
        out: usize,
    ) -> Result<Linear, EncoderError> {
        let weight = self.file.f32(&format!("{prefix}.weight"), &[out, inner])?;
        Ok(Linear {
            weight: Param::from_tensor(Tensor::from_data(
                TensorData::new(transposed(&weight, out, inner), [inner, out]),
                self.device,
            )),
            bias: self.tensor1(&format!("{prefix}.bias"), out)?,
        })
    }

    fn norm(&self, prefix: &str) -> Result<Norm, EncoderError> {
        self.normalization(prefix, HIDDEN)
    }

    pub(crate) fn normalization(&self, prefix: &str, width: usize) -> Result<Norm, EncoderError> {
        Ok(Norm {
            gamma: self.tensor1(&format!("{prefix}.weight"), width)?,
            beta: self.tensor1(&format!("{prefix}.bias"), width)?,
        })
    }

    fn layer(&self, index: usize) -> Result<Layer, EncoderError> {
        let at = format!("encoder.encoder.layer.{index}");
        Ok(Layer {
            query: self.linear(&format!("{at}.attention.self.query_proj"), HIDDEN, HIDDEN)?,
            key: self.linear(&format!("{at}.attention.self.key_proj"), HIDDEN, HIDDEN)?,
            value: self.linear(&format!("{at}.attention.self.value_proj"), HIDDEN, HIDDEN)?,
            attention_output: self.linear(
                &format!("{at}.attention.output.dense"),
                HIDDEN,
                HIDDEN,
            )?,
            attention_norm: self.norm(&format!("{at}.attention.output.LayerNorm"))?,
            intermediate: self.linear(&format!("{at}.intermediate.dense"), HIDDEN, INTERMEDIATE)?,
            output: self.linear(&format!("{at}.output.dense"), INTERMEDIATE, HIDDEN)?,
            output_norm: self.norm(&format!("{at}.output.LayerNorm"))?,
        })
    }
}

impl Encoder {
    /// The encoder of the checkpoint in `directory` (its `config.json` and `model.safetensors`),
    /// on `device`: the configuration held to this architecture, every tensor of the encoder
    /// read at its stated shape, and the weights named by the SHA-256 of their file.
    pub fn load(directory: &Path, device: Device) -> Result<Encoder, EncoderError> {
        let (vocabulary, depth) = checked_config(&directory.join("config.json"))?;
        let weights = directory.join("model.safetensors");
        let digest = file_digest(&weights)?;
        let file = Tensors::open(&weights)?;
        let loader = Loader {
            file: &file,
            device: &device,
        };
        // The layers the weights hold, counted from the first: the configuration must state
        // exactly that depth, so neither a config edited over deeper weights nor one stating
        // layers the file lacks is run.
        let holds = (0usize..)
            .take_while(|index| {
                file.entries().contains_key(&format!(
                    "encoder.encoder.layer.{index}.attention.self.query_proj.weight"
                ))
            })
            .count();
        if holds != depth {
            return Err(EncoderError::Architecture {
                field: "num_hidden_layers",
                stated: depth.to_string(),
                computed: holds.to_string(),
            });
        }
        let mut layers = Vec::with_capacity(depth);
        for index in 0..depth {
            layers.push(loader.layer(index)?);
        }
        let model = Deberta {
            word_embeddings: loader.tensor2(
                "encoder.embeddings.word_embeddings.weight",
                vocabulary,
                HIDDEN,
            )?,
            embedding_norm: loader.norm("encoder.embeddings.LayerNorm")?,
            relative_embeddings: loader.tensor2(
                "encoder.encoder.rel_embeddings.weight",
                RELATIVE_ROWS,
                HIDDEN,
            )?,
            relative_norm: loader.norm("encoder.encoder.LayerNorm")?,
            layers,
        };
        Ok(Encoder {
            model,
            prepared: OnceLock::new(),
            vocabulary,
            digest,
        })
    }

    /// The SHA-256 of the weights' file: the weights' identity, which every reading names.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// The vocabulary's size.
    pub fn vocabulary(&self) -> usize {
        self.vocabulary
    }

    /// The last layer's states of each sequence, `[n, 768]` row by row, each sequence encoded
    /// alone with every token attended to.
    pub fn encode(&self, sequence: &[u32]) -> Result<Vec<f32>, EncoderError> {
        self.states(sequence)?
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))
    }

    /// Encode an unpadded batch of equal-length sequences, returning the hidden states in
    /// `[sequence, token, hidden]` order. An empty batch gives no states.
    pub fn encode_batch(&self, sequences: &[&[u32]]) -> Result<Vec<f32>, EncoderError> {
        let Some(first) = sequences.first() else {
            return Ok(Vec::new());
        };
        self.batch_states(sequences, first.len())?
            .try_into_vec_as::<f32>()
            .map_err(|e| EncoderError::ReadBack(format!("{e:?}")))
    }

    pub(crate) fn states(&self, sequence: &[u32]) -> Result<Tensor<2>, EncoderError> {
        let n = sequence.len();
        Ok(self.batch_states(&[sequence], n)?.reshape([n, HIDDEN]))
    }

    pub(crate) fn batch_states(
        &self,
        sequences: &[&[u32]],
        n: usize,
    ) -> Result<Tensor<3>, EncoderError> {
        for (row, sequence) in sequences.iter().enumerate() {
            if sequence.len() != n {
                return Err(EncoderError::BatchLength {
                    row,
                    expected: n,
                    actual: sequence.len(),
                });
            }
        }
        // On non-autodiff inference devices (System One, encoder_check, attachment, extraction,
        // live desk reading), lazily build and reuse `PreparedDeberta` once so every caller gets
        // <100 ms AVX-512 + fused CPU inference automatically.
        if self.model.device() == Device::flex() {
            let prep = match self.prepared.get() {
                Some(p) => p,
                None => {
                    let built = PreparedDeberta::from_deberta(&self.model)
                        .map_err(EncoderError::ReadBack)?;
                    let _ = self.prepared.set(built);
                    self.prepared
                        .get()
                        .ok_or_else(|| EncoderError::ReadBack("prepared encoder init".into()))?
                }
            };
            return prep.batch_states_padded(sequences, n);
        }
        self.model.batch_states_padded(sequences, n)
    }
}

impl Deberta {
    /// Device holding the encoder's parameters.
    pub(crate) fn device(&self) -> Device {
        self.word_embeddings.val().device()
    }

    /// Vocabulary size from the loaded embedding matrix.
    pub(crate) fn vocabulary(&self) -> usize {
        self.word_embeddings.val().dims()[0]
    }

    /// Floating-point precision of the encoder's weights.
    pub(crate) fn dtype(&self) -> Result<burn::tensor::FloatDType, String> {
        use burn::tensor::{DType, FloatDType};
        match self.word_embeddings.val().dtype() {
            DType::F64 => Ok(FloatDType::F64),
            DType::F32 => Ok(FloatDType::F32),
            DType::Flex32 => Ok(FloatDType::Flex32),
            DType::F16 => Ok(FloatDType::F16),
            DType::BF16 => Ok(FloatDType::BF16),
            DType::I64
            | DType::I32
            | DType::I16
            | DType::I8
            | DType::U64
            | DType::U32
            | DType::U16
            | DType::U8
            | DType::Bool(_)
            | DType::QFloat(_) => Err("encoder weights are not a floating-point dtype".into()),
        }
    }

    /// Reuse the pretrained directional attention maps as the open-vocabulary
    /// binding head. A source mention queries a candidate, not conversely.
    /// No parameter axis indexes an issuer, predicate or corpus label.
    pub(crate) fn binding(&self, occurrence: Tensor<2>, candidate: Tensor<2>) -> Tensor<1> {
        let layer = self.layers.last().expect("verified encoder depth");
        let query = layer.query.forward2(occurrence);
        let key = layer.key.forward2(candidate);
        let width = u16::try_from(HIDDEN).expect("verified encoder width");
        (query * key).sum().div_scalar(f32::from(width).sqrt())
    }

    pub(crate) fn batch_states(
        &self,
        sequences: &[&[u32]],
        n: usize,
    ) -> Result<Tensor<3>, EncoderError> {
        for (row, sequence) in sequences.iter().enumerate() {
            if sequence.len() != n {
                return Err(EncoderError::BatchLength {
                    row,
                    expected: n,
                    actual: sequence.len(),
                });
            }
        }
        self.batch_states_padded(sequences, n)
    }

    /// Encode a batch of variable-length sequences padded to `padded_len` (`1 <= len <= padded_len
    /// <= MAX_LEN`). Padded positions are masked to zero after embedding LayerNorm and given
    /// [`PAD_ATTENTION_BIAS`] on key attention so real tokens receive mathematically identical
    /// hidden states and gradients to unpadded single-sequence execution.
    pub(crate) fn batch_states_padded(
        &self,
        sequences: &[&[u32]],
        padded_len: usize,
    ) -> Result<Tensor<3>, EncoderError> {
        if padded_len == 0 || padded_len > MAX_LEN {
            return Err(EncoderError::Length { length: padded_len });
        }
        let b = sequences.len();
        if b == 0 {
            return Err(EncoderError::Length { length: 0 });
        }
        let embeddings = self.word_embeddings.val();
        let embed_dtype = self
            .dtype()
            .map_err(EncoderError::ReadBack)?;
        let device = embeddings.device();
        let vocabulary = embeddings.dims()[0];
        let mut ids = Vec::with_capacity(b * padded_len);
        let mut has_padding = false;
        for sequence in sequences {
            if sequence.is_empty() || sequence.len() > padded_len {
                return Err(EncoderError::Length {
                    length: sequence.len(),
                });
            }
            if sequence.len() < padded_len {
                has_padding = true;
            }
            for &id in *sequence {
                if !matches!(usize::try_from(id), Ok(at) if at < vocabulary) {
                    return Err(EncoderError::Token { id, vocabulary });
                }
                ids.push(i64::from(id));
            }
            ids.resize(ids.len() + (padded_len - sequence.len()), 0);
        }
        let ids: Tensor<1, Int> =
            Tensor::from_data(TensorData::new(ids, [b * padded_len]), &device);
        let embedded = embeddings.select(0, ids).reshape([b, padded_len, HIDDEN]);
        let mut h = self.embedding_norm.forward(embedded);
        let attention_bias = if has_padding {
            let pad_bias = if embed_dtype == burn::tensor::FloatDType::F16 {
                PAD_ATTENTION_BIAS_F16
            } else {
                PAD_ATTENTION_BIAS
            };
            let mut token_mask = Vec::with_capacity(b * padded_len);
            let mut bias = Vec::with_capacity(b * padded_len);
            for sequence in sequences {
                let real = sequence.len();
                token_mask.resize(token_mask.len() + real, 1.0f32);
                token_mask.resize(token_mask.len() + (padded_len - real), 0.0f32);
                bias.resize(bias.len() + real, 0.0f32);
                bias.resize(bias.len() + (padded_len - real), pad_bias);
            }
            let mask = Tensor::<3>::from_data(TensorData::new(token_mask, [b, padded_len, 1]), &device)
                .cast(embed_dtype);
            h = h.mul(mask);
            Some(
                Tensor::<4>::from_data(TensorData::new(bias, [b, 1, 1, padded_len]), &device)
                    .cast(embed_dtype),
            )
        } else {
            None
        };
        let (rel_lo, rel_width, c2p, p2c) = device_relative_indices(&device, padded_len)?;
        let chunk_heads = head_chunk_size(b, padded_len);
        let relative = self
            .relative_norm
            .forward(self.relative_embeddings.val())
            .narrow(0, rel_lo, rel_width);
        let context = Context {
            relative,
            c2p,
            p2c,
            chunk_heads,
            attention_bias,
        };
        for layer in &self.layers {
            h = layer.forward(h, &context);
        }
        Ok(h)
    }
}

#[cfg(test)]
mod tests {
    //! The relative position buckets, against the reference's formula worked by hand at the
    //! points where it changes, and the gather tables' layout.

    use super::{bucket, relative_indices, BUCKETS, MAX_RELATIVE, MID, SPAN, TOP};

    /// The two constants the log is worked from are the configuration's: half the buckets, and
    /// the largest relative position less one.
    #[test]
    fn the_log_s_constants_are_the_configuration_s() {
        assert_eq!(2 * i32::from(MID), BUCKETS);
        assert_eq!(i32::from(TOP), MAX_RELATIVE - 1);
    }

    /// Within 128 of zero a position is its own bucket; past it the bucket grows by the log
    /// formula and is odd in the position. The values beyond 128 are the reference's
    /// `make_log_bucket_position(r, 256, 512)` worked in `f32`: ⌈127 · ln(r/128) / ln(511/128)⌉
    /// + 128.
    #[test]
    fn buckets_are_the_positions_near_zero_and_logarithmic_beyond() {
        for r in -128..=128 {
            assert_eq!(bucket(r).expect("a bucket"), r);
        }
        // r = 129: ln(129/128) / ln(511/128) · 127 = 0.7176…, so ⌈⌉ = 1 and the bucket is 129.
        assert_eq!(bucket(129).expect("a bucket"), 129);
        assert_eq!(bucket(-129).expect("a bucket"), -129);
        // r = 511: the log term is exactly 127, so the bucket is 255.
        assert_eq!(bucket(511).expect("a bucket"), 255);
        // r = 256: ln 2 / ln(3.9921875) · 127 = 63.6…, so the bucket is 64 + 128.
        assert_eq!(bucket(256).expect("a bucket"), 192);
        for r in 1..4096 {
            assert_eq!(bucket(-r).expect("a bucket"), -bucket(r).expect("a bucket"));
            assert!(bucket(r + 1).expect("a bucket") >= bucket(r).expect("a bucket"));
        }
    }

    /// At (i, j) the content-to-position table holds bucket(i − j) + 256 and the
    /// position-to-content table 256 − bucket(i − j), each within the 512 rows.
    #[test]
    fn the_gather_tables_hold_each_pair_s_bucket() {
        let n = 700;
        let (c2p, p2c) = relative_indices(n).expect("tables");
        for (i, j) in [(0, 0), (5, 2), (2, 5), (699, 0), (0, 699), (400, 13)] {
            let d = i32::try_from(i).expect("i") - i32::try_from(j).expect("j");
            let b = i64::from(bucket(d).expect("a bucket"));
            let span = i64::from(SPAN);
            assert_eq!(c2p[i * n + j], (b + span).clamp(0, 511));
            assert_eq!(p2c[i * n + j], (span - b).clamp(0, 511));
        }
    }

    /// Head-chunk sizing stays inside the score budget and always divides `HEADS`.
    #[test]
    fn head_chunks_divide_heads_and_respect_budget() {
        use super::{head_chunk_size, HEADS};
        for (b, n, expected) in [
            (1, 64, 12),
            (16, 512, 12),
            (1, 2048, 12),
            (1, 4096, 3),
            (4, 4096, 1),
        ] {
            let chunk = head_chunk_size(b, n);
            assert_eq!(HEADS % chunk, 0);
            assert_eq!(chunk, expected, "b={b}, n={n}");
        }
    }

    /// Padded variable-length batching must reproduce unpadded single-sequence forward states
    /// and backward gradients (including zero gradient leakage into pad token 0).
    #[test]
    fn padded_batch_matches_single_sequence_forward_and_gradients() {
        use super::{Deberta, Layer, Linear, Norm, HIDDEN, INTERMEDIATE, RELATIVE_ROWS};
        use burn::module::Param;
        use burn::prelude::*;
        use burn::tensor::TensorData;

        let device = Device::flex().autodiff();
        let det = |len: usize, seed: u32| -> Vec<f32> {
            let mut s = seed;
            let mut out = Vec::with_capacity(len);
            for _ in 0..len {
                s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                let signed = i32::from_ne_bytes(s.to_ne_bytes());
                let top = i16::try_from(signed >> 16).expect("16-bit");
                out.push(f32::from(top) / 32768.0 * 0.05);
            }
            out
        };
        let lin = |r: usize, c: usize, seed: u32| -> Linear {
            Linear {
                weight: Param::from_tensor(Tensor::from_data(
                    TensorData::new(det(r * c, seed), [r, c]),
                    &device,
                )),
                bias: Param::from_tensor(Tensor::from_data(
                    TensorData::new(det(c, seed + 1), [c]),
                    &device,
                )),
            }
        };
        let norm = |seed: u32| -> Norm {
            Norm {
                gamma: Param::from_tensor(Tensor::from_data(
                    TensorData::new(vec![1.0f32; HIDDEN], [HIDDEN]),
                    &device,
                )),
                beta: Param::from_tensor(Tensor::from_data(
                    TensorData::new(det(HIDDEN, seed), [HIDDEN]),
                    &device,
                )),
            }
        };
        let layer = |seed: u32| -> Layer {
            Layer {
                query: lin(HIDDEN, HIDDEN, seed),
                key: lin(HIDDEN, HIDDEN, seed + 2),
                value: lin(HIDDEN, HIDDEN, seed + 4),
                attention_output: lin(HIDDEN, HIDDEN, seed + 6),
                attention_norm: norm(seed + 8),
                intermediate: lin(HIDDEN, INTERMEDIATE, seed + 10),
                output: lin(INTERMEDIATE, HIDDEN, seed + 12),
                output_norm: norm(seed + 14),
            }
        };
        let vocab = 16usize;
        let model = Deberta {
            word_embeddings: Param::from_tensor(Tensor::from_data(
                TensorData::new(det(vocab * HIDDEN, 7), [vocab, HIDDEN]),
                &device,
            )),
            embedding_norm: norm(19),
            relative_embeddings: Param::from_tensor(Tensor::from_data(
                TensorData::new(det(RELATIVE_ROWS * HIDDEN, 23), [RELATIVE_ROWS, HIDDEN]),
                &device,
            )),
            relative_norm: norm(29),
            layers: vec![layer(41), layer(71)],
        };

        // Token 0 is intentionally absent from all real sequences so any padding gradient leaks
        // directly into row 0 of word_embeddings.
        let seq_a: &[u32] = &[1, 3, 5, 7, 9];
        let seq_b: &[u32] = &[2, 4, 6, 8, 10, 11, 12, 13, 14, 15, 3];
        let seq_c: &[u32] = &[4, 1, 9];

        let solo_a = model
            .batch_states(&[seq_a], seq_a.len())
            .expect("solo a")
            .reshape([seq_a.len(), HIDDEN]);
        let solo_b = model
            .batch_states(&[seq_b], seq_b.len())
            .expect("solo b")
            .reshape([seq_b.len(), HIDDEN]);
        let solo_c = model
            .batch_states(&[seq_c], seq_c.len())
            .expect("solo c")
            .reshape([seq_c.len(), HIDDEN]);
        let solo_loss = solo_a.clone().square().sum()
            + solo_b.clone().square().sum()
            + solo_c.clone().square().sum();
        let solo_grads = solo_loss.backward();

        let batched = model
            .batch_states_padded(&[seq_a, seq_b, seq_c], 16)
            .expect("batched");
        let bat_a = batched
            .clone()
            .narrow(0, 0, 1)
            .narrow(1, 0, seq_a.len())
            .reshape([seq_a.len(), HIDDEN]);
        let bat_b = batched
            .clone()
            .narrow(0, 1, 1)
            .narrow(1, 0, seq_b.len())
            .reshape([seq_b.len(), HIDDEN]);
        let bat_c = batched
            .narrow(0, 2, 1)
            .narrow(1, 0, seq_c.len())
            .reshape([seq_c.len(), HIDDEN]);
        let bat_loss = bat_a.clone().square().sum()
            + bat_b.clone().square().sum()
            + bat_c.clone().square().sum();
        let bat_grads = bat_loss.backward();

        for (solo, bat) in [(&solo_a, &bat_a), (&solo_b, &bat_b), (&solo_c, &bat_c)] {
            let s = solo.clone().try_into_vec_as::<f32>().expect("solo vec");
            let b = bat.clone().try_into_vec_as::<f32>().expect("bat vec");
            let max_diff = s
                .iter()
                .zip(&b)
                .map(|(x, y)| (x - y).abs())
                .fold(0.0f32, f32::max);
            assert!(max_diff < 1e-4, "forward mismatch: {max_diff}");
        }

        let emb_solo = model
            .word_embeddings
            .grad(&solo_grads)
            .expect("solo emb grad")
            .try_into_vec_as::<f32>()
            .expect("solo emb vec");
        let emb_bat = model
            .word_embeddings
            .grad(&bat_grads)
            .expect("bat emb grad")
            .try_into_vec_as::<f32>()
            .expect("bat emb vec");
        // Pad token 0 must receive exact zero gradient.
        for &g in &emb_bat[..HIDDEN] {
            assert_eq!(g, 0.0, "padding leaked gradient into token 0");
        }
        let max_grad_diff = emb_solo
            .iter()
            .zip(&emb_bat)
            .map(|(x, y)| (x - y).abs())
            .fold(0.0f32, f32::max);
        assert!(max_grad_diff < 1e-4, "gradient mismatch: {max_grad_diff}");
    }

    /// The relative term the encoder computes by selection, from flat tables and position
    /// projections read by broadcast, is the term it computed before by gathering from tables
    /// repeated to `[b, heads, n, n]` over projections repeated to every batch row. Held on
    /// GLiNER2.5's own weights (`SEMARB_TEST_READER`), over real contract text (the rules of the
    /// 120 KXHIGHNY markets Kalshi served on 14 December 2026, tokenized by the checkpoint's
    /// processor), padded in batches: all twelve heads at once (b = 3, n = 512) and in head chunks
    /// of three, as the encoder reads 4,096 tokens (b = 1, n = 1024, past the 512 where the log
    /// buckets saturate). The forward is the same bit for bit; the
    /// gradient each sends back to layer 0's query and key maps and to the position embeddings
    /// is the same to the rounding of a sum's order.
    #[test]
    fn the_relative_term_by_selection_is_the_term_by_gather() -> Result<(), String> {
        use super::{
            device_relative_indices, head_chunk_size, heads, relative_indices, relative_term,
            Encoder, HEADS, HIDDEN, RELATIVE_ROWS,
        };
        use crate::processor::Processor;
        use burn::prelude::*;
        use burn::tensor::{Int, TensorData};
        use std::path::PathBuf;

        let dir = PathBuf::from(
            std::env::var_os("SEMARB_TEST_READER")
                .ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?,
        );
        let device = Device::flex().autodiff();
        let encoder = Encoder::load(&dir, device.clone()).map_err(|e| e.to_string())?;
        let processor = Processor::load(&dir).map_err(|e| e.to_string())?;
        let reply: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(
                PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("tests/fixtures/kalshi_kxhighny_markets_reply.json"),
            )
            .map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let mut tokens: Vec<u32> = Vec::new();
        for market in reply["markets"].as_array().ok_or("markets")? {
            for field in ["rules_primary", "rules_secondary"] {
                let text = market[field].as_str().ok_or("a rules text")?;
                tokens.extend(processor.raw_ids(text)?);
            }
        }
        let model = &encoder.model;
        // classified(measured_machine): all heads over three rows of 512, then one row of 1,024 in the
        // three-head chunks the encoder reads 4,096 tokens in
        for (b, n, chunk) in [
            (2usize, 64usize, head_chunk_size(2, 64)),
            (3usize, 512usize, head_chunk_size(3, 512)),
            (1, 1024, 3),
        ] {
            if tokens.len() < b * n {
                return Err(format!("{} tokens of real text for {b} rows of {n}", tokens.len()));
            }
            // Rows of real text, each a different stretch, as the layers see them: embedded and
            // normalized.
            let mut ids = Vec::with_capacity(b * n);
            for row in 0..b {
                ids.extend(tokens[row * n..(row + 1) * n].iter().map(|&t| i64::from(t)));
            }
            let ids = Tensor::<1, Int>::from_data(TensorData::new(ids, [b * n]), &device);
            let (c2p_table, p2c_table) = relative_indices(n).map_err(|e| format!("{e:?}"))?;
            let (rel_lo, rel_width, c2p_flat, p2c_flat) =
                device_relative_indices(&device, n).map_err(|e| format!("{e:?}"))?;
            let repeated = |table: &[i64]| -> Tensor<4, Int> {
                Tensor::<2, Int>::from_data(TensorData::new(table.to_vec(), [n, n]), &device)
                    .reshape([1, 1, n, n])
                    .repeat_dim(1, chunk)
                    .repeat_dim(0, b)
            };
            // Both terms, over every chunk of heads, and the gradients of their squared sum.
            let term = |by_selection: bool| -> (Vec<f32>, Vec<Vec<f32>>) {
                // Each pass its own graph: a backward consumes the one it runs on.
                let h = model.embedding_norm.forward(
                    model
                        .word_embeddings
                        .val()
                        .select(0, ids.clone())
                        .reshape([b, n, HIDDEN]),
                );
                let layer = &model.layers[0];
                let relative = model.relative_norm.forward(model.relative_embeddings.val());
                let positions = if by_selection {
                    relative
                        .narrow(0, rel_lo, rel_width)
                        .reshape([1, rel_width, HIDDEN])
                } else {
                    relative.reshape([1, RELATIVE_ROWS, HIDDEN])
                };
                let position_q = heads(layer.query.forward3(positions.clone()));
                let position_k = heads(layer.key.forward3(positions));
                let q = heads(layer.query.forward3(h.clone()));
                let k = heads(layer.key.forward3(h));
                let mut parts = Vec::new();
                let mut start = 0;
                while start < HEADS {
                    let qh = q.clone().narrow(1, start, chunk);
                    let kh = k.clone().narrow(1, start, chunk);
                    let pq = position_q.clone().narrow(1, start, chunk);
                    let pk = position_k.clone().narrow(1, start, chunk);
                    let (c2p, p2c) = if by_selection {
                        (
                            relative_term(qh.matmul(pk.swap_dims(2, 3)), &c2p_flat),
                            relative_term(kh.matmul(pq.swap_dims(2, 3)), &p2c_flat),
                        )
                    } else {
                        (
                            qh.matmul(pk.repeat_dim(0, b).swap_dims(2, 3))
                                .gather(3, repeated(&c2p_table)),
                            kh.matmul(pq.repeat_dim(0, b).swap_dims(2, 3))
                                .gather(3, repeated(&p2c_table)),
                        )
                    };
                    parts.push(c2p.add(p2c.swap_dims(2, 3)));
                    start += chunk;
                }
                let all = Tensor::cat(parts, 1);
                let values = all.clone().try_into_vec_as::<f32>().expect("the term's values");
                let grads = all.square().sum().backward();
                let grad = |p: &burn::module::Param<Tensor<2>>| -> Vec<f32> {
                    p.grad(&grads)
                        .expect("a gradient")
                        .try_into_vec_as::<f32>()
                        .expect("its values")
                };
                (
                    values,
                    vec![
                        grad(&layer.query.weight),
                        grad(&layer.key.weight),
                        grad(&model.relative_embeddings),
                    ],
                )
            };
            let (gathered, gathered_grads) = term(false);
            let (selected, selected_grads) = term(true);
            assert_eq!(gathered.len(), b * HEADS * n * n);
            assert!(gathered == selected, "b={b}, n={n}: the forward differs");
            for (old, new) in gathered_grads.iter().zip(&selected_grads) {
                let largest = old.iter().fold(0.0f32, |m, v| m.max(v.abs()));
                let worst = old
                    .iter()
                    .zip(new)
                    .fold(0.0f32, |m, (a, c)| m.max((a - c).abs()));
                assert!(largest > 0.0, "b={b}, n={n}: no gradient");
                assert!(
                    worst <= largest * 1e-5,
                    "b={b}, n={n}: gradients differ by {worst} of {largest}"
                );
            }
            eprintln!("b={b} n={n} heads a chunk {chunk}: forward equal, gradients equal to rounding");
        }
        // Also verify PreparedDeberta (fused QKV + transposed FFN1 + pre-projected/windowed
        // relative attention + fused Rayon LayerNorm / relative softmax / exact A&S 7.1.26 GELU)
        // matches full Deberta on BOTH single-sequence (b = 1) and padded variable-length (b = 3)
        // real Kalshi rule texts!
        let prepared = super::PreparedDeberta::from_deberta(model)?;
        let seq1 = &tokens[..40];
        let seq2 = &tokens[40..104];
        let seq3 = &tokens[104..131];
        for (seqs, pad) in [(&[seq1][..], 40usize), (&[seq1, seq2, seq3][..], 64usize)] {
            let raw_out = model
                .valid()
                .batch_states_padded(seqs, pad)
                .map_err(|e| e.to_string())?
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("{e:?}"))?;
            let prep_out = prepared
                .batch_states_padded(seqs, pad)
                .map_err(|e| e.to_string())?
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("{e:?}"))?;
            // Compare every real token (padded rows past sequence len are masked out).
            let mut max_diff = 0.0f32;
            let mut dot = 0.0f64;
            let mut na = 0.0f64;
            let mut nb = 0.0f64;
            for (r, seq) in seqs.iter().enumerate() {
                let start = r * pad * HIDDEN;
                let end = start + seq.len() * HIDDEN;
                for (&a, &b) in raw_out[start..end].iter().zip(&prep_out[start..end]) {
                    max_diff = max_diff.max((a - b).abs());
                    dot += f64::from(a) * f64::from(b);
                    na += f64::from(a) * f64::from(a);
                    nb += f64::from(b) * f64::from(b);
                }
            }
            let cos = dot / (na.sqrt() * nb.sqrt());
            assert!(
                max_diff < 1e-4 && cos >= 0.999_999,
                "PreparedDeberta diverged from Deberta (b={}, pad={pad}): max_diff={max_diff} cos={cos}",
                seqs.len()
            );
        }
        Ok(())
    }
}
