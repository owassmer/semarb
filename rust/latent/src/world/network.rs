use super::epistemic::{max_pairwise_tv, Epistemic, ENSEMBLE_HEADS};
use super::history::{Neighbor, Text, F, TOUCH};
use super::memory::{Code, Recall, Weights, CODE};
use super::physical::{q_to_f64, P};
use super::readings::{combine_readings, tokens_digest, PooledReading, Store};
use super::survival::{self, SurvivalAnchor, SURVIVAL_RAW};
use super::tick;
use super::{
    Award, Estimate, Intervention, Law, MarginalAnchor, Measure, Native, Observation, Query,
    MEASURES, QUERY,
};
use crate::number::{count, count_of, float_of_usize, index_of, rational, NUMBER};
use crate::subject::SUBJECT_KINDS;
use burn::{
    module::{Module, Param},
    nn::{LayerNorm, LayerNormConfig, Linear, LinearConfig},
    prelude::*,
    tensor::{
        activation::{gelu, sigmoid, softmax},
        ElementConversion, IndexingUpdateOp, TensorData,
    },
};
use exact::num::Mag;
use reading::{
    encoder::{HIDDEN, MAX_LEN},
    governance::{precision_digest, PreparedReader, Reader},
    semantic::model::SemanticHeads,
};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    sync::Arc,
};

/// Architecture belongs to a fitted artifact. Neither the number of markets,
/// members in a query, observations, tokens, nor joint outcomes depends on it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Architecture {
    pub width: usize,
    pub heads: usize,
    pub blocks: usize,
    pub scales: usize,
    /// How many subjects recall finds for one observation, beside its declared links.
    pub neighbors: usize,
    /// How many inverted-file lists one recall reads (`NEIGHBORHOOD.md`).
    pub probes: usize,
    /// Width of the recall key and query (`NEIGHBORHOOD.md`).
    pub recall: usize,
}

impl Architecture {
    pub fn check(self) -> Result<(), String> {
        if self.heads == 0
            || self.blocks == 0
            || self.width == 0
            || self.scales == 0
            || self.recall == 0
            || self.probes == 0
            || !self.width.is_multiple_of(self.heads)
            || self
                .width
                .checked_mul(self.width)
                .and_then(|n| n.checked_mul(4))
                .is_none()
        {
            return Err("invalid transformer dimensions".into());
        }
        Ok(())
    }
}

impl Default for Architecture {
    fn default() -> Self {
        Self {
            width: 256,
            heads: 8,
            blocks: 4,
            scales: 6,
            neighbors: 64,
            probes: 8,
            recall: 32,
        }
    }
}

// classified(measured_machine): neighbor dynamic scalars (4 vol + 4 flow) + 5 flags (declared, has_code, ended, leg_pos, leg_neg)
const NEIGHBOR_EXTRAS: usize = 13;
/// A neighbour's context beside its physical state & innovations: signed age, volatility, flow, flags.
const NEIGHBOR_CONTEXT: usize = NUMBER + NEIGHBOR_EXTRAS;
// classified(measured_machine): edge-type table size: 1 null slot + SUBJECT_KINDS * 2 (declared) * 2 (ended) * 3 (leg_sign)
const EDGE_TYPES: usize = 1 + SUBJECT_KINDS * 12;
// classified(measured_machine): 3 elapsed-time attention-bias inputs [age_log_s, age_is_neg, has_code]
const TIME_BIAS_DIM: usize = 3;
// classified(measured_machine): 6 zero-initialized price/settlement residual head outputs
const SCALAR_HEAD_DIM: usize = 6;
// classified(measured_machine): 4 ensemble outputs [settle_logit_res, fill_empty_res, fill_partial_res, fill_whole_res]
const ENSEMBLE_SCALAR_DIM: usize = 4;
// classified(measured_machine): fallback 1-second tick volatility (0.25 ticks/sqrt(s)) when no prior moves observed
const DEFAULT_VOL_TICKS_1S: f32 = 0.25;
// classified(measured_machine): minimum horizon scale floor (0.05 ticks) for step-0 physics-anchored log_scale
const MIN_TICK_SCALE_BASE: f32 = 0.05;
// classified(measured_machine): minimum horizon seconds (1e-4 s) for sqrt(h) scaling
const MIN_HORIZON_S: f32 = 1e-4;
// classified(measured_machine): safe clamp on log_scale preventing exp overflow/underflow in f32
const LOG_SCALE_CLAMP: f32 = 15.0;
// classified(measured_machine): epsilon inside L2 norm of whitened readings preventing division by zero
const WHITEN_NORM_EPS: f32 = 1e-8;
// classified(measured_machine): minimum Student-t tail index (> 1.0) guaranteeing strictly finite first moment everywhere
const TAIL_DF_MIN: f32 = 1.05;
// classified(measured_machine): randomized prior weight scale factor for out-of-support ensemble diversity
const RANDOM_PRIOR_SCALE: f64 = 0.15;
// classified(measured_machine): probability clamp epsilon for unified joint marginal log-probs
const JOINT_PROB_EPS: f32 = 1e-7;

fn context_of(m: &Neighbor) -> [f32; NEIGHBOR_CONTEXT] {
    let mut context = [0.; NEIGHBOR_CONTEXT];
    context[0..NUMBER].copy_from_slice(&m.age);
    context[NUMBER..NUMBER + 4].copy_from_slice(&m.dynamics.vol);
    context[NUMBER + 4..NUMBER + 8].copy_from_slice(&m.dynamics.flow);
    context[NUMBER + 8] = f32::from(m.declared);
    context[NUMBER + 9] = f32::from(m.code.is_some());
    context[NUMBER + 10] = f32::from(m.ended);
    context[NUMBER + 11] = f32::from(m.leg_sign > 0);
    context[NUMBER + 12] = f32::from(m.leg_sign < 0);
    context
}

fn edge_type_of(m: &Neighbor) -> usize {
    let leg_bucket = if m.leg_sign > 0 {
        1
    } else if m.leg_sign < 0 {
        2
    } else {
        0
    };
    let declared_bit = usize::from(m.declared);
    let ended_bit = usize::from(m.ended);
    1 + ((m.kind * 2 + declared_bit) * 2 + ended_bit) * 3 + leg_bucket
}

pub(super) fn softplus<const D: usize>(x: Tensor<D>) -> Tensor<D> {
    x.clone().clamp_min(0.) + x.abs().neg().exp().log1p()
}

fn linear(input: usize, output: usize, device: &Device) -> Linear {
    LinearConfig::new(input, output).init(device)
}

/// A map with no offset, so an input that is absent (zero) contributes nothing.
fn proportional(input: usize, output: usize, device: &Device) -> Linear {
    LinearConfig::new(input, output).with_bias(false).init(device)
}

/// Zero-initialized linear layer (`CONSTITUTION.md` §4.2 residual adapters).
fn zero_linear(input: usize, output: usize, with_bias: bool, device: &Device) -> Linear {
    let mut layer = LinearConfig::new(input, output)
        .with_bias(with_bias)
        .init(device);
    layer.weight = Param::from_tensor(Tensor::zeros([input, output], device));
    if let Some(bias) = &mut layer.bias {
        *bias = Param::from_tensor(Tensor::zeros([output], device));
    }
    layer
}

/// Deterministic SplitMix64 PRNG for seeded orthonormal JL / recall base / randomized priors.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        // classified(measured_machine): SplitMix64 golden-ratio increment
        const INC: u64 = 0x9e37_79b9_7f4a_7c15;
        // classified(measured_machine): SplitMix64 mixing multiplier 1
        const M1: u64 = 0xbf58_476d_1ce4_e5b9;
        // classified(measured_machine): SplitMix64 mixing multiplier 2
        const M2: u64 = 0x94d0_49bb_1331_11eb;
        self.0 = self.0.wrapping_add(INC);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(M1);
        z = (z ^ (z >> 27)).wrapping_mul(M2);
        z ^ (z >> 31)
    }

    fn next_uniform(&mut self) -> f64 {
        // classified(wire_fact): 53-bit IEEE 754 mantissa denominator 2^-53
        const INV_2_53: f64 = 1.110_223_024_625_156_5e-16;
        let bits = self.next_u64() >> 11;
        // classified(wire_fact): 2^32 radix for exact u64 -> f64 conversion
        const RADIX32: f64 = 4_294_967_296.0;
        let hi = u32::try_from(bits >> 32).expect("21 bits fit");
        let lo = u32::try_from(bits & 0xFFFF_FFFF).expect("32 bits fit");
        ((f64::from(hi) * RADIX32 + f64::from(lo)) + 0.5) * INV_2_53
    }

    fn next_normal(&mut self) -> f64 {
        // classified(measured_machine): positive floor preventing log(0) in Box-Muller transform
        const MIN_U: f64 = 1e-15;
        let u1 = self.next_uniform().max(MIN_U);
        let u2 = self.next_uniform();
        (-2.0 * u1.ln()).sqrt() * (std::f64::consts::TAU * u2).cos()
    }
}

/// Deterministic seeded orthonormal matrix `[rows, cols]` (column-orthonormal `W^T W = I_cols`
/// when `rows >= cols`, or row-orthonormal `W W^T = I_rows` when `rows < cols`).
fn seeded_orthonormal(rows: usize, cols: usize, seed: u64) -> Vec<f32> {
    // classified(measured_machine): Gram-Schmidt norm floor preventing division by zero
    const MIN_NORM: f64 = 1e-12;
    let mut rng = SplitMix64(seed);
    if rows >= cols {
        let mut columns: Vec<Vec<f64>> = (0..cols)
            .map(|_| (0..rows).map(|_| rng.next_normal()).collect())
            .collect();
        // Modified Gram-Schmidt twice for full f64 orthogonality.
        for c in 0..cols {
            let (prev_cols, rest) = columns.split_at_mut(c);
            let col_c = &mut rest[0];
            for _pass in 0..2 {
                for prev in prev_cols.iter() {
                    let dot: f64 = col_c
                        .iter()
                        .zip(prev.iter())
                        .map(|(a, b)| a * b)
                        .sum();
                    for (x, &p) in col_c.iter_mut().zip(prev.iter()) {
                        *x -= dot * p;
                    }
                }
            }
            let norm = col_c
                .iter()
                .map(|x| x * x)
                .sum::<f64>()
                .sqrt()
                .max(MIN_NORM);
            for x in col_c.iter_mut() {
                *x /= norm;
            }
        }
        let mut out = vec![0.0f32; rows * cols];
        for r in 0..rows {
            for c in 0..cols {
                out[r * cols + c] = columns[c][r].elem::<f32>();
            }
        }
        out
    } else {
        let transposed = seeded_orthonormal(cols, rows, seed);
        let mut out = vec![0.0f32; rows * cols];
        for r in 0..rows {
            for c in 0..cols {
                out[r * cols + c] = transposed[c * rows + r];
            }
        }
        out
    }
}

fn seeded_prior_matrix(rows: usize, cols: usize, scale: f64, seed: u64) -> Vec<f32> {
    let mut rng = SplitMix64(seed);
    let inv_sqrt = scale / f64::from(float_of_usize(rows).sqrt()).max(1.0);
    (0..rows * cols)
        .map(|_| (rng.next_normal() * inv_sqrt).elem::<f32>())
        .collect()
}

fn norm(width: usize, device: &Device) -> LayerNorm {
    LayerNormConfig::new(width).init(device)
}

fn matrix<const N: usize>(rows: impl Iterator<Item = [f32; N]>, device: &Device) -> Tensor<2> {
    let data: Vec<f32> = rows.flatten().collect();
    let n = data.len() / N;
    Tensor::from_data(TensorData::new(data, [n, N]), device)
}

pub(super) fn floats<const D: usize>(x: Tensor<D>) -> Result<Vec<f32>, String> {
    let values = x
        .try_into_vec_as::<f32>()
        .map_err(|e| format!("tensor read: {e:?}"))?;
    if values.iter().any(|x| !x.is_finite()) {
        return Err("nonfinite prediction".into());
    }
    Ok(values)
}

#[derive(Module, Debug)]
struct Block {
    heads: usize,
    q: Linear,
    k: Linear,
    v: Linear,
    out: Linear,
    first: LayerNorm,
    second: LayerNorm,
    expand: Linear,
    contract: Linear,
}

impl Block {
    fn new(d: &Device, a: Architecture) -> Self {
        let width = a.width;
        let projection = || linear(width, width, d);
        Self {
            heads: a.heads,
            q: projection(),
            k: projection(),
            v: projection(),
            out: projection(),
            first: norm(width, d),
            second: norm(width, d),
            expand: linear(width, width * 4, d),
            contract: linear(width * 4, width, d),
        }
    }

    fn forward(&self, x: Tensor<3>) -> Tensor<3> {
        let [n, t, width] = x.dims();
        let dim = width / self.heads;
        let z = self.first.forward(x.clone());
        let project = |p: &Linear| {
            p.forward(z.clone())
                .reshape([n, t, self.heads, dim])
                .swap_dims(1, 2)
        };
        let scores = project(&self.q)
            .matmul(project(&self.k).swap_dims(2, 3))
            .div_scalar(float_of_usize(dim).sqrt());
        let context = softmax(scores, 3)
            .matmul(project(&self.v))
            .swap_dims(1, 2)
            .reshape([n, t, width]);
        let y = x + self.out.forward(context);
        y.clone()
            + self
                .contract
                .forward(gelu(self.expand.forward(self.second.forward(y))))
    }
}

// classified(measured_machine): window tokens a training step reads with the reader's gradient
const GRADIENT_TOKENS: usize = 512;

/// Compute exact associative `(max_logit: [U, 1], sum_exp: [U, 1], weighted_sum: [U, HIDDEN])`
/// sufficient statistics for each unique non-empty token sequence in `unique_tokens`.
fn pool_unique_triples(
    reader: &Reader,
    pool: &Linear,
    unique_tokens: &[&[u32]],
    device: &Device,
    gradient: Option<usize>,
) -> Result<(Tensor<2>, Tensor<2>, Tensor<2>), String> {
    let mut windows = Vec::<&[u32]>::new();
    let mut of_text = Vec::with_capacity(unique_tokens.len());
    for tokens in unique_tokens {
        let first = windows.len();
        windows.extend(tokens.chunks(MAX_LEN));
        of_text.push(first..windows.len());
    }
    let mut place = vec![None; windows.len()];
    let (mut maxima, mut sums, mut weighted) = (Vec::new(), Vec::new(), Vec::new());
    let mut made = 0;
    let mut take = |pool: &Linear, batch: reading::governance::Padded, of: &[usize]| {
        let states = if batch.states.dtype() != burn::tensor::DType::F32 {
            batch.states.cast(reading::governance::FloatDType::F32)
        } else {
            batch.states
        };
        let [rows, padded, _] = states.dims();
        let mut unread = vec![0f32; rows * padded];
        for (row, (window, len)) in batch.rows.iter().enumerate() {
            unread[row * padded + len..(row + 1) * padded].fill(f32::NEG_INFINITY);
            place[of[*window]] = Some(made + row);
        }
        made += rows;
        let on = states.device();
        let unread = Tensor::<3>::from_data(TensorData::new(unread, [rows, padded, 1]), &on);
        let logits = pool.forward(states.clone()) + unread;
        let largest = logits.clone().max_dim(1);
        let weights = (logits - largest.clone()).exp();
        [
            largest.reshape([rows, 1]),
            weights.clone().sum_dim(1).reshape([rows, 1]),
            (weights * states).sum_dim(1).reshape([rows, HIDDEN]),
        ]
    };
    let (taught, forward): (Vec<usize>, Vec<usize>) = (0..windows.len())
        .partition(|&w| gradient.is_none_or(|limit| windows[w].len() <= limit));
    let taught_windows: Vec<&[u32]> = taught.iter().map(|&w| windows[w]).collect();
    if !taught_windows.is_empty() {
        for batch in reader.states_padded(&taught_windows)? {
            let [largest, sum, sum_states] = take(pool, batch, &taught);
            maxima.push(largest);
            sums.push(sum);
            weighted.push(sum_states);
        }
    }
    if !forward.is_empty() {
        let (inner, inner_pool) = (reader.valid(), pool.valid());
        for &w in &forward {
            for batch in inner.states_padded(&[windows[w]])? {
                let rows = batch.states.dims()[0];
                let constant = |t: Tensor<2>, width: usize| -> Result<Tensor<2>, String> {
                    Ok(Tensor::from_data(
                        TensorData::new(floats(t)?, [rows, width]),
                        device,
                    ))
                };
                let [largest, sum, sum_states] = take(&inner_pool, batch, &[w]);
                maxima.push(constant(largest, 1)?);
                sums.push(constant(sum, 1)?);
                weighted.push(constant(sum_states, HIDDEN)?);
            }
        }
    }
    let (maxima, sums, weighted) = (
        Tensor::cat(maxima, 0),
        Tensor::cat(sums, 0),
        Tensor::cat(weighted, 0),
    );
    let rows_of = |range: &std::ops::Range<usize>| -> Result<Vec<i64>, String> {
        range
            .clone()
            .map(|w| {
                place[w]
                    .map(index_of)
                    .ok_or_else(|| "a window that was not read".to_owned())
            })
            .collect()
    };
    let select = |t: &Tensor<2>, at: Vec<i64>| {
        let len = at.len();
        t.clone().select(
            0,
            Tensor::<1, Int>::from_data(TensorData::new(at, [len]), device),
        )
    };
    let mut text_max = Vec::with_capacity(of_text.len());
    let mut text_sum = Vec::with_capacity(of_text.len());
    let mut text_ws = Vec::with_capacity(of_text.len());
    for range in &of_text {
        let at = rows_of(range)?;
        if at.len() == 1 {
            text_max.push(select(&maxima, at.clone()));
            text_sum.push(select(&sums, at.clone()));
            text_ws.push(select(&weighted, at));
            continue;
        }
        let m = select(&maxima, at.clone());
        let top = m.clone().max_dim(0);
        let scale = (m - top.clone()).exp();
        let z = (select(&sums, at.clone()) * scale.clone()).sum_dim(0);
        let v = (select(&weighted, at) * scale).sum_dim(0);
        text_max.push(top);
        text_sum.push(z);
        text_ws.push(v);
    }
    Ok((
        Tensor::cat(text_max, 0),
        Tensor::cat(text_sum, 0),
        Tensor::cat(text_ws, 0),
    ))
}

/// Pillar 2: Exact attention-weighted global log-sum-exp softmax pooling across ALL tokens of ALL
/// passages in each group (`[groups, HIDDEN]`). Zero document averaging; permutation-invariant;
/// associative; boilerplate passages automatically receive negligible weight.
fn pool_texts(
    reader: &Reader,
    pool: &Linear,
    groups: &[&[Text]],
    device: &Device,
    gradient: Option<usize>,
) -> Result<Tensor<2>, String> {
    let mut index = BTreeMap::<[u8; 32], usize>::new();
    let mut unique_tokens = Vec::<&[u32]>::new();
    for group in groups {
        for text in group.iter() {
            if text.tokens.is_empty() {
                continue;
            }
            if let std::collections::btree_map::Entry::Vacant(entry) = index.entry(text.key) {
                entry.insert(unique_tokens.len());
                unique_tokens.push(text.tokens.as_slice());
            }
        }
    }
    if unique_tokens.is_empty() {
        return Ok(Tensor::zeros([groups.len(), HIDDEN], device));
    }
    let (text_max, text_sum, text_ws) =
        pool_unique_triples(reader, pool, &unique_tokens, device, gradient)?;
    let select = |t: &Tensor<2>, at: Vec<i64>| {
        let len = at.len();
        t.clone().select(
            0,
            Tensor::<1, Int>::from_data(TensorData::new(at, [len]), device),
        )
    };
    let mut out = Vec::with_capacity(groups.len());
    for group in groups {
        let at: Vec<i64> = group
            .iter()
            .filter(|t| !t.tokens.is_empty())
            .map(|t| index_of(index[&t.key]))
            .collect();
        if at.is_empty() {
            out.push(Tensor::zeros([1, HIDDEN], device));
        } else if at.len() == 1 {
            out.push(select(&text_ws, at.clone()) / select(&text_sum, at));
        } else {
            let m = select(&text_max, at.clone());
            let top = m.clone().max_dim(0);
            let scale = (m - top).exp();
            let z = (select(&text_sum, at.clone()) * scale.clone()).sum_dim(0);
            let v = (select(&text_ws, at) * scale).sum_dim(0);
            out.push(v / z);
        }
    }
    Ok(Tensor::cat(out, 0))
}

/// Host whitening + L2 normalization matching `World::whiten_l2`.
fn whiten_l2_host(vec: &[f32; HIDDEN], mean: &[f32], inv_std: &[f32]) -> [f32; HIDDEN] {
    let raw_sq: f64 = vec.iter().map(|&x| f64::from(x) * f64::from(x)).sum();
    if raw_sq == 0.0 || !raw_sq.is_finite() {
        return [0.0f32; HIDDEN];
    }
    let mut w = [0.0f64; HIDDEN];
    let mut norm_sq = 0.0f64;
    for d in 0..HIDDEN {
        let v = (f64::from(vec[d]) - f64::from(mean[d])) * f64::from(inv_std[d]);
        w[d] = v;
        norm_sq += v * v;
    }
    let inv_norm = (norm_sq + f64::from(WHITEN_NORM_EPS)).sqrt().recip();
    let mut out = [0.0f32; HIDDEN];
    for d in 0..HIDDEN {
        out[d] = (w[d] * inv_norm).elem::<f32>();
    }
    out
}

/// Compute exact associative `(max_logit: [U, 1], sum_exp: [U, 1], weighted_sum: [U, HIDDEN])`
/// sufficient statistics for each unique non-empty token sequence in `unique_tokens` using a
/// pre-packed frozen-weight `PreparedReader` (zero autodiff tape, fused QKV, pre-projected
/// relative positions, and unpadded CPU lengths).
fn pool_unique_triples_prepared(
    reader: &PreparedReader,
    pool: &Linear,
    unique_tokens: &[&[u32]],
    device: &Device,
) -> Result<(Tensor<2>, Tensor<2>, Tensor<2>), String> {
    let mut windows = Vec::<&[u32]>::new();
    let mut of_text = Vec::with_capacity(unique_tokens.len());
    for tokens in unique_tokens {
        let first = windows.len();
        windows.extend(tokens.chunks(MAX_LEN));
        of_text.push(first..windows.len());
    }
    let mut place = vec![None; windows.len()];
    let (mut maxima, mut sums, mut weighted) = (Vec::new(), Vec::new(), Vec::new());
    let mut made = 0;
    for batch in reader.states_padded(&windows)? {
        let states = if batch.states.dtype() != burn::tensor::DType::F32 {
            batch.states.cast(reading::governance::FloatDType::F32)
        } else {
            batch.states
        };
        let [rows, padded, _] = states.dims();
        let mut unread = vec![0f32; rows * padded];
        for (row, (window, len)) in batch.rows.iter().enumerate() {
            unread[row * padded + len..(row + 1) * padded].fill(f32::NEG_INFINITY);
            place[*window] = Some(made + row);
        }
        made += rows;
        let on = states.device();
        let unread = Tensor::<3>::from_data(TensorData::new(unread, [rows, padded, 1]), &on);
        let logits = pool.forward(states.clone()) + unread;
        let largest = logits.clone().max_dim(1);
        let weights = (logits - largest.clone()).exp();
        maxima.push(largest.reshape([rows, 1]));
        sums.push(weights.clone().sum_dim(1).reshape([rows, 1]));
        weighted.push((weights * states).sum_dim(1).reshape([rows, HIDDEN]));
    }
    let (maxima, sums, weighted) = (
        Tensor::cat(maxima, 0),
        Tensor::cat(sums, 0),
        Tensor::cat(weighted, 0),
    );
    let select = |t: &Tensor<2>, at: Vec<i64>| {
        let len = at.len();
        t.clone().select(
            0,
            Tensor::<1, Int>::from_data(TensorData::new(at, [len]), device),
        )
    };
    let mut text_max = Vec::with_capacity(of_text.len());
    let mut text_sum = Vec::with_capacity(of_text.len());
    let mut text_ws = Vec::with_capacity(of_text.len());
    for range in &of_text {
        let at: Vec<i64> = range
            .clone()
            .map(|w| {
                place[w]
                    .map(index_of)
                    .ok_or_else(|| "a window that was not read".to_owned())
            })
            .collect::<Result<_, _>>()?;
        if at.len() == 1 {
            text_max.push(select(&maxima, at.clone()));
            text_sum.push(select(&sums, at.clone()));
            text_ws.push(select(&weighted, at));
            continue;
        }
        let m = select(&maxima, at.clone());
        let top = m.clone().max_dim(0);
        let scale = (m - top.clone()).exp();
        let z = (select(&sums, at.clone()) * scale.clone()).sum_dim(0);
        let v = (select(&weighted, at) * scale).sum_dim(0);
        text_max.push(top);
        text_sum.push(z);
        text_ws.push(v);
    }
    Ok((
        Tensor::cat(text_max, 0),
        Tensor::cat(text_sum, 0),
        Tensor::cat(text_ws, 0),
    ))
}

/// What codes a subject's statements: pre-packed non-autodiff precision-bound reader, pooling
/// head, associative reading cache (`PooledReading`), in-checkpoint whitening moments, and
/// orthonormal-initialized code map.
#[derive(Clone)]
pub struct Coder {
    reader: PreparedReader,
    pool: Linear,
    device: Device,
    held: Arc<std::sync::Mutex<Held>>,
    kept: Option<Arc<Store>>,
    reading_mean: Arc<Vec<f32>>,
    reading_inv_std: Arc<Vec<f32>>,
    code_map: Arc<Vec<f32>>,
}

struct Unread<'a> {
    key: [u8; 32],
    text: &'a Text,
    tokens: Option<[u8; 32]>,
}

#[derive(Default)]
struct Held {
    readings: BTreeMap<[u8; 32], Arc<PooledReading>>,
    read: u64,
    found: u64,
}

impl Coder {
    pub fn counts(&self) -> (u64, u64) {
        let held = match self.held.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        (held.read, held.found)
    }

    pub fn kept_under(&self) -> Option<[u8; 32]> {
        self.kept.as_ref().map(|kept| *kept.coder())
    }

    fn read_triples(&self, texts: &[&Text]) -> Result<Vec<PooledReading>, String> {
        let token_slices: Vec<&[u32]> = texts.iter().map(|t| t.tokens.as_slice()).collect();
        let (max_t, sum_t, ws_t) =
            pool_unique_triples_prepared(&self.reader, &self.pool, &token_slices, &self.device)?;
        let max_v = floats(max_t)?;
        let sum_v = floats(sum_t)?;
        let ws_v = floats(ws_t)?;
        let (ws_rows, rest) = ws_v.as_chunks::<HIDDEN>();
        if !rest.is_empty()
            || max_v.len() != texts.len()
            || sum_v.len() != texts.len()
            || ws_rows.len() != texts.len()
        {
            return Err("pooled reading triples of the wrong shape".into());
        }
        Ok(max_v
            .into_iter()
            .zip(sum_v)
            .zip(ws_rows)
            .map(|((max_logit, sum_exp), &weighted_sum)| PooledReading {
                max_logit,
                sum_exp,
                weighted_sum,
            })
            .collect())
    }

    /// Each group's exact global-softmax pooled hidden vector (`[groups, HIDDEN]` row-major).
    pub(super) fn means(&self, groups: &[&[Text]]) -> Result<Vec<f32>, String> {
        let mut held = match self.held.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        let mut fresh: BTreeMap<[u8; 32], &Text> = BTreeMap::new();
        for group in groups {
            for text in group.iter().filter(|text| !text.tokens.is_empty()) {
                if !held.readings.contains_key(&text.key) {
                    fresh.entry(text.key).or_insert(text);
                }
            }
        }
        let mut unread: Vec<Unread> = Vec::new();
        for (key, text) in fresh {
            match &self.kept {
                Some(kept) => {
                    let tokens = tokens_digest(text);
                    match kept.get(&tokens)? {
                        Some(reading) => {
                            held.readings.insert(key, Arc::new(reading));
                            held.found += 1;
                        }
                        None => unread.push(Unread {
                            key,
                            text,
                            tokens: Some(tokens),
                        }),
                    }
                }
                None => unread.push(Unread {
                    key,
                    text,
                    tokens: None,
                }),
            }
        }
        if !unread.is_empty() {
            unread.sort_by_key(|u| u.text.tokens.len());
            let is_cuda = super::is_cuda_device(&self.device);
            let mut rest = unread.as_slice();
            while !rest.is_empty() {
                let take = coding_microbatch_span(rest, |u| u.text.tokens.len(), is_cuda, SWEEP_TOKENS);
                let (slice, after) = rest.split_at(take);
                let texts: Vec<&Text> = slice.iter().map(|u| u.text).collect();
                let triples = self.read_triples(&texts)?;
                for (u, triple) in slice.iter().zip(triples) {
                    let reading = match (&self.kept, &u.tokens) {
                        (Some(kept), Some(tokens)) => kept.put(tokens, &triple)?,
                        (None, None) => triple,
                        (Some(_), None) | (None, Some(_)) => {
                            return Err("a reading without its tokens".into())
                        }
                    };
                    held.readings.insert(u.key, Arc::new(reading));
                }
                held.read += u64::try_from(slice.len()).map_err(|_| "a count of texts")?;
                rest = after;
            }
        }
        let mut out = Vec::with_capacity(groups.len() * HIDDEN);
        for group in groups {
            let mut refs: Vec<&PooledReading> = Vec::new();
            for text in group.iter().filter(|t| !t.tokens.is_empty()) {
                let r = held
                    .readings
                    .get(&text.key)
                    .ok_or("a text that was not read")?;
                refs.push(r.as_ref());
            }
            out.extend_from_slice(&combine_readings(&refs));
        }
        drop(held);
        Ok(out)
    }

    /// Each group's whitened, L2-normalized, orthonormal-projected text code (`CODE = 64`).
    pub fn codes(&self, groups: &[&[Text]]) -> Result<Vec<Code>, String> {
        let means = self.means(groups)?;
        let (rows, rest) = means.as_chunks::<HIDDEN>();
        if !rest.is_empty() || rows.len() != groups.len() {
            return Err("means of the wrong width".into());
        }
        let (map, rest) = self.code_map.as_chunks::<CODE>();
        if !rest.is_empty() || map.len() != HIDDEN {
            return Err("a code map of the wrong shape".into());
        }
        Ok(rows
            .iter()
            .map(|raw| {
                let whitened = whiten_l2_host(raw, &self.reading_mean, &self.reading_inv_std);
                let mut code = [0f32; CODE];
                for (x, column) in whitened.iter().zip(map) {
                    if *x == 0.0 {
                        continue;
                    }
                    for (slot, w) in code.iter_mut().zip(column) {
                        *slot += x * w;
                    }
                }
                // L2-normalize the projected 64-d code (preserving exact zero for empty texts)
                // so step-0 orthonormal recall operates in true cosine [-1, 1] rather than shrinking
                // expected squared norm by CODE / HIDDEN (1/12).
                let norm_sq: f64 = code.iter().map(|&v| f64::from(v) * f64::from(v)).sum();
                if norm_sq > 0.0 {
                    let inv_norm = (norm_sq + f64::from(WHITEN_NORM_EPS)).sqrt().recip();
                    for slot in &mut code {
                        *slot = (f64::from(*slot) * inv_norm).elem::<f32>();
                    }
                }
                code
            })
            .collect())
    }

    pub fn keep(&self, texts: &[Text]) -> Result<Kept, String> {
        self.keep_in(texts, SWEEP_TOKENS)
    }

    fn keep_in(&self, texts: &[Text], call: usize) -> Result<Kept, String> {
        let kept = self
            .kept
            .as_ref()
            .ok_or("a sweep with nowhere to keep its readings")?;
        let mut done = Kept::default();
        let mut met: BTreeSet<[u8; 32]> = BTreeSet::new();
        let mut fresh: Vec<([u8; 32], &Text)> = Vec::new();
        for text in texts.iter().filter(|text| !text.tokens.is_empty()) {
            let tokens = tokens_digest(text);
            if !met.insert(tokens) {
                continue;
            }
            if kept.holds(&tokens) {
                done.found += 1;
            } else {
                fresh.push((tokens, text));
            }
        }
        fresh.sort_by_key(|(_, text)| text.tokens.len());
        let is_cuda = super::is_cuda_device(&self.device);
        let mut rest = fresh.as_slice();
        while !rest.is_empty() {
            let take = coding_microbatch_span(rest, |(_, t)| t.tokens.len(), is_cuda, call);
            let (slice, after) = rest.split_at(take);
            let tokens: usize = slice.iter().map(|(_, t)| t.tokens.len()).sum();
            let refs: Vec<&Text> = slice.iter().map(|(_, t)| *t).collect();
            let triples = self.read_triples(&refs)?;
            for ((digest, _), triple) in slice.iter().zip(&triples) {
                kept.put(digest, triple)?;
            }
            done.read += u64::try_from(slice.len()).map_err(|_| "a count of texts")?;
            done.tokens += u64::try_from(tokens).map_err(|_| "a count of tokens")?;
            rest = after;
        }
        Ok(done)
    }
}

// classified(measured_machine): tokens of texts read in one pooling call of a GPU sweep
pub const SWEEP_TOKENS: usize = 1 << 17;
// classified(measured_machine): maximum texts per CPU DeBERTa micro-batch keeping transient attention tensors < 25 MiB on 8 GiB hosts
const CPU_CODING_MAX_TEXTS: usize = 8;
// classified(measured_machine): maximum padded token area (batch * max_len) per CPU DeBERTa micro-batch preventing O(B*L^2) swap spikes
const CPU_CODING_MAX_PADDED_TOKENS: usize = 1_024;

/// Choose the next length-sorted micro-batch size for `Coder::means` / `Coder::keep_in`.
/// On CUDA accelerators, fills up to `token_budget` for high tensor-core occupancy; on CPU,
/// bounds both batch size and `batch * max_len` padded area so mixed short+long rulebooks never
/// allocate multi-gigabyte `O(B * L^2)` attention matrices on 8 GiB hosts.
fn coding_microbatch_span<T>(
    sorted: &[T],
    len_of: impl Fn(&T) -> usize,
    is_cuda: bool,
    token_budget: usize,
) -> usize {
    if sorted.is_empty() {
        return 0;
    }
    let mut take = 0usize;
    let mut raw_tokens = 0usize;
    for item in sorted {
        let n = len_of(item);
        if take > 0 {
            if is_cuda {
                if raw_tokens + n > token_budget {
                    break;
                }
            } else {
                let next_take = take + 1;
                let padded_area = next_take.checked_mul(n);
                if next_take > CPU_CODING_MAX_TEXTS
                    || padded_area.is_none_or(|area| area > CPU_CODING_MAX_PADDED_TOKENS)
                {
                    break;
                }
            }
        }
        raw_tokens += n;
        take += 1;
    }
    take
}

#[derive(Default, Clone, Copy, Debug)]
pub struct Kept {
    pub found: u64,
    pub read: u64,
    pub tokens: u64,
}

impl std::ops::AddAssign for Kept {
    fn add_assign(&mut self, other: Self) {
        self.found += other.found;
        self.read += other.read;
        self.tokens += other.tokens;
    }
}

/// Cross-attention from a row's own tokens to its neighbours, with learned edge-type &
/// elapsed-time attention biases (`CONSTITUTION.md` §5.1) plus recall-score coupling.
#[derive(Module, Debug)]
struct Cross {
    heads: usize,
    q: Linear,
    k: Linear,
    v: Linear,
    out: Linear,
    rows: LayerNorm,
    neighbors: LayerNorm,
    second: LayerNorm,
    expand: Linear,
    contract: Linear,
    /// Per edge type `[EDGE_TYPES, heads]` learned attention logit bias (zero-initialized).
    edge_bias: Param<Tensor<2>>,
    /// Elapsed-time attention logit bias `[3 -> heads]` over `[age_log_s, age_is_neg, has_code]`.
    time_bias: Linear,
}

impl Cross {
    fn new(d: &Device, a: Architecture) -> Self {
        let width = a.width;
        let projection = || linear(width, width, d);
        Self {
            heads: a.heads,
            q: projection(),
            k: projection(),
            v: projection(),
            out: projection(),
            rows: norm(width, d),
            neighbors: norm(width, d),
            second: norm(width, d),
            expand: linear(width, width * 4, d),
            contract: linear(width * 4, width, d),
            edge_bias: Param::from_tensor(Tensor::zeros([EDGE_TYPES, a.heads], d)),
            time_bias: zero_linear(TIME_BIAS_DIM, a.heads, false, d),
        }
    }

    /// `x`: `[n, t, width]`; `m`: `[n, slots, width]`; `recall_bias`: `[n, slots]`;
    /// `edge_time_bias`: `[n, slots, heads]`.
    fn forward(
        &self,
        x: Tensor<3>,
        m: Tensor<3>,
        recall_bias: Tensor<2>,
        edge_time_bias: Tensor<3>,
    ) -> Tensor<3> {
        let [n, t, width] = x.dims();
        let slots = m.dims()[1];
        let dim = width / self.heads;
        let zx = self.rows.forward(x.clone());
        let zm = self.neighbors.forward(m);
        let q = self
            .q
            .forward(zx)
            .reshape([n, t, self.heads, dim])
            .swap_dims(1, 2);
        let split = |p: &Linear| {
            p.forward(zm.clone())
                .reshape([n, slots, self.heads, dim])
                .swap_dims(1, 2)
        };
        let et_bias = edge_time_bias
            .swap_dims(1, 2)
            .reshape([n, self.heads, 1, slots]);
        let scores = q
            .matmul(split(&self.k).swap_dims(2, 3))
            .div_scalar(float_of_usize(dim).sqrt())
            + recall_bias.reshape([n, 1, 1, slots])
            + et_bias;
        let context = softmax(scores, 3)
            .matmul(split(&self.v))
            .swap_dims(1, 2)
            .reshape([n, t, width]);
        let y = x + self.out.forward(context);
        y.clone()
            + self
                .contract
                .forward(gelu(self.expand.forward(self.second.forward(y))))
    }
}

/// Lightweight randomized-prior residual head replica (`Osband et al.`) for Pillar 6 epistemic
/// disagreement (`head_tv_spread`) over shared latent features `h.detach()`.
#[derive(Module, Debug)]
struct RandomizedHead {
    trainable: Linear,
    /// Fixed seeded randomized prior weights (`detached` in forward so it never takes gradients).
    prior: Param<Tensor<2>>,
}

impl RandomizedHead {
    fn new(input: usize, output: usize, seed: u64, d: &Device) -> Self {
        let prior_vals = seeded_prior_matrix(input, output, RANDOM_PRIOR_SCALE, seed);
        Self {
            trainable: zero_linear(input, output, true, d),
            prior: Param::from_tensor(Tensor::from_data(
                TensorData::new(prior_vals, [input, output]),
                d,
            )),
        }
    }

    fn forward(&self, h_detached: Tensor<2>) -> Tensor<2> {
        let prior = h_detached.clone().matmul(self.prior.val().detach());
        self.trainable.forward(h_detached) + prior
    }
}

/// Raw head outputs from `World::forward_heads` used by both training (`train.rs`) and inference.
pub(super) struct HeadOutputs {
    /// `[n, 5]`: `[0]` location, `[1]` physics-anchored log_scale, `[2]` anchored settlement odds,
    /// `[3]` tail index alpha (>0), `[4]` stays hurdle logit.
    pub scalar: Tensor<2>,
    /// `[n, SURVIVAL_RAW]`: raw competing-risks survival parameters.
    pub survival_raw: Tensor<2>,
    /// Physical survival anchors for each query row.
    pub survival_anchors: Vec<SurvivalAnchor>,
    /// Detached combined hidden representation `[n, width]` feeding the `M = 5` ensemble heads.
    pub combined_detached: Tensor<2>,
}

#[derive(Module, Debug)]
pub(super) struct World {
    pub reader: Reader,
    pub semantic: SemanticHeads,
    pub(super) pool: Linear,
    /// Pillar 2: In-checkpoint whitening parameters `(mean, inv_std)` over DeBERTa hidden space.
    reading_mean: Param<Tensor<1>>,
    reading_inv_std: Param<Tensor<1>>,
    text: Linear,
    /// Continuous-time RTRL filter decay parameters (`lambda_k = softplus(log_rates[k]) + eps`).
    log_rates: Param<Tensor<1>>,
    /// Event-index RTRL filter decay parameter (`lambda_ev = softplus(log_event_rate) + eps`).
    log_event_rate: Param<Tensor<1>>,
    /// Per-measure base tail index parameters (`alpha = softplus(tail_df[m] + res) + eps`).
    tail_df: Param<Tensor<1>>,
    /// Factored orthogonal physical channel projections:
    /// `[0]` latest (`P`), `[1..1+scales]` filtered (`P`), `[1+scales..1+2*scales]` filtered_std (`P`),
    /// `[1+2*scales]` event_filtered (`P`), `[2+2*scales]` event_filtered_std (`P`).
    phys_channels: Vec<Linear>,
    decl_channel: Linear,
    neighbor_kind: Param<Tensor<2>>,
    neighbor_features: Vec<Linear>,
    neighbor_innov_fast: Linear,
    neighbor_innov_med: Linear,
    neighbor_innov_slow: Linear,
    neighbor_context: Linear,
    null_neighbor: Param<Tensor<2>>,
    /// Zero-initialized physical-state recall maps (so step-0 recall is pure isotropic text cosine).
    recall_key: Vec<Linear>,
    recall_query: Linear,
    /// Orthonormal JL projection `HIDDEN -> CODE`.
    text_code: Linear,
    code_token: Linear,
    /// Shared orthonormal recall text base `P_0: [CODE, recall]`.
    recall_base: Param<Tensor<2>>,
    /// Zero-initialized per-kind residual text recall maps (`Delta W_{k,j}`) and query residual (`Delta W_q`).
    recall_key_text_delta: Vec<Linear>,
    recall_query_text_delta: Linear,
    cross: Cross,
    touch: Linear,
    blocks: Vec<Block>,
    norm: LayerNorm,
    intervention: Linear,
    query: Linear,
    combine: Linear,
    /// Zero-initialized residual head for price & settlement coordinates (`SCALAR_HEAD_DIM = 6`).
    price_settle_head: Linear,
    /// Zero-initialized residual head for continuous-time monotone survival fills (`SURVIVAL_RAW = 29`).
    survival_head: Linear,
    award: Linear,
    term: Linear,
    member: Linear,
    joint: Linear,
    /// Zero-initialized joint interaction energy `psi_theta` (`width -> 1`).
    energy: Linear,
    /// Pillar 6: `M = 5` lightweight randomized-prior residual heads for scalar/fill & joint spread.
    ensemble_scalar: Vec<RandomizedHead>,
    ensemble_joint: Vec<RandomizedHead>,
}

// classified(measured_machine): the seed every network is drawn from
const DRAWN_FROM: u64 = 0x7a73_7461_7277_6f72;
// classified(measured_machine): domain-separated seed offset for orthonormal JL text_code
const SEED_TEXT_CODE: u64 = 0x51a0_0001_7a73_7461;
// classified(measured_machine): domain-separated seed offset for shared orthonormal recall base P_0
const SEED_RECALL_BASE: u64 = 0x51a0_0002_7a73_7461;
// classified(measured_machine): domain-separated seed base for randomized-prior ensemble heads
const SEED_ENSEMBLE_BASE: u64 = 0x51a0_1000_7a73_7461;

static DRAWING: std::sync::Mutex<()> = std::sync::Mutex::new(());

struct Digesting {
    hash: Sha256,
    fault: Option<String>,
}

struct Drawing;
impl burn::module::ModuleVisitor for Drawing {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        let _drawn = param.val();
    }
}

impl burn::module::ModuleVisitor for Digesting {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        if self.fault.is_some() {
            return;
        }
        let tensor = param.val();
        for dim in tensor.dims() {
            match u64::try_from(dim) {
                Ok(dim) => self.hash.update(dim.to_le_bytes()),
                Err(_) => {
                    self.fault = Some("a dimension past 64 bits".into());
                    return;
                }
            }
        }
        match tensor.try_into_vec_as::<f32>() {
            Ok(values) => {
                let mut bytes = Vec::with_capacity(4 * values.len());
                for x in values {
                    bytes.extend_from_slice(&x.to_le_bytes());
                }
                self.hash.update(&bytes);
            }
            Err(e) => self.fault = Some(format!("tensor read: {e:?}")),
        }
    }
}

impl World {
    pub fn new(reader: Reader, d: &Device, a: Architecture) -> Result<Self, String> {
        let host = Device::flex().autodiff();
        // Probe reader hidden-space moments once deterministically before moving to target device.
        let (mean_vals, inv_std_vals) = reader.probe_hidden_moments()?;
        let drawn = {
            let _drawing = match DRAWING.lock() {
                Ok(held) => held,
                Err(poisoned) => poisoned.into_inner(),
            };
            host.seed(DRAWN_FROM);
            let drawn = Self::drawn(reader, mean_vals, inv_std_vals, &host, a);
            drawn.visit(&mut Drawing);
            drawn
        };
        Ok(drawn.fork(d))
    }

    fn drawn(
        reader: Reader,
        mean_vals: Vec<f32>,
        inv_std_vals: Vec<f32>,
        d: &Device,
        a: Architecture,
    ) -> Self {
        let width = a.width;
        let init_rates: Vec<f32> = (0..a.scales).map(|k| -2. * float_of_usize(k)).collect();
        let log_rates = Param::from_tensor(Tensor::from_data(
            TensorData::new(init_rates, [a.scales]),
            d,
        ));
        let log_event_rate = Param::from_tensor(Tensor::zeros([1], d));
        // classified(measured_machine): initial tail-df logit 2.0 -> alpha_0 = softplus(2.0) ~= 2.13 (finite mean, heavy tails, unconstrained over (0, inf))
        const TAIL_DF_INIT: f32 = 2.0;
        let tail_df = Param::from_tensor(Tensor::full([MEASURES], TAIL_DF_INIT, d));

        let reading_mean =
            Param::from_tensor(Tensor::from_data(TensorData::new(mean_vals, [HIDDEN]), d));
        let reading_inv_std = Param::from_tensor(Tensor::from_data(
            TensorData::new(inv_std_vals, [HIDDEN]),
            d,
        ));

        let mut text_code = proportional(HIDDEN, CODE, d);
        text_code.weight = Param::from_tensor(Tensor::from_data(
            TensorData::new(seeded_orthonormal(HIDDEN, CODE, SEED_TEXT_CODE), [HIDDEN, CODE]),
            d,
        ));
        let recall_base = Param::from_tensor(Tensor::from_data(
            TensorData::new(
                seeded_orthonormal(CODE, a.recall, SEED_RECALL_BASE),
                [CODE, a.recall],
            ),
            d,
        ));

        let ensemble_scalar = (0..ENSEMBLE_HEADS)
            .map(|m| {
                let seed = SEED_ENSEMBLE_BASE + u64::try_from(m).expect("small m");
                RandomizedHead::new(width, ENSEMBLE_SCALAR_DIM, seed, d)
            })
            .collect();
        let ensemble_joint = (0..ENSEMBLE_HEADS)
            .map(|m| {
                // classified(measured_machine): distinct seed domain for joint ensemble heads
                const JOINT_OFFSET: u64 = 100;
                let seed = SEED_ENSEMBLE_BASE + JOINT_OFFSET + u64::try_from(m).expect("small m");
                RandomizedHead::new(width, 1, seed, d)
            })
            .collect();

        Self {
            reader,
            semantic: SemanticHeads::new(d),
            pool: linear(HIDDEN, 1, d),
            reading_mean,
            reading_inv_std,
            text: linear(HIDDEN, width, d),
            log_rates,
            log_event_rate,
            tail_df,
            phys_channels: (0..3 + 2 * a.scales).map(|_| linear(P, width, d)).collect(),
            decl_channel: linear(F, width, d),
            neighbor_kind: Param::from_tensor(Tensor::zeros([SUBJECT_KINDS, width], d)),
            neighbor_features: (0..SUBJECT_KINDS).map(|_| linear(P, width, d)).collect(),
            neighbor_innov_fast: linear(P, width, d),
            neighbor_innov_med: linear(P, width, d),
            neighbor_innov_slow: linear(P, width, d),
            neighbor_context: linear(NEIGHBOR_CONTEXT, width, d),
            null_neighbor: Param::from_tensor(Tensor::zeros([1, width], d)),
            recall_key: (0..SUBJECT_KINDS)
                .map(|_| zero_linear(P, a.recall, true, d))
                .collect(),
            recall_query: zero_linear(P, a.recall, true, d),
            text_code,
            code_token: proportional(CODE, width, d),
            recall_base,
            recall_key_text_delta: (0..SUBJECT_KINDS)
                .map(|_| zero_linear(CODE, a.recall, false, d))
                .collect(),
            recall_query_text_delta: zero_linear(CODE, a.recall, false, d),
            cross: Cross::new(d, a),
            touch: linear(TOUCH, width, d),
            blocks: (0..a.blocks).map(|_| Block::new(d, a)).collect(),
            norm: norm(width, d),
            intervention: linear(F, width, d),
            query: linear(QUERY, width, d),
            combine: linear(2 * width, width, d),
            price_settle_head: zero_linear(width, SCALAR_HEAD_DIM, true, d),
            survival_head: zero_linear(width, SURVIVAL_RAW, true, d),
            award: linear(8, width, d),
            term: linear(4, width, d),
            member: linear(width * 2, width, d),
            joint: linear(width, width, d),
            energy: zero_linear(width, 1, true, d),
            ensemble_scalar,
            ensemble_joint,
        }
    }

    /// Update in-checkpoint whitening moments (e.g. from an initial unlabeled corpus pass).
    pub fn set_reading_moments(&mut self, mean: Vec<f32>, inv_std: Vec<f32>) -> Result<(), String> {
        if mean.len() != HIDDEN || inv_std.len() != HIDDEN {
            return Err("whitening moments width mismatch".into());
        }
        let d = self.device();
        self.reading_mean =
            Param::from_tensor(Tensor::from_data(TensorData::new(mean, [HIDDEN]), &d));
        self.reading_inv_std =
            Param::from_tensor(Tensor::from_data(TensorData::new(inv_std, [HIDDEN]), &d));
        Ok(())
    }

    /// Cast the frozen/inference `Reader` encoder to `dtype` (`F32` or `F16`) while keeping
    /// pooling, whitening, Transformer, survival, and Adam heads in `F32`.
    pub fn set_reader_dtype(&mut self, dtype: reading::governance::FloatDType) {
        self.reader = self.reader.clone().at(dtype);
    }

    /// Apply Loshchilov & Hutter decoupled weight decay (`theta *= factor`) strictly to trainable
    /// 2D weight matrices (`D == 2`), never decaying 1D biases, LayerNorm scales, whitening moments,
    /// RTRL decay rates, tail_df, orthonormal `recall_base`, embedding/bias tables, or fixed
    /// randomized ensemble priors (and never decaying `reader` when `decay_reader == false`).
    pub fn apply_decoupled_weight_decay(&mut self, factor: f32, decay_reader: bool) {
        use burn::module::{ModuleMapper, ModuleVisitor, ParamId};
        struct CollectIds(BTreeSet<ParamId>);
        impl ModuleVisitor for CollectIds {
            fn visit_float<const D: usize>(&mut self, p: &Param<Tensor<D>>) {
                self.0.insert(p.id);
            }
        }
        let mut skip = BTreeSet::new();
        skip.insert(self.recall_base.id);
        skip.insert(self.neighbor_kind.id);
        skip.insert(self.null_neighbor.id);
        skip.insert(self.cross.edge_bias.id);
        for head in &self.ensemble_scalar {
            skip.insert(head.prior.id);
        }
        for head in &self.ensemble_joint {
            skip.insert(head.prior.id);
        }
        if !decay_reader {
            let mut reader_ids = CollectIds(BTreeSet::new());
            self.reader.visit(&mut reader_ids);
            skip.extend(reader_ids.0);
        }
        struct DecayMatrices {
            factor: f32,
            skip: BTreeSet<ParamId>,
        }
        impl ModuleMapper for DecayMatrices {
            fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
                if D == 2 && !self.skip.contains(&param.id) {
                    let f = self.factor;
                    param.map(|t| {
                        let rg = t.is_require_grad();
                        Tensor::from_inner(t.inner().mul_scalar(f)).set_require_grad(rg)
                    })
                } else {
                    param
                }
            }
        }
        let mut mapper = DecayMatrices { factor, skip };
        *self = self.clone().map(&mut mapper);
    }

    /// Differentiable in-checkpoint whitening + L2 normalization (`[n, HIDDEN] -> [n, HIDDEN]`),
    /// preserving exact zero for empty-text rows.
    fn whiten_l2(&self, raw: Tensor<2>) -> Tensor<2> {
        let nonzero = raw
            .clone()
            .square()
            .sum_dim(1)
            .greater_scalar(0.0);
        let centered = raw - self.reading_mean.val().unsqueeze::<2>();
        let scaled = centered * self.reading_inv_std.val().unsqueeze::<2>();
        let norm = scaled
            .clone()
            .square()
            .sum_dim(1)
            .add_scalar(WHITEN_NORM_EPS)
            .sqrt();
        let unit = scaled / norm;
        let zeros = Tensor::zeros_like(&unit);
        zeros.mask_where(nonzero.expand(unit.dims()), unit)
    }

    /// Differentiable L2 normalization for projected `CODE`-dim text codes (`[n, CODE] -> [n, CODE]`),
    /// preserving exact zero for empty-text rows so recall operates in true cosine `[-1, 1]`.
    fn unit_code(&self, raw_code: Tensor<2>) -> Tensor<2> {
        let nonzero = raw_code
            .clone()
            .square()
            .sum_dim(1)
            .greater_scalar(0.0);
        let norm = raw_code
            .clone()
            .square()
            .sum_dim(1)
            .add_scalar(WHITEN_NORM_EPS)
            .sqrt();
        let unit = raw_code / norm;
        let zeros = Tensor::zeros_like(&unit);
        zeros.mask_where(nonzero.expand(unit.dims()), unit)
    }

    pub fn decay_rates(&self) -> Result<Vec<f32>, String> {
        floats(softplus(self.log_rates.val()).add_scalar(f32::EPSILON))
    }

    pub fn event_decay_rate(&self) -> Result<f32, String> {
        Ok(floats(softplus(self.log_event_rate.val()).add_scalar(f32::EPSILON))?[0])
    }

    pub fn tail_df_base(&self) -> Result<Vec<f32>, String> {
        floats(softplus(self.tail_df.val()).add_scalar(TAIL_DF_MIN))
    }

    fn device(&self) -> Device {
        self.text.weight.val().device()
    }

    /// Each row's neighbour tokens `[n, slots, width]`, recall scores `[n, slots]`, and
    /// learned edge-type + elapsed-time attention biases `[n, slots, heads]`.
    fn neighborhood(
        &self,
        rows: &[&Observation],
        statements: Option<Tensor<2>>,
    ) -> Result<(Tensor<3>, Tensor<2>, Tensor<3>), String> {
        let device = self.device();
        let width = self.text.weight.val().dims()[1];
        let dims = self.recall_query.weight.val().dims()[1];
        let heads = self.cross.heads;
        let n = rows.len();
        let all: Vec<(usize, &Neighbor)> = rows
            .iter()
            .enumerate()
            .flat_map(|(i, o)| o.neighbors.iter().map(move |m| (i, m)))
            .collect();
        let slots =
            (1 + rows.iter().map(|o| o.neighbors.len()).fold(0, usize::max)).next_power_of_two();
        let mut place = Vec::with_capacity(n * slots);
        let mut empty = Vec::with_capacity(n * slots);
        // classified(measured_machine): stacked rows begin with [0] null and [1] empty token
        let mut next = 2;
        for o in rows {
            place.push(0);
            empty.push(false);
            for slot in 1..slots {
                if slot <= o.neighbors.len() {
                    place.push(next);
                    next += 1;
                    empty.push(false);
                } else {
                    place.push(1);
                    empty.push(true);
                }
            }
        }
        let place = Tensor::<1, Int>::from_data(
            TensorData::new(place.into_iter().map(index_of).collect(), [n * slots]),
            &device,
        );
        let unseen = Tensor::<2>::from_data(
            TensorData::new(
                empty
                    .iter()
                    .map(|e| if *e { f32::NEG_INFINITY } else { 0. })
                    .collect(),
                [n, slots],
            ),
            &device,
        );
        let zero = Tensor::<2>::zeros([1, width], &device);
        let null_edge_bias = self.cross.edge_bias.val().narrow(0, 0, 1);
        let zero_head_bias = Tensor::<2>::zeros([1, heads], &device);
        if all.is_empty() {
            let stacked = Tensor::cat(vec![self.null_neighbor.val(), zero], 0);
            let tokens = stacked.select(0, place.clone()).reshape([n, slots, width]);
            let stacked_et = Tensor::cat(vec![null_edge_bias, zero_head_bias], 0);
            let et_bias = stacked_et.select(0, place).reshape([n, slots, heads]);
            return Ok((tokens, unseen, et_bias));
        }
        let count = all.len();
        let features = matrix(all.iter().map(|(_, m)| m.latest), &device);
        let innov_fast = matrix(all.iter().map(|(_, m)| m.dynamics.innov_fast), &device);
        let innov_med = matrix(all.iter().map(|(_, m)| m.dynamics.innov_med), &device);
        let innov_slow = matrix(all.iter().map(|(_, m)| m.dynamics.innov_slow), &device);
        let coded: Vec<(i64, Code)> = all
            .iter()
            .enumerate()
            .filter_map(|(j, (_, m))| m.code.map(|c| (index_of(j), c)))
            .collect();
        let mut codes = Tensor::<2>::zeros([count, CODE], &device);
        if !coded.is_empty() {
            let len = coded.len();
            let at = Tensor::<1, Int>::from_data(
                TensorData::new(coded.iter().map(|(j, _)| *j).collect(), [len]),
                &device,
            );
            codes = codes.select_assign(
                0,
                at,
                matrix(coded.iter().map(|(_, c)| *c), &device),
                IndexingUpdateOp::Assign,
            );
        }
        let mut projected = Tensor::<2>::zeros([count, width], &device);
        let mut keys = Tensor::<2>::zeros([count, dims], &device);
        let base_p0 = self.recall_base.val();
        for kind in 0..SUBJECT_KINDS {
            let at: Vec<i64> = all
                .iter()
                .enumerate()
                .filter(|(_, (_, m))| m.kind == kind)
                .map(|(j, _)| index_of(j))
                .collect();
            if at.is_empty() {
                continue;
            }
            let len = at.len();
            let at = Tensor::<1, Int>::from_data(TensorData::new(at, [len]), &device);
            let own = features.clone().select(0, at.clone());
            projected = projected.select_assign(
                0,
                at.clone(),
                self.neighbor_features[kind].forward(own.clone()),
                IndexingUpdateOp::Assign,
            );
            let text = codes.clone().select(0, at.clone());
            let key_text =
                text.clone().matmul(base_p0.clone()) + self.recall_key_text_delta[kind].forward(text);
            keys = keys.select_assign(
                0,
                at,
                self.recall_key[kind].forward(own) + key_text,
                IndexingUpdateOp::Assign,
            );
        }
        let kinds = Tensor::<1, Int>::from_data(
            TensorData::new(all.iter().map(|(_, m)| index_of(m.kind)).collect(), [count]),
            &device,
        );
        let context = matrix(all.iter().map(|(_, m)| context_of(m)), &device);
        let tokens = projected
            + self.neighbor_innov_fast.forward(innov_fast)
            + self.neighbor_innov_med.forward(innov_med)
            + self.neighbor_innov_slow.forward(innov_slow)
            + self.code_token.forward(codes)
            + self.neighbor_kind.val().select(0, kinds)
            + self.neighbor_context.forward(context);

        let own_whitened =
            self.whiten_l2(statements.ok_or("neighbours, and no reading of the rows' statements")?);
        let own_code = self.unit_code(self.text_code.forward(own_whitened));
        let q_text =
            own_code.clone().matmul(base_p0) + self.recall_query_text_delta.forward(own_code);
        let queries = self
            .recall_query
            .forward(matrix(rows.iter().map(|o| *o.latest), &device))
            + q_text;
        let owner = Tensor::<1, Int>::from_data(
            TensorData::new(all.iter().map(|(i, _)| index_of(*i)).collect(), [count]),
            &device,
        );
        let scores = (queries.select(0, owner) * keys)
            .sum_dim(1)
            .div_scalar(float_of_usize(dims).sqrt());

        // Edge-type + elapsed-time biases `[count, heads]`
        let edge_ids = Tensor::<1, Int>::from_data(
            TensorData::new(
                all.iter()
                    .map(|(_, m)| index_of(edge_type_of(m)))
                    .collect(),
                [count],
            ),
            &device,
        );
        let time_feats = matrix(
            all.iter()
                .map(|(_, m)| [m.age_log_s, m.age_is_neg, f32::from(m.code.is_some())]),
            &device,
        );
        let neighbor_et_bias = self.cross.edge_bias.val().select(0, edge_ids)
            + self.cross.time_bias.forward(time_feats);

        let stacked = Tensor::cat(vec![self.null_neighbor.val(), zero, tokens], 0);
        let tokens = stacked.select(0, place.clone()).reshape([n, slots, width]);
        // classified(measured_machine): null and empty tokens carry zero recall score before mask
        let scored = Tensor::cat(vec![Tensor::<2>::zeros([2, 1], &device), scores], 0)
            .select(0, place.clone())
            .reshape([n, slots]);
        let stacked_et = Tensor::cat(
            vec![null_edge_bias, zero_head_bias, neighbor_et_bias],
            0,
        );
        let et_bias = stacked_et.select(0, place).reshape([n, slots, heads]);
        Ok((tokens, scored + unseen, et_bias))
    }

    /// Export fused linear recall maps (`W_text = P_0 + Delta W`) for `memory.rs` with zero
    /// per-step rekeying cost.
    pub fn recall(&self, neighbors: usize, probes: usize) -> Result<Recall, String> {
        let map = |l: &Linear| -> Result<Weights, String> {
            let bias = match &l.bias {
                Some(bias) => Some(floats(bias.val())?),
                None => None,
            };
            Ok((floats(l.weight.val())?, bias))
        };
        let base_p0 = self.recall_base.val();
        let fused_text = |delta: &Linear| -> Result<Weights, String> {
            let w = floats(base_p0.clone() + delta.weight.val())?;
            Ok((w, None))
        };
        Recall::new(
            neighbors,
            probes,
            self.recall_query.weight.val().dims()[1],
            self.recall_key.iter().map(map).collect::<Result<_, _>>()?,
            self.recall_key_text_delta
                .iter()
                .map(fused_text)
                .collect::<Result<_, _>>()?,
            map(&self.recall_query)?,
            fused_text(&self.recall_query_text_delta)?,
        )
    }

    /// Precision-bound whitened coder (`readings.rs` Format 2).
    pub fn coder(&self, kept: Option<&Path>) -> Result<Coder, String> {
        let kept = match kept {
            Some(root) => {
                let mut digesting = Digesting {
                    hash: Sha256::new(),
                    fault: None,
                };
                digesting.hash.update(b"zstar coder v2\0");
                self.reader.visit(&mut digesting);
                self.pool.visit(&mut digesting);
                if let Some(fault) = digesting.fault {
                    return Err(fault);
                }
                let raw_digest: [u8; 32] = digesting.hash.finalize().into();
                let dtype = self.reader.dtype()?;
                let bound = precision_digest(raw_digest, dtype);
                Some(Arc::new(Store::open(root, bound)?))
            }
            None => None,
        };
        let reading_mean = floats(self.reading_mean.val())?;
        let reading_inv_std = floats(self.reading_inv_std.val())?;
        let code_map = floats(self.text_code.weight.val())?;
        if reading_mean.len() != HIDDEN
            || reading_inv_std.len() != HIDDEN
            || code_map.len() != HIDDEN * CODE
        {
            return Err("whitening or code map of the wrong shape".into());
        }
        let pool = self.pool.valid();
        let device = pool.weight.val().device();
        Ok(Coder {
            reader: self.reader.prepare_inference()?,
            pool,
            device,
            held: Arc::default(),
            kept,
            reading_mean: Arc::new(reading_mean),
            reading_inv_std: Arc::new(reading_inv_std),
            code_map: Arc::new(code_map),
        })
    }

    pub fn state(&self, rows: &[&Observation]) -> Result<Tensor<2>, String> {
        self.state_with(rows, None)
    }

    pub fn state_with(
        &self,
        rows: &[&Observation],
        fixed: Option<&Coder>,
    ) -> Result<Tensor<2>, String> {
        if rows.is_empty() {
            return Err("empty state batch".into());
        }
        let device = self.device();
        let n = rows.len();
        let scales = self.log_rates.val().dims()[0];
        if rows.iter().any(|o| {
            o.filtered.len() != scales
                || o.filtered_std.len() != scales
                || o.filtered_grad.len() != scales
                || o.filter_rates.len() != scales
        }) {
            return Err("observation filter scale count mismatch".into());
        }
        let rates = softplus(self.log_rates.val()).add_scalar(f32::EPSILON);
        let event_rate = softplus(self.log_event_rate.val()).add_scalar(f32::EPSILON);
        let mut tokens = Vec::with_capacity(6 + 2 * scales);
        tokens.push(self.phys_channels[0].forward(matrix(rows.iter().map(|o| *o.latest), &device)));
        tokens.push(self.decl_channel.forward(matrix(rows.iter().map(|o| *o.declaration), &device)));
        // Continuous-time multi-scale RTRL transport (1st moment) + realized 2nd-moment std.
        for k in 0..scales {
            let s_cut = matrix(rows.iter().map(|o| o.filtered[k]), &device);
            let g_cut = matrix(rows.iter().map(|o| o.filtered_grad[k]), &device);
            let r_cut = Tensor::<2>::from_data(
                TensorData::new(rows.iter().map(|o| o.filter_rates[k]).collect(), [n, 1]),
                &device,
            );
            let r_now = rates.clone().narrow(0, k, 1).unsqueeze::<2>();
            let s_diff = s_cut + g_cut * (r_now - r_cut);
            tokens.push(self.phys_channels[1 + k].forward(s_diff));
            let std_k = matrix(rows.iter().map(|o| o.filtered_std[k]), &device);
            tokens.push(self.phys_channels[1 + scales + k].forward(std_k));
        }
        // Event-index RTRL transport (dt == 0 burst resilience) + event-scale std.
        let ev_cut = matrix(rows.iter().map(|o| *o.event_filtered), &device);
        let ev_grad = matrix(rows.iter().map(|o| *o.event_filtered_grad), &device);
        let ev_r_cut = Tensor::<2>::from_data(
            TensorData::new(rows.iter().map(|o| o.event_rate).collect(), [n, 1]),
            &device,
        );
        let ev_diff = ev_cut + ev_grad * (event_rate.unsqueeze::<2>() - ev_r_cut);
        tokens.push(self.phys_channels[1 + 2 * scales].forward(ev_diff));
        tokens.push(
            self.phys_channels[2 + 2 * scales]
                .forward(matrix(rows.iter().map(|o| *o.event_filtered_std), &device)),
        );
        tokens.push(
            self.touch
                .forward(matrix(rows.iter().map(|o| o.touch), &device)),
        );

        let keyed = rows.iter().any(|o| !o.neighbors.is_empty());
        let mut groups: Vec<&[Text]> = rows.iter().map(|o| o.sources.as_slice()).collect();
        if keyed {
            groups.extend(rows.iter().map(|o| o.statements.as_slice()));
        }
        let read = match fixed {
            Some(coder) => Tensor::<2>::from_data(
                TensorData::new(coder.means(&groups)?, [groups.len(), HIDDEN]),
                &device,
            ),
            None => pool_texts(&self.reader, &self.pool, &groups, &device, Some(GRADIENT_TOKENS))?,
        };
        let statements = keyed.then(|| read.clone().narrow(0, n, n));
        let source_whitened = self.whiten_l2(read.narrow(0, 0, n));
        tokens.push(self.text.forward(source_whitened));

        let width = self.text.weight.val().dims()[1];
        let n_tokens = tokens.len();
        let mut z = Tensor::cat(tokens, 1).reshape([n, n_tokens, width]);
        let (neighbors, bias, et_bias) = self.neighborhood(rows, statements)?;
        z = self.cross.forward(z, neighbors, bias, et_bias);
        for block in &self.blocks {
            z = block.forward(z);
        }
        Ok(self.norm.forward(z.mean_dim(1).reshape([n, width])))
    }

    /// Evaluate the physics-anchored scalar/settlement head and competing-risks survival head.
    pub(super) fn forward_heads(
        &self,
        qs: &[&Query],
        z: Tensor<2>,
    ) -> Result<HeadOutputs, String> {
        let d = self.device();
        let n = qs.len();
        let encoded = qs
            .iter()
            .map(|q| q.encode())
            .collect::<Result<Vec<_>, _>>()?;
        let own = matrix(
            qs.iter().map(|q| {
                if q.action.is_some() {
                    *q.observation.own
                } else {
                    [0.; F]
                }
            }),
            &d,
        );
        // Compute survival curve parameters strictly invariant to `horizon_ns` so `S(h)` is
        // provably monotone across every `0 <= h_1 < h_2 < inf` by construction.
        let encoded_surv = qs
            .iter()
            .map(|q| {
                let mut q0 = (*q).clone();
                q0.horizon_ns = 0;
                q0.encode()
            })
            .collect::<Result<Vec<_>, _>>()?;
        let own_emb = self.intervention.forward(own);
        let act = own_emb.clone() + self.query.forward(matrix(encoded.into_iter(), &d));
        let act_surv = own_emb + self.query.forward(matrix(encoded_surv.into_iter(), &d));
        let combined = gelu(self.combine.forward(Tensor::cat(vec![z.clone(), act], 1)));
        let combined_surv = gelu(self.combine.forward(Tensor::cat(vec![z, act_surv], 1)));
        let y = self.price_settle_head.forward(combined.clone());
        let survival_raw = self.survival_head.forward(combined_surv);

        let mut first = Vec::with_capacity(n);
        let mut second = Vec::with_capacity(n);
        let mut both = Vec::with_capacity(n);
        let mut sole = Vec::with_capacity(n);
        let mut on_odds = Vec::with_capacity(n);
        let mut log_scale_base = Vec::with_capacity(n);
        let mut survival_anchors = Vec::with_capacity(n);
        for query in qs {
            let (a, b, two, one) = match query.anchor_terms()? {
                [Some(a), Some(b)] => (a, b, 1., 0.),
                [Some(a), None] | [None, Some(a)] => (a, 0., 0., 1.),
                [None, None] => (0., 0., 0., 0.),
            };
            first.push(a);
            second.push(b);
            both.push(two);
            sole.push(one);
            on_odds.push(f32::from(query.bounded().is_some()));

            // Pillar 5 physics-anchored horizon scale:
            // log_sigma(h) = log(max(sigma_ticks * sqrt(h / 1s), eps_tick)) + delta_sigma(z, q)
            let h_s = survival::ns_to_s_f32(query.horizon_ns).max(MIN_HORIZON_S);
            let vol = if query.observation.realized_vol_ticks > 0.0
                && query.observation.realized_vol_ticks.is_finite()
            {
                query.observation.realized_vol_ticks
            } else {
                DEFAULT_VOL_TICKS_1S
            };
            let sigma_base = (vol * h_s.sqrt()).max(MIN_TICK_SCALE_BASE);
            log_scale_base.push(sigma_base.ln());

            let surv_anchor = match &query.action {
                Some(act) => SurvivalAnchor::from_intervention(
                    act.immediate,
                    act.post_only,
                    act.context.executable_ratio,
                    act.context.queue_ahead_qty,
                    query.observation.recent_flow_rate,
                ),
                None => SurvivalAnchor::from_intervention(false, false, 0.0, 0.0, 0.0),
            };
            survival_anchors.push(surv_anchor);
        }
        let column = |x: Vec<f32>| Tensor::<2>::from_data(TensorData::new(x, [n, 1]), &d);
        let (first_t, on_odds_t) = (column(first), column(on_odds));
        let share = sigmoid(y.clone().narrow(1, 5, 1));
        let anchor = (share.clone() * first_t.clone()
            + share.neg().add_scalar(1.) * column(second))
            * column(both)
            + first_t * column(sole);
        let odds = y.clone().narrow(1, 2, 1) + anchor * on_odds_t;

        let location = y.clone().narrow(1, 0, 1);
        let log_scale = (column(log_scale_base) + y.clone().narrow(1, 1, 1))
            .clamp(-LOG_SCALE_CLAMP, LOG_SCALE_CLAMP);
        let measure_idx: Vec<i64> = qs.iter().map(|q| index_of(q.measure.index())).collect();
        let base_df = self
            .tail_df
            .val()
            .select(
                0,
                Tensor::<1, Int>::from_data(TensorData::new(measure_idx, [n]), &d),
            )
            .reshape([n, 1]);
        let alpha = softplus(base_df + y.clone().narrow(1, 3, 1)).add_scalar(TAIL_DF_MIN);
        let stays = y.narrow(1, 4, 1);

        let scalar = Tensor::cat(vec![location, log_scale, odds, alpha, stays], 1);
        Ok(HeadOutputs {
            scalar,
            survival_raw,
            survival_anchors,
            combined_detached: combined.detach(),
        })
    }

    /// Evaluate the `M = 5` lightweight randomized-prior scalar/fill ensemble heads on `combined_detached`.
    pub(super) fn ensemble_scalar_logits(&self, combined_detached: &Tensor<2>) -> Vec<Tensor<2>> {
        self.ensemble_scalar
            .iter()
            .map(|head| head.forward(combined_detached.clone()))
            .collect()
    }

    /// Compute per-row `head_tv_spread` across the `M = 5` ensemble members for `qs`.
    fn scalar_ensemble_spread(
        &self,
        qs: &[&Query],
        heads: &HeadOutputs,
        fill_probs: &[Option<[f32; 3]>],
        settle_odds: &[f32],
    ) -> Result<Vec<f32>, String> {
        let n = qs.len();
        let ens_tensors = self.ensemble_scalar_logits(&heads.combined_detached);
        let mut ens_vals: Vec<Vec<f32>> = Vec::with_capacity(ENSEMBLE_HEADS);
        for t in ens_tensors {
            ens_vals.push(floats(t)?);
        }
        let mut spreads = vec![0.0f32; n];
        for i in 0..n {
            let mut dists: Vec<Vec<f32>> = Vec::with_capacity(ENSEMBLE_HEADS);
            if let Some(base_fill) = fill_probs[i] {
                for vals in ens_vals.iter().take(ENSEMBLE_HEADS) {
                    let row = &vals[i * ENSEMBLE_SCALAR_DIM..(i + 1) * ENSEMBLE_SCALAR_DIM];
                    let logits = [
                        base_fill[0].max(JOINT_PROB_EPS).ln() + row[1],
                        base_fill[1].max(JOINT_PROB_EPS).ln() + row[2],
                        base_fill[2].max(JOINT_PROB_EPS).ln() + row[3],
                    ];
                    let mx = logits[0].max(logits[1]).max(logits[2]);
                    let w = [
                        (logits[0] - mx).exp(),
                        (logits[1] - mx).exp(),
                        (logits[2] - mx).exp(),
                    ];
                    let sum = (w[0] + w[1] + w[2]).max(JOINT_PROB_EPS);
                    dists.push(vec![w[0] / sum, w[1] / sum, w[2] / sum]);
                }
            } else {
                let base_logit = settle_odds[i];
                for vals in ens_vals.iter().take(ENSEMBLE_HEADS) {
                    let row = &vals[i * ENSEMBLE_SCALAR_DIM..(i + 1) * ENSEMBLE_SCALAR_DIM];
                    let logit = base_logit + row[0];
                    let p = if logit >= 0.0 {
                        1.0 / (1.0 + (-logit).exp())
                    } else {
                        let e = logit.exp();
                        e / (1.0 + e)
                    };
                    dists.push(vec![p, 1.0 - p]);
                }
            }
            spreads[i] = max_pairwise_tv(&dists);
        }
        Ok(spreads)
    }

    pub(super) fn encode_queries(
        &self,
        qs: &[&Query],
        prepared: Option<Tensor<2>>,
        fixed: Option<&Coder>,
    ) -> Result<Tensor<2>, String> {
        let d = self.device();
        if let Some(z) = prepared {
            return Ok(z.repeat_dim(0, qs.len()));
        }
        let mut owners = BTreeMap::new();
        let mut unique = Vec::new();
        let mut index = Vec::new();
        for q in qs {
            let slot = owners
                .entry(Arc::as_ptr(&q.observation))
                .or_insert_with(|| {
                    unique.push(q.observation.as_ref());
                    unique.len() - 1
                });
            index.push(crate::number::index_of(*slot));
        }
        let states = self.state_with(&unique, fixed)?;
        if unique.len() == qs.len() {
            Ok(states)
        } else {
            Ok(states.select(
                0,
                Tensor::<1, Int>::from_data(TensorData::new(index, [qs.len()]), &d),
            ))
        }
    }

    /// Predict structured estimates with true hurdle-mixture means, monotone continuous-time
    /// survival fill probabilities, and explicit epistemic novelty coordinates.
    pub(super) fn predict_with_epistemic(
        &self,
        qs: &[&Query],
        prepared: Option<Tensor<2>>,
        fixed: Option<&Coder>,
        mahalanobis: &[f32],
    ) -> Result<Vec<Estimate>, String> {
        let z = self.encode_queries(qs, prepared, fixed)?;
        self.predict_with_epistemic_states(qs, z, mahalanobis)
    }

    pub(super) fn predict_with_epistemic_states(
        &self,
        qs: &[&Query],
        z: Tensor<2>,
        mahalanobis: &[f32],
    ) -> Result<Vec<Estimate>, String> {
        let heads = self.forward_heads(qs, z)?;
        let d = self.device();
        let n = qs.len();
        let horizons_s: Vec<f32> = qs.iter().map(|q| survival::ns_to_s_f32(q.horizon_ns)).collect();
        let t_s = Tensor::<2>::from_data(TensorData::new(horizons_s, [n, 1]), &d);
        let surv = survival::evaluate(&heads.survival_raw, &heads.survival_anchors, t_s);

        let scalar_vals = floats(heads.scalar.clone())?;
        let pe = floats(surv.p_empty)?;
        let pp = floats(surv.p_partial)?;
        let pw = floats(surv.p_whole)?;
        let pmean = floats(surv.partial_mean)?;

        let mut fill_probs = Vec::with_capacity(n);
        let mut settle_odds = Vec::with_capacity(n);
        let (rows, rest) = scalar_vals.as_chunks::<5>();
        if !rest.is_empty() || rows.len() != n {
            return Err("scalar head output width mismatch".into());
        }
        for i in 0..n {
            if qs[i].measure == Measure::Fill {
                let sum = (pe[i] + pp[i] + pw[i]).max(JOINT_PROB_EPS);
                fill_probs.push(Some([pe[i] / sum, pp[i] / sum, pw[i] / sum]));
            } else {
                fill_probs.push(None);
            }
            settle_odds.push(rows[i][2]);
        }
        let spreads = self.scalar_ensemble_spread(qs, &heads, &fill_probs, &settle_odds)?;

        qs.iter()
            .enumerate()
            .map(|(i, q)| {
                let x = rows[i];
                let mut mahalanobis_z = 0.0f32;
                if let Some(&v) = mahalanobis.get(i) {
                    mahalanobis_z = v;
                }
                let epistemic = Epistemic {
                    mahalanobis_z,
                    recall_max_sim: q.observation.recall_max_sim,
                    head_tv_spread: spreads[i],
                    missing_sources: u32::try_from(q.observation.missing_sources)
                        .map_err(|_| "missing_sources overflow")?,
                };
                if let Some(p) = fill_probs[i] {
                    let m_part = pmean[i];
                    let mean = p[2] + p[1] * m_part;
                    let var = (p[2] + p[1] * m_part * m_part - mean * mean).max(0.0);
                    return Ok(Estimate {
                        mean: f64::from(mean),
                        mean_is_finite: true,
                        deviation: f64::from(var.sqrt()),
                        df: None,
                        fill: Some(p),
                        law: None,
                        epistemic,
                    });
                }
                if let Some(full) = q.bounded() {
                    let logit = x[2];
                    let prob = if logit >= 0. {
                        1. / (1. + (-logit).exp())
                    } else {
                        let e = logit.exp();
                        e / (1. + e)
                    };
                    let mean = full * prob;
                    if !mean.is_finite() {
                        return Err("nonfinite response".into());
                    }
                    return Ok(Estimate {
                        mean: f64::from(mean),
                        mean_is_finite: true,
                        deviation: f64::from(full * (prob * (1. - prob)).sqrt()),
                        df: None,
                        fill: None,
                        law: None,
                        epistemic,
                    });
                }
                // Price read: true hurdle-mixture expectation E[Delta_k] = (1 - p_stay) * E_cont[Delta_k]
                let (quote, own) = q
                    .frame()
                    .ok_or("a read of a value that is not a quoted price")?;
                let law = Law {
                    location: x[0],
                    log_scale: x[1],
                    alpha: x[3],
                    stays: own.then_some(x[4]),
                };
                if !law.location.is_finite()
                    || !law.log_scale.is_finite()
                    || !law.alpha.is_finite()
                    || law.alpha <= 0.
                {
                    return Err("nonfinite response".into());
                }
                let tick_f = match q_to_f64(&quote.tick.to_q()) {
                    Some(v) if v.is_finite() && v > 0.0 => v,
                    Some(_) | None => f64::from(super::history::value(&quote.tick.to_q())?),
                };
                let quote_f = match q_to_f64(&quote.price) {
                    Some(v) if v.is_finite() => v,
                    Some(_) | None => f64::from(super::history::value(&quote.price)?),
                };
                let bounds = q.price_grid_bounds()?;
                let expected_shift = tick::mixture_mean_f64(
                    f64::from(law.location),
                    f64::from(law.log_scale),
                    f64::from(law.alpha),
                    law.stays.map(f64::from),
                    bounds,
                )?;
                let (mean, mean_is_finite) = match expected_shift {
                    Some(shift) => (quote_f + shift * tick_f, true),
                    None => (quote_f, false),
                };
                Ok(Estimate {
                    mean,
                    mean_is_finite,
                    deviation: f64::from(law.log_scale).exp() * tick_f,
                    df: Some(law.alpha),
                    fill: None,
                    law: Some(law),
                    epistemic,
                })
            })
            .collect()
    }

    fn awards(&self, awards: &[&Award]) -> Tensor<2> {
        let d = self.device();
        let has_terms = awards.iter().any(|a| !a.terms.is_empty());
        let mut terms = Vec::new();
        let rows = awards.iter().map(|a| {
            let mut x = [0.; 8];
            if let Some(amount) = &a.amount {
                x[0] = 1.;
                x[1..4].copy_from_slice(&rational(amount));
            }
            if let Some(ns) = a.due_after_ns {
                x[4] = 1.;
                x[5] = count(&Mag::from_u64(ns))
            }
            x[6] = f32::from(a.asset_matches_quote);
            x[7] = count_of(a.terms.len());
            if has_terms {
                terms.push(if a.terms.is_empty() {
                    Tensor::zeros([1, self.award.weight.val().dims()[1]], &d)
                } else {
                    let points = matrix(
                        a.terms.iter().enumerate().map(|(i, v)| {
                            let [z, s, l] = rational(v);
                            [count_of(i), z, s, l]
                        }),
                        &d,
                    );
                    self.term.forward(points).tanh().sum_dim(0)
                });
            }
            x
        });
        let base = self.award.forward(matrix(rows, &d));
        if has_terms {
            base + Tensor::cat(terms, 0)
        } else {
            base
        }
    }

    /// Pillar 5 unified joint decomposition:
    /// `log P(outcome) = sum_j [log P_fill^surv + log P_settle^anc] + psi_theta(z, outcome) - log Z`.
    /// Returns `(logits [1, m], joint_hidden_detached [m, width])`.
    pub(super) fn scores_and_hidden(
        &self,
        domain: &Native,
        z: Tensor<2>,
    ) -> Result<(Tensor<2>, Tensor<2>), String> {
        domain.cut()?;
        let d = self.device();
        let n = domain.scope.len();
        let m = domain.outcomes.len();
        let width = z.dims()[1];
        let z_raw = z.clone();
        let z_ctx = self.blocks[0]
            .forward(z.reshape([1, n, width]))
            .reshape([n, width]);
        let flat: Vec<&Award> = domain.outcomes.iter().flat_map(|row| row.iter()).collect();
        let award_emb = self.awards(&flat);
        let z_rep = if m > 1 { z_ctx.repeat_dim(0, m) } else { z_ctx };
        let bound = Tensor::cat(vec![z_rep, award_emb], 1);
        let rows = self
            .member
            .forward(bound)
            .tanh()
            .reshape([m, n, width])
            .sum_dim(1)
            .reshape([m, width]);
        let joint_hidden = gelu(self.joint.forward(rows));
        let psi = self.energy.forward(joint_hidden.clone()).transpose(); // [1, m]

        // Compute anchored marginal log-probabilities whenever any Award carries `MarginalAnchor`.
        let has_marginal = domain
            .outcomes
            .iter()
            .any(|row| row.iter().any(|a| a.marginal.is_some()));
        if !has_marginal {
            return Ok((psi, joint_hidden.detach()));
        }

        // Deduplicate Settlement and Fill marginal queries across the m*n cells so we run
        // forward_heads only once per distinct marginal in this domain!
        let mut settle_slots: BTreeMap<usize, usize> = BTreeMap::new();
        let mut settle_queries: Vec<Query> = Vec::new();
        let mut settle_z_idx: Vec<i64> = Vec::new();

        let mut fill_keys: Vec<(usize, Intervention, u64)> = Vec::new();
        let mut fill_queries: Vec<Query> = Vec::new();
        let mut fill_z_idx: Vec<i64> = Vec::new();

        for row in &domain.outcomes {
            for (claim_idx, award) in row.iter().enumerate() {
                match &award.marginal {
                    Some(MarginalAnchor::Settlement { .. }) => {
                        if let std::collections::btree_map::Entry::Vacant(e) =
                            settle_slots.entry(claim_idx)
                        {
                            let slot = settle_queries.len();
                            e.insert(slot);
                            settle_queries.push(Query {
                                observation: Arc::clone(&domain.scope[claim_idx]),
                                measure: Measure::Settlement,
                                horizon_ns: 0,
                                action: None,
                            });
                            settle_z_idx.push(index_of(claim_idx));
                        }
                    }
                    Some(MarginalAnchor::OrderPayoff {
                        intervention,
                        horizon_ns,
                        ..
                    }) => {
                        if let std::collections::btree_map::Entry::Vacant(e) =
                            settle_slots.entry(claim_idx)
                        {
                            let slot = settle_queries.len();
                            e.insert(slot);
                            settle_queries.push(Query {
                                observation: Arc::clone(&domain.scope[claim_idx]),
                                measure: Measure::Settlement,
                                horizon_ns: 0,
                                action: None,
                            });
                            settle_z_idx.push(index_of(claim_idx));
                        }
                        if !fill_keys
                            .iter()
                            .any(|(c, a, h)| *c == claim_idx && a == intervention && *h == *horizon_ns)
                        {
                            fill_keys.push((claim_idx, intervention.clone(), *horizon_ns));
                            fill_queries.push(Query {
                                observation: Arc::clone(&domain.scope[claim_idx]),
                                measure: Measure::Fill,
                                horizon_ns: *horizon_ns,
                                action: Some(intervention.clone()),
                            });
                            fill_z_idx.push(index_of(claim_idx));
                        }
                    }
                    None => {}
                }
            }
        }

        let settle_odds = if !settle_queries.is_empty() {
            let z_sel = z_raw.clone().select(
                0,
                Tensor::<1, Int>::from_data(TensorData::new(settle_z_idx, [settle_queries.len()]), &d),
            );
            let q_refs: Vec<&Query> = settle_queries.iter().collect();
            let heads = self.forward_heads(&q_refs, z_sel)?;
            Some(heads.scalar.narrow(1, 2, 1))
        } else {
            None
        };

        let fill_p_whole = if !fill_queries.is_empty() {
            let z_sel = z_raw.select(
                0,
                Tensor::<1, Int>::from_data(TensorData::new(fill_z_idx, [fill_queries.len()]), &d),
            );
            let q_refs: Vec<&Query> = fill_queries.iter().collect();
            let heads = self.forward_heads(&q_refs, z_sel)?;
            let horizons_s: Vec<f32> = fill_queries
                .iter()
                .map(|q| survival::ns_to_s_f32(q.horizon_ns))
                .collect();
            let t_s =
                Tensor::<2>::from_data(TensorData::new(horizons_s, [fill_queries.len(), 1]), &d);
            let surv = survival::evaluate(&heads.survival_raw, &heads.survival_anchors, t_s);
            Some(surv.p_whole)
        } else {
            None
        };

        let mut base_cols = Vec::with_capacity(m);
        for row in &domain.outcomes {
            let mut row_logp: Option<Tensor<2>> = None;
            let mut add = |term: Tensor<2>| {
                row_logp = Some(match row_logp.take() {
                    Some(acc) => acc + term,
                    None => term,
                });
            };
            for (claim_idx, award) in row.iter().enumerate() {
                match &award.marginal {
                    Some(MarginalAnchor::Settlement { paid }) => {
                        if let (Some(odds_all), Some(&slot)) =
                            (&settle_odds, settle_slots.get(&claim_idx))
                        {
                            let o = odds_all.clone().narrow(0, slot, 1);
                            let lp = if *paid {
                                softplus(o.neg()).neg()
                            } else {
                                softplus(o).neg()
                            };
                            add(lp);
                        }
                    }
                    Some(MarginalAnchor::OrderPayoff {
                        intervention,
                        horizon_ns,
                        whole,
                        paid,
                    }) => {
                        if let (Some(odds_all), Some(&slot)) =
                            (&settle_odds, settle_slots.get(&claim_idx))
                        {
                            let o = odds_all.clone().narrow(0, slot, 1);
                            // `paid` on `OrderPayoff` denotes whether the order's own side pays:
                            // `YES` pays for `Side::Buy`, while `NO` pays (`1 - P(YES)`) for `Side::Sell`.
                            let yes_paid = match intervention.side {
                                exact::schema::Side::Buy => *paid,
                                exact::schema::Side::Sell => !*paid,
                            };
                            let lp = if yes_paid {
                                softplus(o.neg()).neg()
                            } else {
                                softplus(o).neg()
                            };
                            add(lp);
                        }
                        if let (Some(pw_all), Some(slot)) = (
                            &fill_p_whole,
                            fill_keys.iter().position(|(c, a, h)| {
                                *c == claim_idx && a == intervention && *h == *horizon_ns
                            }),
                        ) {
                            let pw = pw_all.clone().narrow(0, slot, 1);
                            let lp = if *whole {
                                pw.clamp_min(JOINT_PROB_EPS).log()
                            } else {
                                pw.neg().add_scalar(1.0).clamp_min(JOINT_PROB_EPS).log()
                            };
                            add(lp);
                        }
                    }
                    None => {}
                }
            }
            base_cols.push(match row_logp {
                Some(t) => t,
                None => Tensor::zeros([1, 1], &d),
            });
        }
        let base_logits = Tensor::cat(base_cols, 1); // [1, m]
        Ok((base_logits + psi, joint_hidden.detach()))
    }

    /// Whether a `Native` domain is a fixed-shape 4-cell `(whole, paid)` order-payoff domain
    /// eligible for the vectorized batched `scores_and_hidden_4cell_batch` fast path.
    pub(super) fn is_batchable_4cell_order_payoff(domain: &Native) -> bool {
        // classified(wire_fact): 4-cell (whole, paid) order-payoff domain has 1 scope claim and 4 outcomes
        const FOUR_CELLS: usize = 4;
        if domain.scope.len() != 1 || domain.outcomes.len() != FOUR_CELLS {
            return false;
        }
        let mut first_key: Option<(&Intervention, u64)> = None;
        for row in &domain.outcomes {
            if row.len() != 1 {
                return false;
            }
            let Some(MarginalAnchor::OrderPayoff {
                intervention,
                horizon_ns,
                ..
            }) = &row[0].marginal
            else {
                return false;
            };
            match first_key {
                None => first_key = Some((intervention, *horizon_ns)),
                Some((i0, h0)) if i0 == intervention && h0 == *horizon_ns => {}
                Some(_) => return false,
            }
        }
        first_key.is_some()
    }

    /// Vectorized batched forward pass for `K` 4-cell `(whole, paid)` order-payoff `Native` domains
    /// (`z_batch: [K, width]`), computing the exact same unified decomposition as `scores_and_hidden`
    /// in a single GPU batch (`20-50x` fewer CUDA kernel launches).
    /// Returns `(logits [K, 4], joint_hidden_detached [K, 4, width])`.
    pub(super) fn scores_and_hidden_4cell_batch(
        &self,
        domains: &[&Native],
        z_batch: Tensor<2>,
    ) -> Result<(Tensor<2>, Tensor<3>), String> {
        // classified(wire_fact): 4-cell (whole, paid) joint order-payoff domain width
        const FOUR_CELLS: usize = 4;
        let k = domains.len();
        if k == 0 {
            return Err("empty 4-cell batch".into());
        }
        let d = self.device();
        let width = z_batch.dims()[1];
        let z_raw = z_batch.clone();
        let z_ctx = self.blocks[0]
            .forward(z_batch.reshape([k, 1, width]))
            .reshape([k, 1, width]);

        let mut flat_awards: Vec<&Award> = Vec::with_capacity(k * FOUR_CELLS);
        let mut settle_queries: Vec<Query> = Vec::with_capacity(k);
        let mut fill_queries: Vec<Query> = Vec::with_capacity(k);
        let mut paid_mask = Vec::with_capacity(k * FOUR_CELLS);
        let mut whole_mask = Vec::with_capacity(k * FOUR_CELLS);

        for domain in domains {
            domain.cut()?;
            let obs = Arc::clone(&domain.scope[0]);
            settle_queries.push(Query {
                observation: Arc::clone(&obs),
                measure: Measure::Settlement,
                horizon_ns: 0,
                action: None,
            });
            let mut fill_pushed = false;
            for row in &domain.outcomes {
                let award = &row[0];
                flat_awards.push(award);
                let Some(MarginalAnchor::OrderPayoff {
                    intervention,
                    horizon_ns,
                    whole,
                    paid,
                }) = &award.marginal
                else {
                    return Err("non-order-payoff award in 4-cell batch".into());
                };
                if !fill_pushed {
                    fill_queries.push(Query {
                        observation: Arc::clone(&obs),
                        measure: Measure::Fill,
                        horizon_ns: *horizon_ns,
                        action: Some(intervention.clone()),
                    });
                    fill_pushed = true;
                }
                let yes_paid = match intervention.side {
                    exact::schema::Side::Buy => *paid,
                    exact::schema::Side::Sell => !*paid,
                };
                paid_mask.push(f32::from(yes_paid));
                whole_mask.push(f32::from(*whole));
            }
        }

        let award_emb = self.awards(&flat_awards).reshape([k, FOUR_CELLS, width]);
        let z_rep = z_ctx.repeat_dim(1, FOUR_CELLS);
        let bound = Tensor::cat(vec![z_rep, award_emb], 2).reshape([k * FOUR_CELLS, 2 * width]);
        let rows = self.member.forward(bound).tanh();
        let joint_hidden_flat = gelu(self.joint.forward(rows));
        let psi = self
            .energy
            .forward(joint_hidden_flat.clone())
            .reshape([k, FOUR_CELLS]);

        let settle_refs: Vec<&Query> = settle_queries.iter().collect();
        let settle_heads = self.forward_heads(&settle_refs, z_raw.clone())?;
        let settle_odds = settle_heads.scalar.narrow(1, 2, 1); // [k, 1]

        let fill_refs: Vec<&Query> = fill_queries.iter().collect();
        let fill_heads = self.forward_heads(&fill_refs, z_raw)?;
        let horizons_s: Vec<f32> = fill_queries
            .iter()
            .map(|q| survival::ns_to_s_f32(q.horizon_ns))
            .collect();
        let t_s = Tensor::<2>::from_data(TensorData::new(horizons_s, [k, 1]), &d);
        let surv = survival::evaluate(&fill_heads.survival_raw, &fill_heads.survival_anchors, t_s);
        let fill_pw = surv.p_whole; // [k, 1]

        let lp_paid_t = softplus(settle_odds.clone().neg()).neg();
        let lp_paid_f = softplus(settle_odds).neg();
        let lp_whole_t = fill_pw.clone().clamp_min(JOINT_PROB_EPS).log();
        let lp_whole_f = fill_pw
            .neg()
            .add_scalar(1.0)
            .clamp_min(JOINT_PROB_EPS)
            .log();

        let p_mask = Tensor::<2>::from_data(TensorData::new(paid_mask, [k, FOUR_CELLS]), &d);
        let w_mask = Tensor::<2>::from_data(TensorData::new(whole_mask, [k, FOUR_CELLS]), &d);
        let base_settle = lp_paid_t.repeat_dim(1, FOUR_CELLS) * p_mask.clone()
            + lp_paid_f.repeat_dim(1, FOUR_CELLS) * p_mask.neg().add_scalar(1.0);
        let base_fill = lp_whole_t.repeat_dim(1, FOUR_CELLS) * w_mask.clone()
            + lp_whole_f.repeat_dim(1, FOUR_CELLS) * w_mask.neg().add_scalar(1.0);
        let base_logits = base_settle + base_fill;
        Ok((
            base_logits + psi,
            joint_hidden_flat.detach().reshape([k, FOUR_CELLS, width]),
        ))
    }

    /// Batched evaluation of the `M = 5` randomized-prior joint ensemble heads over `[K, 4]`
    /// domains (`base_detached: [K, 4]`, `joint_hidden_detached: [K, 4, width]`).
    pub(super) fn joint_ensemble_batch_logits(
        &self,
        base_detached: &Tensor<2>,
        joint_hidden_detached: &Tensor<3>,
    ) -> Vec<Tensor<2>> {
        let [k, m, width] = joint_hidden_detached.dims();
        let flat = joint_hidden_detached.clone().reshape([k * m, width]);
        self.ensemble_joint
            .iter()
            .map(|head| {
                let res = head.forward(flat.clone()).reshape([k, m]);
                base_detached.clone() + res
            })
            .collect()
    }

    /// Independent-marginal (`psi_theta = 0`) ablation logits `[1, m]` for a `Native` domain,
    /// isolating the exact log-loss / Brier contribution of the adverse-selection interaction term.
    pub(super) fn scores_marginal_only(
        &self,
        domain: &Native,
        z: Tensor<2>,
    ) -> Result<Tensor<2>, String> {
        domain.cut()?;
        let (full_scores, joint_hidden) = self.scores_and_hidden(domain, z)?;
        let psi = self.energy.forward(joint_hidden).transpose();
        Ok(full_scores - psi)
    }

    /// Evaluate the `M = 5` randomized-prior joint ensemble heads on `(base_scores, joint_hidden_detached)`
    /// to compute joint epistemic `head_tv_spread`.
    pub(super) fn joint_ensemble_logits(
        &self,
        base_scores_detached: &Tensor<2>,
        joint_hidden_detached: &Tensor<2>,
    ) -> Vec<Tensor<2>> {
        self.ensemble_joint
            .iter()
            .map(|head| {
                base_scores_detached.clone() + head.forward(joint_hidden_detached.clone()).transpose()
            })
            .collect()
    }

    pub(super) fn joint_ensemble_spread(
        &self,
        base_scores_detached: &Tensor<2>,
        joint_hidden_detached: &Tensor<2>,
    ) -> Result<f32, String> {
        let logits_list = self.joint_ensemble_logits(base_scores_detached, joint_hidden_detached);
        let mut dists = Vec::with_capacity(ENSEMBLE_HEADS);
        for logits in logits_list {
            dists.push(floats(softmax(logits, 1))?);
        }
        Ok(max_pairwise_tv(&dists))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        name::{Scoped, Source},
        schema::{Digest, SourceVersion},
    };

    fn text(key: u8, len: usize) -> Text {
        let tokens = (0..len)
            .map(|i| 5 + u32::try_from(i % 97).expect("under 97"))
            .map(|id| id + u32::from(key))
            .collect();
        Text {
            version: SourceVersion {
                source: Source::of(Scoped::of(b"test", b"pooling")),
                digest: Digest::from_bytes(&[key; 32]).expect("32 bytes"),
            },
            key: [key; 32],
            tokens: Arc::new(tokens),
        }
    }

    fn weights<M: Module>(module: &M) -> Result<[u8; 32], String> {
        let mut digesting = Digesting {
            hash: Sha256::new(),
            fault: None,
        };
        module.visit(&mut digesting);
        match digesting.fault {
            Some(fault) => Err(fault),
            None => Ok(digesting.hash.finalize().into()),
        }
    }

    /// Seeded orthonormal JL `text_code` and `recall_base` satisfy `W^T W = I` to machine precision.
    #[test]
    fn orthonormal_jl_and_recall_base_preserve_inner_products() {
        let w = seeded_orthonormal(HIDDEN, CODE, SEED_TEXT_CODE);
        let mut max_err = 0.0f64;
        for i in 0..CODE {
            for j in 0..CODE {
                let mut dot = 0.0f64;
                for r in 0..HIDDEN {
                    dot += f64::from(w[r * CODE + i]) * f64::from(w[r * CODE + j]);
                }
                let expected = if i == j { 1.0 } else { 0.0 };
                max_err = max_err.max((dot - expected).abs());
            }
        }
        assert!(max_err < 1e-5, "text_code not orthonormal: {max_err}");
    }

    #[test]
    fn a_reading_kept_is_found_by_the_next_coder_of_the_same_weights(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = crate::world::device("flex")?;
        let architecture = Architecture::default();
        let drawn = |device: Device| -> Result<World, String> {
            World::new(Reader::load(&path, device.clone())?, &device, architecture)
        };
        let first = drawn(device.clone())?;
        let second = std::thread::scope(|scope| scope.spawn(|| drawn(device.clone())).join())
            .map_err(|_| "a network drawn on another thread")??;
        assert_eq!(
            weights(&first)?,
            weights(&second)?,
            "two draws of one architecture are one network"
        );

        let root = std::env::temp_dir().join(format!("zstar-coder-v2-{}", std::process::id()));
        let texts = [text(1, 3), text(2, 70), text(3, 200)];
        let groups: Vec<&[Text]> = vec![&texts[..1], &texts[1..], &texts[..]];
        let one = first.valid().coder(Some(&root))?;
        let made = one.codes(&groups)?;
        assert_eq!(one.counts(), (3, 0));
        let two = second.valid().coder(Some(&root))?;
        assert_eq!(two.kept_under(), one.kept_under());
        let found = two.codes(&groups)?;
        assert_eq!(two.counts(), (0, 3), "the second coder reads nothing");
        assert_eq!(found, made, "and codes every group exactly as the first");
        // Verify host whitened codes match GPU/tensor whiten_l2 + text_code forward.
        let network = first.valid();
        let flex = Device::flex();
        let pooled = pool_texts(&network.reader, &network.pool, &groups, &flex, None)?;
        let forward = floats(network.unit_code(network.text_code.forward(network.whiten_l2(pooled))))?;
        let furthest = forward
            .iter()
            .zip(made.iter().flatten())
            .map(|(x, y)| (x - y).abs())
            .fold(0f32, f32::max);
        assert!(
            furthest < 1e-4,
            "host whitened codes match tensor forward to {furthest}"
        );

        let mut other = second.valid();
        other.pool = linear(HIDDEN, 1, &Device::flex());
        let three = other.coder(Some(&root))?;
        assert_ne!(three.kept_under(), one.kept_under());
        three.codes(&groups)?;
        assert_eq!(three.counts(), (3, 0), "other weights find no reading of these");
        std::fs::remove_dir_all(&root)?;
        Ok(())
    }

    #[test]
    fn a_coder_after_a_sweep_reads_nothing_and_codes_alike() -> Result<(), Box<dyn std::error::Error>>
    {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = crate::world::device("flex")?;
        let architecture = Architecture::default();
        let drawn = || -> Result<World, String> {
            World::new(Reader::load(&path, device.clone())?, &device, architecture)
        };
        let network = drawn()?;
        let root = std::env::temp_dir().join(format!("zstar-sweep-v2-{}", std::process::id()));
        let fresh =
            std::env::temp_dir().join(format!("zstar-sweep-v2-fresh-{}", std::process::id()));
        let mut same = text(2, 70);
        same.key = [4; 32];
        let texts = [
            text(1, 3),
            text(2, 70),
            text(3, 200),
            same,
            text(5, 0),
            text(6, 64),
        ];
        let sweep = network.valid().coder(Some(&root))?;
        let first = sweep.keep_in(&texts, 100)?;
        assert_eq!(
            (first.found, first.read, first.tokens),
            (0, 4, 3 + 64 + 70 + 200)
        );
        let again = sweep.keep_in(&texts, 100)?;
        assert_eq!((again.found, again.read), (4, 0));
        assert_eq!(sweep.counts(), (0, 0));

        let groups: Vec<&[Text]> = vec![&texts[..2], &texts[2..4], &texts[4..], &texts[..]];
        let after = drawn()?.valid().coder(Some(&root))?;
        assert_eq!(after.kept_under(), sweep.kept_under());
        let found = after.codes(&groups)?;
        assert_eq!(after.counts(), (0, 5));
        let reading = drawn()?.valid().coder(Some(&fresh))?;
        let read = reading.codes(&groups)?;
        assert_eq!(reading.counts(), (5, 0));
        let furthest = found
            .iter()
            .flatten()
            .zip(read.iter().flatten())
            .map(|(x, y)| (x - y).abs())
            .fold(0f32, f32::max);
        assert!(furthest < 1e-5, "codes from sweep readings, to {furthest}");
        std::fs::remove_dir_all(&root)?;
        std::fs::remove_dir_all(&fresh)?;
        Ok(())
    }

    #[test]
    fn a_long_window_is_read_forward_only_in_a_step() -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = Device::flex().autodiff();
        let reader = Reader::load(&path, device.clone())?;
        let pool = linear(HIDDEN, 1, &device);
        let (short, long) = (text(1, 3), text(2, 70));
        let both: Vec<&[Text]> = vec![std::slice::from_ref(&short), std::slice::from_ref(&long)];
        let free = floats(pool_texts(&reader, &pool, &both, &device, None)?)?;
        let bounded = floats(pool_texts(&reader, &pool, &both, &device, Some(64))?)?;
        let furthest = free
            .iter()
            .zip(&bounded)
            .map(|(x, y)| (x - y).abs())
            .fold(0f32, f32::max);
        assert!(furthest < 1e-5, "bounded matches unbounded, to {furthest}");
        let read = |text: &Text| -> Result<Tensor<2>, String> {
            let group: Vec<&[Text]> = vec![std::slice::from_ref(text)];
            pool_texts(&reader, &pool, &group, &device, Some(64))
        };
        assert!(!read(&long)?.is_tracked());
        let grads = read(&short)?.sum().backward();
        assert!(pool.weight.val().grad(&grads).is_some());
        Ok(())
    }

    fn sourced(sources: Vec<Text>, scales: usize) -> Observation {
        Observation {
            tape: [0u8; 32],
            cut: 1,
            at: view::Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            listing: (b"test".to_vec(), b"fixed".to_vec()),
            origin: "test".into(),
            book_seq: None,
            sources,
            missing_sources: 0,
            one_in: 1,
            bid: None,
            ask: None,
            last_print: None,
            payout_limit: None,
            settlement_scale: None,
            reference_scale: None,
            quotes: [None, None, None],
            realized_vol_ticks: 0.0,
            recent_flow_rate: 0.0,
            recall_max_sim: 0.0,
            latest: Arc::new([0.; P]),
            neighbors: Arc::new(Vec::new()),
            statements: Vec::new(),
            declaration: Arc::new([0.; F]),
            filtered: Arc::new(vec![[0.; P]; scales]),
            filtered_std: Arc::new(vec![[0.; P]; scales]),
            filtered_grad: Arc::new(vec![[0.; P]; scales]),
            filter_rates: Arc::new(vec![1.; scales]),
            event_filtered: Arc::new([0.; P]),
            event_filtered_std: Arc::new([0.; P]),
            event_filtered_grad: Arc::new([0.; P]),
            event_rate: 0.5,
            own: Arc::new([0.; F]),
            touch: [0.; TOUCH],
        }
    }

    #[test]
    fn a_fixed_reader_reads_through_its_coder_what_it_reads_itself(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = crate::world::device("flex")?;
        let network = World::new(
            Reader::load(&path, device.clone())?,
            &device,
            Architecture::default(),
        )?;
        let scales = network.log_rates.val().dims()[0];
        let texts = [text(1, 3), text(2, 70), text(3, 200)];
        let rows = [
            sourced(vec![texts[0].clone(), texts[1].clone()], scales),
            sourced(
                vec![texts[2].clone(), texts[0].clone(), texts[0].clone()],
                scales,
            ),
            sourced(Vec::new(), scales),
        ];
        let rows: Vec<&Observation> = rows.iter().collect();
        let coder = network.valid().coder(None)?;
        let own = floats(network.valid().state(&rows)?)?;
        let fixed = floats(network.valid().state_with(&rows, Some(&coder))?)?;
        assert_eq!(own.len(), fixed.len());
        let furthest = own
            .iter()
            .zip(&fixed)
            .map(|(x, y)| (x - y).abs())
            .fold(0f32, f32::max);
        let largest = own.iter().map(|x| x.abs()).fold(0f32, f32::max);
        assert!(
            furthest <= 1e-4 * largest.max(1.),
            "fixed states off by {furthest} of {largest}"
        );
        assert_eq!(coder.counts(), (3, 0));
        let grads = network.state_with(&rows, Some(&coder))?.sum().backward();
        assert!(network.text.weight.val().grad(&grads).is_some());
        assert!(network.pool.weight.val().grad(&grads).is_none());
        assert!(burn::optim::GradientsParams::from_grads(grads, &network.reader).is_empty());
        Ok(())
    }

    /// Global multi-passage softmax equivalence: `pool_texts` over a multi-passage group equals
    /// concatenating the token states & pooling logits of all passages and running one global softmax.
    #[test]
    fn texts_pooled_in_padded_batches_match_global_multi_passage_softmax(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = Device::flex();
        let reader = Reader::load(&path, device.clone())?;
        let pool = linear(HIDDEN, 1, &device);
        let (a, b, c, d, none) = (
            text(1, 3),
            text(2, 70),
            text(3, 64),
            text(4, 200),
            text(5, 0),
        );
        let long = text(6, MAX_LEN + 37);
        let groups: Vec<Vec<Text>> = vec![
            vec![a.clone(), b.clone()],
            Vec::new(),
            vec![c.clone()],
            vec![a.clone(), a.clone()],
            vec![b.clone(), c.clone(), d.clone()],
            vec![none.clone(), a.clone()],
            vec![none],
            vec![long.clone(), a.clone()],
        ];
        let mut expected = Vec::new();
        for group in &groups {
            let stated: Vec<&Text> = group.iter().filter(|t| !t.tokens.is_empty()).collect();
            if stated.is_empty() {
                expected.extend(vec![0.0f32; HIDDEN]);
                continue;
            }
            let mut all_states = Vec::new();
            for t in &stated {
                all_states.push(reader.states(&t.tokens)?);
            }
            let cat = Tensor::cat(all_states, 0);
            let attn = softmax(pool.forward(cat.clone()), 0);
            expected.extend(floats(attn.transpose().matmul(cat))?);
        }
        let slices: Vec<&[Text]> = groups.iter().map(Vec::as_slice).collect();
        let pooled = floats(pool_texts(&reader, &pool, &slices, &device, None)?)?;
        assert_eq!(pooled.len(), expected.len());
        let mut furthest = 0f32;
        let mut largest = 0f32;
        for (x, y) in pooled.iter().zip(&expected) {
            furthest = furthest.max((x - y).abs());
            largest = largest.max(y.abs());
        }
        assert!(largest > 0.01);
        assert!(furthest < 1e-4, "furthest by {furthest}");
        for group in [1, 6] {
            assert!(pooled[group * HIDDEN..(group + 1) * HIDDEN]
                .iter()
                .all(|x| *x == 0.));
        }
        Ok(())
    }

    #[test]
    fn cpu_coding_microbatch_span_bounds_padded_area_and_preserves_cuda_budget() {
        // Short 40-token passages cap at CPU_CODING_MAX_TEXTS = 8 (8 * 40 = 320 <= 1024).
        let short = vec![40usize; 20];
        assert_eq!(
            coding_microbatch_span(&short, |&n| n, false, SWEEP_TOKENS),
            CPU_CODING_MAX_TEXTS
        );
        // Long 512-token passages cap at 2 (2 * 512 = 1024 <= 1024, 3 * 512 = 1536 > 1024).
        let long = vec![512usize; 10];
        assert_eq!(
            coding_microbatch_span(&long, |&n| n, false, SWEEP_TOKENS),
            2
        );
        // Single extra-long passage (> 1024 tokens) still makes progress with batch = 1.
        let huge = vec![1_500usize, 1_600usize];
        assert_eq!(
            coding_microbatch_span(&huge, |&n| n, false, SWEEP_TOKENS),
            1
        );
        // CUDA path preserves full SWEEP_TOKENS budget across all 20 short passages.
        assert_eq!(
            coding_microbatch_span(&short, |&n| n, true, SWEEP_TOKENS),
            20
        );
    }
}
