use super::history::{Neighbor, Text, F, TOUCH};
use super::memory::{Code, Recall, Weights, CODE};
use crate::subject::SUBJECT_KINDS;
use super::{Award, Estimate, Law, Measure, Native, Observation, Query, MEASURES, QUERY};
use crate::number::{count, count_of, float_of_usize, index_of, rational, NUMBER};
use burn::{
    module::{Module, Param},
    nn::{LayerNorm, LayerNormConfig, Linear, LinearConfig},
    prelude::*,
    tensor::{
        activation::{gelu, sigmoid, softmax},
        IndexingUpdateOp, TensorData,
    },
};
use exact::num::Mag;
use reading::{
    encoder::{HIDDEN, MAX_LEN},
    governance::Reader,
    semantic::model::SemanticHeads,
};
use super::readings::{tokens_digest, Store};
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
// classified(measured_machine): a neighbour's two flags: whether a declaration links it, whether it has a text code
/// A neighbour's flags beside its age: whether the listing's declaration links it, and whether it
/// has a text code.
const NEIGHBOR_FLAGS: usize = 2;
/// A neighbour's context beside its features: its signed age, then its flags.
const NEIGHBOR_CONTEXT: usize = NUMBER + NEIGHBOR_FLAGS;
fn context_of(m: &Neighbor) -> [f32; NEIGHBOR_CONTEXT] {
    let mut context = [0.; NEIGHBOR_CONTEXT];
    let (age, flags) = context.split_at_mut(NUMBER);
    age.copy_from_slice(&m.age);
    flags.copy_from_slice(&[f32::from(m.declared), f32::from(m.code.is_some())]);
    context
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
        // Axis 0 is never attended. Two examples in a minibatch may have different
        // information cuts, including two successive reads of the very same book.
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
/// The longest window a training step reads with the reader's gradient. Under the gradient's graph
/// a window keeps its attention maps through the step, 12 heads by its length squared in each of
/// 12 layers: by their shapes, about 0.45 GB at 512 tokens and 29 GB at the 4,096 a governing
/// document's windows run to, past the L4's 23 GB. A fit on 2002Z's set ran out of device memory at
/// the same step twice before this bound, with 6.2 GB of the card free.
const GRADIENT_TOKENS: usize = 512;
/// One pooled reader vector per group of texts `[groups, HIDDEN]`: each distinct text pooled by
/// learned attention over its tokens, a group's texts averaged, an empty group zero.
///
/// Every text is cut into windows of at most `MAX_LEN` tokens, and every window, of a short text or
/// of a long document alike, is read in the reader's padded batches of fixed shapes, its padding
/// given no attention. Each window gives its largest pooling logit, the sum of its tokens' weights
/// under it, and the weighted sum of its states; a text's windows combine exactly by their largest
/// logit, so a document of many windows is pooled as attention over all its tokens without ever
/// holding them at once. The groups' averages are one product with the matrix of which texts each
/// group holds.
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
    let mut windows = Vec::<&[u32]>::new();
    let mut of_text = Vec::with_capacity(unique_tokens.len());
    for tokens in &unique_tokens {
        let first = windows.len();
        windows.extend(tokens.chunks(MAX_LEN));
        of_text.push(first..windows.len());
    }
    // Per window, in the order the batches give them: its largest logit `[w, 1]`, its weights'
    // sum `[w, 1]` and its weighted states `[w, HIDDEN]`.
    let mut place = vec![None; windows.len()];
    let (mut maxima, mut sums, mut weighted) = (Vec::new(), Vec::new(), Vec::new());
    let mut made = 0;
    // A batch's windows pooled by `pool`, on the device the batch was read on: `of` names each
    // row's window among all of them. Each row's largest logit, its weights' sum and its weighted
    // states.
    let mut take = |pool: &Linear, batch: reading::governance::Padded, of: &[usize]| {
        let [rows, padded, _] = batch.states.dims();
        let mut unread = vec![0f32; rows * padded];
        for (row, (window, len)) in batch.rows.iter().enumerate() {
            unread[row * padded + len..(row + 1) * padded].fill(f32::NEG_INFINITY);
            place[of[*window]] = Some(made + row);
        }
        made += rows;
        let on = batch.states.device();
        let unread = Tensor::<3>::from_data(TensorData::new(unread, [rows, padded, 1]), &on);
        let logits = pool.forward(batch.states.clone()) + unread;
        let largest = logits.clone().max_dim(1);
        let weights = (logits - largest.clone()).exp();
        [
            largest.reshape([rows, 1]),
            weights.clone().sum_dim(1).reshape([rows, 1]),
            (weights * batch.states).sum_dim(1).reshape([rows, HIDDEN]),
        ]
    };
    // A training step takes the reader's gradient through every window of at most `gradient`
    // tokens. A longer window (a governing document read whole) it reads with the reader's inner
    // weights, which record no graph, one window at a time: its attention maps go a layer at a
    // time, as an inference read's do, where under the gradient's graph every layer's would stay
    // until the window was read (`GRADIENT_TOKENS`). Its figures join the step as constants. A read
    // with no gradient (`None`) reads every window in padded batches.
    let (taught, forward): (Vec<usize>, Vec<usize>) = (0..windows.len())
        .partition(|&w| gradient.is_none_or(|limit| windows[w].len() <= limit));
    let taught_windows: Vec<&[u32]> = taught.iter().map(|&w| windows[w]).collect();
    for batch in reader.states_padded(&taught_windows)? {
        let [largest, sum, sum_states] = take(pool, batch, &taught);
        maxima.push(largest);
        sums.push(sum);
        weighted.push(sum_states);
    }
    if !forward.is_empty() {
        let (inner, inner_pool) = (reader.valid(), pool.valid());
        for &w in &forward {
            for batch in inner.states_padded(&[windows[w]])? {
                let rows = batch.states.dims()[0];
                let constant = |t: Tensor<2>, width: usize| -> Result<Tensor<2>, String> {
                    Ok(Tensor::from_data(TensorData::new(floats(t)?, [rows, width]), device))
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
            .map(|w| place[w].map(index_of).ok_or_else(|| "a window that was not read".to_owned()))
            .collect()
    };
    let select = |t: &Tensor<2>, at: Vec<i64>| {
        let len = at.len();
        t.clone().select(0, Tensor::<1, Int>::from_data(TensorData::new(at, [len]), device))
    };
    // Texts of one window are that window's weighted states over its sum; a text of several
    // combines them under its largest logit.
    let mut pooled = Vec::with_capacity(of_text.len());
    for range in &of_text {
        let at = rows_of(range)?;
        if at.len() == 1 {
            pooled.push(select(&weighted, at.clone()) / select(&sums, at));
            continue;
        }
        let m = select(&maxima, at.clone());
        let top = m.clone().max_dim(0);
        let scale = (m - top).exp();
        let z = (select(&sums, at.clone()) * scale.clone()).sum_dim(0);
        let v = (select(&weighted, at) * scale).sum_dim(0);
        pooled.push(v / z);
    }
    let pooled = Tensor::cat(pooled, 0);
    // Which texts each group holds, each at one over the group's count: a group's row times the
    // pooled vectors is the average of its texts, and an empty group's row is zero.
    let texts = of_text.len();
    let mut holds = vec![0f32; groups.len() * texts];
    for (g, group) in groups.iter().enumerate() {
        let stated = group.iter().filter(|text| !text.tokens.is_empty()).count();
        for text in group.iter().filter(|text| !text.tokens.is_empty()) {
            holds[g * texts + index[&text.key]] += 1. / float_of_usize(stated);
        }
    }
    let holds = Tensor::<2>::from_data(TensorData::new(holds, [groups.len(), texts]), device);
    Ok(holds.matmul(pooled))
}

/// What codes a subject's statements: the reader, its pooling and the code map, copied from one
/// checkpoint's weights (`NEIGHBORHOOD.md`).
///
/// Its weights never change, so a text's pooled reading is a function of the text alone: each
/// distinct text is read once and its pooled vector held, and a subject's code is the code map of
/// the mean of its texts' held vectors, as `pool_texts` averages them. A series states one rules
/// text for every market of it; it is read once, not once a market. Where the run keeps readings
/// (`readings`), a text read by any earlier run of the same weights is found there and not read.
#[derive(Clone)]
pub struct Coder {
    reader: Reader,
    pool: Linear,
    device: Device,
    held: Arc<std::sync::Mutex<Held>>,
    /// Readings kept on disk under the digest of this coder's reader and pooling weights.
    kept: Option<Arc<Store>>,
    /// The code map's weights on the host, `[HIDDEN, CODE]` row-major: a code is computed here,
    /// not on the device, from a reading held, found or read.
    code_map: Arc<Vec<f32>>,
}
/// A text this coder holds no reading of: its key, the text, and the digest of its tokens where
/// readings are kept.
struct Unread<'a> {
    key: [u8; 32],
    text: &'a Text,
    tokens: Option<[u8; 32]>,
}
/// Each distinct text's pooled reading held in memory, by the text's key, and how many readings
/// this coder has made and how many it found kept.
#[derive(Default)]
struct Held {
    readings: BTreeMap<[u8; 32], Arc<[f32; HIDDEN]>>,
    read: u64,
    found: u64,
}
impl Coder {
    /// The readings this coder has made, and those it found kept by an earlier run.
    pub fn counts(&self) -> (u64, u64) {
        let held = match self.held.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        (held.read, held.found)
    }
    /// The digest readings of this coder are kept under, where it keeps them.
    pub fn kept_under(&self) -> Option<[u8; 32]> {
        self.kept.as_ref().map(|kept| *kept.coder())
    }
    /// Each group's mean reading, `[groups, HIDDEN]` row-major: each distinct text's pooled reading
    /// held, found kept or read now and kept, and a group's texts averaged as `pool_texts` averages
    /// them, an empty group zero.
    pub(super) fn means(&self, groups: &[&[Text]]) -> Result<Vec<f32>, String> {
        let mut held = match self.held.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        // The texts not held, each once.
        let mut fresh: BTreeMap<[u8; 32], &Text> = BTreeMap::new();
        for group in groups {
            for text in group.iter().filter(|text| !text.tokens.is_empty()) {
                if !held.readings.contains_key(&text.key) {
                    fresh.entry(text.key).or_insert(text);
                }
            }
        }
        // Those an earlier run kept are found; the rest are read now, and kept.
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
            let alone: Vec<[Text; 1]> = unread.iter().map(|u| [u.text.clone()]).collect();
            let alone: Vec<&[Text]> = alone.iter().map(|one| one.as_slice()).collect();
            let vectors = floats(pool_texts(&self.reader, &self.pool, &alone, &self.device, None)?)?;
            let (whole, rest) = vectors.as_chunks::<HIDDEN>();
            if !rest.is_empty() || whole.len() != unread.len() {
                return Err("readings of the wrong width".into());
            }
            for (u, vector) in unread.iter().zip(whole) {
                // The reading kept is the reading: this one, or the one another run kept first.
                let reading = match (&self.kept, &u.tokens) {
                    (Some(kept), Some(tokens)) => kept.put(tokens, vector)?,
                    (None, None) => *vector,
                    (Some(_), None) | (None, Some(_)) => return Err("a reading without its tokens".into()),
                };
                held.readings.insert(u.key, Arc::new(reading));
            }
            held.read += u64::try_from(unread.len()).map_err(|_| "a count of texts")?;
        }
        // Each group's mean of its texts' readings; an empty group reads zero.
        let mut means = vec![0f32; groups.len() * HIDDEN];
        for (g, group) in groups.iter().enumerate() {
            let stated: Vec<&Text> = group.iter().filter(|text| !text.tokens.is_empty()).collect();
            let row = &mut means[g * HIDDEN..(g + 1) * HIDDEN];
            for text in &stated {
                let vector = held.readings.get(&text.key).ok_or("a text that was not read")?;
                for (slot, x) in row.iter_mut().zip(vector.iter()) {
                    *slot += x / float_of_usize(stated.len());
                }
            }
        }
        drop(held);
        Ok(means)
    }
    /// Each group's text code.
    pub(super) fn codes(&self, groups: &[&[Text]]) -> Result<Vec<Code>, String> {
        let means = self.means(groups)?;
        // The code map on the host, row by row in one order: a code is the same on every device and
        // in every run, and a coder whose readings are all found never touches the device.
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
            .map(|mean| {
                let mut code = [0f32; CODE];
                for (x, column) in mean.iter().zip(map) {
                    for (slot, w) in code.iter_mut().zip(column) {
                        *slot += x * w;
                    }
                }
                code
            })
            .collect())
    }
    /// Read every text of `texts` that no run of these weights has kept, and keep it: a sweep
    /// ahead of the passes over a recording (`zstar-state texts`), so a pass finds its texts read.
    ///
    /// The texts are read in order of length, a call at a time of at most [`SWEEP_TOKENS`]
    /// tokens, so the reader's padded batches of one length bucket are full where a pass's are
    /// a few texts each. Each is read alone, as [`Self::codes`] reads it, and the reading kept is
    /// the reading ([`Store::put`]). Two texts of one token sequence are one reading.
    pub fn keep(&self, texts: &[Text]) -> Result<Kept, String> {
        self.keep_in(texts, SWEEP_TOKENS)
    }
    /// [`Self::keep`], a call at a time of at most `call` tokens, or of one text longer than that.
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
        let mut rest = fresh.as_slice();
        while !rest.is_empty() {
            let mut take = 0;
            let mut tokens = 0;
            for (_, text) in rest {
                if take > 0 && tokens + text.tokens.len() > call {
                    break;
                }
                tokens += text.tokens.len();
                take += 1;
            }
            let (call, after) = rest.split_at(take);
            let alone: Vec<[Text; 1]> = call.iter().map(|(_, text)| [(*text).clone()]).collect();
            let alone: Vec<&[Text]> = alone.iter().map(|one| one.as_slice()).collect();
            let vectors = floats(pool_texts(&self.reader, &self.pool, &alone, &self.device, None)?)?;
            let (whole, left) = vectors.as_chunks::<HIDDEN>();
            if !left.is_empty() || whole.len() != call.len() {
                return Err("readings of the wrong width".into());
            }
            for ((digest, _), vector) in call.iter().zip(whole) {
                kept.put(digest, vector)?;
            }
            done.read += u64::try_from(call.len()).map_err(|_| "a count of texts")?;
            done.tokens += u64::try_from(tokens).map_err(|_| "a count of tokens")?;
            rest = after;
        }
        Ok(done)
    }
}
// classified(measured_machine): tokens of texts read in one pooling call of a sweep
/// Tokens read in one pooling call of a sweep ([`Coder::keep`]): their states, padded to their
/// length bucket (at most twice the tokens), stay under a gigabyte of device memory at `HIDDEN`
/// floats each.
pub const SWEEP_TOKENS: usize = 1 << 17;
/// What a sweep came to: texts it found kept, texts it read and kept, and the tokens it read.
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
/// Cross-attention from a row's own tokens to the tokens of the subjects bearing on it
/// (`NEIGHBORHOOD.md`). Each row attends only to its own neighbours, and the learned recall score of
/// each neighbour against the row enters the logits, which is what trains the recall maps.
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
        }
    }
    /// `x`: the rows' tokens `[n, t, width]`; `m`: each row's neighbour tokens `[n, slots, width]`;
    /// `bias`: each slot's recall score against its row, and minus infinity for an empty slot.
    fn forward(&self, x: Tensor<3>, m: Tensor<3>, bias: Tensor<2>) -> Tensor<3> {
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
        let scores = q
            .matmul(split(&self.k).swap_dims(2, 3))
            .div_scalar(float_of_usize(dim).sqrt())
            + bias.reshape([n, 1, 1, slots]);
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
#[derive(Module, Debug)]
pub(super) struct World {
    pub reader: Reader,
    /// The reader's compositional heads: span, relation and composer, which score a listing's
    /// readings over its governing text. Trained in the same step as everything else.
    pub semantic: SemanticHeads,
    pub(super) pool: Linear,
    text: Linear,
    /// Learned unconstrained parameters for continuous-time exponential filter decay
    /// rates (`lambda_k = softplus(log_rates[k]) + eps` in s^-1). Width is `Architecture::scales`.
    log_rates: Param<Tensor<1>>,
    /// Learned unconstrained per-measure base Student-t degrees-of-freedom parameters
    /// (`nu = softplus(tail_df[m] + ctx) + eps > 0`), with no finite-variance floor.
    tail_df: Param<Tensor<1>>,
    channels: Vec<Linear>,
    /// Per subject kind: its learned embedding, its own projection of a neighbour's features, and its
    /// recall key map; the row's recall query map; the null neighbour every row may attend to.
    neighbor_kind: Param<Tensor<2>>,
    neighbor_features: Vec<Linear>,
    neighbor_context: Linear,
    null_neighbor: Param<Tensor<2>>,
    recall_key: Vec<Linear>,
    recall_query: Linear,
    /// The text code of a subject's statements (`NEIGHBORHOOD.md`), its token in a neighbour, and
    /// the text parts of the recall key (per kind) and query.
    text_code: Linear,
    code_token: Linear,
    recall_key_text: Vec<Linear>,
    recall_query_text: Linear,
    cross: Cross,
    touch: Linear,
    blocks: Vec<Block>,
    norm: LayerNorm,
    intervention: Linear,
    query: Linear,
    combine: Linear,
    output: Linear,
    award: Linear,
    term: Linear,
    member: Linear,
    joint: Linear,
    energy: Linear,
}
// classified(measured_machine): the seed every network is drawn from; any fixed value serves, and a network's weights are a function of it
/// The seed every network is drawn from.
const DRAWN_FROM: u64 = 0x7a73_7461_7277_6f72;
/// Held while a network is drawn: the CPU backend draws from one generator for its whole process,
/// so two networks drawn at once must not interleave their draws. A process draws its networks
/// before it runs anything else that draws on the CPU backend (a step's dropout, a test's own
/// layers), which would interleave with them too.
static DRAWING: std::sync::Mutex<()> = std::sync::Mutex::new(());
/// The digest of modules' weights as they stand: each float tensor's shape and values, in the
/// order the modules visit them.
struct Digesting {
    hash: Sha256,
    fault: Option<String>,
}
/// Reads every float parameter of a module once, which draws each one not yet drawn.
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
    /// A network of architecture `a` reading with `reader`, on `d`.
    ///
    /// Its initial weights are drawn on the CPU from one seed, in one order, and only then moved to
    /// `d`. So they are a function of the architecture and the reader alone: every run starts from
    /// the same network on any device, and a text's reading under a network no step has changed is
    /// the same in every run, which is what lets a reading be kept across runs (`readings`).
    pub fn new(reader: Reader, d: &Device, a: Architecture) -> Self {
        let host = Device::flex().autodiff();
        let drawn = {
            let _drawing = match DRAWING.lock() {
                Ok(held) => held,
                Err(poisoned) => poisoned.into_inner(),
            };
            host.seed(DRAWN_FROM);
            let drawn = Self::drawn(reader, &host, a);
            // Burn draws a parameter when it is first read, on whatever device it stands on then:
            // read every one here, in the module's order, so each is drawn from this seed on the CPU
            // and none later on `d` from another generator.
            drawn.visit(&mut Drawing);
            drawn
        };
        drawn.fork(d)
    }
    fn drawn(reader: Reader, d: &Device, a: Architecture) -> Self {
        let width = a.width;
        let init_rates: Vec<f32> = (0..a.scales).map(|k| -2. * float_of_usize(k)).collect();
        let log_rates = Param::from_tensor(Tensor::from_data(
            TensorData::new(init_rates, [a.scales]),
            d,
        ));
        let tail_df = Param::from_tensor(Tensor::zeros([MEASURES], d));
        Self {
            reader,
            semantic: SemanticHeads::new(d),
            pool: linear(HIDDEN, 1, d),
            text: linear(HIDDEN, width, d),
            log_rates,
            tail_df,
            channels: (0..3 + a.scales).map(|_| linear(F, width, d)).collect(),
            neighbor_kind: Param::from_tensor(Tensor::zeros([SUBJECT_KINDS, width], d)),
            neighbor_features: (0..SUBJECT_KINDS).map(|_| linear(F, width, d)).collect(),
            neighbor_context: linear(NEIGHBOR_CONTEXT, width, d),
            null_neighbor: Param::from_tensor(Tensor::zeros([1, width], d)),
            recall_key: (0..SUBJECT_KINDS).map(|_| linear(F, a.recall, d)).collect(),
            recall_query: linear(F, a.recall, d),
            text_code: proportional(HIDDEN, CODE, d),
            code_token: proportional(CODE, width, d),
            recall_key_text: (0..SUBJECT_KINDS).map(|_| proportional(CODE, a.recall, d)).collect(),
            recall_query_text: proportional(CODE, a.recall, d),
            cross: Cross::new(d, a),
            touch: linear(TOUCH, width, d),
            blocks: (0..a.blocks).map(|_| Block::new(d, a)).collect(),
            norm: norm(width, d),
            intervention: linear(F, width, d),
            query: linear(QUERY, width, d),
            combine: linear(2 * width, width, d),
            output: linear(width, 10, d),
            award: linear(8, width, d),
            term: linear(4, width, d),
            member: linear(width * 2, width, d),
            joint: linear(width, width, d),
            energy: linear(width, 1, d),
        }
    }
    pub fn decay_rates(&self) -> Result<Vec<f32>, String> {
        floats(softplus(self.log_rates.val()).add_scalar(f32::EPSILON))
    }
    pub fn tail_df_base(&self) -> Result<Vec<f32>, String> {
        floats(softplus(self.tail_df.val()).add_scalar(f32::EPSILON))
    }
    fn device(&self) -> Device {
        self.text.weight.val().device()
    }
    /// Keyed structural, learned-filter, book and text tokens. All public heads
    /// share this representation; intervention inputs enter later.
    /// Each row's neighbour tokens `[n, slots, width]` and their recall scores `[n, slots]`. Slot 0
    /// of every row is the null neighbour (score 0), the row's neighbours follow, and a row with
    /// fewer than the most has empty slots scored minus infinity.
    fn neighborhood(
        &self,
        rows: &[&Observation],
        statements: Option<Tensor<2>>,
    ) -> Result<(Tensor<3>, Tensor<2>), String> {
        let device = self.device();
        let width = self.text.weight.val().dims()[1];
        let dims = self.recall_query.weight.val().dims()[1];
        let n = rows.len();
        let all: Vec<(usize, &Neighbor)> = rows
            .iter()
            .enumerate()
            .flat_map(|(i, o)| o.neighbors.iter().map(move |m| (i, m)))
            .collect();
        // Slots come in powers of two, so a step's shapes come from a few sizes whatever its rows'
        // neighbours number; the slots past a row's neighbours are empty and score minus infinity.
        let slots = (1 + rows.iter().map(|o| o.neighbors.len()).fold(0, usize::max)).next_power_of_two();
        // Positions in the stacked rows [null, empty, neighbour 0, neighbour 1, ...].
        let mut place = Vec::with_capacity(n * slots);
        let mut empty = Vec::with_capacity(n * slots);
        // classified(measured_machine): the stacked rows begin with the null and the empty token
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
        if all.is_empty() {
            let stacked = Tensor::cat(vec![self.null_neighbor.val(), zero], 0);
            let tokens = stacked.select(0, place).reshape([n, slots, width]);
            return Ok((tokens, unseen));
        }
        let count = all.len();
        let features = matrix(all.iter().map(|(_, m)| m.latest), &device);
        // Each coded neighbour's text code; an uncoded neighbour's row stays zero and its coded flag
        // says so.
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
            keys = keys.select_assign(
                0,
                at,
                self.recall_key[kind].forward(own) + self.recall_key_text[kind].forward(text),
                IndexingUpdateOp::Assign,
            );
        }
        let kinds = Tensor::<1, Int>::from_data(
            TensorData::new(all.iter().map(|(_, m)| index_of(m.kind)).collect(), [count]),
            &device,
        );
        let context = matrix(all.iter().map(|(_, m)| context_of(m)), &device);
        let tokens = projected
            + self.code_token.forward(codes)
            + self.neighbor_kind.val().select(0, kinds)
            + self.neighbor_context.forward(context);
        // The row's own code, read from its own statements in this step's one reading of the texts,
        // so the reader and the code map learn from the attention they key.
        let own = self
            .text_code
            .forward(statements.ok_or("neighbours, and no reading of the rows' statements")?);
        let queries = self
            .recall_query
            .forward(matrix(rows.iter().map(|o| *o.latest), &device))
            + self.recall_query_text.forward(own);
        let owner = Tensor::<1, Int>::from_data(
            TensorData::new(all.iter().map(|(i, _)| index_of(*i)).collect(), [count]),
            &device,
        );
        let scores = (queries.select(0, owner) * keys)
            .sum_dim(1)
            .div_scalar(float_of_usize(dims).sqrt());
        let stacked = Tensor::cat(vec![self.null_neighbor.val(), zero, tokens], 0);
        let tokens = stacked.select(0, place.clone()).reshape([n, slots, width]);
        // classified(measured_machine): the null and the empty token score zero before any mask
        let scored = Tensor::cat(vec![Tensor::<2>::zeros([2, 1], &device), scores], 0)
            .select(0, place)
            .reshape([n, slots]);
        Ok((tokens, scored + unseen))
    }
    /// The recall maps as they stand, for the history's memory (`NEIGHBORHOOD.md`).
    pub fn recall(&self, neighbors: usize, probes: usize) -> Result<Recall, String> {
        let map = |l: &Linear| -> Result<Weights, String> {
            let bias = match &l.bias {
                Some(bias) => Some(floats(bias.val())?),
                None => None,
            };
            Ok((floats(l.weight.val())?, bias))
        };
        Recall::new(
            neighbors,
            probes,
            self.recall_query.weight.val().dims()[1],
            self.recall_key.iter().map(map).collect::<Result<_, _>>()?,
            self.recall_key_text.iter().map(map).collect::<Result<_, _>>()?,
            map(&self.recall_query)?,
            map(&self.recall_query_text)?,
        )
    }
    /// The reader, its pooling and the code map as they stand, for the history to code subjects,
    /// keeping its readings under `kept` where given: under the digest of the reader's and the
    /// pooling's weights as they stand, so a reading kept is found again only by a coder of the
    /// same weights, whatever trained them.
    pub fn coder(&self, kept: Option<&Path>) -> Result<Coder, String> {
        let kept = match kept {
            Some(root) => {
                let mut digesting = Digesting {
                    hash: Sha256::new(),
                    fault: None,
                };
                digesting.hash.update(b"zstar coder\0");
                self.reader.visit(&mut digesting);
                self.pool.visit(&mut digesting);
                if let Some(fault) = digesting.fault {
                    return Err(fault);
                }
                Some(Arc::new(Store::open(root, digesting.hash.finalize().into())?))
            }
            None => None,
        };
        let code_map = floats(self.text_code.weight.val())?;
        if code_map.len() != HIDDEN * CODE {
            return Err("a code map of the wrong shape".into());
        }
        Ok(Coder {
            reader: self.reader.clone(),
            pool: self.pool.clone(),
            device: self.device(),
            held: Arc::default(),
            kept,
            code_map: Arc::new(code_map),
        })
    }
    pub fn state(&self, rows: &[&Observation]) -> Result<Tensor<2>, String> {
        self.state_with(rows, None)
    }
    /// The rows' states, their texts read through the reader as it stands, or, where `fixed` is
    /// given, a coder of this network's reader and pooling: then each text's reading is the coder's,
    /// found kept or read once, and the step reads it as a constant, so neither the reader nor its
    /// pooling takes a gradient and no window is read in the step.
    pub fn state_with(&self, rows: &[&Observation], fixed: Option<&Coder>) -> Result<Tensor<2>, String> {
        if rows.is_empty() {
            return Err("empty state batch".into());
        }
        let device = self.device();
        let n = rows.len();
        let scales = self.log_rates.val().dims()[0];
        if rows.iter().any(|o| {
            o.filtered.len() != scales
                || o.filtered_grad.len() != scales
                || o.filter_rates.len() != scales
        }) {
            return Err("observation filter scale count mismatch".into());
        }
        let rates = softplus(self.log_rates.val()).add_scalar(f32::EPSILON);
        let mut tokens = Vec::with_capacity(5 + scales);
        tokens.push(self.channels[0].forward(matrix(rows.iter().map(|o| *o.latest), &device)));
        tokens.push(self.channels[1].forward(matrix(rows.iter().map(|o| *o.declaration), &device)));
        tokens.push(self.channels[2].forward(matrix(rows.iter().map(|o| *o.variance), &device)));
        // RTRL differentiable continuous-time filter transport:
        // s_diff(lambda) = s_cut + (ds/dlambda)_cut * (lambda - lambda_cut).
        for k in 0..scales {
            let s_cut = matrix(rows.iter().map(|o| o.filtered[k]), &device);
            let g_cut = matrix(rows.iter().map(|o| o.filtered_grad[k]), &device);
            let r_cut = Tensor::<2>::from_data(
                TensorData::new(rows.iter().map(|o| o.filter_rates[k]).collect(), [n, 1]),
                &device,
            );
            let r_now = rates.clone().narrow(0, k, 1).unsqueeze::<2>();
            let s_diff = s_cut + g_cut * (r_now - r_cut);
            tokens.push(self.channels[3 + k].forward(s_diff));
        }
        tokens.push(
            self.touch
                .forward(matrix(rows.iter().map(|o| o.touch), &device)),
        );
        // The rows' sources and, where any row has neighbours to key, their statements: read in one
        // pass, so a text both name is read once.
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
        tokens.push(self.text.forward(read.narrow(0, 0, n)));
        let width = self.text.weight.val().dims()[1];
        let n_tokens = tokens.len();
        let mut z = Tensor::cat(tokens, 1).reshape([n, n_tokens, width]);
        let (neighbors, bias) = self.neighborhood(rows, statements)?;
        z = self.cross.forward(z, neighbors, bias);
        for block in &self.blocks {
            z = block.forward(z);
        }
        Ok(self.norm.forward(z.mean_dim(1).reshape([n, width])))
    }
    pub fn forward_raw(&self, qs: &[&Query], z: Tensor<2>) -> Result<Tensor<2>, String> {
        let d = self.device();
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
        let act =
            self.intervention.forward(own) + self.query.forward(matrix(encoded.into_iter(), &d));
        let y = self
            .output
            .forward(gelu(self.combine.forward(Tensor::cat(vec![z, act], 1))));
        // The market enters each read as an offset on the read's own terms: its own side of the
        // quote, and for a settlement both sides, each as stated. How much of each side a
        // settlement takes is the model's (column 8), never a typed half. Where one side is
        // absent the other is taken whole, and a read with no quote has no offset.
        let n = qs.len();
        let mut first = Vec::with_capacity(n);
        let mut second = Vec::with_capacity(n);
        let mut both = Vec::with_capacity(n);
        let mut sole = Vec::with_capacity(n);
        let mut on_odds = Vec::with_capacity(n);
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
        }
        let column = |x: Vec<f32>| Tensor::<2>::from_data(TensorData::new(x, [n, 1]), &d);
        let (first, on_odds) = (column(first), column(on_odds));
        let share = sigmoid(y.clone().narrow(1, 8, 1));
        let anchor = (share.clone() * first.clone()
            + share.neg().add_scalar(1.) * column(second))
            * column(both)
            + first * column(sole);
        let odds = y.clone().narrow(1, 6, 1) + anchor * on_odds;
        // A read of a price is located in its frame: steps of the venue's grid from its quote
        // (`Query::frame`), where staying put is zero.
        let location = y.clone().narrow(1, 0, 1);
        let measure_idx: Vec<i64> = qs.iter().map(|q| index_of(q.measure.index())).collect();
        let base_df = self
            .tail_df
            .val()
            .select(
                0,
                Tensor::<1, Int>::from_data(TensorData::new(measure_idx, [qs.len()]), &d),
            )
            .reshape([qs.len(), 1]);
        // The learned tail index over (0, inf): no variance floor.
        let alpha = softplus(base_df + y.clone().narrow(1, 7, 1)).add_scalar(f32::EPSILON);
        // Columns: [0] location in the read's frame, [1] log scale in it, [2..5] fill logits,
        // [5] partial-fill mean fraction, [6] bounded settlement log-odds, [7] tail index (>0),
        // [8] the logit of the chance a price stays at its own quote.
        Ok(Tensor::cat(
            vec![
                location,
                // Smooth positive scale. Numerical precision is not an economic floor.
                softplus(y.clone().narrow(1, 1, 1))
                    .add_scalar(f32::EPSILON)
                    .log(),
                y.clone().narrow(1, 2, 3),
                sigmoid(y.clone().narrow(1, 5, 1)),
                odds,
                alpha,
                y.narrow(1, 9, 1),
            ],
            1,
        ))
    }
    /// The reads' outputs, their states' texts read as [`Self::state_with`] reads them.
    pub fn forward(
        &self,
        qs: &[&Query],
        prepared: Option<Tensor<2>>,
        fixed: Option<&Coder>,
    ) -> Result<Tensor<2>, String> {
        let d = self.device();
        let z = if let Some(z) = prepared {
            z.repeat_dim(0, qs.len())
        } else {
            // A batch may contain an entire ladder at one cut. Encode a
            // distinct observation exactly once. The gather's adjoint adds
            // gradients of every action, not just the last one at this cut.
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
                states
            } else {
                states.select(
                    0,
                    Tensor::<1, Int>::from_data(TensorData::new(index, [qs.len()]), &d),
                )
            }
        };
        self.forward_raw(qs, z)
    }
    /// The reads' estimates, their states' texts read as [`Self::state_with`] reads them.
    pub fn predict(
        &self,
        qs: &[&Query],
        prepared: Option<Tensor<2>>,
        fixed: Option<&Coder>,
    ) -> Result<Vec<Estimate>, String> {
        let raw = floats(self.forward(qs, prepared, fixed)?)?;
        qs.iter()
            .zip(raw.as_chunks::<9>().0)
            .map(|(q, x)| {
                if q.measure == Measure::Fill {
                    let max = x[2].max(x[3]).max(x[4]);
                    let weights = [x[2], x[3], x[4]].map(|y| (y - max).exp());
                    let sum = weights.iter().sum::<f32>();
                    let p = weights.map(|y| y / sum);
                    let mean = p[2] + p[1] * x[5];
                    // Midpoint of partial interval is not assumed: x[5] is learned.
                    return Ok(Estimate {
                        mean: f64::from(mean),
                        deviation: f64::from((p[2] + p[1] * x[5] * x[5] - mean * mean).max(0.).sqrt()),
                        df: None,
                        fill: Some(p),
                        law: None,
                    });
                }
                if let Some(full) = q.bounded() {
                    let prob = if x[6] >= 0. {
                        1. / (1. + (-x[6]).exp())
                    } else {
                        let e = x[6].exp();
                        e / (1. + e)
                    };
                    let mean = full * prob;
                    if !mean.is_finite() {
                        return Err("nonfinite response".into());
                    }
                    return Ok(Estimate {
                        mean: f64::from(mean),
                        deviation: f64::from(full * (prob * (1. - prob)).sqrt()),
                        df: None,
                        fill: None,
                        law: None,
                    });
                }
                // A read of a price: a law over its grid, in steps from its quote.
                let (quote, own) = q.frame().ok_or("a read of a value that is not a quoted price")?;
                let law = Law {
                    location: x[0],
                    log_scale: x[1],
                    alpha: x[7],
                    stays: own.then_some(x[8]),
                };
                if !law.location.is_finite()
                    || !law.log_scale.is_finite()
                    || !law.alpha.is_finite()
                    || law.alpha <= 0.
                {
                    return Err("nonfinite response".into());
                }
                let tick = f64::from(super::history::value(&quote.tick.to_q())?);
                Ok(Estimate {
                    mean: f64::from(super::history::value(&quote.price)?) + f64::from(law.location) * tick,
                    deviation: f64::from(law.log_scale).exp() * tick,
                    df: Some(law.alpha),
                    fill: None,
                    law: Some(law),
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
    pub fn scores_with_states(&self, domain: &Native, z: Tensor<2>) -> Result<Tensor<2>, String> {
        domain.cut()?;
        let n = domain.scope.len();
        let m = domain.outcomes.len();
        // Cross-subject attention is explicit and only within the ordered
        // scope of a joint question, never across independent minibatch rows.
        let width = z.dims()[1];
        let z = self.blocks[0]
            .forward(z.reshape([1, n, width]))
            .reshape([n, width]);
        let flat: Vec<&Award> = domain.outcomes.iter().flat_map(|row| row.iter()).collect();
        let award_emb = self.awards(&flat);
        let z_rep = if m > 1 { z.repeat_dim(0, m) } else { z };
        let bound = Tensor::cat(vec![z_rep, award_emb], 1);
        let rows = self
            .member
            .forward(bound)
            .tanh()
            .reshape([m, n, width])
            .sum_dim(1)
            .reshape([m, width]);
        Ok(self
            .energy
            .forward(gelu(self.joint.forward(rows)))
            .transpose())
    }
    pub fn scores(&self, domain: &Native) -> Result<Tensor<2>, String> {
        domain.cut()?;
        let z = self.state(&domain.scope.iter().map(Arc::as_ref).collect::<Vec<_>>())?;
        self.scores_with_states(domain, z)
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

    /// The digest of a module's weights as they stand.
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

    /// Two networks drawn for one architecture are one network, on any thread of one process. A
    /// coder of them keeps its readings under one digest, and the next coder of the same weights
    /// finds every reading the first made, reads none, and codes every group exactly as the first
    /// did; a coder of other pooling weights keeps its readings apart and finds none of them.
    #[test]
    fn a_reading_kept_is_found_by_the_next_coder_of_the_same_weights(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = crate::world::device("flex")?;
        let architecture = Architecture::default();
        let drawn = |device: Device| -> Result<World, String> {
            Ok(World::new(Reader::load(&path, device.clone())?, &device, architecture))
        };
        let first = drawn(device.clone())?;
        let second = std::thread::scope(|scope| scope.spawn(|| drawn(device.clone())).join())
            .map_err(|_| "a network drawn on another thread")??;
        assert_eq!(weights(&first)?, weights(&second)?, "two draws of one architecture are one network");

        let root = std::env::temp_dir().join(format!("zstar-coder-{}", std::process::id()));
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
        // The host's code map is the network's: each group's code is its mean reading under the
        // code map's forward, to rounding.
        let network = first.valid();
        let flex = Device::flex();
        let means: Vec<f32> = groups
            .iter()
            .flat_map(|group| {
                let held = match one.held.lock() {
                    Ok(guard) => guard,
                    Err(poisoned) => poisoned.into_inner(),
                };
                let mut mean = vec![0f32; HIDDEN];
                for text in group.iter() {
                    let reading = held.readings.get(&text.key).expect("a reading held");
                    for (slot, x) in mean.iter_mut().zip(reading.iter()) {
                        *slot += x / float_of_usize(group.len());
                    }
                }
                mean
            })
            .collect();
        let forward = floats(
            network
                .text_code
                .forward(Tensor::<2>::from_data(TensorData::new(means, [groups.len(), HIDDEN]), &flex)),
        )?;
        let furthest = forward
            .iter()
            .zip(made.iter().flatten())
            .map(|(x, y)| (x - y).abs())
            .fold(0f32, f32::max);
        assert!(furthest < 1e-5, "the host's codes are the code map's forward, to {furthest}");

        let mut other = second.valid();
        other.pool = linear(HIDDEN, 1, &Device::flex());
        let three = other.coder(Some(&root))?;
        assert_ne!(three.kept_under(), one.kept_under());
        three.codes(&groups)?;
        assert_eq!(three.counts(), (3, 0), "other weights find no reading of these");
        std::fs::remove_dir_all(&root)?;
        Ok(())
    }

    /// A sweep keeps a reading of every distinct token sequence it is given, a call of a few texts
    /// at a time, and keeps none twice: a second sweep of the same texts finds them all and reads
    /// none. A coder of the same weights then codes every group from what the sweep kept, reading
    /// nothing, and codes it as a coder that reads the texts itself does, to rounding.
    #[test]
    fn a_coder_after_a_sweep_reads_nothing_and_codes_alike() -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = crate::world::device("flex")?;
        let architecture = Architecture::default();
        let drawn = || -> Result<World, String> {
            Ok(World::new(Reader::load(&path, device.clone())?, &device, architecture))
        };
        let network = drawn()?;
        let root = std::env::temp_dir().join(format!("zstar-sweep-{}", std::process::id()));
        let fresh = std::env::temp_dir().join(format!("zstar-sweep-fresh-{}", std::process::id()));
        // Text 4 states text 2's tokens under another key: one reading. Text 5 states nothing.
        let mut same = text(2, 70);
        same.key = [4; 32];
        let texts = [text(1, 3), text(2, 70), text(3, 200), same, text(5, 0), text(6, 64)];
        let sweep = network.valid().coder(Some(&root))?;
        // Calls of at most 100 tokens: 3 and 64; 70; then 200 alone, longer than a call.
        let first = sweep.keep_in(&texts, 100)?;
        assert_eq!((first.found, first.read, first.tokens), (0, 4, 3 + 64 + 70 + 200));
        let again = sweep.keep_in(&texts, 100)?;
        assert_eq!((again.found, again.read), (4, 0), "a second sweep reads nothing");
        assert_eq!(sweep.counts(), (0, 0), "a sweep holds nothing in memory");

        let groups: Vec<&[Text]> = vec![&texts[..2], &texts[2..4], &texts[4..], &texts[..]];
        let after = drawn()?.valid().coder(Some(&root))?;
        assert_eq!(after.kept_under(), sweep.kept_under());
        let found = after.codes(&groups)?;
        // A coder holds readings by text key: five keys, two of them one token sequence.
        assert_eq!(after.counts(), (0, 5), "a coder after the sweep reads none of its texts");
        let reading = drawn()?.valid().coder(Some(&fresh))?;
        let read = reading.codes(&groups)?;
        assert_eq!(reading.counts(), (5, 0));
        let furthest = found
            .iter()
            .flatten()
            .zip(read.iter().flatten())
            .map(|(x, y)| (x - y).abs())
            .fold(0f32, f32::max);
        assert!(furthest < 1e-5, "codes from the sweep's readings, to {furthest}");
        std::fs::remove_dir_all(&root)?;
        std::fs::remove_dir_all(&fresh)?;
        Ok(())
    }

    /// A training step reads a window longer than its gradient bound with the reader's inner weights:
    /// what it pools is what a read with no bound pools, to rounding, and such a window records no
    /// graph at all, while one within the bound carries the pooling's gradient.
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
        assert!(furthest < 1e-5, "a bounded read pools what an unbounded one does, to {furthest}");
        let read = |text: &Text| -> Result<Tensor<2>, String> {
            let group: Vec<&[Text]> = vec![std::slice::from_ref(text)];
            pool_texts(&reader, &pool, &group, &device, Some(64))
        };
        assert!(!read(&long)?.is_tracked(), "a window past the bound records no graph");
        let grads = read(&short)?.sum().backward();
        assert!(pool.weight.val().grad(&grads).is_some(), "a window within it carries the gradient");
        Ok(())
    }

    /// A row with these sources and nothing else, for a network of `scales` filters.
    fn sourced(sources: Vec<Text>, scales: usize) -> Observation {
        Observation {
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
            latest: Arc::new([0.; F]),
            neighbors: Arc::new(Vec::new()),
            statements: Vec::new(),
            declaration: Arc::new([0.; F]),
            variance: Arc::new([0.; F]),
            filtered: Arc::new(vec![[0.; F]; scales]),
            filtered_grad: Arc::new(vec![[0.; F]; scales]),
            filter_rates: Arc::new(vec![1.; scales]),
            own: Arc::new([0.; F]),
            touch: [0.; TOUCH],
        }
    }

    /// A network whose reader is fixed reads its rows' texts through a coder of its reader and
    /// pooling: the states are those its own read of the texts gives, to rounding, and through them
    /// no gradient reaches the reader or the pooling, while one reaches the text map above them.
    #[test]
    fn a_fixed_reader_reads_through_its_coder_what_it_reads_itself() -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let device = crate::world::device("flex")?;
        let network = World::new(Reader::load(&path, device.clone())?, &device, Architecture::default());
        let scales = network.log_rates.val().dims()[0];
        let texts = [text(1, 3), text(2, 70), text(3, 200)];
        let rows = [
            sourced(vec![texts[0].clone(), texts[1].clone()], scales),
            sourced(vec![texts[2].clone(), texts[0].clone(), texts[0].clone()], scales),
            sourced(Vec::new(), scales),
        ];
        let rows: Vec<&Observation> = rows.iter().collect();
        let coder = network.valid().coder(None)?;
        let own = floats(network.valid().state(&rows)?)?;
        let fixed = floats(network.valid().state_with(&rows, Some(&coder))?)?;
        assert_eq!(own.len(), fixed.len());
        let furthest = own.iter().zip(&fixed).map(|(x, y)| (x - y).abs()).fold(0f32, f32::max);
        let largest = own.iter().map(|x| x.abs()).fold(0f32, f32::max);
        assert!(furthest <= 1e-4 * largest.max(1.), "fixed states off by {furthest} of {largest}");
        assert_eq!(coder.counts(), (3, 0), "each distinct text read once");
        let grads = network.state_with(&rows, Some(&coder))?.sum().backward();
        assert!(network.text.weight.val().grad(&grads).is_some(), "the text map learns");
        assert!(network.pool.weight.val().grad(&grads).is_none(), "the pooling does not");
        assert!(
            burn::optim::GradientsParams::from_grads(grads, &network.reader).is_empty(),
            "nor the reader"
        );
        Ok(())
    }

    /// Texts pooled a padded batch at a time are the texts pooled one at a time: each group's
    /// vector is the average, over its texts, of the text's own tokens' states under the text's
    /// own attention, whatever lengths share a batch, however a text recurs, for a document longer
    /// than one window, and with groups that hold nothing or a text of no tokens.
    #[test]
    fn texts_pooled_in_padded_batches_are_the_texts_pooled_one_at_a_time(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let path = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        // No autodiff: the reader's dropout is off, so two readings of a text are one reading.
        let device = Device::flex();
        let reader = Reader::load(&path, device.clone())?;
        let pool = linear(HIDDEN, 1, &device);
        let (a, b, c, d, none) = (text(1, 3), text(2, 70), text(3, 64), text(4, 200), text(5, 0));
        // A document of two windows: pooled as attention over all its tokens.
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
        let alone = |text: &Text| -> Result<Vec<f32>, String> {
            let states = reader.states(&text.tokens)?;
            let attention = softmax(pool.forward(states.clone()), 0);
            floats(attention.transpose().matmul(states))
        };
        let mut expected = Vec::new();
        for group in &groups {
            let stated: Vec<&Text> = group.iter().filter(|t| !t.tokens.is_empty()).collect();
            let mut mean = vec![0f32; HIDDEN];
            for text in &stated {
                for (slot, x) in mean.iter_mut().zip(alone(text)?) {
                    *slot += x / float_of_usize(stated.len());
                }
            }
            expected.extend(mean);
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
        assert!(largest > 0.01, "the reference is not all zero: {largest}");
        assert!(furthest < 1e-4, "furthest from the reference by {furthest}");
        // The empty groups are exactly zero.
        for group in [1, 6] {
            assert!(pooled[group * HIDDEN..(group + 1) * HIDDEN].iter().all(|x| *x == 0.));
        }
        Ok(())
    }
}
