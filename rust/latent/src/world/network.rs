use super::history::{F, TOUCH};
use super::{Award, Estimate, Measure, Native, Observation, Query, MEASURES, QUERY};
use crate::number::{count, count_of, float_of_usize, index_of, rational};
use burn::{
    module::{Module, Param},
    nn::{LayerNorm, LayerNormConfig, Linear, LinearConfig},
    prelude::*,
    tensor::{
        activation::{gelu, sigmoid, softmax},
        TensorData,
    },
};
use exact::num::Mag;
use reading::{
    encoder::{HIDDEN, MAX_LEN},
    governance::Reader,
};
use std::{collections::BTreeMap, sync::Arc};
/// Architecture belongs to a fitted artifact. Neither the number of markets,
/// members in a query, observations, tokens, nor joint outcomes depends on it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Architecture {
    pub width: usize,
    pub heads: usize,
    pub blocks: usize,
    pub scales: usize,
}
impl Architecture {
    pub fn check(self) -> Result<(), String> {
        if self.heads == 0
            || self.blocks == 0
            || self.width == 0
            || self.scales == 0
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
            scales: 3,
        }
    }
}
pub(super) fn softplus<const D: usize>(x: Tensor<D>) -> Tensor<D> {
    x.clone().clamp_min(0.) + x.abs().neg().exp().log1p()
}
fn linear(input: usize, output: usize, device: &Device) -> Linear {
    LinearConfig::new(input, output).init(device)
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
#[derive(Module, Debug)]
pub(super) struct World {
    pub reader: Reader,
    pool: Linear,
    text: Linear,
    /// Learned unconstrained parameters for continuous-time exponential filter decay
    /// rates (`lambda_k = softplus(log_rates[k]) + eps` in s^-1). Width is `Architecture::scales`.
    log_rates: Param<Tensor<1>>,
    /// Learned unconstrained per-measure base Student-t degrees-of-freedom parameters
    /// (`nu = softplus(tail_df[m] + ctx) + eps > 0`), with no finite-variance floor.
    tail_df: Param<Tensor<1>>,
    channels: Vec<Linear>,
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
impl World {
    pub fn new(reader: Reader, d: &Device, a: Architecture) -> Self {
        let width = a.width;
        let init_rates: Vec<f32> = (0..a.scales).map(|k| -2. * float_of_usize(k)).collect();
        let log_rates = Param::from_tensor(Tensor::from_data(
            TensorData::new(init_rates, [a.scales]),
            d,
        ));
        let tail_df = Param::from_tensor(Tensor::zeros([MEASURES], d));
        Self {
            reader,
            pool: linear(HIDDEN, 1, d),
            text: linear(HIDDEN, width, d),
            log_rates,
            tail_df,
            channels: (0..4 + a.scales).map(|_| linear(F, width, d)).collect(),
            touch: linear(TOUCH, width, d),
            blocks: (0..a.blocks).map(|_| Block::new(d, a)).collect(),
            norm: norm(width, d),
            intervention: linear(F, width, d),
            query: linear(QUERY, width, d),
            combine: linear(2 * width, width, d),
            output: linear(width, 9, d),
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
    /// Deduplicate identical sources/passages inside this forward, batching
    /// single-window texts together and using exact streaming log-sum-exp pooling
    /// across `MAX_LEN` windows for multi-window documents so activation memory
    /// stays bounded without ever truncating tokens.
    fn language(&self, rows: &[&Observation]) -> Result<Tensor<2>, String> {
        let device = self.device();
        let mut index = BTreeMap::<[u8; 32], usize>::new();
        let mut unique_tokens = Vec::<&[u32]>::new();
        for row in rows {
            for text in &row.sources {
                if text.tokens.is_empty() {
                    continue;
                }
                if let std::collections::btree_map::Entry::Vacant(entry) = index.entry(text.key) {
                    entry.insert(unique_tokens.len());
                    unique_tokens.push(text.tokens.as_slice());
                }
            }
        }
        let mut pooled: Vec<Option<Tensor<2>>> = vec![None; unique_tokens.len()];
        let mut short_slots = Vec::new();
        let mut short_slices = Vec::new();
        for (slot, &slice) in unique_tokens.iter().enumerate() {
            if slice.len() <= MAX_LEN {
                short_slots.push(slot);
                short_slices.push(slice);
            } else {
                // Exact streaming log-sum-exp attention pooling across MAX_LEN windows:
                // numerically identical to softmax(pool(H)) @ H without concatenating
                // [N_total, HIDDEN].
                let mut win_max = Vec::new();
                let mut win_z = Vec::new();
                let mut win_v = Vec::new();
                for chunk in slice.chunks(MAX_LEN) {
                    let states = self.reader.states(chunk)?;
                    let logits = self.pool.forward(states.clone());
                    let m = logits.clone().max();
                    let w = (logits - m.clone().unsqueeze::<2>()).exp();
                    let z = w.clone().sum();
                    let v = w.transpose().matmul(states);
                    win_max.push(m);
                    win_z.push(z);
                    win_v.push(v);
                }
                let global_max = Tensor::cat(win_max.clone(), 0).max();
                let mut total_z: Option<Tensor<1>> = None;
                let mut total_v: Option<Tensor<2>> = None;
                for ((m, z), v) in win_max.into_iter().zip(win_z).zip(win_v) {
                    let scale = (m - global_max.clone()).exp();
                    let sz = z * scale.clone();
                    let sv = v * scale.unsqueeze::<2>();
                    total_z = Some(match total_z {
                        Some(acc) => acc + sz,
                        None => sz,
                    });
                    total_v = Some(match total_v {
                        Some(acc) => acc + sv,
                        None => sv,
                    });
                }
                let doc = total_v.ok_or("empty multi-window document")?
                    / total_z
                        .ok_or("empty multi-window normalizer")?
                        .unsqueeze::<2>();
                pooled[slot] = Some(doc);
            }
        }
        if !short_slices.is_empty() {
            let encoded = self.reader.states_batch(&short_slices)?;
            for (slot, states) in short_slots.into_iter().zip(encoded) {
                let attention = softmax(self.pool.forward(states.clone()), 0);
                pooled[slot] = Some(attention.transpose().matmul(states));
            }
        }
        let mut vectors = Vec::with_capacity(rows.len());
        for row in rows {
            let mut docs = Vec::new();
            for text in &row.sources {
                if text.tokens.is_empty() {
                    continue;
                }
                let slot = index[&text.key];
                docs.push(
                    pooled[slot]
                        .as_ref()
                        .ok_or("missing pooled document vector")?
                        .clone(),
                );
            }
            vectors.push(if docs.is_empty() {
                Tensor::zeros([1, HIDDEN], &device)
            } else if docs.len() == 1 {
                docs.pop().ok_or("missing single document vector")?
            } else {
                Tensor::cat(docs, 0).mean_dim(0)
            });
        }
        Ok(self.text.forward(Tensor::cat(vectors, 0)))
    }
    /// Keyed structural, learned-filter, book and text tokens. All public heads
    /// share this representation; intervention inputs enter later.
    pub fn state(&self, rows: &[&Observation]) -> Result<Tensor<2>, String> {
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
        let mut tokens = Vec::with_capacity(6 + scales);
        tokens.push(self.channels[0].forward(matrix(rows.iter().map(|o| *o.latest), &device)));
        tokens.push(self.channels[1].forward(matrix(rows.iter().map(|o| *o.related), &device)));
        tokens.push(self.channels[2].forward(matrix(rows.iter().map(|o| *o.declaration), &device)));
        tokens.push(self.channels[3].forward(matrix(rows.iter().map(|o| *o.variance), &device)));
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
            tokens.push(self.channels[4 + k].forward(s_diff));
        }
        tokens.push(
            self.touch
                .forward(matrix(rows.iter().map(|o| o.touch), &device)),
        );
        tokens.push(self.language(rows)?);
        let width = self.text.weight.val().dims()[1];
        let n_tokens = tokens.len();
        let mut z = Tensor::cat(tokens, 1).reshape([n, n_tokens, width]);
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
        let odds = y.clone().narrow(1, 6, 1) + anchor.clone() * on_odds.clone();
        let location = y.clone().narrow(1, 0, 1) + anchor * on_odds.neg().add_scalar(1.);
        let measure_idx: Vec<i64> = qs.iter().map(|q| index_of(q.measure.index())).collect();
        let base_df = self
            .tail_df
            .val()
            .select(
                0,
                Tensor::<1, Int>::from_data(TensorData::new(measure_idx, [qs.len()]), &d),
            )
            .reshape([qs.len(), 1]);
        // Positive learned Student-t degrees of freedom over (0, inf) with no variance floor.
        let nu = softplus(base_df + y.clone().narrow(1, 7, 1)).add_scalar(f32::EPSILON);
        // Columns: [0] standardized location, [1] log Student-t scale, [2..5] fill logits,
        // [5] partial-fill mean fraction, [6] bounded settlement log-odds, [7] learned df (>0).
        Ok(Tensor::cat(
            vec![
                location,
                // Smooth positive scale. Numerical precision is not an economic floor.
                softplus(y.clone().narrow(1, 1, 1))
                    .add_scalar(f32::EPSILON)
                    .log(),
                y.clone().narrow(1, 2, 3),
                sigmoid(y.narrow(1, 5, 1)),
                odds,
                nu,
            ],
            1,
        ))
    }
    pub fn forward(&self, qs: &[&Query], prepared: Option<Tensor<2>>) -> Result<Tensor<2>, String> {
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
            let states = self.state(&unique)?;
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
    pub fn predict(
        &self,
        qs: &[&Query],
        prepared: Option<Tensor<2>>,
    ) -> Result<Vec<Estimate>, String> {
        let raw = floats(self.forward(qs, prepared)?)?;
        qs.iter()
            .zip(raw.as_chunks::<8>().0)
            .map(|(q, x)| {
                if q.measure == Measure::Fill {
                    let max = x[2].max(x[3]).max(x[4]);
                    let weights = [x[2], x[3], x[4]].map(|y| (y - max).exp());
                    let sum = weights.iter().sum::<f32>();
                    let p = weights.map(|y| y / sum);
                    let mean = p[2] + p[1] * x[5];
                    // Midpoint of partial interval is not assumed: x[5] is learned.
                    Ok(Estimate {
                        mean,
                        deviation: (p[2] + p[1] * x[5] * x[5] - mean * mean).max(0.).sqrt(),
                        df: None,
                        fill: Some(p),
                    })
                } else {
                    let scale = q.scale()?;
                    let mut mean = x[0] * scale;
                    let (deviation, df) = if let Some(full) = q.bounded() {
                        let prob = if x[6] >= 0. {
                            1. / (1. + (-x[6]).exp())
                        } else {
                            let e = x[6].exp();
                            e / (1. + e)
                        };
                        mean = full * prob;
                        (x[1].exp() * scale, None)
                    } else {
                        // Student-t scale parameter sigma = exp(x[1]) * scale, well-defined
                        // and finite for every learned df > 0.
                        (x[1].exp() * scale, Some(x[7]))
                    };
                    if !mean.is_finite()
                        || !deviation.is_finite()
                        || df.is_some_and(|v| !v.is_finite() || v <= 0.)
                    {
                        return Err("nonfinite response".into());
                    }
                    Ok(Estimate {
                        mean,
                        deviation,
                        df,
                        fill: None,
                    })
                }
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
