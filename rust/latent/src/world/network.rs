use super::history::{F, TOUCH};
use super::{Award, Estimate, Measure, Native, Observation, Query, QUERY};
use crate::number::{count, count_of, float_of_usize, rational};
use burn::{
    module::Module,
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
}
impl Architecture {
    pub fn check(self) -> Result<(), String> {
        if self.heads == 0
            || self.blocks == 0
            || self.width == 0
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
        }
    }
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
        Self {
            reader,
            pool: linear(HIDDEN, 1, d),
            text: linear(HIDDEN, width, d),
            channels: (0..7).map(|_| linear(F, width, d)).collect(),
            touch: linear(TOUCH, width, d),
            blocks: (0..a.blocks).map(|_| Block::new(d, a)).collect(),
            norm: norm(width, d),
            intervention: linear(F, width, d),
            query: linear(QUERY, width, d),
            combine: linear(2 * width, width, d),
            output: linear(width, 7, d),
            award: linear(8, width, d),
            term: linear(4, width, d),
            member: linear(width * 2, width, d),
            joint: linear(width, width, d),
            energy: linear(width, 1, d),
        }
    }
    fn device(&self) -> Device {
        self.text.weight.val().device()
    }
    /// Deduplicate identical sources only inside this forward. A later optimizer
    /// step has another graph. Every token, including the tail window, participates.
    fn language(&self, rows: &[&Observation]) -> Result<Tensor<2>, String> {
        let device = self.device();
        let mut cache = BTreeMap::<Vec<u8>, Tensor<2>>::new();
        let mut vectors = Vec::with_capacity(rows.len());
        for row in rows {
            let mut docs = Vec::new();
            for text in &row.sources {
                if text.tokens.is_empty() {
                    continue;
                }
                let digest = text.version.digest.bytes();
                if !cache.contains_key(digest) {
                    let mut pieces = Vec::new();
                    for tokens in text.tokens.chunks(MAX_LEN) {
                        pieces.push(self.reader.states(tokens)?);
                    }
                    let states = Tensor::cat(pieces, 0);
                    let attention = softmax(self.pool.forward(states.clone()), 0);
                    let doc = attention.transpose().matmul(states);
                    cache.insert(digest.to_vec(), doc);
                }
                docs.push(cache[digest].clone());
            }
            vectors.push(if docs.is_empty() {
                Tensor::zeros([1, HIDDEN], &device)
            } else {
                Tensor::cat(docs, 0).mean_dim(0)
            });
        }
        Ok(self.text.forward(Tensor::cat(vectors, 0)))
    }
    /// Keyed temporal, global, dependency, term, book and text tokens. All
    /// public heads share this representation; intervention inputs enter later.
    pub fn state(&self, rows: &[&Observation]) -> Result<Tensor<2>, String> {
        if rows.is_empty() {
            return Err("empty state batch".into());
        }
        let device = self.device();
        let n = rows.len();
        let mut tokens: Vec<_> = self
            .channels
            .iter()
            .enumerate()
            .map(|(i, p)| p.forward(matrix(rows.iter().map(|o| o.history[i]), &device)))
            .collect();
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
    pub fn forward(&self, qs: &[&Query], prepared: Option<Tensor<2>>) -> Result<Tensor<2>, String> {
        let d = self.device();
        let encoded = qs
            .iter()
            .map(|q| q.encode())
            .collect::<Result<Vec<_>, _>>()?;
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
        // Endpoint quotes are not logical certainties. The market enters as an
        // offset on the log-odds scale. Missing quotes have no offset.
        let mut prior = Vec::with_capacity(qs.len());
        for query in qs {
            prior.push(match query.base_fraction()? {
                Some(x) => {
                    let p = x.clamp(f32::EPSILON, 1. - f32::EPSILON);
                    (p / (1. - p)).ln()
                }
                None => 0.,
            });
        }
        let odds = y.clone().narrow(1, 6, 1)
            + Tensor::<2>::from_data(TensorData::new(prior, [qs.len(), 1]), &d);
        // Standardized residual around the same-side quote (not a hard constraint),
        // conditional log scale, fill logits, mean fraction given a partial fill.
        Ok(Tensor::cat(
            vec![
                y.clone().narrow(1, 0, 1),
                // Smooth positive scale. Numerical precision is not an economic floor.
                y.clone()
                    .narrow(1, 1, 1)
                    .exp()
                    .log1p()
                    .add_scalar(f32::EPSILON)
                    .log(),
                y.clone().narrow(1, 2, 3),
                sigmoid(y.narrow(1, 5, 1)),
                sigmoid(odds),
            ],
            1,
        ))
    }
    pub fn predict(
        &self,
        qs: &[&Query],
        prepared: Option<Tensor<2>>,
    ) -> Result<Vec<Estimate>, String> {
        let raw = floats(self.forward(qs, prepared)?)?;
        qs.iter()
            .zip(raw.as_chunks::<7>().0)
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
                        fill: Some(p),
                    })
                } else {
                    let scale = q.scale()?;
                    let mut mean = x[0] * scale;
                    if let Some(c) = q.center() {
                        mean += c;
                    }
                    if let Some(full) = q.bounded() {
                        mean = full * x[6];
                    }
                    let deviation = x[1].exp() * scale;
                    if !mean.is_finite() || !deviation.is_finite() {
                        return Err("nonfinite response".into());
                    }
                    Ok(Estimate {
                        mean,
                        deviation,
                        fill: None,
                    })
                }
            })
            .collect()
    }
    fn awards(&self, awards: &[Award]) -> Tensor<2> {
        let d = self.device();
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
            x
        });
        let base = self.award.forward(matrix(rows, &d));
        base + Tensor::cat(terms, 0)
    }
    pub fn scores(&self, domain: &Native) -> Result<Tensor<2>, String> {
        domain.cut()?;
        let n = domain.scope.len();
        let z = self.state(&domain.scope.iter().map(Arc::as_ref).collect::<Vec<_>>())?;
        // Cross-subject attention is explicit and only within the ordered
        // scope of a joint question, never across independent minibatch rows.
        let width = z.dims()[1];
        let z = self.blocks[0]
            .forward(z.reshape([1, n, width]))
            .reshape([n, width]);
        let mut rows = Vec::new();
        for awards in &domain.outcomes {
            let bound = Tensor::cat(vec![z.clone(), self.awards(awards)], 1);
            rows.push(self.member.forward(bound).tanh().sum_dim(0));
        }
        Ok(self
            .energy
            .forward(gelu(self.joint.forward(Tensor::cat(rows, 0))))
            .transpose())
    }
}
