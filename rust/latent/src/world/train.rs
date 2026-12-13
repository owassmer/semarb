use super::{
    network::{floats, World},
    value, Estimate, History, Lineage, Measure, Native, Observation, Processor, Query, Target,
};
use crate::number::float_of_usize;
use burn::{
    module::Module,
    optim::{AdamConfig, GradientsParams, ModuleOptimizer},
    prelude::*,
    tensor::{
        activation::{log_softmax, softmax},
        TensorData,
    },
};
use exact::num::Cmp;
use reading::governance::Reader;
use std::{path::Path, sync::Arc};

pub struct Example {
    pub usable: u64,
    pub target: Target,
}
#[derive(Debug)]
pub struct TrainingStats {
    pub loss: f32,
    pub steps: u64,
    pub examples: usize,
    pub parameters: usize,
    pub reader_updated: bool,
}
pub struct Trainer {
    pub(super) net: World,
    pub(super) opt: ModuleOptimizer,
    pub processor: Processor,
    pub(super) lineage: Lineage,
    pub(super) device: Device,
    cached: std::cell::RefCell<Option<(std::sync::Weak<Observation>, Tensor<2>)>>,
}
impl Trainer {
    pub fn new(
        reader: &Path,
        device: Device,
        architecture: super::Architecture,
    ) -> Result<Self, String> {
        architecture.check()?;
        let processor = Processor::load(reader).map_err(|e| e.to_string())?;
        let lineage = Lineage::new(reader, &processor, architecture)?;
        let net = World::new(Reader::load(reader, device.clone())?, &device, architecture).train();
        Ok(Self {
            net,
            opt: AdamConfig::new().init(),
            processor,
            lineage,
            device,
            cached: std::cell::RefCell::new(None),
        })
    }
    pub fn lineage(&self) -> &Lineage {
        &self.lineage
    }
    pub fn history(&self) -> History {
        History::default()
    }
    fn validate_cut(&self, cut: u64) -> Result<(), String> {
        if self.lineage.through.is_none_or(|trained| trained >= cut) {
            return Err("read requires trained weights from strictly earlier evidence".into());
        }
        Ok(())
    }
    pub fn predict(&self, queries: &[Query]) -> Result<Vec<Estimate>, String> {
        for q in queries {
            self.validate_cut(q.observation.cut)?;
        }
        let first = &queries.first().ok_or("empty reads")?.observation;
        let model = self.net.valid();
        // Cache only an inference value for this exact immutable observation;
        // neither gradient propagation nor an optimizer step uses the cache.
        let prepared = if queries.iter().all(|q| Arc::ptr_eq(first, &q.observation)) {
            let mut cache = self.cached.borrow_mut();
            let id = Arc::downgrade(first);
            if cache.as_ref().is_none_or(|(key, _)| !key.ptr_eq(&id)) {
                *cache = Some((id, model.state(&[first])?));
            }
            cache.as_ref().map(|(_, z)| z.clone())
        } else {
            None
        };
        model.predict(&queries.iter().collect::<Vec<_>>(), prepared)
    }
    pub fn distribution(&self, domain: &Native) -> Result<Vec<f32>, String> {
        self.validate_cut(domain.cut()?)?;
        floats(softmax(self.net.valid().scores(domain)?, 1))
    }
    /// Discovery uses the same state as decision reads; indices or tickers are
    /// never model features. Scores across distinct evidence cuts are incomparable.
    pub fn similarity(&self, scope: &[Arc<Observation>]) -> Result<Vec<f32>, String> {
        let cut = scope.first().ok_or("empty scope")?.cut;
        self.validate_cut(cut)?;
        if scope.iter().any(|s| s.cut != cut) {
            return Err("mixed discovery cuts".into());
        }
        let states = self
            .net
            .valid()
            .state(&scope.iter().map(Arc::as_ref).collect::<Vec<_>>())?;
        let norm = states
            .clone()
            .square()
            .sum_dim(1)
            .clamp_min(f32::EPSILON)
            .sqrt();
        let z = states / norm;
        floats(z.clone().matmul(z.transpose()))
    }
    pub fn fit(
        &mut self,
        through: u64,
        examples: &[Example],
        rate: f64,
    ) -> Result<TrainingStats, String> {
        if examples.is_empty()
            || self.lineage.through.is_some_and(|prev| prev > through)
            || rate <= 0.
            || !rate.is_finite()
        {
            return Err("invalid training step".into());
        }
        let mut queries = Vec::new();
        let mut values = Vec::new();
        let mut fill = Vec::new();
        let mut groups = std::collections::HashMap::new();
        let mut native = Vec::new();
        for ex in examples {
            if ex.usable > through || ex.usable <= ex.target.cut()? {
                return Err("label outside causal training window".into());
            }
            match &ex.target {
                Target::Native { domain, compatible } => {
                    if compatible.len() != domain.outcomes.len() || !compatible.contains(&true) {
                        return Err("inconsistent settlement revelation".into());
                    }
                    native.push((domain, compatible));
                }
                Target::Scalar { query, value: y } => {
                    if query.measure == Measure::Fill {
                        return Err("fill requires a quantity observation".into());
                    }
                    let mut y = *y;
                    if let Some(full) = query.bounded() {
                        if !(0.0..=full).contains(&y) {
                            return Err("fix outside registered support".into());
                        }
                    } else if let Some(base) = query.center() {
                        y -= base;
                    }
                    y /= query.scale()?;
                    if !y.is_finite() {
                        return Err("invalid scalar label".into());
                    }
                    queries.push(query);
                    values.push(y);
                    fill.push(None);
                }
                Target::Fill { query, filled } => {
                    let size = &query.action.as_ref().ok_or("fill without action")?.quantity;
                    if query.measure != Measure::Fill
                        || !size.is_positive()
                        || filled.is_negative()
                        || filled.compare(size) == Cmp::Greater
                    {
                        return Err("invalid fill quantity".into());
                    }
                    let class = if filled.is_zero() {
                        0
                    } else if filled == size {
                        2
                    } else {
                        1
                    };
                    queries.push(query);
                    values.push(value(filled)? / value(size)?);
                    fill.push(Some(class));
                }
            }
        }
        // Sum first, then normalize by observed counts. Missing and censored labels
        // never enter the batch; multiple possible grades are a single observation.
        let mut terms = Vec::new();
        if !queries.is_empty() {
            let n = queries.len();
            let output = self.net.forward(&queries, None)?;
            let mut task = Vec::new();
            for q in &queries {
                let t = std::mem::discriminant(&q.measure);
                task.push(t);
                *groups.entry(t).or_insert(0usize) += 1;
            }
            let mut scalar = vec![0.; n];
            let mut bounded = vec![0.; n];
            let mut partial = vec![0.; n];
            let mut bins = vec![0.; 3 * n];
            for (i, k) in task.iter().enumerate() {
                let weight = 1. / float_of_usize(groups[k]);
                if let Some(j) = fill[i] {
                    bins[3 * i + j] = weight;
                    if j == 1 {
                        partial[i] = weight;
                    }
                } else {
                    if queries[i].bounded().is_some() {
                        bounded[i] = 1.;
                    }
                    scalar[i] = weight;
                }
            }
            let column =
                |x: Vec<f32>| Tensor::<2>::from_data(TensorData::new(x, [n, 1]), &self.device);
            let truth = column(values);
            let scale = output.clone().narrow(1, 1, 1);
            let mask = column(bounded);
            let mean = output.clone().narrow(1, 0, 1) * (mask.clone().neg().add_scalar(1.))
                + output.clone().narrow(1, 6, 1) * mask;
            let z = (mean - truth.clone()) / scale.clone().exp();
            let density = (z.square().mul_scalar(0.5) + scale) * column(scalar);
            let class = log_softmax(output.clone().narrow(1, 2, 3), 1)
                * Tensor::<2>::from_data(TensorData::new(bins, [n, 3]), &self.device);
            let fraction = (output.narrow(1, 5, 1) - truth).square() * column(partial);
            terms.push(density.sum() - class.sum() + fraction.sum());
        }
        let count = groups.len() + usize::from(!native.is_empty());
        let native_n = float_of_usize(native.len());
        for (domain, mask) in native {
            let scores = self.net.scores(domain)?;
            let excluded = Tensor::<2, Bool>::from_data(
                TensorData::new(mask.iter().map(|b| !*b).collect(), [1, mask.len()]),
                &self.device,
            );
            let lp = log_softmax(scores, 1).mask_fill(excluded, f32::NEG_INFINITY);
            let peak = lp.clone().max_dim(1);
            terms.push(
                ((lp - peak.clone()).exp().sum_dim(1).log() + peak)
                    .sum()
                    .div_scalar(-native_n),
            );
        }
        let loss = Tensor::cat(terms, 0)
            .sum()
            .div_scalar(float_of_usize(count));
        let loss_value = floats(loss.clone())?[0];
        let gradients = GradientsParams::from_grads(loss.backward(), &self.net);
        struct Tracked<'a>(&'a GradientsParams, bool);
        impl burn::module::ModuleVisitor for Tracked<'_> {
            fn visit_float<const D: usize>(&mut self, p: &burn::module::Param<Tensor<D>>) {
                self.1 |= self.0.get::<D>(p.id).is_some();
            }
        }
        let mut visitor = Tracked(&gradients, false);
        self.net.reader.visit(&mut visitor);
        let reader_updated = visitor.1;
        if gradients.is_empty() {
            return Err("detached objective".into());
        }
        self.cached.get_mut().take();
        self.net = self.opt.step(rate, self.net.clone(), gradients);
        self.lineage.steps += 1;
        self.lineage.through = Some(through);
        Ok(TrainingStats {
            loss: loss_value,
            steps: self.lineage.steps,
            examples: examples.len(),
            parameters: self.net.num_params(),
            reader_updated,
        })
    }
}
