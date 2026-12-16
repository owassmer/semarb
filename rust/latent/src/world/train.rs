use super::{
    network::{floats, Coder, World},
    value, Estimate, History, Lineage, Measure, Native, Observation, Processor, Query, Target,
};
use crate::number::{float_of, float_of_usize, index_of};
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
use reading::governance::{supervision, Reader};
use reading::semantic::live::{Lesson, Weigh};
use reading::semantic::model::count_f64;
use std::{
    collections::BTreeMap,
    path::Path,
    sync::{Arc, Mutex},
};

pub struct Example {
    pub usable: u64,
    pub target: Target,
}
/// The step sizes of one step: the reader's (its weights come pretrained), the rest of the
/// network's (fresh heads, maps and filters), the steps over which both rise in proportion from
/// none to theirs, and, where stated, the largest global gradient norm a step takes before its
/// gradient is scaled down to it.
///
/// A reader rate of zero fixes the reader and its pooling for the run: every step and every read
/// takes its texts' readings from one coder of those weights, found kept or read once, so no window
/// is read in a step and the readings a pass kept stay the network's own.
#[derive(Clone, Copy, Debug)]
pub struct Rates {
    pub reader: f64,
    pub heads: f64,
    pub warmup: u64,
    pub clip: Option<f32>,
}
impl Rates {
    /// One rate for every weight, from the first step, unclipped.
    pub fn flat(rate: f64) -> Self {
        Self {
            reader: rate,
            heads: rate,
            warmup: 0,
            clip: None,
        }
    }
}
/// Moves every gradient of the parameters a module visits from one set of gradients into
/// another, scaling each by `scale`.
struct Moved<'a> {
    from: &'a mut GradientsParams,
    into: GradientsParams,
    scale: f32,
}
impl burn::module::ModuleVisitor for Moved<'_> {
    fn visit_float<const D: usize>(&mut self, p: &burn::module::Param<Tensor<D>>) {
        if let Some(g) = self.from.remove::<D>(p.id) {
            self.into.register::<D>(p.id, g.mul_scalar(self.scale));
        }
    }
}
#[derive(Debug)]
pub struct TrainingStats {
    pub loss: f32,
    /// Lessons in the step: choices among readings a settlement taught.
    pub lessons: usize,
    pub grad_norm: f32,
    pub steps: u64,
    pub examples: usize,
    pub parameters: usize,
    pub reader_updated: bool,
    pub decision_count: usize,
}
type CachedState = Option<(std::sync::Weak<Observation>, Tensor<2>)>;
pub struct Trainer {
    pub(super) net: World,
    pub(super) opt: ModuleOptimizer,
    pub processor: Processor,
    pub(super) lineage: Lineage,
    pub(super) device: Device,
    cached: Mutex<CachedState>,
    /// Where readings are kept across runs (`readings`), where the run keeps them.
    readings: Option<std::path::PathBuf>,
    /// Where the run fixed its reader and pooling (a reader rate of zero): the coder of those
    /// weights its steps and reads take each text's reading from.
    fixed: Option<Arc<Coder>>,
}
impl Trainer {
    pub fn new(
        reader: &Path,
        device: Device,
        architecture: super::Architecture,
    ) -> Result<Self, String> {
        architecture.check()?;
        let processor = Processor::load(reader).map_err(|e| e.to_string())?;
        let (weights, initial) = Reader::open(reader, device.clone())?;
        let lineage = Lineage::new(reader, &processor, architecture, initial)?;
        let net = World::new(weights, &device, architecture).train();
        Ok(Self {
            net,
            opt: AdamConfig::new().init(),
            processor,
            lineage,
            device,
            cached: Mutex::new(None),
            readings: None,
            fixed: None,
        })
    }
    /// Keep every reading the history's coder makes under `root`, and the coder of a run that fixes
    /// its reader, and find there every reading an earlier run of the same weights kept
    /// (`readings`).
    pub fn keep_readings(&mut self, root: &std::path::Path) {
        self.readings = Some(root.to_path_buf());
    }
    pub fn lineage(&self) -> &Lineage {
        &self.lineage
    }
    /// Fix the reader and its pooling for the rest of the run, as a step at a reader rate of zero
    /// does: from here every read takes its texts' readings from one coder of these weights.
    pub fn fix_reader(&mut self) -> Result<(), String> {
        if self.fixed.is_none() {
            self.fixed = Some(Arc::new(self.net.valid().coder(self.readings.as_deref())?));
        }
        Ok(())
    }
    /// Where this run fixed its reader: the digest its readings are kept under, where they are
    /// kept, and how many readings its coder read and how many it found kept.
    pub fn fixed_readings(&self) -> Option<(Option<[u8; 32]>, u64, u64)> {
        self.fixed.as_ref().map(|coder| {
            let (read, found) = coder.counts();
            (coder.kept_under(), read, found)
        })
    }
    /// What a set of examples written with these weights states of them: `checkpoint` is the
    /// file they were resumed from, where they were.
    pub fn origin(&self, checkpoint: Option<[u8; 32]>) -> super::dataset::Origin {
        super::dataset::Origin {
            initial: self.lineage.initial,
            tokenizer: self.lineage.tokenizer,
            config: self.lineage.config,
            checkpoint,
            steps: self.lineage.steps,
            through: self.lineage.through,
        }
    }
    pub fn set_prior(&mut self, digest: Option<[u8; 32]>) {
        self.lineage.prior = digest;
    }
    pub fn decay_rates(&self) -> Result<Vec<f32>, String> {
        self.net.decay_rates()
    }
    pub fn tail_df_base(&self) -> Result<Vec<f32>, String> {
        self.net.tail_df_base()
    }
    /// What the history computes with that these weights have learned (`NEIGHBORHOOD.md`).
    pub fn learned(&self) -> Result<super::Learned, String> {
        Ok(super::Learned {
            rates: self.decay_rates()?,
            recall: self
                .net
                .recall(self.lineage.architecture.neighbors, self.lineage.architecture.probes)?,
            coder: std::sync::Arc::new(self.net.valid().coder(self.readings.as_deref())?),
        })
    }
    pub fn history(&self) -> Result<History, String> {
        History::with_learned(self.learned()?)
    }
    /// A read at `cut` is prospective for weights trained on evidence strictly before it, and for
    /// weights trained on nothing, which have seen no evidence at all.
    fn validate_cut(&self, cut: u64) -> Result<(), String> {
        if self.lineage.through.is_some_and(|trained| trained >= cut) {
            return Err("read requires weights trained on strictly earlier evidence, or on none".into());
        }
        Ok(())
    }
    pub fn predict(&self, queries: &[Query]) -> Result<Vec<Estimate>, String> {
        for q in queries {
            self.validate_cut(q.observation.cut)?;
        }
        let first = &queries.first().ok_or("empty reads")?.observation;
        let model = self.net.valid();
        let fixed = self.fixed.as_deref();
        let prepared = if queries.iter().all(|q| Arc::ptr_eq(first, &q.observation)) {
            Some(self.inference_state(&model, first)?)
        } else {
            None
        };
        model.predict(&queries.iter().collect::<Vec<_>>(), prepared, fixed)
    }

    // Scalar and joint questions at the same immutable observation share
    // one encoding. An optimizer step drops it before changing the weights.
    // A different observation can share the cut, ticker and quote and
    // still carry new evidence. Only allocation identity permits reuse.
    fn inference_state(&self, model: &World, observation: &Arc<Observation>) -> Result<Tensor<2>, String> {
        let mut cache = match self.cached.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        let id = Arc::downgrade(observation);
        if let Some((key, z)) = cache.as_ref() {
            if key.ptr_eq(&id) {
                return Ok(z.clone());
            }
        }
        let z = model.state_with(&[observation], self.fixed.as_deref())?;
        *cache = Some((id, z.clone()));
        Ok(z)
    }

    pub fn distribution(&self, domain: &Native) -> Result<Vec<f32>, String> {
        self.validate_cut(domain.cut()?)?;
        let model = self.net.valid();
        let scores = match domain.scope.as_slice() {
            [observation] => model.scores_with_states(domain, self.inference_state(&model, observation)?)?,
            _ => model.scores(domain)?,
        };
        floats(softmax(scores, 1))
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
        rates: &Rates,
    ) -> Result<TrainingStats, String> {
        self.fit_joint(through, examples, rates, None)
    }

    /// Learn from the same public prefix in a single backward pass and
    /// optimizer step. Never treat a missing semantic label as a negative.
    /// A step takes every observed event in the prefix (trajectories, settlements, fills,
    /// reader supervision): an identified comparison against holding joins the step when one
    /// exists and is never a condition of it (ACCEPTANCE E1).
    pub fn fit_joint(
        &mut self,
        through: u64,
        examples: &[Example],
        rates: &Rates,
        semantics: Option<(&str, &supervision::Batch)>,
    ) -> Result<TrainingStats, String> {
        if rates.reader < 0.
            || !rates.reader.is_finite()
            || rates.heads <= 0.
            || !rates.heads.is_finite()
            || rates.clip.is_some_and(|c| c <= 0. || !c.is_finite())
        {
            return Err("invalid training step".into());
        }
        let fixing = rates.reader == 0.;
        if fixing {
            if semantics.is_some() || examples.iter().any(|e| matches!(e.target, Target::Reading(_))) {
                return Err("a lesson teaches the reader, which this run fixes".into());
            }
            self.fix_reader()?;
        } else if self.fixed.is_some() {
            return Err("this run fixed its reader, so no step teaches it".into());
        }
        let (stats, mut gradients) = self.differentiate(through, examples, semantics)?;
        // The reader's gradients and the rest's, each scaled down together where the step's
        // global norm passes the clip.
        let scale = match rates.clip {
            Some(clip) if stats.grad_norm > clip => clip / stats.grad_norm,
            Some(_) | None => 1.,
        };
        let mut reader = Moved {
            from: &mut gradients,
            into: GradientsParams::new(),
            scale,
        };
        self.net.reader.visit(&mut reader);
        let reader = reader.into;
        if fixing {
            let mut pooling = Moved {
                from: &mut gradients,
                into: GradientsParams::new(),
                scale,
            };
            self.net.pool.visit(&mut pooling);
            if !reader.is_empty() || !pooling.into.is_empty() {
                return Err("a fixed reader took a gradient".into());
            }
        }
        let mut rest = Moved {
            from: &mut gradients,
            into: GradientsParams::new(),
            scale,
        };
        self.net.visit(&mut rest);
        let rest = rest.into;
        if !gradients.is_empty() {
            return Err("a gradient of no parameter of the network".into());
        }
        let ramp = if rates.warmup == 0 {
            1.
        } else {
            f64::from((float_of(self.lineage.steps + 1) / float_of(rates.warmup)).min(1.))
        };
        match self.cached.get_mut() {
            Ok(slot) => {
                slot.take();
            }
            Err(poisoned) => {
                poisoned.into_inner().take();
            }
        }
        if !fixing {
            self.net = self.opt.step(rates.reader * ramp, self.net.clone(), reader);
        }
        self.net = self.opt.step(rates.heads * ramp, self.net.clone(), rest);
        self.lineage.steps += 1;
        self.lineage.through = Some(through);
        Ok(TrainingStats {
            steps: self.lineage.steps,
            ..stats
        })
    }
    /// Evaluate the identical loss and backward pass, then drop the gradients.
    /// No optimizer or checkpoint mutation is possible through this borrow.
    pub fn inspect_joint(
        &self,
        through: u64,
        examples: &[Example],
        tape: &str,
        semantics: &supervision::Batch,
    ) -> Result<TrainingStats, String> {
        self.differentiate(through, examples, Some((tape, semantics)))
            .map(|(stats, _)| stats)
    }
    pub fn inspect(&self, through: u64, examples: &[Example]) -> Result<TrainingStats, String> {
        self.differentiate(through, examples, None)
            .map(|(stats, _)| stats)
    }
    fn differentiate(
        &self,
        through: u64,
        examples: &[Example],
        semantics: Option<(&str, &supervision::Batch)>,
    ) -> Result<(TrainingStats, GradientsParams), String> {
        if self.lineage.through.is_some_and(|prev| prev > through) {
            return Err("training cut regression".into());
        }
        if let Some((tape, batch)) = semantics {
            if tape != batch.tape()
                || batch.through() != through
                || batch
                    .tokenizer()
                    .is_some_and(|digest| digest != self.lineage.tokenizer)
            {
                return Err("semantic evidence outside the training prefix".into());
            }
        }
        let mut queries = Vec::new();
        let mut values = Vec::new();
        let mut fill = Vec::new();
        let mut cells: Vec<Option<(super::Cell, bool)>> = Vec::new();
        let mut groups = std::collections::HashMap::new();
        let mut native = Vec::new();
        let mut lessons: Vec<&Arc<Lesson>> = Vec::new();
        let mut decisions = std::collections::BTreeMap::new();
        for ex in examples {
            if ex.usable > through || ex.usable <= ex.target.cut()? {
                return Err("label outside causal training window".into());
            }
            match &ex.target {
                Target::Decision(row) => {
                    if row.observed_through > ex.usable || decisions.insert(row.menu, row).is_some()
                    {
                        return Err("future revelation or duplicate economic decision".into());
                    }
                }
                Target::Reading(lesson) => lessons.push(lesson),
                Target::Native { domain, compatible } => {
                    if compatible.len() != domain.outcomes.len() || !compatible.contains(&true) {
                        return Err("inconsistent settlement revelation".into());
                    }
                    if compatible.contains(&false) {
                        native.push((domain, compatible));
                    }
                }
                Target::Scalar { query, value: y, cell } => {
                    if query.measure == Measure::Fill {
                        return Err("fill requires a quantity observation".into());
                    }
                    if let Some(full) = query.bounded() {
                        if !(0.0..=full).contains(y) {
                            return Err("fix outside registered support".into());
                        }
                        let y = *y / query.scale()?;
                        if !y.is_finite() {
                            return Err("invalid scalar label".into());
                        }
                        queries.push(query);
                        values.push(y);
                        fill.push(None);
                        cells.push(None);
                    } else {
                        // A read of a price is the mass of the cell of the venue's grid it came to,
                        // in steps from its quote (`HORIZONS.md`, section 3).
                        let cell = cell.ok_or("a read of a price with no cell of its grid")?;
                        let (_, own) = query
                            .frame()
                            .ok_or("a read of a price with no quote to state it from")?;
                        if !cell.value.is_finite() {
                            return Err("invalid scalar label".into());
                        }
                        queries.push(query);
                        values.push(cell.value);
                        fill.push(None);
                        cells.push(Some((cell, own)));
                    }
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
                    cells.push(None);
                }
            }
        }
        // Encode every distinct observation across queries, native outcomes and
        // economic decisions in ONE pass (one batched Reader forward per step).
        let mut owners = BTreeMap::<*const Observation, usize>::new();
        let mut unique = Vec::<&Observation>::new();
        fn register<'a>(
            owners: &mut BTreeMap<*const Observation, usize>,
            unique: &mut Vec<&'a Observation>,
            obs: &'a Arc<Observation>,
        ) -> i64 {
            let slot = *owners.entry(Arc::as_ptr(obs)).or_insert_with(|| {
                unique.push(obs.as_ref());
                unique.len() - 1
            });
            index_of(slot)
        }
        let query_indices: Vec<i64> = queries
            .iter()
            .map(|q| register(&mut owners, &mut unique, &q.observation))
            .collect();
        let native_indices: Vec<Vec<i64>> = native
            .iter()
            .map(|(domain, _)| {
                domain
                    .scope
                    .iter()
                    .map(|obs| register(&mut owners, &mut unique, obs))
                    .collect()
            })
            .collect();
        let decision_rows: Vec<&Arc<super::decision::Comparison>> = decisions
            .values()
            .copied()
            .filter(|d| d.compatible.contains(&false))
            .collect();
        let decision_indices: Vec<Vec<i64>> = decision_rows
            .iter()
            .map(|d| {
                d.domain()
                    .scope
                    .iter()
                    .map(|obs| register(&mut owners, &mut unique, obs))
                    .collect()
            })
            .collect();
        let all_states = if unique.is_empty() {
            None
        } else {
            Some(self.net.state_with(&unique, self.fixed.as_deref())?)
        };
        let gather = |indices: Vec<i64>| -> Result<Tensor<2>, String> {
            let states = all_states
                .as_ref()
                .ok_or("missing minibatch state tensor")?;
            let len = indices.len();
            Ok(states.clone().select(
                0,
                Tensor::<1, Int>::from_data(TensorData::new(indices, [len]), &self.device),
            ))
        };

        // Sum first, then normalize by observed counts. Missing and censored labels
        // never enter the batch; multiple possible grades are a single observation.
        let mut terms = Vec::new();
        if !queries.is_empty() {
            let n = queries.len();
            let z_queries = gather(query_indices)?;
            let output = self.net.forward_raw(&queries, z_queries)?;
            let mut task = Vec::new();
            for q in &queries {
                let t = std::mem::discriminant(&q.measure);
                // One observation at one cut and delay has many action siblings; finer price
                // grids do not promote it to more trials ([`trial_weights`]). A read with no
                // order is not sampled: it is issued with certainty.
                let one_in = match &q.action {
                    Some(a) => a.one_in,
                    None => 1,
                };
                let scope = (
                    q.observation.cut,
                    &q.observation.origin,
                    &q.observation.listing,
                    q.horizon_ns,
                    q.action.as_ref().map(|a| a.basis),
                );
                task.push((t, scope, one_in));
            }
            let weights = trial_weights(&task, &mut groups)?;
            let mut scalar = vec![0.; n];
            let mut bounded = vec![0.; n];
            let mut partial = vec![0.; n];
            let mut bins = vec![0.; 3 * n];
            for (i, weight) in weights.into_iter().enumerate() {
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
            // A read of a price scores the mass of its cell (`tick.rs`), at least zero; a bounded
            // settlement award in [0, 1] scores its Bernoulli log-loss on logits. A row of
            // neither stands open on both sides, mass one, and weighs nothing here.
            let mask = column(bounded);
            let side = |edge: Option<f32>| match edge {
                Some(at) => (at, 1.),
                None => (0., 0.),
            };
            let (mut lo, mut has_lo, mut hi, mut has_hi) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            let (mut quoted, mut stayed) = (Vec::new(), Vec::new());
            for read in &cells {
                let (cell, own) = match read {
                    Some((cell, own)) => (*cell, *own),
                    None => (
                        super::Cell {
                            value: 0.,
                            lo: None,
                            hi: None,
                        },
                        false,
                    ),
                };
                let (l, open_l) = side(cell.lo);
                let (h, open_h) = side(cell.hi);
                // An open side's edge stands one step past the other so the masked branch is finite.
                lo.push(if open_l > 0. { l } else { h - 1. });
                hi.push(if open_h > 0. { h } else { l + 1. });
                has_lo.push(open_l);
                has_hi.push(open_h);
                quoted.push(f32::from(own));
                stayed.push(f32::from(cell.value == 0.));
            }
            let grid = super::tick::CellTensors {
                lo: column(lo),
                hi: column(hi),
                has_lo: column(has_lo),
                has_hi: column(has_hi),
            };
            let stays = super::tick::HurdleTensors {
                logit: output.clone().narrow(1, 8, 1),
                has_anchor: column(quoted),
                at_anchor: column(stayed),
            };
            let cell_nll = super::tick::cell_nll(
                &grid,
                output.clone().narrow(1, 0, 1),
                output.clone().narrow(1, 1, 1),
                output.clone().narrow(1, 7, 1),
                Some(&stays),
            );
            let odds = output.clone().narrow(1, 6, 1);
            let bce = odds.clone().clamp_min(0.) - truth.clone() * odds.clone()
                + odds.abs().neg().exp().log1p();
            let density =
                (cell_nll * mask.clone().neg().add_scalar(1.) + bce * mask) * column(scalar);
            let class = log_softmax(output.clone().narrow(1, 2, 3), 1)
                * Tensor::<2>::from_data(TensorData::new(bins, [n, 3]), &self.device);
            let fraction = (output.narrow(1, 5, 1) - truth).square() * column(partial);
            terms.push(density.sum() - class.sum() + fraction.sum());
        }
        let mut observed = queries.len() + native.len();
        let mut count = groups.len() + usize::from(!native.is_empty());
        let weights = native_weights(native.iter().map(|(domain, _)| *domain))?;
        for (((domain, mask), indices), weight) in native.into_iter().zip(native_indices).zip(weights) {
            let z_scope = gather(indices)?;
            let scores = self
                .net
                .scores_with_states(domain, z_scope)?
                .reshape([mask.len()]);
            if let Some(loss) = supervision::event_loss(scores, mask)? {
                terms.push(loss.mul_scalar(weight));
            }
        }
        let mut economic = Vec::new();
        let mut coarsened = Vec::new();
        for (decision, indices) in decision_rows.into_iter().zip(decision_indices) {
            let z_scope = gather(indices)?;
            let logits = self.net.scores_with_states(decision.domain(), z_scope)?;
            if let Some(s) = decision.score(logits.clone())? {
                economic.push(s)
            }
            if let Some(nll) = supervision::event_loss(
                logits.reshape([decision.compatible.len()]),
                &decision.compatible,
            )? {
                coarsened.push(nll);
                observed += 1;
            }
        }
        // The coarsened likelihood constrains the law even if no economic
        // contrast is identified. It never labels an unseen fill as a miss.
        let decision_count = economic.len();
        for scores in [economic, coarsened] {
            if !scores.is_empty() {
                terms.push(Tensor::cat(scores, 0).mean());
                count += 1;
            }
        }
        // What settlements taught the reader: each task's choices among readings, scored by the
        // compositional heads over the same reader, one term per task.
        if !lessons.is_empty() {
            let mut bodies = BTreeMap::<String, String>::new();
            let mut choices = Vec::with_capacity(lessons.len());
            for lesson in &lessons {
                for (layer, text) in &lesson.bodies {
                    if !bodies.contains_key(layer) {
                        bodies.insert(layer.clone(), text.clone());
                    }
                }
                choices.push(lesson.choice.clone());
            }
            let losses =
                self.net
                    .semantic
                    .choice_losses(&self.net.reader, &self.processor, &bodies, &choices)?;
            for task in losses.into_values() {
                if task.observed == 0 {
                    continue;
                }
                terms.push(task.sum.div_scalar(float_of_usize(task.observed)));
                count += 1;
                observed += task.observed;
            }
        }
        if let Some((_, batch)) = semantics {
            for task in self.net.reader.supervise(batch)?.into_values() {
                if task.observed == 0 {
                    continue;
                }
                terms.push(task.sum.div_scalar(float_of_usize(task.observed)));
                count += 1;
                observed += task.observed;
            }
        }
        if terms.is_empty() {
            return Err("no observed training event".into());
        }
        let loss = Tensor::cat(terms, 0)
            .sum()
            .div_scalar(float_of_usize(count));
        let loss_value = floats(loss.clone())?[0];
        let gradients = GradientsParams::from_grads(loss.backward(), &self.net);
        struct Tracked<'a> {
            grads: &'a GradientsParams,
            seen: bool,
            /// Whether to sum the squared gradients, or only to see whether there are any.
            sum: bool,
            sq_sum: Option<Tensor<1>>,
        }
        impl burn::module::ModuleVisitor for Tracked<'_> {
            fn visit_float<const D: usize>(&mut self, p: &burn::module::Param<Tensor<D>>) {
                if let Some(g) = self.grads.get::<D>(p.id) {
                    self.seen = true;
                    if !self.sum {
                        return;
                    }
                    let s = g.square().sum();
                    self.sq_sum = Some(match self.sq_sum.take() {
                        Some(acc) => acc + s,
                        None => s,
                    });
                }
            }
        }
        let mut reader_check = Tracked {
            grads: &gradients,
            seen: false,
            sum: false,
            sq_sum: None,
        };
        self.net.reader.visit(&mut reader_check);
        let reader_updated = reader_check.seen;
        let mut norm_check = Tracked {
            grads: &gradients,
            seen: false,
            sum: true,
            sq_sum: None,
        };
        self.net.visit(&mut norm_check);
        if gradients.is_empty() || !norm_check.seen {
            return Err("detached objective".into());
        }
        let grad_norm = match norm_check.sq_sum {
            Some(sq) => floats(sq.sqrt())?[0],
            None => 0.,
        };
        Ok((
            TrainingStats {
                loss: loss_value,
                lessons: lessons.len(),
                grad_norm,
                steps: self.lineage.steps,
                examples: observed,
                decision_count,
                parameters: self.net.num_params(),
                reader_updated,
            },
            gradients,
        ))
    }
}

/// One task's figures over a batch of lessons ([`Trainer::lesson_scores`]), each lesson read
/// with the weights as they stand. A lesson counts where its evidence found some alternative
/// incompatible, which is where the training objective takes it.
#[derive(Default)]
pub struct LessonScore {
    /// The lessons scored.
    pub lessons: usize,
    /// Their summed negative log mass on the readings each lesson found compatible: the training
    /// objective's own loss of them.
    pub nll: f64,
    /// Their summed ln(n/k), for n alternatives of which k are compatible: the score of a reader
    /// that weighs every alternative alike, against which `nll` is read.
    pub uniform: f64,
    /// Each lesson's energy spread, its largest alternative energy less its smallest: how far
    /// apart the reader holds the alternatives at all. A spread of s weighs no alternative more
    /// than e^s times another.
    pub spreads: Vec<f32>,
}

impl Trainer {
    /// Each task's figures over `lessons` ([`LessonScore`]): a prospective score of lessons whose
    /// texts were all stated after the weights' training cut.
    pub fn lesson_scores(&self, lessons: &[Arc<Lesson>]) -> Result<BTreeMap<String, LessonScore>, String> {
        let mut bodies = BTreeMap::<String, String>::new();
        let mut choices = Vec::with_capacity(lessons.len());
        for lesson in lessons {
            self.validate_cut(super::record_seq(&lesson.evidence)?)?;
            for (layer, text) in &lesson.bodies {
                if !bodies.contains_key(layer) {
                    bodies.insert(layer.clone(), text.clone());
                }
            }
            choices.push(lesson.choice.clone());
        }
        let model = self.net.valid();
        let mut counted = Vec::with_capacity(choices.len());
        let mut losses = Vec::with_capacity(choices.len());
        let mut energies = Vec::with_capacity(choices.len());
        for scored in model
            .semantic
            .choice_scores(&model.reader, &self.processor, &bodies, &choices)?
        {
            let Some(loss) = scored.loss else {
                continue;
            };
            losses.push(loss);
            energies.push(scored.energies);
            counted.push((scored.task, scored.compatible));
        }
        let mut out = BTreeMap::<String, LessonScore>::new();
        if counted.is_empty() {
            return Ok(out);
        }
        // Read back once per batch: every lesson's loss, then every lesson's energies end to end.
        let losses = floats(Tensor::cat(losses, 0))?;
        let energies = floats(Tensor::cat(energies, 0))?;
        if losses.len() != counted.len() {
            return Err("a lesson's loss is not one number".into());
        }
        let mut at = 0usize;
        for ((task, compatible), loss) in counted.into_iter().zip(losses) {
            let end = at
                .checked_add(compatible.len())
                .ok_or("an energy index past usize")?;
            let own = energies.get(at..end).ok_or("fewer energies than alternatives")?;
            at = end;
            let (Some(high), Some(low)) = (
                own.iter().copied().reduce(f32::max),
                own.iter().copied().reduce(f32::min),
            ) else {
                return Err("a scored lesson with no alternative".into());
            };
            if !loss.is_finite() || !high.is_finite() || !low.is_finite() {
                return Err(format!("task `{task}`: a lesson's loss or energies are not finite"));
            }
            let alternatives = count_f64(compatible.len())?;
            let fitting = count_f64(compatible.iter().filter(|c| **c).count())?;
            let entry = out.entry(task).or_default();
            entry.lessons += 1;
            entry.nll += f64::from(loss);
            entry.uniform += (alternatives / fitting).ln();
            entry.spreads.push(high - low);
        }
        if at != energies.len() {
            return Err("more energies than the lessons' alternatives".into());
        }
        Ok(out)
    }
}

/// Z*'s own reader weighs System One's readings: the trained reader and compositional heads,
/// read without a graph, stated by the checkpoint lineage they come from.
impl Weigh for Trainer {
    fn version(&self) -> String {
        let initial: String = self.lineage.initial.iter().map(|b| format!("{b:02x}")).collect();
        let through = match self.lineage.through {
            Some(cut) => cut.to_string(),
            None => "no cut".into(),
        };
        format!(
            "z* reader from {initial} after {} steps through {through}",
            self.lineage.steps
        )
    }

    fn weigh(
        &self,
        bodies: &BTreeMap<String, String>,
        alternatives: &[Vec<reading::semantic::graph::TypedEdge>],
    ) -> Result<Vec<f32>, String> {
        let model = self.net.valid();
        model
            .semantic
            .weigh(&model.reader, &self.processor, bodies, alternatives)
    }
}

/// Sibling interventions on the same public observation share the
/// family's likelihood weight. The probability of a sampled joint scope
/// must be stated once for that scope. Marginal inclusion probabilities
/// do not establish a joint sampling design.
fn native_weights<'a>(domains: impl Iterator<Item = &'a Native>) -> Result<Vec<f32>, String> {
    let mut tasks = Vec::new();
    for domain in domains {
        let first = domain.scope.first().ok_or("empty native scope")?;
        if domain.scope.iter().any(|o| o.one_in != first.one_in) {
            return Err("native scope lacks a common inclusion probability".into());
        }
        let mut family: Vec<_> = domain.scope.iter()
            .map(|o| (o.cut, &o.origin, &o.listing, o.book_seq))
            .collect();
        family.sort_unstable();
        tasks.push(((), family, first.one_in));
    }
    trial_weights(&tasks, &mut std::collections::HashMap::new())
}

/// The weight of each trial in a minibatch. Each kind of read gets one unit of mass, split
/// equally across its families (one observation at one cut, delay and basis), and within a
/// family a trial weighs as the inverse of the chance it was issued with, normalized over the
/// family (the Hajek estimator): a limit drawn one in k stands for k limits, and a family issued
/// whole is split equally. `families` holds, per kind, the summed chances of each family.
fn trial_weights<K, S>(
    tasks: &[(K, S, u64)],
    families: &mut std::collections::HashMap<K, BTreeMap<S, u64>>,
) -> Result<Vec<f32>, String>
where
    K: std::hash::Hash + Eq + Copy,
    S: Ord + Clone,
{
    for (kind, scope, one_in) in tasks {
        if *one_in == 0 {
            return Err("a trial issued with no chance".into());
        }
        let family = families.entry(*kind).or_default().entry(scope.clone()).or_insert(0u64);
        *family = family.checked_add(*one_in).ok_or("family weight overflow")?;
    }
    tasks
        .iter()
        .map(|(kind, scope, one_in)| {
            let kind_families = families.get(kind).ok_or("kind registered above")?;
            let family = kind_families.get(scope).ok_or("family registered above")?;
            Ok(float_of(*one_in) / float_of(*family) / float_of_usize(kind_families.len()))
        })
        .collect()
}
#[cfg(test)]
mod tests {
    use super::*;

    /// A family issued whole is split equally; a drawn limit weighs as the inverse of its
    /// chance against the certain one beside it; every kind of read keeps one unit of mass
    /// whatever its families' sizes; an order issued with no chance is refused.
    #[test]
    fn a_trial_weighs_as_the_inverse_of_its_chance_within_its_family() {
        // Kind 0, family A issued whole (three certain trials); family B the touch and one
        // limit drawn one in six. Kind 1, one family of one read.
        let tasks = [(0u8, 'A', 1u64), (0, 'A', 1), (0, 'A', 1), (0, 'B', 1), (0, 'B', 6), (1, 'C', 1)];
        let mut families = std::collections::HashMap::new();
        let w = trial_weights(&tasks, &mut families).expect("weights");
        let close = |a: f32, b: f32| (a - b).abs() < 1e-6;
        assert!(close(w[0], 1. / 3. / 2.) && close(w[1], w[0]) && close(w[2], w[0]));
        assert!(close(w[3], 1. / 7. / 2.));
        assert!(close(w[4], 6. / 7. / 2.));
        assert!(close(w[5], 1.));
        assert!(close(w[..5].iter().sum::<f32>(), 1.));
        assert_eq!(families.len(), 2);
        let mut fresh = std::collections::HashMap::new();
        assert!(trial_weights(&[(0u8, 'A', 0u64)], &mut fresh).is_err());
    }
}
