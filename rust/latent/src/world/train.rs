use super::{
    epistemic::{bootstrap_weight, Epistemic, LatentManifold},
    network::{floats, Coder, World},
    survival, value, Estimate, FillObservation, History, Lineage, Measure, Native, Observation,
    Processor, Query, Target,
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

// classified(measured_machine): positive floor preventing log(0) in survival likelihoods
const SURV_PROB_EPS: f32 = 1e-7;
// classified(measured_machine): minimum positive interval width (0.1 ms) when lo_ns == hi_ns
const MIN_INTERVAL_S: f32 = 1e-4;
// classified(measured_machine): ensemble loss weight (1 / ENSEMBLE_HEADS = 0.2) over detached hidden state
const ENSEMBLE_LOSS_WEIGHT: f32 = 0.2;

struct Differentiated {
    stats: TrainingStats,
    gradients: GradientsParams,
    latent_batch: Option<Vec<f32>>,
    batch_max_wall: Option<u64>,
    batch_tape: Option<[u8; 32]>,
}

pub struct Example {
    pub usable: u64,
    pub target: Target,
}

#[derive(Clone, Copy, Debug)]
pub struct Rates {
    pub reader: f64,
    pub heads: f64,
    pub warmup: u64,
    pub clip: Option<f32>,
}

impl Rates {
    pub fn flat(rate: f64) -> Self {
        Self {
            reader: rate,
            heads: rate,
            warmup: 0,
            clip: None,
        }
    }
}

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
    pub lessons: usize,
    pub grad_norm: f32,
    pub steps: u64,
    pub examples: usize,
    pub parameters: usize,
    pub reader_updated: bool,
    pub decision_count: usize,
}

type CachedState = Option<(std::sync::Weak<Observation>, Tensor<2>, Vec<f32>)>;

pub struct Trainer {
    pub(super) net: World,
    pub(super) opt: ModuleOptimizer,
    pub processor: Processor,
    pub(super) lineage: Lineage,
    pub(super) manifold: LatentManifold,
    pub(super) device: Device,
    cached: Mutex<CachedState>,
    readings: Option<std::path::PathBuf>,
    fixed: Option<Arc<Coder>>,
}

/// Classification of one fill observation inside a training batch.
enum FillKind {
    Observed { class: usize, eval_s: f32 },
    RightCensoredEmpty { eval_s: f32 },
    RightCensoredPartial { eval_s: f32 },
    Interval { lo_s: f32, hi_s: f32, whole: bool },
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
        let net = World::new(weights, &device, architecture)?.train();
        Ok(Self {
            net,
            opt: AdamConfig::new().init(),
            processor,
            lineage,
            manifold: LatentManifold::new(architecture.width),
            device,
            cached: Mutex::new(None),
            readings: None,
            fixed: None,
        })
    }

    pub fn keep_readings(&mut self, root: &std::path::Path) {
        self.readings = Some(root.to_path_buf());
    }

    pub fn lineage(&self) -> &Lineage {
        &self.lineage
    }

    pub fn manifold(&self) -> &LatentManifold {
        &self.manifold
    }

    /// Record the identity digest of the tape currently being trained on.
    pub fn set_trained_tape(&mut self, tape: [u8; 32]) {
        self.lineage.trained_tape = Some(tape);
    }

    /// Advance the checkpoint's training maturity wall-clock watermark monotonically (used when
    /// folding a tape whose labels matured up to `wall_ns`).
    pub fn advance_maturity_wall_ns(&mut self, wall_ns: u64) {
        self.lineage.max_maturity_wall_ns = Some(match self.lineage.max_maturity_wall_ns {
            Some(prev) => prev.max(wall_ns),
            None => wall_ns,
        });
    }

    /// Transition training cleanly to a strictly future tape (`start_wall_ns > max_maturity_wall_ns`),
    /// preserving monotonic wall-time causality across multi-day or pretrain -> live continuations.
    pub fn begin_tape(&mut self, tape: [u8; 32], start_wall_ns: u64) -> Result<(), String> {
        if self.lineage.trained_tape == Some(tape) {
            return Ok(());
        }
        if let Some(max_wall) = self.lineage.max_maturity_wall_ns {
            if start_wall_ns <= max_wall {
                return Err(
                    "cannot begin training on another tape at or before prior max_maturity_wall_ns"
                        .into(),
                );
            }
        }
        self.lineage.trained_tape = Some(tape);
        self.lineage.through = None;
        Ok(())
    }

    /// Refine in-checkpoint whitening moments (e.g. from an initial unlabeled corpus pass).
    pub fn set_reading_moments(
        &mut self,
        mean: Vec<f32>,
        inv_std: Vec<f32>,
    ) -> Result<(), String> {
        self.net.set_reading_moments(mean, inv_std)
    }

    pub fn fix_reader(&mut self) -> Result<(), String> {
        if self.fixed.is_none() {
            self.fixed = Some(Arc::new(self.net.valid().coder(self.readings.as_deref())?));
        }
        Ok(())
    }

    pub fn fixed_readings(&self) -> Option<(Option<[u8; 32]>, u64, u64)> {
        self.fixed.as_ref().map(|coder| {
            let (read, found) = coder.counts();
            (coder.kept_under(), read, found)
        })
    }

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

    pub fn event_decay_rate(&self) -> Result<f32, String> {
        self.net.event_decay_rate()
    }

    pub fn tail_df_base(&self) -> Result<Vec<f32>, String> {
        self.net.tail_df_base()
    }

    pub fn learned(&self) -> Result<super::Learned, String> {
        Ok(super::Learned {
            rates: self.decay_rates()?,
            event_rate: self.event_decay_rate()?,
            recall: self.net.recall(
                self.lineage.architecture.neighbors,
                self.lineage.architecture.probes,
            )?,
            coder: Arc::new(self.net.valid().coder(self.readings.as_deref())?),
        })
    }

    pub fn history(&self) -> Result<History, String> {
        History::with_learned(self.learned()?)
    }

    /// Pillar 6 cross-tape causality check:
    /// - Untrained weights (`through == None` and `max_maturity_wall_ns == None`): always allowed.
    /// - Same tape (`trained_tape == Some(obs.tape)` or legacy unbound `trained_tape == None`):
    ///   require `obs.cut > through`.
    /// - Different tape (`trained_tape == Some(t)` with `t != obs.tape`):
    ///   require `obs.at.wall_ns > max_maturity_wall_ns` (strictly prospective in wall time —
    ///   zero lookahead across tapes, unblocking cross-day evaluation and deploying `train-1`
    ///   checkpoints onto fresh `probe-2` tapes starting at `cut = 0`).
    pub fn validate_observation(&self, obs: &Observation) -> Result<(), String> {
        let Some(through) = self.lineage.through else {
            if let Some(max_wall) = self.lineage.max_maturity_wall_ns {
                if self
                    .lineage
                    .trained_tape
                    .is_some_and(|t| t != obs.tape)
                    && obs.at.wall_ns <= max_wall
                {
                    return Err(
                        "cross-tape read requires observation wall_ns strictly after training max_maturity_wall_ns"
                            .into(),
                    );
                }
            }
            return Ok(());
        };
        match self.lineage.trained_tape {
            Some(trained_tape) if trained_tape == obs.tape => {
                if through >= obs.cut {
                    return Err(
                        "read requires weights trained on strictly earlier evidence, or on none"
                            .into(),
                    );
                }
                Ok(())
            }
            Some(_) => match self.lineage.max_maturity_wall_ns {
                Some(max_wall) if obs.at.wall_ns > max_wall => Ok(()),
                Some(_) => Err(
                    "cross-tape read requires observation wall_ns strictly after training max_maturity_wall_ns"
                        .into(),
                ),
                None => Err(
                    "cross-tape read refused: checkpoint lacks max_maturity_wall_ns provenance"
                        .into(),
                ),
            },
            None => {
                if through >= obs.cut {
                    return Err(
                        "read requires weights trained on strictly earlier evidence, or on none"
                            .into(),
                    );
                }
                Ok(())
            }
        }
    }

    fn validate_cut(&self, cut: u64) -> Result<(), String> {
        if self.lineage.through.is_some_and(|trained| trained >= cut) {
            return Err(
                "read requires weights trained on strictly earlier evidence, or on none".into(),
            );
        }
        Ok(())
    }

    /// Strictly prospective prediction (enforces same-tape cut or cross-tape wall-clock causality).
    pub fn predict(&self, queries: &[Query]) -> Result<Vec<Estimate>, String> {
        for q in queries {
            self.validate_observation(&q.observation)?;
        }
        self.predict_unchecked(queries)
    }

    /// Explicit offline diagnostic prediction bypassing causality checks (for retrospective
    /// `zstar-state evaluate --diagnostic` audits ONLY; never use for live or prospective scoring).
    pub fn predict_diagnostic(&self, queries: &[Query]) -> Result<Vec<Estimate>, String> {
        self.predict_unchecked(queries)
    }

    fn predict_unchecked(&self, queries: &[Query]) -> Result<Vec<Estimate>, String> {
        let first = &queries.first().ok_or("empty reads")?.observation;
        let model = self.net.valid();
        let fixed = self.fixed.as_deref();
        let q_refs: Vec<&Query> = queries.iter().collect();
        let (prepared, mahalanobis) =
            if queries.iter().all(|q| Arc::ptr_eq(first, &q.observation)) {
                let (z, z_vec) = self.inference_state(&model, first)?;
                let m = self.manifold.mahalanobis(&z_vec)?;
                (Some(z), vec![m; queries.len()])
            } else {
                let z = model.encode_queries(&q_refs, None, fixed)?;
                let z_flat = floats(z.clone())?;
                let width = self.lineage.architecture.width;
                let mut m_vec = Vec::with_capacity(queries.len());
                for row in z_flat.chunks_exact(width) {
                    m_vec.push(self.manifold.mahalanobis(row)?);
                }
                // Pass already-encoded z directly via per-query state below? Wait: encode_queries
                // is already evaluated; pass None? No, let's avoid recomputing!
                return model.predict_with_epistemic_states(&q_refs, z, &m_vec);
            };
        model.predict_with_epistemic(&q_refs, prepared, fixed, &mahalanobis)
    }

    fn inference_state(
        &self,
        model: &World,
        observation: &Arc<Observation>,
    ) -> Result<(Tensor<2>, Vec<f32>), String> {
        let mut cache = match self.cached.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        let id = Arc::downgrade(observation);
        if let Some((key, z, z_vec)) = cache.as_ref() {
            if key.ptr_eq(&id) {
                return Ok((z.clone(), z_vec.clone()));
            }
        }
        let z = model.state_with(&[observation], self.fixed.as_deref())?;
        let z_vec = floats(z.clone())?;
        *cache = Some((id, z.clone(), z_vec.clone()));
        Ok((z, z_vec))
    }

    /// Strictly prospective joint distribution over `domain`.
    pub fn distribution(&self, domain: &Native) -> Result<Vec<f32>, String> {
        self.distribution_with_epistemic(domain).map(|(p, _)| p)
    }

    /// Strictly prospective joint distribution paired with explicit out-of-support `Epistemic`
    /// novelty diagnostics (feeding monotonically into `calibration.rs` to widen `K`).
    pub fn distribution_with_epistemic(
        &self,
        domain: &Native,
    ) -> Result<(Vec<f32>, Epistemic), String> {
        domain.cut()?;
        for obs in &domain.scope {
            self.validate_observation(obs)?;
        }
        self.distribution_unchecked(domain)
    }

    /// Explicit offline diagnostic distribution bypassing causality checks (for retrospective
    /// diagnostics ONLY).
    pub fn distribution_diagnostic(
        &self,
        domain: &Native,
    ) -> Result<(Vec<f32>, Epistemic), String> {
        domain.cut()?;
        self.distribution_unchecked(domain)
    }

    fn distribution_unchecked(&self, domain: &Native) -> Result<(Vec<f32>, Epistemic), String> {
        let model = self.net.valid();
        let width = self.lineage.architecture.width;
        let (z, max_maha) = match domain.scope.as_slice() {
            [observation] => {
                let (z, z_vec) = self.inference_state(&model, observation)?;
                (z, self.manifold.mahalanobis(&z_vec)?)
            }
            scope => {
                let refs: Vec<&Observation> = scope.iter().map(Arc::as_ref).collect();
                let z = model.state_with(&refs, self.fixed.as_deref())?;
                let flat = floats(z.clone())?;
                let mut best = 0.0f32;
                for row in flat.chunks_exact(width) {
                    best = best.max(self.manifold.mahalanobis(row)?);
                }
                (z, best)
            }
        };
        let (scores, joint_hidden) = model.scores_and_hidden(domain, z)?;
        let probs = floats(softmax(scores.clone(), 1))?;
        let head_tv_spread = model.joint_ensemble_spread(&scores.detach(), &joint_hidden)?;
        let recall_max_sim = domain
            .scope
            .iter()
            .map(|o| o.recall_max_sim)
            .fold(f32::INFINITY, f32::min);
        let recall_max_sim = if recall_max_sim.is_finite() {
            recall_max_sim
        } else {
            0.0
        };
        let missing: usize = domain.scope.iter().map(|o| o.missing_sources).sum();
        let epistemic = Epistemic {
            mahalanobis_z: max_maha,
            recall_max_sim,
            head_tv_spread,
            missing_sources: u32::try_from(missing).map_err(|_| "missing_sources overflow")?,
        };
        Ok((probs, epistemic))
    }

    pub fn similarity(&self, scope: &[Arc<Observation>]) -> Result<Vec<f32>, String> {
        let cut = scope.first().ok_or("empty scope")?.cut;
        for obs in scope {
            self.validate_observation(obs)?;
            if obs.cut != cut {
                return Err("mixed discovery cuts".into());
            }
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
            if semantics.is_some()
                || examples
                    .iter()
                    .any(|e| matches!(e.target, Target::Reading(_)))
            {
                return Err("a lesson teaches the reader, which this run fixes".into());
            }
            self.fix_reader()?;
        } else if self.fixed.is_some() {
            return Err("this run fixed its reader, so no step teaches it".into());
        }
        let Differentiated {
            stats,
            mut gradients,
            latent_batch,
            batch_max_wall,
            batch_tape,
        } = self.differentiate(through, examples, semantics)?;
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
        if let Some(zs) = latent_batch {
            self.manifold.update_batch(&zs)?;
        }
        if self.lineage.trained_tape.is_none() {
            if let Some(tape) = batch_tape {
                self.lineage.trained_tape = Some(tape);
            }
        }
        if let Some(wall) = batch_max_wall {
            self.advance_maturity_wall_ns(wall);
        }
        self.lineage.steps += 1;
        self.lineage.through = Some(through);
        Ok(TrainingStats {
            steps: self.lineage.steps,
            ..stats
        })
    }

    pub fn inspect_joint(
        &self,
        through: u64,
        examples: &[Example],
        tape: &str,
        semantics: &supervision::Batch,
    ) -> Result<TrainingStats, String> {
        self.differentiate(through, examples, Some((tape, semantics)))
            .map(|d| d.stats)
    }

    pub fn inspect(&self, through: u64, examples: &[Example]) -> Result<TrainingStats, String> {
        self.differentiate(through, examples, None).map(|d| d.stats)
    }

    fn differentiate(
        &self,
        through: u64,
        examples: &[Example],
        semantics: Option<(&str, &supervision::Batch)>,
    ) -> Result<Differentiated, String> {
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
        let mut fills: Vec<Option<FillKind>> = Vec::new();
        let mut cells: Vec<Option<(super::Cell, bool)>> = Vec::new();
        let mut groups = std::collections::HashMap::new();
        let mut native = Vec::new();
        let mut lessons: Vec<&Arc<Lesson>> = Vec::new();
        let mut decisions = std::collections::BTreeMap::new();
        let mut batch_max_wall: Option<u64> = None;
        let mut batch_tape: Option<[u8; 32]> = None;

        let mut note_wall = |wall: u64| {
            batch_max_wall = Some(match batch_max_wall {
                Some(prev) => prev.max(wall),
                None => wall,
            });
        };

        for ex in examples {
            if ex.usable > through || ex.usable <= ex.target.cut()? {
                return Err("label outside causal training window".into());
            }
            if let Some(obs_tape) = ex.target.tape() {
                if let Some(trained) = self.lineage.trained_tape {
                    if trained != obs_tape {
                        return Err("training batch mixes examples from another tape".into());
                    }
                }
                match batch_tape {
                    None => batch_tape = Some(obs_tape),
                    Some(prev) if prev == obs_tape => {}
                    Some(_) => return Err("training batch mixes examples from distinct tapes".into()),
                }
            }
            if let Some(w) = ex.target.observation_wall_ns() {
                note_wall(w);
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
                Target::Scalar {
                    query,
                    value: y,
                    cell,
                } => {
                    if query.measure == Measure::Fill {
                        return Err("fill requires a quantity observation".into());
                    }
                    if let Some(mat) = query.observation.at.wall_ns.checked_add(query.horizon_ns) {
                        note_wall(mat);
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
                        fills.push(None);
                        cells.push(None);
                    } else {
                        let cell = cell.ok_or("a read of a price with no cell of its grid")?;
                        let (_, own) = query
                            .frame()
                            .ok_or("a read of a price with no quote to state it from")?;
                        if !cell.value.is_finite() {
                            return Err("invalid scalar label".into());
                        }
                        queries.push(query);
                        values.push(cell.value);
                        fills.push(None);
                        cells.push(Some((cell, own)));
                    }
                }
                Target::Fill { query, outcome } => {
                    let size = &query.action.as_ref().ok_or("fill without action")?.quantity;
                    if query.measure != Measure::Fill || !size.is_positive() {
                        return Err("invalid fill query or order size".into());
                    }
                    match outcome {
                        FillObservation::Observed { filled } => {
                            if filled.is_negative() || filled.compare(size) == Cmp::Greater {
                                return Err("invalid fill quantity".into());
                            }
                            if let Some(mat) =
                                query.observation.at.wall_ns.checked_add(query.horizon_ns)
                            {
                                note_wall(mat);
                            }
                            let class = if filled.is_zero() {
                                0
                            } else if filled == size {
                                2
                            } else {
                                1
                            };
                            let frac = value(filled)? / value(size)?;
                            queries.push(query);
                            values.push(frac);
                            fills.push(Some(FillKind::Observed {
                                class,
                                eval_s: survival::ns_to_s_f32(query.horizon_ns),
                            }));
                            cells.push(None);
                        }
                        FillObservation::RightCensoredEmpty { elapsed_ns } => {
                            if let Some(mat) =
                                query.observation.at.wall_ns.checked_add(*elapsed_ns)
                            {
                                note_wall(mat);
                            }
                            queries.push(query);
                            values.push(0.0);
                            fills.push(Some(FillKind::RightCensoredEmpty {
                                eval_s: survival::ns_to_s_f32(*elapsed_ns),
                            }));
                            cells.push(None);
                        }
                        FillObservation::RightCensoredPartial { elapsed_ns, filled } => {
                            if !filled.is_positive() || filled.compare(size) != Cmp::Less {
                                return Err("invalid right-censored partial fill quantity".into());
                            }
                            if let Some(mat) =
                                query.observation.at.wall_ns.checked_add(*elapsed_ns)
                            {
                                note_wall(mat);
                            }
                            let frac = value(filled)? / value(size)?;
                            queries.push(query);
                            values.push(frac);
                            fills.push(Some(FillKind::RightCensoredPartial {
                                eval_s: survival::ns_to_s_f32(*elapsed_ns),
                            }));
                            cells.push(None);
                        }
                        FillObservation::Interval {
                            lo_ns,
                            hi_ns,
                            whole,
                        } => {
                            if lo_ns > hi_ns {
                                return Err("invalid fill interval (lo_ns > hi_ns)".into());
                            }
                            if let Some(mat) = query.observation.at.wall_ns.checked_add(*hi_ns) {
                                note_wall(mat);
                            }
                            let lo_s = survival::ns_to_s_f32(*lo_ns);
                            let hi_s = survival::ns_to_s_f32(*hi_ns).max(lo_s + MIN_INTERVAL_S);
                            queries.push(query);
                            values.push(if *whole { 1.0 } else { 0.5 });
                            fills.push(Some(FillKind::Interval {
                                lo_s,
                                hi_s,
                                whole: *whole,
                            }));
                            cells.push(None);
                        }
                    }
                }
            }
        }

        // Encode every distinct observation in ONE pass.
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
        let latent_batch = match &all_states {
            Some(s) => Some(floats(s.clone().detach())?),
            None => None,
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

        let mut terms = Vec::new();
        if !queries.is_empty() {
            let n = queries.len();
            let z_queries = gather(query_indices)?;
            let heads = self.net.forward_heads(&queries, z_queries)?;
            let mut task = Vec::new();
            for q in &queries {
                let t = std::mem::discriminant(&q.measure);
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
            let mut scalar_w = vec![0.0f32; n];
            let mut bounded_mask = vec![0.0f32; n];
            let mut eval_s = vec![0.0f32; n];
            let mut empty_w = vec![0.0f32; n];
            let mut partial_w = vec![0.0f32; n];
            let mut partial_frac_w = vec![0.0f32; n];
            let mut whole_w = vec![0.0f32; n];
            let mut interval_idx: Vec<usize> = Vec::new();
            let mut interval_lo_s: Vec<f32> = Vec::new();
            let mut interval_hi_s: Vec<f32> = Vec::new();
            let mut interval_whole: Vec<f32> = Vec::new();
            let mut interval_w: Vec<f32> = Vec::new();

            for (i, weight) in weights.iter().copied().enumerate() {
                match &fills[i] {
                    Some(FillKind::Observed { class, eval_s: t, .. }) => {
                        eval_s[i] = *t;
                        match class {
                            0 => empty_w[i] = weight,
                            1 => {
                                partial_w[i] = weight;
                                partial_frac_w[i] = weight;
                            }
                            _ => whole_w[i] = weight,
                        }
                    }
                    Some(FillKind::RightCensoredEmpty { eval_s: t }) => {
                        eval_s[i] = *t;
                        empty_w[i] = weight;
                    }
                    Some(FillKind::RightCensoredPartial { eval_s: t }) => {
                        eval_s[i] = *t;
                        partial_w[i] = weight;
                    }
                    Some(FillKind::Interval { lo_s, hi_s, whole }) => {
                        interval_idx.push(i);
                        interval_lo_s.push(*lo_s);
                        interval_hi_s.push(*hi_s);
                        interval_whole.push(f32::from(*whole));
                        interval_w.push(weight);
                    }
                    None => {
                        if queries[i].bounded().is_some() {
                            bounded_mask[i] = 1.0;
                        }
                        scalar_w[i] = weight;
                    }
                }
            }
            let column =
                |x: Vec<f32>| Tensor::<2>::from_data(TensorData::new(x, [n, 1]), &self.device);
            let truth = column(values.clone());
            let mask = column(bounded_mask.clone());

            // 1. Price hurdle-mixture cell NLL + bounded settlement BCE.
            let side = |edge: Option<f32>| match edge {
                Some(at) => (at, 1.),
                None => (0., 0.),
            };
            let (mut lo, mut has_lo, mut hi, mut has_hi) =
                (Vec::new(), Vec::new(), Vec::new(), Vec::new());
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
                logit: heads.scalar.clone().narrow(1, 4, 1),
                has_anchor: column(quoted),
                at_anchor: column(stayed),
            };
            let cell_nll = super::tick::cell_nll(
                &grid,
                heads.scalar.clone().narrow(1, 0, 1),
                heads.scalar.clone().narrow(1, 1, 1),
                heads.scalar.clone().narrow(1, 3, 1),
                Some(&stays),
            );
            let odds = heads.scalar.clone().narrow(1, 2, 1);
            let bce = odds.clone().clamp_min(0.) - truth.clone() * odds.clone()
                + odds.abs().neg().exp().log1p();
            let density =
                (cell_nll * mask.clone().neg().add_scalar(1.) + bce * mask) * column(scalar_w);

            // 2. Pillar 4 continuous-time monotone survival likelihood (uncensored + right-censored).
            let surv = survival::evaluate(
                &heads.survival_raw,
                &heads.survival_anchors,
                column(eval_s),
            );
            let surv_nll = surv.p_empty.clone().clamp_min(SURV_PROB_EPS).log().neg()
                * column(empty_w.clone())
                + surv.p_partial.clone().clamp_min(SURV_PROB_EPS).log().neg()
                    * column(partial_w.clone())
                + surv.p_whole.clone().clamp_min(SURV_PROB_EPS).log().neg()
                    * column(whole_w.clone());
            let fraction =
                (surv.partial_mean - truth.clone()).square() * column(partial_frac_w);
            let mut query_loss = density.sum() + surv_nll.sum() + fraction.sum();

            // 3. Exact fill-time interval supervision (row.change == true).
            if !interval_idx.is_empty() {
                let k = interval_idx.len();
                let sel = Tensor::<1, Int>::from_data(
                    TensorData::new(
                        interval_idx.iter().map(|&i| index_of(i)).collect(),
                        [k],
                    ),
                    &self.device,
                );
                let sub_raw = heads.survival_raw.clone().select(0, sel);
                let sub_anchors: Vec<_> = interval_idx
                    .iter()
                    .map(|&i| heads.survival_anchors[i])
                    .collect();
                let int_col = |v: Vec<f32>| {
                    Tensor::<2>::from_data(TensorData::new(v, [k, 1]), &self.device)
                };
                let int_nll = survival::interval_nll(
                    &sub_raw,
                    &sub_anchors,
                    int_col(interval_lo_s),
                    int_col(interval_hi_s),
                    int_col(interval_whole),
                );
                query_loss = query_loss + (int_nll * int_col(interval_w)).sum();
            }

            // 4. Pillar 6 lightweight M = 5 randomized-prior ensemble supervision (detached h).
            let ens_list = self.net.ensemble_scalar_logits(&heads.combined_detached);
            let base_odds_det = heads.scalar.clone().narrow(1, 2, 1).detach();
            let base_fill_log_det = Tensor::cat(
                vec![
                    surv.p_empty.detach().clamp_min(SURV_PROB_EPS).log(),
                    surv.p_partial.detach().clamp_min(SURV_PROB_EPS).log(),
                    surv.p_whole.detach().clamp_min(SURV_PROB_EPS).log(),
                ],
                1,
            );
            for (member, ens_out) in ens_list.into_iter().enumerate() {
                let mut boot_settle = vec![0.0f32; n];
                let mut boot_fill = vec![0.0f32; 3 * n];
                for i in 0..n {
                    let bw = bootstrap_weight(queries[i].observation.cut, member);
                    if bw == 0.0 {
                        continue;
                    }
                    if bounded_mask[i] > 0.0 {
                        boot_settle[i] = weights[i] * bw;
                    }
                    if empty_w[i] > 0.0 {
                        boot_fill[3 * i] = empty_w[i] * bw;
                    }
                    if partial_w[i] > 0.0 {
                        boot_fill[3 * i + 1] = partial_w[i] * bw;
                    }
                    if whole_w[i] > 0.0 {
                        boot_fill[3 * i + 2] = whole_w[i] * bw;
                    }
                }
                let e_odds = base_odds_det.clone() + ens_out.clone().narrow(1, 0, 1);
                let e_bce = (e_odds.clone().clamp_min(0.) - truth.clone() * e_odds.clone()
                    + e_odds.abs().neg().exp().log1p())
                    * column(boot_settle);
                let e_fill_logits = base_fill_log_det.clone() + ens_out.narrow(1, 1, 3);
                let e_fill = log_softmax(e_fill_logits, 1)
                    * Tensor::<2>::from_data(TensorData::new(boot_fill, [n, 3]), &self.device);
                query_loss =
                    query_loss + (e_bce.sum() - e_fill.sum()).mul_scalar(ENSEMBLE_LOSS_WEIGHT);
            }

            terms.push(query_loss);
        }

        let mut observed = queries.len() + native.len();
        let mut count = groups.len() + usize::from(!native.is_empty());
        let weights = native_weights(native.iter().map(|(domain, _)| *domain))?;
        for (((domain, mask), indices), weight) in
            native.into_iter().zip(native_indices).zip(weights)
        {
            let z_scope = gather(indices)?;
            let (scores, joint_hidden) = self.net.scores_and_hidden(domain, z_scope)?;
            let flat_scores = scores.clone().reshape([mask.len()]);
            if let Some(loss) = supervision::event_loss(flat_scores, mask)? {
                terms.push(loss.mul_scalar(weight));
            }
            // Train joint M = 5 ensemble heads on detached joint hidden representation.
            let cut = domain.cut()?;
            let ens_logits = self
                .net
                .joint_ensemble_logits(&scores.detach(), &joint_hidden);
            for (member, e_scores) in ens_logits.into_iter().enumerate() {
                let bw = bootstrap_weight(cut, member);
                if bw == 0.0 {
                    continue;
                }
                if let Some(e_loss) =
                    supervision::event_loss(e_scores.reshape([mask.len()]), mask)?
                {
                    terms.push(e_loss.mul_scalar(weight * bw * ENSEMBLE_LOSS_WEIGHT));
                }
            }
        }

        let mut economic = Vec::new();
        let mut coarsened = Vec::new();
        for (decision, indices) in decision_rows.into_iter().zip(decision_indices) {
            let z_scope = gather(indices)?;
            let (logits, joint_hidden) =
                self.net.scores_and_hidden(decision.domain(), z_scope)?;
            if let Some(s) = decision.score(logits.clone())? {
                economic.push(s)
            }
            if let Some(nll) = supervision::event_loss(
                logits.clone().reshape([decision.compatible.len()]),
                &decision.compatible,
            )? {
                coarsened.push(nll);
                observed += 1;
            }
            let cut = decision.domain().cut()?;
            let ens_logits = self
                .net
                .joint_ensemble_logits(&logits.detach(), &joint_hidden);
            for (member, e_scores) in ens_logits.into_iter().enumerate() {
                let bw = bootstrap_weight(cut, member);
                if bw == 0.0 {
                    continue;
                }
                if let Some(e_loss) = supervision::event_loss(
                    e_scores.reshape([decision.compatible.len()]),
                    &decision.compatible,
                )? {
                    coarsened.push(e_loss.mul_scalar(bw * ENSEMBLE_LOSS_WEIGHT));
                }
            }
        }
        let decision_count = economic.len();
        for scores in [economic, coarsened] {
            if !scores.is_empty() {
                terms.push(Tensor::cat(scores, 0).mean());
                count += 1;
            }
        }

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
        Ok(Differentiated {
            stats: TrainingStats {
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
            latent_batch,
            batch_max_wall,
            batch_tape,
        })
    }
}

#[derive(Default)]
pub struct LessonScore {
    pub lessons: usize,
    pub nll: f64,
    pub uniform: f64,
    pub spreads: Vec<f32>,
}

impl Trainer {
    pub fn lesson_scores(
        &self,
        lessons: &[Arc<Lesson>],
    ) -> Result<BTreeMap<String, LessonScore>, String> {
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
            let own = energies
                .get(at..end)
                .ok_or("fewer energies than alternatives")?;
            at = end;
            let (Some(high), Some(low)) = (
                own.iter().copied().reduce(f32::max),
                own.iter().copied().reduce(f32::min),
            ) else {
                return Err("a scored lesson with no alternative".into());
            };
            if !loss.is_finite() || !high.is_finite() || !low.is_finite() {
                return Err(format!(
                    "task `{task}`: a lesson's loss or energies are not finite"
                ));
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

impl Weigh for Trainer {
    fn version(&self) -> String {
        let initial: String = self
            .lineage
            .initial
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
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

fn native_weights<'a>(domains: impl Iterator<Item = &'a Native>) -> Result<Vec<f32>, String> {
    let mut tasks = Vec::new();
    for domain in domains {
        let first = domain.scope.first().ok_or("empty native scope")?;
        if domain.scope.iter().any(|o| o.one_in != first.one_in) {
            return Err("native scope lacks a common inclusion probability".into());
        }
        let mut family: Vec<_> = domain
            .scope
            .iter()
            .map(|o| (o.cut, &o.origin, &o.listing, o.book_seq))
            .collect();
        family.sort_unstable();
        tasks.push(((), family, first.one_in));
    }
    trial_weights(&tasks, &mut std::collections::HashMap::new())
}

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
        let family = families
            .entry(*kind)
            .or_default()
            .entry(scope.clone())
            .or_insert(0u64);
        *family = family
            .checked_add(*one_in)
            .ok_or("family weight overflow")?;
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

    #[test]
    fn a_trial_weighs_as_the_inverse_of_its_chance_within_its_family() {
        let tasks = [
            (0u8, 'A', 1u64),
            (0, 'A', 1),
            (0, 'A', 1),
            (0, 'B', 1),
            (0, 'B', 6),
            (1, 'C', 1),
        ];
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
