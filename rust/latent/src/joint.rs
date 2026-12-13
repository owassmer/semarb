//! A law over supplied native joint outcomes. Claim columns are named and shared;
//! neither column order nor row order carries economic information. The issuer
//! does not infer that the supplied domain exhausts the world: that is the compiler's job.
use crate::model::Weights;
use crate::number::{float_of_usize, index_of, rational};
use crate::read::{normalized, Prepared};
use crate::training::Recurrent;
use crate::{Fit, Latent, LatentError, LatentState, Payout, Refused};
use burn::optim::{GradientsAccumulator, GradientsParams};
use burn::prelude::*;
use burn::tensor::activation::log_softmax;
use burn::tensor::{Bool, TensorData};
use exact::name::{Agreement, Scoped, Source};
use exact::num::{Cmp, Mag, PosQ, Q};
use std::collections::BTreeSet;
use view::{Key, View};

#[derive(Clone, PartialEq, Eq)]
pub struct JointDomain {
    pub claims: Vec<Agreement>,
    pub outcomes: Vec<Vec<Q>>,
}

/// Inverse image of the public determinations recorded strictly before
/// `cut`. A row is a joint completion. Knowing one column never supplies a
/// receipt for another column, even if all surviving rows agree there.
pub struct Revelation {
    excluded: Vec<bool>,
    pub release: Option<u64>,
}

impl Revelation {
    pub fn rows(&self) -> impl Iterator<Item = usize> + '_ {
        self.excluded
            .iter()
            .enumerate()
            .filter_map(|(i, absent)| (!absent).then_some(i))
    }

    /// Pull a question back through the same physical receipt as the
    /// payout score. Rows are counted once even where several readings
    /// or executions have the same observable consequence.
    pub fn mass(&self, law: &[Q]) -> Result<Q, LatentError> {
        if law.len() != self.excluded.len() {
            return Err(LatentError::Range("unaligned issued probabilities"));
        }
        Ok(self.rows().fold(Q::zero(), |sum, i| sum.add(&law[i])))
    }
}

impl JointDomain {
    /// A measured grade is the inverse image of a ruling in an issued
    /// partition. Its cash receipts need not equal the grade witnesses.
    pub fn revealed_rows(
        &self,
        rows: &[usize],
        release: Option<u64>,
    ) -> Result<Revelation, LatentError> {
        let mut excluded = vec![true; self.outcomes.len()];
        for &i in rows {
            let slot = excluded.get_mut(i).ok_or(LatentError::Range("foreign joint grade"))?;
            if !*slot {
                return Err(LatentError::Range("duplicate joint grade"));
            }
            *slot = false;
        }
        Ok(Revelation { excluded, release })
    }

    pub fn revealed(
        &self,
        grades: &[Option<(u64, Q)>],
        cut: u64,
    ) -> Result<Revelation, LatentError> {
        if grades.len() != self.claims.len()
            || self.outcomes.is_empty()
            || self.outcomes.iter().any(|row| row.len() != grades.len())
        {
            return Err(LatentError::Range("unaligned native revelation"));
        }
        let mut excluded = vec![false; self.outcomes.len()];
        let mut release = (!grades.is_empty()).then_some(0);
        for (j, grade) in grades.iter().enumerate() {
            let Some((seq, value)) = grade.as_ref().filter(|(s, _)| *s < cut) else {
                release = None;
                continue;
            };
            release = release.map(|last| last.max(*seq));
            for (off, row) in excluded.iter_mut().zip(&self.outcomes) {
                *off |= row[j] != *value;
            }
        }
        Ok(Revelation { excluded, release })
    }
}

/// The public dependencies that the governing program actually traversed.
/// References name existing subjects at their original cut. Two paths to
/// one publication or determination resolve to one recurrent state.
#[derive(Clone, Default)]
pub struct JointEvidence {
    pub sources: BTreeSet<(Key, u64, [u8; 32])>,
    pub determinations: BTreeSet<(Key, u64)>,
}

impl JointEvidence {
    fn resolve(&self, view: &View) -> Result<Vec<crate::Subject>, LatentError> {
        let mut linked = Vec::new();
        for ((registry, code), seq, digest) in &self.sources {
            let source = Source::of(Scoped::of(registry, code));
            if *seq >= view.cut_u64() {
                return Err(LatentError::Range("future governing publication"));
            }
            if view.has_inline_source_receipt(&source, digest, *seq) {
                // Inline content already enters its listing's filter.
                continue;
            }
            let served = view.source_lineage(&source).is_some_and(|line| {
                line.revisions.iter().any(|r| {
                    r.observed_cut == *seq && r.has_body() && r.version.digest.bytes() == digest
                })
            });
            if !served {
                return Err(LatentError::Range("unbound governing publication"));
            }
            linked.push(crate::Subject::Source(source));
        }
        for ((registry, code), seq) in &self.determinations {
            let listing = Agreement::of(Scoped::of(registry, code));
            if *seq >= view.cut_u64()
                || !view.payout_fix(&listing).is_some_and(|fix| {
                    !fix.preliminary && !fix.disputed && fix.record == Mag::from_u64(*seq)
                })
            {
                return Err(LatentError::Range("unbound sibling determination"));
            }
            linked.push(crate::Subject::Agreement(listing));
        }
        Ok(linked)
    }
}

pub struct JointLaw {
    pub evidence: JointEvidence,
    pub domain: JointDomain,
    pub probabilities: Vec<Q>,
    pub cut: Mag,
    pub weights: [u8; 32],
    pub fitted_through: Option<Mag>,
    pub term_records: Vec<Mag>,
    pub conditioning: Option<crate::projection::Conditioning>,
}

impl JointLaw {
    /// Marginalize this very issue. Do not re-ask a smaller question.
    pub fn marginal(&self, claim: &Agreement, amount: &Q) -> Option<Q> {
        let col = self.domain.claims.iter().position(|c| c == claim)?;
        Some(
            self.domain
                .outcomes
                .iter()
                .zip(&self.probabilities)
                .filter(|(row, _)| row[col] == *amount)
                .fold(Q::zero(), |s, (_, p)| s.add(p)),
        )
    }
}

/// Increment in the joint score when a physical receipt arrives. No
/// assumption that the time of a partial reveal is independent of value
/// is needed for telescoping at fixed weights. It is not a score for the
/// arrival process or an early release of a calibration stake.
pub struct JointLesson<'a> {
    issued: &'a JointLaw,
    through: Mag,
    before: Revelation,
    after: Revelation,
}

impl<'a> JointLesson<'a> {
    pub fn at_receipt(
        issued: &'a JointLaw,
        grades: &[Option<(u64, Q)>],
        receipt: u64,
    ) -> Result<Option<Self>, LatentError> {
        let cut = receipt
            .checked_add(1)
            .ok_or(LatentError::Range("receipt cut"))?;
        Self::from_revelations(
            issued,
            grades,
            receipt,
            issued.domain.revealed(grades, receipt)?,
            issued.domain.revealed(grades, cut)?,
        )
    }

    /// Both masks must belong to one issue. A new receipt can remove
    /// worlds but cannot restore one excluded at an earlier cut.
    pub fn from_revelations(
        issued: &'a JointLaw,
        grades: &[Option<(u64, Q)>],
        receipt: u64,
        before: Revelation,
        after: Revelation,
    ) -> Result<Option<Self>, LatentError> {
        let cut = receipt
            .checked_add(1)
            .ok_or(LatentError::Range("receipt cut"))?;
        if !grades.iter().flatten().any(|(s, _)| *s == receipt)
            || grades
                .iter()
                .flatten()
                .any(|(s, _)| *s < cut && Mag::from_u64(*s).compare(&issued.cut) != Cmp::Greater)
        {
            return Err(LatentError::Range("unaligned native revelation"));
        }
        let released = |through| {
            grades.iter().try_fold(0u64, |last, g| {
                g.as_ref().filter(|(seq, _)| *seq < through).map(|(seq, _)| last.max(*seq))
            })
        };
        if issued.domain.claims.len() != grades.len()
            || before.excluded.len() != issued.domain.outcomes.len()
            || after.excluded.len() != issued.domain.outcomes.len()
            || before.release != released(receipt)
            || after.release != released(cut)
            || after.rows().any(|i| before.excluded[i])
        {
            return Err(LatentError::Range("inconsistent joint grade restriction"));
        }
        if after.rows().next().is_none() {
            return Err(LatentError::Range("settlement outside native support"));
        }
        if before.excluded == after.excluded {
            return Ok(None);
        }
        Ok(Some(Self {
            issued,
            through: Mag::from_u64(cut),
            before,
            after,
        }))
    }

    /// Exact probability of the new restriction under the issued law,
    /// divided by the probability of the restriction already revealed.
    pub fn increment(&self) -> Result<Q, LatentError> {
        let law = &self.issued.probabilities;
        let Q::Of {
            sign: exact::num::Sign::Pos,
            size,
        } = self.before.mass(law)?
        else {
            return Err(LatentError::Range(
                "zero probability for preceding evidence",
            ));
        };
        Ok(self.after.mass(law)?.over(exact::num::Sign::Pos, &size))
    }
}

fn log_mass(logs: &Tensor<2>, excluded: &[bool]) -> Tensor<2> {
    let mask = Tensor::<2, Bool>::from_data(
        TensorData::new(excluded.to_vec(), [1, excluded.len()]),
        &logs.device(),
    );
    let compatible = logs.clone().mask_fill(mask, f32::NEG_INFINITY);
    let peak = compatible.clone().max_dim(1);
    compatible
        .sub(peak.clone())
        .exp()
        .sum_dim(1)
        .log()
        .add(peak)
}

impl JointDomain {
    fn prepare(
        &self,
        model: &Latent,
        state: &LatentState,
        view: &View,
        evidence: &JointEvidence,
    ) -> Result<Vec<Prepared>, LatentError> {
        let linked = evidence.resolve(view)?;
        let mut seen = BTreeSet::new();
        if self.claims.is_empty()
            || self.outcomes.is_empty()
            || self.outcomes.iter().any(|r| r.len() != self.claims.len())
            || self.claims.iter().any(|c| {
                !seen.insert(view::scoped_key(c.id()))
                    || state
                        .subject(&crate::Subject::Agreement(c.clone()))
                        .is_none()
                    || view.payout_fix(c).is_some()
            })
        {
            return Err(LatentError::Range(
                "invalid, unknown or fixed native coordinate",
            ));
        }
        self.claims
            .iter()
            .enumerate()
            .map(|(i, claim)| {
                // Scale is a numerical feature, never an imputed economic payout.
                let scale = self
                    .outcomes
                    .iter()
                    .fold(Q::zero(), |s, row| s.max(&row[i].abs()));
                let whole = match scale {
                    Q::Zero => PosQ::one(),
                    Q::Of { size, .. } => size,
                };
                model.prepare_payout(
                    state,
                    view,
                    &Payout {
                        listing: claim.clone(),
                        whole,
                        branch: None,
                    },
                    &linked,
                )
            })
            .collect()
    }

    fn logits(
        &self,
        weights: &Weights,
        device: &Device,
        initial: &[f32],
        prepared: &[Prepared],
        graph: Option<&Recurrent>,
    ) -> Tensor<2> {
        let claims = Latent::logits(
            weights,
            device,
            initial,
            &prepared.iter().collect::<Vec<_>>(),
            graph,
        );
        let mut values = Vec::new();
        let mut columns = Vec::new();
        let mut owners = Vec::new();
        for (i, row) in self.outcomes.iter().enumerate() {
            for (j, payout) in row.iter().enumerate() {
                values.extend_from_slice(&rational(payout));
                columns.push(index_of(j));
                owners.push(i);
            }
        }
        weights
            .energies(claims, &values, &columns, &owners, self.outcomes.len())
            .reshape([1, self.outcomes.len()])
    }
}

impl Latent {
    pub fn joint(
        &self,
        state: &LatentState,
        view: &View,
        domain: JointDomain,
    ) -> Result<JointLaw, Refused> {
        self.conditioned(state, view, domain, None, JointEvidence::default())
    }

    /// Conditional joint read. The empirical table is a base measure, neural
    /// scores are log density corrections, and only the specified events are
    /// anchored to the public information cut.
    pub fn conditioned(
        &self,
        state: &LatentState,
        view: &View,
        domain: JointDomain,
        conditioning: Option<crate::projection::Conditioning>,
        evidence: JointEvidence,
    ) -> Result<JointLaw, Refused> {
        let cut = self.permitted_cut(state, view)?;
        // No random payout coordinates: exactly one empty assignment.
        // Execution and asset delivery are evaluated by the action law.
        if domain.claims.is_empty()
            && domain.outcomes.len() == 1
            && domain.outcomes[0].is_empty()
            && conditioning.is_none()
            && evidence.sources.is_empty()
            && evidence.determinations.is_empty()
        {
            return Ok(JointLaw {
                evidence,
                domain,
                probabilities: vec![Q::one()],
                cut,
                weights: *self.digest(),
                fitted_through: self.fitted_through().cloned(),
                term_records: Vec::new(),
                conditioning,
            });
        }
        let prepared = domain.prepare(self, state, view, &evidence)?;
        let logits = domain.logits(&self.weights, &self.device, &self.initial, &prepared, None);
        // One exact normalization of the exponentials: no row-order-dependent float sum.
        let density = normalized(&crate::read::likelihoods(logits)?)?;
        let probabilities = match &conditioning {
            Some(fit) => fit.condition(&density)?,
            None => density,
        };
        let term_records = domain
            .claims
            .iter()
            .filter_map(|c| view.listing(c))
            .flat_map(|l| l.records)
            .chain(
                evidence
                    .sources
                    .iter()
                    .map(|(_, seq, _)| Mag::from_u64(*seq)),
            )
            .chain(
                evidence
                    .determinations
                    .iter()
                    .map(|(_, seq)| Mag::from_u64(*seq)),
            )
            .collect();
        Ok(JointLaw {
            evidence,
            domain,
            probabilities,
            cut,
            weights: *self.digest(),
            fitted_through: self.fitted_through().cloned(),
            term_records,
            conditioning,
        })
    }

    /// Start one update for a physical receipt, however many outstanding
    /// forecasts, issue times and portfolios asked about it.
    pub fn begin_receipt(&self, through: Mag, count: usize) -> Result<ReceiptFit<'_>, LatentError> {
        if count == 0
            || self
                .fitted_through()
                .is_some_and(|t| t.compare(&through) != Cmp::Less)
        {
            return Err(LatentError::Range("duplicate or empty receipt update"));
        }
        let device = self.device.clone().autodiff();
        Ok(ReceiptFit {
            model: self,
            through,
            count,
            used: 0,
            previous: None,
            device: device.clone(),
            weights: Weights::of(&self.weights.host()?, &device),
            gradients: GradientsAccumulator::new(),
            mean_log_loss: 0.0,
        })
    }
}

/// An optimizer step owns all public queries of a receipt. Rebuild each
/// original cut under the same weights. Free its graph after backward so
/// the oldest forecast need not retain every younger computation.
pub struct ReceiptFit<'a> {
    model: &'a Latent,
    through: Mag,
    count: usize,
    used: usize,
    previous: Option<Mag>,
    device: Device,
    weights: Weights,
    gradients: GradientsAccumulator<Weights>,
    mean_log_loss: f32,
}

impl ReceiptFit<'_> {
    pub fn observe(
        &mut self,
        state: &LatentState,
        view: &View,
        lessons: &[JointLesson<'_>],
    ) -> Result<(), LatentError> {
        let cut = view.cut();
        if lessons.is_empty()
            || lessons.len() > self.count - self.used
            || self
                .previous
                .as_ref()
                .is_some_and(|p| p.compare(&cut) != Cmp::Less)
            || state.cut() != Some(&cut)
            || state.encoder != Some(self.model.encoder_digest)
            || cut.compare(&self.through) != Cmp::Less
        {
            return Err(LatentError::Range("joint training evidence"));
        }
        let weights = &self.weights;
        let device = &self.device;
        let graph = Recurrent::unroll(weights, device, state)?;
        let mut losses = Vec::new();
        for lesson in lessons {
            let domain = &lesson.issued.domain;
            if lesson.issued.cut != cut || lesson.through != self.through {
                return Err(LatentError::Range("wrong native training cut"));
            }
            let prepared = domain.prepare(self.model, state, view, &lesson.issued.evidence)?;
            let logits = domain.logits(
                weights,
                device,
                &self.model.initial,
                &prepared,
                Some(&graph),
            );
            let conditioned = lesson.before.excluded.iter().any(|off| *off);
            if let Some(profile) = &lesson.issued.conditioning {
                let density = normalized(&crate::read::likelihoods(logits.clone().detach())?)?;
                let adjusted = profile.condition(&density)?;
                let (mut log_mass, mut grad) =
                    profile.score_gradient(&adjusted, &lesson.after.excluded)?;
                if conditioned {
                    let (prior, tangent) =
                        profile.score_gradient(&adjusted, &lesson.before.excluded)?;
                    log_mass -= prior;
                    for (g, old) in grad.iter_mut().zip(tangent) {
                        *g -= old;
                    }
                }
                let tangent = Tensor::<2>::from_data(
                    TensorData::new(grad, [1, domain.outcomes.len()]).convert::<f32>(),
                    device,
                );
                let derivative = logits.clone().sub(logits.detach()).mul(tangent).sum_dim(1);
                losses.push(derivative.add_scalar(log_mass));
                continue;
            }
            let logs = log_softmax(logits, 1);
            let observed = log_mass(&logs, &lesson.after.excluded);
            losses.push(if conditioned {
                observed.sub(log_mass(&logs, &lesson.before.excluded))
            } else {
                observed
            });
        }
        let loss = Tensor::cat(losses, 0)
            .sum()
            .div_scalar(-float_of_usize(self.count));
        let mean = self.mean_log_loss + crate::model::read_back(loss.clone())?[0];
        if !mean.is_finite() {
            return Err(LatentError::Range("nonfinite receipt loss"));
        }
        let gradients = GradientsParams::from_grads(loss.backward(), weights);
        self.gradients.accumulate(weights, gradients);
        self.mean_log_loss = mean;
        self.used += lessons.len();
        self.previous = Some(cut);
        Ok(())
    }

    pub fn finish(mut self, rate: f64) -> Result<Fit, LatentError> {
        if self.used != self.count || !rate.is_finite() || rate <= 0.0 {
            return Err(LatentError::Range("invalid or incomplete receipt update"));
        }
        self.model.apply_gradients(
            self.weights,
            self.gradients.grads(),
            self.mean_log_loss,
            &self.through,
            rate,
            self.count,
        )
    }
}
