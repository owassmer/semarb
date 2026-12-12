//! A law over supplied native joint outcomes. Claim columns are named and shared;
//! neither column order nor row order carries economic information. The issuer
//! does not infer that the supplied domain exhausts the world: that is the compiler's job.
use crate::model::Weights;
use crate::number::{float_of_usize, index_of, rational};
use crate::read::{normalized, Prepared};
use crate::training::Recurrent;
use crate::{Fit, Latent, LatentError, LatentState, Payout, Refused};
use burn::prelude::*;
use burn::tensor::activation::log_softmax;
use burn::tensor::{Bool, TensorData};
use exact::name::Agreement;
use exact::num::{Cmp, Mag, PosQ, Q};
use view::View;

#[derive(Clone, PartialEq, Eq)]
pub struct JointDomain {
    pub claims: Vec<Agreement>,
    pub outcomes: Vec<Vec<Q>>,
}

pub struct JointLaw {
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

pub struct JointLesson<'a> {
    pub issued: &'a JointLaw,
    pub realized: &'a [Q],
}

impl JointDomain {
    fn prepare(
        &self,
        model: &Latent,
        state: &LatentState,
        view: &View,
    ) -> Result<Vec<Prepared>, LatentError> {
        let mut seen = std::collections::BTreeSet::new();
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
        self.conditioned(state, view, domain, None)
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
    ) -> Result<JointLaw, Refused> {
        let cut = self.permitted_cut(state, view)?;
        let prepared = domain.prepare(self, state, view)?;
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
            .collect();
        Ok(JointLaw {
            domain,
            probabilities,
            cut,
            weights: *self.digest(),
            fitted_through: self.fitted_through().cloned(),
            term_records,
            conditioning,
        })
    }

    pub fn fit_native(
        &self,
        state: &LatentState,
        view: &View,
        lessons: &[JointLesson<'_>],
        through: &Mag,
        rate: f64,
    ) -> Result<Fit, LatentError> {
        if lessons.is_empty()
            || !rate.is_finite()
            || rate <= 0.0
            || self
                .fitted_through()
                .is_some_and(|t| t.compare(through) == Cmp::Greater)
            || state.cut() != Some(&view.cut())
            || state.encoder != Some(self.encoder_digest)
            || view.cut().compare(through) != Cmp::Less
        {
            return Err(LatentError::Range("joint training evidence"));
        }
        let device = self.device.clone().autodiff();
        let weights = Weights::of(&self.weights.host()?, &device);
        let graph = Recurrent::unroll(&weights, &device, state)?;
        let mut losses = Vec::new();
        for lesson in lessons {
            let domain = &lesson.issued.domain;
            let excluded: Vec<_> = domain
                .outcomes
                .iter()
                .map(|row| row.as_slice() != lesson.realized)
                .collect();
            if lesson.issued.cut != view.cut() || excluded.iter().all(|x| *x) {
                return Err(LatentError::Range(
                    "wrong cut or settlement outside native support",
                ));
            }
            let prepared = domain.prepare(self, state, view)?;
            let logits = domain.logits(&weights, &device, &self.initial, &prepared, Some(&graph));
            if let Some(profile) = &lesson.issued.conditioning {
                let density = normalized(&crate::read::likelihoods(logits.clone().detach())?)?;
                let adjusted = profile.condition(&density)?;
                let (log_mass, grad) = profile.score_gradient(&adjusted, &excluded)?;
                let tangent = Tensor::<2>::from_data(
                    TensorData::new(grad, [1, domain.outcomes.len()]).convert::<f32>(),
                    &device,
                );
                let derivative = logits.clone().sub(logits.detach()).mul(tangent).sum_dim(1);
                losses.push(derivative.add_scalar(log_mass));
                continue;
            }
            let mask = Tensor::<2, Bool>::from_data(
                TensorData::new(excluded, [1, domain.outcomes.len()]),
                &device,
            );
            let compatible = log_softmax(logits, 1).mask_fill(mask, f32::NEG_INFINITY);
            let peak = compatible.clone().max_dim(1);
            losses.push(
                compatible
                    .sub(peak.clone())
                    .exp()
                    .sum_dim(1)
                    .log()
                    .add(peak),
            );
        }
        let loss = Tensor::cat(losses, 0)
            .sum()
            .div_scalar(-float_of_usize(lessons.len()));
        self.finish_fit(weights, loss, through, rate, lessons.len())
    }
}
