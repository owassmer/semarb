//! Binary inspection and shared optimizer. Production joint training and exact
//! marginalization over observed native grades are in joint.rs.

use crate::{training::Recurrent, LatentState};
use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::*;
use burn::tensor::activation::log_softmax;
use burn::tensor::{Bool, TensorData};
use exact::num::{Cmp, Mag, Q};
use exact::schema::FixBasis;
use view::View;

use crate::model::{read_back, Latent, LatentError, Weights};
use crate::number::float_of_usize;
use crate::read::{IssuedPayout, Paid};

pub struct PayoutLesson<'a> {
    pub issued: &'a IssuedPayout,
    pub amount: &'a Q,
    pub basis: Option<FixBasis>,
}

pub struct Fit {
    pub model: Latent,
    pub mean_log_loss: f32,
    pub lessons: usize,
}

impl Latent {
    /// One optimization step on issued forecasts' observed payout grades. The input retains the
    /// exact amount of each settlement. This read's partition supervises the grade and basis.
    /// The step weights remain fixed during this update, so the current state can use the read.
    pub fn fit_payouts(
        &self,
        cases: &[PayoutLesson<'_>],
        through: &Mag,
        rate: f64,
    ) -> Result<Fit, LatentError> {
        self.optimize(cases, through, rate, None)
    }

    /// Backpropagate through the public recurrent history under these weights, not
    /// through the issuer's obsolete hidden vectors or any post-issuance evidence.
    pub fn fit_joint(
        &self,
        state: &LatentState,
        view: &View,
        cases: &[PayoutLesson<'_>],
        through: &Mag,
        rate: f64,
    ) -> Result<Fit, LatentError> {
        if state.cut() != Some(&view.cut()) || state.encoder != Some(self.encoder_digest) {
            return Err(LatentError::Range("training replay state mismatch"));
        }
        self.optimize(cases, through, rate, Some((state, view)))
    }

    fn optimize(
        &self,
        cases: &[PayoutLesson<'_>],
        through: &Mag,
        rate: f64,
        replay: Option<(&LatentState, &View)>,
    ) -> Result<Fit, LatentError> {
        if cases.is_empty() || !rate.is_finite() || rate <= 0.0 {
            return Err(LatentError::Range("the training sample or step size"));
        }
        if self
            .fitted_through()
            .is_some_and(|prior| prior.compare(through) == Cmp::Greater)
        {
            return Err(LatentError::Range("training cut regression"));
        }
        let mut excluded = Vec::with_capacity(cases.len() * 2);
        let mut reconstructed = Vec::new();
        let mut prepared = Vec::with_capacity(cases.len());
        for lesson in cases {
            let read = &lesson.issued.reading;
            // Resolutions need not arrive in issuance order. Never recreate features using
            // the post-resolution state, nor reuse them with a different recurrent encoder.
            if read.evidence.cut.compare(through) != Cmp::Less
                || read.evidence.cut != lesson.issued.issued_cut
                || read.evidence.weights != lesson.issued.issuer_digest
                || read.question != lesson.issued.issued_question
                || (replay.is_none() && lesson.issued.encoder_digest != self.encoder_digest)
                || read.question.branch.is_some()
            {
                return Err(LatentError::Range(
                    "the training forecast's information cut or policy",
                ));
            }
            let paid = Paid::of(lesson.amount, &read.question.whole)
                .ok_or(LatentError::Range("the payout read's support"))?;
            if paid == Paid::Part {
                return Err(LatentError::Range("nonbinary lesson for binary inspection"));
            }
            excluded.extend([paid != Paid::Nothing, paid != Paid::Whole]);
            if let Some((state, view)) = replay {
                if read.evidence.cut != view.cut()
                    || view.payout_fix(&read.question.listing).is_some()
                    || state
                        .subject(&crate::Subject::Agreement(read.question.listing.clone()))
                        .is_none()
                {
                    return Err(LatentError::Range("training beyond forecast prefix"));
                }
                reconstructed.push(self.prepare_payout(state, view, &read.question, &[])?);
            } else {
                prepared.push(&lesson.issued.prepared);
            }
        }
        prepared.extend(reconstructed.iter());
        let device = self.device.clone().autodiff();
        let weights = Weights::of(&self.weights.host()?, &device);
        let graph = replay
            .map(|(state, _)| Recurrent::unroll(&weights, &device, state))
            .transpose()?;
        let logits =
            Self::binary_logits(&weights, &device, &self.initial, &prepared, graph.as_ref())
                .narrow(0, 0, cases.len());
        let mask =
            Tensor::<2, Bool>::from_data(TensorData::new(excluded, [cases.len(), 2]), &device);
        let compatible = log_softmax(logits, 1).mask_fill(mask, f32::NEG_INFINITY);
        let largest = compatible.clone().max_dim(1);
        let observed = compatible
            .sub(largest.clone())
            .exp()
            .sum_dim(1)
            .log()
            .add(largest);
        let loss = observed.sum().div_scalar(-float_of_usize(cases.len()));
        let fit = self.finish_fit(weights, loss, through, rate, cases.len())?;
        if replay.is_none() && fit.model.encoder_digest != self.encoder_digest {
            return Err(LatentError::Range("head update changed the state encoder"));
        }
        Ok(fit)
    }

    pub(crate) fn finish_fit(
        &self,
        weights: Weights,
        loss: Tensor<1>,
        through: &Mag,
        rate: f64,
        lessons: usize,
    ) -> Result<Fit, LatentError> {
        let mean_log_loss = read_back(loss.clone())?[0];
        if !mean_log_loss.is_finite() {
            return Err(LatentError::Range("the training loss"));
        }
        let gradients = GradientsParams::from_grads(loss.backward(), &weights);
        self.apply_gradients(weights, gradients, mean_log_loss, through, rate, lessons)
    }

    pub(crate) fn apply_gradients(
        &self,
        weights: Weights,
        gradients: GradientsParams,
        mean_log_loss: f32,
        through: &Mag,
        rate: f64,
        lessons: usize,
    ) -> Result<Fit, LatentError> {
        let mut adam = AdamConfig::new().init();
        let updated = adam.step(rate, weights, gradients).host()?;
        let model = Self::of(
            &updated,
            self.device.clone(),
            Some(through.clone()),
            self.archive_origin(),
        );
        if updated.values.iter().flatten().any(|v| !v.is_finite()) {
            return Err(LatentError::Range("nonfinite optimized weight"));
        }
        Ok(Fit {
            model,
            mean_log_loss,
            lessons,
        })
    }
}
