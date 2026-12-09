//! Fit the same payout read that issued the forecasts, using only the input it held before the
//! authority fixed the amount. The observed grade determines a likelihood event. Where the
//! authority leaves the basis open, that event is the union over all compatible bases.

use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::*;
use burn::tensor::activation::log_softmax;
use burn::tensor::{Bool, TensorData};
use exact::history::FixBasis;
use exact::num::{Cmp, Mag, Q};

use crate::model::{read_back, Latent, LatentError, Weights};
use crate::number::float_of_usize;
use crate::read::{basis_index, IssuedPayout, Paid, CASES, PAIDS};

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
        if cases.is_empty() || !rate.is_finite() || rate <= 0.0 {
            return Err(LatentError::Range("the training sample or step size"));
        }
        let mut excluded = Vec::with_capacity(cases.len() * CASES);
        let mut prepared = Vec::with_capacity(cases.len());
        for lesson in cases {
            let read = &lesson.issued.reading;
            if read.evidence.cut.compare(through) != Cmp::Less
                || read.evidence.weights != *self.digest()
                || read.question.branch.is_some()
            {
                return Err(LatentError::Range(
                    "the training forecast's information cut or policy",
                ));
            }
            let paid = Paid::of(lesson.amount, &read.question.whole)
                .ok_or(LatentError::Range("the payout read's support"))?;
            let basis = lesson.basis.map(basis_index);
            excluded
                .extend((0..CASES).map(|at| {
                    at % PAIDS != paid.index() || basis.is_some_and(|b| at / PAIDS != b)
                }));
            prepared.push(&lesson.issued.prepared);
        }
        let device = self.device.clone().autodiff();
        let weights = Weights::of(&self.weights.host()?, &device);
        let logits = Self::payout_logits(&weights, &device, &self.initial, &prepared).narrow(
            0,
            0,
            cases.len(),
        );
        let mask =
            Tensor::<2, Bool>::from_data(TensorData::new(excluded, [cases.len(), CASES]), &device);
        let compatible = log_softmax(logits, 1).mask_fill(mask, f32::NEG_INFINITY);
        let largest = compatible.clone().max_dim(1);
        let observed = compatible
            .sub(largest.clone())
            .exp()
            .sum_dim(1)
            .log()
            .add(largest);
        let loss = observed.sum().div_scalar(-float_of_usize(cases.len()));
        let mean_log_loss = read_back(loss.clone())?[0];
        if !mean_log_loss.is_finite() {
            return Err(LatentError::Range("the training loss"));
        }
        let gradients = GradientsParams::from_grads(loss.backward(), &weights);
        let mut adam = AdamConfig::new().init();
        let updated = adam.step(rate, weights, gradients).host()?;
        Ok(Fit {
            model: Self::of(&updated, self.device.clone(), Some(through.clone())),
            mean_log_loss,
            lessons: cases.len(),
        })
    }
}
