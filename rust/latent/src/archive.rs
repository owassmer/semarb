//! Historical initialization from actual declarations and later public
//! determinations. The inputs use the live encoder with the receipt clock
//! absent. Other archive rows never form an invented simultaneous universe.
use crate::encode::{self, Encoded, MEMBER, SETS, WIDTH};
use crate::model::{read_back, PayoutInput, Weights, S, U};
use crate::number::{float_of_usize, index_of, rational, NUMBER};
use crate::read::PAYOUT_ROW;
use crate::{Latent, LatentError, Subject};
use burn::optim::{AdamConfig, GradientsParams, ModuleOptimizer};
use burn::prelude::*;
use burn::tensor::activation::log_softmax;
use burn::tensor::TensorData;
use exact::num::Q;
use view::Event;

/// Available only for reads after the artifact was trained. The digest
/// commits to the archive inventory, reference distribution and schedule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Origin {
    pub training: [u8; 32],
    pub available_ns: u64,
}

impl Origin {
    pub(crate) fn validate(self) -> Result<Self, LatentError> {
        if self.available_ns == 0 || self.training == [0; 32] {
            return Err(LatentError::Weights("unbound archive origin"));
        }
        Ok(self)
    }
}

/// A sampled comparison is a question about two actual observed amounts
/// of the same dimension. Neither the alternative nor the sampling
/// distribution is asserted to be the contract's structural support.
pub struct Comparison {
    encoded: Encoded,
    question: [f32; PAYOUT_ROW],
    amounts: [[f32; NUMBER]; 2],
    correction: [f64; 2],
}

impl Comparison {
    pub fn observed(
        declaration: &Event,
        marks: [(&Q, u64); 2],
        total: u64,
        scale: &Q,
    ) -> Result<Self, LatentError> {
        let Event::ListingDeclared {
            listing,
            params,
            legs,
            ..
        } = declaration
        else {
            return Err(LatentError::Range("archive input is not a declaration"));
        };
        if !scale.is_positive()
            || marks[0].0 == marks[1].0
            || marks.iter().any(|(_, n)| *n == 0 || *n >= total)
            || marks[0].1 > total - marks[1].1
        {
            return Err(LatentError::Range("invalid archive contrast"));
        }
        let subject = Subject::Agreement(listing.clone());
        let encoded = encode::declaration(params, legs, &subject, None, None).map_err(|e| {
            LatentError::Encoding {
                kind: e.kind.index(),
            }
        })?;
        let question = crate::read::catalog_question(params.len(), scale)?;
        // If the rival j is drawn from r conditioned on j != i, the odds
        // for i against j are [p_i / r_i(1-r_i)] / [p_j / r_j(1-r_j)].
        // The common normalizer cancels. Only the loss uses this correction.
        let correction = marks.map(|(_, n)| {
            let log = |x: u64| {
                let low = u32::try_from(x & u64::from(u32::MAX)).expect("low limb");
                let high = u32::try_from(x >> 32).expect("high limb");
                libm::log(f64::from(high) * 4_294_967_296.0 + f64::from(low))
            };
            -log(n) - log(total - n)
        });
        Ok(Self {
            encoded,
            question,
            amounts: marks.map(|(value, _)| rational(value)),
            correction: [correction[0] - correction[1], 0.0],
        })
    }
}

fn log_scores(
    weights: &Weights,
    device: &Device,
    cases: &[Comparison],
) -> Result<Tensor<2>, LatentError> {
    let n = cases.len();
    if n == 0 {
        return Err(LatentError::Range("empty archive batch"));
    }
    let mut records = Vec::with_capacity(n * WIDTH);
    let mut questions = Vec::with_capacity(n * PAYOUT_ROW);
    let mut values = Vec::with_capacity(n * 2 * NUMBER);
    let mut columns = Vec::with_capacity(n * 2);
    let mut adjustments = Vec::with_capacity(n * 2);
    let mut sets = vec![(Vec::new(), Vec::new()); SETS];
    for (i, case) in cases.iter().enumerate() {
        records.extend_from_slice(&case.encoded.row);
        questions.extend_from_slice(&case.question);
        for member in &case.encoded.members {
            let (features, ids) = &mut sets[member.set.index()];
            features.extend_from_slice(&member.at);
            ids.push(i);
        }
        for amount in &case.amounts {
            values.extend_from_slice(amount);
            columns.push(index_of(i));
        }
        adjustments.extend_from_slice(&case.correction);
    }
    let matrix =
        |data, rows, cols| Tensor::<2>::from_data(TensorData::new(data, [rows, cols]), device);
    let members = sets
        .into_iter()
        .enumerate()
        .filter(|(_, (_, ids))| !ids.is_empty())
        .map(|(index, (features, ids))| (matrix(features, ids.len(), MEMBER), ids, index))
        .collect();
    let (x, terms) = weights.declarations(matrix(records, n, WIDTH), members);
    let listing = weights.cell(weights.initial_state(), x);
    let claims = weights.payout(PayoutInput {
        question: matrix(questions, n, PAYOUT_ROW),
        terms,
        listing,
        related: Tensor::zeros([n, S], device),
        universe: Tensor::zeros([n, NUMBER * U], device),
    });
    let owners = (0..columns.len()).collect::<Vec<_>>();
    let logits = weights
        .energies(claims, &values, &columns, &owners, owners.len())
        .reshape([n, 2]);
    let correction = Tensor::<2>::from_data(
        TensorData::new(adjustments, [n, 2]).convert::<f32>(),
        device,
    );
    Ok(log_softmax(logits.add(correction), 1).narrow(1, 0, 1))
}

/// Maintain the optimizer and its moments over the entire stream. Only
/// finalization publishes weights. No archive mark is a live calibration bet.
pub struct Trainer {
    device: Device,
    weights: Weights,
    optimizer: ModuleOptimizer,
    rate: f64,
    lessons: u64,
}

impl Trainer {
    pub fn start(seed: u64, rate: f64) -> Result<Self, LatentError> {
        if !rate.is_finite() || rate <= 0.0 {
            return Err(LatentError::Range("archive learning rate"));
        }
        let device = Device::flex().autodiff();
        let weights = Weights::of(&crate::model::HostWeights::seeded(seed), &device);
        Ok(Self {
            device,
            weights,
            rate,
            optimizer: AdamConfig::new().init(),
            lessons: 0,
        })
    }

    pub fn step(&mut self, cases: &[Comparison]) -> Result<f32, LatentError> {
        let scores = log_scores(&self.weights, &self.device, cases)?;
        let loss = scores.sum().div_scalar(-float_of_usize(cases.len()));
        let observed = read_back(loss.clone())?[0];
        if !observed.is_finite() {
            return Err(LatentError::Range("archive loss"));
        }
        let gradients = GradientsParams::from_grads(loss.backward(), &self.weights);
        self.weights = self
            .optimizer
            .step(self.rate, self.weights.clone(), gradients);
        self.lessons += u64::from_le_bytes(cases.len().to_le_bytes());
        Ok(observed)
    }

    pub fn finish(self, origin: Origin) -> Result<Latent, LatentError> {
        if self.lessons == 0 {
            return Err(LatentError::Range("archive has no comparisons"));
        }
        let host = self.weights.host()?;
        if host.values.iter().flatten().any(|v| !v.is_finite()) {
            return Err(LatentError::Weights("archive optimizer diverged"));
        }
        Ok(Latent::of(
            &host,
            Device::flex(),
            None,
            Some(origin.validate()?),
        ))
    }
}

impl Latent {
    /// Historical loss in nats per observed contrast, in caller order.
    pub fn archive_losses(&self, cases: &[Comparison]) -> Result<Vec<f32>, LatentError> {
        let losses = read_back(log_scores(&self.weights, &self.device, cases)?.neg())?;
        if losses.iter().any(|x| !x.is_finite()) {
            return Err(LatentError::Range("archive evaluation"));
        }
        Ok(losses)
    }
}
