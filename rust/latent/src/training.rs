//! Full recurrent differentiation on the slow replay cursor. The live state never
//! holds an autodiff graph. The graph is rooted at the original information cut,
//! rebuilt with the current encoder, and consumed by one joint optimizer step.
use crate::model::{on_grid, Latent, LatentError, Weights, U};
use crate::number::{float_of, NUMBER};
use crate::state::LatentState;
use crate::subject::Subject;
use burn::prelude::*;
use burn::tensor::TensorData;
use std::collections::BTreeMap;

pub(crate) struct Recurrent {
    filters: BTreeMap<Vec<u8>, Tensor<2>>,
    universe: Tensor<2>,
}

impl Recurrent {
    pub(crate) fn unroll(
        weights: &Weights,
        device: &Device,
        state: &LatentState,
    ) -> Result<Self, LatentError> {
        let trace = state
            .training
            .as_ref()
            .ok_or(LatentError::Range("training requires a replay cursor"))?;
        if trace.len() != state.world_len() || trace.is_empty() {
            return Err(LatentError::Range("incomplete public replay"));
        }
        let mut active: Vec<_> = trace
            .iter()
            .map(|(key, rows)| (key, rows.iter(), weights.initial_state()))
            .collect();
        let mut filters = BTreeMap::new();
        while !active.is_empty() {
            let mut inputs = Vec::with_capacity(active.len());
            let mut previous = Vec::with_capacity(active.len());
            for (_, steps, h) in &mut active {
                inputs.push(
                    steps
                        .next()
                        .ok_or(LatentError::Range("empty recurrent trace"))?,
                );
                previous.push(h.clone());
            }
            if previous.len() == 1 {
                previous.push(weights.initial_state());
            }
            let x = Latent::encode_batch(weights, device, &inputs);
            let next = weights.cell(Tensor::cat(previous, 0), x);
            let mut keep = Vec::new();
            for (i, (key, steps, _)) in active.into_iter().enumerate() {
                let h = next.clone().narrow(0, i, 1);
                if steps.len() == 0 {
                    filters.insert(key.clone(), h);
                } else {
                    keep.push((key, steps, h));
                }
            }
            active = keep;
        }
        // The exact live integer sum supplies the forward value. The local derivative
        // for log2(|mean|)/32 is taken before grid rounding; zero/sign are discrete.
        // At exactly zero use the zero subgradient, never divide by epsilon.
        let stacked = Tensor::cat(filters.values().cloned().collect(), 0);
        let totals = on_grid(weights.contribution(stacked)).sum_dim(0);
        let delta = totals.clone().sub(totals.detach());
        let mut slope = Vec::with_capacity(U);
        for &units in state.universe() {
            let derivative = if units == 0 {
                0.0
            } else {
                let d = crate::model::GRID
                    / (32.0 * std::f32::consts::LN_2 * float_of(units.unsigned_abs()));
                if units < 0 {
                    -d
                } else {
                    d
                }
            };
            slope.push(derivative);
        }
        let log = delta.mul(Tensor::from_data(TensorData::new(slope, [1, U]), device));
        let zero = Tensor::<2>::zeros([1, U], device);
        let universe =
            Tensor::stack::<3>(vec![zero.clone(), zero, log], 2).reshape([1, NUMBER * U]);
        Ok(Self { filters, universe })
    }

    pub(crate) fn filter(&self, subject: &Subject) -> Tensor<2> {
        self.filters[&subject.key()].clone()
    }

    pub(crate) fn universe(&self) -> Tensor<2> {
        self.universe.clone()
    }
}
