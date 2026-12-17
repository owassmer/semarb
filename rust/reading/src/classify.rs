//! Zero-decode canonical-partition classification using GLiNER2.5's published `classifier` head
//! (`Linear(HIDDEN -> 2*HIDDEN) -> ReLU -> Linear(2*HIDDEN -> 1)` over the `[L]` choice tokens).
//!
//! Scores every disjoint, exhaustive, positively stated option in a single forward pass with zero
//! autoregressive text generation (`docs/SYSTEM_ONE.md` §3.3). Logits are kept raw so downstream
//! calibration and empirical trial verification decide authority.

use std::fmt;
use std::path::Path;

use burn::prelude::*;
use burn::tensor::activation::relu;
use burn::tensor::{Int, TensorData};

use crate::encoder::{Encoder, EncoderError, Linear, Loader, HIDDEN};
use crate::processor::{self, Prepared, Processor};
use crate::safetensors::Tensors;

// classified(wire_fact): GLiNER2.5 classifier MLP hidden width (2 * DeBERTa HIDDEN)
const CLASSIFIER_HIDDEN: usize = 2 * HIDDEN;
// classified(wire_fact): forward and reversed option presentations averaged for order symmetry
const SYMMETRY_DIRECTIONS: f32 = 2.0;

#[derive(Debug)]
pub enum Error {
    Processor(processor::Error),
    Encoder(EncoderError),
    Scores,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Processor(e) => e.fmt(f),
            Self::Encoder(e) => e.fmt(f),
            Self::Scores => f.write_str("the classifier head returned non-finite or mismatched logits"),
        }
    }
}

impl std::error::Error for Error {}

impl From<EncoderError> for Error {
    fn from(value: EncoderError) -> Self {
        Self::Encoder(value)
    }
}

impl From<processor::Error> for Error {
    fn from(value: processor::Error) -> Self {
        Self::Processor(value)
    }
}

pub struct Head {
    device: Device,
    hidden: Linear,
    output: Linear,
}

impl Head {
    pub fn load(checkpoint: &Path, device: Device) -> Result<Self, Error> {
        let file = Tensors::open(&checkpoint.join("model.safetensors")).map_err(EncoderError::from)?;
        let loader = Loader {
            file: &file,
            device: &device,
        };
        Ok(Self {
            hidden: loader.linear("classifier.0", HIDDEN, CLASSIFIER_HIDDEN)?,
            output: loader.linear("classifier.3", CLASSIFIER_HIDDEN, 1)?,
            device,
        })
    }

    /// Score every `[L]` option in `prepared`, returning one raw logit per option in prompt order.
    pub fn score(&self, encoder: &Encoder, prepared: &Prepared) -> Result<Vec<f32>, Error> {
        if prepared.labels.is_empty() {
            return Ok(Vec::new());
        }
        let states = encoder.states(&prepared.ids)?;
        let positions: Vec<i64> = prepared
            .labels
            .iter()
            .map(|l| i64::try_from(l.token).expect("label token index fits i64"))
            .collect();
        let n = positions.len();
        let idx = Tensor::<1, Int>::from_data(TensorData::new(positions, [n]), &self.device);
        let choice_states = states.select(0, idx);
        let logits = self
            .output
            .forward2(relu(self.hidden.forward2(choice_states)));
        let values = logits
            .try_into_vec_as::<f32>()
            .map_err(|e| Error::Encoder(EncoderError::ReadBack(format!("{e:?}"))))?;
        if values.len() != n || values.iter().any(|v| !v.is_finite()) {
            return Err(Error::Scores);
        }
        Ok(values)
    }

    /// Prepare and score one canonical partition over `text` in a single forward pass.
    pub fn classify(
        &self,
        processor: &Processor,
        encoder: &Encoder,
        text: &str,
        task: &str,
        prompt: Option<&str>,
        options: &[(&str, Option<&str>)],
    ) -> Result<Vec<(String, f32)>, Error> {
        let prepared = processor.classification(text, task, prompt, options)?;
        let logits = self.score(encoder, &prepared)?;
        Ok(prepared
            .labels
            .into_iter()
            .zip(logits)
            .map(|(l, v)| (l.name, v))
            .collect())
    }

    /// Score one canonical partition across forward and reversed option presentations and average
    /// them so raw logits are invariant to option ordering (`docs/SYSTEM_ONE.md` §3.3).
    pub fn classify_symmetrized(
        &self,
        processor: &Processor,
        encoder: &Encoder,
        text: &str,
        task: &str,
        prompt: Option<&str>,
        options: &[(&str, Option<&str>)],
    ) -> Result<Vec<(String, f32)>, Error> {
        let forward = self.classify(processor, encoder, text, task, prompt, options)?;
        if forward.len() <= 1 {
            return Ok(forward);
        }
        let reversed: Vec<(&str, Option<&str>)> = options.iter().copied().rev().collect();
        let backward = self.classify(processor, encoder, text, task, prompt, &reversed)?;
        let n = forward.len();
        let mut out = Vec::with_capacity(n);
        for (i, (name, fwd)) in forward.into_iter().enumerate() {
            let bwd = backward[n - 1 - i].1;
            let avg = (fwd + bwd) / SYMMETRY_DIRECTIONS;
            if !avg.is_finite() {
                return Err(Error::Scores);
            }
            out.push((name, avg));
        }
        Ok(out)
    }
}
