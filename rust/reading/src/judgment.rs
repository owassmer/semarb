//! Checkpoint-native zero-decode judgments. One forward pass over a named choice supplies
//! one logit per alternative. Alternative construction and empirical calibration are separate
//! mechanisms: logits here are neither calibrated mass nor constitutive constraints.

use std::path::Path;
use std::{fmt, str};

use burn::prelude::*;
use burn::tensor::activation::relu;
use burn::tensor::{Int, TensorData};
use exact::schema::Passage;
use exact::text::Text;

use crate::clause::{self, CashClause, CitedForm};
use crate::corpus::{Closure, DocumentError};
use crate::encoder::{Encoder, EncoderError, Linear, Loader, HIDDEN};
use crate::processor::{self, Prepared, Processor};
use crate::safetensors::Tensors;

#[derive(Debug)]
pub enum Error {
    Encoder(EncoderError),
    Processor(processor::Error),
    Passage(DocumentError),
    Text(str::Utf8Error),
    Uncited,
    Scores,
    Clause(clause::Fault),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Encoder(e) => e.fmt(f),
            Self::Processor(e) => e.fmt(f),
            Self::Passage(e) => e.fmt(f),
            Self::Text(e) => e.fmt(f),
            Self::Uncited => f.write_str("the judgment has no non-empty cited text"),
            Self::Scores => {
                f.write_str("the checkpoint did not return one finite score per option")
            }
            Self::Clause(clause::Fault::Uncited) => f.write_str("a clause alternative is uncited"),
            Self::Clause(clause::Fault::Passage(e)) => e.fmt(f),
        }
    }
}

impl std::error::Error for Error {}

pub struct Head {
    device: Device,
    hidden: Linear,
    output: Linear,
}

/// The compiler supplies the alternative itself, not just a label to reconstruct it from.
/// `prompt` is the complete, positive description of the alternative.
pub struct OptionOf<T> {
    pub prompt: String,
    pub content: T,
}

pub struct Scored<T> {
    pub alternative: OptionOf<T>,
    pub logit: f32,
}

/// One resolved operator structure. Its label is presentation, not its identity or its payout.
pub struct FormDraft {
    pub name: Text,
    pub yes: CashClause,
    pub no: CashClause,
}

impl Head {
    pub fn load(checkpoint: &Path, device: Device) -> Result<Self, Error> {
        let file = Tensors::open(&checkpoint.join("model.safetensors"))
            .map_err(|e| Error::Encoder(e.into()))?;
        let loader = Loader {
            file: &file,
            device: &device,
        };
        let hidden = loader
            .linear("classifier.0", HIDDEN, 2 * HIDDEN)
            .map_err(Error::Encoder)?;
        let output = loader
            .linear("classifier.3", 2 * HIDDEN, 1)
            .map_err(Error::Encoder)?;
        Ok(Self {
            device,
            hidden,
            output,
        })
    }

    /// Prepare the question at exactly the passages supplied by the compiler. Passages are
    /// in semantic order (for example, clause followed by its referenced definition); only
    /// the presentation order of the alternatives is immaterial.
    pub fn prepare<'a>(
        processor: &Processor,
        scope: &Closure<'_>,
        passages: &[Passage],
        question: &str,
        alternatives: impl IntoIterator<Item = &'a str>,
    ) -> Result<Prepared, Error> {
        if passages.is_empty() {
            return Err(Error::Uncited);
        }
        let mut text = String::new();
        for (at, passage) in passages.iter().enumerate() {
            let part = str::from_utf8(scope.bytes_at(passage).map_err(Error::Passage)?)
                .map_err(Error::Text)?;
            if part.trim().is_empty() {
                return Err(Error::Uncited);
            }
            if at > 0 {
                text.push('\n');
            }
            text.push_str(part);
        }
        processor
            .classification(&text, question, alternatives)
            .map_err(Error::Processor)
    }

    /// Return every named alternative with its raw checkpoint logit. The two-stage computation
    /// is encoder states at the label markers, then the published ReLU classifier on those states.
    pub fn read<T>(
        &self,
        encoder: &Encoder,
        processor: &Processor,
        scope: &Closure<'_>,
        passages: &[Passage],
        question: &str,
        mut alternatives: Vec<OptionOf<T>>,
    ) -> Result<Vec<Scored<T>>, Error> {
        alternatives.sort_unstable_by(|a, b| a.prompt.cmp(&b.prompt));
        let input = Self::prepare(
            processor,
            scope,
            passages,
            question,
            alternatives.iter().map(|a| a.prompt.as_str()),
        )?;
        let logits = self.logits(encoder, &input)?;
        Ok(alternatives
            .into_iter()
            .zip(logits)
            .map(|(alternative, logit)| Scored { alternative, logit })
            .collect())
    }

    /// Lower every cited interpretation in the same corpus cut before evaluating any payoff.
    /// A bad citation fails the whole read; removing it would change the question being scored.
    pub fn read_forms(
        &self,
        encoder: &Encoder,
        processor: &Processor,
        scope: &Closure<'_>,
        passages: &[Passage],
        question: &str,
        alternatives: Vec<OptionOf<FormDraft>>,
    ) -> Result<Vec<Scored<CitedForm>>, Error> {
        let forms = alternatives
            .into_iter()
            .map(|OptionOf { prompt, content }| {
                let form = CitedForm::lower(scope, content.name, content.yes, content.no)
                    .map_err(Error::Clause)?;
                Ok(OptionOf {
                    prompt,
                    content: form,
                })
            })
            .collect::<Result<_, _>>()?;
        self.read(encoder, processor, scope, passages, question, forms)
    }

    fn logits(&self, encoder: &Encoder, input: &Prepared) -> Result<Vec<f32>, Error> {
        if input.labels.len() < 2
            || input
                .labels
                .iter()
                .any(|label| label.token >= input.ids.len())
        {
            return Err(Error::Scores);
        }
        let indices: Vec<_> = input
            .labels
            .iter()
            .map(|label| i64::try_from(label.token).map_err(|_| Error::Scores))
            .collect::<Result<_, _>>()?;
        let count = indices.len();
        let indices: Tensor<1, Int> =
            Tensor::from_data(TensorData::new(indices, [count]), &self.device);
        let contextual = encoder
            .states(&input.ids)
            .map_err(Error::Encoder)?
            .select(0, indices);
        let logits = self
            .output
            .forward2(relu(self.hidden.forward2(contextual)))
            .try_into_vec_as::<f32>()
            .map_err(|e| Error::Encoder(EncoderError::ReadBack(format!("{e:?}"))))?;
        if logits.len() != count || logits.iter().any(|score| !score.is_finite()) {
            return Err(Error::Scores);
        }
        Ok(logits)
    }
}
