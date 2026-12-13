//! Clause-local directed attachment scores from GLiNER2.5's published relation weights.
//! Attachment scores describe evidence for an edge over specific cited operands. They are not
//! independently multiplied span probabilities and do not select or certify the operator.

use std::fmt;
use std::ops::Range;
use std::path::Path;

use burn::prelude::*;
use burn::tensor::activation::{gelu, sigmoid};
use burn::tensor::{Int, TensorData};
use serde_json::Value;

use crate::encoder::{Encoder, EncoderError, Linear, Loader, HIDDEN};
use crate::processor::{self, Prepared, Processor, Word};
use crate::safetensors::Tensors;
use crate::source_text::{self, PassageText, SourceText};

// classified(wire_fact): published GLiNER2.5 directional attachment head width (2 * DeBERTa HIDDEN)
const DIRECTIONAL: usize = 2 * HIDDEN;

#[derive(Debug)]
pub enum Error {
    Config(String),
    Processor(processor::Error),
    Encoder(EncoderError),
    Passage(source_text::Fault),
    Operand { at: usize },
    Scores,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Config(e) => f.write_str(e),
            Self::Processor(e) => e.fmt(f),
            Self::Encoder(e) => e.fmt(f),
            Self::Passage(e) => e.fmt(f),
            Self::Operand { at } => write!(
                f,
                "attachment candidate {at} has an operand outside the cited text"
            ),
            Self::Scores => {
                f.write_str("the checkpoint did not return one finite logit per attachment")
            }
        }
    }
}

impl std::error::Error for Error {}

impl From<EncoderError> for Error {
    fn from(value: EncoderError) -> Self {
        Self::Encoder(value)
    }
}

/// Half-open ranges of words in one cited passage. The order is semantic: head then tail.
pub struct Pair {
    pub head: Range<usize>,
    pub tail: Range<usize>,
}

pub struct CitedPair<'a> {
    pub head: &'a PassageText,
    pub tail: &'a PassageText,
}

pub struct Attachment<'a> {
    pub relation: &'a str,
    pub head: PassageText,
    pub tail: PassageText,
    pub logit: f32,
}

/// The cited clause and the schema's directional roles, where the encoder reads them.
pub struct Input<'a> {
    text: &'a SourceText<'a>,
    clause: &'a PassageText,
    relation: &'a str,
    prepared: Prepared,
}

impl<'a> Input<'a> {
    pub fn prepare(
        processor: &Processor,
        text: &'a SourceText<'a>,
        clause: &'a PassageText,
        relation: &'a str,
    ) -> Result<Self, Error> {
        let original = text.text_at(clause).map_err(Error::Passage)?;
        let prepared = processor
            .relation(original, relation)
            .map_err(Error::Processor)?;
        Ok(Self {
            text,
            clause,
            relation,
            prepared,
        })
    }

    pub fn words(&self) -> &[Word] {
        &self.prepared.words
    }

    pub fn ids(&self) -> &[u32] {
        &self.prepared.ids
    }

    fn locate(&self, passage: &PassageText, at: usize) -> Result<Range<usize>, Error> {
        let target = self
            .text
            .relative_range(self.clause, passage)
            .map_err(Error::Passage)?;
        let words = self.words();
        let start = words.partition_point(|word| word.bytes.start < target.start);
        let final_word = words.partition_point(|word| word.bytes.end < target.end);
        if target.is_empty()
            || final_word < start
            || words.get(start).map(|word| word.bytes.start) != Some(target.start)
            || words.get(final_word).map(|word| word.bytes.end) != Some(target.end)
        {
            return Err(Error::Operand { at });
        }
        Ok(start..final_word + 1)
    }

    fn cite(&self, words: &Range<usize>, at: usize) -> Result<PassageText, Error> {
        let fault = || Error::Operand { at };
        if words.start >= words.end {
            return Err(fault());
        }
        let selected = self.words().get(words.clone()).ok_or_else(fault)?;
        let first = &selected.first().ok_or_else(fault)?.bytes;
        let last = &selected.last().ok_or_else(fault)?.bytes;
        if first.is_empty() || last.is_empty() {
            // The processor may append terminal punctuation. It has no source bytes of its own.
            return Err(fault());
        }
        self.text
            .subpassage(self.clause, first.start..last.end)
            .map_err(Error::Passage)
    }
}

pub struct Head {
    device: Device,
    endpoints: Linear,
    endpoint_out: Linear,
    head_content: Linear,
    tail_content: Linear,
    relation_gate: Linear,
    content_out: Linear,
}

impl Head {
    pub fn load(checkpoint: &Path, device: Device) -> Result<Self, Error> {
        let config = std::fs::read(checkpoint.join("config.json"))
            .map_err(|e| Error::Config(e.to_string()))?;
        let config: Value =
            serde_json::from_slice(&config).map_err(|e| Error::Config(e.to_string()))?;
        for setting in [
            "enable_relations",
            "directional_relation_states",
            "relation_biaffine_content",
        ] {
            if config["boundary_head"][setting] != true {
                return Err(Error::Config(format!(
                    "the relation checkpoint requires {setting}"
                )));
            }
        }
        let file =
            Tensors::open(&checkpoint.join("model.safetensors")).map_err(EncoderError::from)?;
        let loader = Loader {
            file: &file,
            device: &device,
        };
        let linear =
            |name, inner, out| loader.linear(&format!("relation_scorer.{name}"), inner, out);
        Ok(Self {
            endpoints: linear("mlp.0", 4 * HIDDEN + DIRECTIONAL + 2, HIDDEN)?,
            endpoint_out: linear("mlp.3", HIDDEN, 1)?,
            head_content: linear("head_content_projection", HIDDEN, HIDDEN)?,
            tail_content: linear("tail_content_projection", HIDDEN, HIDDEN)?,
            relation_gate: linear("relation_content_gate", DIRECTIONAL, HIDDEN)?,
            content_out: linear("content_linear", 2 * HIDDEN + DIRECTIONAL, 1)?,
            device,
        })
    }

    fn index(&self, positions: impl Iterator<Item = usize>) -> Tensor<1, Int> {
        let data: Vec<i64> = positions
            .map(|at| i64::try_from(at).expect("token coordinate fits i64"))
            .collect();
        let n = data.len();
        Tensor::from_data(TensorData::new(data, [n]), &self.device)
    }

    fn feature(&self, values: Vec<f32>) -> Tensor<2> {
        let n = values.len();
        Tensor::from_data(TensorData::new(values, [n, 1]), &self.device)
    }

    /// Score attachments whose operands came from the span reader. Their common identity is
    /// the source address, so token offsets in a different prompt cannot silently rebind them.
    pub fn read_cited<'a>(
        &self,
        encoder: &Encoder,
        input: &Input<'a>,
        pairs: &[CitedPair<'_>],
    ) -> Result<Vec<Attachment<'a>>, Error> {
        let pairs = pairs
            .iter()
            .enumerate()
            .map(|(at, pair)| {
                Ok(Pair {
                    head: input.locate(pair.head, at)?,
                    tail: input.locate(pair.tail, at)?,
                })
            })
            .collect::<Result<Vec<_>, Error>>()?;
        self.read(encoder, input, &pairs)
    }

    /// Score every declared attachment. There is no proposal cap, no entity-logit cutoff, and
    /// no product of entity scores. The caller supplies the candidate pairs the operator admits.
    pub fn read<'a>(
        &self,
        encoder: &Encoder,
        input: &Input<'a>,
        pairs: &[Pair],
    ) -> Result<Vec<Attachment<'a>>, Error> {
        let addresses = pairs
            .iter()
            .enumerate()
            .map(|(at, pair)| Ok((input.cite(&pair.head, at)?, input.cite(&pair.tail, at)?)))
            .collect::<Result<Vec<_>, Error>>()?;
        if addresses.is_empty() {
            return Ok(Vec::new());
        }
        let hidden = encoder.states(input.ids())?;
        let words = hidden
            .clone()
            .select(0, self.index(input.words().iter().map(|word| word.token)));
        let role = hidden
            .select(
                0,
                self.index(input.prepared.labels.iter().map(|label| label.token)),
            )
            .reshape([1, DIRECTIONAL]);
        let scores = self.score(words, role, pairs)?;
        Ok(addresses
            .into_iter()
            .zip(scores)
            .map(|((head, tail), logit)| Attachment {
                relation: input.relation,
                head,
                tail,
                logit,
            })
            .collect())
    }

    fn score(&self, words: Tensor<2>, role: Tensor<2>, pairs: &[Pair]) -> Result<Vec<f32>, Error> {
        let [n, _] = words.dims();
        let span_index = |operand: fn(&Pair) -> &Range<usize>| {
            (
                self.index(pairs.iter().map(|pair| operand(pair).start)),
                self.index(pairs.iter().map(|pair| operand(pair).end)),
            )
        };
        let (hs, he) = span_index(|pair| &pair.head);
        let (ts, te) = span_index(|pair| &pair.tail);
        let rel = role.repeat_dim(0, pairs.len());
        let order = self.feature(
            pairs
                .iter()
                .map(|pair| {
                    use std::cmp::Ordering as O;
                    match pair.tail.start.cmp(&pair.head.start) {
                        O::Less => -1.0,
                        O::Equal => 0.0,
                        O::Greater => 1.0,
                    }
                })
                .collect(),
        );
        let distance = self.feature(
            pairs
                .iter()
                .map(|pair| scalar(pair.tail.start.abs_diff(pair.head.start)) / scalar(n))
                .collect(),
        );
        let features = Tensor::cat(
            vec![
                words.clone().select(0, hs.clone()),
                words.clone().select(0, he.clone().sub_scalar(1)),
                words.clone().select(0, ts.clone()),
                words.clone().select(0, te.clone().sub_scalar(1)),
                rel.clone(),
                order,
                distance,
            ],
            1,
        );
        let endpoints = self
            .endpoint_out
            .forward2(gelu(self.endpoints.forward2(features)));
        let prefix = Tensor::cat(
            vec![Tensor::zeros([1, HIDDEN], &self.device), words.cumsum(0)],
            0,
        );
        let pool = |start, end, operand: fn(&Pair) -> &Range<usize>| {
            let sizes = self.feature(
                pairs
                    .iter()
                    .map(|pair| scalar(operand(pair).len()))
                    .collect(),
            );
            prefix
                .clone()
                .select(0, end)
                .sub(prefix.clone().select(0, start))
                .div(sizes)
        };
        let h = self.head_content.forward2(pool(hs, he, |pair| &pair.head));
        let t = self.tail_content.forward2(pool(ts, te, |pair| &pair.tail));
        // This product is a trained feature interaction, not a product of probabilities.
        let biaffine = h
            .clone()
            .mul(sigmoid(self.relation_gate.forward2(rel.clone())))
            .mul(t.clone())
            .sum_dim(1)
            .div_scalar(scalar(HIDDEN).sqrt());
        let linear = self.content_out.forward2(Tensor::cat(vec![h, t, rel], 1));
        let result = endpoints
            .add(biaffine)
            .add(linear)
            .try_into_vec_as::<f32>()
            .map_err(|e| Error::Encoder(EncoderError::ReadBack(format!("{e:?}"))))?;
        if result.len() != pairs.len() || result.iter().any(|x| !x.is_finite()) {
            return Err(Error::Scores);
        }
        Ok(result)
    }
}

fn scalar(value: usize) -> f32 {
    f32::from(u16::try_from(value).expect("a checkpoint word coordinate fits u16"))
}
