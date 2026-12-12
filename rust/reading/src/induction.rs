//! Native, source-grounded clause induction. The training set supplies graphs, not a grammar of
//! English phrases. Inference consumes only an addressed text layer. One DeBERTa pass and two
//! affine maps score all span endpoints and all directed attachments in parallel. Every score is
//! retained, including alternatives to the diagnostic graph. A label score is not a cash law.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::Path;

use burn::prelude::*;
use burn::tensor::{Int, TensorData};
use sha2::{Digest, Sha256};

use crate::encoder::{Encoder, Linear, Loader, HIDDEN};
use crate::processor::{Labels, Prepared, Processor};
use crate::safetensors::{file_digest, hex, Tensors};
use crate::source_text::{PassageText, SourceText};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    Span(String),
    Arc(String),
    End(String),
}

impl Role {
    fn parse(role: &str) -> Result<Self, String> {
        match role.split_once(':') {
            Some(("span", name)) if !name.trim().is_empty() => Ok(Self::Span(name.to_owned())),
            Some(("arc", name)) if !name.trim().is_empty() => Ok(Self::Arc(name.to_owned())),
            Some(("end", name)) if !name.trim().is_empty() => Ok(Self::End(name.to_owned())),
            _ => Err(format!("invalid dependency channel {role:?}")),
        }
    }
}

/// Parent operator, argument port, child kind, neighboring kind, intervening text.
pub(crate) type Adjacency = (String, String, String, String, String);

/// Packed graph: (span type, first word, last word inclusive) or (attachment role, parent
/// anchor, argument anchor). Anchors are the first word of the operand, not a generated name.
pub struct Chart<'a> {
    source: &'a SourceText<'a>,
    clause: &'a PassageText,
    roles: &'a [Role],
    pub(crate) adjacencies: &'a [Adjacency],
    input: Prepared,
    logits: Vec<f32>,
}

pub struct Factor<'a> {
    pub role: &'a Role,
    pub first: usize,
    pub second: usize,
    pub logit: f32,
}

impl Chart<'_> {
    pub fn ids(&self) -> &[u32] {
        &self.input.ids
    }
    pub fn logits(&self) -> &[f32] {
        &self.logits
    }
    pub fn roles(&self) -> &[Role] {
        self.roles
    }
    pub fn word_count(&self) -> usize {
        self.input.words.len()
    }
    pub(crate) fn words(&self) -> &[crate::processor::Word] {
        &self.input.words
    }

    pub fn quote(&self, words: Range<usize>) -> Result<PassageText, String> {
        let selected = self
            .input
            .words
            .get(words)
            .ok_or("word range outside clause")?;
        let first = selected.first().ok_or("empty word range")?;
        let last = selected.last().ok_or("empty word range")?;
        if first.bytes.is_empty() || last.bytes.is_empty() {
            return Err("synthetic model punctuation has no source address".to_owned());
        }
        self.source
            .subpassage(self.clause, first.bytes.start..last.bytes.end)
            .map_err(|e| e.to_string())
    }

    pub fn factors(&self) -> impl Iterator<Item = Factor<'_>> {
        let n = self.word_count();
        self.logits
            .iter()
            .enumerate()
            .filter_map(move |(k, &logit)| {
                let role = &self.roles[k / (n * n)];
                let first = k / n % n;
                let second = k % n;
                if (matches!(role, Role::Span(_)) && second < first)
                    || self.input.words[first].bytes.is_empty()
                    || self.input.words[second].bytes.is_empty()
                {
                    return None;
                }
                Some(Factor {
                    role,
                    first,
                    second,
                    logit,
                })
            })
    }

    pub fn clause(&self) -> &PassageText {
        self.clause
    }
    pub fn source(&self) -> &SourceText<'_> {
        self.source
    }
}

// Weights alone do not identify a reader: a changed grammar can move a binding
// while leaving every logit identical. Domain-separate and hash each source once.
fn implementation_digest() -> [u8; 32] {
    let mut h = Sha256::new();
    for source in [
        include_str!("induction.rs"),
        include_str!("encoder.rs"),
        include_str!("processor.rs"),
        include_str!("source_text.rs"),
        include_str!("pdf.rs"),
        include_str!("corpus.rs"),
        include_str!("safetensors.rs"),
        include_str!("program.rs"),
        include_str!("program/forest.rs"),
        include_str!("program/ordering.rs"),
        include_str!("program/terminal.rs"),
        include_str!("align.rs"),
        include_str!("quantity.rs"),
        include_str!("../training/multi-train.jsonl"),
        include_str!("../training/interventions.json"),
        include_str!("clause.rs"),
        include_str!("measurement.rs"),
        include_str!("notation.rs"),
        include_str!("calendar.rs"),
        include_str!("structure.rs"),
        include_str!("joint.rs"),
        include_str!("prefill.rs"),
        include_str!("comparison.rs"),
        include_str!("../../Cargo.lock"),
    ] {
        h.update(Sha256::digest(source.as_bytes()));
    }
    h.finalize().into()
}

pub struct Parser {
    processor: Processor,
    encoder: Encoder,
    labels: Labels,
    roles: Vec<Role>,
    adjacencies: Vec<Adjacency>,
    left: Linear,
    right: Linear,
    rank: usize,
    scale: f32,
    digest: [u8; 32],
    device: Device,
}

impl Parser {
    pub fn local(checkpoint: &Path, weights: &Path) -> Result<Self, String> {
        Self::load(
            checkpoint,
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("spans.json"),
            weights,
            Device::default(),
        )
    }
    /// The head and its encoder, tokenizer and ordered schema are one version. A different
    /// tokenizer or prompt can move a word's state even when its spelling is unchanged.
    pub fn load(
        checkpoint: &Path,
        schema: &Path,
        weights: &Path,
        device: Device,
    ) -> Result<Self, String> {
        // Initialize learned lexical factors before the first clause can arrive.
        crate::program::terminal::model()?;
        let file = Tensors::open(weights).map_err(|e| e.to_string())?;
        let field = |name: &str| {
            file.metadata()
                .get(name)
                .ok_or_else(|| format!("missing head metadata: {name}"))
        };
        let processor = Processor::load(checkpoint).map_err(|e| e.to_string())?;
        let labels = Labels::read(schema).map_err(|e| e.to_string())?;
        if field("tokenizer")? != &hex(processor.digest())
            || field("schema")? != &hex(labels.digest())
        {
            return Err(
                "the clause head was trained with a different tokenizer or label schema".to_owned(),
            );
        }
        let names: Vec<String> =
            serde_json::from_str(field("roles")?).map_err(|e| e.to_string())?;
        let roles = names
            .iter()
            .map(|name| Role::parse(name))
            .collect::<Result<Vec<_>, _>>()?;
        if roles.is_empty() || roles.iter().collect::<BTreeSet<_>>().len() != roles.len() {
            return Err("empty or repeated dependency channels".to_owned());
        }
        let adjacencies: Vec<Adjacency> =
            serde_json::from_str(field("adjacencies")?).map_err(|e| e.to_string())?;
        if adjacencies.is_empty() {
            return Err("empty attachment grammar".to_owned());
        }
        let rank: u16 = field("rank")?
            .parse()
            .map_err(|e| format!("invalid projection rank: {e}"))?;
        if rank == 0 {
            return Err("empty projection".to_owned());
        }
        let width = roles
            .len()
            .checked_mul(usize::from(rank))
            .ok_or("projection dimensions overflow")?;
        let loader = Loader {
            file: &file,
            device: &device,
        };
        let left = loader
            .linear("left", HIDDEN, width)
            .map_err(|e| e.to_string())?;
        let right = loader
            .linear("right", HIDDEN, width)
            .map_err(|e| e.to_string())?;
        let encoder = Encoder::load(checkpoint, device.clone()).map_err(|e| e.to_string())?;
        if field("encoder")? != &hex(encoder.digest()) {
            return Err("the clause head was trained with different encoder weights".to_owned());
        }
        let digest = Sha256::digest(
            [
                implementation_digest(),
                *encoder.digest(),
                *labels.digest(),
                *processor.digest(),
                file_digest(weights).map_err(|e| e.to_string())?,
            ]
            .concat(),
        )
        .into();
        Ok(Self {
            processor,
            encoder,
            labels,
            roles,
            adjacencies,
            left,
            right,
            rank: usize::from(rank),
            scale: f32::from(rank).sqrt(),
            digest,
            device,
        })
    }

    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// Full directed low-rank biaffine operator scores: for every role r and both ordered
    /// anchors i,j, <A_r h_i + a_r, B_r h_j + b_r> / sqrt(rank). One pass, no candidate menu.
    pub fn read<'a>(
        &'a self,
        source: &'a SourceText<'a>,
        clause: &'a PassageText,
    ) -> Result<Chart<'a>, String> {
        let mut batch = self.read_batch(&[(source, clause)])?;
        batch
            .pop()
            .ok_or_else(|| "single clause has no chart".to_owned())
    }

    /// Only coalesce work already in hand. A singleton passes straight through; unrelated
    /// lengths never cause a wait or introduce padding tokens into the attention graph.
    pub fn read_batch<'a>(
        &'a self,
        clauses: &[(&'a SourceText<'a>, &'a PassageText)],
    ) -> Result<Vec<Chart<'a>>, String> {
        let mut groups = BTreeMap::<(usize, usize), Vec<usize>>::new();
        let mut charts = Vec::with_capacity(clauses.len());
        for (row, &(source, clause)) in clauses.iter().enumerate() {
            let text = source.text_at(clause).map_err(|e| e.to_string())?;
            if text.trim().is_empty() {
                return Err(format!("empty cited clause at row {row}"));
            }
            let input = self
                .processor
                .entities(text, &self.labels)
                .map_err(|e| format!("row {row}: {e}"))?;
            groups
                .entry((input.ids.len(), input.words.len()))
                .or_default()
                .push(row);
            charts.push(Chart {
                source,
                clause,
                roles: &self.roles,
                adjacencies: &self.adjacencies,
                input,
                logits: Vec::new(),
            });
        }
        for ((length, n), rows) in groups {
            let mut tokens = Vec::new();
            let mut sequences = Vec::new();
            for (at, &row) in rows.iter().enumerate() {
                let input = &charts[row].input;
                sequences.push(input.ids.as_slice());
                for word in &input.words {
                    let index = at
                        .checked_mul(length)
                        .and_then(|i| i.checked_add(word.token))
                        .ok_or("batch address overflow")?;
                    tokens.push(i64::try_from(index).map_err(|e| e.to_string())?);
                }
            }
            let count = rows.len();
            let hidden = self
                .encoder
                .batch_states(&sequences, length)
                .map_err(|e| e.to_string())?;
            let index: Tensor<1, Int> =
                Tensor::from_data(TensorData::new(tokens, [count * n]), &self.device);
            let context = hidden.reshape([count * length, HIDDEN]).select(0, index);
            let scores = self.score(context, count, n)?;
            let stride = self.roles.len() * n * n;
            for (row, score) in rows.into_iter().zip(scores.chunks_exact(stride)) {
                charts[row].logits = score.to_vec();
            }
        }
        Ok(charts)
    }

    fn score(&self, context: Tensor<2>, batch: usize, n: usize) -> Result<Vec<f32>, String> {
        let channels = self.roles.len();
        let count = batch
            .checked_mul(channels)
            .and_then(|v| v.checked_mul(n))
            .and_then(|v| v.checked_mul(n))
            .ok_or("chart dimensions overflow")?;
        let centered = context.clone().sub(context.mean_dim(1));
        let inverse = centered
            .clone()
            .mul(centered.clone())
            .mean_dim(1)
            .add_scalar(1e-5)
            .sqrt()
            .recip();
        let normalized = centered.mul(inverse);
        let projection = |linear: &Linear| {
            linear
                .forward2(normalized.clone())
                .reshape([batch, n, channels, self.rank])
                .swap_dims(1, 2)
                .reshape([batch * channels, n, self.rank])
        };
        let logits = projection(&self.left)
            .matmul(projection(&self.right).swap_dims(1, 2))
            .div_scalar(self.scale)
            .try_into_vec_as::<f32>()
            .map_err(|e| format!("clause chart readback: {e:?}"))?;
        if logits.len() != count || logits.iter().any(|v| !v.is_finite()) {
            return Err("invalid clause chart from checkpoint".to_owned());
        }
        Ok(logits)
    }
}
