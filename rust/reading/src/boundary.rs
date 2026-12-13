//! GLiNER2.5's shared-pool span score. The checkpoint has no candidate or query attention,
//! so the trained score of a span is defined by its endpoints, interior and query states.
//! The desk can read any such span without dropping candidates at the published proposal budget.

use std::fmt;
use std::ops::Range;
use std::path::Path;

use burn::module::Param;
use burn::prelude::*;
use burn::tensor::activation::{gelu, silu, softmax};
use burn::tensor::{Int, TensorData};
use serde_json::Value;

use crate::encoder::{Encoder, EncoderError, Linear, Loader, Norm, HIDDEN, MAX_LEN};
use crate::processor::Prepared;
use crate::safetensors::{TensorFileError, Tensors};

// classified(wire_fact): published GLiNER2.5 span-boundary head hidden width (config.json)
const WIDTH: usize = 128;
// classified(wire_fact): published GLiNER2.5 span-boundary attention heads (config.json)
const HEADS: usize = 4;
// classified(wire_fact): published GLiNER2.5 span-boundary local attention window (config.json)
const WINDOW: usize = 128;
// classified(wire_fact): published GLiNER2.5 span-boundary content projection width (config.json)
const CONTENT: usize = 64;
// classified(wire_fact): published GLiNER2.5 span-boundary FFN expansion width (2 * WIDTH)
const EXPANDED: usize = 2 * WIDTH;
// classified(wire_fact): published GLiNER2.5 span-boundary LayerNorm epsilon (config.json)
const EPSILON: f32 = 1e-5;

fn float_count(value: usize) -> f32 {
    f32::from(u16::try_from(value).expect("the checkpoint's chunk lengths and widths fit u16"))
}

#[derive(Debug)]
pub enum Error {
    Encoder(EncoderError),
    Config(String),
    Input,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Encoder(reason) => reason.fmt(f),
            Self::Config(reason) => f.write_str(reason),
            Self::Input => f.write_str("the spans or token coordinates fall outside the chunk"),
        }
    }
}

impl std::error::Error for Error {}

impl From<EncoderError> for Error {
    fn from(reason: EncoderError) -> Self {
        Self::Encoder(reason)
    }
}

impl From<TensorFileError> for Error {
    fn from(reason: TensorFileError) -> Self {
        Self::Encoder(EncoderError::File(reason))
    }
}

struct Attention {
    norm: Norm,
    qkv: Linear,
    output: Linear,
}

impl Attention {
    fn apply(&self, states: Tensor<2>, mask: Tensor<3>) -> Tensor<2> {
        let n = states.dims()[0];
        let head = WIDTH / HEADS;
        let qkv = self
            .qkv
            .forward2(self.norm.with_epsilon(states.clone(), EPSILON));
        let from = |part| {
            qkv.clone()
                .narrow(1, part * WIDTH, WIDTH)
                .reshape([n, HEADS, head])
                .swap_dims(0, 1)
        };
        let query = from(0);
        let key = from(1);
        let value = from(2);
        let weights = softmax(
            query
                .matmul(key.swap_dims(1, 2))
                .div_scalar(float_count(head).sqrt())
                .add(mask),
            2,
        );
        let attended = weights.matmul(value).swap_dims(0, 1).reshape([n, WIDTH]);
        states.add(self.output.forward2(attended))
    }
}

struct BoundaryEncoder {
    bos: Param<Tensor<1>>,
    eos: Param<Tensor<1>>,
    left: Linear,
    right: Linear,
    output: Linear,
    norm: Norm,
    attention: [Attention; 2],
    refine_norm: Norm,
    expand: Linear,
    contract: Linear,
}

impl BoundaryEncoder {
    fn apply(&self, words: &Tensor<2>, device: &Device) -> Tensor<2> {
        let left = Tensor::cat(vec![self.bos.val().unsqueeze::<2>(), words.clone()], 0);
        let right = Tensor::cat(vec![words.clone(), self.eos.val().unsqueeze::<2>()], 0);
        let boundary = self.output.forward2(Tensor::cat(
            vec![self.left.forward2(left), self.right.forward2(right)],
            1,
        ));
        let n = boundary.dims()[0];
        let mut mask = Vec::with_capacity(n * n);
        for i in 0..n {
            for j in 0..n {
                mask.push(if i.abs_diff(j) <= WINDOW {
                    0.0
                } else {
                    f32::NEG_INFINITY
                });
            }
        }
        let mask = Tensor::from_data(TensorData::new(mask, [1, n, n]), device);
        let mut state = self.norm.with_epsilon(boundary, EPSILON);
        for layer in &self.attention {
            state = layer.apply(state, mask.clone());
        }
        let hidden = self
            .expand
            .forward2(self.refine_norm.with_epsilon(state.clone(), EPSILON));
        let values = hidden.clone().narrow(1, 0, EXPANDED);
        let gates = silu(hidden.narrow(1, EXPANDED, EXPANDED));
        state.add(self.contract.forward2(values.mul(gates)))
    }
}

struct Marginals {
    start: Linear,
    end: Linear,
    inside: Linear,
    start_query: Linear,
    end_query: Linear,
    inside_query: Linear,
}

struct Pooled {
    prior_start: Linear,
    prior_end: Linear,
    start: Linear,
    end: Linear,
    length: Linear,
    prior: Linear,
    content: Linear,
    content_norm: Norm,
    content_project: Linear,
    candidate_norm: Norm,
    query: Linear,
    film: Linear,
    film_hidden: Linear,
    film_out: Linear,
}

struct Context {
    words: usize,
    queries: usize,
    start_logits: Tensor<2>,
    end_logits: Tensor<2>,
    centre: Tensor<2>,
    inside_prefix: Tensor<2>,
    prior_start: Tensor<2>,
    prior_end: Tensor<2>,
    start: Tensor<2>,
    end: Tensor<2>,
    content_prefix: Tensor<2>,
    query: Tensor<2>,
    gamma: Tensor<3>,
    beta: Tensor<3>,
}

fn projected(states: Tensor<2>, query: Tensor<2>) -> Tensor<2> {
    states
        .matmul(query.transpose())
        .div_scalar(float_count(WIDTH).sqrt())
}

/// The same trained continuous scores for every requested span. All query logits are returned
/// in the order of `Prepared::labels`, in rows ordered by the supplied spans.
pub struct Head {
    device: Device,
    encoder: BoundaryEncoder,
    marginals: Marginals,
    pooled: Pooled,
}

fn checked_config(checkpoint: &Path) -> Result<(), Error> {
    let bytes =
        std::fs::read(checkpoint.join("config.json")).map_err(|e| Error::Config(e.to_string()))?;
    let config: Value = serde_json::from_slice(&bytes).map_err(|e| Error::Config(e.to_string()))?;
    let head = &config["boundary_head"];
    let required = [
        ("boundary_dim", Value::from(WIDTH)),
        ("boundary_attention_heads", Value::from(HEADS)),
        ("boundary_attention_window", Value::from(WINDOW)),
        ("boundary_attention_layers", Value::from(2)),
        ("boundary_refinement_layers", Value::from(1)),
        ("boundary_ffn_multiplier", Value::from(2.0)),
        ("pair_dim", Value::from(WIDTH)),
        ("content_dim", Value::from(CONTENT)),
        ("candidate_pool", Value::from("shared")),
        ("candidate_attention_layers", Value::from(0)),
        ("query_attention_layers", Value::from(0)),
        ("enable_span_content", Value::from(true)),
        ("content_soft_max_pool", Value::from(false)),
        ("use_inside_evidence", Value::from(true)),
    ];
    for (field, expected) in required {
        if head[field] != expected {
            return Err(Error::Config(format!(
                "the span checkpoint requires {field} = {expected}"
            )));
        }
    }
    Ok(())
}

impl Head {
    pub fn load(checkpoint: &Path, device: Device) -> Result<Self, Error> {
        checked_config(checkpoint)?;
        let file = Tensors::open(&checkpoint.join("model.safetensors"))?;
        let loader = Loader {
            file: &file,
            device: &device,
        };
        let encoder = "boundary_head.boundary_encoder";
        let queries = "boundary_head.boundary_query_head";
        let pool = "boundary_head.shared_pool_scorer";
        let builder = "boundary_head.shared_pool_builder";
        let linear = |root: &str, field: &str, input, output| {
            loader.linear(&format!("{root}.{field}"), input, output)
        };
        let norm = |root: &str, field: &str, width| {
            loader.normalization(&format!("{root}.{field}"), width)
        };
        let attention = |index| -> Result<Attention, EncoderError> {
            let root = format!("{encoder}.attention_blocks.{index}");
            Ok(Attention {
                norm: norm(&root, "norm", WIDTH)?,
                qkv: linear(&root, "qkv_projection", WIDTH, 3 * WIDTH)?,
                output: linear(&root, "output_projection", WIDTH, WIDTH)?,
            })
        };
        let refine = format!("{encoder}.refinement_blocks.0");
        Ok(Self {
            device: device.clone(),
            encoder: BoundaryEncoder {
                bos: loader.tensor1(&format!("{encoder}.bos_state"), HIDDEN)?,
                eos: loader.tensor1(&format!("{encoder}.eos_state"), HIDDEN)?,
                left: linear(encoder, "left_projection", HIDDEN, WIDTH)?,
                right: linear(encoder, "right_projection", HIDDEN, WIDTH)?,
                output: linear(encoder, "output_projection", 2 * WIDTH, WIDTH)?,
                norm: norm(encoder, "layer_norm", WIDTH)?,
                attention: [attention(0)?, attention(1)?],
                refine_norm: norm(&refine, "norm", WIDTH)?,
                expand: linear(&refine, "input_projection", WIDTH, 2 * EXPANDED)?,
                contract: linear(&refine, "output_projection", EXPANDED, WIDTH)?,
            },
            marginals: Marginals {
                start: linear(queries, "start_boundary_projection", WIDTH, WIDTH)?,
                end: linear(queries, "end_boundary_projection", WIDTH, WIDTH)?,
                inside: linear(queries, "inside_text_projection", HIDDEN, WIDTH)?,
                start_query: linear(queries, "start_query_projection", HIDDEN, WIDTH)?,
                end_query: linear(queries, "end_query_projection", HIDDEN, WIDTH)?,
                inside_query: linear(queries, "inside_query_projection", HIDDEN, WIDTH)?,
            },
            pooled: Pooled {
                prior_start: linear(builder, "start_projection", WIDTH, WIDTH)?,
                prior_end: linear(builder, "end_projection", WIDTH, WIDTH)?,
                start: linear(pool, "start_projection", WIDTH, WIDTH)?,
                end: linear(pool, "end_projection", WIDTH, WIDTH)?,
                length: linear(pool, "length_projection", 3, WIDTH)?,
                prior: linear(pool, "prior_projection", 1, WIDTH)?,
                content: linear(pool, "content_pooler.value_projection", HIDDEN, CONTENT)?,
                content_norm: norm(pool, "content_pooler.layer_norm", CONTENT)?,
                content_project: linear(pool, "content_projection", CONTENT, WIDTH)?,
                candidate_norm: norm(pool, "candidate_norm", WIDTH)?,
                query: linear(pool, "query_projection", HIDDEN, WIDTH)?,
                film: linear(pool, "film", WIDTH, 2 * WIDTH)?,
                film_hidden: linear(pool, "film_output.0", WIDTH, CONTENT)?,
                film_out: linear(pool, "film_output.3", CONTENT, 1)?,
            },
        })
    }

    pub fn read(
        &self,
        encoder: &Encoder,
        prepared: &Prepared,
        spans: &[Range<usize>],
    ) -> Result<Vec<f32>, Error> {
        self.score(encoder.states(&prepared.ids)?, prepared, spans)
    }

    /// Stream every word interval with source bytes, in (start, end) order. The block size
    /// controls only device allocation; no span is removed or rescored against a different
    /// context. The encoder and the boundary projections run once for the whole passage.
    pub fn read_all<E: From<Error>>(
        &self,
        encoder: &Encoder,
        prepared: &Prepared,
        block: std::num::NonZeroUsize,
        mut receive: impl FnMut(&[Range<usize>], &[f32]) -> Result<(), E>,
    ) -> Result<(), E> {
        if prepared.words.is_empty() || prepared.labels.is_empty() {
            return Ok(());
        }
        let context = self.context(
            encoder.states(&prepared.ids).map_err(Error::Encoder)?,
            prepared,
        )?;
        let mut spans = Vec::new();
        for start in 0..context.words {
            for end in start + 1..=context.words {
                if prepared.words[start].bytes.is_empty()
                    || prepared.words[end - 1].bytes.is_empty()
                {
                    continue;
                }
                spans.push(start..end);
                if spans.len() == block.get() {
                    receive(&spans, &self.score_block(&context, &spans)?)?;
                    spans.clear();
                }
            }
        }
        if !spans.is_empty() {
            receive(&spans, &self.score_block(&context, &spans)?)?;
        }
        Ok(())
    }

    /// Read an unpadded batch of equal-token-count inputs. Each row carries its own requested
    /// word ranges and labels. The encoder shares a forward pass; each span head reads only
    /// its row's token states, without a host readback between the two heads.
    pub fn read_batch(
        &self,
        encoder: &Encoder,
        rows: &[(&Prepared, &[Range<usize>])],
    ) -> Result<Vec<Vec<f32>>, Error> {
        let Some((first, _)) = rows.first() else {
            return Ok(Vec::new());
        };
        let n = first.ids.len();
        let sequences: Vec<_> = rows.iter().map(|(input, _)| input.ids.as_slice()).collect();
        let states = encoder.batch_states(&sequences, n)?;
        rows.iter()
            .enumerate()
            .map(|(row, (input, spans))| {
                let hidden = states.clone().narrow(0, row, 1).reshape([n, HIDDEN]);
                self.score(hidden, input, spans)
            })
            .collect()
    }

    /// The same head on previously encoded states, used to verify numerical parity independently
    /// of the encoder.
    pub fn read_encoded(
        &self,
        hidden: Vec<f32>,
        prepared: &Prepared,
        spans: &[Range<usize>],
    ) -> Result<Vec<f32>, Error> {
        if prepared.ids.len() > MAX_LEN || hidden.len() != prepared.ids.len() * HIDDEN {
            return Err(Error::Input);
        }
        let hidden = Tensor::from_data(
            TensorData::new(hidden, [prepared.ids.len(), HIDDEN]),
            &self.device,
        );
        self.score(hidden, prepared, spans)
    }

    fn index(&self, keys: impl IntoIterator<Item = usize>) -> Tensor<1, Int> {
        let data: Vec<i64> = keys
            .into_iter()
            .map(|index| i64::try_from(index).expect("a chunk coordinate fits i64"))
            .collect();
        let count = data.len();
        Tensor::from_data(TensorData::new(data, [count]), &self.device)
    }

    fn prefix(&self, values: Tensor<2>) -> Tensor<2> {
        Tensor::cat(
            vec![
                Tensor::zeros([1, values.dims()[1]], &self.device),
                values.cumsum(0),
            ],
            0,
        )
    }

    fn score(
        &self,
        hidden: Tensor<2>,
        prepared: &Prepared,
        spans: &[Range<usize>],
    ) -> Result<Vec<f32>, Error> {
        let n = prepared.words.len();
        let queries = prepared.labels.len();
        if spans.is_empty() || queries == 0 {
            return Ok(Vec::new());
        }
        if spans
            .iter()
            .any(|span| span.start >= span.end || span.end > n)
        {
            return Err(Error::Input);
        }
        self.score_block(&self.context(hidden, prepared)?, spans)
    }

    fn context(&self, hidden: Tensor<2>, prepared: &Prepared) -> Result<Context, Error> {
        let n = prepared.words.len();
        let queries = prepared.labels.len();
        if n > prepared.ids.len()
            || prepared
                .words
                .iter()
                .any(|word| word.token >= prepared.ids.len())
            || prepared
                .labels
                .iter()
                .any(|label| label.token >= prepared.ids.len())
        {
            return Err(Error::Input);
        }
        let words = hidden
            .clone()
            .select(0, self.index(prepared.words.iter().map(|word| word.token)));
        let prompts = hidden.select(
            0,
            self.index(prepared.labels.iter().map(|label| label.token)),
        );
        let boundary = self.encoder.apply(&words, &self.device);
        let marginal = &self.marginals;
        let start_logits = projected(
            marginal.start.forward2(boundary.clone()),
            marginal.start_query.forward2(prompts.clone()),
        );
        let end_logits = projected(
            marginal.end.forward2(boundary.clone()),
            marginal.end_query.forward2(prompts.clone()),
        );
        let inside = projected(
            marginal.inside.forward2(words.clone()),
            marginal.inside_query.forward2(prompts.clone()),
        );
        let centre = inside.clone().mean_dim(0);
        let inside_prefix = self.prefix(inside.sub(centre.clone()));
        let pool = &self.pooled;
        let query = pool.query.forward2(prompts);
        let film = pool.film.forward2(query.clone());
        let gamma = film
            .clone()
            .narrow(1, 0, WIDTH)
            .add_scalar(1.0)
            .reshape([1, queries, WIDTH]);
        let beta = film.narrow(1, WIDTH, WIDTH).reshape([1, queries, WIDTH]);
        Ok(Context {
            words: n,
            queries,
            start_logits,
            end_logits,
            centre,
            inside_prefix,
            prior_start: pool.prior_start.forward2(boundary.clone()),
            prior_end: pool.prior_end.forward2(boundary.clone()),
            start: pool.start.forward2(boundary.clone()),
            end: pool.end.forward2(boundary),
            content_prefix: self.prefix(pool.content.forward2(words)),
            query,
            gamma,
            beta,
        })
    }

    fn score_block(&self, context: &Context, spans: &[Range<usize>]) -> Result<Vec<f32>, Error> {
        let start = self.index(spans.iter().map(|span| span.start));
        let end = self.index(spans.iter().map(|span| span.end));
        let pool = &self.pooled;
        let prior = context
            .prior_start
            .clone()
            .select(0, start.clone())
            .mul(context.prior_end.clone().select(0, end.clone()))
            .sum_dim(1)
            .div_scalar(float_count(WIDTH).sqrt());
        let count = spans.len();
        let lengths: Vec<_> = spans
            .iter()
            .map(|span| float_count(span.end - span.start))
            .collect();
        let length = Tensor::from_data(TensorData::new(lengths.clone(), [count, 1]), &self.device);
        let words_in_chunk = float_count(context.words);
        let features: Vec<_> = lengths
            .into_iter()
            .flat_map(|len| [len.ln_1p(), len / words_in_chunk, len.sqrt().recip()])
            .collect();
        let features = Tensor::from_data(TensorData::new(features, [count, 3]), &self.device);
        let content = context
            .content_prefix
            .clone()
            .select(0, end.clone())
            .sub(context.content_prefix.clone().select(0, start.clone()))
            .div(length.clone());
        let content = pool
            .content_project
            .forward2(pool.content_norm.with_epsilon(content, EPSILON));
        let candidate = context
            .start
            .clone()
            .select(0, start.clone())
            .add(context.end.clone().select(0, end.clone()))
            .add(pool.length.forward2(features))
            .add(pool.prior.forward2(prior))
            .add(content);
        let candidate = pool.candidate_norm.with_epsilon(candidate, EPSILON);
        let score = projected(candidate.clone(), context.query.clone());
        let conditioned = candidate
            .reshape([count, 1, WIDTH])
            .mul(context.gamma.clone())
            .add(context.beta.clone());
        let film_score = pool
            .film_out
            .forward3(gelu(pool.film_hidden.forward3(conditioned)))
            .reshape([count, context.queries]);
        let interval = context
            .inside_prefix
            .clone()
            .select(0, end.clone())
            .sub(context.inside_prefix.clone().select(0, start.clone()))
            .add(length.clone().mul(context.centre.clone()))
            .div(length.sqrt());
        score
            .add(film_score)
            .add(context.start_logits.clone().select(0, start))
            .add(context.end_logits.clone().select(0, end))
            .add(interval)
            .try_into_vec_as::<f32>()
            .map_err(|e| Error::Encoder(EncoderError::ReadBack(format!("{e:?}"))))
    }
}
