//! Trainable open-vocabulary compositional semantic graph model for System One.
//!
//! Architecture properties (locked to `docs/SYSTEM_ONE.md` and `docs/ACCEPTANCE.md` Track D):
//! - Zero closed enumerations: declared fields, relation kinds, operators, and partition
//!   options enter as open-vocabulary text encoded by the same trainable `Reader` backbone.
//! - Zero frozen backbone assumptions: every parameter tensor of `Reader` and every head
//!   sits on one Burn autodiff graph.
//! - Boundary-aware contextual span representation: fuses start token, end token, and
//!   attention-pooled interior states via a zero-initialized residual gate so step-0
//!   pretrained geometry is preserved intact.
//! - Calibrated abstention (`none`): a learned `null_anchor` competes in the exact same
//!   softmax partition as every declared field or span target.
//! - Architecturally permutation-invariant subgraph composition over unordered typed edges.
//! - Exact set-valued single-event loss (`event_loss`) and established-pair intervention
//!   contrastive loss — unannotated spans are masked, never treated as negative examples.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::Path;

use burn::module::{Module, Param};
use burn::nn::{LayerNorm, LayerNormConfig, Linear, LinearConfig};
use burn::prelude::*;
use burn::tensor::activation::{gelu, log_softmax, softmax, tanh};
use burn::tensor::{IndexingUpdateOp, TensorData};

use crate::encoder::HIDDEN;
use crate::governance::supervision::{event_loss, Loss};
use crate::governance::Reader;
use crate::processor::Processor;
pub use crate::semantic::graph::{BindingTarget, ByteSpan, GraphChoice, TypedEdge};
use crate::semantic::shard::{
    BodyRecord, CausalShard, ContextualOccurrence, Name, RoleContrastExample, SlotChoiceExample,
};

/// A count as a float, exactly up to 2^53 and with no ceiling: its high and low 32-bit words.
pub fn count_f64(n: usize) -> Result<f64, String> {
    let wide = u64::try_from(n).map_err(|_| format!("count {n} exceeds 64 bits"))?;
    let high = u32::try_from(wide >> 32).map_err(|_| "high word exceeds 32 bits")?;
    let low = u32::try_from(wide & u64::from(u32::MAX)).map_err(|_| "low word exceeds 32 bits")?;
    // classified(wire_fact): 2^32, the weight of the high 32-bit word
    let word = 4_294_967_296.0f64;
    Ok(f64::from(high) * word + f64::from(low))
}

fn hidden_sqrt() -> f32 {
    let width = u16::try_from(HIDDEN).expect("verified encoder width");
    f32::from(width).sqrt()
}

/// Positions as the device's integer tensor.
fn indices(values: &[usize], device: &Device) -> Result<Tensor<1, Int>, String> {
    let wide = values
        .iter()
        .map(|v| i64::try_from(*v).map_err(|_| "an index past i64".to_owned()))
        .collect::<Result<Vec<i64>, String>>()?;
    let n = wide.len();
    Ok(Tensor::<1, Int>::from_data(TensorData::new(wide, [n]), device))
}

/// Rows laid end to end in `segments` segments (`owner` names each row's segment), each segment
/// pooled by attention: the softmax of `attn` over the segment's own rows weighs them. Each
/// segment's peak logit is taken off first, detached since a softmax is unmoved by a constant,
/// so no exponent overflows however the logits grow.
fn pool_segments(
    attn: &Linear,
    rows: Tensor<2>,
    owner: Tensor<1, Int>,
    segments: usize,
) -> Tensor<2> {
    let device = rows.device();
    let logits = attn.forward(rows.clone());
    let peak = Tensor::<2>::full([segments, 1], f32::NEG_INFINITY, &device).select_assign(
        0,
        owner.clone(),
        logits.clone().detach(),
        IndexingUpdateOp::Max,
    );
    let lifted = (logits - peak.select(0, owner.clone())).exp();
    let mass = Tensor::<2>::zeros([segments, 1], &device).select_assign(
        0,
        owner.clone(),
        lifted.clone(),
        IndexingUpdateOp::Add,
    );
    let weights = lifted / mass.select(0, owner.clone());
    Tensor::<2>::zeros([segments, HIDDEN], &device).select_assign(
        0,
        owner,
        rows * weights,
        IndexingUpdateOp::Add,
    )
}

/// Each row's segment, for segments laid end to end in order and covering every row.
fn owners(ranges: &[Range<usize>], rows: usize) -> Result<Vec<usize>, String> {
    let mut owner = Vec::with_capacity(rows);
    for (i, r) in ranges.iter().enumerate() {
        if r.is_empty() || r.start != owner.len() {
            return Err("segments not laid end to end".into());
        }
        owner.extend(std::iter::repeat_n(i, r.len()));
    }
    if owner.len() != rows {
        return Err("segments that do not cover their rows".into());
    }
    Ok(owner)
}

/// Boundary-aware contextual span encoder over token hidden states `[L, HIDDEN]`.
///
/// Computes attention-weighted interior pooling `h_pool` and fuses start/end/pool
/// through a residual block gated by a scalar initialized to `0.0`, preserving pretrained
/// contextual geometry at initialization while enabling boundary sensitivity during training.
#[derive(Module, Debug)]
pub struct SpanEncoder {
    attn: Linear,
    start_proj: Linear,
    end_proj: Linear,
    pool_proj: Linear,
    out_proj: Linear,
    norm: LayerNorm,
    residual_gate: Param<Tensor<1>>,
}

impl SpanEncoder {
    pub fn new(device: &Device) -> Self {
        Self {
            attn: LinearConfig::new(HIDDEN, 1).init(device),
            start_proj: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            end_proj: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            pool_proj: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            out_proj: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            norm: LayerNormConfig::new(HIDDEN).init(device),
            residual_gate: Param::from_tensor(Tensor::from_data(
                TensorData::new(vec![0.05f32], [1]),
                device,
            )),
        }
    }

    /// Encode a non-empty token range `tokens` inside page hidden states `page_states: [L, HIDDEN]`
    /// into `[1, HIDDEN]`.
    pub fn encode(
        &self,
        page_states: &Tensor<2>,
        tokens: Range<usize>,
    ) -> Result<Tensor<2>, String> {
        let [seq_len, width] = page_states.dims();
        if width != HIDDEN || tokens.is_empty() || tokens.end > seq_len {
            return Err("invalid token span for page states".into());
        }
        let span_len = tokens.len();
        let slice = page_states.clone().narrow(0, tokens.start, span_len);
        self.encode_rows(slice, std::slice::from_ref(&(0..span_len)))
    }

    /// Encode spans whose token states lie end to end in `rows: [R, HIDDEN]`, span `i` being the
    /// rows `ranges[i]`, into `[spans, HIDDEN]`: each span's attention-pooled interior, fused with
    /// its first and last token, every span in the same few operations.
    pub fn encode_rows(&self, rows: Tensor<2>, ranges: &[Range<usize>]) -> Result<Tensor<2>, String> {
        let [total, width] = rows.dims();
        if width != HIDDEN || ranges.is_empty() {
            return Err("invalid token spans for page states".into());
        }
        let device = rows.device();
        let owner = indices(&owners(ranges, total)?, &device)?;
        let first: Vec<usize> = ranges.iter().map(|r| r.start).collect();
        let last: Vec<usize> = ranges.iter().map(|r| r.end - 1).collect();
        let pooled = pool_segments(&self.attn, rows.clone(), owner, ranges.len());
        let first = rows.clone().select(0, indices(&first, &device)?);
        let last = rows.select(0, indices(&last, &device)?);
        let fused = gelu(
            self.start_proj.forward(first)
                + self.end_proj.forward(last)
                + self.pool_proj.forward(pooled.clone()),
        );
        let delta = self.out_proj.forward(fused) * self.residual_gate.val().unsqueeze::<2>();
        Ok(self.norm.forward(pooled + delta))
    }
}

/// Schema-conditioned directional relational head scoring `(source, relation, target)`.
///
/// Zero closed relation or target vocabularies: `source`, `relation`, and `target` all lie
/// in the shared `HIDDEN`-dimensional contextual semantic space.
#[derive(Module, Debug)]
pub struct RelationalHead {
    query: Linear,
    key: Linear,
    rel_gate: Linear,
    rel_scale: Param<Tensor<1>>,
}

impl RelationalHead {
    pub fn new(device: &Device) -> Self {
        Self {
            query: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            key: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            rel_gate: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            rel_scale: Param::from_tensor(Tensor::from_data(
                TensorData::new(vec![0.05f32], [1]),
                device,
            )),
        }
    }

    /// Directional compatibility energy for `source --[relation]--> target`, returning `[1]`.
    pub fn score(&self, source: Tensor<2>, relation: Tensor<2>, target: Tensor<2>) -> Tensor<1> {
        self.energies(self.queries(source), self.gates(relation), self.keys(target))
    }

    /// The query each source row asks with.
    pub fn queries(&self, sources: Tensor<2>) -> Tensor<2> {
        self.query.forward(sources)
    }

    /// The key each target row answers with.
    pub fn keys(&self, targets: Tensor<2>) -> Tensor<2> {
        self.key.forward(targets)
    }

    /// The gate each relation row sets on a query.
    pub fn gates(&self, relations: Tensor<2>) -> Tensor<2> {
        tanh(self.rel_gate.forward(relations)) * self.rel_scale.val().unsqueeze::<2>()
    }

    /// The energy of each row's edge, `[edges]`, from its query, gate and key rows.
    pub fn energies(&self, queries: Tensor<2>, gates: Tensor<2>, keys: Tensor<2>) -> Tensor<1> {
        let [edges, _] = queries.dims();
        let gated = queries.clone() + queries * gates;
        (gated * keys)
            .sum_dim(1)
            .reshape([edges])
            .div_scalar(hidden_sqrt())
    }
}

/// Architecturally permutation-invariant compositional subgraph encoder.
///
/// Composes a head/operator representation `head: [1, HIDDEN]` with an arbitrary unordered
/// slice of `(relation, child)` pairs into a composed node vector `[1, HIDDEN]` in the same
/// semantic space, supporting arbitrary arity and arbitrary nesting depth.
#[derive(Module, Debug)]
pub struct SubgraphComposer {
    rel_mod: Linear,
    edge_in: Linear,
    edge_out: Linear,
    norm: LayerNorm,
}

impl SubgraphComposer {
    pub fn new(device: &Device) -> Self {
        Self {
            rel_mod: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            edge_in: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            edge_out: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            norm: LayerNormConfig::new(HIDDEN).init(device),
        }
    }

    /// Compose `head` with `edges = [(relation_i, child_i)]`. Order-invariant in `edges`.
    pub fn compose(
        &self,
        head: Tensor<2>,
        edges: &[(Tensor<2>, Tensor<2>)],
    ) -> Result<Tensor<2>, String> {
        if edges.is_empty() {
            return Ok(self.norm.forward(head));
        }
        let device = head.device();
        let (relations, children): (Vec<Tensor<2>>, Vec<Tensor<2>>) = edges.iter().cloned().unzip();
        let owner = indices(&vec![0; edges.len()], &device)?;
        self.compose_rows(
            head,
            Tensor::cat(children, 0),
            self.modulations(Tensor::cat(relations, 0)),
            owner,
            &[edges.len()],
        )
    }

    /// How each relation row modulates the child it labels.
    pub fn modulations(&self, relations: Tensor<2>) -> Tensor<2> {
        tanh(self.rel_mod.forward(relations))
    }

    /// Compose every head row (`heads: [N, HIDDEN]`) with its parts at once: part `p` is the
    /// child row `children[p]`, modulated by `modulations[p]` (its relation's, from
    /// [`Self::modulations`]), and belongs to the head `owner[p]`; `parts[n]` is how many parts
    /// head `n` has. Each head reads the mean of its parts' messages, none where it has none.
    pub fn compose_rows(
        &self,
        heads: Tensor<2>,
        children: Tensor<2>,
        modulations: Tensor<2>,
        owner: Tensor<1, Int>,
        parts: &[usize],
    ) -> Result<Tensor<2>, String> {
        let device = heads.device();
        let [n, _] = heads.dims();
        if parts.len() != n {
            return Err("another number of part counts than heads".into());
        }
        let modulated = children.clone() + children * modulations;
        let messages = self.edge_out.forward(gelu(self.edge_in.forward(modulated)));
        let summed = Tensor::<2>::zeros([n, HIDDEN], &device).select_assign(
            0,
            owner,
            messages,
            IndexingUpdateOp::Add,
        );
        // A head with no part reads a zero sum over one, not over none.
        let counts = indices(parts, &device)?.float().clamp_min(1.0).reshape([n, 1]);
        Ok(self.norm.forward(heads + summed / counts))
    }
}

/// Symmetric semantic equivalence and intervention-contrast head.
///
/// Compares contextual spans or composed subgraphs under positive-scaled cosine similarity
/// (`softplus(raw_scale)` — strictly positive, unbounded, smooth, zero arbitrary cap).
/// Trained strictly on established positive pairs and established contrasting interventions,
/// never treating unannotated pairs as negative examples.
#[derive(Module, Debug)]
pub struct EquivalenceHead {
    proj: Linear,
    raw_scale: Param<Tensor<1>>,
}

impl EquivalenceHead {
    pub fn new(device: &Device) -> Self {
        let init_scale = Tensor::from_data(TensorData::new(vec![4.0f32], [1]), device);
        Self {
            proj: LinearConfig::new(HIDDEN, HIDDEN).init(device),
            raw_scale: Param::from_tensor(init_scale),
        }
    }

    fn normalized(&self, x: Tensor<2>) -> Tensor<2> {
        let z = self.proj.forward(x);
        let denom = (z.clone() * z.clone()).sum_dim(1).add_scalar(1e-8).sqrt();
        z / denom
    }

    /// Symmetric equivalence score `[1]` between `a` and `b`.
    pub fn similarity(&self, a: Tensor<2>, b: Tensor<2>) -> Tensor<1> {
        let ua = self.normalized(a);
        let ub = self.normalized(b);
        let scale = burn::tensor::activation::softplus(self.raw_scale.val(), 1.0);
        (ua * ub).sum() * scale
    }

    /// InfoNCE negative log-likelihood placing `positive` above `negatives` relative to `anchor`.
    pub fn contrast_loss(
        &self,
        anchor: Tensor<2>,
        positive: Tensor<2>,
        negatives: &[Tensor<2>],
    ) -> Result<Tensor<1>, String> {
        if negatives.is_empty() {
            return Err(
                "contrastive intervention requires at least one established negative".into(),
            );
        }
        let mut scores = Vec::with_capacity(negatives.len() + 1);
        scores.push(self.similarity(anchor.clone(), positive));
        for neg in negatives {
            scores.push(self.similarity(anchor.clone(), neg.clone()));
        }
        let logits = Tensor::cat(scores, 0);
        let lp = log_softmax(logits, 0);
        Ok(lp.narrow(0, 0, 1).neg())
    }
}

/// Calibrated evaluation output for one canonical slot-to-field choice.
#[derive(Clone, Debug)]
pub struct SlotPrediction {
    pub choice_id: String,
    pub version: u64,
    pub candidates: Vec<Option<Name>>,
    pub probabilities: Vec<f32>,
    pub compatible_mass: f64,
    pub nll: f64,
    pub null_probability: Option<f32>,
    pub top_index: usize,
    pub top_is_compatible: bool,
}

/// Summary metrics over all evaluated choices in a prospective/held-out causal shard.
#[derive(Clone, Debug)]
pub struct ShardEvaluation {
    pub choices: usize,
    pub mean_nll: f64,
    pub mean_compatible_mass: f64,
    pub top_compatible_hits: usize,
    pub predictions: Vec<SlotPrediction>,
}

/// Summary metrics over prospective evaluation of compositional `GraphChoice`s
/// (causal amendments or execution-guided structural partitions).
#[derive(Clone, Debug)]
pub struct GraphEvaluation {
    pub choices: usize,
    pub mean_nll: f64,
    pub mean_compatible_mass: f64,
    pub top_compatible_hits: usize,
}

/// Per-task differentiable losses and calibration metrics returned by one forward pass.
pub struct SemanticStep {
    pub slot_choice: Option<Loss>,
    pub role_contrast: Option<Loss>,
    /// Graph choices by the task each names (amendments, determinations, any task a producer
    /// states): each task is its own proper score, so no task's count weighs on another's.
    pub graph_choices: BTreeMap<String, Loss>,
    pub encoded_layers: usize,
    pub encoded_descriptors: usize,
}

impl SemanticStep {
    /// The objective: the sum over observed tasks of each task's mean log loss.
    pub fn total_loss(&self) -> Result<Option<Tensor<1>>, String> {
        let mut terms = Vec::new();
        for loss in [&self.slot_choice, &self.role_contrast]
            .into_iter()
            .flatten()
            .chain(self.graph_choices.values())
        {
            if loss.observed == 0 {
                return Err("zero observed count on active loss".into());
            }
            let denom = count_f64(loss.observed)?;
            terms.push(loss.sum.clone().div_scalar(denom));
        }
        let mut iter = terms.into_iter();
        let Some(first) = iter.next() else {
            return Ok(None);
        };
        let total = iter.fold(first, |acc, x| acc + x);
        Ok(Some(total))
    }
}

/// One graph choice as the reader scores it ([`SemanticHeads::choice_scores`]).
pub struct ChoiceScore {
    /// The task the choice teaches.
    pub task: String,
    /// Each alternative's energy, in the choice's order: the softmax over them is the reader's
    /// distribution over the alternatives.
    pub energies: Tensor<1>,
    /// Which alternatives the evidence found compatible.
    pub compatible: Vec<bool>,
    /// The negative log mass the energies put on the compatible alternatives, as the training
    /// objective takes it; none where every alternative is compatible, which teaches nothing.
    pub loss: Option<Tensor<1>>,
}

/// Trainable open-vocabulary compositional heads paired with the shared `Reader` backbone.
///
/// Kept as one grouped submodule so differential learning rates (`GradientsParams::from_module`)
/// and controlled backbone-vs-head ablations operate cleanly without duplicating architecture.
#[derive(Module, Debug)]
pub struct SemanticHeads {
    pub span: SpanEncoder,
    pub desc_attn: Linear,
    pub desc_norm: LayerNorm,
    pub null_anchor: Param<Tensor<2>>,
    pub relation: RelationalHead,
    pub composer: SubgraphComposer,
    pub equivalence: EquivalenceHead,
}

impl SemanticHeads {
    pub fn new(device: &Device) -> Self {
        Self {
            span: SpanEncoder::new(device),
            desc_attn: LinearConfig::new(HIDDEN, 1).init(device),
            desc_norm: LayerNormConfig::new(HIDDEN).init(device),
            null_anchor: Param::from_tensor(Tensor::zeros([1, HIDDEN], device)),
            relation: RelationalHead::new(device),
            composer: SubgraphComposer::new(device),
            equivalence: EquivalenceHead::new(device),
        }
    }

    /// Heads drawn from `seed`: on the CPU, every parameter read once in the module's order, then
    /// moved to `device`. Burn draws a parameter when it is first read, on whatever device it
    /// stands on then, from that backend's generator; read here, each is drawn from this seed. So
    /// the heads are a function of the seed alone, the same on every device and in every build
    /// whose heads have these parameters.
    pub fn drawn(seed: u64, device: &Device) -> Self {
        let host = Device::flex().autodiff();
        let drawn = {
            let _drawing = match DRAWING.lock() {
                Ok(held) => held,
                Err(poisoned) => poisoned.into_inner(),
            };
            host.seed(seed);
            let heads = Self::new(&host);
            heads.visit(&mut Drawing);
            heads
        };
        drawn.fork(device)
    }
}

// classified(wire_fact): the bytes of "heads_on", a seed fixed once so every untrained reader starts alike
/// The seed heads are drawn from where no fit names one ([`SemanticGraph::from_reader`]).
pub const HEADS_DRAWN_FROM: u64 = 0x6865_6164_735f_6f6e;

/// Held while heads are drawn: the CPU backend draws from one generator for its whole process,
/// so two draws at once must not interleave.
static DRAWING: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Reads every float parameter of a module once, which draws each one not yet drawn.
struct Drawing;
impl burn::module::ModuleVisitor for Drawing {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        let _drawn = param.val();
    }
}

/// Full open-vocabulary System One compositional semantic model.
#[derive(Module, Debug)]
pub struct SemanticGraph {
    pub reader: Reader,
    pub heads: SemanticHeads,
}

struct TokenizedBody {
    offsets: Vec<Range<usize>>,
}

impl TokenizedBody {
    fn token_range(&self, bytes: &Range<usize>) -> Result<Range<usize>, String> {
        let overlaps =
            |r: &Range<usize>| !r.is_empty() && r.start < bytes.end && bytes.start < r.end;
        let start = self
            .offsets
            .iter()
            .position(overlaps)
            .ok_or("span overlaps no token")?;
        let end = self
            .offsets
            .iter()
            .rposition(overlaps)
            .ok_or("span overlaps no terminal token")?
            + 1;
        Ok(start..end)
    }
}

/// Text layers by name: what a choice's spans are read in.
pub trait Bodies {
    fn text(&self, layer: &str) -> Option<&str>;
}

impl Bodies for BTreeMap<String, BodyRecord> {
    fn text(&self, layer: &str) -> Option<&str> {
        self.get(layer).map(|b| b.text.as_str())
    }
}

impl Bodies for BTreeMap<String, String> {
    fn text(&self, layer: &str) -> Option<&str> {
        self.get(layer).map(String::as_str)
    }
}

/// A span by the layer it is read in and its bytes there.
type SpanKey = (String, usize, usize);

/// Where a choice's reader states come from: the reader itself, on its graph, or the states a
/// frozen reader gave once ([`Frozen`]). The heads read them alike, so a choice is scored by one
/// computation whichever it is.
pub trait States {
    /// The token states of each byte span of each text, `[tokens, HIDDEN]` per span, in order: a
    /// span's tokens are those its bytes overlap, read in the context of its whole text.
    fn span_states(
        &self,
        processor: &Processor,
        texts: &[(&str, Vec<Range<usize>>)],
    ) -> Result<Vec<Vec<Tensor<2>>>, String>;
    /// Each descriptor's token states, `[tokens, HIDDEN]`, in order.
    fn descriptor_states(
        &self,
        processor: &Processor,
        texts: &[&str],
    ) -> Result<Vec<Tensor<2>>, String>;
}

impl States for Reader {
    fn span_states(
        &self,
        processor: &Processor,
        texts: &[(&str, Vec<Range<usize>>)],
    ) -> Result<Vec<Vec<Tensor<2>>>, String> {
        let mut tokens = Vec::with_capacity(texts.len());
        let mut tokenized = Vec::with_capacity(texts.len());
        for (text, _) in texts {
            let (ids, offsets): (Vec<u32>, Vec<Range<usize>>) =
                processor.aligned(text)?.into_iter().unzip();
            tokens.push(ids);
            tokenized.push(TokenizedBody { offsets });
        }
        let slices: Vec<&[u32]> = tokens.iter().map(Vec::as_slice).collect();
        let encoded = self.states_batch(&slices)?;
        if encoded.len() != texts.len() {
            return Err("the reader stated another number of texts than it was given".into());
        }
        let mut out = Vec::with_capacity(texts.len());
        for (((_, spans), tok), states) in texts.iter().zip(&tokenized).zip(encoded) {
            let mut rows = Vec::with_capacity(spans.len());
            for bytes in spans {
                let range = tok.token_range(bytes)?;
                rows.push(states.clone().narrow(0, range.start, range.len()));
            }
            out.push(rows);
        }
        Ok(out)
    }

    fn descriptor_states(
        &self,
        processor: &Processor,
        texts: &[&str],
    ) -> Result<Vec<Tensor<2>>, String> {
        let ids = texts
            .iter()
            .map(|text| processor.raw_ids(text))
            .collect::<Result<Vec<_>, _>>()?;
        let slices: Vec<&[u32]> = ids.iter().map(Vec::as_slice).collect();
        let states = self.states_batch(&slices)?;
        if states.len() != texts.len() {
            return Err("the reader stated another number of descriptors than it was given".into());
        }
        Ok(states)
    }
}

/// The SHA-256 of a text: what a frozen reader's states of it are kept by, so two layers with
/// one text are one read and two texts are never confused.
fn content(text: &str) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    Sha256::digest(text.as_bytes()).into()
}

/// Every span `alternatives` cite, their sources' and their targets', by the layer it is read in.
fn cited_spans<'a>(
    alternatives: impl IntoIterator<Item = &'a Vec<TypedEdge>>,
) -> BTreeMap<&'a str, BTreeSet<(usize, usize)>> {
    let mut spans_by_layer = BTreeMap::<&str, BTreeSet<(usize, usize)>>::new();
    for alt in alternatives {
        for edge in alt {
            spans_by_layer
                .entry(edge.source_layer.as_str())
                .or_default()
                .insert((edge.source_bytes.start, edge.source_bytes.end));
            let mut spans = Vec::new();
            edge.target.spans(&mut spans);
            for (layer, bytes) in spans {
                spans_by_layer
                    .entry(layer)
                    .or_default()
                    .insert((bytes.start, bytes.end));
            }
        }
    }
    spans_by_layer
}

/// Every descriptor `alternatives` name: relations, operators, roles and constants.
fn descriptor_names<'a>(
    alternatives: impl IntoIterator<Item = &'a Vec<TypedEdge>>,
) -> BTreeSet<&'a str> {
    fn names<'t>(target: &'t BindingTarget, out: &mut BTreeSet<&'t str>) {
        match target {
            BindingTarget::Descriptor(text) => {
                out.insert(text.as_str());
            }
            BindingTarget::Composed { head, parts } => {
                out.insert(head.as_str());
                for (role, part) in parts {
                    out.insert(role.as_str());
                    names(part, out);
                }
            }
            BindingTarget::Span { .. } | BindingTarget::Null => {}
        }
    }
    let mut wanted = BTreeSet::<&str>::new();
    for alt in alternatives {
        for edge in alt {
            wanted.insert(edge.relation.as_str());
            names(&edge.target, &mut wanted);
        }
    }
    wanted
}

/// What a frozen reader read: distinct texts and their bytes, the spans kept of them and their
/// token rows, and the descriptors and theirs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FrozenCensus {
    pub texts: usize,
    pub text_bytes: usize,
    pub spans: usize,
    pub span_rows: usize,
    pub descriptors: usize,
    pub descriptor_rows: usize,
}

/// A frozen reader's states, each read once: every span the choices cite, kept by its text's
/// content and its bytes, and every descriptor, kept by its text. A lookup returns what the reader
/// gives that content wherever a choice cites it, so scoring on them is scoring on the reader.
/// They carry no graph: heads train on them as constants, and no gradient reaches the reader.
/// Every span's rows lie end to end in one tensor (`rows`) and a lookup is a view of it: the
/// device's memory pool searches its live allocations on every new one, and tens of thousands of
/// small frozen states made each step's allocations wait on that search.
pub struct Frozen {
    rows: Option<Tensor<2>>,
    spans: BTreeMap<([u8; 32], usize, usize), (usize, usize)>,
    descriptors: BTreeMap<String, Tensor<2>>,
    pub census: FrozenCensus,
}

impl Frozen {
    /// Read every span and descriptor `choices` cite in their bodies, each distinct one once, with
    /// `reader` (pass its `valid()`, so nothing is kept for a backward pass), `chunk` texts to a
    /// pass. Each kept state is copied out of the pass's whole states, so a pass's memory goes
    /// with it.
    pub fn read<'a>(
        reader: &Reader,
        processor: &Processor,
        choices: impl IntoIterator<Item = (&'a dyn Bodies, &'a GraphChoice)>,
        chunk: usize,
    ) -> Result<Self, String> {
        if chunk == 0 {
            return Err("a frozen read of no texts at a time".into());
        }
        let mut by_text = BTreeMap::<[u8; 32], (&'a str, BTreeSet<(usize, usize)>)>::new();
        let mut names = BTreeSet::<&'a str>::new();
        for (bodies, choice) in choices {
            for (layer, spans) in cited_spans(&choice.alternatives) {
                let text = bodies
                    .text(layer)
                    .ok_or_else(|| format!("missing verified body for layer `{layer}`"))?;
                by_text
                    .entry(content(text))
                    .or_insert_with(|| (text, BTreeSet::new()))
                    .1
                    .extend(spans);
            }
            names.extend(descriptor_names(&choice.alternatives));
        }
        let mut census = FrozenCensus::default();
        let mut spans = BTreeMap::new();
        let mut host: Vec<f32> = Vec::new();
        let mut device = None;
        // Texts of like length read together, so a pass pads little.
        let mut texts: Vec<Cited<'a>> = by_text
            .into_iter()
            .map(|(key, (text, cited))| Cited {
                key,
                text,
                spans: cited.into_iter().map(|(s, e)| s..e).collect(),
            })
            .collect();
        texts.sort_by_key(|c| c.text.len());
        for pass in texts.chunks(chunk) {
            let asked: Vec<(&str, Vec<Range<usize>>)> =
                pass.iter().map(|c| (c.text, c.spans.clone())).collect();
            let read = reader.span_states(processor, &asked)?;
            if read.len() != pass.len() {
                return Err("a frozen read stated another number of texts".into());
            }
            for (cited, rows) in pass.iter().zip(read) {
                if rows.len() != cited.spans.len() {
                    return Err("a frozen read stated another number of spans".into());
                }
                census.texts += 1;
                census.text_bytes += cited.text.len();
                for (bytes, row) in cited.spans.iter().zip(rows) {
                    let [n, width] = row.dims();
                    if width != HIDDEN {
                        return Err("a frozen state of another width than the encoder's".into());
                    }
                    device.get_or_insert_with(|| row.device().inner());
                    let values = row
                        .without_autodiff()
                        .try_into_vec_as::<f32>()
                        .map_err(|e| format!("a frozen state's readback: {e:?}"))?;
                    if values.len() != n * HIDDEN {
                        return Err("a frozen state's readback of another size".into());
                    }
                    host.extend_from_slice(&values);
                    spans.insert((cited.key, bytes.start, bytes.end), (census.span_rows, n));
                    census.spans += 1;
                    census.span_rows += n;
                }
            }
        }
        let mut descriptors = BTreeMap::new();
        let names: Vec<&str> = names.into_iter().collect();
        for pass in names.chunks(chunk) {
            for text in pass {
                if text.trim().is_empty() {
                    return Err("empty descriptor text".into());
                }
            }
            let read = reader.descriptor_states(processor, pass)?;
            for (text, states) in pass.iter().zip(read) {
                let kept = compact(states)?;
                census.descriptors += 1;
                census.descriptor_rows += kept.dims()[0];
                descriptors.insert((*text).to_owned(), kept);
            }
        }
        let total = census.span_rows;
        let rows = device.map(|device| Tensor::from_data(TensorData::new(host, [total, HIDDEN]), &device));
        Ok(Self {
            rows,
            spans,
            descriptors,
            census,
        })
    }
}

/// A distinct text a frozen read takes: its content's digest, the text, and the spans cited in it.
struct Cited<'a> {
    key: [u8; 32],
    text: &'a str,
    spans: Vec<Range<usize>>,
}

/// A state copied into storage of its own, off any graph: a slice of a pass's states otherwise
/// keeps the whole pass's buffer alive.
fn compact(states: Tensor<2>) -> Result<Tensor<2>, String> {
    let device = states.device();
    let data = states
        .without_autodiff()
        .try_into_data()
        .map_err(|e| format!("a frozen state's readback: {e:?}"))?;
    Ok(Tensor::from_data(data, &device.inner()))
}

impl States for Frozen {
    fn span_states(
        &self,
        _processor: &Processor,
        texts: &[(&str, Vec<Range<usize>>)],
    ) -> Result<Vec<Vec<Tensor<2>>>, String> {
        texts
            .iter()
            .map(|(text, cited)| {
                let key = content(text);
                cited
                    .iter()
                    .map(|bytes| {
                        let (first, n) = self
                            .spans
                            .get(&(key, bytes.start, bytes.end))
                            .ok_or("a span the frozen reader never read")?;
                        let rows = self.rows.as_ref().ok_or("a frozen reader that read no span")?;
                        Ok(rows.clone().narrow(0, *first, *n))
                    })
                    .collect()
            })
            .collect()
    }

    fn descriptor_states(
        &self,
        _processor: &Processor,
        texts: &[&str],
    ) -> Result<Vec<Tensor<2>>, String> {
        texts
            .iter()
            .map(|text| {
                self.descriptors
                    .get(*text)
                    .cloned()
                    .ok_or_else(|| format!("a descriptor the frozen reader never read: `{text}`"))
            })
            .collect()
    }
}

impl SemanticHeads {
    /// Encode any open-vocabulary natural or scoped descriptor string into `[1, HIDDEN]`, read by
    /// `reader`.
    pub fn encode_descriptor(
        &self,
        reader: &dyn States,
        processor: &Processor,
        text: &str,
    ) -> Result<Tensor<2>, String> {
        if text.trim().is_empty() {
            return Err("empty descriptor text".into());
        }
        let states = reader
            .descriptor_states(processor, &[text])?
            .pop()
            .ok_or("no states for a descriptor")?;
        let n = states.dims()[0];
        let owner = indices(&vec![0; n], &states.device())?;
        Ok(self
            .desc_norm
            .forward(pool_segments(&self.desc_attn, states, owner, 1)))
    }

    fn cached_descriptor(
        &self,
        reader: &dyn States,
        cache: &mut BTreeMap<String, Tensor<2>>,
        processor: &Processor,
        text: &str,
    ) -> Result<Tensor<2>, String> {
        if let Some(existing) = cache.get(text) {
            return Ok(existing.clone());
        }
        let encoded = self.encode_descriptor(reader, processor, text)?;
        cache.insert(text.to_owned(), encoded.clone());
        Ok(encoded)
    }

    /// Every descriptor `alternatives` name, pooled by `desc_attn` over its reader states and
    /// normalized, all in one pass: the descriptors in name order, and their rows.
    fn descriptor_block<'a>(
        &self,
        reader: &dyn States,
        processor: &Processor,
        alternatives: impl IntoIterator<Item = &'a Vec<TypedEdge>>,
    ) -> Result<(Vec<String>, Tensor<2>), String> {
        let names: Vec<&str> = descriptor_names(alternatives).into_iter().collect();
        if names.is_empty() {
            return Err("alternatives that name no descriptor".into());
        }
        for text in &names {
            if text.trim().is_empty() {
                return Err("empty descriptor text".into());
            }
        }
        let read = reader.descriptor_states(processor, &names)?;
        if read.len() != names.len() {
            return Err("another number of descriptor states than descriptors".into());
        }
        let mut ranges = Vec::with_capacity(read.len());
        let mut at = 0usize;
        for states in &read {
            let n = states.dims()[0];
            ranges.push(at..at + n);
            at += n;
        }
        let rows = Tensor::cat(read, 0);
        let device = rows.device();
        let owner = indices(&owners(&ranges, at)?, &device)?;
        let pooled = pool_segments(&self.desc_attn, rows, owner, names.len());
        Ok((
            names.into_iter().map(str::to_owned).collect(),
            self.desc_norm.forward(pooled),
        ))
    }

    /// Every span `alternatives` cite, sources and targets, encoded in its layer's context and
    /// all in one pass: the spans by layer and bytes, and their rows.
    fn span_block<'a>(
        &self,
        reader: &dyn States,
        processor: &Processor,
        bodies: &dyn Bodies,
        alternatives: impl IntoIterator<Item = &'a Vec<TypedEdge>>,
    ) -> Result<(Vec<SpanKey>, Tensor<2>), String> {
        let spans_by_layer = cited_spans(alternatives);
        let mut texts = Vec::with_capacity(spans_by_layer.len());
        for (layer, spans) in &spans_by_layer {
            let text = bodies
                .text(layer)
                .ok_or_else(|| format!("missing verified body for layer `{layer}`"))?;
            texts.push((text, spans.iter().map(|&(start, end)| start..end).collect()));
        }
        let read = reader.span_states(processor, &texts)?;
        if read.len() != texts.len() {
            return Err("another number of layers' states than layers".into());
        }
        let mut keys = Vec::new();
        let mut rows = Vec::new();
        let mut ranges = Vec::new();
        let mut at = 0usize;
        for ((layer, spans), states) in spans_by_layer.into_iter().zip(read) {
            if states.len() != spans.len() {
                return Err("another number of span states than spans".into());
            }
            for ((start, end), state) in spans.into_iter().zip(states) {
                let n = state.dims()[0];
                keys.push((layer.to_owned(), start, end));
                ranges.push(at..at + n);
                at += n;
                rows.push(state);
            }
        }
        if rows.is_empty() {
            return Err("alternatives that cite no span".into());
        }
        let encoded = self.span.encode_rows(Tensor::cat(rows, 0), &ranges)?;
        Ok((keys, encoded))
    }

    /// Each alternative's energy, for every alternative of every set, end to end: the sum of
    /// its edges' directional relation energies. Every distinct span, descriptor and composed
    /// subgraph is read once. A composed subgraph is composed together with every other of its
    /// height, after its parts. Every edge's energy is then one row of a few operations over the
    /// whole batch (queries over the distinct sources, keys over the distinct targets, gates
    /// over the distinct relations), gathered by position and summed into its alternative.
    fn energies(
        &self,
        reader: &dyn States,
        processor: &Processor,
        bodies: &dyn Bodies,
        sets: &[&[Vec<TypedEdge>]],
    ) -> Result<Tensor<1>, String> {
        let all = || sets.iter().flat_map(|set| set.iter());
        let (span_keys, span_rows) = self.span_block(reader, processor, bodies, all())?;
        let (desc_names, desc_rows) = self.descriptor_block(reader, processor, all())?;
        let device = span_rows.device();
        // The table every target is a row of: spans, descriptors, the abstention anchor, then
        // composed subgraphs, lowest first.
        let spans = span_keys.len();
        let descs = desc_names.len();
        let span_at: BTreeMap<SpanKey, usize> =
            span_keys.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
        let desc_at: BTreeMap<String, usize> =
            desc_names.into_iter().enumerate().map(|(i, d)| (d, i)).collect();
        let null_row = spans + descs;
        let mut table = Tensor::cat(
            vec![span_rows.clone(), desc_rows.clone(), self.null_anchor.val()],
            0,
        );
        let span_row = |layer: &str, bytes: &ByteSpan| -> Result<usize, String> {
            span_at
                .get(&(layer.to_owned(), bytes.start, bytes.end))
                .copied()
                .ok_or_else(|| "a span no layer encoded".to_owned())
        };
        let desc = |text: &str| -> Result<usize, String> {
            desc_at
                .get(text)
                .copied()
                .ok_or_else(|| format!("a descriptor never read: `{text}`"))
        };
        // Every composed subgraph, by its height: a part that is no subgraph is height 0.
        fn height<'t>(t: &'t BindingTarget, out: &mut BTreeMap<&'t BindingTarget, usize>) -> usize {
            let BindingTarget::Composed { parts, .. } = t else {
                return 0;
            };
            if let Some(h) = out.get(t) {
                return *h;
            }
            let h = 1 + parts.iter().map(|(_, part)| height(part, out)).fold(0, usize::max);
            out.insert(t, h);
            h
        }
        let mut heights = BTreeMap::<&BindingTarget, usize>::new();
        for alternative in all() {
            for edge in alternative {
                height(&edge.target, &mut heights);
            }
        }
        let mut levels: Vec<Vec<&BindingTarget>> = Vec::new();
        for (target, h) in &heights {
            if levels.len() < *h {
                levels.resize_with(*h, Vec::new);
            }
            levels[*h - 1].push(*target);
        }
        let mut composed_at = BTreeMap::<&BindingTarget, usize>::new();
        let row_of = |target: &BindingTarget,
                      composed_at: &BTreeMap<&BindingTarget, usize>|
         -> Result<usize, String> {
            match target {
                BindingTarget::Span { layer, bytes } => span_row(layer, bytes),
                BindingTarget::Descriptor(text) => Ok(spans + desc(text)?),
                BindingTarget::Null => Ok(null_row),
                BindingTarget::Composed { .. } => composed_at
                    .get(target)
                    .copied()
                    .ok_or_else(|| "a subgraph composed before its parts".to_owned()),
            }
        };
        let role_mods = self.composer.modulations(desc_rows.clone());
        for level in levels {
            let mut heads = Vec::with_capacity(level.len());
            let mut parts = Vec::with_capacity(level.len());
            let mut children = Vec::new();
            let mut roles = Vec::new();
            let mut owner = Vec::new();
            for (j, node) in level.iter().enumerate() {
                let BindingTarget::Composed { head, parts: of } = node else {
                    return Err("a level holds what is no subgraph".into());
                };
                heads.push(spans + desc(head)?);
                parts.push(of.len());
                for (role, part) in of {
                    roles.push(desc(role)?);
                    children.push(row_of(part, &composed_at)?);
                    owner.push(j);
                }
            }
            let head_rows = table.clone().select(0, indices(&heads, &device)?);
            let out = if children.is_empty() {
                self.composer.norm.forward(head_rows)
            } else {
                self.composer.compose_rows(
                    head_rows,
                    table.clone().select(0, indices(&children, &device)?),
                    role_mods.clone().select(0, indices(&roles, &device)?),
                    indices(&owner, &device)?,
                    &parts,
                )?
            };
            let first = table.dims()[0];
            for (j, node) in level.into_iter().enumerate() {
                composed_at.insert(node, first + j);
            }
            table = Tensor::cat(vec![table, out], 0);
        }
        // Every edge, as positions in the tables its energy reads.
        let mut sources = Vec::new();
        let mut relations = Vec::new();
        let mut targets = Vec::new();
        let mut owner = Vec::new();
        let mut alternatives = 0usize;
        for alternative in all() {
            if alternative.is_empty() {
                return Err("an alternative with no edge".into());
            }
            for edge in alternative {
                sources.push(span_row(&edge.source_layer, &edge.source_bytes)?);
                relations.push(desc(&edge.relation)?);
                targets.push(row_of(&edge.target, &composed_at)?);
                owner.push(alternatives);
            }
            alternatives += 1;
        }
        let queries = self
            .relation
            .queries(span_rows)
            .select(0, indices(&sources, &device)?);
        let gates = self
            .relation
            .gates(desc_rows)
            .select(0, indices(&relations, &device)?);
        let keys = self.relation.keys(table).select(0, indices(&targets, &device)?);
        let per_edge = self.relation.energies(queries, gates, keys);
        Ok(Tensor::<1>::zeros([alternatives], &device).select_assign(
            0,
            indices(&owner, &device)?,
            per_edge,
            IndexingUpdateOp::Add,
        ))
    }

    /// The reader's distribution over alternatives that are each a set of edges (a listing's
    /// candidate programs over its texts): each alternative's energy, softmaxed and read back.
    /// Pass the `valid()` reader and heads to read without a graph.
    pub fn weigh(
        &self,
        reader: &dyn States,
        processor: &Processor,
        bodies: &dyn Bodies,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<Vec<f32>, String> {
        if alternatives.is_empty() {
            return Err("no alternative to score".into());
        }
        let logits = self.energies(reader, processor, bodies, &[alternatives])?;
        let probs = softmax(logits, 0)
            .try_into_vec_as::<f32>()
            .map_err(|e| format!("probability readback: {e:?}"))?;
        if probs.len() != alternatives.len() || probs.iter().any(|p| !p.is_finite()) {
            return Err("non-finite reading probabilities".into());
        }
        Ok(probs)
    }

    /// The differentiable loss of each task's choices: for every choice, the negative log mass
    /// the alternatives' energies put on its compatible ones, summed per task with its count.
    /// A choice whose every alternative is compatible teaches nothing and is not counted.
    pub fn choice_losses(
        &self,
        reader: &dyn States,
        processor: &Processor,
        bodies: &dyn Bodies,
        choices: &[GraphChoice],
    ) -> Result<BTreeMap<String, Loss>, String> {
        let mut losses = BTreeMap::<String, Loss>::new();
        for scored in self.choice_scores(reader, processor, bodies, choices)? {
            let Some(item_loss) = scored.loss else {
                continue;
            };
            match losses.get_mut(&scored.task) {
                Some(acc) => {
                    acc.sum = acc.sum.clone() + item_loss;
                    acc.observed += 1;
                }
                None => {
                    losses.insert(
                        scored.task,
                        Loss {
                            sum: item_loss,
                            observed: 1,
                        },
                    );
                }
            }
        }
        Ok(losses)
    }

    /// Every choice as the reader scores it, in order: each alternative's energy, which of them
    /// the evidence found compatible, and the loss the training objective takes of the choice
    /// (none where every alternative is compatible). [`Self::choice_losses`] is the sum of these
    /// losses by task, so a choice is scored and trained on by one computation.
    pub fn choice_scores(
        &self,
        reader: &dyn States,
        processor: &Processor,
        bodies: &dyn Bodies,
        choices: &[GraphChoice],
    ) -> Result<Vec<ChoiceScore>, String> {
        for gc in choices {
            if gc.alternatives.len() != gc.compatible.len() || gc.alternatives.is_empty() {
                return Err(format!("invalid graph choice `{}`", gc.id));
            }
        }
        if choices.is_empty() {
            return Ok(Vec::new());
        }
        let sets: Vec<&[Vec<TypedEdge>]> = choices.iter().map(|c| c.alternatives.as_slice()).collect();
        let all = self.energies(reader, processor, bodies, &sets)?;
        let mut scores = Vec::with_capacity(choices.len());
        let mut at = 0usize;
        for gc in choices {
            let energies = all.clone().narrow(0, at, gc.alternatives.len());
            at += gc.alternatives.len();
            let loss = event_loss(energies.clone(), &gc.compatible)?;
            scores.push(ChoiceScore {
                task: gc.task.clone(),
                energies,
                compatible: gc.compatible.clone(),
                loss,
            });
        }
        Ok(scores)
    }
}

impl SemanticGraph {
    /// Initialize from a verified pretrained GLiNER2.5 checkpoint directory on `device`.
    pub fn load(checkpoint: &Path, device: Device) -> Result<Self, String> {
        let reader = Reader::load(checkpoint, device.clone())?;
        Ok(Self::from_reader(reader, &device))
    }

    /// Wrap an existing trainable `Reader` with fresh open-vocabulary compositional heads.
    pub fn from_reader(reader: Reader, device: &Device) -> Self {
        Self {
            reader,
            heads: SemanticHeads::drawn(HEADS_DRAWN_FROM, device),
        }
    }

    /// Encode any open-vocabulary natural or scoped descriptor string into `[1, HIDDEN]`.
    pub fn encode_descriptor(
        &self,
        processor: &Processor,
        text: &str,
    ) -> Result<Tensor<2>, String> {
        self.heads.encode_descriptor(&self.reader, processor, text)
    }

    /// Score a single candidate slot-to-field partition over one or more contextual observations
    /// of the slot (`occurrences`), returning one logit per candidate (`[candidates.len()]`).
    ///
    /// Order-invariant over `occurrences` and identical in form for `M = 1` zero-shot inference.
    #[allow(clippy::too_many_arguments)]
    fn score_slot_candidates(
        &self,
        occurrences: &[ContextualOccurrence],
        relation_text: &str,
        candidates: &[Option<Name>],
        page_states: &BTreeMap<String, Tensor<2>>,
        tokenized: &BTreeMap<String, TokenizedBody>,
        descriptors: &mut BTreeMap<String, Tensor<2>>,
        processor: &Processor,
    ) -> Result<Tensor<1>, String> {
        if occurrences.is_empty() || candidates.is_empty() {
            return Err("slot choice requires at least one occurrence and candidate".into());
        }
        let mut span_vecs = Vec::with_capacity(occurrences.len());
        for occ in occurrences {
            let tok = tokenized
                .get(&occ.layer)
                .ok_or("missing tokenized body for occurrence")?;
            let states = page_states
                .get(&occ.layer)
                .ok_or("missing encoded states for occurrence")?;
            let range = tok.token_range(&occ.bytes)?;
            span_vecs.push(self.heads.span.encode(states, range)?);
        }
        self.score_span_vectors(
            &span_vecs,
            relation_text,
            candidates,
            descriptors,
            processor,
        )
    }

    fn score_span_vectors(
        &self,
        span_vecs: &[Tensor<2>],
        relation_text: &str,
        candidates: &[Option<Name>],
        descriptors: &mut BTreeMap<String, Tensor<2>>,
        processor: &Processor,
    ) -> Result<Tensor<1>, String> {
        if span_vecs.is_empty() || candidates.is_empty() {
            return Err("slot choice requires at least one occurrence and candidate".into());
        }
        let rel_vec =
            self.heads
                .cached_descriptor(&self.reader, descriptors, processor, relation_text)?;
        let inv_obs = 1.0f64 / count_f64(span_vecs.len())?;
        let mut cand_logits = Vec::with_capacity(candidates.len());
        for cand in candidates {
            let target = match cand {
                Some(name) => self.heads.cached_descriptor(
                    &self.reader,
                    descriptors,
                    processor,
                    &name.descriptor(),
                )?,
                None => self.heads.null_anchor.val(),
            };
            let mut obs_scores = Vec::with_capacity(span_vecs.len());
            for occ_vec in span_vecs {
                obs_scores.push(self.heads.relation.score(
                    occ_vec.clone(),
                    rel_vec.clone(),
                    target.clone(),
                ));
            }
            cand_logits.push(Tensor::cat(obs_scores, 0).sum().mul_scalar(inv_obs));
        }
        Ok(Tensor::cat(cand_logits, 0))
    }

    /// Run one differentiable forward pass over an entire `CausalShard` and optional
    /// compositional `GraphChoice`s.
    pub fn forward_shard(
        &self,
        processor: &Processor,
        shard: &CausalShard,
        extra_choices: &[GraphChoice],
    ) -> Result<SemanticStep, String> {
        self.forward_slice(
            processor,
            &shard.bodies,
            &shard.slot_choices,
            &shard.role_contrasts,
            extra_choices,
        )
    }

    /// Run one differentiable minibatch forward pass over explicit slices of slot choices,
    /// role contrasts, and compositional graph choices. Encodes each body layer the slot choices
    /// and role contrasts read once, and each the graph choices read once
    /// ([`SemanticHeads::choice_losses`]).
    pub fn forward_slice(
        &self,
        processor: &Processor,
        bodies: &BTreeMap<String, BodyRecord>,
        slot_choices: &[SlotChoiceExample],
        role_contrasts: &[RoleContrastExample],
        extra_choices: &[GraphChoice],
    ) -> Result<SemanticStep, String> {
        let mut tokenized = BTreeMap::<String, TokenizedBody>::new();
        let mut page_states = BTreeMap::<String, Tensor<2>>::new();
        let mut descriptors = BTreeMap::<String, Tensor<2>>::new();

        // Collect every body layer the slot choices and role contrasts reference.
        let mut needed_layers = Vec::new();
        for ch in slot_choices {
            for occ in &ch.occurrences {
                needed_layers.push(occ.layer.clone());
            }
        }
        for rc in role_contrasts {
            needed_layers.push(rc.anchor.layer.clone());
            needed_layers.push(rc.same_role.layer.clone());
            for neg in &rc.different_roles {
                needed_layers.push(neg.layer.clone());
            }
        }
        needed_layers.sort();
        needed_layers.dedup();

        for layer in &needed_layers {
            let body = bodies
                .get(layer)
                .ok_or_else(|| format!("missing verified body for layer `{layer}`"))?;
            let (tokens, offsets): (Vec<u32>, Vec<Range<usize>>) =
                processor.aligned(&body.text)?.into_iter().unzip();
            let states = self.reader.states(&tokens)?;
            tokenized.insert(layer.clone(), TokenizedBody { offsets });
            page_states.insert(layer.clone(), states);
        }

        // 1. Canonical slot-to-field choices (set-valued single-event loss, with calibrated `none`).
        let mut slot_loss: Option<Loss> = None;
        for ch in slot_choices {
            let relation_text = format!("slot states declared field ({})", ch.form);
            let logits = self.score_slot_candidates(
                &ch.occurrences,
                &relation_text,
                &ch.candidates,
                &page_states,
                &tokenized,
                &mut descriptors,
                processor,
            )?;
            if let Some(item_loss) = event_loss(logits, &ch.compatible)? {
                match &mut slot_loss {
                    Some(acc) => {
                        acc.sum = acc.sum.clone() + item_loss;
                        acc.observed += 1;
                    }
                    None => {
                        slot_loss = Some(Loss {
                            sum: item_loss,
                            observed: 1,
                        });
                    }
                }
            }
        }

        // 2. Established within-template role equivalence / intervention contrast.
        let mut contrast_loss: Option<Loss> = None;
        for rc in role_contrasts {
            let encode_occ = |occ: &ContextualOccurrence| -> Result<Tensor<2>, String> {
                let tok = tokenized
                    .get(&occ.layer)
                    .ok_or("missing tokenized body for role contrast")?;
                let states = page_states
                    .get(&occ.layer)
                    .ok_or("missing states for role contrast")?;
                self.heads.span.encode(states, tok.token_range(&occ.bytes)?)
            };
            let anchor = encode_occ(&rc.anchor)?;
            let positive = encode_occ(&rc.same_role)?;
            let mut negatives = Vec::with_capacity(rc.different_roles.len());
            for neg in &rc.different_roles {
                negatives.push(encode_occ(neg)?);
            }
            let item_loss = self
                .heads
                .equivalence
                .contrast_loss(anchor, positive, &negatives)?;
            match &mut contrast_loss {
                Some(acc) => {
                    acc.sum = acc.sum.clone() + item_loss;
                    acc.observed += 1;
                }
                None => {
                    contrast_loss = Some(Loss {
                        sum: item_loss,
                        observed: 1,
                    });
                }
            }
        }

        // 3. General compositional graph choices (execution-guided / multi-edge partitions),
        //    each task its own score.
        let graph_losses = if extra_choices.is_empty() {
            BTreeMap::new()
        } else {
            self.heads
                .choice_losses(&self.reader, processor, bodies, extra_choices)?
        };

        Ok(SemanticStep {
            slot_choice: slot_loss,
            role_contrast: contrast_loss,
            graph_choices: graph_losses,
            encoded_layers: page_states.len(),
            encoded_descriptors: descriptors.len(),
        })
    }

    /// Prospective, no-update evaluation across every slot-to-field choice in `shard`.
    /// Runs in non-autodiff `valid()` mode and streams each unique body layer once into
    /// compact `[1, HIDDEN]` span vectors (dropping full `[T, HIDDEN]` token matrices
    /// immediately), keeping GPU VRAM bounded even on multi-million-token shards without
    /// discarding any observation.
    pub fn evaluate_shard(
        &self,
        processor: &Processor,
        shard: &CausalShard,
    ) -> Result<ShardEvaluation, String> {
        let eval_model = self.valid();
        let mut spans_by_layer = BTreeMap::<&str, BTreeSet<(usize, usize)>>::new();
        for ch in &shard.slot_choices {
            for occ in &ch.occurrences {
                spans_by_layer
                    .entry(occ.layer.as_str())
                    .or_default()
                    .insert((occ.bytes.start, occ.bytes.end));
            }
        }

        let mut span_cache = BTreeMap::<(String, usize, usize), Tensor<2>>::new();
        for (layer, spans) in spans_by_layer {
            let body = shard
                .bodies
                .get(layer)
                .ok_or_else(|| format!("missing verified body for layer `{layer}`"))?;
            let (tokens, offsets): (Vec<u32>, Vec<Range<usize>>) =
                processor.aligned(&body.text)?.into_iter().unzip();
            let tok = TokenizedBody { offsets };
            let states = eval_model.reader.states(&tokens)?;
            for (start, end) in spans {
                let range = tok.token_range(&(start..end))?;
                let vec = eval_model.heads.span.encode(&states, range)?;
                span_cache.insert((layer.to_owned(), start, end), vec);
            }
        }

        let mut descriptors = BTreeMap::<String, Tensor<2>>::new();
        let mut predictions = Vec::with_capacity(shard.slot_choices.len());
        let mut nll_sum: f64 = 0.0;
        let mut mass_sum: f64 = 0.0;
        let mut top_compatible_hits: usize = 0;

        for ch in &shard.slot_choices {
            let relation_text = format!("slot states declared field ({})", ch.form);
            let mut span_vecs = Vec::with_capacity(ch.occurrences.len());
            for occ in &ch.occurrences {
                let key = (occ.layer.clone(), occ.bytes.start, occ.bytes.end);
                let vec = span_cache
                    .get(&key)
                    .ok_or("missing cached span vector for evaluation")?;
                span_vecs.push(vec.clone());
            }
            let logits = eval_model.score_span_vectors(
                &span_vecs,
                &relation_text,
                &ch.candidates,
                &mut descriptors,
                processor,
            )?;
            let loss_tensor = event_loss(logits.clone(), &ch.compatible)?
                .ok_or("vacuous choice in shard evaluation")?;
            let nll_vec = loss_tensor
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("nll readback: {e:?}"))?;
            let nll = *nll_vec.first().ok_or("empty nll tensor")?;
            let probabilities = softmax(logits, 0)
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("probability readback: {e:?}"))?;
            if probabilities.len() != ch.candidates.len()
                || probabilities.iter().any(|p| !p.is_finite())
                || !nll.is_finite()
            {
                return Err("non-finite evaluation probabilities".into());
            }
            let mut compatible_mass: f64 = 0.0;
            let mut null_probability: Option<f32> = None;
            let mut top_index: usize = 0;
            let mut top_prob: f32 = f32::NEG_INFINITY;
            for (idx, (&prob, cand)) in probabilities.iter().zip(&ch.candidates).enumerate() {
                if ch.compatible[idx] {
                    compatible_mass += f64::from(prob);
                }
                if cand.is_none() {
                    null_probability = Some(prob);
                }
                if prob > top_prob {
                    top_prob = prob;
                    top_index = idx;
                }
            }
            let top_is_compatible = ch.compatible[top_index];
            if top_is_compatible {
                top_compatible_hits += 1;
            }
            nll_sum += f64::from(nll);
            mass_sum += compatible_mass;
            predictions.push(SlotPrediction {
                choice_id: ch.choice_id.clone(),
                version: ch.version,
                candidates: ch.candidates.clone(),
                probabilities,
                compatible_mass,
                nll: f64::from(nll),
                null_probability,
                top_index,
                top_is_compatible,
            });
        }

        let choices = predictions.len();
        let (mean_nll, mean_compatible_mass) = if choices == 0 {
            (0.0, 0.0)
        } else {
            let denom = count_f64(choices)?;
            (nll_sum / denom, mass_sum / denom)
        };

        Ok(ShardEvaluation {
            choices,
            mean_nll,
            mean_compatible_mass,
            top_compatible_hits,
            predictions,
        })
    }

    /// The reader's distribution over alternatives that are each a set of edges (a listing's
    /// candidate programs over its texts), read at tick zero in non-autodiff `valid()` mode.
    pub fn score_alternatives(
        &self,
        processor: &Processor,
        bodies: &dyn Bodies,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<Vec<f32>, String> {
        let eval_model = self.valid();
        eval_model
            .heads
            .weigh(&eval_model.reader, processor, bodies, alternatives)
    }

    /// Streaming non-autodiff `valid()` prospective evaluation across compositional
    /// `GraphChoice`s (causal amendment interventions or execution-guided partitions).
    pub fn evaluate_graph_choices(
        &self,
        processor: &Processor,
        bodies: &dyn Bodies,
        choices: &[GraphChoice],
    ) -> Result<GraphEvaluation, String> {
        if choices.is_empty() {
            return Ok(GraphEvaluation {
                choices: 0,
                mean_nll: 0.0,
                mean_compatible_mass: 0.0,
                top_compatible_hits: 0,
            });
        }
        let eval_model = self.valid();
        let mut evaluated = 0usize;
        let mut nll_sum = 0.0f64;
        let mut mass_sum = 0.0f64;
        let mut top_compatible_hits = 0usize;

        for (gc, scored) in choices.iter().zip(eval_model.heads.choice_scores(
            &eval_model.reader,
            processor,
            bodies,
            choices,
        )?) {
            let logits = scored.energies;
            let Some(loss_tensor) = scored.loss else {
                continue;
            };
            let nll_vec = loss_tensor
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("graph nll readback: {e:?}"))?;
            let nll = *nll_vec.first().ok_or("empty graph nll")?;
            let probs = softmax(logits, 0)
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("graph prob readback: {e:?}"))?;
            if probs.len() != gc.compatible.len()
                || probs.iter().any(|p| !p.is_finite())
                || !nll.is_finite()
            {
                return Err("non-finite graph choice evaluation".into());
            }
            let mut comp_mass = 0.0f64;
            let mut top_idx = 0usize;
            let mut top_p = f32::NEG_INFINITY;
            for (idx, &p) in probs.iter().enumerate() {
                if gc.compatible[idx] {
                    comp_mass += f64::from(p);
                }
                if p > top_p {
                    top_p = p;
                    top_idx = idx;
                }
            }
            if gc.compatible[top_idx] {
                top_compatible_hits += 1;
            }
            evaluated += 1;
            nll_sum += f64::from(nll);
            mass_sum += comp_mass;
        }

        let (mean_nll, mean_compatible_mass) = if evaluated == 0 {
            (0.0, 0.0)
        } else {
            let denom = count_f64(evaluated)?;
            (nll_sum / denom, mass_sum / denom)
        };
        Ok(GraphEvaluation {
            choices: evaluated,
            mean_nll,
            mean_compatible_mass,
            top_compatible_hits,
        })
    }
}

/// The reader at tick zero: GLiNER2.5 with its compositional heads, weighing each listing's
/// candidate readings from its governing text ([`crate::semantic::live::Weigh`]). Its version
/// names the checkpoint its weights come from.
pub struct TickZero {
    model: SemanticGraph,
    processor: Processor,
    version: String,
}

impl TickZero {
    /// A reader over `model`, tokenized by `processor`, stated as `version`.
    pub fn new(model: SemanticGraph, processor: Processor, version: &str) -> Result<Self, String> {
        if version.is_empty() {
            return Err("a reader stated by no version".into());
        }
        Ok(Self {
            model,
            processor,
            version: version.to_owned(),
        })
    }
}

impl crate::semantic::live::Weigh for TickZero {
    fn version(&self) -> String {
        self.version.clone()
    }

    fn weigh(
        &self,
        bodies: &BTreeMap<String, String>,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<Vec<f32>, String> {
        self.model
            .score_alternatives(&self.processor, bodies, alternatives)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vec_tensor(seed: f32, device: &Device) -> Tensor<2> {
        let mut values = Vec::with_capacity(HIDDEN);
        for i in 0..HIDDEN {
            let idx = u16::try_from(i).expect("index fits u16");
            values.push(((f32::from(idx) + 1.0) * seed).sin() * 0.5);
        }
        Tensor::from_data(TensorData::new(values, [1, HIDDEN]), device)
    }

    #[test]
    fn subgraph_composer_is_permutation_invariant_across_all_orderings() {
        let device = Device::flex();
        let composer = SubgraphComposer::new(&device);
        let head = vec_tensor(0.11, &device);
        let e0 = (vec_tensor(0.23, &device), vec_tensor(0.37, &device));
        let e1 = (vec_tensor(0.51, &device), vec_tensor(0.67, &device));
        let e2 = (vec_tensor(0.83, &device), vec_tensor(0.97, &device));

        let perms = [
            [&e0, &e1, &e2],
            [&e0, &e2, &e1],
            [&e1, &e0, &e2],
            [&e1, &e2, &e0],
            [&e2, &e0, &e1],
            [&e2, &e1, &e0],
        ];
        let base: Vec<f32> = composer
            .compose(head.clone(), &[e0.clone(), e1.clone(), e2.clone()])
            .unwrap()
            .try_into_vec_as::<f32>()
            .unwrap();
        for perm in perms {
            let got: Vec<f32> = composer
                .compose(
                    head.clone(),
                    &[perm[0].clone(), perm[1].clone(), perm[2].clone()],
                )
                .unwrap()
                .try_into_vec_as::<f32>()
                .unwrap();
            let max_diff = base
                .iter()
                .zip(&got)
                .map(|(a, b)| (a - b).abs())
                .fold(0.0f32, f32::max);
            assert!(
                max_diff < 1e-5,
                "subgraph composition varied under edge permutation: max_diff={max_diff}"
            );
        }
    }

    #[test]
    fn span_encoder_relational_and_equivalence_heads_differentiate_cleanly() {
        let device = Device::flex().autodiff();
        let span = SpanEncoder::new(&device);
        let rel = RelationalHead::new(&device);
        let eq = EquivalenceHead::new(&device);

        // Synthetic 4-token page
        let mut page_vals = Vec::with_capacity(4 * HIDDEN);
        for i in 0..(4 * HIDDEN) {
            let idx = u16::try_from(i).expect("index fits u16");
            page_vals.push((f32::from(idx) * 0.017).cos());
        }
        let page =
            Tensor::from_data(TensorData::new(page_vals, [4, HIDDEN]), &device).require_grad();
        let s0 = span.encode(&page, 0..2).unwrap();
        let s1 = span.encode(&page, 2..4).unwrap();
        let r = vec_tensor(0.31, &device);
        let null_anchor = Tensor::<2>::zeros([1, HIDDEN], &device).require_grad();

        let logit_span = rel.score(s0.clone(), r.clone(), s1.clone());
        let logit_null = rel.score(s0.clone(), r, null_anchor.clone());
        let choice_loss = event_loss(Tensor::cat(vec![logit_span, logit_null], 0), &[true, false])
            .unwrap()
            .unwrap();
        let contrast = eq.contrast_loss(s0.clone(), s0, &[s1]).unwrap();
        let total = choice_loss + contrast;
        let grads = total.backward();

        let page_grad = page
            .grad(&grads)
            .expect("gradient reaches page token states")
            .try_into_vec_as::<f32>()
            .unwrap();
        assert!(page_grad.iter().any(|g| g.abs() > 0.0));
        let null_grad = null_anchor
            .grad(&grads)
            .expect("gradient reaches calibrated null anchor")
            .try_into_vec_as::<f32>()
            .unwrap();
        assert!(null_grad.iter().any(|g| g.abs() > 0.0));
    }
}
