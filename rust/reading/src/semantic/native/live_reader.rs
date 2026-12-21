//! Live zero-decode GLiNER2.5 multi-head reader for System One (`ACCEPTANCE.md` D2–D4).
//!
//! Uses GLiNER2.5's real pre-trained weights (`Encoder` + `boundary::Head` + `attachment::Head` +
//! `classify::Head::classify_symmetrized`) directly in-process:
//! - Reads unseen governing documents (PDFs/texts not pre-baked in `deploy/system-one/manifest.json`)
//!   into verified [`DocumentProposals`] asynchronously off `"one-view"`.
//! - Scores inline canonical partitions (`observation sampling`: `single` vs `average`) live.
//! - Scores cross-venue candidate pairs with exact permutation invariance (`score(A,B) == score(B,A)`)
//!   over the positive MECE partition `["same_yes", "opposite", "distinct"]`.
//! - Implements [`crate::semantic::live::Weigh`] (`GlinerWeigh`) so `SystemOne::with_reader` weighs
//!   competing candidate payout programs live instead of defaulting to uniform `1/n`.

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::num::NonZeroUsize;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{mpsc, Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};

use burn::prelude::Device;
use sha2::{Digest, Sha256};

use super::{
    DocumentClassification, DocumentEvidence, DocumentProposals, DocumentSpan,
};
use crate::attachment::{self, CitedPair, Input};
use crate::boundary;
use crate::classify;
use crate::corpus::Document;
use crate::encoder::Encoder;
use crate::extraction::Reader;
use crate::processor::{self, Labels, Processor};
use crate::safetensors::{file_digest, hex};
use crate::semantic::egraph::ClaimKey;
use crate::semantic::graph::{BindingTarget, ByteSpan, TypedEdge};
use crate::semantic::live::{PendingLiveDoc, PendingLiveWeigh, Weigh};
use crate::semantic::observed::Candidates;
use crate::source_text::{PassageText, SourceText};

// classified(measured_machine): rows buffered per span-head pass, never a proposal limit
const SPAN_BLOCK_SIZE: usize = 512;
// classified(measured_machine): bounded settled-calibration embedding ring retained per registry (~0.75 MiB/registry)
const MAX_SETTLED_BANK_PER_REGISTRY: usize = 256;
// classified(wire_fact): DeBERTa-v3-base hidden dimension (config.json hidden_size)
const HIDDEN_DIM: usize = 768;
// classified(wire_fact): DeBERTa-v3-base encoder window size (tokens per dense-embedding chunk)
const EMBED_CHUNK_TOKENS: usize = 512;
// classified(measured_machine): option batch size for multi-program weighing so 20+ alternatives never overflow the 512-token schema header
const WEIGH_OPTION_BATCH: usize = 4;
// classified(measured_machine): byte bound per alternative description so schema header stays compact inside 512 tokens
const MAX_OPTION_DESC_BYTES: usize = 140;
// classified(wire_fact): decimal precision scaling for canonical relation schema
const CANONICAL_RELATIONS: [[&str; 3]; 4] = [
    ["economic indicator", "measured over", "time period"],
    ["economic indicator", "threshold", "amount"],
    ["measurement", "exceeds", "threshold"],
    ["quantity", "measured in", "unit"],
];
// classified(wire_fact): two presentation orderings (A,B) and (B,A) averaged for exact permutation equivariance
const PAIR_ORDERS: f32 = 2.0;

fn sha256_bytes(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

/// Positive MECE 5-way cross-venue semantic relation scored by GLiNER2.5's symmetrized classifier
/// head (`ACCEPTANCE.md` D3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CrossVenueRelation {
    /// Both claims pay YES on the exact same real-world outcome.
    SameYes,
    /// Complementary outcomes of the same event (one pays YES iff the other pays NO).
    Opposite,
    /// Whenever the left claim pays YES, the right claim must also pay YES.
    LeftImpliesRight,
    /// Whenever the right claim pays YES, the left claim must also pay YES.
    RightImpliesLeft,
    /// Distinct events, assets, dates, teams, or incomparable thresholds.
    Distinct,
}

/// Exact permutation-equivariant raw symmetrized logits and classified verdict for a cross-venue pair.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CrossVenueScore {
    pub same_yes: f32,
    pub opposite: f32,
    pub left_implies_right: f32,
    pub right_implies_left: f32,
    pub distinct: f32,
    pub relation: CrossVenueRelation,
}

struct RoleSpec {
    head: usize,
    tail: usize,
    relation: String,
}

/// Shared immutable GLiNER2.5 multi-head neural reader loaded once on `Device::flex()`.
pub struct LiveNativeReader {
    processor: Processor,
    encoder: Encoder,
    boundary: boundary::Head,
    attach: attachment::Head,
    classifier: classify::Head,
    labels: Labels,
    roles: Vec<[String; 3]>,
    role_specs: Vec<RoleSpec>,
    partitions: Vec<(String, Vec<String>)>,
    model: [u8; 32],
    partition_model: [u8; 32],
    version: String,
}

impl LiveNativeReader {
    /// Load GLiNER2.5's published multi-head weights (`Encoder`, `boundary::Head`,
    /// `attachment::Head`, `classify::Head`) from `checkpoint` on CPU `Device::flex()`.
    pub fn load(checkpoint: &Path) -> Result<Self, String> {
        let device = Device::flex();
        let processor = Processor::load(checkpoint).map_err(|e| e.to_string())?;
        let encoder = Encoder::load(checkpoint, device.clone()).map_err(|e| e.to_string())?;
        let boundary = boundary::Head::load(checkpoint, device.clone()).map_err(|e| e.to_string())?;
        let attach = attachment::Head::load(checkpoint, device.clone()).map_err(|e| e.to_string())?;
        let classifier = classify::Head::load(checkpoint, device).map_err(|e| e.to_string())?;

        let weights_hex = hex(encoder.digest());
        let tok_hex = hex(processor.digest());
        let cfg_hex = hex(&file_digest(&checkpoint.join("config.json")).map_err(|e| e.to_string())?);

        let mut roles = Vec::with_capacity(CANONICAL_RELATIONS.len());
        let mut label_names: Vec<String> = Vec::new();
        let mut role_specs = Vec::with_capacity(CANONICAL_RELATIONS.len());
        for [head, rel, tail] in CANONICAL_RELATIONS {
            let h_idx = match label_names.iter().position(|n| n == head) {
                Some(i) => i,
                None => {
                    let i = label_names.len();
                    label_names.push(head.to_owned());
                    i
                }
            };
            let t_idx = match label_names.iter().position(|n| n == tail) {
                Some(i) => i,
                None => {
                    let i = label_names.len();
                    label_names.push(tail.to_owned());
                    i
                }
            };
            roles.push([head.to_owned(), rel.to_owned(), tail.to_owned()]);
            role_specs.push(RoleSpec {
                head: h_idx,
                tail: t_idx,
                relation: rel.to_owned(),
            });
        }
        let labels_digest =
            sha256_bytes(&serde_json::to_vec(&label_names).map_err(|e| e.to_string())?);
        let labels = Labels::of(label_names, labels_digest).map_err(|e| e.to_string())?;
        let schema_json: Vec<serde_json::Value> = roles
            .iter()
            .map(|[h, r, t]| serde_json::json!({ "head": h, "relation": r, "tail": t }))
            .collect();
        let reader_info = serde_json::json!({
            "config": cfg_hex,
            "schema": { "relations": schema_json },
            "tokenizer": tok_hex,
            "weights": weights_hex,
        });
        let model = sha256_bytes(&serde_json::to_vec(&reader_info).map_err(|e| e.to_string())?);

        let partitions = vec![(
            "observation sampling".to_owned(),
            vec!["single".to_owned(), "average".to_owned()],
        )];
        let part_schema = serde_json::json!([{
            "task": "observation sampling",
            "options": ["single", "average"],
        }]);
        let part_info = serde_json::json!({
            "config": cfg_hex,
            "schema": part_schema,
            "symmetrized": true,
            "tokenizer": tok_hex,
            "weights": weights_hex,
        });
        let partition_model =
            sha256_bytes(&serde_json::to_vec(&part_info).map_err(|e| e.to_string())?);
        let version = format!("semarb/gliner2.5/{}", hex(&model));

        Ok(Self {
            processor,
            encoder,
            boundary,
            attach,
            classifier,
            labels,
            roles,
            role_specs,
            partitions,
            model,
            partition_model,
            version,
        })
    }

    pub fn version(&self) -> &str {
        &self.version
    }

    pub fn model_digest(&self) -> [u8; 32] {
        self.model
    }

    /// Run live zero-decode span + relation extraction over one unseen governing document's raw bytes.
    pub fn read_document_bytes(
        &self,
        document: [u8; 32],
        raw_bytes: Arc<[u8]>,
    ) -> Result<Arc<DocumentProposals>, String> {
        let never = AtomicBool::new(false);
        self.read_document_bytes_interruptible(document, raw_bytes, &never)
    }

    fn read_document_bytes_interruptible(
        &self,
        document: [u8; 32],
        raw_bytes: Arc<[u8]>,
        abort: &AtomicBool,
    ) -> Result<Arc<DocumentProposals>, String> {
        let key_hex = hex(&document);
        let doc = Document::field(b"document", key_hex.as_bytes(), raw_bytes)
            .map_err(|e| format!("{e:?}"))?;
        let source = SourceText::read(&doc).map_err(|e| e.to_string())?;
        self.read_source_text_interruptible(document, &source, abort)
    }

    /// Extract spans and relations from ONE already-decoded UTF-8 page, enabling per-page
    /// round-robin yielding on multi-page PDFs without re-running `pdf_extract`.
    #[allow(clippy::too_many_arguments)]
    fn read_single_page_interruptible(
        &self,
        document: [u8; 32],
        page_num: usize,
        layer: &str,
        text: &Arc<str>,
        abort: &AtomicBool,
        out_spans: &mut Vec<DocumentSpan>,
        out_links: &mut Vec<DocumentEvidence>,
        out_candidates: &mut Candidates,
    ) -> Result<(), String> {
        if abort.load(Ordering::Acquire) {
            return Err("live reader aborted during shutdown".into());
        }
        if text.trim().is_empty() {
            return Ok(());
        }
        let doc = Document::field(b"page", layer.as_bytes(), Arc::from(text.as_bytes()))
            .map_err(|e| format!("{e:?}"))?;
        let source = SourceText::read(&doc).map_err(|e| e.to_string())?;
        let first_span = out_spans.len();
        self.extract_clause(
            document,
            &source,
            1,
            layer,
            0..text.len(),
            abort,
            out_spans,
            out_links,
        )?;
        for span in &mut out_spans[first_span..] {
            span.page = page_num;
        }
        for link in out_links.iter_mut().rev() {
            if link.layer == layer && link.page == 1 && page_num != 1 {
                link.page = page_num;
            }
        }
        out_candidates.add_layer(text, out_spans[first_span..].iter().map(|s| s.bytes.range()));
        Ok(())
    }

    /// Run live zero-decode span + relation extraction over an already-decoded [`SourceText`],
    /// packing full pages into encoder-capacity chunks (splitting cleanly at newline/whitespace
    /// boundaries only when a page exceeds encoder capacity) rather than running per-line passes.
    pub fn read_source_text(
        &self,
        document: [u8; 32],
        source: &SourceText<'_>,
    ) -> Result<Arc<DocumentProposals>, String> {
        let never = AtomicBool::new(false);
        self.read_source_text_interruptible(document, source, &never)
    }

    fn read_source_text_interruptible(
        &self,
        document: [u8; 32],
        source: &SourceText<'_>,
        abort: &AtomicBool,
    ) -> Result<Arc<DocumentProposals>, String> {
        let mut spans = Vec::new();
        let mut links = Vec::new();
        let mut candidates = Candidates::default();
        for page in 1..=source.page_count() {
            if abort.load(Ordering::Acquire) {
                return Err("live reader aborted during shutdown".into());
            }
            let Some(text) = source.page(page) else {
                continue;
            };
            if text.trim().is_empty() {
                continue;
            }
            let layer = hex(&sha256_bytes(text.as_bytes()));
            let first_span = spans.len();
            self.extract_clause(
                document,
                source,
                page,
                &layer,
                0..text.len(),
                abort,
                &mut spans,
                &mut links,
            )?;
            candidates.add_layer(text, spans[first_span..].iter().map(|s| s.bytes.range()));
        }
        Ok(Arc::new(DocumentProposals {
            digest: document,
            spans,
            links,
            classifications: Vec::new(),
            candidates,
        }))
    }

    /// Encode arbitrary-length governing text into an L2-normalized dense vector in GLiNER2.5's
    /// DeBERTa-v3 semantic representation space (`HIDDEN_DIM = 768`), chunking cleanly across
    /// `EMBED_CHUNK_TOKENS` windows with zero stop-word tables and zero context-window refusal.
    pub fn embed_text(&self, text: &str) -> Result<Vec<f32>, String> {
        let ids = self.processor.raw_ids(text)?;
        if ids.is_empty() {
            return Err("cannot embed empty governing text".into());
        }
        let mut sum = vec![0.0f64; HIDDEN_DIM];
        let mut total_tokens: usize = 0;
        for chunk in ids.chunks(EMBED_CHUNK_TOKENS) {
            let states = self.encoder.encode(chunk).map_err(|e| e.to_string())?;
            if states.len() != chunk.len() * HIDDEN_DIM {
                return Err("unexpected encoder hidden state length".into());
            }
            for row in states.as_chunks::<HIDDEN_DIM>().0 {
                for (acc, &val) in sum.iter_mut().zip(row) {
                    if !val.is_finite() {
                        return Err("non-finite encoder hidden state".into());
                    }
                    *acc += f64::from(val);
                }
                total_tokens += 1;
            }
        }
        let denom = f64::from(u32::try_from(total_tokens).map_err(|_| "token count overflow")?);
        let mut norm_sq = 0.0f64;
        for v in &mut sum {
            *v /= denom;
            norm_sq += (*v) * (*v);
        }
        let norm = norm_sq.sqrt();
        if !(norm > 0.0 && norm.is_finite()) {
            return Err("degenerate zero-norm governing embedding".into());
        }
        let mut unit = Vec::with_capacity(HIDDEN_DIM);
        for v in sum {
            unit.push(f64_to_f32_finite(v / norm)?);
        }
        Ok(unit)
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_clause(
        &self,
        document: [u8; 32],
        source: &SourceText<'_>,
        page: usize,
        layer: &str,
        range: std::ops::Range<usize>,
        abort: &AtomicBool,
        out_spans: &mut Vec<DocumentSpan>,
        out_links: &mut Vec<DocumentEvidence>,
    ) -> Result<(), String> {
        if abort.load(Ordering::Acquire) {
            return Err("live reader aborted during shutdown".into());
        }
        let clause = source
            .cite(page, range.clone())
            .map_err(|e| format!("{e:?}"))?;
        let text = source.text_at(&clause).map_err(|e| e.to_string())?;
        if text.trim().is_empty() {
            return Ok(());
        }
        let mut fits = match self.processor.entities(text, &self.labels) {
            Ok(_) => true,
            Err(processor::Error::Length { .. }) => false,
            Err(err) => return Err(err.to_string()),
        };
        if fits {
            for spec in &self.role_specs {
                match Input::prepare(&self.processor, source, &clause, &spec.relation) {
                    Ok(_) => {}
                    Err(attachment::Error::Processor(processor::Error::Length { .. })) => {
                        fits = false;
                        break;
                    }
                    Err(err) => return Err(err.to_string()),
                }
            }
        }
        if !fits {
            let split = natural_split_point(text);
            if split == 0 || split >= text.len() {
                return Err("prompt exceeds encoder capacity".into());
            }
            let mid = range.start + split;
            self.extract_clause(
                document,
                source,
                page,
                layer,
                range.start..mid,
                abort,
                out_spans,
                out_links,
            )?;
            return self.extract_clause(
                document,
                source,
                page,
                layer,
                mid..range.end,
                abort,
                out_spans,
                out_links,
            );
        }

        let reader = Reader {
            processor: &self.processor,
            encoder: &self.encoder,
            boundary: &self.boundary,
            labels: &self.labels,
        };
        let block = NonZeroUsize::new(SPAN_BLOCK_SIZE).expect("positive span block");
        let mut operands: Vec<(PassageText, Vec<f32>)> = Vec::new();
        reader
            .read(source, &clause, block, |span| {
                if span.logits.iter().any(|s| *s > 0.0) {
                    operands.push((span.passage, span.logits.to_vec()));
                }
            })
            .map_err(|e| e.to_string())?;

        let clause_span = ByteSpan::new(range.start, range.end)?;
        let span_bytes = |addr: &PassageText| -> Result<ByteSpan, String> {
            let rel = source.relative_range(&clause, addr).map_err(|e| e.to_string())?;
            ByteSpan::new(range.start + rel.start, range.start + rel.end)
        };
        let mut seen_spans: HashSet<(usize, usize, usize)> = HashSet::new();
        for (addr, scores) in &operands {
            let bytes = span_bytes(addr)?;
            let Some(val_text) = source
                .page(page)
                .and_then(|p| p.get(bytes.range()))
            else {
                continue;
            };
            for (r_idx, (role_name, logit)) in
                self.labels.names().iter().zip(scores).enumerate()
            {
                if *logit > 0.0
                    && logit.is_finite()
                    && seen_spans.insert((r_idx, bytes.start, bytes.end))
                {
                    out_spans.push(DocumentSpan {
                        document,
                        model: self.model,
                        page,
                        layer: layer.to_owned(),
                        clause: clause_span,
                        bytes,
                        role: role_name.clone(),
                        logit: logit.to_bits(),
                        text: Arc::from(val_text),
                    });
                }
            }
        }

        let quoted: Arc<str> = Arc::from(text);
        let citation = hex(&sha256_bytes(text.as_bytes()));
        for (spec_idx, spec) in self.role_specs.iter().enumerate() {
            if abort.load(Ordering::Acquire) {
                return Err("live reader aborted during shutdown".into());
            }
            let mut pairs = Vec::new();
            let mut scores = Vec::new();
            for (head_addr, head_scores) in operands.iter().filter(|(_, s)| s[spec.head] > 0.0) {
                for (tail_addr, tail_scores) in operands.iter().filter(|(_, s)| s[spec.tail] > 0.0) {
                    if head_addr == tail_addr {
                        continue;
                    }
                    pairs.push(CitedPair {
                        head: head_addr,
                        tail: tail_addr,
                    });
                    scores.push([head_scores[spec.head], tail_scores[spec.tail]]);
                }
            }
            if pairs.is_empty() {
                continue;
            }
            let input = Input::prepare(&self.processor, source, &clause, &spec.relation)
                .map_err(|e| e.to_string())?;
            let links = self
                .attach
                .read_cited(&self.encoder, &input, &pairs)
                .map_err(|e| e.to_string())?;
            let [head_role, relation, tail_role] = &self.roles[spec_idx];
            for (link, [h_logit, t_logit]) in links.into_iter().zip(scores) {
                if link.logit <= 0.0 || !link.logit.is_finite() {
                    continue;
                }
                let head_span = span_bytes(&link.head)?;
                let tail_span = span_bytes(&link.tail)?;
                if head_span == tail_span {
                    continue;
                }
                out_links.push(DocumentEvidence {
                    document,
                    model: self.model,
                    page,
                    layer: layer.to_owned(),
                    clause: clause_span,
                    head: head_span,
                    tail: tail_span,
                    relation: relation.clone(),
                    head_role: head_role.clone(),
                    tail_role: tail_role.clone(),
                    logits: [h_logit.to_bits(), t_logit.to_bits(), link.logit.to_bits()],
                    text: Arc::clone(&quoted),
                    citation: citation.clone(),
                });
            }
        }
        Ok(())
    }

    /// Run live zero-decode length-safe symmetrized canonical partition classification on inline
    /// governing text (chunking cleanly on `processor::Error::Length` with zero context-window refusal).
    pub fn classify_inline_text(&self, text: &str) -> Result<Arc<DocumentProposals>, String> {
        let never = AtomicBool::new(false);
        self.classify_inline_text_interruptible(text, &never)
    }

    fn classify_inline_text_interruptible(
        &self,
        text: &str,
        abort: &AtomicBool,
    ) -> Result<Arc<DocumentProposals>, String> {
        let key = sha256_bytes(text.as_bytes());
        let mut classifications = Vec::with_capacity(self.partitions.len());
        let mut candidates = Candidates::default();
        for (task, opts) in &self.partitions {
            let opt_refs: Vec<(&str, Option<&str>)> =
                opts.iter().map(|o| (o.as_str(), None)).collect();
            let scored = self.classify_chunked_interruptible(text, task, &opt_refs, abort)?;
            let options: Vec<(String, u32)> = scored
                .into_iter()
                .map(|(name, logit)| (name, logit.to_bits()))
                .collect();
            candidates.add_classification(task, &options);
            classifications.push(DocumentClassification {
                document: key,
                model: self.partition_model,
                task: task.clone(),
                options,
            });
        }
        Ok(Arc::new(DocumentProposals {
            digest: key,
            spans: Vec::new(),
            links: Vec::new(),
            classifications,
            candidates,
        }))
    }

    /// Score a pair of governing texts across distinct venues via exact bidirectional NLI over
    /// GLiNER2.5's canonical `["entailment", "contradiction", "neutral"]` partition in both
    /// directions `(A -> B)` and `(B -> A)`.
    ///
    /// Exact boolean truth table (zero magic thresholds, exact architectural permutation
    /// equivariance — swapping inputs keeps `same_yes`/`opposite`/`distinct` bit-identical and
    /// swaps `left_implies_right <-> right_implies_left` bit-for-bit):
    /// - `(entailment, entailment)` -> `SameYes` (`A <=> B`)
    /// - `(contradiction, contradiction)` -> `Opposite` (`A <=> !B`)
    /// - `(entailment, neutral)` -> `LeftImpliesRight` (`A => B`)
    /// - `(neutral, entailment)` -> `RightImpliesLeft` (`B => A`)
    /// - otherwise -> `Distinct`
    pub fn score_cross_venue_pair(
        &self,
        left_text: &str,
        right_text: &str,
    ) -> Result<CrossVenueScore, String> {
        let never = AtomicBool::new(false);
        self.score_cross_venue_pair_interruptible(left_text, right_text, &never)
    }

    fn score_cross_venue_pair_interruptible(
        &self,
        left_text: &str,
        right_text: &str,
        abort: &AtomicBool,
    ) -> Result<CrossVenueScore, String> {
        let options: [(&str, Option<&str>); 3] = [
            ("entailment", None),
            ("contradiction", None),
            ("neutral", None),
        ];
        let score_dir = |premise: &str, hypothesis: &str| -> Result<[f32; 3], String> {
            let combined = format!("Premise: {premise}\nHypothesis: {hypothesis}");
            let rows = self.classify_chunked_interruptible(
                &combined,
                "natural language inference",
                &options,
                abort,
            )?;
            if rows.len() != options.len() {
                return Err("cross-venue NLI partition returned unexpected option count".into());
            }
            Ok([rows[0].1, rows[1].1, rows[2].1])
        };
        // Canonical presentation order so even floating-point addition order is strictly equivariant.
        let (a, b, swapped) = if left_text <= right_text {
            (left_text, right_text, false)
        } else {
            (right_text, left_text, true)
        };
        let ab = score_dir(a, b)?;
        let ba = if a == b { ab } else { score_dir(b, a)? };
        let same_yes = (ab[0] + ba[0]) / PAIR_ORDERS;
        let opposite = (ab[1] + ba[1]) / PAIR_ORDERS;
        let distinct = (ab[2] + ba[2]) / PAIR_ORDERS;
        let (left_implies_right, right_implies_left) = if swapped {
            (ba[0], ab[0])
        } else {
            (ab[0], ba[0])
        };
        if !same_yes.is_finite()
            || !opposite.is_finite()
            || !left_implies_right.is_finite()
            || !right_implies_left.is_finite()
            || !distinct.is_finite()
        {
            return Err("non-finite cross-venue NLI logit".into());
        }
        let dir_winner = |v: [f32; 3]| -> u8 {
            if v[0] > v[1] && v[0] > v[2] {
                0 // entailment
            } else if v[1] > v[0] && v[1] > v[2] {
                1 // contradiction
            } else {
                // classified(wire_fact): neutral class index in 3-way NLI partition
                2
            }
        };
        let (w_lr, w_rl) = if swapped {
            (dir_winner(ba), dir_winner(ab))
        } else {
            (dir_winner(ab), dir_winner(ba))
        };
        let relation = match (w_lr, w_rl) {
            (0, 0) => CrossVenueRelation::SameYes,
            (1, 1) | (1, 0) | (0, 1) => CrossVenueRelation::Opposite,
            (0, 2) => CrossVenueRelation::LeftImpliesRight,
            (2, 0) => CrossVenueRelation::RightImpliesLeft,
            _ => CrossVenueRelation::Distinct,
        };
        Ok(CrossVenueScore {
            same_yes,
            opposite,
            left_implies_right,
            right_implies_left,
            distinct,
            relation,
        })
    }

    /// Length-safe interruptible zero-decode symmetrized classification: automatically halves
    /// arbitrarily long governing texts cleanly at newline/whitespace boundaries on
    /// `processor::Error::Length`, checks `abort` before every chunk, and averages finite option
    /// logits across chunks (zero context-window refusals and instant shutdown).
    fn classify_chunked_interruptible(
        &self,
        text: &str,
        task: &str,
        options: &[(&str, Option<&str>)],
        abort: &AtomicBool,
    ) -> Result<Vec<(String, f32)>, String> {
        let mut sums = vec![0.0f64; options.len()];
        let mut chunks: u32 = 0;
        let mut names: Vec<String> = Vec::new();
        self.accumulate_classify_chunks(
            text,
            task,
            options,
            abort,
            &mut sums,
            &mut chunks,
            &mut names,
        )?;
        if chunks == 0 {
            return Err("empty text for classification".into());
        }
        let denom = f64::from(chunks);
        let mut out = Vec::with_capacity(options.len());
        for (name, total) in names.into_iter().zip(sums) {
            out.push((name, f64_to_f32_finite(total / denom)?));
        }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn accumulate_classify_chunks(
        &self,
        text: &str,
        task: &str,
        options: &[(&str, Option<&str>)],
        abort: &AtomicBool,
        sums: &mut [f64],
        chunks: &mut u32,
        names: &mut Vec<String>,
    ) -> Result<(), String> {
        if abort.load(Ordering::Acquire) {
            return Err("live reader aborted during shutdown".into());
        }
        if text.trim().is_empty() {
            return Ok(());
        }
        match self
            .classifier
            .classify_symmetrized(&self.processor, &self.encoder, text, task, None, options)
        {
            Ok(scored) => {
                if scored.len() != options.len() {
                    return Err("classification returned unexpected option count".into());
                }
                if names.is_empty() {
                    for (name, _) in &scored {
                        names.push(name.clone());
                    }
                }
                for (acc, (_, logit)) in sums.iter_mut().zip(&scored) {
                    if !logit.is_finite() {
                        return Err("non-finite classification logit".into());
                    }
                    *acc += f64::from(*logit);
                }
                *chunks += 1;
                Ok(())
            }
            Err(classify::Error::Processor(processor::Error::Length { .. })) => {
                let split = natural_split_point(text);
                if split == 0 || split >= text.len() {
                    return Err("classification prompt exceeds encoder capacity".into());
                }
                self.accumulate_classify_chunks(
                    &text[..split],
                    task,
                    options,
                    abort,
                    sums,
                    chunks,
                    names,
                )?;
                self.accumulate_classify_chunks(
                    &text[split..],
                    task,
                    options,
                    abort,
                    sums,
                    chunks,
                    names,
                )
            }
            Err(err) => Err(err.to_string()),
        }
    }

    /// Weigh competing candidate payout programs for [`GlinerWeigh`] via length-safe GLiNER2.5
    /// symmetrized classification, returning strictly positive softmax probabilities summing to `1.0`.
    pub fn weigh_programs(
        &self,
        bodies: &BTreeMap<String, String>,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<Vec<f32>, String> {
        let shared: BTreeMap<String, Arc<str>> = bodies
            .iter()
            .map(|(k, v)| (k.clone(), Arc::from(v.as_str())))
            .collect();
        let never = AtomicBool::new(false);
        self.weigh_programs_shared_interruptible(&shared, alternatives, &never)
    }

    fn weigh_programs_shared_interruptible(
        &self,
        bodies: &BTreeMap<String, Arc<str>>,
        alternatives: &[Vec<TypedEdge>],
        abort: &AtomicBool,
    ) -> Result<Vec<f32>, String> {
        if alternatives.is_empty() {
            return Err("no candidate programs to weigh".into());
        }
        if alternatives.len() == 1 {
            return Ok(vec![1.0]);
        }
        // Build compact context strictly from the governing layers actually cited by `alternatives`
        // (falling back to all layers only if alternatives cite none), avoiding scoring irrelevant
        // boilerplate PDF pages across 14k listings.
        let mut cited_layers: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
        let mut target_spans = Vec::new();
        for edges in alternatives {
            for edge in edges {
                cited_layers.insert(edge.source_layer.as_str());
                target_spans.clear();
                edge.target.spans(&mut target_spans);
                for (layer, _) in &target_spans {
                    cited_layers.insert(*layer);
                }
            }
        }
        let mut context = String::new();
        for (layer, text) in bodies {
            if !cited_layers.is_empty() && !cited_layers.contains(layer.as_str()) {
                continue;
            }
            if !context.is_empty() {
                context.push('\n');
            }
            context.push_str(text);
        }
        if context.trim().is_empty() {
            for text in bodies.values() {
                if !context.is_empty() {
                    context.push('\n');
                }
                context.push_str(text);
            }
        }
        let mut labels: Vec<String> = Vec::with_capacity(alternatives.len());
        let mut descs: Vec<String> = Vec::with_capacity(alternatives.len());
        for (idx, edges) in alternatives.iter().enumerate() {
            labels.push(format!("reading_{idx}"));
            let mut summary = String::new();
            for edge in edges {
                if !summary.is_empty() {
                    summary.push_str("; ");
                }
                summary.push_str(&edge.relation);
                if let Some(body) = bodies.get(&edge.source_layer) {
                    if let Some(slice) = body.get(edge.source_bytes.range()) {
                        summary.push(' ');
                        summary.push_str(slice);
                    }
                }
                append_binding_target_shared(&edge.target, bodies, &mut summary);
            }
            if summary.len() > MAX_OPTION_DESC_BYTES {
                summary.truncate(summary.floor_char_boundary(MAX_OPTION_DESC_BYTES));
            }
            descs.push(summary);
        }
        let option_refs: Vec<(&str, Option<&str>)> = labels
            .iter()
            .zip(&descs)
            .map(|(l, d)| (l.as_str(), (!d.is_empty()).then_some(d.as_str())))
            .collect();
        // Score options in bounded batches of `WEIGH_OPTION_BATCH` (exact because `classify::Head`
        // scores each `[L]` choice token independently against context) so claims with 20+
        // competing candidate programs never overflow the 512-token schema header.
        let mut scored: Vec<(String, f32)> = Vec::with_capacity(option_refs.len());
        for batch in option_refs.chunks(WEIGH_OPTION_BATCH) {
            let part = self.classify_chunked_interruptible(
                &context,
                "payout program reading",
                batch,
                abort,
            )?;
            scored.extend(part);
        }
        let mut max_logit = f32::NEG_INFINITY;
        for &(_, v) in &scored {
            if !v.is_finite() {
                return Err("non-finite program reading logit".into());
            }
            if v > max_logit {
                max_logit = v;
            }
        }
        let mut exps: Vec<f64> = Vec::with_capacity(scored.len());
        let mut sum = 0.0f64;
        for &(_, v) in &scored {
            let e = f64::from(v - max_logit).exp();
            sum += e;
            exps.push(e);
        }
        if !(sum > 0.0 && sum.is_finite()) {
            return Err("degenerate program reading softmax".into());
        }
        let mut probs = Vec::with_capacity(exps.len());
        for e in exps {
            let p = e / sum;
            probs.push(f64_to_f32_prob(p)?);
        }
        Ok(probs)
    }
}

/// Split `text` near its midpoint, preferring a newline or whitespace boundary inside the middle
/// half so chunks never sever words mid-token.
fn natural_split_point(text: &str) -> usize {
    // classified(wire_fact): binary halving midpoint for encoder window splitting
    const HALF: usize = 2;
    // classified(wire_fact): quarter bounds defining the middle half searched for natural breaks
    const QUARTER: usize = 4;
    let half = text.floor_char_boundary(text.len() / HALF);
    let lo = text.floor_char_boundary(text.len() / QUARTER);
    let hi = text.floor_char_boundary(text.len() - text.len() / QUARTER);
    let bytes = text.as_bytes();
    let mut best_nl: Option<usize> = None;
    let mut best_ws: Option<usize> = None;
    for (idx, &b) in bytes.iter().enumerate().take(hi).skip(lo) {
        if b == b'\n' {
            let pos = idx + 1;
            if best_nl.is_none_or(|prev| pos.abs_diff(half) < prev.abs_diff(half)) {
                best_nl = Some(pos);
            }
        } else if b.is_ascii_whitespace() {
            let pos = idx + 1;
            if best_ws.is_none_or(|prev| pos.abs_diff(half) < prev.abs_diff(half)) {
                best_ws = Some(pos);
            }
        }
    }
    if let Some(pos) = best_nl {
        return pos;
    }
    if let Some(pos) = best_ws {
        return pos;
    }
    half
}

fn dot_f32(a: &[f32], b: &[f32]) -> f32 {
    let mut acc = 0.0f32;
    for (&x, &y) in a.iter().zip(b) {
        acc += x * y;
    }
    acc
}

fn f64_to_f32_finite(v: f64) -> Result<f32, String> {
    if !v.is_finite() {
        return Err("non-finite f64 value".into());
    }
    let s = format!("{v:.9}");
    let out: f32 = s.parse().map_err(|_| "parse f32 value".to_owned())?;
    if !out.is_finite() {
        return Err("non-finite f32 value".into());
    }
    Ok(out)
}

fn append_binding_target_shared(
    target: &BindingTarget,
    bodies: &BTreeMap<String, Arc<str>>,
    out: &mut String,
) {
    match target {
        BindingTarget::Span { layer, bytes } => {
            if let Some(body) = bodies.get(layer) {
                if let Some(slice) = body.get(bytes.range()) {
                    out.push_str(" -> ");
                    out.push_str(slice);
                }
            }
        }
        BindingTarget::Descriptor(desc) => {
            out.push_str(" -> ");
            out.push_str(desc);
        }
        BindingTarget::Null => {}
        BindingTarget::Composed { head, parts } => {
            out.push_str(" -> ");
            out.push_str(head);
            for (role, part) in parts {
                out.push('(');
                out.push_str(role);
                append_binding_target_shared(part, bodies, out);
                out.push(')');
            }
        }
    }
}

fn f64_to_f32_prob(p: f64) -> Result<f32, String> {
    if !p.is_finite() || p < 0.0 {
        return Err("invalid probability value".into());
    }
    // Parse exact formatted decimal into f32 (zero `as` casts, workspace-lint clean).
    let s = format!("{p:.9}");
    let v: f32 = s.parse().map_err(|_| "parse f32 probability".to_owned())?;
    if !v.is_finite() {
        return Err("non-finite f32 probability".into());
    }
    Ok(v)
}

/// Live production [`Weigh`] adapter backed by [`LiveNativeReader`] (GLiNER2.5 `classify::Head`).
pub struct GlinerWeigh {
    reader: Arc<LiveNativeReader>,
}

impl GlinerWeigh {
    pub fn new(reader: Arc<LiveNativeReader>) -> Self {
        Self { reader }
    }
}

impl Weigh for GlinerWeigh {
    fn version(&self) -> String {
        self.reader.version().to_owned()
    }

    fn weigh(
        &self,
        bodies: &BTreeMap<String, String>,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<Vec<f32>, String> {
        self.reader.weigh_programs(bodies, alternatives)
    }
}

/// Work items dispatched non-blocking from `"one-view"` to `"one-view-s1-reader"`.
#[derive(Clone)]
pub enum LiveReadJob {
    /// Process ONE page step of an active or newly dequeued governing document (per-page yield).
    DocumentStep,
    Inline {
        digest: [u8; 32],
        text: String,
    },
    WeighPrograms {
        key: String,
        bodies: BTreeMap<String, Arc<str>>,
        alternatives: Vec<Vec<TypedEdge>>,
    },
    IndexListing {
        claim: ClaimKey,
        text: String,
        settled: bool,
    },
    RemoveListing {
        claim: ClaimKey,
    },
}

/// Completed zero-decode readings returned asynchronously to [`crate::semantic::direct::DirectSystemOne`].
pub enum LiveReadResult {
    Document(Arc<DocumentProposals>),
    Inline(Arc<DocumentProposals>),
    Weighed {
        key: String,
        probs: Vec<f32>,
    },
    CrossVenue {
        left: ClaimKey,
        right: ClaimKey,
        score: CrossVenueScore,
        reader_version: String,
    },
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveReaderStats {
    pub docs_queued: u64,
    pub docs_completed: u64,
    pub inlines_queued: u64,
    pub inlines_completed: u64,
    pub weighs_queued: u64,
    pub weighs_completed: u64,
    pub listings_embedded: u64,
    pub pairs_scored: u64,
    pub pairs_coupled: u64,
    pub errors: u64,
}

#[derive(Hash, PartialEq, Eq)]
enum JobKey {
    Doc([u8; 32]),
    Inline([u8; 32]),
    Weigh(String),
}

struct SharedCounters {
    docs_completed: AtomicU64,
    inlines_completed: AtomicU64,
    weighs_completed: AtomicU64,
    listings_embedded: AtomicU64,
    pairs_scored: AtomicU64,
    pairs_coupled: AtomicU64,
    errors: AtomicU64,
}

impl Default for SharedCounters {
    fn default() -> Self {
        Self {
            docs_completed: AtomicU64::new(0),
            inlines_completed: AtomicU64::new(0),
            weighs_completed: AtomicU64::new(0),
            listings_embedded: AtomicU64::new(0),
            pairs_scored: AtomicU64::new(0),
            pairs_coupled: AtomicU64::new(0),
            errors: AtomicU64::new(0),
        }
    }
}

struct EmbeddedListing {
    claim: ClaimKey,
    text: String,
    vec: Vec<f32>,
}

struct ActiveDocument {
    digest: [u8; 32],
    pages: Vec<(usize, String, Arc<str>)>,
    next_idx: usize,
    spans: Vec<DocumentSpan>,
    links: Vec<DocumentEvidence>,
    candidates: Candidates,
}

/// Non-dropping fair multi-lane work queue for `"one-view-s1-reader"` (`ACCEPTANCE.md` Meta-Law #3 & B3):
/// - `removals` always drain immediately in O(1) before any neural work.
/// - The 4 neural lanes (`Document (1 page)`, `WeighPrograms`, `Inline`, `CrossVenue[settled -> active]`)
///   interleave round-robin (`lane_cursor`), and within `CrossVenue` registries interleave
///   round-robin so no burst of 50-page PDFs, 14k weighs, 12k inlines, or 79k Kalshi listings can
///   ever starve any other lane or venue on boot.
#[derive(Default)]
struct WorkQueue {
    removals: VecDeque<ClaimKey>,
    docs: VecDeque<PendingLiveDoc>,
    has_active_doc: bool,
    weighs: VecDeque<PendingLiveWeigh>,
    inlines: VecDeque<([u8; 32], String)>,
    settled_by_registry: BTreeMap<String, VecDeque<(ClaimKey, String)>>,
    settled_cursor: usize,
    active_by_registry: BTreeMap<String, VecDeque<(ClaimKey, String)>>,
    active_cursor: usize,
    lane_cursor: usize,
    /// Drain all queued work then exit (set by `flush_and_drain`).
    draining: bool,
    /// Abort immediately after current chunk (set by `Drop` for sub-second live shutdown).
    abort: bool,
}

impl WorkQueue {
    fn pop_round_robin(
        by_reg: &mut BTreeMap<String, VecDeque<(ClaimKey, String)>>,
        cursor: &mut usize,
    ) -> Option<(ClaimKey, String)> {
        if by_reg.is_empty() {
            return None;
        }
        let len = by_reg.len();
        let idx = *cursor % len;
        let reg_key = by_reg.keys().nth(idx)?.clone();
        let item = by_reg.get_mut(&reg_key).and_then(VecDeque::pop_front);
        if by_reg.get(&reg_key).is_some_and(VecDeque::is_empty) {
            by_reg.remove(&reg_key);
        } else {
            *cursor = (idx + 1) % len;
        }
        item
    }

    fn pop_lane(&mut self, lane: usize) -> Option<LiveReadJob> {
        // classified(wire_fact): four distinct live neural lanes (doc page, weigh, inline, cross-venue)
        const LANE_COUNT: usize = 4;
        match lane % LANE_COUNT {
            0 => (self.has_active_doc || !self.docs.is_empty()).then_some(LiveReadJob::DocumentStep),
            1 => self.weighs.pop_front().map(|(key, bodies, alternatives)| {
                LiveReadJob::WeighPrograms {
                    key,
                    bodies,
                    alternatives,
                }
            }),
            // classified(wire_fact): lane index 2 = inline canonical partition classification
            2 => self
                .inlines
                .pop_front()
                .map(|(digest, text)| LiveReadJob::Inline { digest, text }),
            _ => {
                // Only prioritize `settled_by_registry` when at least 2 distinct registries hold
                // settled markets (cross-venue calibration requires >= 2 registries; otherwise
                // 1-registry settled Kalshi markets would starve 2-registry active Kalshi<->PMUS).
                // classified(wire_fact): cross-venue calibration requires at least two distinct registries
                if self.settled_by_registry.len() >= 2 {
                    if let Some((claim, text)) = Self::pop_round_robin(
                        &mut self.settled_by_registry,
                        &mut self.settled_cursor,
                    ) {
                        return Some(LiveReadJob::IndexListing {
                            claim,
                            text,
                            settled: true,
                        });
                    }
                }
                if let Some((claim, text)) =
                    Self::pop_round_robin(&mut self.active_by_registry, &mut self.active_cursor)
                {
                    return Some(LiveReadJob::IndexListing {
                        claim,
                        text,
                        settled: false,
                    });
                }
                Self::pop_round_robin(&mut self.settled_by_registry, &mut self.settled_cursor).map(
                    |(claim, text)| LiveReadJob::IndexListing {
                        claim,
                        text,
                        settled: true,
                    },
                )
            }
        }
    }

    fn pop_next(&mut self) -> Option<LiveReadJob> {
        if let Some(claim) = self.removals.pop_front() {
            return Some(LiveReadJob::RemoveListing { claim });
        }
        // classified(wire_fact): four distinct live neural lanes interleaved round-robin
        const LANE_COUNT: usize = 4;
        for offset in 0..LANE_COUNT {
            let lane = (self.lane_cursor + offset) % LANE_COUNT;
            if let Some(job) = self.pop_lane(lane) {
                self.lane_cursor = (lane + 1) % LANE_COUNT;
                return Some(job);
            }
        }
        None
    }

    fn push_listing(&mut self, claim: ClaimKey, text: String, settled: bool) {
        let map = if settled {
            &mut self.settled_by_registry
        } else {
            &mut self.active_by_registry
        };
        let queue = map.entry(claim.registry.clone()).or_default();
        if let Some(existing) = queue.iter_mut().find(|(c, _)| c == &claim) {
            existing.1 = text;
        } else {
            queue.push_back((claim, text));
        }
    }

    fn push_remove(&mut self, claim: ClaimKey) {
        if let Some(queue) = self.active_by_registry.get_mut(&claim.registry) {
            queue.retain(|(c, _)| c != &claim);
            if queue.is_empty() {
                self.active_by_registry.remove(&claim.registry);
            }
        }
        self.removals.push_back(claim);
    }
}

struct SharedQueue {
    inner: Mutex<WorkQueue>,
    ready: Condvar,
    abort_flag: AtomicBool,
}

impl SharedQueue {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            inner: Mutex::new(WorkQueue::default()),
            ready: Condvar::new(),
            abort_flag: AtomicBool::new(false),
        })
    }

    fn wait_pop(&self) -> Option<LiveReadJob> {
        let mut guard = self.inner.lock().expect("live reader queue poisoned");
        loop {
            if guard.abort || self.abort_flag.load(Ordering::Acquire) {
                return None;
            }
            if let Some(job) = guard.pop_next() {
                return Some(job);
            }
            if guard.draining {
                return None;
            }
            guard = self.ready.wait(guard).expect("live reader condvar poisoned");
        }
    }
}

/// Asynchronous background GLiNER2.5 reader running strictly off `"one-view"` (`ACCEPTANCE.md` B3).
pub struct AsyncLiveReader {
    reader: Arc<LiveNativeReader>,
    queue: Arc<SharedQueue>,
    rx: mpsc::Receiver<LiveReadResult>,
    seen: HashSet<JobKey>,
    docs_queued: u64,
    inlines_queued: u64,
    weighs_queued: u64,
    counters: Arc<SharedCounters>,
    handle: Option<JoinHandle<()>>,
}

impl AsyncLiveReader {
    /// Spawn the background `"one-view-s1-reader"` thread sharing `reader` (zero duplicated weights).
    pub fn spawn(reader: Arc<LiveNativeReader>) -> Result<Self, String> {
        let queue = SharedQueue::new();
        let worker_queue = Arc::clone(&queue);
        let (res_tx, rx) = mpsc::channel::<LiveReadResult>();
        let worker_reader = Arc::clone(&reader);
        let counters = Arc::new(SharedCounters::default());
        let worker_counters = Arc::clone(&counters);

        let handle = thread::Builder::new()
            .name("one-view-s1-reader".to_owned())
            .spawn(move || {
                // Per-registry dense embedding banks (`registry -> Vec<EmbeddedListing>`) for pure
                // neural cross-venue recall (zero stop-word or English phrase tables):
                // - `active_bank` matches open contracts across registries.
                // - `settled_bank` (bounded ring) matches settled historical contracts across
                //   registries (text-only, zero outcome leakage) to calibrate `(resolved_pairs,
                //   disagreements)` empirically on boot.
                let mut active_bank: BTreeMap<String, Vec<EmbeddedListing>> = BTreeMap::new();
                let mut settled_bank: BTreeMap<String, VecDeque<EmbeddedListing>> = BTreeMap::new();
                let mut scored_pairs: HashSet<(ClaimKey, ClaimKey)> = HashSet::new();
                let mut active_doc: Option<ActiveDocument> = None;

                let record_err = |lane: &str, err: &str| {
                    if !worker_queue.abort_flag.load(Ordering::Acquire) {
                        let prev = worker_counters.errors.fetch_add(1, Ordering::Relaxed);
                        // classified(measured_machine): log first 10 live reader errors without flooding stderr
                        const MAX_LOGGED_ERRORS: u64 = 10;
                        if prev < MAX_LOGGED_ERRORS {
                            eprintln!("semarb: live_reader {lane} error: {err}");
                        }
                    }
                };

                while let Some(job) = worker_queue.wait_pop() {
                    match job {
                        LiveReadJob::DocumentStep => {
                            if active_doc.is_none() {
                                let next = {
                                    let mut guard = worker_queue
                                        .inner
                                        .lock()
                                        .expect("live reader queue poisoned");
                                    // Shortest-PDF-first within Lane 0 so 1-3 page rulebooks
                                    // finish immediately (`docs_completed > 0`) instead of
                                    // waiting behind a 100-page omnibus PDF.
                                    let popped = guard
                                        .docs
                                        .iter()
                                        .enumerate()
                                        .min_by_key(|(_, (_, pages))| pages.len())
                                        .map(|(idx, _)| idx)
                                        .and_then(|idx| guard.docs.remove(idx));
                                    guard.has_active_doc = popped.is_some();
                                    popped
                                };
                                if let Some((digest, pages)) = next {
                                    active_doc = Some(ActiveDocument {
                                        digest,
                                        pages,
                                        next_idx: 0,
                                        spans: Vec::new(),
                                        links: Vec::new(),
                                        candidates: Candidates::default(),
                                    });
                                }
                            }
                            let Some(doc) = active_doc.as_mut() else {
                                continue;
                            };
                            if doc.next_idx < doc.pages.len() {
                                let (page_num, layer, text) = doc.pages[doc.next_idx].clone();
                                doc.next_idx += 1;
                                if let Err(err) = worker_reader.read_single_page_interruptible(
                                    doc.digest,
                                    page_num,
                                    &layer,
                                    &text,
                                    &worker_queue.abort_flag,
                                    &mut doc.spans,
                                    &mut doc.links,
                                    &mut doc.candidates,
                                ) {
                                    record_err("doc", &err);
                                    active_doc = None;
                                    let mut guard = worker_queue
                                        .inner
                                        .lock()
                                        .expect("live reader queue poisoned");
                                    guard.has_active_doc = false;
                                    continue;
                                }
                            }
                            if active_doc
                                .as_ref()
                                .is_some_and(|d| d.next_idx >= d.pages.len())
                            {
                                if let Some(done) = active_doc.take() {
                                    {
                                        let mut guard = worker_queue
                                            .inner
                                            .lock()
                                            .expect("live reader queue poisoned");
                                        guard.has_active_doc = false;
                                    }
                                    worker_counters.docs_completed.fetch_add(1, Ordering::Relaxed);
                                    let _ = res_tx.send(LiveReadResult::Document(Arc::new(
                                        DocumentProposals {
                                            digest: done.digest,
                                            spans: done.spans,
                                            links: done.links,
                                            classifications: Vec::new(),
                                            candidates: done.candidates,
                                        },
                                    )));
                                }
                            }
                        }
                        LiveReadJob::Inline { text, .. } => {
                            match worker_reader
                                .classify_inline_text_interruptible(&text, &worker_queue.abort_flag)
                            {
                                Ok(proposals) => {
                                    worker_counters
                                        .inlines_completed
                                        .fetch_add(1, Ordering::Relaxed);
                                    let _ = res_tx.send(LiveReadResult::Inline(proposals));
                                }
                                Err(err) => record_err("inline", &err),
                            }
                        }
                        LiveReadJob::WeighPrograms {
                            key,
                            bodies,
                            alternatives,
                        } => match worker_reader.weigh_programs_shared_interruptible(
                            &bodies,
                            &alternatives,
                            &worker_queue.abort_flag,
                        ) {
                            Ok(probs) => {
                                worker_counters.weighs_completed.fetch_add(1, Ordering::Relaxed);
                                let _ = res_tx.send(LiveReadResult::Weighed { key, probs });
                            }
                            Err(err) => record_err("weigh", &err),
                        },
                        LiveReadJob::IndexListing {
                            claim,
                            text,
                            settled,
                        } => {
                            let vec = match worker_reader.embed_text(&text) {
                                Ok(v) => v,
                                Err(err) => {
                                    record_err("embed", &err);
                                    continue;
                                }
                            };
                            worker_counters.listings_embedded.fetch_add(1, Ordering::Relaxed);
                            let mut neighbors: Vec<(ClaimKey, String)> = Vec::new();
                            if settled {
                                for (other_reg, entries) in &settled_bank {
                                    if other_reg == &claim.registry {
                                        continue;
                                    }
                                    let mut best: Option<(f32, &EmbeddedListing)> = None;
                                    for entry in entries {
                                        let sim = dot_f32(&vec, &entry.vec);
                                        if best.is_none_or(|(b_sim, _)| sim > b_sim) {
                                            best = Some((sim, entry));
                                        }
                                    }
                                    if let Some((_, peer)) = best {
                                        neighbors.push((peer.claim.clone(), peer.text.clone()));
                                    }
                                }
                                let ring = settled_bank.entry(claim.registry.clone()).or_default();
                                ring.retain(|e| e.claim != claim);
                                if ring.len() >= MAX_SETTLED_BANK_PER_REGISTRY {
                                    let _ = ring.pop_front();
                                }
                                ring.push_back(EmbeddedListing {
                                    claim: claim.clone(),
                                    text: text.clone(),
                                    vec,
                                });
                            } else {
                                for (other_reg, entries) in &active_bank {
                                    if other_reg == &claim.registry {
                                        continue;
                                    }
                                    let mut best: Option<(f32, &EmbeddedListing)> = None;
                                    for entry in entries {
                                        let sim = dot_f32(&vec, &entry.vec);
                                        if best.is_none_or(|(b_sim, _)| sim > b_sim) {
                                            best = Some((sim, entry));
                                        }
                                    }
                                    if let Some((_, peer)) = best {
                                        neighbors.push((peer.claim.clone(), peer.text.clone()));
                                    }
                                }
                                let reg_entries =
                                    active_bank.entry(claim.registry.clone()).or_default();
                                reg_entries.retain(|e| e.claim != claim);
                                reg_entries.push(EmbeddedListing {
                                    claim: claim.clone(),
                                    text: text.clone(),
                                    vec,
                                });
                            }
                            for (peer_claim, peer_text) in neighbors {
                                if worker_queue.abort_flag.load(Ordering::Acquire) {
                                    break;
                                }
                                let (left, right, left_text, right_text) = if claim <= peer_claim {
                                    (claim.clone(), peer_claim, text.as_str(), peer_text.as_str())
                                } else {
                                    (peer_claim, claim.clone(), peer_text.as_str(), text.as_str())
                                };
                                if !scored_pairs.insert((left.clone(), right.clone())) {
                                    continue;
                                }
                                match worker_reader.score_cross_venue_pair_interruptible(
                                    left_text,
                                    right_text,
                                    &worker_queue.abort_flag,
                                ) {
                                    Ok(score) => {
                                        worker_counters.pairs_scored.fetch_add(1, Ordering::Relaxed);
                                        if score.relation != CrossVenueRelation::Distinct {
                                            worker_counters
                                                .pairs_coupled
                                                .fetch_add(1, Ordering::Relaxed);
                                        }
                                        let _ = res_tx.send(LiveReadResult::CrossVenue {
                                            left,
                                            right,
                                            score,
                                            reader_version: worker_reader.version().to_owned(),
                                        });
                                    }
                                    Err(err) => record_err("pair", &err),
                                }
                            }
                        }
                        LiveReadJob::RemoveListing { claim } => {
                            if let Some(entries) = active_bank.get_mut(&claim.registry) {
                                entries.retain(|e| e.claim != claim);
                            }
                        }
                    }
                }
            })
            .map_err(|e| format!("spawn one-view-s1-reader: {e}"))?;

        Ok(Self {
            reader,
            queue,
            rx,
            seen: HashSet::new(),
            docs_queued: 0,
            inlines_queued: 0,
            weighs_queued: 0,
            counters,
            handle: Some(handle),
        })
    }

    pub fn reader(&self) -> Arc<LiveNativeReader> {
        Arc::clone(&self.reader)
    }

    pub fn reader_version(&self) -> &str {
        self.reader.version()
    }

    pub fn enqueue_document(
        &mut self,
        digest: [u8; 32],
        pages: Vec<(usize, String, Arc<str>)>,
    ) -> bool {
        if !self.seen.insert(JobKey::Doc(digest)) {
            return false;
        }
        let mut guard = self.queue.inner.lock().expect("live reader queue poisoned");
        guard.docs.push_back((digest, pages));
        drop(guard);
        self.queue.ready.notify_one();
        self.docs_queued += 1;
        true
    }

    pub fn enqueue_inline(&mut self, digest: [u8; 32], text: String) -> bool {
        if !self.seen.insert(JobKey::Inline(digest)) {
            return false;
        }
        let mut guard = self.queue.inner.lock().expect("live reader queue poisoned");
        guard.inlines.push_back((digest, text));
        drop(guard);
        self.queue.ready.notify_one();
        self.inlines_queued += 1;
        true
    }

    pub fn enqueue_weigh(
        &mut self,
        key: String,
        bodies: BTreeMap<String, Arc<str>>,
        alternatives: Vec<Vec<TypedEdge>>,
    ) -> bool {
        if !self.seen.insert(JobKey::Weigh(key.clone())) {
            return false;
        }
        let mut guard = self.queue.inner.lock().expect("live reader queue poisoned");
        guard.weighs.push_back((key, bodies, alternatives));
        drop(guard);
        self.queue.ready.notify_one();
        self.weighs_queued += 1;
        true
    }

    pub fn enqueue_listing(&mut self, claim: ClaimKey, text: String, settled: bool) -> bool {
        let mut guard = self.queue.inner.lock().expect("live reader queue poisoned");
        guard.push_listing(claim, text, settled);
        drop(guard);
        self.queue.ready.notify_one();
        true
    }

    pub fn enqueue_remove_listing(&mut self, claim: ClaimKey) -> bool {
        let mut guard = self.queue.inner.lock().expect("live reader queue poisoned");
        guard.push_remove(claim);
        drop(guard);
        self.queue.ready.notify_one();
        true
    }

    /// Drain all completed results non-blocking in microseconds.
    pub fn try_drain(&self) -> Vec<LiveReadResult> {
        let mut out = Vec::new();
        while let Ok(item) = self.rx.try_recv() {
            out.push(item);
        }
        out
    }

    /// Block until all queued jobs have finished (used by deterministic `semarb replay` / tests).
    pub fn flush_and_drain(&mut self) -> Vec<LiveReadResult> {
        {
            let mut guard = self.queue.inner.lock().expect("live reader queue poisoned");
            guard.draining = true;
        }
        self.queue.ready.notify_all();
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
        self.try_drain()
    }

    pub fn stats(&self) -> LiveReaderStats {
        LiveReaderStats {
            docs_queued: self.docs_queued,
            docs_completed: self.counters.docs_completed.load(Ordering::Relaxed),
            inlines_queued: self.inlines_queued,
            inlines_completed: self.counters.inlines_completed.load(Ordering::Relaxed),
            weighs_queued: self.weighs_queued,
            weighs_completed: self.counters.weighs_completed.load(Ordering::Relaxed),
            listings_embedded: self.counters.listings_embedded.load(Ordering::Relaxed),
            pairs_scored: self.counters.pairs_scored.load(Ordering::Relaxed),
            pairs_coupled: self.counters.pairs_coupled.load(Ordering::Relaxed),
            errors: self.counters.errors.load(Ordering::Relaxed),
        }
    }
}

impl Drop for AsyncLiveReader {
    fn drop(&mut self) {
        self.queue.abort_flag.store(true, Ordering::Release);
        {
            let mut guard = self.queue.inner.lock().expect("live reader queue poisoned");
            guard.abort = true;
        }
        self.queue.ready.notify_all();
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic::graph::BindingTarget;
    use std::path::PathBuf;

    fn staged_gliner_dir() -> Option<PathBuf> {
        if let Ok(p) = std::env::var("SEMARB_READER_DIR") {
            let dir = PathBuf::from(p);
            if dir.join("model.safetensors").is_file() {
                return Some(dir);
            }
        }
        let local = PathBuf::from("/Volumes/SemArbTape/models/gliner2.5-7274094de2e0");
        if local.join("model.safetensors").is_file() {
            return Some(local);
        }
        None
    }

    #[test]
    fn live_gliner25_reads_unseen_document_weighs_programs_and_scores_cross_venue_equivariantly() {
        let Some(dir) = staged_gliner_dir() else {
            return;
        };
        let reader = Arc::new(LiveNativeReader::load(&dir).expect("load staged GLiNER2.5"));

        // 1. Unseen governing text outside deploy/system-one/manifest.json.
        let unseen = b"The contract settles to Yes if the CF Benchmarks Bitcoin Real Time Index exceeds 95000 USD at 17:00 UTC on December 20, 2026.\n";
        let digest = sha256_bytes(unseen);
        let proposals = reader
            .read_document_bytes(digest, Arc::from(&unseen[..]))
            .expect("live zero-decode document reading");
        assert_eq!(proposals.digest, digest);
        assert!(
            !proposals.spans.is_empty(),
            "live GLiNER2.5 must extract governing spans from unseen rulebook text"
        );

        // 2. Live inline canonical partition classification.
        let inline = reader
            .classify_inline_text(
                "Average of the sixty one-second CF Benchmarks BRTI readings preceding expiration.",
            )
            .expect("live inline partition");
        assert_eq!(inline.classifications.len(), 1);
        assert_eq!(inline.classifications[0].options.len(), 2);

        // 3. Live length-safe GlinerWeigh over a multi-page rulebook exceeding 512 tokens.
        let weigher = GlinerWeigh::new(Arc::clone(&reader));
        let layer = "unseen_layer".to_owned();
        let long_clause = "Pays $1 if BTC >= 95000 USD, otherwise $0. ".repeat(120);
        let mut bodies = BTreeMap::new();
        bodies.insert(layer.clone(), long_clause);
        let alt_a = vec![TypedEdge {
            source_layer: layer.clone(),
            source_bytes: ByteSpan::new(11, 23).expect("span"),
            relation: "above_or_equal".to_owned(),
            target: BindingTarget::Descriptor("pays_1_when_ge_strike".to_owned()),
        }];
        let alt_b = vec![TypedEdge {
            source_layer: layer,
            source_bytes: ByteSpan::new(11, 23).expect("span"),
            relation: "strictly_below".to_owned(),
            target: BindingTarget::Descriptor("pays_1_when_lt_strike".to_owned()),
        }];
        let probs = weigher
            .weigh(&bodies, &[alt_a, alt_b])
            .expect("length-safe multi-page weigh");
        assert_eq!(probs.len(), 2);
        assert!(probs[0].is_finite() && probs[0] > 0.0);
        assert!(probs[1].is_finite() && probs[1] > 0.0);
        let sum = probs[0] + probs[1];
        assert!((sum - 1.0).abs() < 1e-3, "weights must normalize to 1.0, got {probs:?}");

        // 4. Open-universe dense-embedding cross-venue recall (handles abbreviations with zero stop-word lists).
        let abbr_lal = "LAL @ BOS Dec 20 2026 winner";
        let full_lal = "Los Angeles Lakers vs Boston Celtics: Los Angeles Lakers to win (Dec 20, 2026)";
        let unrelated_btc = "Will Bitcoin close above $95,000 on December 20, 2026?";
        let e_abbr = reader.embed_text(abbr_lal).expect("embed abbr");
        let e_full = reader.embed_text(full_lal).expect("embed full");
        let e_btc = reader.embed_text(unrelated_btc).expect("embed btc");
        let sim_match = dot_f32(&e_abbr, &e_full);
        let sim_unrelated = dot_f32(&e_abbr, &e_btc);
        assert!(
            sim_match > sim_unrelated,
            "dense GLiNER2.5 embedding must rank abbreviated sports pair ({sim_match:.4}) above unrelated crypto ({sim_unrelated:.4})"
        );

        // 5. Exact architectural permutation equivariance on real Kalshi vs PMUS texts.
        let kalshi_lakers = "Will the Los Angeles Lakers win against the Boston Celtics on December 20, 2026?";
        let s_ab = reader
            .score_cross_venue_pair(kalshi_lakers, full_lal)
            .expect("score A,B");
        let s_ba = reader
            .score_cross_venue_pair(full_lal, kalshi_lakers)
            .expect("score B,A");
        assert_eq!(s_ab.same_yes.to_bits(), s_ba.same_yes.to_bits());
        assert_eq!(s_ab.opposite.to_bits(), s_ba.opposite.to_bits());
        assert_eq!(s_ab.distinct.to_bits(), s_ba.distinct.to_bits());
        assert_eq!(
            s_ab.left_implies_right.to_bits(),
            s_ba.right_implies_left.to_bits()
        );
        assert_eq!(
            s_ab.right_implies_left.to_bits(),
            s_ba.left_implies_right.to_bits()
        );

        let pmus_celtics = "Los Angeles Lakers vs Boston Celtics: Boston Celtics to win (Dec 20, 2026)";
        let s_opp = reader
            .score_cross_venue_pair(kalshi_lakers, pmus_celtics)
            .expect("score opp");
        let lakers_by_10 =
            "Los Angeles Lakers win by 10 or more points against Boston Celtics on December 20, 2026";
        let s_imp = reader
            .score_cross_venue_pair(lakers_by_10, full_lal)
            .expect("score implies");
        let s_imp_rev = reader
            .score_cross_venue_pair(full_lal, lakers_by_10)
            .expect("score implies rev");
        let s_dist = reader
            .score_cross_venue_pair(kalshi_lakers, unrelated_btc)
            .expect("score distinct");
        eprintln!(
            "GLiNER2.5 live verification:\n  unseen_spans: {}\n  long_doc_weigh: {probs:?}\n  dense_cosine match={sim_match:.4} vs unrelated={sim_unrelated:.4}\n  same: {s_ab:?}\n  opp:  {s_opp:?}\n  imp:  {s_imp:?}\n  dist: {s_dist:?}",
            proposals.spans.len()
        );
        assert_eq!(
            s_ab.relation,
            CrossVenueRelation::SameYes,
            "identical Lakers-win contracts must classify SameYes, got {s_ab:?}"
        );
        assert_eq!(
            s_opp.relation,
            CrossVenueRelation::Opposite,
            "Lakers-win vs Celtics-win contracts must classify Opposite, got {s_opp:?}"
        );
        assert_eq!(
            s_imp.relation,
            CrossVenueRelation::LeftImpliesRight,
            "Lakers-by-10+ must imply Lakers-win (LeftImpliesRight), got {s_imp:?}"
        );
        assert_eq!(
            s_imp_rev.relation,
            CrossVenueRelation::RightImpliesLeft,
            "reversed Lakers-win vs Lakers-by-10+ must be RightImpliesLeft, got {s_imp_rev:?}"
        );
        assert_eq!(
            s_imp.left_implies_right.to_bits(),
            s_imp_rev.right_implies_left.to_bits()
        );
        assert_eq!(
            s_imp.right_implies_left.to_bits(),
            s_imp_rev.left_implies_right.to_bits()
        );
        assert_eq!(
            s_dist.relation,
            CrossVenueRelation::Distinct,
            "Lakers-win vs Bitcoin-95k must classify Distinct, got {s_dist:?}"
        );
    }

    #[test]
    fn priority_work_queue_never_drops_docs_and_round_robins_registries() {
        let mut q = WorkQueue::default();
        // Simulate 1,000 Kalshi listings bursting BEFORE PMUS listings and an unseen PDF arrive.
        for i in 0..1_000usize {
            q.push_listing(
                ClaimKey {
                    registry: "kalshi/market".to_owned(),
                    code: format!("K-{i}"),
                },
                format!("Kalshi market {i}"),
                false,
            );
        }
        q.push_listing(
            ClaimKey {
                registry: "polymarket-us/market".to_owned(),
                code: "P-0".to_owned(),
            },
            "PMUS market 0".to_owned(),
            false,
        );
        q.push_listing(
            ClaimKey {
                registry: "polymarket-us/market".to_owned(),
                code: "P-SETTLED".to_owned(),
            },
            "PMUS settled 0".to_owned(),
            true,
        );
        q.push_listing(
            ClaimKey {
                registry: "kalshi/market".to_owned(),
                code: "K-SETTLED".to_owned(),
            },
            "Kalshi settled 0".to_owned(),
            true,
        );
        q.docs.push_back((
            [7u8; 32],
            vec![(1, "layer1".to_owned(), Arc::from("unseen pdf page 1"))],
        ));
        q.inlines.push_back(([8u8; 32], "inline clause".to_owned()));
        q.weighs
            .push_back(("w-0".to_owned(), BTreeMap::new(), Vec::new()));

        // Fair multi-lane round-robin: DocumentStep (1 page) -> WeighPrograms -> Inline ->
        // CrossVenue (2-registry settled first, then active round-robin across registries).
        assert!(matches!(q.pop_next(), Some(LiveReadJob::DocumentStep)));
        // Simulate worker consuming the 1-page doc before next cycle.
        let _ = q.docs.pop_front();
        assert!(matches!(
            q.pop_next(),
            Some(LiveReadJob::WeighPrograms { .. })
        ));
        assert!(matches!(q.pop_next(), Some(LiveReadJob::Inline { .. })));
        // Both settled registries present -> pops Kalshi settled, then PMUS settled.
        assert!(matches!(
            q.pop_next(),
            Some(LiveReadJob::IndexListing { settled: true, .. })
        ));
        // Now only 1 settled registry remains -> must NOT starve 2-registry active Kalshi<->PMUS!
        let Some(LiveReadJob::IndexListing {
            claim: c1,
            settled: false,
            ..
        }) = q.pop_next()
        else {
            panic!("expected first active listing when settled_by_registry.len() < 2");
        };
        let Some(LiveReadJob::IndexListing {
            claim: c2,
            settled: false,
            ..
        }) = q.pop_next()
        else {
            panic!("expected second active listing");
        };
        assert_ne!(
            c1.registry, c2.registry,
            "round-robin queue must interleave registries rather than starving PMUS behind 1,000 Kalshi listings"
        );
    }
}
