//! Observations are immutable and carry no parameter-dependent tensors. A late
//! label can therefore train the *current* reader without seeing a later book,
//! source revision or balance. The temporal filter is indexed by subject, not
//! by the order of unrelated events in a batch.
use crate::{
    encode,
    number::{count_of, float_of, float_of_usize, integer, rational, since, NUMBER},
    Subject,
};
use exact::{
    name::{Agreement, Scoped, Source},
    num::{Mag, Q},
    schema::{BookLevel, Digest, ParamValue, SourceVersion},
};
use reading::{
    archive::Prior,
    corpus::{Corpus, Document, DocumentError, Rulebook},
    processor::Processor,
    source_text::{Fault, PassageText, SourceText},
};
use super::memory::{Code, Recall};
use super::network::Coder;
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::{scoped_key, Key, Stamp, Transition, View};

pub fn value(q: &Q) -> Result<f32, String> {
    let [zero, negative, log] = rational(q);
    if zero == 1. {
        return Ok(0.);
    }
    let v = (log * 32.).exp2();
    if !v.is_finite() || v == 0. {
        return Err("rational outside model range".into());
    }
    Ok(if negative == 1. { -v } else { v })
}
const CHANNELS: usize = encode::SETS; // bid, offer, terms, legs. Source bytes go through the Reader.
pub(super) const F: usize = encode::KINDS + encode::WIDTH + CHANNELS * (1 + encode::MEMBER);
pub(super) type Features = [f32; F];
fn vector(row: encode::Encoded) -> Features {
    let mut x = [0.; F];
    x[row.kind.index()] = 1.;
    let sets = encode::KINDS + encode::WIDTH;
    x[encode::KINDS..sets].copy_from_slice(&row.row);
    // Members form multisets. Sort the summands, never the event stream.
    let mut members = row.members;
    members.sort_unstable_by(|a, b| {
        a.at.iter()
            .zip(&b.at)
            .fold(std::cmp::Ordering::Equal, |ord, (x, y)| {
                ord.then_with(|| x.total_cmp(y))
            })
    });
    let mut n = [0; CHANNELS];
    for m in members {
        let i = m.set.index();
        n[i] += 1;
        let begin = sets + i * (encode::MEMBER + 1) + 1;
        for (v, y) in x[begin..].iter_mut().zip(m.at) {
            *v += y;
        }
    }
    for (group, count) in x[sets..]
        .as_chunks_mut::<{ encode::MEMBER + 1 }>()
        .0
        .iter_mut()
        .zip(n)
    {
        group[0] = count_of(count);
        if count > 0 {
            for y in &mut group[1..] {
                *y /= float_of_usize(count)
            }
        }
    }
    x
}

/// What the history computes with that the model learns: the filters' decay rates and the recall
/// maps (`NEIGHBORHOOD.md`). Both come from one checkpoint's weights, together.
#[derive(Clone)]
pub struct Learned {
    pub rates: Vec<f32>,
    pub recall: Recall,
    /// Codes the statements of each newly tracked subject, before any recall reads it.
    pub coder: Arc<Coder>,
}

/// One tracked subject, at the row the memory knows it by: rows are in the order subjects were
/// first tracked, so ties in recall go to the earlier.
struct Track {
    /// [`Subject::kind`] of the subject tracked.
    kind: usize,
    wall: u64,
    latest: Features,
    mean: Features,
    variance: Features,
    samples: u64,
    filtered: Vec<Features>,
    filtered_grad: Vec<Features>,
}
type BlobLoader = Box<dyn Fn(&[u8; 32]) -> Result<Vec<u8>, String> + Send>;
#[derive(Default)]
pub struct History {
    loader: Option<BlobLoader>,
    prior: Option<Arc<Prior>>,
    rates: Vec<f32>,
    stamp: Option<Stamp>,
    next: u64,
    /// Each tracked subject's row, by its key.
    rows: BTreeMap<Vec<u8>, usize>,
    tracks: Vec<Track>,
    memory: super::memory::Memory,
    /// Whether recall is also ranked exhaustively, at every observation whose ordinal is a power
    /// of two, and how many observations there have been.
    audit: bool,
    observations: u64,
    /// Subjects coded since the history began, and the time coding them took.
    coded: u64,
    coding_ns: u128,
    /// Every citation the tape makes that locates no passage in the document it cites, by the key
    /// its passage would have: what is read of that document is its whole text.
    unlocated: BTreeSet<[u8; 32]>,
    /// Legs of combinations the history read whose instrument the view did not hold then.
    unstated_legs: u64,
    coder: Option<Arc<Coder>>,
    /// Subjects first tracked since the last coding, with their rows, in that order, whose
    /// statements the tape may state: listings and governing sources.
    uncoded: Vec<(Subject, usize)>,
    last_scale: BTreeMap<Key, f32>,
    reported_by_quantity: BTreeMap<Key, BTreeSet<Vec<u8>>>,
    /// Every text's tokens this run has read, by the text's key: a passage stated inline, a
    /// document whole, or a passage cited from one. Tokens are a function of the text, so a text a
    /// run meets again (a leg every combination of it states, a document every row of its venue
    /// cites) is tokenized once, and a document is not read again to cut a passage already cut.
    sources: BTreeMap<[u8; 32], Arc<Vec<u32>>>,
}
#[derive(Clone)]
pub struct Text {
    pub version: SourceVersion,
    /// Distinct content/span identity so two cited passages from one reference
    /// document never collide during minibatch deduplication.
    pub key: [u8; 32],
    pub tokens: Arc<Vec<u32>>,
}
#[derive(Clone)]
pub struct Observation {
    pub cut: u64,
    pub at: Stamp,
    pub listing: Key,
    pub origin: String,
    pub book_seq: Option<u64>,
    pub sources: Vec<Text>,
    pub missing_sources: usize,
    /// The chance this observation was drawn with, one in this many: 1 where every change is
    /// observed, the sample's stated chance where observations are drawn (`HORIZONS.md`).
    pub one_in: u64,
    pub bid: Option<f32>,
    pub ask: Option<f32>,
    pub last_print: Option<f32>,
    /// Public complement award cap from `reading::outcome::Compiler`, never an observed grade.
    pub payout_limit: Option<f32>,
    /// Public premium/contract award scale from `reading::outcome::Compiler`, never a spelling match.
    pub settlement_scale: Option<f32>,
    /// Last positive wire quote or print observed for this listing before or at this cut.
    pub reference_scale: Option<f32>,
    /// The quotes a read of a price is stated from, exactly, each with the venue's step there:
    /// the bid, the ask and the last print, where they stand (`HORIZONS.md`, section 3). The
    /// replay states them; the history does not price.
    pub quotes: [Option<super::Quote>; 3],
    pub(super) latest: Arc<Features>,
    /// Every subject bearing on this observation, each its own token (`NEIGHBORHOOD.md`).
    pub(super) neighbors: Arc<Vec<Neighbor>>,
    /// The listing's own statements (its declared texts), which code the row's recall query.
    pub(super) statements: Vec<Text>,
    pub(super) declaration: Arc<Features>,
    pub(super) variance: Arc<Features>,
    pub(super) filtered: Arc<Vec<Features>>,
    pub(super) filtered_grad: Arc<Vec<Features>>,
    pub(super) filter_rates: Arc<Vec<f32>>,
    pub(super) own: Arc<Features>,
    pub(super) touch: [f32; TOUCH],
}
/// How many subjects' statements go to the reader in one coding pass.
// classified(measured_machine): subjects coded per reader forward
const CODING_BATCH: usize = 256;

/// One subject bearing on an observation, as it stood at the observation's cut.
#[derive(Clone)]
pub(super) struct Neighbor {
    /// [`Subject::kind`]: the network embeds it and projects the features through its own map.
    pub(super) kind: usize,
    /// Its text code, when the tape states text about it.
    pub(super) code: Option<Code>,
    /// Whether the listing's own declaration links it, or recall found it.
    pub(super) declared: bool,
    pub(super) latest: Features,
    /// How long before the observation the subject last moved, by the recording's wall stamps, as a
    /// signed interval of nanoseconds ([`integer`]). The history advances in cut order, so a
    /// neighbour's state never comes from after the observation; a receipt's stamp need not rise
    /// with its cut, though, so the interval is negative where the tape stamps the neighbour's last
    /// move after the observation.
    pub(super) age: [f32; NUMBER],
}
// classified(measured_machine): fixed book-touch feature vector width (36 slots in History::observe)
pub(super) const TOUCH: usize = 36;
impl Observation {
    /// Positive quotation/award scale of this observation strictly from compiled settlement
    /// terms or observed wire quotes/prints, never a fabricated constant or name spelling.
    pub fn scale(&self) -> Option<f32> {
        let quote = match (self.bid, self.ask) {
            (Some(x), Some(y)) => Some(x.abs().max(y.abs())),
            (Some(x), None) | (None, Some(x)) => Some(x.abs()),
            (None, None) => None,
        };
        quote
            .filter(|s| s.is_finite() && *s > 0.)
            .or_else(|| {
                self.last_print
                    .map(f32::abs)
                    .filter(|s| s.is_finite() && *s > 0.)
            })
            .or_else(|| self.payout_limit.filter(|s| s.is_finite() && *s > 0.))
            .or_else(|| self.settlement_scale.filter(|s| s.is_finite() && *s > 0.))
            .or_else(|| self.reference_scale.filter(|s| s.is_finite() && *s > 0.))
    }
}
/// The tokens of a passage a declaration states inline (`ParamValue::Inline`), as the history
/// reads it. A sweep that keeps readings ahead of a pass (`zstar-state texts`) tokenizes the
/// declarations' passages here too, so what it keeps is what the pass looks for.
pub fn inline_tokens(bytes: &[u8], processor: &Processor) -> Result<Vec<u32>, String> {
    let text = std::str::from_utf8(bytes).map_err(|_| "inline passage is not UTF-8")?;
    processor.raw_ids(text)
}
fn level(out: &mut [f32], side: Option<&BookLevel>) -> Result<Option<f32>, String> {
    let Some(v) = side else { return Ok(None) };
    out[0] = 1.;
    out[1..4].copy_from_slice(&rational(&v.price));
    out[4..7].copy_from_slice(&rational(&v.qty));
    Ok(Some(value(&v.price)?))
}
impl History {
    pub fn with_learned(learned: Learned) -> Result<Self, String> {
        let mut history = Self::default();
        history.set_learned(learned)?;
        Ok(history)
    }
    /// A history with filter rates and no recall: for the filter's own controls, which need no model.
    #[cfg(test)]
    pub(super) fn with_rates(rates: Vec<f32>) -> Result<Self, String> {
        Self::check_rates(&rates)?;
        Ok(Self {
            rates,
            ..Self::default()
        })
    }
    /// The blob read this history reads stored bodies through, as a retained document's reader
    /// takes it.
    fn blob_read(&self) -> Option<view::BlobRead<'_>> {
        match &self.loader {
            Some(load) => Some(load.as_ref()),
            None => None,
        }
    }

    pub fn with_blobs(
        learned: Learned,
        load: impl Fn(&[u8; 32]) -> Result<Vec<u8>, String> + Send + 'static,
        prior: Option<Arc<Prior>>,
    ) -> Result<Self, String> {
        let mut history = Self {
            loader: Some(Box::new(load)),
            prior,
            ..Self::default()
        };
        history.set_learned(learned)?;
        Ok(history)
    }
    fn check_rates(rates: &[f32]) -> Result<(), String> {
        if rates.is_empty() || rates.iter().any(|r| !r.is_finite() || *r <= 0.0) {
            return Err("invalid learned filter decay rates".into());
        }
        Ok(())
    }
    /// Take what the model has learned that the history computes with, after every optimizer step
    /// and at every start: the positive continuous-time decay rates (in s^-1) from its `log_rates`,
    /// its recall maps and its coder. The memory indexes content, so new maps rekey nothing.
    pub fn set_learned(&mut self, learned: Learned) -> Result<(), String> {
        let Learned {
            rates,
            recall,
            coder,
        } = learned;
        if !self.rates.is_empty() && rates.len() != self.rates.len() {
            return Err("filter scale count changed".into());
        }
        Self::check_rates(&rates)?;
        self.rates = rates;
        self.coder = Some(coder);
        self.memory.set_maps(recall);
        Ok(())
    }
    pub fn next(&self) -> u64 {
        self.next
    }
    pub fn reset(&mut self, next: u64) -> Result<(), String> {
        let loader = self.loader.take();
        let prior = self.prior.take();
        let rates = std::mem::take(&mut self.rates);
        let mut memory = std::mem::take(&mut self.memory);
        memory.clear();
        let coder = self.coder.take();
        *self = Self {
            next,
            loader,
            prior,
            rates,
            memory,
            audit: self.audit,
            observations: self.observations,
            coded: self.coded,
            coding_ns: self.coding_ns,
            unlocated: std::mem::take(&mut self.unlocated),
            unstated_legs: self.unstated_legs,
            coder,
            ..Self::default()
        };
        Ok(())
    }
    fn track(&self, key: &[u8]) -> Option<&Track> {
        self.rows.get(key).map(|&row| &self.tracks[row])
    }
    /// Also rank every placed subject exhaustively at observations 1, 2, 4, 8, … and count in the
    /// census how many of that ranking's subjects recall returned: about 20 audits in a million
    /// observations, each a scan of every subject. For replay; serving never stalls on one.
    pub fn audit_recall(&mut self) {
        self.audit = true;
    }
    /// What recall has cost, and how near the exhaustive ranking it came where audited.
    pub fn recall_census(&self) -> super::memory::RecallCensus {
        let mut census = self.memory.census();
        census.unlocated_citations = self.unlocated.len();
        census.unstated_legs = self.unstated_legs;
        census.coded = self.coded;
        census.coding_ns = self.coding_ns;
        if let Some(coder) = &self.coder {
            (census.readings_read, census.readings_found) = coder.counts();
        }
        census
    }
    /// Code every subject first tracked since the last coding, from its own statements, before any
    /// recall reads the memory. Subjects the tape states no text about keep no code.
    fn code_uncoded(&mut self, view: &View, processor: &Processor, only: Option<&[usize]>) -> Result<(), String> {
        if self.uncoded.is_empty() {
            return Ok(());
        }
        // A code is computed when something first reads it: every subject where recall reads the
        // memory, else only the rows named (a row's declared links).
        let (uncoded, waiting): (Vec<_>, Vec<_>) = std::mem::take(&mut self.uncoded)
            .into_iter()
            .partition(|(_, row)| only.is_none_or(|rows| rows.contains(row)));
        self.uncoded = waiting;
        if uncoded.is_empty() {
            return Ok(());
        }
        let started = std::time::Instant::now();
        let coder = Arc::clone(self.coder.as_ref().ok_or("subjects to code, and no coder")?);
        let mut stated: Vec<(usize, Vec<Text>)> = Vec::new();
        for (subject, row) in &uncoded {
            let texts = self.statements(view, subject, processor)?;
            if !texts.is_empty() {
                stated.push((*row, texts));
            }
        }
        for batch in stated.chunks(CODING_BATCH) {
            let groups: Vec<&[Text]> = batch.iter().map(|(_, t)| t.as_slice()).collect();
            let codes = coder.codes(&groups)?;
            for ((row, _), code) in batch.iter().zip(codes) {
                self.memory.set_code(*row, code, &self.tracks[*row].latest)?;
            }
        }
        self.coded += u64::try_from(stated.len()).map_err(|_| "a count of subjects")?;
        self.coding_ns += started.elapsed().as_nanos();
        Ok(())
    }
    /// What the tape states about `subject` in text: the inline passages of an agreement's resolved
    /// terms, a listing's or not; a governing
    /// source's passages that the venue terms cite from its active version at this cut, read as
    /// rows read a cited passage, or its whole text where no declaration cites it.
    fn statements(&mut self, view: &View, subject: &Subject, processor: &Processor) -> Result<Vec<Text>, String> {
        match subject {
            Subject::Agreement(agreement) => {
                // A listing the venue states as a combination of others says what its legs say:
                // its own texts render them (a Kalshi combination's title is each leg's side and
                // title), so it is read through its legs' own statements and makes no reading of
                // its own. A leg the view does not hold yet says nothing, and is counted.
                if let Some(listing) = view.listing(agreement) {
                    if !listing.legs.is_empty() {
                        let mut texts = Vec::new();
                        for leg in &listing.legs {
                            let id = leg.instrument.id();
                            let of = Agreement::of(Scoped::of(id.registry(), id.code()));
                            match self.own_statements(view, &of, processor)? {
                                Some(stated) => texts.extend(stated),
                                None => self.unstated_legs += 1,
                            }
                        }
                        texts.sort_by_key(|t| t.key);
                        texts.dedup_by(|a, b| a.key == b.key);
                        return Ok(texts);
                    }
                }
                Ok(self.own_statements(view, agreement, processor)?.into_iter().flatten().collect())
            }
            Subject::Source(source) => {
                let Some(record) = view
                    .source_lineage(source)
                    .filter(|lineage| !lineage.has_conflict())
                    .and_then(|lineage| lineage.active())
                else {
                    return Ok(Vec::new());
                };
                let bytes: Arc<[u8]> = if let Some(body) = &record.body {
                    Arc::from(body.bytes(self.blob_read())?.as_ref())
                } else if record.body_stored {
                    let load = self.loader.as_ref().ok_or("stored source requires blob reader")?;
                    let digest = record
                        .version
                        .digest
                        .bytes()
                        .try_into()
                        .map_err(|_| "source digest length")?;
                    Arc::from(load(digest)?)
                } else {
                    return Ok(Vec::new());
                };
                let doc = Document::of(record.version.clone(), bytes)
                    .map_err(|e| format!("source digest: {e:?}"))?;
                let cited: Vec<view::TermCitation> = view
                    .venue_terms()
                    .values()
                    .flat_map(|term| term.provenance.iter())
                    .cloned()
                    .collect();
                self.governing(&cited, &doc, processor)
            }
            Subject::Intervention(_) | Subject::Reported { .. } | Subject::Desk => Ok(Vec::new()),
        }
    }
    /// What is read of a governing document, by rows and by codes alike: the passages `citations`
    /// name in its version that the tape locates in it, or its whole text where it locates none. A
    /// row passes its own listing's citations; a source's code passes every venue term's.
    fn governing(
        &mut self,
        citations: &[view::TermCitation],
        doc: &Document,
        processor: &Processor,
    ) -> Result<Vec<Text>, String> {
        let mut texts = Vec::new();
        for citation in citations.iter().filter(|c| &c.version == doc.version()) {
            if let Some(text) = self.cited_text(doc, citation, processor)? {
                texts.push(text);
            }
        }
        if texts.is_empty() {
            return Ok(vec![self.text(doc, processor)?]);
        }
        texts.sort_by_key(|t| t.key);
        texts.dedup_by(|a, b| a.key == b.key);
        Ok(texts)
    }
    /// An agreement's own inline passages, from its resolved terms: a listing's, or those of an
    /// agreement that is not a listing (a series, an event, a collection), resolved the same way.
    /// None where the view holds no such agreement.
    fn own_statements(
        &mut self,
        view: &View,
        agreement: &Agreement,
        processor: &Processor,
    ) -> Result<Option<Vec<Text>>, String> {
        let params = match view.listing(agreement) {
            Some(listing) => listing.params,
            None => match view.agreement_params(agreement) {
                Some(params) => params,
                None => return Ok(None),
            },
        };
        let mut texts = Vec::new();
        for p in &params {
            if let ParamValue::Inline { source, text } = &p.value {
                texts.push(self.inline(source, text.bytes(), processor)?);
            }
        }
        Ok(Some(texts))
    }
    /// A passage a writer states in a message itself, tokenized once per distinct text.
    fn inline(&mut self, source: &Source, bytes: &[u8], processor: &Processor) -> Result<Text, String> {
        let key: [u8; 32] = Sha256::digest(bytes).into();
        let version = SourceVersion {
            source: source.clone(),
            digest: Digest::from_bytes(&key).ok_or("inline digest")?,
        };
        if let Some(tokens) = self.sources.get(&key).cloned() {
            return Ok(Text {
                version,
                key,
                tokens,
            });
        }
        let tokens = Arc::new(inline_tokens(bytes, processor)?);
        self.sources.insert(key, Arc::clone(&tokens));
        Ok(Text {
            version,
            key,
            tokens,
        })
    }
    pub fn advance(&mut self, folded: &view::Folded, transition: &Transition) -> Result<(), String> {
        let view = &folded.view;
        use burn::tensor::ElementConversion;
        if self.rates.is_empty() {
            return Err("history missing learned filter rates".into());
        }
        let seq = transition.cut;
        let stamp = transition.stamp;
        if self.next != seq || seq.checked_add(1) != Some(view.cut_u64()) {
            return Err("non-contiguous observation or future view".into());
        }
        let now = Mag::from_u64(stamp.wall_ns);
        let scales = self.rates.len();
        for event in transition.events() {
            for subject in Subject::of_event(event) {
                let key = subject.key();
                if let Subject::Reported { quantity, .. } = &subject {
                    self.reported_by_quantity
                        .entry(scoped_key(quantity.id()))
                        .or_default()
                        .insert(key.clone());
                }
                let row = self.rows.get(&key).copied();
                let old = row.map(|r| &self.tracks[r]);
                let dt = old.map(|prev| since(&now, &Mag::from_u64(prev.wall)));
                let encoded = encode::event(event, &subject, stamp, dt.as_ref(), folded)
                    .map_err(|e| format!("event layout {} overflow", e.kind.index()))?
                    .ok_or("private event has no predictive coordinates")?;
                let latest = vector(encoded);
                // Continuous-time exponential filters parameterized by the model's learned
                // decay rates, paired with exact closed-form RTRL sensitivities ds_k/dlambda_k
                // so the optimizer learns the timescales directly from the recording.
                let mut filtered = vec![latest; scales];
                let mut filtered_grad = vec![[0.; F]; scales];
                let mut mean = latest;
                let mut variance = [0.; F];
                let mut samples = 1;
                if let Some(prev) = old {
                    samples += prev.samples;
                    let dt_s = if stamp.wall_ns > prev.wall {
                        f64::from(float_of(stamp.wall_ns - prev.wall)) * 1e-9
                    } else {
                        0.0
                    };
                    let n = float_of(samples);
                    for i in 0..F {
                        let x = latest[i];
                        let change = x - prev.mean[i];
                        mean[i] = prev.mean[i] + change / n;
                        variance[i] =
                            prev.variance[i] + (change * (x - mean[i]) - prev.variance[i]) / n;
                    }
                    for k in 0..scales {
                        let lam = f64::from(self.rates[k]);
                        let d = (-lam * dt_s).exp();
                        let d_f32 = d.elem::<f32>();
                        let om_d = (1.0 - d).elem::<f32>();
                        let dt_d = (dt_s * d).elem::<f32>();
                        let p_val = &prev.filtered[k];
                        let p_grad = &prev.filtered_grad[k];
                        let out_val = &mut filtered[k];
                        let out_grad = &mut filtered_grad[k];
                        for i in 0..F {
                            let diff = latest[i] - p_val[i];
                            out_val[i] = p_val[i] + om_d * diff;
                            out_grad[i] = d_f32 * p_grad[i] + dt_d * diff;
                        }
                    }
                }
                let track = Track {
                    kind: subject.kind(),
                    wall: stamp.wall_ns,
                    latest,
                    mean,
                    variance,
                    samples,
                    filtered,
                    filtered_grad,
                };
                match row {
                    Some(row) => {
                        self.memory.moved(row, &self.tracks[row].latest, &latest)?;
                        self.tracks[row] = track;
                    }
                    None => {
                        let row = self.tracks.len();
                        self.memory.track(row, subject.kind())?;
                        if matches!(subject, Subject::Agreement(_) | Subject::Source(_)) {
                            self.uncoded.push((subject.clone(), row));
                        }
                        self.rows.insert(key, row);
                        self.tracks.push(track);
                    }
                }
            }
        }
        self.next = view.cut_u64();
        self.stamp = Some(stamp);
        Ok(())
    }
    fn text(&mut self, doc: &Document, processor: &Processor) -> Result<Text, String> {
        let version = doc.version().clone();
        let key: [u8; 32] = version
            .digest
            .bytes()
            .try_into()
            .map_err(|_| "source digest length")?;
        if let Some(tokens) = self.sources.get(&key).cloned() {
            return Ok(Text {
                version,
                key,
                tokens,
            });
        }
        let text = SourceText::read(doc).map_err(|e| e.to_string())?;
        let mut ids = Vec::new();
        for page in 1..=text.page_count() {
            ids.extend(processor.raw_ids(text.page(page).ok_or("missing source page")?)?);
        }
        let tokens = Arc::new(ids);
        self.sources.insert(key, Arc::clone(&tokens));
        Ok(Text {
            version,
            key,
            tokens,
        })
    }
    /// Read only the exact verbatim span `[from..through]` established by a
    /// `TermCitation` (e.g. a two-sentence clause inside a 500 KB OpenAPI spec),
    /// preserving full fidelity without feeding unrelated specification boilerplate.
    /// None when the citation locates no passage in `doc`: the tape then states no passage of it,
    /// and the citation is counted in `unlocated`.
    fn cited_text(
        &mut self,
        doc: &Document,
        citation: &view::TermCitation,
        processor: &Processor,
    ) -> Result<Option<Text>, String> {
        let version = doc.version().clone();
        let mut h = Sha256::new();
        h.update(b"cited_passage\0");
        h.update(version.digest.bytes());
        h.update(citation.from.as_bytes());
        h.update([0]);
        h.update(citation.through.as_bytes());
        let key: [u8; 32] = h.finalize().into();
        // A citation the document was read once and did not locate says nothing, as it did then.
        if self.unlocated.contains(&key) {
            return Ok(None);
        }
        if let Some(tokens) = self.sources.get(&key).cloned() {
            return Ok(Some(Text {
                version,
                key,
                tokens,
            }));
        }
        let layer = SourceText::read(doc).map_err(|e| e.to_string())?;
        let [first, last] = match layer.quoted_passages(citation) {
            Ok(passages) => passages,
            Err(Fault::Span(DocumentError::Span)) => {
                self.unlocated.insert(key);
                return Ok(None);
            }
            Err(
                fault @ (Fault::Text(_)
                | Fault::Pdf(_)
                | Fault::Workbook(_)
                | Fault::Span(
                    DocumentError::Digest | DocumentError::Version | DocumentError::CompetingVersion,
                )),
            ) => return Err(fault.to_string()),
        };
        let bounds = |p: &PassageText| -> Result<(usize, std::ops::Range<usize>), String> {
            let small = |m: &Mag| -> Result<usize, String> {
                match m {
                    Mag::Small { value } => {
                        usize::try_from(*value).map_err(|_| "span overflow".into())
                    }
                    Mag::Wide { .. } => Err("wide span offset".into()),
                }
            };
            match p {
                PassageText::Verbatim(v) => Ok((1, small(v.span.start())?..small(v.span.stop())?)),
                PassageText::Pdf { page, bytes, .. } | PassageText::Cell { page, bytes, .. } => {
                    Ok((*page, bytes.clone()))
                }
            }
        };
        let (start_page, start_range) = bounds(&first)?;
        let (end_page, end_range) = bounds(&last)?;
        let mut ids = Vec::new();
        for page in start_page..=end_page {
            let body = layer.page(page).ok_or("missing cited source page")?;
            let lo = if page == start_page {
                start_range.start
            } else {
                0
            };
            let hi = if page == end_page {
                end_range.end
            } else {
                body.len()
            };
            let span = body
                .get(lo..hi)
                .ok_or("cited passage range out of bounds")?;
            ids.extend(processor.raw_ids(span)?);
        }
        let tokens = Arc::new(ids);
        self.sources.insert(key, Arc::clone(&tokens));
        Ok(Some(Text {
            version,
            key,
            tokens,
        }))
    }
    pub fn observe(
        &mut self,
        folded: &view::Folded,
        processor: &Processor,
        at: Stamp,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
    ) -> Result<Observation, String> {
        let view = &folded.view;
        let cut = self.next.checked_sub(1).ok_or("empty history")?;
        if self.memory.recalling() {
            self.code_uncoded(view, processor, None)?;
            let tracks = &self.tracks;
            self.memory.settle(&|row| &tracks[row].latest)?;
        }
        if self.stamp != Some(at)
            || view.cut_u64() != self.next
            || book_seq.is_some_and(|v| v > cut)
        {
            return Err("observation cut mismatch".into());
        }
        let mut touch = [0.; TOUCH];
        let mut bid = None;
        let mut ask = None;
        let listing_key = scoped_key(listing.id());
        if let Some(seq) = book_seq {
            let depth = |ladder: &view::Ladder| -> Q { ladder.iter().fold(Q::zero(), |sum, l| sum.add(&l.qty)) };
            let (best_bid, best_ask, bid_count, ask_count, bid_total_q, ask_total_q, when, is_full) =
                if let Some(b) = folded.market.book(origin, listing).filter(|b| b.cut == seq) {
                    (
                        b.bids.first(),
                        b.asks.first(),
                        b.bids.len(),
                        b.asks.len(),
                        depth(&b.bids),
                        depth(&b.asks),
                        b.updated_at,
                        true,
                    )
                } else if let Some(t) = folded.market.top(origin, listing).filter(|t| t.cut == seq) {
                    (
                        t.bids.first(),
                        t.asks.first(),
                        t.bids.len(),
                        t.asks.len(),
                        depth(&t.bids),
                        depth(&t.asks),
                        t.updated_at,
                        false,
                    )
                } else {
                    return Err("foreign book version".into());
                };
            bid = level(&mut touch[..7], best_bid.as_ref())?;
            ask = level(&mut touch[7..14], best_ask.as_ref())?;
            touch[14] = 1.;
            touch[15..18].copy_from_slice(&integer(&since(
                &Mag::from_u64(at.wall_ns),
                &Mag::from_u64(when.wall_ns),
            )));
            touch[24] = f32::from(is_full);
            touch[25] = count_of(bid_count);
            touch[26] = count_of(ask_count);
            touch[27..30].copy_from_slice(&rational(&bid_total_q));
            touch[30..33].copy_from_slice(&rational(&ask_total_q));
            let bid_total = value(&bid_total_q)?;
            let ask_total = value(&ask_total_q)?;
            let total_depth = bid_total + ask_total;
            if total_depth > 0. {
                touch[33] = (bid_total - ask_total) / total_depth;
            }
            if let (Some(b), Some(a)) = (bid, ask) {
                touch[34] = 1.;
                // The spread on the quote's own scale, the larger side.
                let widest = b.abs().max(a.abs());
                if widest > 0. {
                    touch[35] = (a - b) / widest;
                }
            }
            let live_quote = match (bid, ask) {
                (Some(x), Some(y)) => Some(x.abs().max(y.abs())),
                (Some(x), None) | (None, Some(x)) => Some(x.abs()),
                (None, None) => None,
            };
            if let Some(s) = live_quote.filter(|v| v.is_finite() && *v > 0.) {
                self.last_scale.insert(listing_key.clone(), s);
            }
        }
        let scales = self.rates.len();
        let mut latest = [0.; F];
        let mut variance = [0.; F];
        let mut filtered = vec![[0.; F]; scales];
        let mut filtered_grad = vec![[0.; F]; scales];
        if let Some(t) = self.track(&Subject::Agreement(listing.clone()).key()) {
            latest = t.latest;
            variance = t.variance;
            filtered = t.filtered.clone();
            filtered_grad = t.filtered_grad.clone();
        }
        let mut declared: Vec<Vec<u8>> = Vec::new();
        let mut declaration = [0.; F];
        let own = match self.track(&Subject::Intervention(listing.clone()).key()) {
            Some(t) => t.latest,
            None => [0.; F],
        };
        let mut sources = Vec::new();
        let mut missing_sources = 0;
        if let Some(book) = Rulebook::listing(view, listing) {
            let mut related = Vec::new();
            related.push(Subject::Source(book.listing.constituting_source.clone()).key());
            for leg in &book.listing.legs {
                related.push(Subject::Agreement(Agreement::of(leg.instrument.id().clone())).key());
            }
            for p in &book.listing.params {
                if let ParamValue::Agreement { agreement } = &p.value {
                    related.push(Subject::Agreement(agreement.clone()).key());
                }
                if let ParamValue::Legs { items } = &p.value {
                    for leg in items {
                        related.push(
                            Subject::Agreement(Agreement::of(leg.instrument.id().clone())).key(),
                        );
                    }
                }
                if let ParamValue::Source { source } = &p.value {
                    related.push(Subject::Source(source.clone()).key());
                }
                if let ParamValue::Quantity { quantity } = &p.value {
                    if let Some(reporters) =
                        self.reported_by_quantity.get(&scoped_key(quantity.id()))
                    {
                        for rep in reporters {
                            related.push(rep.clone());
                        }
                    }
                }
            }
            related.sort();
            related.dedup();
            declared = related;
            declaration = vector(
                encode::declaration(
                    &book.listing.params,
                    &book.listing.legs,
                    &Subject::Agreement(listing.clone()),
                    None,
                    Some(&Mag::from_u64(at.wall_ns)),
                )
                .map_err(|_| "terms overflow")?,
            );
            let corpus = Corpus::default();
            let closure = book.close(&corpus);
            missing_sources = closure.disputed.len();
            // Pre-tape archived documents are consulted ONLY when no on-tape lineage exists
            // for that source and the listing's own cited venue terms name that exact digest.
            let citations = match view.public_spec(&book.listing) {
                Ok(Some((term, _))) => term.provenance.as_slice(),
                Ok(None) | Err(_) => &[],
            };
            for doc in closure.documents {
                sources.extend(self.governing(citations, doc, processor)?);
            }
            for source in closure.owed {
                let matching_citation = citations.iter().find(|c| c.version.source == source);
                if let Some(lineage) = view.source_lineage(&source) {
                    if let Some(r) = (!lineage.has_conflict())
                        .then(|| lineage.active())
                        .flatten()
                        .filter(|r| r.observed_cut <= cut)
                    {
                        let bytes: Option<Arc<[u8]>> = if let Some(body) = &r.body {
                            Some(Arc::from(body.bytes(self.blob_read())?.as_ref()))
                        } else if r.body_stored {
                            let load = self
                                .loader
                                .as_ref()
                                .ok_or("stored source requires blob reader")?;
                            let digest = r
                                .version
                                .digest
                                .bytes()
                                .try_into()
                                .map_err(|_| "source digest length")?;
                            Some(Arc::from(load(digest)?))
                        } else {
                            None
                        };
                        if let Some(bytes) = bytes {
                            if r.body_len
                                .is_some_and(|n| usize::try_from(n) != Ok(bytes.len()))
                            {
                                return Err("wrong source length".into());
                            }
                            let doc = Document::of(r.version.clone(), bytes)
                                .map_err(|e| format!("source digest: {e:?}"))?;
                            sources.extend(self.governing(citations, &doc, processor)?);
                            continue;
                        }
                    }
                    // Never fall back to Prior when an on-tape lineage exists.
                    missing_sources += 1;
                    continue;
                }
                if let Some(prior) = &self.prior {
                    if let Some(citation) = matching_citation {
                        if let Ok(doc) = prior.document(citation, at.wall_ns) {
                            sources.extend(self.governing(citations, &doc, processor)?);
                            continue;
                        }
                    }
                }
                missing_sources += 1;
            }
            touch[18] = 1.;
            touch[19] = count_of(book.listing.obligations.len());
        }
        sources.sort_by_key(|a| a.key);
        sources.dedup_by(|a, b| a.key == b.key);
        touch[20] = count_of(sources.len());
        touch[21] = count_of(missing_sources);
        let phase =
            float_of(at.wall_ns % 86_400_000_000_000) / 86_400_000_000_000. * std::f32::consts::TAU;
        touch[22] = phase.sin();
        touch[23] = phase.cos();
        let reference_scale = self.last_scale.get(&listing_key).copied();
        // The listing's declared links, each its own token, then what recall finds among every
        // tracked subject; never the listing itself or the desk's own orders on it.
        let own_subject = Subject::Agreement(listing.clone());
        let statements = self.statements(view, &own_subject, processor)?;
        // A subject the history has no track of has no state to attend to.
        let own_rows: Vec<usize> = [
            own_subject.key(),
            Subject::Intervention(listing.clone()).key(),
        ]
        .iter()
        .filter_map(|key| self.rows.get(key).copied())
        .collect();
        let declared_rows: Vec<usize> = declared
            .iter()
            .filter_map(|key| self.rows.get(key).copied())
            .filter(|row| !own_rows.contains(row))
            .collect();
        let exclude: Vec<usize> = declared_rows.iter().chain(&own_rows).copied().collect();
        self.code_uncoded(view, processor, Some(&declared_rows))?;
        self.observations += 1;
        let audit = self.audit && self.observations.is_power_of_two();
        let recalled = {
            let own_code = self
                .rows
                .get(&own_subject.key())
                .and_then(|&row| self.memory.code(row))
                .copied();
            let tracks = &self.tracks;
            self.memory.recall(
                &latest,
                own_code.as_ref(),
                &exclude,
                &|r| &tracks[r].latest,
                audit,
            )?
        };
        let observed = Mag::from_u64(at.wall_ns);
        let neighbor = |row: usize, declared: bool| -> Neighbor {
            let t = &self.tracks[row];
            Neighbor {
                kind: t.kind,
                code: self.memory.code(row).copied(),
                declared,
                latest: t.latest,
                age: integer(&since(&observed, &Mag::from_u64(t.wall))),
            }
        };
        let mut neighbors: Vec<Neighbor> = Vec::new();
        for &row in &declared_rows {
            neighbors.push(neighbor(row, true));
        }
        for row in recalled {
            neighbors.push(neighbor(row, false));
        }
        Ok(Observation {
            cut,
            at,
            origin: origin.to_owned(),
            listing: listing_key,
            book_seq,
            sources,
            missing_sources,
            one_in: 1,
            bid,
            ask,
            last_print: None,
            payout_limit: None,
            settlement_scale: None,
            reference_scale,
            quotes: [None, None, None],
            latest: Arc::new(latest),
            neighbors: Arc::new(neighbors),
            statements,
            declaration: Arc::new(declaration),
            variance: Arc::new(variance),
            filtered: Arc::new(filtered),
            filtered_grad: Arc::new(filtered_grad),
            filter_rates: Arc::new(self.rates.clone()),
            own: Arc::new(own),
            touch,
        })
    }
    /// Record an observed positive print price as a wire quotation scale for this listing.
    pub fn record_print_scale(&mut self, listing: &Agreement, price: f32) {
        let mag = price.abs();
        if mag.is_finite() && mag > 0. {
            self.last_scale.insert(scoped_key(listing.id()), mag);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::Scoped;
    use exact::num::Q;
    use view::{Event, Op};

    /// A listing the venue states as a combination of others is read through its legs: its
    /// statements are its legs' own passages, each once, and its own rendering of them is not
    /// among them, so coding it makes no reading of its own. A leg the view does not hold yet says
    /// nothing and is counted, and a listing that states no legs reads its own passages as before.
    /// The combination is tape 2002Z's KXMVECROSSCATEGORY-S2026XYKP266ZGE2VBXYP-HUO3MTL5N as Kalshi
    /// stated it: five legs held long, a title and subtitle that render them, and Kalshi's shared
    /// disclaimer.
    #[test]
    fn a_combination_is_read_through_its_legs() -> Result<(), Box<dyn std::error::Error>> {
        use exact::name::{Asset, Quantity};
        use exact::num::{PosQ, Sign};
        use exact::schema::{Leg, Param};
        let reader = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let processor = Processor::load(&reader).map_err(|e| e.to_string())?;
        const DISCLAIMER: &str = "Kalshi is not affiliated, associated, authorized, endorsed by, or in any way officially connected with the Governing League. All trademarks, logos, and brand names are the property of their respective owners.";
        let market = |ticker: &str| Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()));
        let source = || Source::of(Scoped::of(b"source", b"kalshi_markets"));
        let inline = |name: &[u8], text: &str| Param {
            quantity: Quantity::of(Scoped::of(b"term", name)),
            value: ParamValue::Inline {
                source: source(),
                text: exact::text::Text::from_bytes(text.as_bytes()),
            },
        };
        let legs = [
            ("KXNFLPASSYDSPROT-26DEC14PITJAC-JACTLAWRENCE16-225", "Trevor Lawrence: 225+"),
            ("KXNFLRECYDSPROT-26DEC14PITJAC-JACBTHOMAS7-50", "Brian Thomas Jr.: 50+"),
            ("KXNFLRECYDSPROT-26DEC14PITJAC-JACJCAMERON19-30", "Josh Cameron: 30+"),
            ("KXNFLRECYDSPROT-26DEC14PITJAC-JACJMEYERS3-50", "Jakobi Meyers: 50+"),
            ("KXNFLRECYDSPROT-26DEC14PITJAC-PITDMETCALF4-30", "DK Metcalf: 30+"),
        ];
        let rendering: Vec<String> = legs.iter().map(|(_, title)| format!("yes {title}")).collect();
        let rendering = rendering.join(",");
        let combination = market("KXMVECROSSCATEGORY-S2026XYKP266ZGE2VBXYP-HUO3MTL5N");
        let stamp = |cut: u64| Stamp {
            wall_ns: cut,
            monotonic_ns: cut,
        };
        let mut folded = view::Folded::default();
        // Four of the five legs are declared, each with its own subtitle and the disclaimer.
        for (cut, (ticker, title)) in (1u64..).zip(legs.iter().take(4)) {
            folded.apply(
                cut,
                stamp(cut),
                &Event::ListingDeclared {
                    listing: market(ticker),
                    constituting_source: source(),
                    params: vec![inline(b"yes_sub_title", title), inline(b"rules_secondary", DISCLAIMER)],
                    legs: Vec::new(),
                },
            );
        }
        folded.apply(
            9,
            stamp(9),
            &Event::ListingDeclared {
                listing: combination.clone(),
                constituting_source: source(),
                params: vec![
                    inline(b"title", &rendering),
                    inline(b"yes_sub_title", &rendering),
                    inline(b"rules_secondary", DISCLAIMER),
                ],
                legs: legs
                    .iter()
                    .map(|(ticker, _)| Leg {
                        instrument: Asset::of(Scoped::of(b"kalshi market", ticker.as_bytes())),
                        sign: Sign::Pos,
                        ratio: PosQ::one(),
                    })
                    .collect(),
            },
        );
        let digest = |text: &str| -> [u8; 32] { Sha256::digest(text.as_bytes()).into() };
        let mut history = History::with_rates(vec![1.0])?;
        let stated = history.statements(&folded.view, &Subject::Agreement(combination), &processor)?;
        let keys: Vec<[u8; 32]> = stated.iter().map(|t| t.key).collect();
        let mut expected: Vec<[u8; 32]> = legs.iter().take(4).map(|(_, title)| digest(title)).collect();
        expected.push(digest(DISCLAIMER));
        expected.sort();
        assert_eq!(keys, expected, "its legs' own passages, each once");
        assert!(!keys.contains(&digest(&rendering)), "its rendering of its legs is not read");
        assert_eq!(history.unstated_legs, 1, "the leg the view does not hold");
        let one = history.statements(&folded.view, &Subject::Agreement(market(legs[0].0)), &processor)?;
        let mut own: Vec<[u8; 32]> = one.iter().map(|t| t.key).collect();
        own.sort();
        let mut expected_own = vec![digest(legs[0].1), digest(DISCLAIMER)];
        expected_own.sort();
        assert_eq!(own, expected_own, "a listing with no legs reads its own passages");
        Ok(())
    }

    /// Exact RTRL sensitivity `filtered_grad` must match central finite differences
    /// `(s(lambda + eps) - s(lambda - eps)) / (2 * eps)` across irregular timestamps.
    #[test]
    fn rtrl_filter_gradient_matches_finite_difference() {
        let listing = Agreement::of(Scoped::of(b"test", b"rtrl"));
        let steps: &[(u64, u64)] = &[
            (1_000_000_000, 10),
            (1_350_000_000, 25),
            (4_800_000_000, 7),
            (19_200_000_000, 42),
        ];
        let run = |lam: f32| -> (Features, Features) {
            let mut h = History::with_rates(vec![lam]).expect("rates");
            let mut view = view::Folded::default();
            for (seq, &(wall_ns, price)) in steps.iter().enumerate() {
                let cut = u64::try_from(seq).expect("seq");
                let stamp = Stamp {
                    wall_ns,
                    monotonic_ns: wall_ns,
                };
                let ev = Event::TradePrint {
                    origin: "test".into(),
                    listing: listing.clone(),
                    price: Q::from_u64(price),
                    qty: Q::one(),
                    side: None,
                    trade_id: String::new(),
                    event_ts: None,
                    sending_ts: None,
                };
                view.apply(cut, stamp, &ev);
                let transition = Transition {
                    cut,
                    stamp,
                    ops: vec![Op::Apply {
                        event: ev,
                        sequenced: true,
                        sending_wall_ns: None,
                    }],
                };
                h.advance(&view, &transition).expect("advance");
            }
            let t = &h.tracks[h.rows[&Subject::Agreement(listing.clone()).key()]];
            (t.filtered[0], t.filtered_grad[0])
        };

        let lam = 0.25f32;
        let eps = 1e-3f32;
        let (_, analytic) = run(lam);
        let (plus, _) = run(lam + eps);
        let (minus, _) = run(lam - eps);
        let mut max_err = 0.0f32;
        let mut max_mag = 0.0f32;
        for i in 0..F {
            let fd = (plus[i] - minus[i]) / (2.0 * eps);
            max_err = max_err.max((analytic[i] - fd).abs());
            max_mag = max_mag.max(analytic[i].abs());
        }
        assert!(
            max_mag > 1e-3,
            "expected nontrivial sensitivity, got {max_mag}"
        );
        assert!(
            max_err < 1e-3,
            "RTRL vs finite-difference mismatch: {max_err}"
        );
    }
}
