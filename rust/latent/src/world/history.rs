//! Observations are immutable and carry no parameter-dependent tensors. A late
//! label can therefore train the *current* reader without seeing a later book,
//! source revision or balance. The temporal filter is indexed by subject, not
//! by the order of unrelated events in a batch.
//!
//! Pillar 1 & Pillar 2:
//! - Every tracked subject maintains orthogonal persistent physical channels (`Physical`, `P = 71`)
//!   with exact `f64` reference anchors (`Anchor64`) and dual-clock filtering (6 learned
//!   continuous-time RTRL exponential filters with 1st + 2nd moments PLUS a learned event-index
//!   RTRL filter so `dt == 0` bursts are never dropped).
//! - `Subject::Reported` is queued and coded into semantic recall from declared `SeriesDescriptor`
//!   metadata + linked `subject_of` agreement statements (zero closed venue lists, zero spelling
//!   matches).
//! - Each `Neighbor` carries its full `Physical` state, multi-scale innovations, realized
//!   volatility, signed OFI/TFI, exact signed age, lifecycle flag, `leg_sign ∈ {-1, 0, +1}`, and
//!   whitened text code.

use super::memory::{Code, Recall};
use super::network::Coder;
use super::physical::{
    self, Anchor64, DualFilterStep, DualFilters, NeighborDynamics, Physical, P,
};
use crate::{
    encode,
    number::{count_of, float_of, float_of_usize, integer, rational, since, NUMBER},
    Subject,
};
use exact::{
    name::{Agreement, Quantity, Scoped, Source},
    num::{Mag, Sign, Q},
    schema::{BookLevel, Digest, Param, ParamValue, SourceVersion},
};
use reading::{
    archive::Prior,
    corpus::{Corpus, Document, DocumentError, Rulebook},
    processor::Processor,
    source_text::{Fault, PassageText, SourceText},
};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
};
use view::{scoped_key, Event, Key, Stamp, Transition, View};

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

/// Declarative metadata for a published reported series (populated from `codec::message::series_meanings()`
/// at the `desk` boundary without introducing any crate edge from `latent` to `codec`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeriesDescriptor {
    pub publisher: String,
    pub measure: String,
    pub roles: Vec<(String, String)>,
    pub unit: String,
    pub subject_registry: Option<String>,
}

/// What the history computes with that the model learns: the continuous-time filter decay rates,
/// the event-index filter decay rate, the recall maps, and the whitened text coder.
#[derive(Clone)]
pub struct Learned {
    pub rates: Vec<f32>,
    pub event_rate: f32,
    pub recall: Recall,
    /// Codes the statements of each newly tracked subject, before any recall reads it.
    pub coder: Arc<Coder>,
}

/// Lazily allocated 6-scale continuous-time RTRL filter state (allocated only once a tracked
/// subject receives a 2nd event, saving ~2.2 GB RAM and 1.35M heap allocations across 1-event
/// historical contracts during genesis).
struct MultiScale {
    filtered: Vec<Physical>,
    filtered_sq: Vec<Physical>,
    filtered_grad: Vec<Physical>,
}

impl MultiScale {
    fn from_first(scales: usize, init: Physical, init_sq: Physical) -> Self {
        Self {
            filtered: vec![init; scales],
            filtered_sq: vec![init_sq; scales],
            filtered_grad: vec![[0.0; P]; scales],
        }
    }
}

/// Canonical declarative text for a `Subject::Reported` series, shared identically between
/// `History::statements` and `zstar-state texts` so Format-2 reading cache keys always match.
pub fn reported_summary_text(
    publisher: &str,
    measure: &str,
    series: &str,
    stream_label: Option<&str>,
    desc: Option<&SeriesDescriptor>,
) -> String {
    let mut parts = vec![
        format!("publisher: {publisher}"),
        format!("measure: {measure}"),
        format!("series: {series}"),
    ];
    if let Some(label) = stream_label {
        if !label.is_empty() && label != series {
            parts.push(format!("label: {label}"));
        }
    }
    if let Some(desc) = desc {
        if !desc.unit.is_empty() {
            parts.push(format!("unit: {}", desc.unit));
        }
        for (role_k, role_v) in &desc.roles {
            parts.push(format!("{role_k}: {role_v}"));
        }
    }
    parts.join("; ")
}

/// Whether an event carries live executable market activity (a non-empty book snapshot, non-empty
/// book updates, or a trade print) that gives an `Agreement` non-zero physical state for
/// cross-claim recall. Unquoted/untraded zero-state declarations, empty book snapshots, and
/// one-shot unquoted RFQ flashes (e.g. 400k+ unquoted parlay combinations) still update physical
/// `Track` state and state memory, and still code on demand when explicitly queried
/// (`only.is_some()` / tick-zero / declared leg), without triggering bulk DeBERTa coding.
#[inline]
fn event_carries_market_activity(event: &Event) -> bool {
    match event {
        Event::BookSnapshot { bids, asks, .. } => !bids.is_empty() || !asks.is_empty(),
        Event::BookUpdates { updates, .. } => !updates.is_empty(),
        Event::TradePrint { .. } => true,
        Event::RfqSignal { .. }
        | Event::ListingDeclared { .. }
        | Event::AgreementTerms { .. }
        | Event::AccountTerms { .. }
        | Event::AccountLifecycle { .. }
        | Event::VenueTermDeclared(_)
        | Event::LifecycleSignal { .. }
        | Event::Determination { .. }
        | Event::SettlementFinalized { .. }
        | Event::StreamTick { .. }
        | Event::OfficialRelease { .. }
        | Event::ClockReading { .. }
        | Event::BalanceAttested { .. }
        | Event::CashPosting { .. }
        | Event::PositionEvidence { .. }
        | Event::PositionAttested { .. }
        | Event::WordStated { .. }
        | Event::OrderSubmitted { .. }
        | Event::OrderDispatched { .. }
        | Event::ForecastIssued { .. }
        | Event::Fill { .. }
        | Event::OrderState { .. }
        | Event::SourceServed { .. }
        | Event::AccountSourceServed { .. }
        | Event::AccountEvidence { .. }
        | Event::SourceUnavailable { .. }
        | Event::Maintenance { .. } => false,
    }
}

/// One tracked subject, at the row the memory knows it by: rows are in the order subjects were
/// first tracked, so ties in recall go to the earlier.
struct Track {
    /// [`Subject::kind`] of the subject tracked.
    kind: usize,
    /// Canonical subject storage key (owned so `evict_ended` removes `rows` / `stream_labels` in O(1)).
    key: Vec<u8>,
    /// Scoped agreement key for `Subject::Agreement`, clearing `last_scale` on eviction.
    listing_key: Option<Key>,
    wall: u64,
    latest: Physical,
    anchor: Anchor64,
    samples: u64,
    /// Monotonic generation stamped on creation/recycling so stale async codes never overwrite
    /// a newly recycled slot after `evict_ended`.
    generation: u64,
    has_market_activity: bool,
    queued_for_coding: bool,
    retired: bool,
    multi: Option<Box<MultiScale>>,
    event_filtered: Physical,
    event_filtered_sq: Physical,
    event_filtered_grad: Physical,
}

type BlobLoader = Box<dyn Fn(&[u8; 32]) -> Result<Vec<u8>, String> + Send>;

#[derive(Default)]
pub struct History {
    loader: Option<BlobLoader>,
    prior: Option<Arc<Prior>>,
    /// Identity digest of the recording tape being folded (for Pillar 6 cross-tape causality).
    tape: [u8; 32],
    rates: Vec<f32>,
    event_rate: f32,
    stamp: Option<Stamp>,
    next: u64,
    /// Each tracked subject's row, by its key (`O(1)` lookup without per-tick tree traversal).
    rows: HashMap<Vec<u8>, usize>,
    tracks: Vec<Track>,
    /// Monotonic counter stamped onto every newly allocated or recycled `Track`.
    next_generation: u64,
    /// Recycled `tracks` / `memory` row indices freed by [`History::evict_ended`].
    free_rows: Vec<usize>,
    /// Observable desk intervention features (`Subject::Intervention`) kept isolated from public tracks.
    intervention_latest: BTreeMap<Vec<u8>, Features>,
    memory: super::memory::Memory,
    /// Whether recall is also ranked exhaustively, at every observation whose ordinal is a power
    /// of two, and how many observations there have been.
    audit: bool,
    observations: u64,
    /// Subjects coded since the history began, and the time coding them took.
    coded: u64,
    coding_ns: u128,
    /// Every citation the tape makes that locates no passage in the document it cites.
    unlocated: BTreeSet<[u8; 32]>,
    /// Legs of combinations the history read whose instrument the view did not hold then.
    unstated_legs: u64,
    coder: Option<Arc<Coder>>,
    /// Priority subjects queued for immediate coding ahead of bulk cold-boot backlog
    /// (actively queried `own_row` / `declared_rows` in `observe_nonblocking` and live `Reported`
    /// benchmark feeds).
    priority_uncoded: Vec<(Subject, usize)>,
    /// Newly tracked subjects awaiting text coding: listings, governing sources, and reported series.
    uncoded: Vec<(Subject, usize)>,
    last_scale: BTreeMap<Key, f32>,
    reported_by_quantity: BTreeMap<Key, BTreeMap<Vec<u8>, Subject>>,
    /// Verbatim stream labels seen on `Event::StreamTick` keyed by subject key.
    stream_labels: BTreeMap<Vec<u8>, String>,
    /// Declarative series metadata keyed by `(publisher, measure)`.
    series_descriptors: BTreeMap<(String, String), SeriesDescriptor>,
    /// Every text's tokens this run has read, by the text's key.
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
    /// Identity digest of the tape this observation came from (Pillar 6 cross-tape causality).
    pub tape: [u8; 32],
    pub cut: u64,
    pub at: Stamp,
    pub listing: Key,
    pub origin: String,
    pub book_seq: Option<u64>,
    pub sources: Vec<Text>,
    pub missing_sources: usize,
    /// The chance this observation was drawn with, one in this many (`HORIZONS.md`).
    pub one_in: u64,
    pub bid: Option<f32>,
    pub ask: Option<f32>,
    pub last_print: Option<f32>,
    /// Public complement award cap from `reading::outcome::Compiler`, never an observed grade.
    pub payout_limit: Option<f32>,
    /// Public premium/contract award scale from `reading::outcome::Compiler`.
    pub settlement_scale: Option<f32>,
    /// Last positive wire quote or print observed for this listing before or at this cut.
    pub reference_scale: Option<f32>,
    /// The quotes a read of a price is stated from, exactly, each with the venue's step there.
    pub quotes: [Option<super::Quote>; 3],
    /// Realized 1-second tick standard deviation for physics-anchored horizon scale (Pillar 5).
    pub realized_vol_ticks: f32,
    /// Rolling trade+depletion flow rate (units / second) for physical queue-depletion anchor (Pillar 3/4/5).
    pub recent_flow_rate: f32,
    /// Maximum recall similarity score across recalled neighbors (Pillar 6 epistemic signal).
    pub recall_max_sim: f32,
    pub(super) latest: Arc<Physical>,
    /// Every subject bearing on this observation, each its own rich token (`NEIGHBORHOOD.md`, Pillar 1).
    pub(super) neighbors: Arc<Vec<Neighbor>>,
    /// The listing's own statements (its declared texts), which code the row's recall query.
    pub(super) statements: Vec<Text>,
    pub(super) declaration: Arc<Features>,
    pub(super) filtered: Arc<Vec<Physical>>,
    pub(super) filtered_std: Arc<Vec<Physical>>,
    pub(super) filtered_grad: Arc<Vec<Physical>>,
    pub(super) filter_rates: Arc<Vec<f32>>,
    pub(super) event_filtered: Arc<Physical>,
    pub(super) event_filtered_std: Arc<Physical>,
    pub(super) event_filtered_grad: Arc<Physical>,
    pub(super) event_rate: f32,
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
    /// Its whitened text code, when the tape states text about it.
    pub(super) code: Option<Code>,
    /// Whether the listing's own declaration links it, or recall found it.
    pub(super) declared: bool,
    /// Whether this neighbor subject has reached a closed/settled/finalized world state.
    pub(super) ended: bool,
    /// Combination leg sign (`+1` long, `-1` short, `0` non-leg / neutral).
    pub(super) leg_sign: i8,
    pub(super) latest: Physical,
    /// Fast/medium/slow innovations, realized volatility, and filtered OFI/TFI flow channels.
    pub(super) dynamics: NeighborDynamics,
    /// Signed age in nanoseconds (`integer`).
    pub(super) age: [f32; NUMBER],
    /// `asinh(signed_age_s)` for elapsed-time cross-attention bias.
    pub(super) age_log_s: f32,
    /// `1.0` when the tape stamped the neighbor after the observation's wall clock, else `0.0`.
    pub(super) age_is_neg: f32,
}

// classified(measured_machine): fixed book-touch feature vector width (36 slots in History::observe)
pub(super) const TOUCH: usize = 36;

// classified(wire_fact): nanoseconds in one 24-hour UTC day
const DAY_NS: u64 = 86_400_000_000_000;
// classified(wire_fact): nanoseconds per second
const NS_TO_S: f64 = 1e-9;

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
/// reads it.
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

    /// A history with filter rates and no recall: for filter and physical-channel controls.
    #[cfg(test)]
    pub(super) fn with_rates(rates: Vec<f32>, event_rate: f32) -> Result<Self, String> {
        Self::check_rates(&rates, event_rate)?;
        Ok(Self {
            rates,
            event_rate,
            ..Self::default()
        })
    }

    /// Bind this history to the identity digest of the recording tape being folded (Pillar 6).
    pub fn set_tape(&mut self, tape: [u8; 32]) {
        self.tape = tape;
    }

    /// Register declarative series metadata (from `codec::message::series_meanings()`) so
    /// `Subject::Reported` streams are coded semantically with zero spelling matches.
    pub fn register_series_descriptors(&mut self, descriptors: impl IntoIterator<Item = SeriesDescriptor>) {
        for desc in descriptors {
            self.series_descriptors
                .insert((desc.publisher.clone(), desc.measure.clone()), desc);
        }
    }

    /// Recent trade+depletion flow rate (units / second) tracked for `listing`.
    pub fn recent_flow_rate(&self, listing: &Agreement) -> f32 {
        match self.track(&Subject::Agreement(listing.clone()).key()) {
            Some(t) => t.anchor.recent_flow_rate(),
            None => 0.0,
        }
    }

    /// Exact `f64` tick step currently resolved for `listing`, if known.
    pub fn tick_step_f64(&self, listing: &Agreement) -> Option<f64> {
        self.track(&Subject::Agreement(listing.clone()).key())
            .and_then(|t| t.anchor.tick_step)
    }

    /// Strictly ex-ante scheduled time-to-expiry in nanoseconds for `listing` at `wall_ns`
    /// (`None` when unscheduled, `can_close_early`, or already past scheduled expiry).
    pub fn ex_ante_tte_ns(&self, listing: &Agreement, wall_ns: u64) -> Option<u64> {
        let exp = self
            .track(&Subject::Agreement(listing.clone()).key())?
            .anchor
            .ex_ante_expiry_ns?;
        exp.checked_sub(wall_ns)
    }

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

    fn check_rates(rates: &[f32], event_rate: f32) -> Result<(), String> {
        if rates.is_empty()
            || rates.iter().any(|r| !r.is_finite() || *r <= 0.0)
            || !event_rate.is_finite()
            || event_rate <= 0.0
        {
            return Err("invalid learned filter decay rates".into());
        }
        Ok(())
    }

    /// Take what the model has learned that the history computes with.
    pub fn set_learned(&mut self, learned: Learned) -> Result<(), String> {
        let Learned {
            rates,
            event_rate,
            recall,
            coder,
        } = learned;
        if !self.rates.is_empty() && rates.len() != self.rates.len() {
            return Err("filter scale count changed".into());
        }
        Self::check_rates(&rates, event_rate)?;
        self.rates = rates;
        self.event_rate = event_rate;
        self.coder = Some(coder);
        self.memory.set_maps(recall);
        Ok(())
    }

    pub fn next(&self) -> u64 {
        self.next
    }

    /// Number of currently tracked non-retired subjects in hot memory.
    pub fn active_tracks(&self) -> usize {
        self.rows.len()
    }

    /// Total allocated slot capacity (reused in O(1) via `free_rows` after eviction).
    pub fn track_slots(&self) -> usize {
        self.tracks.len()
    }

    /// Evict settled/closed/ended subjects from hot memory while preserving 100% of live
    /// subjects, 100% of `Subject::Source` and live/registered `Subject::Reported` feeds, and
    /// up to `max_ended_exemplars` most recently active ended `Agreement`s for recall.
    ///
    /// Freed `tracks` and `memory` slots recycle in O(1) as new subjects arrive so live RAM
    /// remains strictly proportional to active markets (`< 100 MB`) over unbounded sessions.
    pub fn evict_ended(&mut self, max_ended_exemplars: usize) -> Result<usize, String> {
        const KIND_AGREEMENT: usize = 0;
        // classified(wire_fact): Subject::Reported::kind() == 3
        const KIND_REPORTED: usize = 3;
        // classified(measured_machine): bounded token-memoization cache ceiling (~10 MB) for multi-day live uptime
        const MAX_CACHED_SOURCES: usize = 32_768;

        if self.sources.len() > MAX_CACHED_SOURCES {
            self.sources.clear();
        }

        let mut ended_agreements: Vec<(u64, usize)> = Vec::new();
        let mut to_evict: Vec<usize> = Vec::new();
        for (row, track) in self.tracks.iter().enumerate() {
            if track.retired || !track.anchor.ended {
                continue;
            }
            if track.kind == KIND_AGREEMENT {
                ended_agreements.push((track.wall, row));
            } else if track.kind == KIND_REPORTED && track.samples <= 1 {
                to_evict.push(row);
            }
        }
        if ended_agreements.len() > max_ended_exemplars {
            // Keep the `max_ended_exemplars` most recently updated ended agreements as recall
            // exemplars; evict all older ended agreements (including dead zero-state parlays).
            ended_agreements.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
            for &(_, row) in &ended_agreements[max_ended_exemplars..] {
                to_evict.push(row);
            }
        }
        if to_evict.is_empty() {
            return Ok(0);
        }
        for &row in &to_evict {
            let latest = self.tracks[row].latest;
            self.memory.forget(row, &latest)?;
            let track = &mut self.tracks[row];
            self.rows.remove(&track.key);
            self.stream_labels.remove(&track.key);
            if let Some(lk) = track.listing_key.take() {
                self.last_scale.remove(&lk);
            }
            track.key.clear();
            track.key.shrink_to_fit();
            track.multi = None;
            track.retired = true;
            track.queued_for_coding = false;
            self.free_rows.push(row);
        }
        self.priority_uncoded
            .retain(|(_, row)| !self.tracks[*row].retired);
        self.uncoded.retain(|(_, row)| !self.tracks[*row].retired);
        Ok(to_evict.len())
    }

    pub fn reset(&mut self, next: u64) -> Result<(), String> {
        let loader = self.loader.take();
        let prior = self.prior.take();
        let tape = self.tape;
        let rates = std::mem::take(&mut self.rates);
        let event_rate = self.event_rate;
        let mut memory = std::mem::take(&mut self.memory);
        memory.clear();
        let coder = self.coder.take();
        let series_descriptors = std::mem::take(&mut self.series_descriptors);
        let next_generation = self.next_generation;
        *self = Self {
            next,
            loader,
            prior,
            tape,
            rates,
            event_rate,
            next_generation,
            memory,
            audit: self.audit,
            observations: self.observations,
            coded: self.coded,
            coding_ns: self.coding_ns,
            unlocated: std::mem::take(&mut self.unlocated),
            unstated_legs: self.unstated_legs,
            coder,
            series_descriptors,
            ..Self::default()
        };
        Ok(())
    }

    fn track(&self, key: &[u8]) -> Option<&Track> {
        self.rows.get(key).map(|&row| &self.tracks[row])
    }

    pub fn audit_recall(&mut self) {
        self.audit = true;
    }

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

    /// Whether a `Subject::Reported` stream matches a registered declarative `SeriesDescriptor`
    /// (known continuous price-discovery / benchmark feed). Unregistered one-shot `StreamTick`s
    /// (e.g. 53k+ historical play-by-play sports events / milestones) stay out of
    /// `STRATUM_LIVE_REPORTED` and bulk coding until they prove streaming (`samples >= 2`) or are
    /// explicitly cited by an observed listing.
    fn is_registered_reported(&self, party: &exact::name::Party, quantity: &Quantity) -> bool {
        let publisher = String::from_utf8_lossy(party.id().code());
        let measure = String::from_utf8_lossy(quantity.id().registry());
        self.series_descriptors
            .contains_key(&(publisher.into_owned(), measure.into_owned()))
    }

    /// Number of queued subjects awaiting off-thread or synchronous text coding.
    pub fn uncoded_len(&self) -> usize {
        self.priority_uncoded.len() + self.uncoded.len()
    }

    /// Number of actively queried (`own_row`/`declared_rows`) and live `Reported` priority
    /// subjects waiting ahead of bulk cold-boot genesis listings.
    pub fn priority_uncoded_len(&self) -> usize {
        self.priority_uncoded.len()
    }

    /// Extract up to `max_subjects` actively queried / live `Reported` priority subjects without
    /// pulling bulk cold-boot `uncoded` listings.
    pub fn drain_priority_uncoded(
        &mut self,
        view: &View,
        processor: &Processor,
        max_subjects: usize,
    ) -> Result<Vec<(usize, u64, Vec<Text>)>, String> {
        if self.priority_uncoded.is_empty() || max_subjects == 0 {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        let mut seen_rows = BTreeSet::new();
        let mut prio = std::mem::take(&mut self.priority_uncoded);
        let res = self.drain_queue(
            &mut prio,
            true,
            view,
            processor,
            max_subjects,
            &mut seen_rows,
            &mut out,
        );
        self.priority_uncoded = prio;
        res?;
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn drain_queue(
        &mut self,
        queue: &mut Vec<(Subject, usize)>,
        is_priority: bool,
        view: &View,
        processor: &Processor,
        max_subjects: usize,
        seen_rows: &mut BTreeSet<usize>,
        out: &mut Vec<(usize, u64, Vec<Text>)>,
    ) -> Result<(), String> {
        let mut idx = 0usize;
        while idx < queue.len() && out.len() < max_subjects {
            let (subject, row) = queue[idx].clone();
            idx += 1;
            if row >= self.tracks.len()
                || self.tracks[row].retired
                || self.memory.code(row).is_some()
                || !seen_rows.insert(row)
            {
                continue;
            }
            if !is_priority
                && matches!(subject, Subject::Agreement(_))
                && self.tracks[row].anchor.ended
            {
                continue;
            }
            let generation = self.tracks[row].generation;
            let texts = self.statements(view, &subject, processor)?;
            if !texts.is_empty() {
                out.push((row, generation, texts));
            }
        }
        queue.drain(..idx);
        Ok(())
    }

    /// Extract up to `max_subjects` uncoded active subjects' tokenized passages without running
    /// DeBERTa so a background worker thread can compute [`Coder::codes`] off `"one-view"`.
    /// Drains `priority_uncoded` (actively queried listings, declared neighbors, and live
    /// `Reported` benchmark feeds) strictly ahead of the bulk FIFO backlog.
    pub fn drain_uncoded(
        &mut self,
        view: &View,
        processor: &Processor,
        max_subjects: usize,
    ) -> Result<Vec<(usize, u64, Vec<Text>)>, String> {
        if (self.priority_uncoded.is_empty() && self.uncoded.is_empty()) || max_subjects == 0 {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        let mut seen_rows = BTreeSet::new();
        let mut prio = std::mem::take(&mut self.priority_uncoded);
        let res_p = self.drain_queue(
            &mut prio,
            true,
            view,
            processor,
            max_subjects,
            &mut seen_rows,
            &mut out,
        );
        self.priority_uncoded = prio;
        res_p?;
        if out.len() < max_subjects {
            let mut bulk = std::mem::take(&mut self.uncoded);
            let res_b = self.drain_queue(
                &mut bulk,
                false,
                view,
                processor,
                max_subjects,
                &mut seen_rows,
                &mut out,
            );
            self.uncoded = bulk;
            res_b?;
        }
        Ok(out)
    }

    /// Install text codes computed off `"one-view"` by a background [`Coder`] worker, ignoring
    /// any slot that was retired or recycled (`generation` mismatch) while coding ran.
    pub fn install_codes(
        &mut self,
        codes: &[(usize, u64, Code)],
        elapsed_ns: u128,
    ) -> Result<usize, String> {
        let mut applied = 0usize;
        for &(row, generation, code) in codes {
            let Some(track) = self.tracks.get(row) else {
                continue;
            };
            if track.retired || track.generation != generation {
                continue;
            }
            let latest = track.latest;
            self.memory.set_code(row, code, &latest)?;
            applied += 1;
        }
        if applied > 0 {
            self.coded += u64::try_from(applied).map_err(|_| "a count of subjects")?;
            self.coding_ns += elapsed_ns;
        }
        Ok(applied)
    }

    /// Code every subject first tracked since the last coding, from its own statements, before any
    /// recall reads the memory.
    fn code_uncoded(
        &mut self,
        view: &View,
        processor: &Processor,
        only: Option<&[usize]>,
    ) -> Result<(), String> {
        if self.uncoded.is_empty() {
            return Ok(());
        }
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
            // Skip bulk DeBERTa coding for agreements that were ALREADY closed/settled/finalized
            // before ever being observed (e.g. 450k+ historical Kalshi parlays in genesis). Live
            // contracts are coded immediately while active and stay coded in STRATUM_ENDED after
            // settling; explicitly queried subjects (`only.is_some()`) are always coded.
            if only.is_none()
                && matches!(subject, Subject::Agreement(_))
                && self.tracks[*row].anchor.ended
            {
                continue;
            }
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

    /// What the tape states about `subject` in text:
    /// - `Agreement`: inline passages of resolved terms (or legs' statements for combinations).
    /// - `Source`: cited passages from the active version (or whole doc if uncited).
    /// - `Reported`: declarative text built from `SeriesDescriptor` (`publisher`, `measure`,
    ///   declared `role` pairs, `unit`, linked `subject_of` agreement statements, and verbatim
    ///   published series symbol) — 100% data-driven, zero closed lists or spelling matches.
    fn statements(
        &mut self,
        view: &View,
        subject: &Subject,
        processor: &Processor,
    ) -> Result<Vec<Text>, String> {
        match subject {
            Subject::Agreement(agreement) => {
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
                Ok(self
                    .own_statements(view, agreement, processor)?
                    .into_iter()
                    .flatten()
                    .collect())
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
                    let load = self
                        .loader
                        .as_ref()
                        .ok_or("stored source requires blob reader")?;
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
            Subject::Reported { party, quantity } => {
                let publisher = String::from_utf8_lossy(party.id().code()).into_owned();
                let measure = String::from_utf8_lossy(quantity.id().registry()).into_owned();
                let series = String::from_utf8_lossy(quantity.id().code()).into_owned();
                let key = subject.key();
                let stream_label = self.stream_labels.get(&key).cloned();
                let desc = self
                    .series_descriptors
                    .get(&(publisher.clone(), measure.clone()))
                    .cloned();
                let summary = reported_summary_text(
                    &publisher,
                    &measure,
                    &series,
                    stream_label.as_deref(),
                    desc.as_ref(),
                );
                let mut texts = Vec::new();
                if let Some(desc) = desc {
                    if let Some(reg) = &desc.subject_registry {
                        let linked = Agreement::of(Scoped::of(reg.as_bytes(), quantity.id().code()));
                        if let Some(linked_texts) = self.own_statements(view, &linked, processor)? {
                            texts.extend(linked_texts);
                        }
                    }
                }
                let source = Source::of(Scoped::of(b"reported", party.id().code()));
                texts.push(self.inline(&source, summary.as_bytes(), processor)?);
                texts.sort_by_key(|t| t.key);
                texts.dedup_by(|a, b| a.key == b.key);
                Ok(texts)
            }
            Subject::Intervention(_) | Subject::Desk => Ok(Vec::new()),
        }
    }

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
        // Structured-only agreements (spot/futures/options/perpetuals with no inline prose, e.g.
        // Coinbase BTC-USD, Kraken, OKX, IBKR) synthesize canonical declarative text strictly from
        // their declared Agreement identity and structured Params so they enter semantic recall
        // right alongside prose-bearing contracts and Reported streams (zero closed venue lists).
        if texts.is_empty() {
            let reg = String::from_utf8_lossy(agreement.id().registry());
            let code = String::from_utf8_lossy(agreement.id().code());
            let mut parts = vec![format!("agreement: {reg} {code}")];
            for p in &params {
                let q_code = String::from_utf8_lossy(p.quantity.id().code());
                match &p.value {
                    ParamValue::Asset { asset } => {
                        parts.push(format!(
                            "{q_code}: {}",
                            String::from_utf8_lossy(asset.id().code())
                        ));
                    }
                    ParamValue::Quantity { quantity } => {
                        parts.push(format!(
                            "{q_code}: {} {}",
                            String::from_utf8_lossy(quantity.id().registry()),
                            String::from_utf8_lossy(quantity.id().code())
                        ));
                    }
                    ParamValue::Agreement { agreement: parent } => {
                        parts.push(format!(
                            "{q_code}: {} {}",
                            String::from_utf8_lossy(parent.id().registry()),
                            String::from_utf8_lossy(parent.id().code())
                        ));
                    }
                    ParamValue::Source { source } => {
                        parts.push(format!(
                            "{q_code}: {}",
                            String::from_utf8_lossy(source.id().code())
                        ));
                    }
                    ParamValue::Flag { value: flag } => {
                        parts.push(format!("{q_code}: {flag}"));
                    }
                    ParamValue::Scalar { value: q } => {
                        if let Ok(num) = value(q) {
                            parts.push(format!("{q_code}: {num}"));
                        }
                    }
                    ParamValue::Inline { .. }
                    | ParamValue::Instant { .. }
                    | ParamValue::Legs { .. } => {}
                }
            }
            let summary = parts.join("; ");
            let source = Source::of(Scoped::of(b"agreement", agreement.id().registry()));
            texts.push(self.inline(&source, summary.as_bytes(), processor)?);
        }
        Ok(Some(texts))
    }

    fn inline(
        &mut self,
        source: &Source,
        bytes: &[u8],
        processor: &Processor,
    ) -> Result<Text, String> {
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
        let mut key_buf = Vec::new();
        for event in transition.events() {
            for subject in Subject::of_event(event) {
                subject.write_key(&mut key_buf);
                let row = self.rows.get(key_buf.as_slice()).copied();
                if let Subject::Reported { quantity, .. } = &subject {
                    if row.is_none() {
                        self.reported_by_quantity
                            .entry(scoped_key(quantity.id()))
                            .or_default()
                            .insert(key_buf.clone(), subject.clone());
                    }
                    if let Event::StreamTick { stream_label, .. } = event {
                        if !stream_label.is_empty()
                            && !self.stream_labels.contains_key(key_buf.as_slice())
                        {
                            self.stream_labels
                                .insert(key_buf.clone(), stream_label.clone());
                        }
                    }
                }
                if matches!(subject, Subject::Intervention(_)) {
                    let old_wall = row.map(|r| self.tracks[r].wall);
                    let dt = old_wall.map(|w| since(&now, &Mag::from_u64(w)));
                    let encoded = encode::event(event, &subject, stamp, dt.as_ref(), folded)
                        .map_err(|e| format!("event layout {} overflow", e.kind.index()))?
                        .ok_or("private event has no predictive coordinates")?;
                    self.intervention_latest
                        .insert(key_buf.clone(), vector(encoded));
                }

                match row {
                    Some(r) => {
                        let prev_latest = self.tracks[r].latest;
                        let track = &mut self.tracks[r];
                        let dt_s = if stamp.wall_ns > track.wall {
                            f64::from(float_of(stamp.wall_ns - track.wall)) * NS_TO_S
                        } else {
                            0.0
                        };
                        track.wall = stamp.wall_ns;
                        track.samples += 1;
                        let (mask, impulses) = physical::apply_event(
                            event,
                            &subject,
                            stamp,
                            folded,
                            &mut track.latest,
                            &mut track.anchor,
                        );
                        // Continuous `StreamTick` promotes a Reported subject to live stratum so
                        // live benchmark/index feeds never get drowned out by historical releases.
                        if matches!(event, Event::StreamTick { .. }) {
                            track.anchor.ended = false;
                        }
                        let ms = track.multi.get_or_insert_with(|| {
                            Box::new(MultiScale::from_first(
                                scales,
                                track.event_filtered,
                                track.event_filtered_sq,
                            ))
                        });
                        physical::step_dual_filters(
                            DualFilterStep {
                                latest: &track.latest,
                                impulses: &impulses,
                                mask,
                                dt_s,
                                rates: &self.rates,
                                event_rate: self.event_rate,
                                first_sample: false,
                            },
                            DualFilters {
                                filtered: &mut ms.filtered,
                                filtered_sq: &mut ms.filtered_sq,
                                filtered_grad: &mut ms.filtered_grad,
                                event_filtered: &mut track.event_filtered,
                                event_filtered_sq: &mut track.event_filtered_sq,
                                event_filtered_grad: &mut track.event_filtered_grad,
                            },
                        );
                        let new_latest = track.latest;
                        let ended = track.anchor.ended;
                        if event_carries_market_activity(event) {
                            track.has_market_activity = true;
                        }
                        let queue_now = !track.queued_for_coding
                            && !ended
                            && match &subject {
                                Subject::Agreement(_) => track.has_market_activity,
                                // An earlier one-shot `OfficialRelease` promoted live by a
                                // continuous `StreamTick` enters bulk coding immediately.
                                Subject::Reported { .. } => true,
                                Subject::Source(_) | Subject::Intervention(_) | Subject::Desk => {
                                    false
                                }
                            };
                        if queue_now {
                            track.queued_for_coding = true;
                        }
                        self.memory.moved(r, &prev_latest, &new_latest)?;
                        self.memory.set_ended(r, ended, &new_latest)?;
                        if queue_now {
                            if matches!(subject, Subject::Reported { .. }) {
                                self.priority_uncoded.push((subject.clone(), r));
                            } else {
                                self.uncoded.push((subject.clone(), r));
                            }
                        }
                    }
                    None => {
                        let mut latest = [0.0; P];
                        let mut anchor = Anchor64::default();
                        let (mask, impulses) = physical::apply_event(
                            event,
                            &subject,
                            stamp,
                            folded,
                            &mut latest,
                            &mut anchor,
                        );
                        // One-shot historical `OfficialRelease` and unregistered 1-tick
                        // `StreamTick`s (e.g. 53k+ historical play-by-play sports events) enter
                        // the ended stratum until a second `StreamTick` proves them live, keeping
                        // `STRATUM_LIVE_REPORTED` and bulk coding pure for real streaming feeds
                        // (CF Benchmarks, Pyth, Chainlink, Deribit, etc.).
                        let reported_live = match &subject {
                            Subject::Reported { party, quantity } => {
                                !matches!(event, Event::OfficialRelease { .. })
                                    && self.is_registered_reported(party, quantity)
                            }
                            Subject::Agreement(_)
                            | Subject::Intervention(_)
                            | Subject::Source(_)
                            | Subject::Desk => true,
                        };
                        if matches!(subject, Subject::Reported { .. }) && !reported_live {
                            anchor.ended = true;
                        }
                        let _ = mask;
                        let (event_filtered, event_filtered_sq) =
                            physical::init_first_sample(&latest, &impulses);
                        let ended = anchor.ended;
                        let activity = event_carries_market_activity(event);
                        let queue_now = match &subject {
                            Subject::Source(_) => true,
                            Subject::Reported { .. } => !ended,
                            Subject::Agreement(_) => activity && !ended,
                            Subject::Intervention(_) | Subject::Desk => false,
                        };
                        let listing_key = match &subject {
                            Subject::Agreement(a) => Some(scoped_key(a.id())),
                            Subject::Intervention(_)
                            | Subject::Source(_)
                            | Subject::Reported { .. }
                            | Subject::Desk => None,
                        };
                        self.next_generation = self.next_generation.wrapping_add(1);
                        let track = Track {
                            kind: subject.kind(),
                            key: key_buf.clone(),
                            listing_key,
                            wall: stamp.wall_ns,
                            latest,
                            anchor,
                            samples: 1,
                            generation: self.next_generation,
                            has_market_activity: activity,
                            queued_for_coding: queue_now,
                            retired: false,
                            multi: None,
                            event_filtered,
                            event_filtered_sq,
                            event_filtered_grad: [0.0; P],
                        };
                        let new_row = match self.free_rows.pop() {
                            Some(r) => {
                                self.tracks[r] = track;
                                r
                            }
                            None => {
                                let r = self.tracks.len();
                                self.tracks.push(track);
                                r
                            }
                        };
                        self.memory.track(new_row, subject.kind())?;
                        if ended {
                            self.memory.set_ended(new_row, true, &self.tracks[new_row].latest)?;
                        }
                        if queue_now {
                            if matches!(subject, Subject::Reported { .. }) {
                                self.priority_uncoded.push((subject.clone(), new_row));
                            } else {
                                self.uncoded.push((subject.clone(), new_row));
                            }
                        }
                        self.rows.insert(key_buf.clone(), new_row);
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
                    DocumentError::Digest
                    | DocumentError::Version
                    | DocumentError::CompetingVersion,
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
                PassageText::Verbatim(v) => {
                    Ok((1, small(v.span.start())?..small(v.span.stop())?))
                }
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
        self.observe_inner(folded, processor, at, origin, listing, book_seq, true)
    }

    /// Non-blocking observation for live hot-path `"one-view"` use (`ACCEPTANCE.md` B3):
    /// settles memory and recalls over all already-coded live subjects in microseconds without
    /// ever invoking DeBERTa synchronously (any uncoded subjects remain queued for
    /// [`Self::drain_uncoded`] + [`Self::install_codes`] on a dedicated background worker).
    pub fn observe_nonblocking(
        &mut self,
        folded: &view::Folded,
        processor: &Processor,
        at: Stamp,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
    ) -> Result<Observation, String> {
        self.observe_inner(folded, processor, at, origin, listing, book_seq, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn observe_inner(
        &mut self,
        folded: &view::Folded,
        processor: &Processor,
        at: Stamp,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
        allow_sync_coding: bool,
    ) -> Result<Observation, String> {
        let view = &folded.view;
        let cut = self.next.checked_sub(1).ok_or("empty history")?;
        if self.memory.recalling() {
            if allow_sync_coding {
                if !self.priority_uncoded.is_empty() {
                    let prio = std::mem::take(&mut self.priority_uncoded);
                    self.uncoded.extend(prio);
                }
                self.code_uncoded(view, processor, None)?;
            }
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
            let depth = |ladder: &view::Ladder| -> Q {
                ladder.iter().fold(Q::zero(), |sum, l| sum.add(&l.qty))
            };
            let (
                best_bid,
                best_ask,
                bid_count,
                ask_count,
                bid_total_q,
                ask_total_q,
                when,
                is_full,
            ) = if let Some(b) = folded.market.book(origin, listing).filter(|b| b.cut == seq) {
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
        let mut latest = [0.0; P];
        let mut filtered = vec![[0.0; P]; scales];
        let mut filtered_std = vec![[0.0; P]; scales];
        let mut filtered_grad = vec![[0.0; P]; scales];
        let mut event_filtered = [0.0; P];
        let mut event_filtered_std = [0.0; P];
        let mut event_filtered_grad = [0.0; P];
        let mut realized_vol_ticks = 0.0f32;
        let mut recent_flow_rate = 0.0f32;
        if let Some(t) = self.track(&Subject::Agreement(listing.clone()).key()) {
            latest = t.latest;
            if t.anchor.expiry_needs_resolve {
                let mut resolved_anchor = t.anchor.clone();
                if let Some(l) = view.listing(listing) {
                    resolved_anchor.ex_ante_expiry_ns = l
                        .ex_ante_scheduled_expiry()
                        .and_then(|inst| physical::int_to_u64(inst.ticks_ns()));
                }
                physical::update_ex_ante_tte(at.wall_ns, &mut latest, &resolved_anchor);
            } else {
                physical::update_ex_ante_tte(at.wall_ns, &mut latest, &t.anchor);
            }
            event_filtered = t.event_filtered;
            event_filtered_std = physical::scale_std(&t.event_filtered, &t.event_filtered_sq);
            event_filtered_grad = t.event_filtered_grad;
            match &t.multi {
                Some(ms) => {
                    filtered = ms.filtered.clone();
                    filtered_std = ms
                        .filtered
                        .iter()
                        .zip(&ms.filtered_sq)
                        .map(|(m, m2)| physical::scale_std(m, m2))
                        .collect();
                    filtered_grad = ms.filtered_grad.clone();
                }
                None => {
                    filtered = vec![t.event_filtered; scales];
                    filtered_std = vec![event_filtered_std; scales];
                    filtered_grad = vec![[0.0; P]; scales];
                }
            }
            realized_vol_ticks = t.anchor.realized_vol_ticks_1s();
            recent_flow_rate = t.anchor.recent_flow_rate();
        }
        let mut declared: BTreeMap<Vec<u8>, i8> = BTreeMap::new();
        let mut declared_subjects: BTreeMap<Vec<u8>, Subject> = BTreeMap::new();
        let mut declaration = [0.; F];
        let own = match self
            .intervention_latest
            .get(&Subject::Intervention(listing.clone()).key())
        {
            Some(v) => *v,
            None => [0.; F],
        };
        let mut sources = Vec::new();
        let mut missing_sources = 0;
        if let Some(book) = Rulebook::listing(view, listing) {
            let record_link = |map: &mut BTreeMap<Vec<u8>, i8>,
                               subjs: &mut BTreeMap<Vec<u8>, Subject>,
                               subj: Option<Subject>,
                               key: Vec<u8>,
                               sign: i8| {
                if let Some(s) = subj {
                    subjs.entry(key.clone()).or_insert(s);
                }
                match map.get_mut(&key) {
                    Some(prev) => {
                        if *prev == 0 {
                            *prev = sign;
                        } else if sign != 0 && *prev != sign {
                            *prev = 0;
                        }
                    }
                    None => {
                        map.insert(key, sign);
                    }
                }
            };
            let src_subj = Subject::Source(book.listing.constituting_source.clone());
            let src_key = src_subj.key();
            record_link(&mut declared, &mut declared_subjects, Some(src_subj), src_key, 0);
            for leg in &book.listing.legs {
                let s = match leg.sign {
                    Sign::Pos => 1i8,
                    Sign::Neg => -1i8,
                };
                let leg_subj = Subject::Agreement(Agreement::of(leg.instrument.id().clone()));
                let leg_key = leg_subj.key();
                record_link(&mut declared, &mut declared_subjects, Some(leg_subj), leg_key, s);
            }
            for p in &book.listing.params {
                if let ParamValue::Agreement { agreement } = &p.value {
                    let a_subj = Subject::Agreement(agreement.clone());
                    let a_key = a_subj.key();
                    record_link(&mut declared, &mut declared_subjects, Some(a_subj), a_key, 0);
                }
                if let ParamValue::Legs { items } = &p.value {
                    for leg in items {
                        let s = match leg.sign {
                            Sign::Pos => 1i8,
                            Sign::Neg => -1i8,
                        };
                        let leg_subj =
                            Subject::Agreement(Agreement::of(leg.instrument.id().clone()));
                        let leg_key = leg_subj.key();
                        record_link(
                            &mut declared,
                            &mut declared_subjects,
                            Some(leg_subj),
                            leg_key,
                            s,
                        );
                    }
                }
                if let ParamValue::Source { source } = &p.value {
                    let s_subj = Subject::Source(source.clone());
                    let s_key = s_subj.key();
                    record_link(&mut declared, &mut declared_subjects, Some(s_subj), s_key, 0);
                }
                if let ParamValue::Quantity { quantity } = &p.value {
                    if let Some(reporters) =
                        self.reported_by_quantity.get(&scoped_key(quantity.id()))
                    {
                        for (rep_key, rep_subj) in reporters {
                            record_link(
                                &mut declared,
                                &mut declared_subjects,
                                Some(rep_subj.clone()),
                                rep_key.clone(),
                                0,
                            );
                        }
                    }
                }
            }
            // Strip mutable close_time when can_close_early == Some(true) so hindsight close
            // instants never leak into declaration features (Pillar 1 / Dec 11 leak catch).
            let close_qty = Quantity::of(Scoped::of(b"term", b"close time"));
            let ex_ante_params: Vec<Param> = if book.listing.can_close_early() == Some(true) {
                book.listing
                    .params
                    .iter()
                    .filter(|p| p.quantity != close_qty)
                    .cloned()
                    .collect()
            } else {
                book.listing.params.clone()
            };
            declaration = vector(
                encode::declaration(
                    &ex_ante_params,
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
            float_of(at.wall_ns % DAY_NS) / float_of(DAY_NS) * std::f32::consts::TAU;
        touch[22] = phase.sin();
        touch[23] = phase.cos();
        let reference_scale = self.last_scale.get(&listing_key).copied();
        let own_subject = Subject::Agreement(listing.clone());
        let statements = self.statements(view, &own_subject, processor)?;
        let own_rows: Vec<usize> = [
            own_subject.key(),
            Subject::Intervention(listing.clone()).key(),
        ]
        .iter()
        .filter_map(|key| self.rows.get(key).copied())
        .collect();
        let declared_entries: Vec<(usize, i8)> = declared
            .iter()
            .filter_map(|(key, &sign)| self.rows.get(key).copied().map(|row| (row, sign)))
            .filter(|(row, _)| !own_rows.contains(row))
            .collect();
        let declared_rows: Vec<usize> = declared_entries.iter().map(|(r, _)| *r).collect();
        let exclude: Vec<usize> = declared_rows.iter().chain(&own_rows).copied().collect();
        if self.coder.is_some() {
            // Ensure tick-zero queried listings and their explicitly declared parents/legs are
            // coded on demand even if they have not yet received a live book or trade print.
            let mut needed_rows: Vec<usize> = declared_rows.clone();
            if let Some(&own_row) = self.rows.get(&own_subject.key()) {
                if self.memory.code(own_row).is_none() {
                    if allow_sync_coding {
                        if !self.tracks[own_row].queued_for_coding {
                            self.tracks[own_row].queued_for_coding = true;
                            self.uncoded.push((own_subject.clone(), own_row));
                        }
                    } else {
                        self.tracks[own_row].queued_for_coding = true;
                        self.priority_uncoded.push((own_subject.clone(), own_row));
                    }
                }
                needed_rows.push(own_row);
            }
            for key in declared.keys() {
                if let Some(&row) = self.rows.get(key) {
                    if !own_rows.contains(&row) && self.memory.code(row).is_none() {
                        if let Some(subj) = declared_subjects.get(key) {
                            if allow_sync_coding {
                                if !self.tracks[row].queued_for_coding {
                                    self.tracks[row].queued_for_coding = true;
                                    self.uncoded.push((subj.clone(), row));
                                }
                            } else {
                                self.tracks[row].queued_for_coding = true;
                                self.priority_uncoded.push((subj.clone(), row));
                            }
                        }
                    }
                }
            }
            if allow_sync_coding {
                if !self.priority_uncoded.is_empty() {
                    let prio = std::mem::take(&mut self.priority_uncoded);
                    self.uncoded.extend(prio);
                }
                self.code_uncoded(view, processor, Some(&needed_rows))?;
            }
        }
        self.observations += 1;
        let audit = self.audit && self.observations.is_power_of_two();
        let (recalled, recall_max_sim) = {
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
        let neighbor = |row: usize, declared: bool, leg_sign: i8| -> Neighbor {
            let t = &self.tracks[row];
            let (age, age_log_s, age_is_neg) = physical::signed_age_log_s(at.wall_ns, t.wall);
            let dynamics = match &t.multi {
                Some(ms) => physical::neighbor_dynamics(
                    &t.latest,
                    &ms.filtered,
                    &ms.filtered_sq,
                    &t.event_filtered,
                    &t.event_filtered_sq,
                ),
                None if scales > 0 => physical::neighbor_dynamics_first(
                    &t.latest,
                    &t.event_filtered,
                    &t.event_filtered_sq,
                ),
                None => physical::NeighborDynamics::default(),
            };
            Neighbor {
                kind: t.kind,
                code: self.memory.code(row).copied(),
                declared,
                ended: t.anchor.ended,
                leg_sign,
                latest: t.latest,
                dynamics,
                age,
                age_log_s,
                age_is_neg,
            }
        };
        let mut neighbors: Vec<Neighbor> = Vec::new();
        for &(row, sign) in &declared_entries {
            neighbors.push(neighbor(row, true, sign));
        }
        for row in recalled {
            neighbors.push(neighbor(row, false, 0));
        }
        Ok(Observation {
            tape: self.tape,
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
            realized_vol_ticks,
            recent_flow_rate,
            recall_max_sim,
            latest: Arc::new(latest),
            neighbors: Arc::new(neighbors),
            statements,
            declaration: Arc::new(declaration),
            filtered: Arc::new(filtered),
            filtered_std: Arc::new(filtered_std),
            filtered_grad: Arc::new(filtered_grad),
            filter_rates: Arc::new(self.rates.clone()),
            event_filtered: Arc::new(event_filtered),
            event_filtered_std: Arc::new(event_filtered_std),
            event_filtered_grad: Arc::new(event_filtered_grad),
            event_rate: self.event_rate,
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
    use exact::name::{Party, Scoped};
    use exact::num::{PosMag, Q};
    use exact::schema::{BookExtent, Side};
    use view::{Event, Op};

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
            (
                "KXNFLPASSYDSPROT-26DEC14PITJAC-JACTLAWRENCE16-225",
                "Trevor Lawrence: 225+",
            ),
            (
                "KXNFLRECYDSPROT-26DEC14PITJAC-JACBTHOMAS7-50",
                "Brian Thomas Jr.: 50+",
            ),
            (
                "KXNFLRECYDSPROT-26DEC14PITJAC-JACJCAMERON19-30",
                "Josh Cameron: 30+",
            ),
            (
                "KXNFLRECYDSPROT-26DEC14PITJAC-JACJMEYERS3-50",
                "Jakobi Meyers: 50+",
            ),
            (
                "KXNFLRECYDSPROT-26DEC14PITJAC-PITDMETCALF4-30",
                "DK Metcalf: 30+",
            ),
        ];
        let rendering: Vec<String> = legs
            .iter()
            .map(|(_, title)| format!("yes {title}"))
            .collect();
        let rendering = rendering.join(",");
        let combination = market("KXMVECROSSCATEGORY-S2026XYKP266ZGE2VBXYP-HUO3MTL5N");
        let stamp = |cut: u64| Stamp {
            wall_ns: cut,
            monotonic_ns: cut,
        };
        let mut folded = view::Folded::default();
        for (cut, (ticker, title)) in (1u64..).zip(legs.iter().take(4)) {
            folded.apply(
                cut,
                stamp(cut),
                &Event::ListingDeclared {
                    listing: market(ticker),
                    constituting_source: source(),
                    params: vec![
                        inline(b"yes_sub_title", title),
                        inline(b"rules_secondary", DISCLAIMER),
                    ],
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
        let mut history = History::with_rates(vec![1.0], 0.5)?;
        let stated =
            history.statements(&folded.view, &Subject::Agreement(combination), &processor)?;
        let keys: Vec<[u8; 32]> = stated.iter().map(|t| t.key).collect();
        let mut expected: Vec<[u8; 32]> = legs
            .iter()
            .take(4)
            .map(|(_, title)| digest(title))
            .collect();
        expected.push(digest(DISCLAIMER));
        expected.sort();
        assert_eq!(keys, expected, "its legs' own passages, each once");
        assert!(
            !keys.contains(&digest(&rendering)),
            "its rendering of its legs is not read"
        );
        assert_eq!(history.unstated_legs, 1, "the leg the view does not hold");
        let one = history.statements(&folded.view, &Subject::Agreement(market(legs[0].0)), &processor)?;
        let mut own: Vec<[u8; 32]> = one.iter().map(|t| t.key).collect();
        own.sort();
        let mut expected_own = vec![digest(legs[0].1), digest(DISCLAIMER)];
        expected_own.sort();
        assert_eq!(
            own, expected_own,
            "a listing with no legs reads its own passages"
        );
        Ok(())
    }

    /// Exact RTRL sensitivities for BOTH continuous-time filters (levels + impulses) AND the
    /// event-index filter on equal-timestamp bursts (`dt == 0`) must match central finite
    /// differences `(s(lambda + eps) - s(lambda - eps)) / (2 * eps)`.
    #[test]
    fn rtrl_filter_gradient_matches_finite_difference() {
        let listing = Agreement::of(Scoped::of(b"test", b"rtrl"));
        let steps: &[(u64, u64)] = &[
            (1_000_000_000, 10),
            (1_350_000_000, 25),
            (1_350_000_000, 26), // equal-timestamp burst (dt == 0)
            (4_800_000_000, 7),
            (19_200_000_000, 42),
        ];
        let run = |lam: f32, lam_ev: f32| -> (Physical, Physical, Physical, Physical) {
            let mut h = History::with_rates(vec![lam], lam_ev).expect("rates");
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
                    qty: Q::from_u64(price + 1),
                    side: Some(Side::Buy),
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
            let ms = t.multi.as_ref().expect("multi-scale state after >1 events");
            (
                ms.filtered[0],
                ms.filtered_grad[0],
                t.event_filtered,
                t.event_filtered_grad,
            )
        };

        let lam = 0.25f32;
        let lam_ev = 0.35f32;
        let eps = 1e-3f32;
        let (_, analytic_ct, _, analytic_ev) = run(lam, lam_ev);
        let (plus_ct, _, _, _) = run(lam + eps, lam_ev);
        let (minus_ct, _, _, _) = run(lam - eps, lam_ev);
        let (_, _, plus_ev, _) = run(lam, lam_ev + eps);
        let (_, _, minus_ev, _) = run(lam, lam_ev - eps);
        let mut max_err_ct = 0.0f32;
        let mut max_mag_ct = 0.0f32;
        let mut max_err_ev = 0.0f32;
        let mut max_mag_ev = 0.0f32;
        for i in 0..P {
            let fd_ct = (plus_ct[i] - minus_ct[i]) / (2.0 * eps);
            max_err_ct = max_err_ct.max((analytic_ct[i] - fd_ct).abs());
            max_mag_ct = max_mag_ct.max(analytic_ct[i].abs());

            let fd_ev = (plus_ev[i] - minus_ev[i]) / (2.0 * eps);
            max_err_ev = max_err_ev.max((analytic_ev[i] - fd_ev).abs());
            max_mag_ev = max_mag_ev.max(analytic_ev[i].abs());
        }
        assert!(max_mag_ct > 1e-3, "nontrivial CT sensitivity: {max_mag_ct}");
        assert!(max_err_ct < 1e-3, "CT RTRL mismatch: {max_err_ct}");
        assert!(max_mag_ev > 1e-3, "nontrivial EV sensitivity: {max_mag_ev}");
        assert!(max_err_ev < 1e-3, "EV RTRL mismatch: {max_err_ev}");
    }

    /// Pillar 1 Control:
    /// 1. Alternating `BookSnapshot`/`BookUpdates` and `TradePrint` NEVER zeroes out book or print channels.
    /// 2. Two BTC quotes 1 tick apart (`$95,000.00` vs `$95,000.01`) produce distinct exact `f64`
    ///    tick deltas & OFI (no `f32` `log2` collapse).
    /// 3. Equal-timestamp bursts (`dt == 0`) advance the event-index filter.
    #[test]
    fn orthogonal_channels_preserve_high_price_ticks_and_advance_on_dt0_bursts() {
        let listing = Agreement::of(Scoped::of(b"coinbase", b"BTC-USD"));
        let cents = |n: u64| {
            Q::from_ratio(
                Sign::Pos,
                Mag::from_u64(n),
                PosMag::from_u64(100).expect("100"),
            )
        };
        let mut h = History::with_rates(vec![1.0, 0.1], 0.5).expect("rates");
        let mut folded = view::Folded::default();
        let apply_step = |folded: &mut view::Folded, h: &mut History, cut: u64, wall_ns: u64, ev: Event| {
            let stamp = Stamp {
                wall_ns,
                monotonic_ns: wall_ns,
            };
            folded.apply(cut, stamp, &ev);
            let tr = Transition {
                cut,
                stamp,
                ops: vec![Op::Apply {
                    event: ev,
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            };
            h.advance(folded, &tr).expect("advance");
        };

        // Cut 0: Full book at $95,000.00 / $95,000.01
        apply_step(
            &mut folded,
            &mut h,
            0,
            1_000_000_000,
            Event::BookSnapshot {
                origin: "coinbase".into(),
                stream_id: 1,
                listing: listing.clone(),
                extent: BookExtent::Full,
                bids: vec![
                    BookLevel {
                        price: cents(9_500_000),
                        qty: Q::from_u64(4),
                    },
                    BookLevel {
                        price: cents(9_499_999),
                        qty: Q::from_u64(10),
                    },
                ],
                asks: vec![
                    BookLevel {
                        price: cents(9_500_001),
                        qty: Q::from_u64(2),
                    },
                    BookLevel {
                        price: cents(9_500_002),
                        qty: Q::from_u64(8),
                    },
                ],
                sequence: Some(1),
            },
        );
        let key = Subject::Agreement(listing.clone()).key();
        let after_book = h.tracks[h.rows[&key]].latest;
        assert_eq!(after_book[physical::IDX_HAS_BOOK], 1.0);
        assert_eq!(after_book[physical::IDX_IS_FULL], 1.0);
        assert!(
            after_book[physical::IDX_SPREAD_TICKS] > 0.0,
            "1-tick spread on $95,000 BTC must be strictly positive"
        );
        assert!(
            after_book[physical::IDX_MICRO_VS_BID] > after_book[physical::IDX_ASK_VS_MICRO],
            "heavier bid pushes 3-level opposite-side microprice closer to ask"
        );

        // Cut 1: TradePrint at same timestamp (dt == 0) must NOT zero book channels!
        let ev_before_burst = h.tracks[h.rows[&key]].event_filtered;
        apply_step(
            &mut folded,
            &mut h,
            1,
            1_000_000_000,
            Event::TradePrint {
                origin: "coinbase".into(),
                listing: listing.clone(),
                price: cents(9_500_001),
                qty: Q::from_u64(3),
                side: Some(Side::Buy),
                trade_id: "t1".into(),
                event_ts: None,
                sending_ts: None,
            },
        );
        let t1 = &h.tracks[h.rows[&key]];
        assert_eq!(
            t1.latest[physical::IDX_HAS_BOOK], 1.0,
            "TradePrint must never zero book presence"
        );
        assert_eq!(
            t1.latest[physical::IDX_SPREAD_TICKS],
            after_book[physical::IDX_SPREAD_TICKS],
            "TradePrint must never clobber spread_ticks"
        );
        assert_eq!(t1.latest[physical::IDX_HAS_PRINT], 1.0);
        assert!(t1.latest[physical::IDX_BUY_VOL] > 0.0);
        assert_ne!(
            t1.event_filtered[physical::IDX_BUY_VOL],
            ev_before_burst[physical::IDX_BUY_VOL],
            "dt == 0 burst must advance event-index filter"
        );

        // Cut 2: Best bid steps up 1 tick from $95,000.00 to $95,000.01 at dt == 0!
        apply_step(
            &mut folded,
            &mut h,
            2,
            1_000_000_000,
            Event::BookSnapshot {
                origin: "coinbase".into(),
                stream_id: 1,
                listing: listing.clone(),
                extent: BookExtent::Full,
                bids: vec![
                    BookLevel {
                        price: cents(9_500_001),
                        qty: Q::from_u64(5),
                    },
                    BookLevel {
                        price: cents(9_500_000),
                        qty: Q::from_u64(4),
                    },
                ],
                asks: vec![BookLevel {
                    price: cents(9_500_002),
                    qty: Q::from_u64(2),
                }],
                sequence: Some(2),
            },
        );
        let t2 = &h.tracks[h.rows[&key]];
        assert!(
            t2.latest[physical::IDX_DBID_TICKS] > 0.5,
            "1-tick move $95,000.00 -> $95,000.01 must register cleanly in f64: {}",
            t2.latest[physical::IDX_DBID_TICKS]
        );
        assert!(
            t2.latest[physical::IDX_OFI_TOP] > 0.0,
            "upward touch jump produces positive signed CKS OFI"
        );
        assert_eq!(
            t2.latest[physical::IDX_HAS_PRINT], 1.0,
            "BookSnapshot must never zero persistent print channels"
        );
    }

    /// Pillar 2 Control: `Subject::Reported` is queued for coding and builds canonical declarative
    /// text from registered `SeriesDescriptor` metadata (zero closed venue lists).
    #[test]
    fn reported_subject_produces_declarative_statements_and_queues_for_coding(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let reader = std::path::PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
        let processor = Processor::load(&reader).map_err(|e| e.to_string())?;
        let mut h = History::with_rates(vec![1.0], 0.5)?;
        h.register_series_descriptors(vec![SeriesDescriptor {
            publisher: "cfbenchmarks".into(),
            measure: "index".into(),
            roles: vec![
                ("kind".into(), "benchmark".into()),
                ("asset".into(), "Bitcoin".into()),
            ],
            unit: "USD".into(),
            subject_registry: None,
        }]);
        let party = Party::of(Scoped::of(b"party", b"cfbenchmarks"));
        let quantity = Quantity::of(Scoped::of(b"index", b"BRTI"));
        let ev = Event::StreamTick {
            party: party.clone(),
            quantity: quantity.clone(),
            stream_label: "BRTI".into(),
            value: Q::from_u64(95_000),
            unit: exact::unit::UnitSpec::of(
                exact::unit::Dimension::Ratio,
                exact::unit::Denominator::One,
                exact::num::PosQ::one(),
            ),
            valid_at: None,
        };
        let mut folded = view::Folded::default();
        let stamp = Stamp {
            wall_ns: 1_000_000_000,
            monotonic_ns: 1_000_000_000,
        };
        folded.apply(0, stamp, &ev);
        let tr = Transition {
            cut: 0,
            stamp,
            ops: vec![Op::Apply {
                event: ev,
                sequenced: true,
                sending_wall_ns: None,
            }],
        };
        h.advance(&folded, &tr)?;
        assert_eq!(
            h.uncoded.len(),
            1,
            "Subject::Reported must be queued into uncoded on arrival"
        );
        let subject = Subject::Reported { party, quantity };
        let stmts = h.statements(&folded.view, &subject, &processor)?;
        assert!(
            !stmts.is_empty() && !stmts[0].tokens.is_empty(),
            "Subject::Reported must produce non-empty declarative text tokens"
        );
        Ok(())
    }

    #[test]
    fn evict_ended_reclaims_settled_slots_and_preserves_live_recall(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let mut h = History::with_rates(vec![1.0], 0.5)?;
        h.register_series_descriptors(vec![SeriesDescriptor {
            publisher: "cfbenchmarks".into(),
            measure: "index".into(),
            roles: vec![],
            unit: "USD".into(),
            subject_registry: None,
        }]);
        let mut folded = view::Folded::default();
        let mut cut = 0u64;
        let mut apply_ev = |h: &mut History, wall_ns: u64, ev: Event| -> Result<(), String> {
            let stamp = Stamp {
                wall_ns,
                monotonic_ns: wall_ns,
            };
            folded.apply(cut, stamp, &ev);
            let tr = Transition {
                cut,
                stamp,
                ops: vec![Op::Apply {
                    event: ev,
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            };
            cut += 1;
            h.advance(&folded, &tr)
        };

        // 1. Live agreement + registered live Reported stream.
        let src = Source::of(Scoped::of(b"test", b"catalog"));
        let live_ag = Agreement::of(Scoped::of(b"test", b"LIVE-1"));
        apply_ev(
            &mut h,
            1_000,
            Event::ListingDeclared {
                listing: live_ag.clone(),
                constituting_source: src.clone(),
                params: Vec::new(),
                legs: Vec::new(),
            },
        )?;
        let brti_party = Party::of(Scoped::of(b"party", b"cfbenchmarks"));
        let brti_qty = Quantity::of(Scoped::of(b"index", b"BRTI"));
        apply_ev(
            &mut h,
            1_100,
            Event::StreamTick {
                party: brti_party.clone(),
                quantity: brti_qty.clone(),
                stream_label: "BRTI".into(),
                value: Q::from_u64(95_000),
                unit: exact::unit::UnitSpec::of(
                    exact::unit::Dimension::Ratio,
                    exact::unit::Denominator::One,
                    exact::num::PosQ::one(),
                ),
                valid_at: None,
            },
        )?;

        // 2. 10 ended agreements + 5 one-shot unregistered sports ticks.
        for i in 0..10u64 {
            let ag = Agreement::of(Scoped::of(b"test", format!("ENDED-{i}").as_bytes()));
            let ts = 2_000 + i * 10;
            apply_ev(
                &mut h,
                ts,
                Event::ListingDeclared {
                    listing: ag.clone(),
                    constituting_source: src.clone(),
                    params: Vec::new(),
                    legs: Vec::new(),
                },
            )?;
            apply_ev(
                &mut h,
                ts + 1,
                Event::SettlementFinalized { listing: ag },
            )?;
        }
        for i in 0..5u64 {
            let p = Party::of(Scoped::of(b"party", b"sports"));
            let q = Quantity::of(Scoped::of(b"play", format!("PLAY-{i}").as_bytes()));
            apply_ev(
                &mut h,
                3_000 + i,
                Event::StreamTick {
                    party: p,
                    quantity: q,
                    stream_label: format!("play-{i}"),
                    value: Q::from_u64(1),
                    unit: exact::unit::UnitSpec::of(
                        exact::unit::Dimension::Ratio,
                        exact::unit::Denominator::One,
                        exact::num::PosQ::one(),
                    ),
                    valid_at: None,
                },
            )?;
        }

        // Settle memory before eviction so IVF partitions hold all 17 rows.
        {
            let tracks = &h.tracks;
            h.memory.settle(&|r| &tracks[r].latest)?;
        }

        assert_eq!(h.active_tracks(), 17);
        let slots_before = h.track_slots();
        assert_eq!(slots_before, 17);

        // Keep at most 3 ended agreement exemplars: evicts 7 older ended agreements + 5 1-tick sports = 12.
        let evicted = h.evict_ended(3)?;
        assert_eq!(evicted, 12);
        assert_eq!(h.active_tracks(), 5);
        assert!(h.track(&Subject::Agreement(live_ag).key()).is_some());
        assert!(h
            .track(&Subject::Reported { party: brti_party, quantity: brti_qty }.key())
            .is_some());
        // Newest 3 ended agreements (ENDED-7, ENDED-8, ENDED-9) remain as recall exemplars.
        for i in 7..10u64 {
            let ag = Agreement::of(Scoped::of(b"test", format!("ENDED-{i}").as_bytes()));
            assert!(h.track(&Subject::Agreement(ag).key()).is_some());
        }
        for i in 0..7u64 {
            let ag = Agreement::of(Scoped::of(b"test", format!("ENDED-{i}").as_bytes()));
            assert!(h.track(&Subject::Agreement(ag).key()).is_none());
        }

        // 10 brand-new agreements must recycle freed slots in O(1) without growing track_slots(),
        // and Memory::settle must succeed cleanly over the recycled slots without double-inserts.
        for i in 0..10u64 {
            let ag = Agreement::of(Scoped::of(b"test", format!("FRESH-{i}").as_bytes()));
            apply_ev(
                &mut h,
                4_000 + i,
                Event::ListingDeclared {
                    listing: ag,
                    constituting_source: src.clone(),
                    params: Vec::new(),
                    legs: Vec::new(),
                },
            )?;
        }
        {
            let tracks = &h.tracks;
            h.memory.settle(&|r| &tracks[r].latest)?;
        }
        assert_eq!(h.track_slots(), slots_before);
        assert_eq!(h.active_tracks(), 15);

        // Verify generation guard: a stale async code targeting a recycled row with an outdated
        // generation is safely ignored, whereas the current generation applies cleanly.
        let recycled_row = h.rows[&Subject::Agreement(Agreement::of(Scoped::of(b"test", b"FRESH-0"))).key()];
        let current_gen = h.tracks[recycled_row].generation;
        assert!(current_gen > 1);
        let stale_applied = h.install_codes(&[(recycled_row, current_gen - 1, [0.5; super::super::memory::CODE])], 100)?;
        assert_eq!(stale_applied, 0, "stale async generation must never overwrite a recycled slot");
        assert!(h.memory.code(recycled_row).is_none());
        let fresh_applied = h.install_codes(&[(recycled_row, current_gen, [0.25; super::super::memory::CODE])], 100)?;
        assert_eq!(fresh_applied, 1);
        assert_eq!(h.memory.code(recycled_row), Some(&[0.25; super::super::memory::CODE]));

        // Verify priority coding queue: live Reported stream is routed into priority_uncoded
        // ahead of bulk Agreement backlog so cold-boot listings never starve active feeds.
        let eth_party = Party::of(Scoped::of(b"party", b"cfbenchmarks"));
        let eth_qty = Quantity::of(Scoped::of(b"index", b"ETHUSD_RTI"));
        h.register_series_descriptors([SeriesDescriptor {
            publisher: "cfbenchmarks".into(),
            measure: "index".into(),
            roles: Vec::new(),
            unit: "Ratio".into(),
            subject_registry: None,
        }]);
        apply_ev(
            &mut h,
            5_000,
            Event::StreamTick {
                party: eth_party.clone(),
                quantity: eth_qty.clone(),
                stream_label: "ETHUSD_RTI".into(),
                value: Q::from_u64(3_500),
                unit: exact::unit::UnitSpec::of(
                    exact::unit::Dimension::Ratio,
                    exact::unit::Denominator::One,
                    exact::num::PosQ::one(),
                ),
                valid_at: None,
            },
        )?;
        // Give one active FRESH-1 listing a live book so it enters bulk `uncoded` (not
        // `priority_uncoded`), proving `priority_uncoded_len` stays strictly isolated from bulk.
        apply_ev(
            &mut h,
            5_001,
            Event::BookSnapshot {
                origin: "test".into(),
                stream_id: 1,
                listing: Agreement::of(Scoped::of(b"test", b"FRESH-1")),
                extent: exact::schema::BookExtent::Full,
                bids: vec![exact::schema::BookLevel {
                    price: Q::from_u64(1),
                    qty: Q::from_u64(10),
                }],
                asks: Vec::new(),
                sequence: None,
            },
        )?;
        assert!(
            h.priority_uncoded.iter().any(|(s, _)| matches!(s, Subject::Reported { .. })),
            "live registered Reported feed must enter priority_uncoded ahead of bulk FIFO"
        );
        assert!(
            h.priority_uncoded_len() >= 2 && h.uncoded_len() > h.priority_uncoded_len(),
            "priority_uncoded_len ({}) must stay strictly isolated from bulk cold-boot uncoded backlog (total={})",
            h.priority_uncoded_len(),
            h.uncoded_len(),
        );
        Ok(())
    }
}
