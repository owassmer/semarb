//! The observation a listing pays on, as a fixing (`view::terms::Fixing`): a published series and
//! the operators applied to it, searched over what the listing itself states and held to every
//! value its venue recorded a determination resting on (`ACCEPTANCE.md` D4).
//!
//! - A **series** is a publisher's, tracked from the tape: every value its publisher states of it
//!   at a whole second (a relayed value is its publisher's by key, `codec::relay`). A listing
//!   **names** a series where its governing text writes exactly one tracked series' identifier as
//!   a whole token.
//! - A **window** is a trailing mean of a series: its end, one of the instants the listing
//!   declares, by parameter; its length, one of the whole numbers the listing's text writes, in
//!   seconds; and which of its two ends it holds. A term is a window and the places its mean is
//!   rounded to, to the nearest, or no rounding.
//! - Listings are held together as a **group**: one construction, and the series its texts name
//!   (or, where they name none, the words of its text with every numeral taken out). Each
//!   determination of a group's listing that states a number is a trial of every window of the
//!   group: where the fold holds every second of the window, the mean is computed exactly from
//!   the publisher's values, and a window no rounding of whose mean gives the stated value is
//!   refuted. Rounding places are those some stated value of the group writes. A group whose
//!   trials leave one term reads it; its listings' fixings are that term at each listing's own
//!   instant.
//! - A listing of a group no trial has reached reads, at tick zero, the one term its issuer's
//!   groups read that its own declaration binds (it declares the instant, its text writes the
//!   length, it names a series), counted on the listings so read that have since settled.
//!
//! Everything here is induced from recorded values, so every term is credal, stated with its
//! counts. A term states the window the venue's values reproduce; what a venue does where the
//! series has no value in the window is in no term here.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use exact::amount::{decimal_quantum, NearestRule, Rounding};
use exact::instant::UtcInstant;
use exact::name::{Quantity, Scoped};
use exact::num::{Int, Part, PosMag, PosQ, Q, Sign};
use exact::schema::ParamValue;
use view::terms::{Fixing, FixingRounding, Operator, PublishedSeries};
use view::{Event, Listing};

use crate::semantic::claim_table::{ClaimId, StringInterner};
use crate::semantic::egraph::{WallAuthority, Work};

/// The registry a publisher's key is in, as a fixing and a relayed tick both name it.
const PUBLISHER: &[u8] = b"publisher";
/// Canonical System One zero-decode partition axis distinguishing point-in-time observations from
/// time-window averages and cumulative sums (`docs/SYSTEM_ONE.md` §3.3).
pub(super) const OBSERVATION_SAMPLING_TASK: &str = "observation sampling";
pub(super) const OPT_POINT_IN_TIME: &str = "single point-in-time value without averaging";
pub(super) const OPT_WINDOW_AVERAGE: &str = "average or mean over a time window";

/// Which of a window's two ends are in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Closure {
    /// `[T - L, T)`.
    StartClosedEndOpen,
    /// `(T - L, T]`.
    StartOpenEndClosed,
}

impl Closure {
    fn code(self) -> &'static [u8] {
        match self {
            Closure::StartClosedEndOpen => b"start_closed_end_open",
            Closure::StartOpenEndClosed => b"start_open_end_closed",
        }
    }
}

/// A published series: its publisher's code in the registry of publishers, and the publisher's
/// own identifier of it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Series {
    pub publisher: Vec<u8>,
    pub id: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Running {
    pub start: String,
    pub interval: Closure,
    pub maximum: bool,
}

/// A trailing mean's shape: the listing parameter stating its end, its length and its closure.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Shape {
    pub end: String,
    pub seconds: u64,
    pub closure: Closure,
    /// Number of order statistics removed from each tail.
    pub trim: u64,
    pub running: Option<Running>,
}

/// A term: a window's shape and the rounding (places + tie rule) applied to its mean.
type Term = (Shape, Option<FixingRounding>);
/// A pool-level tick-zero term: window shape and decimal places (ties always left open at tick zero).
type PoolTerm = (Shape, Option<u32>);

/// A window at one listing's instant: `None` where the listing declares no such instant, and
/// its mean where the fold holds every second of it.
type Span = (i64, i64);


impl Shape {
    fn span_with(&self, instant: impl Fn(&str) -> Option<i64>) -> Option<Span> {
        let end = instant(&self.end)?;
        let Some(running) = &self.running else { return Some((end, end)) };
        let start = instant(&running.start)?;
        let (lo, hi) = match running.interval {
            Closure::StartClosedEndOpen => (start, end.checked_sub(1)?),
            Closure::StartOpenEndClosed => (start.checked_add(1)?, end),
        };
        let first = lo.div_euclid(MS_PER_S).checked_add(i64::from(lo.rem_euclid(MS_PER_S) != 0))?
            .checked_mul(MS_PER_S)?;
        let last = hi.div_euclid(MS_PER_S).checked_mul(MS_PER_S)?;
        (first <= last).then_some((first, last))
    }

    fn span(&self, stated: &Stated) -> Option<Span> {
        self.span_with(|name| stated.instants.iter().find(|(n, _, _)| n == name).map(|t| t.2))
    }

    fn span_from_instants(&self, instants: &[(String, i64)]) -> Option<Span> {
        self.span_with(|name| match instants.binary_search_by(|(n, _)| n.as_str().cmp(name)) {
            Ok(i) => Some(instants[i].1),
            Err(_) => None,
        })
    }

    fn bounds(&self, span: Span) -> Option<Span> {
        let first = window(span.0, self.seconds, self.closure)?.0;
        let last = window(span.1, self.seconds, self.closure)?.1;
        Some((first, last))
    }
}

/// A listing's fixing as System One reads it, and what establishes it: `None` where it is read
/// among its issuer's terms and no listing so read has settled yet.
#[derive(Clone, PartialEq, Eq)]
pub struct ReadFixing {
    pub fixing: Fixing,
    pub basis: Option<WallAuthority>,
}

/// Operand proposals shared by all declarations of one verified document.
/// Tokenization and numeric parsing are done once, away from the per-claim fold.
#[derive(Default, PartialEq, Eq)]
pub(super) struct Candidates {
    tokens: BTreeSet<String>,
    wholes: BTreeSet<u64>,
    percentages: BTreeSet<u64>,
    /// Whether System One's zero-decode `observation sampling` partition predicts a single
    /// point-in-time observation (`single > 0 && average <= 0`), proposing a 1-second window
    /// candidate strictly subject to empirical separation against recorded publisher ticks.
    point_observation: bool,
}

/// Deterministic 64-bit hash of a token string for compact `TickWatch` reverse lookup.
fn token_hash(token: &str) -> u64 {
    use sha2::{Digest, Sha256};
    const PREFIX_BYTES: usize = std::mem::size_of::<u64>();
    let digest = Sha256::digest(token.as_bytes());
    let mut prefix = [0u8; PREFIX_BYTES];
    prefix.copy_from_slice(&digest[..PREFIX_BYTES]);
    u64::from_le_bytes(prefix)
}

/// The exact and normalized-spelling hashes `register_series` checks for `id`.
pub(super) fn mention_hashes(id: &str) -> (u64, u64) {
    let exact = token_hash(id);
    let spelled = spelling(id);
    let norm = if spelled.is_empty() { exact } else { token_hash(&spelled) };
    (exact, norm)
}

/// An identifier's spelling: its letters and digits, in capitals, whatever separates them.
fn spelling(id: &str) -> String {
    let mut out = String::with_capacity(id.len());
    for b in id.bytes() {
        if b.is_ascii_alphanumeric() {
            out.push(char::from(b.to_ascii_uppercase()));
        }
    }
    out
}

fn hex_digest(bytes: &[u8; 32]) -> String {
    // classified(wire_fact): 16 lowercase hexadecimal digits
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = Vec::with_capacity(bytes.len() + bytes.len());
    for &b in bytes {
        // classified(wire_fact): high 4-bit nibble of one byte
        out.push(HEX[usize::from(b >> 4)]);
        // classified(wire_fact): low 4-bit nibble mask
        out.push(HEX[usize::from(b & 0x0f)]);
    }
    String::from_utf8(out).expect("hex digits are ASCII")
}

fn names(text:&str) -> impl Iterator<Item=&str> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|t| !t.is_empty())
}

impl Candidates {
    /// Tokenize the original layer before selecting operands. A positive span
    /// can end inside a grouped number or a publisher identifier. Its raw
    /// address is still evidence, but the fragment cannot seed a new binding.
    pub(super) fn add_layer(
        &mut self,
        layer: &str,
        spans: impl Iterator<Item = std::ops::Range<usize>>,
    ) {
        let mut ranges: Vec<_> = spans.collect();
        if ranges.is_empty() {
            return;
        }
        ranges.sort_unstable_by_key(|r| r.start);
        let mut furthest = 0;
        for range in &mut ranges {
            furthest = furthest.max(range.end);
            range.end = furthest;
        }
        // At least one individual span must contain the entire token.
        let covered = |start, end| {
            let n = ranges.partition_point(|r| r.start <= start);
            n > 0 && ranges[n - 1].end >= end
        };
        let numbers: Vec<_> = crate::align::tokens(layer).into_iter()
            .filter(|t| t.numeric).map(|t| t.span).collect();
        for number in &numbers {
            if !covered(number.start, number.end) {
                continue;
            }
            let Some(q) = crate::quantity::quantity(&layer[number.clone()]) else { continue };
            let Some(n) = whole(&q) else { continue };
            self.wholes.insert(n);
            if layer[number.end..].trim_start().as_bytes().first() == Some(&b'%') {
                self.percentages.insert(n);
            }
        }
        let mut offset = 0;
        for (end, separator) in layer.char_indices().chain(std::iter::once((layer.len(), ' '))) {
            if separator.is_ascii_alphanumeric() || separator == '_' {
                continue;
            }
            let token = &layer[offset..end];
            if !token.is_empty() && covered(offset, end) {
                let first = numbers.partition_point(|r| r.end <= offset);
                if numbers[first..].iter().take_while(|r| r.start < end)
                    .all(|r| covered(r.start, r.end))
                {
                    self.tokens.insert(token.to_owned());
                }
            }
            offset = end + separator.len_utf8();
        }
    }

    /// Record one verified zero-decode canonical partition classification from System One's native
    /// `classify::Head`. Full raw `f32` logit bits remain on `DocumentClassification`; here the
    /// calibrated logit vector proposes a 1-second point-observation candidate iff the point option
    /// is positive while the window-average option is non-positive (zero phrase matching).
    pub(super) fn add_classification(&mut self, task: &str, options: &[(String, u32)]) {
        if task != OBSERVATION_SAMPLING_TASK {
            return;
        }
        let mut single = None;
        let mut average = None;
        for (name, bits) in options {
            let score = f32::from_bits(*bits);
            if name == OPT_POINT_IN_TIME {
                single = Some(score);
            } else if name == OPT_WINDOW_AVERAGE {
                average = Some(score);
            }
        }
        if let (Some(single), Some(average)) = (single, average) {
            if single > 0.0 && average <= 0.0 {
                self.point_observation = true;
            }
        }
    }
}

/// A group compares as the exact concatenated label. Keep its construction
/// shared across a ladder, including any embedded separators in either part.
#[derive(Clone, Debug)]
struct GroupKey(Arc<String>, Arc<str>);

impl Ord for GroupKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if Arc::ptr_eq(&self.0, &other.0) {
            return self.1.cmp(&other.1);
        }
        let a = self.0.as_bytes();
        let b = other.0.as_bytes();
        let n = a.len().min(b.len());
        a[..n].cmp(&b[..n]).then_with(|| {
            if a.len() == b.len() {
                return self.1.cmp(&other.1);
            }
            a[n..].iter().chain(self.1.as_bytes()).cmp(b[n..].iter().chain(other.1.as_bytes()))
        })
    }
}

impl PartialOrd for GroupKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for GroupKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for GroupKey {}

/// What a listing states that a term can bind.
struct Stated {
    pool: Arc<str>,
    construction: Arc<String>,
    /// The instants it declares, by parameter, each once: one declared twice differently is none.
    instants: Vec<(String, UtcInstant, i64)>,
    /// The whole numbers its text writes.
    wholes: BTreeSet<u64>,
    percentages: BTreeSet<u64>,
    /// Each distinct token of the listing's own text shares the allocation in the reverse index.
    tokens: Box<[Arc<str>]>,
    /// Shared governing document content digests (`doc.digest`) indexed in `doc_claims`.
    doc_ids: Vec<[u8; 32]>,
    /// The retained documents whose proposals entered its candidates, by digest.
    documents: Vec<String>,
    /// The group defined by the words alone survives a later rival publisher.
    word_group: GroupKey,
    attribution: Attribution,
    /// Verified System One zero-decode classification predicting a single point-in-time reading.
    point_observation: bool,
}

/// Registration only adds distinct publishers. The first can identify a
/// release, a rival revokes that identification, and later arrivals cannot
/// restore uniqueness until a new declaration changes the mentioned tokens.
enum Attribution {
    NoMatch,
    Unique(Box<(Series, GroupKey)>),
    Multiple,
}

impl Stated {
    fn group_key(&self) -> &GroupKey {
        match &self.attribution {
            Attribution::Unique(named) => &named.1,
            Attribution::NoMatch | Attribution::Multiple => &self.word_group,
        }
    }

    fn series(&self) -> Option<&Series> {
        match &self.attribution {
            Attribution::Unique(named) => Some(&named.0),
            Attribution::NoMatch | Attribution::Multiple => None,
        }
    }
}

impl Attribution {
    fn add(&mut self, construction: &Arc<String>, id: &str, publisher: &[u8]) {
        *self = match self {
            Self::NoMatch => {
                let series = Series { publisher: publisher.to_vec(), id: id.to_owned() };
                Self::Unique(Box::new((series, GroupKey(Arc::clone(construction), Arc::from(format!("\u{0}series {id}"))))))
            }
            // The same series written twice names it once.
            Self::Unique(named) if named.0.id == id && named.0.publisher == publisher => return,
            Self::Unique(_) | Self::Multiple => Self::Multiple,
        };
    }
}

impl Stated {
    /// The term System One compiles for this listing: every operand proposed by its declarations
    /// and its governing corpus (the series identifiers and whole numbers its texts and retained
    /// documents write), the one term among them that reproduces every recorded value of its
    /// group. Compiled from those, it names its compiler, construction, documents and the values it
    /// was held to, so a recorded settlement that contradicts it retracts it and names the version.
    fn compiled(&self, reader_version: &str, how: &str, trials: u64) -> WallAuthority {
        let mut evidence = vec![self.construction.to_string()];
        evidence.extend(self.documents.iter().cloned());
        evidence.push(format!("{trials} recorded values reproduced"));
        WallAuthority::Compiled { compiler: format!("{reader_version} {how}"), evidence }
    }

    /// Only try exact integral ranks. A fractional boundary needs a separate
    /// rule specifying how to divide or round the observation at that rank.
    fn trims(&self, count: u64) -> impl Iterator<Item = u64> + '_ {
        std::iter::once(0).chain(self.percentages.iter().filter_map(move |percent| {
            // classified(wire_fact): percentages are hundredths
            let ranks = count.checked_mul(*percent)?;
            let tail = ranks / 100;
            (ranks.is_multiple_of(100) && tail.checked_mul(2)? < count).then_some(tail)
        }))
    }
}

/// One window of a group under trial: the distinct (mean, stated value) pairs it was held to.
#[derive(Default)]
struct Held {
    // A ladder of strikes repeats the same release. It is one fixing trial.
    windows: BTreeMap<Span, (Q, Q)>,
}

/// Exact rational wrapper ordered by value so distinct releases deduplicate in a `BTreeMap`.
#[derive(Clone, PartialEq, Eq)]
struct OrderedQ(Q);

impl Ord for OrderedQ {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match self.0.compare(&other.0) {
            exact::num::Cmp::Less => std::cmp::Ordering::Less,
            exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
            exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
        }
    }
}

impl PartialOrd for OrderedQ {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Distinct release of a group: all declared instants (sorted by parameter name), stated
/// determination value, and decimal precision. A 300-strike ladder collapses to one key.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ReleaseKey {
    instants: Vec<(String, i64)>,
    value: OrderedQ,
    decimals: u32,
}

impl ReleaseKey {
    fn of(stated: &Stated, value: &Q, decimals: u32) -> Self {
        let mut instants: Vec<(String, i64)> =
            stated.instants.iter().map(|(n, _, ms)| (n.clone(), *ms)).collect();
        instants.sort_unstable();
        Self { instants, value: OrderedQ(value.clone()), decimals }
    }
}

/// Every shape starts with the same append-only set of series. Existing indices never shift on
/// incremental series arrival; `series_index` gives O(1) lookup by series identity.
#[derive(Default)]
struct Windows {
    series: Vec<Series>,
    series_index: HashMap<Series, usize>,
    shapes: BTreeMap<Shape, Trials>,
}

#[derive(Default)]
struct Trials {
    held: BTreeMap<usize, Held>,
    refuted: BTreeSet<usize>,
}

impl Windows {
    fn new(series: Vec<Series>, stated: &Stated, group_point_observation: bool) -> Self {
        let mut shapes = BTreeMap::new();
        if !series.is_empty() {
            let extra_point = group_point_observation && !stated.wholes.contains(&1);
            for (end, _, end_ms) in &stated.instants {
                for seconds in stated.wholes.iter().copied().chain(extra_point.then_some(1)) {
                    for closure in [Closure::StartClosedEndOpen, Closure::StartOpenEndClosed] {
                        for trim in stated.trims(seconds) {
                            let mut shape = Shape { end: end.clone(), seconds, closure, trim, running: None };
                            shapes.insert(shape.clone(), Trials::default());
                            for (start, _, start_ms) in &stated.instants {
                                if start_ms >= end_ms {
                                    continue;
                                }
                                for interval in [Closure::StartClosedEndOpen, Closure::StartOpenEndClosed] {
                                    for maximum in [false, true] {
                                        shape.running = Some(Running { start: start.clone(), interval, maximum });
                                        shapes.insert(shape.clone(), Trials::default());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let series_index = series.iter().enumerate().map(|(i, s)| (s.clone(), i)).collect();
        Self { series, series_index, shapes }
    }

    fn append_series(&mut self, series: Series) -> usize {
        if let Some(&idx) = self.series_index.get(&series) {
            return idx;
        }
        let idx = self.series.len();
        self.series_index.insert(series.clone(), idx);
        self.series.push(series);
        idx
    }

    fn all_refuted(&self) -> bool {
        !self.series.is_empty()
            && self
                .shapes
                .values()
                .all(|trials| trials.refuted.len() >= self.series.len())
    }
}

#[derive(Default)]
struct Group {
    /// Distinct releases counted in this group: `ReleaseKey -> (listing count, any window held)`.
    releases: BTreeMap<ReleaseKey, (u64, bool)>,
    endpoints: BTreeSet<i64>,
    pool: Arc<str>,
    /// Every candidate window, once the group's first trial has stated them.
    windows: Option<Windows>,
    /// The decimal places its stated values write.
    decimals: BTreeSet<u32>,
    determinations: u64,
    /// Determinations no window of it could be held to: the fold holds no whole window.
    unheld: u64,
    /// The one term it reads, as last computed: the one its trials leave, or, where they leave
    /// several, the one whose window its issuer's identified groups read.
    reads: Option<(Series, Term)>,
    /// Whether its trials leave its term alone (false: its issuer's groups chose among several).
    identified: bool,
    /// Each listing whose determination is counted in it: the value stated and its places.
    tried: BTreeMap<ClaimId, (Q, u32)>,
}

/// How many groups the search has left in each state.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ObservedCensus {
    /// Series tracked, and the values held of them.
    pub series: usize,
    pub values: usize,
    pub groups: usize,
    /// Groups whose trials leave one term.
    pub explained: usize,
    /// Groups whose trials leave two terms or more.
    pub ambiguous: usize,
    /// Of those, the groups that read the one whose window their issuer's identified groups read.
    pub chosen_by_issuer: usize,
    /// Groups every window of which a trial refuted.
    pub refuted: usize,
    /// Groups no determination of which could be held to a whole window.
    pub untested: usize,
    pub determinations: u64,
    pub unheld_determinations: u64,
    /// For each issuer: settled listings read at tick zero among its terms and held to their
    /// value, and how many of them it did not reproduce.
    pub tick_zero_settled: BTreeMap<String, (u64, u64)>,
}

/// A forecast frozen before the first trial. An amended determination can
/// change its score, but cannot substitute a later forecast for it.
struct Forecast {
    pool: Arc<str>,
    mean: Q,
    places: Option<u32>,
    disagreement: Option<bool>,
}

/// Reverse token index keyed by shared token text and dense 4-byte `ClaimId`s.
type Mentions = HashMap<Arc<str>, HashSet<ClaimId>>;

/// Both slices are the distinct tokens collected in lexical order by
/// listed. Walk them once, leaving every surviving reverse edge in place.
fn revise_mentions(
    index: &mut Mentions,
    work: &mut Work,
    claim: ClaimId,
    before: &[Arc<str>],
    after: &[Arc<str>],
) {
    let mut old = before.iter().peekable();
    let mut new = after.iter().peekable();
    loop {
        use std::cmp::Ordering;
        let order = match (old.peek(), new.peek()) {
            (Some(a), Some(b)) => a.cmp(b),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => break,
        };
        work.visited += 1;
        match order {
            Ordering::Equal => {
                old.next();
                new.next();
                work.unchanged += 1;
                work.reused += 1;
            }
            Ordering::Less => {
                let token = old.next().expect("a departed token");
                let claims = index.get_mut(token).expect("a held mention");
                claims.remove(&claim);
                if claims.is_empty() {
                    index.remove(token);
                }
                work.invalidated += 1;
            }
            Ordering::Greater => {
                let token = new.next().expect("a new token");
                index.entry(token.clone()).or_default().insert(claim);
                work.recomputed += 1;
            }
        }
    }
}

type DocEntry = Vec<(String, String)>;
type DocMatches = (u64, Vec<(String, Vec<u8>)>);

/// A series' values, one at each whole second it was stated, and the runs of consecutive seconds
/// they make: each run by its first second, holding its last. A window is whole exactly where one
/// run holds it, which the runs answer at once, however long the window or the history before it.
#[derive(Default)]
pub(super) struct Path {
    values: BTreeMap<i64, Q>,
    runs: BTreeMap<i64, i64>,
}

impl Path {
    /// Keep `value` at `ms` where none is held there: the first value stated for a second is kept.
    fn keep_first(&mut self, ms: i64, value: &Q) {
        if let std::collections::btree_map::Entry::Vacant(held) = self.values.entry(ms) {
            held.insert(value.clone());
            self.join(ms);
        }
    }

    /// Hold `value` at `ms`, in place of any held there, and say what was.
    #[cfg(test)]
    pub(super) fn insert(&mut self, ms: i64, value: Q) -> Option<Q> {
        let held = self.values.insert(ms, value);
        if held.is_none() {
            self.join(ms);
        }
        held
    }

    /// Take the value at `ms` out, splitting the run that held it.
    #[cfg(test)]
    pub(super) fn remove(&mut self, ms: &i64) -> Option<Q> {
        let held = self.values.remove(ms)?;
        if let Some((&first, &last)) = self.runs.range(..=*ms).next_back() {
            self.runs.remove(&first);
            if first < *ms {
                self.runs.insert(first, *ms - MS_PER_S);
            }
            if *ms < last {
                self.runs.insert(*ms + MS_PER_S, last);
            }
        }
        Some(held)
    }

    /// A second newly held joins the run ending just before it and the one starting just after.
    fn join(&mut self, ms: i64) {
        let before = self.runs.range(..ms).next_back()
            .and_then(|(&first, &last)| (last.checked_add(MS_PER_S) == Some(ms)).then_some(first));
        let after = ms.checked_add(MS_PER_S).and_then(|next| self.runs.remove(&next));
        let first = match before {
            Some(first) => first,
            None => ms,
        };
        let last = match after {
            Some(last) => last,
            None => ms,
        };
        self.runs.insert(first, last);
    }

    /// The run holding `ms`: its first and last seconds.
    fn run_at(&self, ms: i64) -> Option<(i64, i64)> {
        let (&first, &last) = self.runs.range(..=ms).next_back()?;
        (last >= ms).then_some((first, last))
    }

    /// Whether every second from `first` to `last` is held.
    fn covers(&self, first: i64, last: i64) -> bool {
        self.run_at(first).is_some_and(|(_, end)| end >= last)
    }

    /// Going back from `last` no further than `first`, the latest second not held: `last` itself
    /// where it is not held, else the one before the earliest held second of its run in that range
    /// (as walking the held seconds back from `last` reaches it).
    fn latest_missing(&self, first: i64, last: i64) -> i64 {
        let Some((start, _)) = self.run_at(last) else {
            return last;
        };
        let reached = start.max(first);
        match reached.checked_sub(MS_PER_S) {
            Some(before) => before,
            None => reached,
        }
    }

    pub(super) fn get(&self, ms: &i64) -> Option<&Q> {
        self.values.get(ms)
    }

    pub(super) fn contains_key(&self, ms: &i64) -> bool {
        self.values.contains_key(ms)
    }

    pub(super) fn len(&self) -> usize {
        self.values.len()
    }

    pub(super) fn range(&self, held: std::ops::RangeInclusive<i64>) -> std::collections::btree_map::Range<'_, i64, Q> {
        self.values.range(held)
    }

    #[cfg(test)]
    pub(super) fn first_key_value(&self) -> Option<(&i64, &Q)> {
        self.values.first_key_value()
    }

    #[cfg(test)]
    pub(super) fn last_key_value(&self) -> Option<(&i64, &Q)> {
        self.values.last_key_value()
    }
}

impl IntoIterator for Path {
    type Item = (i64, Q);
    type IntoIter = std::collections::btree_map::IntoIter<i64, Q>;
    fn into_iter(self) -> Self::IntoIter {
        self.values.into_iter()
    }
}

/// A window statistic's terms beside its series: the span it is taken over, the window's length,
/// closure and trim, and the extreme a running statistic takes.
type Statistic = (Span, u64, Closure, u64, Option<bool>);

/// The search's state.
#[derive(Default)]
pub struct Observed {
    /// Each window statistic the search has taken, by its series and terms. A second's value is
    /// the first stated for it and is never removed, so a statistic taken over whole windows is
    /// final: every trial reads it again without the arithmetic.
    statistics: std::cell::RefCell<HashMap<Series, BTreeMap<Statistic, Q>>>,
    paths: BTreeMap<Series, Path>,
    /// The publishers of each series identifier tracked.
    ids: BTreeMap<String, BTreeSet<Vec<u8>>>,
    /// Each tracked identifier by its spelling: its letters and digits, in capitals. A text that
    /// writes `ETHUSDRTI` writes CF Benchmarks' `ETHUSD_RTI`.
    spelled: BTreeMap<String, BTreeSet<String>>,
    listings: BTreeMap<ClaimId, Stated>,
    groups: BTreeMap<GroupKey, Group>,
    /// For each issuer, each term its groups read and how many of them read it.
    pool_terms: BTreeMap<Arc<str>, BTreeMap<PoolTerm, usize>>,
    forecasts: BTreeMap<ClaimId, Option<Forecast>>,
    tick_zero: BTreeMap<Arc<str>, (u64, u64)>,
    /// The group each listing's determination is counted in.
    trialed: BTreeMap<ClaimId, GroupKey>,
    /// The listings of each group, determined or not: those whose fixing its term states.
    members: BTreeMap<GroupKey, BTreeSet<ClaimId>>,
    /// For each issuer, each window its groups' trials identified alone, and how many such groups
    /// read it: what a group left with several windows is read by.
    identified: BTreeMap<Arc<str>, BTreeMap<Shape, usize>>,
    /// Groups left with several windows, to read again once an issuer's identified windows
    /// change.
    revisit: BTreeSet<GroupKey>,
    /// Groups requiring a full rebuild from `tried` (on retraction or unseen decimal precision).
    stale: BTreeSet<GroupKey>,
    /// Groups needing only specific series evaluated incrementally (newly arrived series or a
    /// waited second becoming available), leaving every other series' trials intact.
    retry_series: BTreeMap<GroupKey, BTreeSet<Series>>,
    // A new publisher can affect only declarations mentioning its
    // identifier and searches that explicitly range over every series.
    mentions: Mentions,
    pub(super) mention_work: Work,
    /// Bumped whenever a new series publisher is registered so per-document match caches refresh.
    ids_version: u64,
    /// Shared governing document token spellings indexed once per unique document digest.
    doc_refs: HashMap<[u8; 32], DocEntry>,
    /// Reverse index from governing document tokens to the unique document digests carrying them.
    doc_mentions: HashMap<Arc<str>, BTreeSet<[u8; 32]>>,
    /// Listings citing each shared governing document digest.
    doc_claims: HashMap<[u8; 32], BTreeSet<ClaimId>>,
    /// Cached `(id, publisher)` matches per document digest at `ids_version`.
    doc_matches: HashMap<[u8; 32], DocMatches>,
    unrestricted: BTreeSet<GroupKey>,
    // Every possible final second of an unrestricted determination. A
    // newly encountered series cannot affect a trial without this tick.
    by_endpoint: BTreeMap<i64, BTreeSet<GroupKey>>,
    ambiguous: BTreeMap<Arc<str>, BTreeSet<GroupKey>>,
    changed_groups: BTreeSet<GroupKey>,
    changed_pools: BTreeSet<Arc<str>>,
    by_pool: BTreeMap<Arc<str>, BTreeSet<ClaimId>>,
    // A window cannot complete until this particular missing tick arrives.
    waiting: BTreeMap<Series, BTreeMap<i64, BTreeSet<GroupKey>>>,
}

// classified(wire_fact): nanoseconds in a millisecond
const NS_PER_MS: i128 = 1_000_000;
// classified(wire_fact): milliseconds in a second
const MS_PER_S: i64 = 1000;

pub(super) fn int_i128(i: &Int) -> Option<i128> {
    match i {
        Int::Zero => Some(0),
        Int::Of { sign, mag } => {
            let m = mag.as_mag();
            // classified(wire_fact): an i128 holds two 64-bit limbs
            if m.limb_len() > 2 {
                return None;
            }
            // classified(wire_fact): a limb is 64 bits
            let v = u128::from(m.limb_at(0)) | (u128::from(m.limb_at(1)) << 64);
            let v = match i128::try_from(v) {
                Ok(v) => v,
                Err(_) => return None,
            };
            Some(match sign {
                Sign::Pos => v,
                Sign::Neg => -v,
            })
        }
    }
}

/// An instant in milliseconds of the UTC clock, rounded down.
fn instant_ms(at: &UtcInstant) -> Option<i64> {
    let ns = int_i128(at.ticks_ns())?;
    let Ok(ms) = i64::try_from(ns.div_euclid(NS_PER_MS)) else {
        return None;
    };
    Some(ms)
}

/// A positive whole number that fits 64 bits.
fn whole(q: &Q) -> Option<u64> {
    let floored = q.floored();
    if floored.part != Part::Whole {
        return None;
    }
    let n = int_i128(&floored.floor)?;
    if n <= 0 {
        return None;
    }
    let Ok(n) = u64::try_from(n) else {
        return None;
    };
    Some(n)
}

/// Whether `stated` is an admissible value of `mean` rounded to `places` decimal places with ties
/// left open, or equal to `mean` when `places` is `None`. Delegates directly to `exact::amount`.
fn rounds_to(mean: &Q, stated: &Q, places: Option<u32>) -> bool {
    let Some(places) = places else {
        return mean == stated;
    };
    NearestRule::TieOpen.admits(&decimal_quantum(places), mean, stated)
}

/// Infer a determinate nearest-rounding tie rule (`HalfUp` or `HalfEven`) from exact half-step
/// ties observed in `pairs`, or leave ties open (`TieOpen`) unless recorded ties uniquely refute
/// every rival tie rule (`HalfUp`, `HalfEven`, `HalfDown`).
fn tie_mode<'a>(places: u32, pairs: impl Iterator<Item = (&'a Q, &'a Q)>) -> NearestRule {
    let quantum = decimal_quantum(places);
    let mut up = true;
    let mut even = true;
    let mut down = true;
    for (mean, stated) in pairs {
        let floored = mean.over(Sign::Pos, &quantum).floored();
        if floored.part != Part::Half {
            continue;
        }
        up &= NearestRule::HalfUp.admits(&quantum, mean, stated);
        even &= NearestRule::HalfEven.admits(&quantum, mean, stated);
        down &= Rounding::Down.apply(&quantum, mean) == *stated;
    }
    match (up, even, down) {
        (true, false, false) => NearestRule::HalfUp,
        (false, true, false) => NearestRule::HalfEven,
        _ => NearestRule::TieOpen,
    }
}

/// The sum of the values `path` holds from `first` to `last`, where it holds `count` of them: the
/// window is whole. `None` where it holds another number.
fn whole_sum(path: &Path, first: i64, last: i64, count: u64) -> Option<Q> {
    if !path.covers(first, last) {
        return None;
    }
    let mut sum = Q::zero();
    let mut found = 0u64;
    for (_, value) in path.range(first..=last) {
        sum = sum.add(value);
        found += 1;
    }
    (found == count).then_some(sum)
}

/// The first and last whole seconds of a window, in milliseconds of the UTC clock, and how many
/// whole seconds lie between them, ends included.
fn window(end_ms: i64, seconds: u64, closure: Closure) -> Option<(i64, i64, u64)> {
    let length = match i64::try_from(seconds) {
        Ok(s) => s.checked_mul(MS_PER_S)?,
        Err(_) => return None,
    };
    let start = end_ms.checked_sub(length)?;
    let (lo, hi) = match closure {
        Closure::StartClosedEndOpen => (start, end_ms - 1),
        Closure::StartOpenEndClosed => (start + 1, end_ms),
    };
    let first = (lo.div_euclid(MS_PER_S) + i64::from(lo.rem_euclid(MS_PER_S) != 0)) * MS_PER_S;
    let last = hi.div_euclid(MS_PER_S) * MS_PER_S;
    if last < first {
        return None;
    }
    let Ok(count) = u64::try_from((last - first) / MS_PER_S + 1) else {
        return None;
    };
    Some((first, last, count))
}

impl Group {
    /// Every term its trials leave: a window held to a trial at least, with each rounding every
    /// pair it was held to agrees with.
    fn survivors(&self) -> Vec<(Series, Term)> {
        let mut out = Vec::new();
        if let Some(windows) = &self.windows {
            for (shape, trials) in &windows.shapes {
                for (&i, held) in &trials.held {
                    let places = std::iter::once(None).chain(self.decimals.iter().copied().map(Some));
                    for p in places {
                        if held.windows.values().all(|(mean, stated)| rounds_to(mean, stated, p)) {
                            let rounding = p.map(|places| FixingRounding {
                                places,
                                mode: tie_mode(places, held.windows.values().map(|(m, s)| (m, s))),
                            });
                            out.push((windows.series[i].clone(), (shape.clone(), rounding)));
                        }
                    }
                }
            }
        }
        out.sort_unstable();
        out
    }

    fn trials(&self, series: &Series, shape: &Shape) -> u64 {
        let Some(windows) = &self.windows else { return 0 };
        let Some(&i) = windows.series_index.get(series) else { return 0 };
        match windows.shapes.get(shape).and_then(|t| t.held.get(&i)) {
            Some(held) => u64::try_from(held.windows.len()).expect("distinct windows fit u64"),
            None => 0,
        }
    }
}

/// A group whose own recorded trials uniquely identified its published series, window shape,
/// and rounding rule (`group.identified == true`, earning `WallAuthority::Compiled`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdentifiedGroup {
    pub group: String,
    pub series: Series,
    pub shape: Shape,
    pub rounding: Option<FixingRounding>,
    pub trials: u64,
}

/// Only the publisher's own statement for a whole second can update a
/// fixing. Use the identical test on the decision and interpretation lanes.
/// A recognized tick by what the search reads of it: the series' publisher, its identifier and
/// the whole second it states.
pub type TickKey = (Vec<u8>, String, i64);

/// The tick a search reads from `event`, where it reads one.
pub fn tick_key(event: &Event) -> Option<TickKey> {
    tick_value(event).map(|(publisher, id, ms, _)| (publisher.to_vec(), id.to_owned(), ms))
}

/// Which ticks can move the search, as it stands: a tick of a series it has not yet tracked, a
/// tick at a second some window waits on, or a tick at an end second of a group whose windows
/// lack a series the search tracks. Every other tick only adds a value no window yet reads, and
/// so changes nothing the search publishes. A watch never misses a tick that moves the search,
/// and names the construction of every group a tick it can move is read by.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TickWatch {
    pub known: BTreeSet<(Vec<u8>, String)>,
    /// Each (series, second) some window waits on: the constructions of the groups waiting.
    pub waits: BTreeMap<TickKey, BTreeSet<Arc<String>>>,
    /// Each end second of a group whose windows lack a series the search tracks: the
    /// constructions of those groups.
    pub lagging: BTreeMap<i64, BTreeSet<Arc<String>>>,
    /// Each end second of any group that already holds a candidate-window search: a newly
    /// arriving unseen series at this second can enter that group's `retry_series`.
    pub endpoints: BTreeMap<i64, BTreeSet<Arc<String>>>,
    /// Deduplicated construction names referenced by `mentioned`.
    pub constructions: Vec<Arc<String>>,
    /// Deterministic 64-bit hashes of tokens (and their spellings) mentioned by listings or
    /// governing documents of groups with an active reading or trial whose attribution is
    /// not already `Multiple`. An unseen series whose id matches a hash can move only those
    /// constructions.
    pub mentioned: BTreeMap<u64, Vec<u32>>,
}

impl TickWatch {
    /// Whether the tick `key` can move the search this watch was taken from.
    pub fn matters(&self, key: &TickKey) -> bool {
        let (publisher, id, ms) = key;
        !self.known.contains(&(publisher.clone(), id.clone()))
            || self.waits.contains_key(key)
            || self.lagging.contains_key(ms)
    }

    /// Constructions whose active/trialed groups mention `id` or its normalized spelling.
    pub fn mentioned_constructions<'a>(&'a self, id: &str) -> impl Iterator<Item = &'a Arc<String>> {
        let (exact, norm) = mention_hashes(id);
        let first = self.mentioned.get(&exact).into_iter().flatten();
        let second = (norm != exact)
            .then(|| self.mentioned.get(&norm))
            .flatten()
            .into_iter()
            .flatten();
        first.chain(second).filter_map(|&idx| {
            let Ok(i) = usize::try_from(idx) else {
                return None;
            };
            self.constructions.get(i)
        })
    }
}

/// Extract `(publisher, series_id, epoch_ms, value)` from a whole-second publisher `StreamTick`.
pub fn whole_second_tick(event: &Event) -> Option<(&[u8], &str, i64, &Q)> {
    tick_value(event)
}

/// Values publishers stated for whole seconds, recorded before the tape: each series by its
/// publisher's code and its own identifier, from its first second, then one value, or none, for
/// each second after it.
pub type Carried = Vec<(String, String, i64, Vec<Option<Q>>)>;

fn tick_value(event: &Event) -> Option<(&[u8], &str, i64, &Q)> {
    let Event::StreamTick { party, quantity, value, valid_at: Some(at), .. } = event else {
        return None;
    };
    let publisher = party.id().code();
    if party.id().registry() != PUBLISHER || publisher != quantity.id().registry() {
        return None;
    }
    let ns = int_i128(at.ticks_ns())?;
    let Ok(ms) = i64::try_from(ns.div_euclid(NS_PER_MS)) else { return None };
    if ns.rem_euclid(NS_PER_MS) != 0 || ms.rem_euclid(MS_PER_S) != 0 {
        return None;
    }
    let Ok(id) = std::str::from_utf8(quantity.id().code()) else { return None };
    Some((publisher, id, ms, value))
}

impl Observed {
    /// Hold values recorded before the tape as the tape's own are held: the first stated for a
    /// second is the one kept, whichever came first.
    pub fn carry(&mut self, carried: &Carried) -> Result<(), String> {
        for (publisher, id, first, values) in carried {
            let series = Series { publisher: publisher.as_bytes().to_vec(), id: id.clone() };
            let mut second = *first;
            for value in values {
                if let Some(value) = value {
                    let ms = second.checked_mul(MS_PER_S).ok_or("a carried second past the clock")?;
                    self.record(series.clone(), ms, value);
                }
                second = second.checked_add(1).ok_or("a carried second past the clock")?;
            }
        }
        Ok(())
    }

    /// The first value stated for each second is the one kept. Says whether the tick moved the
    /// search: whether it named a series not yet tracked, or made a group's windows stale.
    pub fn tick(&mut self, event: &Event) -> bool {
        match tick_value(event) {
            Some((publisher, id, ms, value)) => {
                self.record(Series { publisher: publisher.to_vec(), id: id.to_owned() }, ms, value)
            }
            None => false,
        }
    }

    fn record(&mut self, series: Series, ms: i64, value: &Q) -> bool {
        let mut moved = false;
        let Series { id, publisher } = &series;
        if !self.ids.get(id).is_some_and(|publishers| publishers.contains(publisher)) {
            self.register_series(id, publisher);
            moved = true;
        }
        for key in self.by_endpoint.get(&ms).into_iter().flatten() {
            if self.groups.get(key).and_then(|g| g.windows.as_ref())
                .is_some_and(|windows| !windows.series_index.contains_key(&series))
            {
                if !self.stale.contains(key) {
                    self.retry_series.entry(key.clone()).or_default().insert(series.clone());
                }
                moved = true;
            }
        }
        if let Some(keys) = self.waiting.get_mut(&series).and_then(|times| times.remove(&ms)) {
            for key in keys {
                if !self.stale.contains(&key) {
                    self.retry_series.entry(key).or_default().insert(series.clone());
                }
            }
            moved = true;
        }
        self.paths.entry(series).or_default().keep_first(ms, value);
        moved
    }

    /// The ticks that can move the search as it stands ([`TickWatch`]). An end second is watched
    /// for any series where its group's windows can lack one the search tracks: where they hold
    /// fewer series than it tracks, or one it does not.
    pub fn watch(&self) -> TickWatch {
        let known = self.ids.iter()
            .flat_map(|(id, publishers)| publishers.iter().map(move |p| (p.clone(), id.clone())))
            .collect();
        let waits = self.waiting.iter()
            .flat_map(|(series, times)| times.iter().map(move |(ms, keys)| {
                let constructions = keys.iter().map(|key| Arc::clone(&key.0)).collect();
                ((series.publisher.clone(), series.id.clone(), *ms), constructions)
            }))
            .collect();
        let lagging = self.by_endpoint.iter()
            .filter_map(|(ms, keys)| {
                let constructions: BTreeSet<Arc<String>> = keys.iter()
                    .filter(|key| self.groups.get(*key).and_then(|g| g.windows.as_ref())
                        .is_some_and(|windows| windows.series.len() < self.paths.len()
                            || windows.series.iter().any(|series| !self.paths.contains_key(series))))
                    .map(|key| Arc::clone(&key.0))
                    .collect();
                (!constructions.is_empty()).then_some((*ms, constructions))
            })
            .collect();
        let endpoints = self.by_endpoint.iter()
            .filter_map(|(ms, keys)| {
                let constructions: BTreeSet<Arc<String>> = keys.iter()
                    .filter(|key| self.groups.get(*key).is_some_and(|g| g.windows.is_some()))
                    .map(|key| Arc::clone(&key.0))
                    .collect();
                (!constructions.is_empty()).then_some((*ms, constructions))
            })
            .collect();
        let mut constructions: Vec<Arc<String>> = Vec::new();
        let mut construction_ids: HashMap<Arc<String>, u32> = HashMap::new();
        let mut mentioned: BTreeMap<u64, Vec<u32>> = BTreeMap::new();
        for (group_key, group) in &self.groups {
            if group.reads.is_none() && group.tried.is_empty() {
                continue;
            }
            let Some(members) = self.members.get(group_key) else {
                continue;
            };
            let mut group_idx: Option<u32> = None;
            for &claim in members {
                let Some(stated) = self.listings.get(&claim) else {
                    continue;
                };
                if matches!(stated.attribution, Attribution::Multiple) {
                    continue;
                }
                let idx = match group_idx {
                    Some(idx) => idx,
                    None => {
                        let next = match construction_ids.get(&group_key.0) {
                            Some(&existing) => existing,
                            None => {
                                let Ok(id) = u32::try_from(constructions.len()) else {
                                    continue;
                                };
                                constructions.push(Arc::clone(&group_key.0));
                                construction_ids.insert(Arc::clone(&group_key.0), id);
                                id
                            }
                        };
                        group_idx = Some(next);
                        next
                    }
                };
                for token in &stated.tokens {
                    let (exact, norm) = mention_hashes(token);
                    mentioned.entry(exact).or_default().push(idx);
                    if norm != exact {
                        mentioned.entry(norm).or_default().push(idx);
                    }
                }
                for doc_id in &stated.doc_ids {
                    for (tok, spelled_tok) in self.doc_refs.get(doc_id).into_iter().flatten() {
                        let exact = token_hash(tok);
                        mentioned.entry(exact).or_default().push(idx);
                        if !spelled_tok.is_empty() {
                            let norm = token_hash(spelled_tok);
                            if norm != exact {
                                mentioned.entry(norm).or_default().push(idx);
                            }
                        }
                    }
                }
            }
        }
        for ids in mentioned.values_mut() {
            ids.sort_unstable();
            ids.dedup();
        }
        TickWatch { known, waits, lagging, endpoints, constructions, mentioned }
    }

    /// Whether `claim`'s group is one of its issuer's ambiguous groups: one whose window is read
    /// from the windows its issuer's other groups identify, and moves when one of those does.
    pub(super) fn ambiguous_listing(&self, claim: ClaimId) -> bool {
        let Some(stated) = self.listings.get(&claim) else { return false };
        let key = stated.group_key();
        self.groups.get(key).is_some_and(|group| {
            self.ambiguous.get(&group.pool).is_some_and(|keys| keys.contains(key))
        })
    }

    fn register_document(&mut self, doc: &Arc<super::native::DocumentProposals>) {
        let id = doc.digest;
        if self.doc_refs.contains_key(&id) {
            return;
        }
        let mut spelled_tokens = Vec::with_capacity(doc.candidates.tokens.len());
        for token in &doc.candidates.tokens {
            let key = match self.doc_mentions.get_key_value(token.as_str()) {
                Some((shared, _)) => Arc::clone(shared),
                None => Arc::from(token.as_str()),
            };
            self.doc_mentions.entry(key).or_default().insert(id);
            spelled_tokens.push((token.clone(), spelling(token)));
        }
        self.doc_refs.insert(id, spelled_tokens);
    }

    fn ensure_doc_matches(&mut self, doc_id: [u8; 32]) {
        if self.doc_matches.get(&doc_id).is_some_and(|(ver, _)| *ver == self.ids_version) {
            return;
        }
        let mut found: BTreeSet<(String, Vec<u8>)> = BTreeSet::new();
        if let Some(spelled_tokens) = self.doc_refs.get(&doc_id) {
            for (token, spelled_tok) in spelled_tokens {
                let exact = self.ids.get_key_value(token.as_str()).map(|(id, _)| id.as_str());
                let by_spelling = self
                    .spelled
                    .get(spelled_tok.as_str())
                    .into_iter()
                    .flatten()
                    .map(String::as_str);
                for id in exact.into_iter().chain(by_spelling) {
                    for publisher in self.ids.get(id).into_iter().flatten() {
                        found.insert((id.to_owned(), publisher.clone()));
                    }
                }
            }
        }
        self.doc_matches.insert(doc_id, (self.ids_version, found.into_iter().collect()));
    }

    /// Re-deduplicate shared pool `Arc<str>` allocations after restoring from a Meaning root.
    pub(super) fn reintern_strings(&mut self, strings: &mut StringInterner) {
        for stated in self.listings.values_mut() {
            strings.intern_shared(&mut stated.pool);
        }
        for group in self.groups.values_mut() {
            strings.intern_shared(&mut group.pool);
        }
        for forecast in self.forecasts.values_mut().flatten() {
            strings.intern_shared(&mut forecast.pool);
        }
    }

    fn register_series(&mut self, id: &str, publisher: &[u8]) {
        let spelled = spelling(id);
        let mut affected: Vec<ClaimId> = self
            .mentions
            .get(id)
            .into_iter()
            .flatten()
            .chain(self.mentions.get(spelled.as_str()).into_iter().flatten())
            .copied()
            .chain(
                self.doc_mentions
                    .get(id)
                    .into_iter()
                    .flatten()
                    .chain(self.doc_mentions.get(spelled.as_str()).into_iter().flatten())
                    .flat_map(|doc_id| self.doc_claims.get(doc_id).into_iter().flatten().copied()),
            )
            .collect();
        affected.sort_unstable();
        affected.dedup();
        self.ids.entry(id.to_owned()).or_default().insert(publisher.to_vec());
        self.spelled.entry(spelled).or_default().insert(id.to_owned());
        self.ids_version += 1;
        for claim in affected {
            let stated = self.listings.get_mut(&claim).expect("a mention names a listing");
            if matches!(stated.attribution, Attribution::Multiple) {
                continue;
            }
            let old = stated.group_key().to_owned();
            stated.attribution.add(&stated.construction, id, publisher);
            let next = stated.group_key().to_owned();
            self.leave(&old, claim);
            self.members.entry(next.clone()).or_default().insert(claim);
            if let Some(trial) = self.groups.get_mut(&old).and_then(|g| g.tried.remove(&claim)) {
                self.trialed.insert(claim, next.clone());
                self.groups.entry(next.clone()).or_default().tried.insert(claim, trial);
                self.stale.insert(old);
                self.stale.insert(next.clone());
            }
            self.changed_groups.insert(next);
        }
    }

    /// The original declaration supplies the word group. The document can
    /// add whole-window and publisher candidates, never a declaration,
    /// forecast outcome or certified authority.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn listed_with_documents(
        &mut self,
        claim: ClaimId,
        pool: &Arc<str>,
        construction: &Arc<String>,
        text: &str,
        numerals: &[(Q, std::ops::Range<usize>)],
        listing: &Listing,
        documents: &[Arc<super::native::DocumentProposals>],
    ) -> usize {
        let mut instants: Vec<(String, UtcInstant, i64)> = Vec::new();
        let mut conflicting: BTreeSet<String> = BTreeSet::new();
        for p in &listing.params {
            let ParamValue::Instant { value } = &p.value else {
                continue;
            };
            let Ok(name) = String::from_utf8(p.quantity.id().code().to_vec()) else {
                continue;
            };
            let Some(ms) = instant_ms(value) else {
                continue;
            };
            match instants.iter().find(|(n, _, _)| *n == name) {
                Some((_, _, held)) => {
                    if *held != ms {
                        conflicting.insert(name);
                    }
                }
                None => instants.push((name, value.clone(), ms)),
            }
        }
        instants.retain(|(name, _, _)| !conflicting.iter().any(|c| c == name));
        // A listing that names no tracked series is read with the others of its construction:
        // System One's reading of the family, its declared terms and the coordinates it writes,
        // the same at every instant the family lists.
        let word_group = String::from("\u{0}construction");
        let tokens: Box<[Arc<str>]> = names(text)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|word| match self.mentions.get_key_value(word) {
                Some((shared, _)) => Arc::clone(shared),
                None => Arc::from(word),
            })
            .collect();
        let mut doc_ids: Vec<[u8; 32]> = documents.iter().map(|d| d.digest).collect();
        doc_ids.sort_unstable();
        doc_ids.dedup();
        for doc in documents {
            self.register_document(doc);
        }
        // Each series a token writes, as its identifier or as that identifier's spelling. One
        // names the listing's series; several are its candidates, which its recorded values
        // choose among.
        let mut attribution = Attribution::NoMatch;
        if !self.ids.is_empty() {
            for &doc_id in &doc_ids {
                self.ensure_doc_matches(doc_id);
            }
            let mut written: BTreeSet<(&str, &[u8])> = BTreeSet::new();
            for token in &tokens {
                let exact = self.ids.get_key_value(token.as_ref()).map(|(id, _)| id.as_str());
                let spelled_tok = spelling(token);
                let by_spelling = self.spelled.get(&spelled_tok).into_iter().flatten().map(String::as_str);
                for id in exact.into_iter().chain(by_spelling) {
                    for publisher in self.ids.get(id).into_iter().flatten() {
                        written.insert((id, publisher.as_slice()));
                    }
                }
            }
            for &doc_id in &doc_ids {
                if let Some((_, matches)) = self.doc_matches.get(&doc_id) {
                    for (id, publisher) in matches {
                        written.insert((id.as_str(), publisher.as_slice()));
                    }
                }
            }
            for (id, publisher) in written {
                attribution.add(construction, id, publisher);
            }
        }
        let mut wholes: BTreeSet<_> = numerals.iter().filter_map(|(q, _)| whole(q)).collect();
        let declared = wholes.len();
        wholes.extend(documents.iter().flat_map(|d| &d.candidates.wholes).copied());
        let point_observation = documents.iter().any(|d| d.candidates.point_observation);
        if point_observation {
            wholes.insert(1);
        }
        let additional = wholes.len() - declared;
        let stated = Stated {
            pool: Arc::clone(pool),
            construction: Arc::clone(construction),
            instants,
            wholes,
            percentages: numerals.iter()
                .filter(|(_, span)| text.get(span.end..).is_some_and(|tail| tail.trim_start().as_bytes().first() == Some(&b'%')))
                .filter_map(|(q, _)| whole(q))
                .chain(documents.iter().flat_map(|d| &d.candidates.percentages).copied())
                .collect(),
            tokens,
            doc_ids: doc_ids.clone(),
            documents: {
                let mut digests: Vec<[u8; 32]> = Vec::new();
                for doc in documents {
                    for id in doc
                        .spans
                        .iter()
                        .map(|s| s.document)
                        .chain(doc.classifications.iter().map(|c| c.document))
                    {
                        if !digests.contains(&id) {
                            digests.push(id);
                        }
                    }
                }
                digests.sort_unstable();
                digests.iter().map(hex_digest).collect()
            },
            word_group: GroupKey(Arc::clone(construction), Arc::from(word_group)),
            attribution,
            point_observation,
        };
        // A listing read into another group takes its trial with it: out of the one it was
        // counted in here, and in again when its determination is next folded.
        let key = stated.group_key().clone();
        let mut before_docs: Vec<[u8; 32]> = Vec::new();
        if let Some(previous) = self.listings.get(&claim) {
            let old = previous.group_key().clone();
            before_docs.clone_from(&previous.doc_ids);
            if previous.pool != *pool {
                if let Some(members) = self.by_pool.get_mut(&previous.pool) {
                    members.remove(&claim);
                }
            }
            if old != key {
                self.leave(&old, claim);
            }
        }
        if before_docs != doc_ids {
            for doc_id in &before_docs {
                if !doc_ids.contains(doc_id) {
                    if let Some(claims) = self.doc_claims.get_mut(doc_id) {
                        claims.remove(&claim);
                    }
                }
            }
            for &doc_id in &doc_ids {
                if !before_docs.contains(&doc_id) {
                    self.doc_claims.entry(doc_id).or_default().insert(claim);
                }
            }
        }
        self.by_pool.entry(Arc::clone(pool)).or_default().insert(claim);
        self.members.entry(key.clone()).or_default().insert(claim);
        let moved = self.trialed.get(&claim).is_some_and(|k| k != &key);
        let before: &[Arc<str>] = match self.listings.get(&claim) {
            Some(previous) => &previous.tokens,
            None => &[],
        };
        revise_mentions(&mut self.mentions, &mut self.mention_work, claim, before, &stated.tokens);
        self.listings.insert(claim, stated);
        if moved {
            self.retract(claim);
        }
        additional
    }

    pub(super) fn withdrawn(&mut self, claim: ClaimId) {
        if let Some(previous) = self.listings.remove(&claim) {
            revise_mentions(&mut self.mentions, &mut self.mention_work, claim, &previous.tokens, &[]);
            for doc_id in &previous.doc_ids {
                if let Some(claims) = self.doc_claims.get_mut(doc_id) {
                    claims.remove(&claim);
                }
            }
            if let Some(members) = self.by_pool.get_mut(&previous.pool) {
                members.remove(&claim);
            }
            self.leave(previous.group_key(), claim);
        }
        self.retract(claim);
    }

    /// Purge an ended/settled listing from per-listing maps (`listings`, `mentions`, `doc_claims`,
    /// `by_pool`, `members`, `forecasts`, `trialed`, and `Group.tried`) AFTER its determination
    /// has already been absorbed into `Group.{reads, identified, windows, determinations, ...}`
    /// without calling [`Self::retract`]. Retains at most `MAX_RETAINED_ENDED_GROUP_TRIALS`
    /// ended exemplars only for groups that are not yet uniquely identified or refuted.
    pub(super) fn purge_ended(&mut self, claim: ClaimId) {
        // classified(measured_machine): retain at most 8 ended exemplars per unidentified fixing group
        const MAX_RETAINED_ENDED_GROUP_TRIALS: usize = 8;
        let retain_for_unidentified = self.trialed.get(&claim).is_some_and(|key| {
            self.groups.get(key).is_some_and(|group| {
                !group.identified
                    && group.windows.as_ref().is_none_or(|w| !w.all_refuted())
                    && group.tried.len() <= MAX_RETAINED_ENDED_GROUP_TRIALS
            })
        });
        if retain_for_unidentified {
            self.forecasts.remove(&claim);
            return;
        }
        if let Some(key) = self.trialed.remove(&claim) {
            if let Some(group) = self.groups.get_mut(&key) {
                group.tried.remove(&claim);
            }
        }
        if let Some(previous) = self.listings.remove(&claim) {
            revise_mentions(&mut self.mentions, &mut self.mention_work, claim, &previous.tokens, &[]);
            for doc_id in &previous.doc_ids {
                if let Some(claims) = self.doc_claims.get_mut(doc_id) {
                    claims.remove(&claim);
                    if claims.is_empty() {
                        self.doc_claims.remove(doc_id);
                    }
                }
            }
            if let Some(members) = self.by_pool.get_mut(&previous.pool) {
                members.remove(&claim);
                if members.is_empty() {
                    self.by_pool.remove(&previous.pool);
                }
            }
            self.leave(previous.group_key(), claim);
        }
        self.forecasts.remove(&claim);
    }

    pub(super) fn listing_count(&self) -> usize {
        self.listings.len()
    }

    fn leave(&mut self, key: &GroupKey, claim: ClaimId) {
        if let Some(set) = self.members.get_mut(key) {
            set.remove(&claim);
            if set.is_empty() {
                self.members.remove(key);
            }
        }
    }

    #[cfg(test)]
    fn mean(&self, series: &Series, end_ms: i64, shape: &Shape) -> Option<Q> {
        Self::mean_on_path(self.paths.get(series)?, end_ms, shape)
    }

    /// The exact mean of a path over a window, where the path holds every second of it.
    fn mean_on_path(path: &Path, end_ms: i64, shape: &Shape) -> Option<Q> {
        let (first, last, count) = window(end_ms, shape.seconds, shape.closure)?;
        let Ok(held) = u64::try_from(path.len()) else {
            return None;
        };
        if count > held {
            return None;
        }
        // Every value held is at a whole second, so the window is whole where as many values
        // lie in it as it has seconds: where one run of held seconds holds it.
        if !path.covers(first, last) {
            return None;
        }
        if shape.trim > 0 {
            let mut values: Vec<_> = path.range(first..=last).map(|(_, value)| value).collect();
            if u64::try_from(values.len()) != Ok(count) {
                return None;
            }
            values.sort_unstable_by(|a, b| match a.compare(b) {
                exact::num::Cmp::Less => std::cmp::Ordering::Less,
                exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
                exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
            });
            let Ok(trim) = usize::try_from(shape.trim) else { return None };
            let kept = values.get(trim..values.len().checked_sub(trim)?)?;
            let sum = kept.iter().fold(Q::zero(), |sum, v| sum.add(v));
            let divisor = PosMag::from_u64(count.checked_sub(shape.trim.checked_mul(2)?)?)?;
            return Some(sum.over(Sign::Pos, &PosQ::whole(divisor)));
        }
        let mut sum = Q::zero();
        let mut found = 0u64;
        for (_, value) in path.range(first..=last) {
            sum = sum.add(value);
            found += 1;
        }
        if found != count {
            return None;
        }
        Some(sum.over(Sign::Pos, &PosQ::whole(PosMag::from_u64(count)?)))
    }

    /// Rounding to a fixed grid is monotone, so the extreme can be taken
    /// before testing the reported precision. Every evaluation must be held.
    fn statistic(&self, series: &Series, span: Span, shape: &Shape) -> Option<Q> {
        let path = self.paths.get(series)?;
        let mut all_memo = self.statistics.borrow_mut();
        let memo = all_memo.entry(series.clone()).or_default();
        Self::statistic_on_path(path, memo, span, shape)
    }

    fn statistic_on_path(
        path: &Path,
        memo: &mut BTreeMap<Statistic, Q>,
        span: Span,
        shape: &Shape,
    ) -> Option<Q> {
        let terms = (
            span,
            shape.seconds,
            shape.closure,
            shape.trim,
            shape.running.as_ref().map(|r| r.maximum),
        );
        if let Some(taken) = memo.get(&terms) {
            return Some(taken.clone());
        }
        let taken = Self::whole_statistic_on_path(path, span, shape)?;
        memo.insert(terms, taken.clone());
        Some(taken)
    }

    /// The statistic of `shape` over `span`, where every window it takes is whole.
    fn whole_statistic_on_path(path: &Path, span: Span, shape: &Shape) -> Option<Q> {
        let Some(running) = &shape.running else {
            return Self::mean_on_path(path, span.1, shape);
        };
        let (first, last) = shape.bounds(span)?;
        let required = last.checked_sub(first)? / MS_PER_S;
        let Ok(required) = usize::try_from(required.checked_add(1)?) else { return None };
        if required > path.len() {
            return None;
        }
        // From a whole second each evaluation's window is the last one moved a second on, so the
        // windows overlap or meet, and every one of them is whole exactly where their union is.
        if span.0.rem_euclid(MS_PER_S) == 0 && !path.covers(first, last) {
            return None;
        }
        if shape.trim > 0 {
            return Self::extreme_of_means_on_path(path, span, shape, running.maximum);
        }
        // Each evaluation's window is the last one moved a second on: one value leaves it and one
        // enters. Every value held is at a whole second, so the moved window is whole exactly
        // where the value entering is held, and its sum is the last sum with the one value out
        // and the other in. Every mean divides its sum by the same count, so the extreme mean is
        // the extreme sum over that count: the mean `Self::mean_on_path` states for that window.
        let Ok(held) = u64::try_from(path.len()) else {
            return None;
        };
        let mut at = span.0;
        let (mut first, mut last, count) = window(at, shape.seconds, shape.closure)?;
        if count > held {
            return None;
        }
        let mut sum = whole_sum(path, first, last, count)?;
        let mut extreme = sum.clone();
        while at < span.1 {
            at = at.checked_add(MS_PER_S)?;
            let (next_first, next_last, next_count) = window(at, shape.seconds, shape.closure)?;
            // Windows that do not move a whole second at once: each mean, taken whole.
            if next_count != count
                || Some(next_first) != first.checked_add(MS_PER_S)
                || Some(next_last) != last.checked_add(MS_PER_S)
            {
                return Self::extreme_of_means_on_path(path, span, shape, running.maximum);
            }
            let entering = path.get(&next_last)?;
            let leaving = path.get(&first)?;
            sum = sum.add(entering).sub(leaving);
            (first, last) = (next_first, next_last);
            extreme = if running.maximum { extreme.max(&sum) } else { extreme.min(&sum) };
        }
        Some(extreme.over(Sign::Pos, &PosQ::whole(PosMag::from_u64(count)?)))
    }

    /// The extreme of the means of every evaluation's window over `span`, each taken whole.
    fn extreme_of_means_on_path(path: &Path, span: Span, shape: &Shape, maximum: bool) -> Option<Q> {
        let mut at = span.0;
        let mut value = Self::mean_on_path(path, at, shape)?;
        while at < span.1 {
            at = at.checked_add(MS_PER_S)?;
            let next = Self::mean_on_path(path, at, shape)?;
            value = if maximum { value.max(&next) } else { value.min(&next) };
        }
        Some(value)
    }

    /// The one term of its issuer's groups that the listing's own declaration binds, with the
    /// series it names. Tick-zero terms never borrow a determinate tie rule from another family.
    fn among_its_issuers(&self, stated: &Stated) -> Option<(Series, PoolTerm)> {
        let series = stated.series()?.clone();
        let mut bound = self
            .pool_terms
            .get(&stated.pool)
            .into_iter()
            .flatten()
            .filter(|((shape, _), n)| {
                **n > 0
                    && shape.span(stated).is_some()
                    && stated.wholes.contains(&shape.seconds)
                    && stated.trims(shape.seconds).any(|n| n == shape.trim)
            })
            .map(|(term, _)| term.clone());
        let first = bound.next()?;
        if bound.next().is_some() {
            return None;
        }
        Some((series, first))
    }

    /// A listing's determination stated a number, written with `decimals` places: a trial of
    /// every window of its group, counted once for the group the listing is in.
    /// Says whether the one term its group reads changed, so its listings are stated again.
    pub(super) fn determined(&mut self, claim: ClaimId, value: &Q, decimals: u32) -> bool {
        let Some(stated) = self.listings.get(&claim) else {
            return false;
        };
        let key = stated.group_key().to_owned();
        // Counted already in this group with this value: nothing new. Counted elsewhere, or with
        // a value since revised: taken out and tried again.
        let counted = self.trialed.get(&claim).map(|k| {
            *k == key
                && self
                    .groups
                    .get(k)
                    .and_then(|g| g.tried.get(&claim))
                    .is_some_and(|(v, d)| v == value && *d == decimals)
        });
        match counted {
            Some(true) => return false,
            Some(false) => self.retract(claim),
            None => {}
        }
        let Some(stated) = self.listings.get(&claim) else {
            return false;
        };
        if !self.forecasts.contains_key(&claim) {
            let prediction = if self.groups.get(&key).is_some_and(|g| g.reads.is_some()) {
                None
            } else {
                self.among_its_issuers(stated).and_then(|(series, (shape, places))| {
                    let mean = self.statistic(&series, shape.span(stated)?, &shape)?;
                    Some(Forecast { pool: Arc::clone(&stated.pool), mean, places, disagreement: None })
                })
            };
            self.forecasts.insert(claim, prediction);
        }
        if let Some(Some(prediction)) = self.forecasts.get_mut(&claim) {
            if prediction.pool == stated.pool {
                let missed = !rounds_to(&prediction.mean, value, prediction.places);
                prediction.disagreement = Some(missed);
                self.changed_pools.insert(Arc::clone(&stated.pool));
                let entry = self.tick_zero.entry(Arc::clone(&stated.pool)).or_default();
                entry.0 += 1;
                entry.1 += u64::from(missed);
            }
        }
        // A new declaration can supply a different end instant. Queue only the newly tracked
        // series missing from this unrestricted group instead of discarding all prior series.
        if self.unrestricted.contains(&key) && !self.stale.contains(&key) {
            let missing_series: Vec<Series> = match self
                .groups
                .get(&key)
                .and_then(|group| group.windows.as_ref())
                .filter(|windows| windows.series.len() != self.paths.len())
            {
                Some(windows) => self
                    .paths
                    .keys()
                    .filter(|s| !windows.series_index.contains_key(*s))
                    .cloned()
                    .collect(),
                None => Vec::new(),
            };
            if !missing_series.is_empty() {
                self.retry_series.entry(key.clone()).or_default().extend(missing_series);
            }
        }
        let new_decimal = self
            .groups
            .get(&key)
            .is_some_and(|g| !g.releases.is_empty() && !g.decimals.contains(&decimals));
        let before = self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
        if new_decimal {
            if let Some(group) = self.groups.get_mut(&key) {
                group.tried.insert(claim, (value.clone(), decimals));
            }
            self.trialed.insert(claim, key.clone());
            self.stale.insert(key.clone());
            self.search_again(&key);
            return before != self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
        }
        let evaluated = self.trial(&key, claim, value, decimals);
        if let Some(group) = self.groups.get_mut(&key) {
            group.tried.insert(claim, (value.clone(), decimals));
        }
        self.trialed.insert(claim, key.clone());
        if !evaluated {
            return false;
        }
        self.refresh(&key);
        before != self.groups.get(&key).map(|g| (g.reads.clone(), g.identified))
    }

    /// The fixing a listing's own group reads, as a name equal exactly where two listings'
    /// fixings are (series, window, rounding and the instant the window ends at), with the
    /// trials the group's term was held to. None for a listing read only among its issuer's.
    pub(super) fn own_fixing(&self, claim: ClaimId) -> Option<(String, u64)> {
        let stated = self.listings.get(&claim)?;
        let group = self.groups.get(stated.group_key())?;
        let (series, (shape, places)) = group.reads.as_ref()?;
        let span = shape.span(stated)?;
        let publisher = String::from_utf8_lossy(&series.publisher).into_owned();
        Some((
            format!(
                "{publisher} {} | {} s {:?} | trim {} | {places:?} | {:?} at {span:?}",
                series.id, shape.seconds, shape.closure, shape.trim, shape.running
            ),
            group.trials(series, shape),
        ))
    }

    /// Take a listing's trial out of the group it was counted in: the group's windows are
    /// searched again from its other listings' trials, and a group left with none is gone.
    pub(super) fn retract(&mut self, claim: ClaimId) {
        if let Some(Some(prediction)) = self.forecasts.get_mut(&claim) {
            if let Some(missed) = prediction.disagreement.take() {
                self.changed_pools.insert(Arc::clone(&prediction.pool));
                if let Some(score) = self.tick_zero.get_mut(&prediction.pool) {
                    score.0 -= 1;
                    score.1 -= u64::from(missed);
                    if score.0 == 0 {
                        self.tick_zero.remove(&prediction.pool);
                    }
                }
            }
        }
        let Some(key) = self.trialed.remove(&claim) else {
            return;
        };
        if let Some(group) = self.groups.get_mut(&key) {
            group.tried.remove(&claim);
            self.changed_groups.insert(key.clone());
            self.stale.insert(key);
        }
    }

    /// Search a stale group's windows again from the trials it still counts; a group with none
    /// left is gone. Pre-seeds all decimal precisions held in `tried` so mixed-precision rebuilds
    /// are order-independent, and deduplicates strikes via `group.releases`.
    fn search_again(&mut self, key: &GroupKey) {
        if !self.stale.remove(key) {
            return;
        }
        self.retry_series.remove(key);
        let Some(group) = self.groups.get_mut(key) else {
            return;
        };
        for at in std::mem::take(&mut group.endpoints) {
            if let Some(keys) = self.by_endpoint.get_mut(&at) {
                keys.remove(key);
                if keys.is_empty() {
                    self.by_endpoint.remove(&at);
                }
            }
        }
        let rest = std::mem::take(&mut group.tried);
        group.windows = None;
        group.releases.clear();
        group.decimals.clear();
        for (_, decimals) in rest.values() {
            group.decimals.insert(*decimals);
        }
        group.determinations = 0;
        group.unheld = 0;
        for (&other, (value, decimals)) in &rest {
            self.trial(key, other, value, *decimals);
        }
        let empty = rest.is_empty();
        if let Some(group) = self.groups.get_mut(key) {
            group.tried = rest;
        }
        self.refresh(key);
        if empty {
            self.unrestricted.remove(key);
            self.groups.remove(key);
        }
    }

    /// Incrementally evaluate only the pending series (`S_new` arrivals or waited-second updates)
    /// for group `key` across its deduplicated distinct releases, hoisting one `Path` and one
    /// statistics-memo lookup per series and leaving every unaffected series' trials intact.
    fn apply_retry_series(&mut self, key: &GroupKey) {
        let Some(pending) = self.retry_series.remove(key) else {
            return;
        };
        if self.stale.contains(key) {
            return;
        }
        let unrestricted = self.unrestricted.contains(key);
        let Some(group) = self.groups.get_mut(key) else {
            return;
        };
        let Some(mut windows) = group.windows.take() else {
            return;
        };
        let mut releases = std::mem::take(&mut group.releases);
        let places: Vec<Option<u32>> = std::iter::once(None)
            .chain(group.decimals.iter().copied().map(Some))
            .collect();
        let mut changed = false;
        let mut freed_unheld = 0u64;
        let mut missing: Vec<(Series, i64)> = Vec::new();
        let mut all_memo = self.statistics.borrow_mut();

        for series in pending {
            let Some(path) = self.paths.get(&series) else {
                continue;
            };
            let idx = match windows.series_index.get(&series) {
                Some(&i) => i,
                None if unrestricted => windows.append_series(series.clone()),
                None => continue,
            };
            let memo = all_memo.entry(series.clone()).or_default();
            let mut missing_for_series: BTreeSet<i64> = BTreeSet::new();
            for (rkey, (count, held_any)) in &mut releases {
                let mut rel_held = false;
                let mut absent_endpoints: BTreeSet<i64> = BTreeSet::new();
                for (shape, trials) in &mut windows.shapes {
                    if trials.refuted.contains(&idx) {
                        continue;
                    }
                    let Some(span) = shape.span_from_instants(&rkey.instants) else {
                        continue;
                    };
                    let Some((first, last)) = shape.bounds(span) else {
                        continue;
                    };
                    if absent_endpoints.contains(&last) {
                        continue;
                    }
                    if !path.contains_key(&last) {
                        absent_endpoints.insert(last);
                        missing_for_series.insert(last);
                        continue;
                    }
                    if let Some((_, previous)) = trials.held.get(&idx).and_then(|h| h.windows.get(&span)) {
                        rel_held = true;
                        if previous != &rkey.value.0 {
                            trials.held.remove(&idx);
                            trials.refuted.insert(idx);
                            changed = true;
                        }
                        continue;
                    }
                    let Some(mean) = Self::statistic_on_path(path, memo, span, shape) else {
                        missing_for_series.insert(path.latest_missing(first, last));
                        continue;
                    };
                    rel_held = true;
                    changed = true;
                    let evidence = trials.held.entry(idx).or_default();
                    evidence.windows.insert(span, (mean, rkey.value.0.clone()));
                    if !places.iter().any(|p| evidence.windows.values().all(|(m, s)| rounds_to(m, s, *p))) {
                        trials.held.remove(&idx);
                        trials.refuted.insert(idx);
                    }
                }
                if rel_held && !*held_any {
                    *held_any = true;
                    freed_unheld += *count;
                }
            }
            for at in missing_for_series {
                missing.push((series.clone(), at));
            }
        }
        drop(all_memo);

        if !unrestricted {
            let n_series = windows.series.len();
            windows.shapes.retain(|_, trials| trials.refuted.len() < n_series);
        }
        for (series, at) in missing {
            self.waiting
                .entry(series)
                .or_default()
                .entry(at)
                .or_default()
                .insert(key.to_owned());
        }
        if let Some(group) = self.groups.get_mut(key) {
            group.windows = Some(windows);
            group.releases = releases;
            group.unheld -= freed_unheld;
        }
        if changed || freed_unheld > 0 {
            self.changed_groups.insert(key.to_owned());
        }
    }

    /// Search every stale or incrementally updated group: the listings of each whose term changed,
    /// to state again.
    pub(super) fn settle(&mut self) -> Vec<ClaimId> {
        let mut out = Vec::new();
        while let Some(key) = self.stale.first().cloned() {
            let before = self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
            self.search_again(&key);
            let after = self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
            if before != after {
                out.extend(self.members.get(&key).into_iter().flatten().copied());
            }
        }
        while let Some(key) = self.retry_series.keys().next().cloned() {
            let before = self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
            self.apply_retry_series(&key);
            self.refresh(&key);
            let after = self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
            if before != after {
                out.extend(self.members.get(&key).into_iter().flatten().copied());
            }
        }
        // Groups left with several windows, read again by their issuer's identified windows:
        // once each per settling, and a change they make waits for the next.
        for key in std::mem::take(&mut self.revisit) {
            let before = self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
            self.refresh(&key);
            let after = self.groups.get(&key).map(|g| (g.reads.clone(), g.identified));
            if before != after {
                out.extend(self.members.get(&key).into_iter().flatten().copied());
            }
        }
        for key in std::mem::take(&mut self.changed_groups) {
            out.extend(self.members.get(&key).into_iter().flatten().copied());
        }
        for pool in std::mem::take(&mut self.changed_pools) {
            for &claim in self.by_pool.get(&pool).into_iter().flatten() {
                if self.own_fixing(claim).is_none() {
                    out.push(claim);
                }
            }
        }
        out
    }

    /// Hold every window of group `key` to one listing's stated value. The group's windows are
    /// stated at its first trial: each series its listing names (every tracked series where it
    /// names none), ended at each instant it declares, as long as each whole number its text
    /// writes, at either closure.
    fn trial(&mut self, key: &GroupKey, claim: ClaimId, value: &Q, decimals: u32) -> bool {
        if self.stale.contains(key) {
            self.search_again(key);
        } else if self.retry_series.contains_key(key) {
            self.apply_retry_series(key);
            self.refresh(key);
        }
        let Some(stated) = self.listings.get(&claim) else {
            return false;
        };
        if stated.series().is_none() {
            let group = self.groups.entry(key.to_owned()).or_default();
            // A trailing window ends on or just before its named instant.
            // A running statistic first aligns its own last evaluation to
            // a whole second. Either closure can remove the boundary tick.
            for &(_, _, ms) in &stated.instants {
                let Some(end) = ms.div_euclid(MS_PER_S).checked_mul(MS_PER_S) else { continue };
                for offset in [0, MS_PER_S, 2 * MS_PER_S] {
                    if let Some(last) = end.checked_sub(offset) {
                        if group.endpoints.insert(last) {
                            self.by_endpoint.entry(last).or_default().insert(key.to_owned());
                        }
                    }
                }
            }
        }
        let rkey = ReleaseKey::of(stated, value, decimals);
        if let Some(group) = self.groups.get_mut(key) {
            if let Some((count, held_any)) = group.releases.get_mut(&rkey) {
                *count += 1;
                group.determinations += 1;
                if !*held_any {
                    group.unheld += 1;
                }
                return false;
            }
        }
        let group = self.groups.entry(key.to_owned()).or_default();
        let mut windows = match group.windows.take() {
            Some(windows) => windows,
            None => {
                let series = match stated.series() {
                    Some(series) => {
                        self.unrestricted.remove(key);
                        vec![series.clone()]
                    }
                    None => {
                        self.unrestricted.insert(key.to_owned());
                        self.paths.keys().cloned().collect()
                    }
                };
                let group_point_observation = stated.point_observation
                    || self
                        .members
                        .get(key)
                        .into_iter()
                        .flatten()
                        .any(|member| self.listings.get(member).is_some_and(|other| other.point_observation));
                Windows::new(series, stated, group_point_observation)
            }
        };
        let unrestricted = self.unrestricted.contains(key);
        group.pool.clone_from(&stated.pool);
        group.determinations += 1;
        group.decimals.insert(decimals);
        let places: Vec<Option<u32>> = std::iter::once(None)
            .chain(group.decimals.iter().copied().map(Some))
            .collect();

        // Filter shapes once by this listing's instants and precompute `(span, bounds)` once per
        // shape rather than repeating span/bound lookup across every series.
        let mut shape_spans: Vec<(Span, Option<(i64, i64)>)> = Vec::with_capacity(windows.shapes.len());
        windows.shapes.retain(|shape, _| match shape.span_from_instants(&rkey.instants) {
            Some(span) => {
                shape_spans.push((span, shape.bounds(span)));
                true
            }
            None => false,
        });

        let mut held_any = false;
        let mut changed = false;
        let mut missing: Vec<(usize, i64)> = Vec::new();
        let n_series = windows.series.len();
        let mut all_memo = self.statistics.borrow_mut();

        // Outer loop over series hoists one `Path` lookup and one statistics-memo lookup per
        // series across all shapes, avoiding repeated `Series` comparisons inside the inner loop.
        for i in 0..n_series {
            let series_ref = &windows.series[i];
            let Some(path) = self.paths.get(series_ref) else {
                continue;
            };
            let memo = all_memo.entry(series_ref.clone()).or_default();
            let mut absent_endpoints: BTreeSet<i64> = BTreeSet::new();
            let mut missing_for_series: BTreeSet<i64> = BTreeSet::new();
            for ((shape, trials), &(span, bounds)) in windows.shapes.iter_mut().zip(&shape_spans) {
                if trials.refuted.contains(&i) {
                    continue;
                }
                let Some((first, last)) = bounds else {
                    continue;
                };
                if absent_endpoints.contains(&last) {
                    continue;
                }
                if !path.contains_key(&last) {
                    absent_endpoints.insert(last);
                    missing_for_series.insert(last);
                    continue;
                }
                if let Some((_, previous)) = trials.held.get(&i).and_then(|h| h.windows.get(&span)) {
                    held_any = true;
                    if previous != value {
                        trials.held.remove(&i);
                        trials.refuted.insert(i);
                    }
                    continue;
                }
                let Some(mean) = Self::statistic_on_path(path, memo, span, shape) else {
                    missing_for_series.insert(path.latest_missing(first, last));
                    continue;
                };
                held_any = true;
                changed = true;
                let evidence = trials.held.entry(i).or_default();
                evidence.windows.insert(span, (mean, value.clone()));
                if !places.iter().any(|p| evidence.windows.values().all(|(m, s)| rounds_to(m, s, *p))) {
                    trials.held.remove(&i);
                    trials.refuted.insert(i);
                }
            }
            for at in missing_for_series {
                missing.push((i, at));
            }
        }
        drop(all_memo);

        if !unrestricted {
            windows.shapes.retain(|_, trials| trials.refuted.len() < n_series);
        }
        for (i, at) in missing {
            self.waiting
                .entry(windows.series[i].clone())
                .or_default()
                .entry(at)
                .or_default()
                .insert(key.to_owned());
        }
        if changed {
            self.changed_groups.insert(key.to_owned());
        }
        let group = self.groups.get_mut(key).expect("trial group");
        if !held_any {
            group.unheld += 1;
        }
        group.releases.insert(rkey, (1, held_any));
        group.windows = Some(windows);
        true
    }

    /// The one term a group reads, and its issuer's terms kept with it. Its trials can leave
    /// several windows (two closures whose means round alike at every recorded value): it then
    /// reads the one whose window its issuer's identified groups read, where exactly one is, since
    /// an issuer that writes one sentence form computes it one way. Only groups whose own trials
    /// identified their window count, so groups left with several never vouch for each other.
    fn refresh(&mut self, key: &GroupKey) {
        let Some(group) = self.groups.get(key) else {
            return;
        };
        let pool = group.pool.clone();
        let mut survivors = group.survivors();
        if survivors.len() > 1 {
            self.ambiguous.entry(pool.clone()).or_default().insert(key.to_owned());
        } else if let Some(others) = self.ambiguous.get_mut(&pool) {
            others.remove(key);
        }
        let (now, identified) = if survivors.len() == 1 {
            (survivors.pop(), true)
        } else if survivors.len() > 1 {
            let read = self.identified.get(&pool);
            let mut picked: Vec<(Series, Term)> = survivors
                .into_iter()
                .filter(|(_, (shape, _))| read.is_some_and(|r| r.get(shape).is_some_and(|n| *n > 0)))
                .collect();
            let one = if picked.len() == 1 { picked.pop() } else { None };
            (one, false)
        } else {
            (None, false)
        };
        let Some(group) = self.groups.get_mut(key) else {
            return;
        };
        if group.reads == now && group.identified == identified {
            return;
        }
        self.changed_pools.insert(pool.clone());
        let terms = self.pool_terms.entry(pool.clone()).or_default();
        if let Some((_, (shape, rounding))) = &group.reads {
            if let Some(n) = terms.get_mut(&(shape.clone(), rounding.map(|r| r.places))) {
                *n -= 1;
            }
        }
        if let Some((_, (shape, rounding))) = &now {
            *terms.entry((shape.clone(), rounding.map(|r| r.places))).or_default() += 1;
        }
        let shapes = self.identified.entry(pool.clone()).or_default();
        let mut moved = false;
        if group.identified {
            if let Some((_, (shape, _))) = &group.reads {
                if let Some(n) = shapes.get_mut(shape) {
                    *n -= 1;
                    moved = true;
                }
            }
        }
        if identified {
            if let Some((_, (shape, _))) = &now {
                *shapes.entry(shape.clone()).or_default() += 1;
                moved = true;
            }
        }
        group.reads = now;
        group.identified = identified;
        if moved {
            // The issuer's identified windows changed: every group of it left with several is
            // read again when the fold next settles.
            self.revisit.extend(self.ambiguous.get(&pool).into_iter().flatten().cloned());
        }
    }

    /// A listing's fixing: its group's term at its own instant, or at tick zero the one term of
    /// its issuer's that its declaration binds.
    pub(super) fn term(&self, claim: ClaimId, reader_version: &str) -> Option<ReadFixing> {
        let stated = self.listings.get(&claim)?;
        let own = self.groups.get(stated.group_key()).and_then(|g| g.reads.clone().map(|r| (g, r)));
        let (series, (shape, rounding), basis) = match own {
            Some((group, (series, term))) => {
                // Only a group whose own trials uniquely identified its series, window, and
                // rounding earns `WallAuthority::Compiled` (certified Γ). A group that borrowed
                // its window from its issuer's other families stays credal (`WallAuthority::Inferred`).
                let basis = if group.identified {
                    stated.compiled(
                        reader_version,
                        "observation term reproducing the values recorded",
                        group.trials(&series, &term.0),
                    )
                } else {
                    WallAuthority::Inferred {
                        reader_version: reader_version.to_owned(),
                        kind: format!(
                            "observation term its issuer's groups read, among those reproducing the values recorded for {}",
                            stated.construction
                        ),
                        pairs: group.trials(&series, &term.0),
                        disagreements: 0,
                    }
                };
                (series, term, Some(basis))
            }
            None => {
                let (series, (shape, places)) = self.among_its_issuers(stated)?;
                let rounding = places.map(|places| FixingRounding {
                    places,
                    mode: NearestRule::TieOpen,
                });
                let basis = match self.tick_zero.get(&stated.pool) {
                    Some(&(pairs, disagreements)) if pairs > 0 => Some(WallAuthority::Inferred {
                        reader_version: reader_version.to_owned(),
                        kind: format!("tick-zero observation term among those of {}", stated.pool),
                        pairs,
                        disagreements,
                    }),
                    Some(_) | None => None,
                };
                (series, (shape, rounding), basis)
            }
        };
        let (_, end, _) = stated.instants.iter().find(|(n, _, _)| *n == shape.end)?;
        let end = &view::terms::observation_instant(end);
        let parameter = |name: &[u8]| (b"parameter".to_vec(), name.to_vec());
        let named = |code: &[u8]| ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"observation value", code)),
        };
        let mut operators = vec![Operator {
            op: (b"operator".to_vec(), b"trailing_mean".to_vec()),
            params: BTreeMap::from([
                (parameter(b"end"), ParamValue::Instant { value: end.clone() }),
                (
                    parameter(b"seconds"),
                    ParamValue::Scalar {
                        value: Q::from_u64(shape.seconds),
                    },
                ),
                (parameter(b"interval"), named(shape.closure.code())),
            ]),
        }];
        if shape.trim > 0 {
            let proportion = Q::from_u64(shape.trim)
                .over(Sign::Pos, &PosQ::whole(PosMag::from_u64(shape.seconds)?));
            for name in [b"trim_lower", b"trim_upper"] {
                operators[0].params.insert(parameter(name), ParamValue::Scalar { value: proportion.clone() });
            }
        }
        if let Some(rounding) = rounding {
            let mode: &[u8] = match rounding.mode {
                NearestRule::TieOpen => b"nearest",
                NearestRule::HalfUp => b"half_up",
                NearestRule::HalfEven => b"half_even",
            };
            operators.push(Operator {
                op: (b"operator".to_vec(), b"round".to_vec()),
                params: BTreeMap::from([
                    (
                        parameter(b"places"),
                        ParamValue::Scalar {
                            value: Q::from_u64(u64::from(rounding.places)),
                        },
                    ),
                    (parameter(b"mode"), named(mode)),
                ]),
            });
        }
        if let Some(running) = &shape.running {
            let (_, start, _) = stated.instants.iter().find(|(n, _, _)| *n == running.start)?;
            let start = &view::terms::observation_instant(start);
            let op = if running.maximum { b"running_max" } else { b"running_min" };
            operators.push(Operator {
                op: (b"operator".to_vec(), op.to_vec()),
                params: BTreeMap::from([
                    (parameter(b"start"), ParamValue::Instant { value: start.clone() }),
                    (parameter(b"end"), ParamValue::Instant { value: end.clone() }),
                    (parameter(b"interval"), named(running.interval.code())),
                ]),
            });
        }
        Some(ReadFixing {
            fixing: Fixing {
                series: PublishedSeries {
                    publisher: (PUBLISHER.to_vec(), series.publisher),
                    id: series.id,
                },
                operators,
            },
            basis,
        })
    }

    /// Every group whose own trials uniquely identified its fixing (`WallAuthority::Compiled`).
    pub fn identified_groups(&self) -> Vec<IdentifiedGroup> {
        let mut out = Vec::new();
        for (key, group) in &self.groups {
            if !group.identified {
                continue;
            }
            let Some((series, (shape, rounding))) = &group.reads else {
                continue;
            };
            out.push(IdentifiedGroup {
                group: format!("{}{}", key.0, key.1),
                series: series.clone(),
                shape: shape.clone(),
                rounding: *rounding,
                trials: group.trials(series, shape),
            });
        }
        out
    }

    /// The uniquely identified fixing of `claim`'s own group, when `group.identified == true`.
    pub(super) fn claim_identified(&self, claim: ClaimId) -> Option<IdentifiedGroup> {
        let stated = self.listings.get(&claim)?;
        let key = stated.group_key();
        let group = self.groups.get(key)?;
        if !group.identified {
            return None;
        }
        let (series, (shape, rounding)) = group.reads.as_ref()?;
        Some(IdentifiedGroup {
            group: format!("{}{}", key.0, key.1),
            series: series.clone(),
            shape: shape.clone(),
            rounding: *rounding,
            trials: group.trials(series, shape),
        })
    }

    /// Diagnostic breakdown of every observation group: `(group_key, status, determinations,
    /// unheld, surviving_terms)`.
    pub fn diagnose_groups(&self) -> Vec<(String, &'static str, u64, u64, Vec<String>)> {
        let mut out = Vec::new();
        for (key, group) in &self.groups {
            let survivors = group.survivors();
            let held = group
                .windows
                .as_ref()
                .is_some_and(|w| w.shapes.values().any(|t| !t.held.is_empty()));
            let status = if group.identified {
                "identified"
            } else if survivors.len() > 1 {
                "ambiguous"
            } else if held {
                "refuted_after_held"
            } else if group.determinations > group.unheld {
                "refuted"
            } else {
                "untested"
            };
            let surv_desc: Vec<String> = survivors
                .into_iter()
                .take(8)
                .map(|(s, (sh, r))| {
                    format!(
                        "{}:{} end={} {}s {:?} trim={} run={} round={:?}",
                        String::from_utf8_lossy(&s.publisher),
                        s.id,
                        sh.end,
                        sh.seconds,
                        sh.closure,
                        sh.trim,
                        sh.running.is_some(),
                        r
                    )
                })
                .collect();
            out.push((
                format!("{}{}", key.0, key.1),
                status,
                group.determinations,
                group.unheld,
                surv_desc,
            ));
        }
        out
    }

    pub fn census(&self) -> ObservedCensus {
        let mut c = ObservedCensus {
            series: self.paths.len(),
            values: self.paths.values().map(Path::len).sum(),
            groups: self.groups.len(),
            tick_zero_settled: self
                .tick_zero
                .iter()
                .map(|(pool, score)| (pool.as_ref().to_owned(), *score))
                .collect(),
            ..ObservedCensus::default()
        };
        for g in self.groups.values() {
            c.determinations += g.determinations;
            c.unheld_determinations += g.unheld;
            let held = g.windows.as_ref().is_some_and(|w| w.shapes.values().any(|t| !t.held.is_empty()));
            let survivors = g.survivors().len();
            if survivors == 1 {
                c.explained += 1;
            } else if survivors > 1 {
                c.ambiguous += 1;
                if g.reads.is_some() {
                    c.chosen_by_issuer += 1;
                }
            } else if held || g.unheld < g.determinations {
                c.refuted += 1;
            } else {
                c.untested += 1;
            }
        }
        c
    }
}

#[path = "root/observed.rs"]
mod root;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clipped_forecastx_operands_cannot_invent_a_window_or_publisher() {
        let layer = include_str!("../../tests/fixtures/forecastx_new_home_price.json");
        assert_eq!(&layer[427..431], "405,");
        assert_eq!(&layer[427..434], "405,000");
        let mut partial = Candidates::default();
        partial.add_layer(layer, [427..431, 431..434, 391..394].into_iter());
        assert!(partial.wholes.is_empty());
        assert!(partial.tokens.is_empty());
        let mut complete = Candidates::default();
        complete.add_layer(layer, [427..434, 391..418, 427..431].into_iter());
        assert_eq!(complete.wholes, BTreeSet::from([405000]));
        assert!(complete.tokens.contains("median"));
    }

    #[test]
    fn amended_and_withdrawn_recorded_mentions_equal_a_fresh_reverse_index() {
        let reply: serde_json::Value = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_kxhighny_markets_reply.json"
        )).unwrap();
        let markets = reply["markets"].as_array().unwrap();
        let claim = |n: u32| ClaimId::from_raw(n);
        let words = |n: usize, field: &str| markets[n][field].as_str().unwrap()
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .filter(|s| !s.is_empty()).map(Arc::<str>::from)
            .collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>();
        let a = words(0, "rules_primary");
        let b = words(1, "rules_primary");
        let revised = words(0, "title");
        let mut index = Mentions::new();
        let mut work = Work::default();
        let mut held = BTreeMap::<ClaimId, Vec<Arc<str>>>::new();
        for (key, after) in [
            (claim(0), &a), (claim(1), &b), (claim(0), &a),
            (claim(0), &revised), (claim(0), &Vec::new()), (claim(1), &Vec::new()),
        ] {
            let before = std::mem::replace(held.entry(key).or_default(), after.clone());
            let prior = work;
            revise_mentions(&mut index, &mut work, key, &before, after);
            let mut cold = Mentions::new();
            for (&name, tokens) in &held {
                for token in tokens {
                    cold.entry(token.clone()).or_default().insert(name);
                }
            }
            assert_eq!(index, cold);
            let same = before.iter().filter(|token| after.contains(token)).count();
            assert_eq!(work.reused - prior.reused, same);
            assert_eq!(work.invalidated - prior.invalidated, before.len() - same);
            assert_eq!(work.recomputed - prior.recomputed, after.len() - same);
        }
        assert!(work.reused > 0 && work.invalidated > 0);
        assert!(index.is_empty());
    }

    #[test]
    fn split_labels_compare_as_their_exact_bytes_at_every_boundary() {
        let rows: Vec<(String, i64, String)> = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_relayed_cf_benchmarks_values.json"
        )).unwrap();
        let mut keys = Vec::new();
        for (name, _, value) in rows.iter().take(8) {
            let word = format!("{name}\0words {value}");
            for (i, _) in word.char_indices() {
                keys.push((word.clone(), GroupKey(Arc::new(word[..i].into()), Arc::from(&word[i..]))));
            }
        }
        for (a, x) in &keys {
            for (b, y) in &keys {
                assert_eq!(x.cmp(y), a.cmp(b));
            }
        }
    }

    #[test]
    fn a_watch_names_every_tick_that_moves_the_search_and_passes_the_rest() {
        let rows: Vec<(String, i64, String)> = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_relayed_cf_benchmarks_values.json"
        )).expect("relayed prices");
        let close = 1_797_228_000_000_i64;
        let last = close - MS_PER_S;
        let publisher = b"cf benchmarks".to_vec();
        let mut observed = Observed::default();
        let mut moved = 0;
        let mut passed = 0;
        // Each tick taken as the fold takes it: the watch taken just before it says it matters
        // wherever it moves the search.
        let mut take = |observed: &mut Observed, id: &str, ms: i64, decimal: &str| {
            let key = (publisher.clone(), id.to_owned(), ms);
            let watched = observed.watch().matters(&key);
            let value = crate::quantity::quantity(decimal).expect("printed price");
            let series = Series { publisher: publisher.clone(), id: id.to_owned() };
            if observed.record(series, ms, &value) {
                assert!(watched, "a tick of {id} at {ms} moved the search unwatched");
                moved += 1;
            } else if !watched {
                passed += 1;
            }
        };
        let (brti, others): (Vec<_>, Vec<_>) = rows.into_iter().partition(|(id, _, _)| id == "BRTI");
        for (id, ms, decimal) in &others {
            take(&mut observed, id, *ms, decimal);
        }
        // A listing that names no series is tried against every series tracked so far.
        let value = crate::quantity::quantity("47432.19").expect("reported settlement");
        let claim = ClaimId::from_raw(0);
        let key = GroupKey(Arc::new("relayed indices".into()), Arc::from(""));
        observed.listings.insert(claim, Stated {
            pool: Arc::from("kalshi"), construction: key.0.clone(), word_group: key.clone(),
            instants: vec![("close".into(), view::terms::utc_from_wall_ns(
                u64::try_from(close).expect("a positive instant") * 1_000_000,
            ), close)],
            wholes: BTreeSet::from([60]), percentages: BTreeSet::new(),
            tokens: Box::default(), doc_ids: Vec::new(), documents: Vec::new(), attribution: Attribution::NoMatch, point_observation: false,
        });
        observed.determined(claim, &value, 2);
        observed.settle();
        // A series the search has not tracked arrives: its first tick, its ticks at the group's
        // end seconds, and the second its window waits on move the search; the rest pass.
        let held = brti.iter().find(|(_, ms, _)| *ms == last).expect("the last second").clone();
        for (id, ms, decimal) in brti.iter().filter(|(_, ms, _)| *ms != last) {
            take(&mut observed, id, *ms, decimal);
            observed.settle();
        }
        take(&mut observed, &held.0, held.1, &held.2);
        observed.settle();
        // Known series ticking again at seconds no window waits on and no lagging group ends at.
        for (id, ms, decimal) in &others {
            take(&mut observed, id, *ms + 3_600_000, decimal);
        }
        assert!(moved > 0, "no tick moved the search");
        assert!(passed > others.len() / 2, "{passed} ticks passed of {} known", others.len());
    }

    #[test]
    fn sparse_trials_match_every_relayed_series_and_reopen_on_a_missing_endpoint() {
        let rows: Vec<(String, i64, String)> = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_relayed_cf_benchmarks_values.json"
        )).expect("relayed prices");
        let close = 1_797_228_000_000_i64;
        let last = close - MS_PER_S;
        let mut observed = Observed::default();
        for (id, ms, decimal) in rows {
            let series = Series { publisher: b"cf benchmarks".to_vec(), id };
            observed.paths.entry(series).or_default().insert(
                ms, crate::quantity::quantity(&decimal).expect("printed price"),
            );
        }
        let brti = Series { publisher: b"cf benchmarks".to_vec(), id: "BRTI".into() };
        let value = crate::quantity::quantity("47432.19").expect("reported settlement");
        let claim = ClaimId::from_raw(0);
        let key = &GroupKey(Arc::new("relayed indices".into()), Arc::from(""));
        let stated = Stated {
            pool: Arc::from("kalshi"), construction: key.0.clone(), word_group: key.clone(),
            instants: vec![("close".into(), view::terms::utc_from_wall_ns(
                u64::try_from(close).unwrap() * 1_000_000,
            ), close)],
            wholes: BTreeSet::from([60]), percentages: BTreeSet::new(),
            tokens: Box::default(), doc_ids: Vec::new(), documents: Vec::new(),
            attribution: Attribution::NoMatch, point_observation: false,
        };
        observed.listings.insert(claim, stated);
        let mut path = observed.paths.remove(&brti).unwrap();
        let tick = path.remove(&last).unwrap();
        observed.determined(claim, &value, 2);
        assert!(observed.groups[key].survivors().is_empty());
        for (at, price) in path {
            observed.record(brti.clone(), at, &price);
            if at < close - 2 * MS_PER_S {
                assert!(observed.stale.is_empty() && observed.retry_series.is_empty());
            }
        }
        assert!(observed.stale.is_empty(), "new series arrival must use incremental retry_series, not full stale rebuild");
        assert!(observed.retry_series.get(key).is_some_and(|s| s.contains(&brti)));
        observed.settle();
        assert!(observed.waiting[&brti][&last].contains(key));
        observed.record(brti.clone(), last, &tick);
        assert!(observed.stale.is_empty(), "waited second arrival must use incremental retry_series, not full stale rebuild");
        assert!(observed.retry_series.get(key).is_some_and(|s| s.contains(&brti)));
        observed.settle();
        let exhaustive = |observed: &Observed, reported: &Q| {
            let mut expected = Vec::new();
            for series in observed.paths.keys() {
                for closure in [Closure::StartClosedEndOpen, Closure::StartOpenEndClosed] {
                    let shape = Shape { end: "close".into(), seconds: 60, closure, trim: 0, running: None };
                    let mean = observed.statistic(series, (close, close), &shape).unwrap();
                    for places in [None, Some(2)] {
                        if rounds_to(&mean, reported, places) {
                            let r = places.map(|p| FixingRounding {
                                places: p,
                                mode: tie_mode(p, std::iter::once((&mean, reported))),
                            });
                            expected.push((series.clone(), (shape.clone(), r)));
                        }
                    }
                }
            }
            expected
        };
        let expected = exhaustive(&observed, &value);
        assert_eq!(expected.len(), 1);
        assert_eq!(observed.groups[key].survivors(), expected);
        assert_eq!(observed.groups[key].trials(&brti, &expected[0].1.0), 1);
        // Two other recorded series round to zero at this precision.
        // A correction must restore those candidates and withdraw BRTI.
        observed.determined(claim, &Q::zero(), 2);
        let revised = exhaustive(&observed, &Q::zero());
        assert!(!revised.is_empty() && revised.iter().all(|(series, _)| series != &brti));
        assert_eq!(observed.groups[key].survivors(), revised);
    }

    #[test]
    fn exact_trim_and_extrema_require_every_published_second() {
        let rows: Vec<(String, i64, String)> = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_relayed_cf_benchmarks_values.json"
        )).expect("relayed prices");
        let series = Series { publisher: b"cf benchmarks".to_vec(), id: "BRTI".into() };
        let mut observed = Observed::default();
        let path = observed.paths.entry(series.clone()).or_default();
        for (id, ms, decimal) in rows {
            if id == series.id {
                path.insert(ms, crate::quantity::quantity(&decimal).expect("printed price"));
            }
        }
        let mut shape = Shape {
            end: "close".into(), seconds: 60, trim: 12, closure: Closure::StartOpenEndClosed,
            running: Some(Running {
                start: "open".into(), interval: Closure::StartClosedEndOpen, maximum: true,
            }),
        };
        // Five complete one-second evaluations in the 64 recorded quotes.
        // Independently summed after deleting the 12 highest and lowest prices.
        let span = (1_797_227_997_000, 1_797_228_001_000);
        let ratio = |n, d| Q::from_u64(n)
            .over(Sign::Pos, &PosQ::whole(PosMag::from_u64(d).expect("positive denominator")));
        assert!(observed.statistic(&series, span, &shape) == Some(ratio(14_229_749, 300)));
        shape.running.as_mut().expect("running").maximum = false;
        assert!(observed.statistic(&series, span, &shape) == Some(ratio(170_753_167, 3600)));
        observed.paths.get_mut(&series).expect("prices").remove(&1_797_227_940_000);
        // The fold never takes a value back; this path now differs from the one each kept
        // statistic was taken over, so none of them is its statistic.
        observed.statistics.take();
        assert!(observed.statistic(&series, span, &shape).is_none());
    }

    /// A running statistic as each evaluation's own window states it: every mean taken whole,
    /// one at each second of the span, and the extreme of them.
    fn per_window(observed: &Observed, series: &Series, span: Span, shape: &Shape) -> Option<Q> {
        let running = shape.running.as_ref()?;
        let (first, last) = shape.bounds(span)?;
        let required = usize::try_from((last - first) / MS_PER_S + 1).expect("a count");
        if required > observed.paths.get(series)?.len() {
            return None;
        }
        let mut at = span.0;
        let mut value = observed.mean(series, at, shape)?;
        while at < span.1 {
            at += MS_PER_S;
            let next = observed.mean(series, at, shape)?;
            value = if running.maximum { value.max(&next) } else { value.min(&next) };
        }
        Some(value)
    }

    #[test]
    fn runs_answer_what_walking_the_held_seconds_answers() {
        let rows: Vec<(String, i64, String)> = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_relayed_cf_benchmarks_values.json"
        )).expect("relayed prices");
        let seconds: Vec<(i64, Q)> = rows.into_iter().filter(|(id, _, _)| id == "BRTI")
            .map(|(_, ms, decimal)| (ms, crate::quantity::quantity(&decimal).expect("printed price")))
            .collect();
        let (from, to) = (seconds[0].0 - 3 * MS_PER_S, seconds[seconds.len() - 1].0 + 3 * MS_PER_S);
        // What the search walked before: the held seconds, back from `last`, no further than `first`.
        let walked = |path: &Path, first: i64, last: i64| {
            let mut at = last;
            for (&second, _) in path.range(first..=last).rev() {
                if second != at {
                    break;
                }
                at -= MS_PER_S;
            }
            at
        };
        let check = |path: &Path| {
            let mut runs = BTreeMap::new();
            let mut open: Option<(i64, i64)> = None;
            for (&ms, _) in path.range(from..=to) {
                open = match open {
                    Some((first, last)) if last + MS_PER_S == ms => Some((first, ms)),
                    Some((first, last)) => { runs.insert(first, last); Some((ms, ms)) }
                    None => Some((ms, ms)),
                };
            }
            if let Some((first, last)) = open {
                runs.insert(first, last);
            }
            assert_eq!(path.runs, runs, "runs as the held seconds make them");
            let mut first = from;
            while first <= to {
                let mut last = first;
                while last <= to {
                    let whole = (first..=last).step_by(1000).all(|ms| path.contains_key(&ms));
                    assert_eq!(path.covers(first, last), whole, "{first}..={last}");
                    assert_eq!(path.latest_missing(first, last), walked(path, first, last), "{first}..={last}");
                    last += MS_PER_S;
                }
                first += MS_PER_S;
            }
        };
        // Stated in a shuffled order, then seconds taken out and stated again, the runs and
        // every answer are those of the seconds held each time.
        let mut path = Path::default();
        let mut order: Vec<usize> = (0..seconds.len()).collect();
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        for i in (1..order.len()).rev() {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            order.swap(i, usize::try_from(state >> 33).expect("a 31-bit index") % (i + 1));
        }
        for (n, &i) in order.iter().enumerate() {
            let (ms, value) = &seconds[i];
            path.keep_first(*ms, value);
            if n % 7 == 0 {
                check(&path);
            }
        }
        check(&path);
        for &i in order.iter().step_by(5) {
            path.remove(&seconds[i].0).expect("a held second");
            check(&path);
        }
        for &i in order.iter().step_by(10) {
            path.insert(seconds[i].0, seconds[i].1.clone());
        }
        check(&path);
    }

    #[test]
    fn a_moving_sum_states_every_running_extreme_each_window_states() {
        let rows: Vec<(String, i64, String)> = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_relayed_cf_benchmarks_values.json"
        )).expect("relayed prices");
        let series = Series { publisher: b"cf benchmarks".to_vec(), id: "BRTI".into() };
        let mut observed = Observed::default();
        let path = observed.paths.entry(series.clone()).or_default();
        for (id, ms, decimal) in rows {
            if id == series.id {
                path.insert(ms, crate::quantity::quantity(&decimal).expect("printed price"));
            }
        }
        let (&from, _) = path.first_key_value().expect("a price");
        let (&to, _) = path.last_key_value().expect("a price");
        let check = |observed: &Observed| {
            let (mut held, mut unheld) = (0, 0);
            for seconds in [1, 2, 5, 10, 30, 60] {
                for closure in [Closure::StartClosedEndOpen, Closure::StartOpenEndClosed] {
                    for maximum in [true, false] {
                        let shape = Shape {
                            end: "close".into(), seconds, trim: 0, closure,
                            running: Some(Running {
                                start: "open".into(), interval: Closure::StartClosedEndOpen, maximum,
                            }),
                        };
                        let mut start = from;
                        while start <= to {
                            for length in [0, 1, 2, 7, 30, 63] {
                                let span = (start, start + length * MS_PER_S);
                                let moved = observed.statistic(&series, span, &shape);
                                assert!(moved == per_window(observed, &series, span, &shape),
                                    "{seconds} s {closure:?} max {maximum} over {span:?}");
                                if moved.is_some() { held += 1 } else { unheld += 1 }
                            }
                            start += MS_PER_S;
                        }
                    }
                }
            }
            (held, unheld)
        };
        // Every price present: many running extremes held, and some windows reaching past the
        // recording, which neither states.
        let (held, unheld) = check(&observed);
        assert!(held > 1000 && unheld > 1000, "{held} held, {unheld} unheld");
        // A second missing inside the recording, and the last second, which only the final
        // window of a span reaches: every window over either is unheld, the same either way.
        let prices = observed.paths.get_mut(&series).expect("prices");
        prices.remove(&(from + 20 * MS_PER_S)).expect("a recorded second");
        prices.remove(&to).expect("the last second");
        // The fold never takes a value back: what was taken over the full path is forgotten.
        observed.statistics.take();
        let (fewer, _) = check(&observed);
        assert!(fewer < held && fewer > 0, "{fewer} held after removal, {held} before");
    }

    #[test]
    fn recorded_half_cent_ties_identify_half_up_and_retract_on_conflict() {
        let q = |s: &str| crate::quantity::quantity(s).expect("decimal");
        let series = Series { publisher: b"cf benchmarks".to_vec(), id: "BRTI".into() };
        let mut observed = Observed::default();
        let make_window = |observed: &mut Observed, close_ms: i64, base: &str, last_tick: &str| {
            let base_q = q(base);
            let last_q = q(last_tick);
            for i in 0..60i64 {
                let ms = close_ms - 60_000 + i * MS_PER_S;
                observed.record(series.clone(), ms, if i == 59 { &last_q } else { &base_q });
            }
            // Add a distinct tick at close_ms so (T-60, T] differs from [T-60, T).
            observed.record(series.clone(), close_ms, &q("50000.00"));
        };
        let list = |observed: &mut Observed, id: u32, close_ms: i64| {
            let claim = ClaimId::from_raw(id);
            let key = GroupKey(Arc::new("btc-15m".into()), Arc::from("\u{0}series BRTI"));
            let stated = Stated {
                pool: Arc::from("kalshi"),
                construction: key.0.clone(),
                word_group: GroupKey(key.0.clone(), Arc::from("\u{0}construction")),
                instants: vec![(
                    "close".into(),
                    view::terms::utc_from_wall_ns(u64::try_from(close_ms).unwrap() * 1_000_000),
                    close_ms,
                )],
                wholes: BTreeSet::from([60]),
                percentages: BTreeSet::new(),
                tokens: Box::default(),
                doc_ids: Vec::new(),
                documents: Vec::new(),
                attribution: Attribution::Unique(Box::new((series.clone(), key))),
                point_observation: false,
            };
            observed.listings.insert(claim, stated);
            claim
        };

        // 1. Non-tie settlement identifies [T-60, T) with TieOpen (`nearest`), certified.
        // 59 ticks of 43800.00 + 1 tick of 43800.59 => mean = 43800.009833... (refutes unrounded None,
        // rounds to 43800.01 at 2 dp).
        let t1 = 1_797_400_000_000_i64;
        make_window(&mut observed, t1, "43800.00", "43800.59");
        let c1 = list(&mut observed, 1, t1);
        observed.determined(c1, &q("43800.01"), 2);
        let r1 = observed.term(c1, "test").expect("compiled");
        assert!(r1.basis.as_ref().is_some_and(WallAuthority::certified));
        assert_eq!(
            FixingRounding::split_fixing(&r1.fixing).unwrap().1,
            Some(FixingRounding { places: 2, mode: NearestRule::TieOpen })
        );

        // 2. Real even-digit half-cent tie (43813.7850 -> 43813.79, refuting HalfEven & HalfDown)
        // upgrades the group's mode to HalfUp automatically.
        let t2 = 1_797_414_300_000_i64;
        // 59 ticks of 43813.78 + 1 tick of 43814.08 => exact mean = 43813.7850.
        make_window(&mut observed, t2, "43813.78", "43814.08");
        let c2 = list(&mut observed, 2, t2);
        assert!(observed.determined(c2, &q("43813.79"), 2));
        let r2 = observed.term(c2, "test").expect("half_up");
        assert!(r2.basis.as_ref().is_some_and(WallAuthority::certified));
        assert_eq!(
            FixingRounding::split_fixing(&r2.fixing).unwrap().1,
            Some(FixingRounding { places: 2, mode: NearestRule::HalfUp })
        );

        // 3. Adversarial: a conflicting even-digit tie going down immediately retracts back to TieOpen.
        let t3 = 1_797_415_200_000_i64;
        make_window(&mut observed, t3, "44495.14", "44495.44");
        let c3 = list(&mut observed, 3, t3);
        assert!(observed.determined(c3, &q("44495.14"), 2));
        let r3 = observed.term(c3, "test").expect("retracted to tie_open");
        assert_eq!(
            FixingRounding::split_fixing(&r3.fixing).unwrap().1,
            Some(FixingRounding { places: 2, mode: NearestRule::TieOpen })
        );

        // 4. Symmetry check for tie_mode: even-down alone stays TieOpen (cannot separate HalfEven
        // from HalfDown); adding odd-up uniquely identifies HalfEven.
        let even_down = (q("43813.785"), q("43813.78"));
        let odd_up = (q("42799.995"), q("42800.00"));
        assert!(tie_mode(2, std::iter::once((&even_down.0, &even_down.1))) == NearestRule::TieOpen);
        assert!(
            tie_mode(2, [(&even_down.0, &even_down.1), (&odd_up.0, &odd_up.1)].into_iter())
                == NearestRule::HalfEven
        );
    }

    #[test]
    fn flat_minute_borrowed_window_stays_inferred_never_certified() {
        let q = |s: &str| crate::quantity::quantity(s).expect("decimal");
        let mut observed = Observed::default();
        // Identified 60s family for issuer "kalshi".
        // 1 tick of 43000.00 + 59 ticks of 43001.19 => mean = 43001.170166... (refutes None, rounds to 43001.17).
        let brti = Series { publisher: b"cf benchmarks".to_vec(), id: "BRTI".into() };
        let t = 1_797_437_700_000_i64;
        for i in 0..60i64 {
            let v = if i == 0 { q("43000.00") } else { q("43001.19") };
            observed.record(brti.clone(), t - 60_000 + i * MS_PER_S, &v);
        }
        observed.record(brti.clone(), t, &q("43100.00"));
        let c_brti = ClaimId::from_raw(0);
        let k_brti = GroupKey(Arc::new("btc".into()), Arc::from("\u{0}series BRTI"));
        observed.listings.insert(
            c_brti,
            Stated {
                pool: Arc::from("kalshi"),
                construction: k_brti.0.clone(),
                word_group: GroupKey(k_brti.0.clone(), Arc::from("\u{0}construction")),
                instants: vec![("close".into(), view::terms::utc_from_wall_ns(u64::try_from(t).unwrap() * 1_000_000), t)],
                wholes: BTreeSet::from([1, 60]),
                percentages: BTreeSet::new(),
                tokens: Box::default(),
                doc_ids: Vec::new(),
                documents: Vec::new(),
                attribution: Attribution::Unique(Box::new((brti, k_brti))),
                point_observation: false,
            },
        );
        observed.determined(c_brti, &q("43001.17"), 2);
        assert!(observed.term(c_brti, "test").expect("btc").basis.as_ref().is_some_and(WallAuthority::certified));

        // Flat-minute Treasury yield where 1s and 60s both reproduce 4.85954: borrows issuer's
        // 60s window, so basis MUST stay WallAuthority::Inferred (never certified Γ).
        let ust = Series { publisher: b"pyth".to_vec(), id: "InterestRate.US10Y".into() };
        let flat = q("4.85954");
        for i in 0..=60i64 {
            observed.record(ust.clone(), t - 60_000 + i * MS_PER_S, &flat);
        }
        let c_ust = ClaimId::from_raw(1);
        let k_ust = GroupKey(Arc::new("ust10y".into()), Arc::from("\u{0}series InterestRate.US10Y"));
        observed.listings.insert(
            c_ust,
            Stated {
                pool: Arc::from("kalshi"),
                construction: k_ust.0.clone(),
                word_group: GroupKey(k_ust.0.clone(), Arc::from("\u{0}construction")),
                instants: vec![("close".into(), view::terms::utc_from_wall_ns(u64::try_from(t).unwrap() * 1_000_000), t)],
                wholes: BTreeSet::from([1, 60]),
                percentages: BTreeSet::new(),
                tokens: Box::default(),
                doc_ids: Vec::new(),
                documents: Vec::new(),
                attribution: Attribution::Unique(Box::new((ust, k_ust))),
                point_observation: false,
            },
        );
        observed.determined(c_ust, &flat, 5);
        observed.settle();
        let read = observed.term(c_ust, "test").expect("borrowed");
        assert!(
            matches!(read.basis, Some(WallAuthority::Inferred { .. })),
            "borrowed flat-minute window must be Inferred, never Compiled/certified"
        );
        assert!(!read.basis.as_ref().is_some_and(WallAuthority::certified));
    }

    #[test]
    fn shared_document_mentions_attribute_listings_before_and_after_series_arrival_and_clean_on_withdraw() {
        use super::super::native::{DocumentProposals, DocumentSpan};
        use exact::name::{Agreement, Source};
        let mut candidates = Candidates::default();
        candidates.add_layer("Settled by CF Benchmarks ETHUSD_RTI over 60 seconds.", std::iter::once(0..52));
        let doc = Arc::new(DocumentProposals {
            digest: [0xAB; 32],
            spans: vec![
                DocumentSpan {
                    model: [1; 32],
                    document: [0xAB; 32],
                    page: 1,
                    layer: "p1".into(),
                    clause: crate::semantic::graph::ByteSpan { start: 0, end: 52 },
                    bytes: crate::semantic::graph::ByteSpan { start: 0, end: 52 },
                    role: "source".into(),
                    logit: 1,
                    text: Arc::from("Settled by CF Benchmarks ETHUSD_RTI over 60 seconds."),
                },
                DocumentSpan {
                    model: [1; 32],
                    document: [0xAB; 32],
                    page: 2,
                    layer: "p2".into(),
                    clause: crate::semantic::graph::ByteSpan { start: 0, end: 10 },
                    bytes: crate::semantic::graph::ByteSpan { start: 0, end: 10 },
                    role: "source".into(),
                    logit: 1,
                    text: Arc::from("ETHUSD_RTI"),
                },
            ],
            links: Vec::new(),
            classifications: Vec::new(),
            candidates,
        });
        let make_listing = |code: &[u8]| Listing {
            agreement: Agreement::of(Scoped::of(b"kalshi market", code)),
            constituting_source: Source::of(Scoped::of(b"source", b"kalshi")),
            params: Vec::new(),
            legs: Vec::new(),
            records: Vec::new(),
            obligations: Vec::new(),
        };
        let mut observed = Observed::default();
        let construction = Arc::new("eth-15m".to_owned());
        let pool: Arc<str> = Arc::from("kalshi");
        let a = ClaimId::from_raw(0);
        let b = ClaimId::from_raw(1);
        let listing_a = make_listing(b"KXETH-A");
        let listing_b = make_listing(b"KXETH-B");
        let docs = vec![Arc::clone(&doc)];

        // 1. Listing A arrives BEFORE the series tick (series appears ONLY in shared PDF, not listing text).
        observed.listed_with_documents(a, &pool, &construction, "Will ETH finish above strike?", &[], &listing_a, &docs);
        assert!(observed.listings[&a].series().is_none());
        assert_eq!(observed.listings[&a].documents, vec![hex_digest(&[0xAB; 32])]);

        // 2. Series ETHUSD_RTI arrives -> two-level doc_mentions -> doc_claims attributes Listing A.
        let series = Series { publisher: b"cf benchmarks".to_vec(), id: "ETHUSD_RTI".into() };
        observed.record(series.clone(), 1_797_400_000_000, &Q::one());
        assert_eq!(observed.listings[&a].series(), Some(&series));

        // 3. Listing B arrives AFTER series arrival -> cached doc_matches attributes Listing B immediately.
        observed.listed_with_documents(b, &pool, &construction, "Will ETH finish above strike?", &[], &listing_b, &docs);
        assert_eq!(observed.listings[&b].series(), Some(&series));

        // 4. Withdrawing A cleans doc_claims without disturbing B.
        observed.withdrawn(a);
        assert!(!observed.doc_claims[&doc.digest].contains(&a));
        assert!(observed.doc_claims[&doc.digest].contains(&b));
    }

    #[test]
    fn incremental_series_and_waited_second_retries_match_cold_rebuild_across_interleaved_ladders() {
        let q = |s: &str| crate::quantity::quantity(s).expect("decimal");
        let close1 = 1_797_440_400_000_i64;
        let close2 = 1_797_444_000_000_i64;
        let rival = Series { publisher: b"cf benchmarks".to_vec(), id: "ETHUSD_RTI".into() };
        let truth = Series { publisher: b"cf benchmarks".to_vec(), id: "BRTI".into() };
        let key = GroupKey(Arc::new("unrestricted-ladder".into()), Arc::from(""));

        let make_stated = |close_ms: i64| Stated {
            pool: Arc::from("kalshi"),
            construction: key.0.clone(),
            word_group: key.clone(),
            instants: vec![(
                "close".into(),
                view::terms::utc_from_wall_ns(u64::try_from(close_ms).unwrap() * 1_000_000),
                close_ms,
            )],
            wholes: BTreeSet::from([60]),
            percentages: BTreeSet::new(),
            tokens: Box::default(),
            doc_ids: Vec::new(),
            documents: Vec::new(),
            attribution: Attribution::NoMatch,
            point_observation: false,
        };

        // Incremental fold:
        // 1. Rival series arrives first and refutes all shapes on 20 interleaved ladder strikes
        //    across two releases (testing Coupling 1: shapes stay retained for future series!).
        let mut inc = Observed::default();
        for at in [close1, close2] {
            for i in 0..=60i64 {
                inc.record(rival.clone(), at - 60_000 + i * MS_PER_S, &q("2000.00"));
            }
        }
        // Interleave strikes from close1 and close2 alphabetically so single-release caching misses.
        let mut claims = Vec::new();
        for strike in 0..10u32 {
            let c1 = ClaimId::from_raw(strike + strike);
            let c2 = ClaimId::from_raw(strike + strike + 1);
            inc.listings.insert(c1, make_stated(close1));
            inc.listings.insert(c2, make_stated(close2));
            inc.determined(c1, &q("43001.17"), 2);
            inc.determined(c2, &q("43102.25"), 2);
            claims.push((c1, close1, q("43001.17")));
            claims.push((c2, close2, q("43102.25")));
        }
        // 20 strikes collapsed into 2 distinct releases!
        assert_eq!(inc.groups[&key].releases.len(), 2);
        assert_eq!(inc.groups[&key].determinations, 20);
        assert!(inc.groups[&key].survivors().is_empty());

        // 2. Truth series arrives missing one interior second on close1 (waited second) and full on close2.
        //    close1: 1 tick 43000.00 + 59 ticks 43001.19 => mean = 43001.170166.. -> 43001.17 ([T-60, T))
        //    close2: 1 tick 43100.00 + 59 ticks 43102.29 => mean = 43102.251833.. -> 43102.25 ([T-60, T))
        let missing_sec = close1 - 30 * MS_PER_S;
        for i in 0..60i64 {
            let at = close1 - 60_000 + i * MS_PER_S;
            if at == missing_sec {
                continue;
            }
            let v = if i == 0 { q("43000.00") } else { q("43001.19") };
            inc.record(truth.clone(), at, &v);
        }
        inc.record(truth.clone(), close1, &q("43999.00"));
        for i in 0..60i64 {
            let v = if i == 0 { q("43100.00") } else { q("43102.29") };
            inc.record(truth.clone(), close2 - 60_000 + i * MS_PER_S, &v);
        }
        inc.record(truth.clone(), close2, &q("43999.00"));
        assert!(inc.stale.is_empty(), "new series must use incremental retry_series");
        assert!(inc.retry_series.get(&key).is_some_and(|s| s.contains(&truth)));
        inc.settle();
        assert!(inc.waiting[&truth][&missing_sec].contains(&key));

        // 3. The waited second arrives -> single-series incremental retry completes close1 too!
        assert!(inc.record(truth.clone(), missing_sec, &q("43001.19")));
        assert!(inc.stale.is_empty(), "waited second must use incremental retry_series");
        assert!(inc.retry_series.get(&key).is_some_and(|s| s.contains(&truth)));
        inc.settle();

        // 4. Cold reference: feed all ticks first, then all 20 determinations from scratch.
        let mut cold = Observed::default();
        for (series, path) in &inc.paths {
            for (&ms, val) in &path.values {
                cold.record(series.clone(), ms, val);
            }
        }
        for &(claim, close_ms, ref val) in &claims {
            cold.listings.insert(claim, make_stated(close_ms));
            cold.determined(claim, val, 2);
        }
        cold.settle();

        assert_eq!(inc.census(), cold.census());
        assert_eq!(inc.groups[&key].survivors(), cold.groups[&key].survivors());
        assert_eq!(inc.groups[&key].reads, cold.groups[&key].reads);
        assert_eq!(inc.groups[&key].identified, cold.groups[&key].identified);
        assert!(inc.groups[&key].identified);
        assert_eq!(inc.groups[&key].determinations, cold.groups[&key].determinations);
        assert_eq!(inc.groups[&key].unheld, cold.groups[&key].unheld);
        assert_eq!(inc.groups[&key].unheld, 0);
        let expected_shape = Shape {
            end: "close".into(),
            seconds: 60,
            closure: Closure::StartClosedEndOpen,
            trim: 0,
            running: None,
        };
        assert_eq!(inc.groups[&key].trials(&truth, &expected_shape), 2);
        assert_eq!(
            inc.groups[&key].trials(&truth, &expected_shape),
            cold.groups[&key].trials(&truth, &expected_shape)
        );
    }

    #[test]
    fn observation_sampling_classification_proposes_point_window_without_phrase_matching() {
        let q = |s: &str| crate::quantity::quantity(s).expect("decimal");
        let mut observed = Observed::default();
        let xau = Series { publisher: b"pyth".to_vec(), id: "Metals.XAU/USD".into() };
        // Two non-degenerate instants where x[T] != x[T-1] and x[T] != 60s mean.
        let t1 = 1_797_440_400_000_i64;
        let t2 = 1_797_444_000_000_i64;
        for (at, prev, exact) in [(t1, "2650.104", "2651.253"), (t2, "2660.402", "2659.798")] {
            for i in 0..60i64 {
                let v = if i == 59 { q(prev) } else { q("2655.001") };
                observed.record(xau.clone(), at - 60_000 + i * MS_PER_S, &v);
            }
            observed.record(xau.clone(), at, &q(exact));
        }

        // Proposal carrying System One's verified Axis 1 logits: point-in-time (+3.5) vs average (-4.2).
        let mut point_candidates = Candidates::default();
        let point_opts = vec![
            (OPT_POINT_IN_TIME.to_owned(), 3.5_f32.to_bits()),
            (OPT_WINDOW_AVERAGE.to_owned(), (-4.2_f32).to_bits()),
        ];
        point_candidates.add_classification(OBSERVATION_SAMPLING_TASK, &point_opts);
        assert!(point_candidates.point_observation);
        let point_doc = Arc::new(super::super::native::DocumentProposals {
            digest: [7u8; 32],
            spans: Vec::new(),
            links: Vec::new(),
            classifications: vec![super::super::native::DocumentClassification {
                document: [7u8; 32],
                model: [9u8; 32],
                task: OBSERVATION_SAMPLING_TASK.to_owned(),
                options: point_opts,
            }],
            candidates: point_candidates,
        });

        // Adversarial: averaging contract where BOTH single (+1.8) and average (+1.5) are positive
        // (matching double-firing CF templates) must NOT propose a 1-second point window.
        let mut avg_candidates = Candidates::default();
        avg_candidates.add_classification(
            OBSERVATION_SAMPLING_TASK,
            &[
                (OPT_POINT_IN_TIME.to_owned(), 1.8_f32.to_bits()),
                (OPT_WINDOW_AVERAGE.to_owned(), 1.5_f32.to_bits()),
            ],
        );
        assert!(!avg_candidates.point_observation);

        // Rule text writes NO numeral "1" (only "60" and the Pyth symbol) — 1s comes solely from
        // System One's verified classification proposal.
        let make_listing = |at: i64| Listing {
            agreement: exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", b"KXGOLD")),
            constituting_source: exact::name::Source::of(exact::name::Scoped::of(b"kalshi", b"listing")),
            params: vec![exact::schema::Param {
                quantity: exact::name::Quantity::of(exact::name::Scoped::of(b"parameter", b"close")),
                value: ParamValue::Instant {
                    value: view::terms::utc_from_wall_ns(u64::try_from(at).unwrap() * 1_000_000),
                },
            }],
            legs: Vec::new(),
            records: Vec::new(),
            obligations: Vec::new(),
        };
        let pool: Arc<str> = Arc::from("kalshi");
        let c1 = ClaimId::from_raw(0);
        let c2 = ClaimId::from_raw(1);
        let construction = Arc::new("kalshi | gold-threshold".to_owned());
        let text = "Metals.XAU/USD closing price over 60 seconds";
        let numerals = vec![(q("60"), 34..36)];
        let added = observed.listed_with_documents(
            c1,
            &pool,
            &construction,
            text,
            &numerals,
            &make_listing(t1),
            std::slice::from_ref(&point_doc),
        );
        assert_eq!(added, 1, "verified point-observation classification adds 1s candidate");
        // Second listing arrives without a per-instance shard (new date/strike); group retains 1s.
        observed.listed_with_documents(
            c2,
            &pool,
            &construction,
            text,
            &numerals,
            &make_listing(t2),
            &[],
        );
        observed.determined(c1, &q("2651.25"), 2);
        observed.determined(c2, &q("2659.80"), 2);
        observed.settle();
        let read = observed.term(c2, "test").expect("compiled 1s fixing");
        assert!(read.basis.as_ref().is_some_and(WallAuthority::certified));
        assert!(
            read.fixing.operators[0].params.get(&(b"parameter".to_vec(), b"seconds".to_vec()))
                == Some(&ParamValue::Scalar { value: Q::from_u64(1) })
        );
    }
}
