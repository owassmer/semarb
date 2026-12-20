//! Open-universe predictive discovery from declared `View` contract metadata
//! and scale-invariant empirical 1:1 return coherence. Zero static ticker,
//! venue, or alias tables. None of these statistical relationships move
//! collateral, convert cash, or remove a settlement world.
use super::commitment::{identity, Commitment, Hash};
use super::{f, instant_ns, q_f64, Law, Path, Series};
use crate::outcome::upstream::Lognormal;
use exact::{
    name::{Agreement, Scoped},
    schema::{Param, ParamValue},
    unit::{Dimension, UnitSpec},
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use view::{scoped_key, Event, Folded, GuardSource, Key, QuoteGuard};

mod response;
use response::Source;
mod surface;
pub(super) use surface::Surfaces;
mod transport;

pub(super) fn is_surface_or_quote_series(party: &Key, quantity: &Key) -> bool {
    transport::is_quote_stream_quantity(quantity) || Surfaces::has_series_meaning(party, quantity)
}

pub(super) fn is_surface_or_quote_tick(
    key: &view::state::StreamTickKey,
    tick: &view::StreamTickState,
) -> bool {
    transport::is_quote_stream_key(key) || Surfaces::subject(tick).is_some()
}

// classified(wire_fact): the annual IV convention is 365 twenty-four-hour days.
const YEAR: f64 = 31_536_000.0;
// classified(estimated_band): annualized 20%-120% cold-start vol envelope before first returns or IV.
pub(super) const INITIAL_VARIANCE: (f64, f64) = (0.20 * 0.20 / YEAR, 1.20 * 1.20 / YEAR);
// classified(estimated_band): prior precision of empirical calibration, in independent windows.
pub(super) const PRIOR_WINDOWS: f64 = 32.0;
// classified(estimated_band): 10 bp non-executable quote priority and staleness buffer.
pub(super) const QUOTE_EXECUTION_BUFFER: f64 = 0.001;
// classified(estimated_band): short-horizon jump/model-failure prior floor (10 bp).
const JUMP_FLOOR: f64 = 0.001;
// classified(estimated_band): multi-day jump/model-failure prior ceiling (100 bp).
const JUMP_CAP: f64 = 0.010;
// classified(wire_fact): seconds in an hour.
const HOUR_SECONDS: f64 = 3600.0;
/// Horizon-scaled jump/model-failure prior mass, shrinking cleanly as calibrated trials accumulate.
pub(super) fn jump_mass(exposure_seconds: f64, trials: u64) -> f64 {
    let hours = (exposure_seconds.max(0.0) / HOUR_SECONDS).sqrt();
    let base = (JUMP_FLOOR * (1.0 + hours)).min(JUMP_CAP);
    base * (PRIOR_WINDOWS / (PRIOR_WINDOWS + f(trials)))
}

/// Beta(0.25, 99.75) disagreement model on two readings of the same declared publisher,
/// plus 1.5 posterior standard deviations (~1.0% at 0/0, <0.5% at 0/100, jumping sharply on any miss).
pub(super) fn measurement_error(misses: u64, n: u64) -> f64 {
    // classified(estimated_band): Beta(0.25, 99.75) agreement prior plus 1.5 posterior SDs
    let alpha = 0.25_f64;
    // classified(estimated_band): prior effective sample size
    let prior_n = 100.0_f64;
    // classified(estimated_band): posterior SD multiplier
    let z = 1.5_f64;
    let count = f(n) + prior_n;
    let p = (f(misses) + alpha) / count;
    (p + z * (p * (1.0 - p) / (count + 1.0)).sqrt()).min(1.0)
}

#[derive(Clone, Default, PartialEq, Eq)]
struct BookMeta {
    base: Option<String>,
    quote: Option<String>,
    asset_pair: bool,
    direct_series: Option<Vec<u8>>,
}

fn param_value<'a>(params: &'a [Param], label: &[u8]) -> Option<&'a ParamValue> {
    let mut found = params.iter().filter(|p| p.quantity.id().code() == label);
    let first = &found.next()?.value;
    found.all(|p| p.value == *first).then_some(first)
}

fn param_text(params: &[Param], label: &[u8]) -> Option<String> {
    let bytes = match param_value(params, label)? {
        ParamValue::Asset { asset } => asset.id().code(),
        ParamValue::Quantity { quantity } => quantity.id().code(),
        ParamValue::Inline { text, .. } => text.bytes(),
        ParamValue::Scalar { .. }
        | ParamValue::Instant { .. }
        | ParamValue::Flag { .. }
        | ParamValue::Legs { .. }
        | ParamValue::Agreement { .. }
        | ParamValue::Source { .. } => return None,
    };
    let Ok(text) = std::str::from_utf8(bytes) else {
        return None;
    };
    (!text.is_empty()).then(|| text.to_owned())
}

fn extract_book_meta(params: &[Param], has_legs: bool) -> BookMeta {
    if has_legs {
        // A combined payoff has no declared one-to-one basis. Its
        // observed price remains eligible for prospective discovery.
        return BookMeta::default();
    }
    let asset_pair = [b"base_currency".as_slice(), b"quote_currency"]
        .iter()
        .all(|role| matches!(param_value(params, role), Some(ParamValue::Asset { .. })));
    let base = param_text(params, b"base_currency")
        .or_else(|| param_text(params, b"base currency"))
        .or_else(|| param_text(params, b"contract_root_unit"))
        .map(|s| s.to_ascii_uppercase());
    let quote = param_text(params, b"quote_currency")
        .or_else(|| param_text(params, b"counter currency"))
        .or_else(|| param_text(params, b"settlement currency"))
        .map(|s| s.to_ascii_uppercase());
    let mut direct_series = None;
    if let Some(underlying) = param_text(params, b"underlying_ticker") {
        direct_series = Some(underlying.to_ascii_lowercase().into_bytes());
    }
    BookMeta {
        base,
        quote,
        asset_pair,
        direct_series,
    }
}

fn unit_counter(units: &BTreeMap<Series, UnitSpec>, target: &Series) -> Option<String> {
    let unit = units.get(target)?;
    let Dimension::Asset { asset } = unit.numerator() else {
        return None;
    };
    match std::str::from_utf8(asset.id().code()) {
        Ok(text) => Some(text.to_ascii_uppercase()),
        Err(_) => None,
    }
}

/// An opaque series identifier has no economic grammar. Resolve it only
/// through a declared alias and reject a conflicting published numeraire.
fn series_coordinate(
    target: &Series,
    units: &BTreeMap<Series, UnitSpec>,
    aliases: &BTreeMap<Vec<u8>, (String, String)>,
) -> Option<(String, String)> {
    let (base, counter) = aliases.get(&target.id.to_ascii_lowercase())?;
    let quote = unit_counter(units, target)?;
    if !counter.is_empty() && counter != &quote {
        return None;
    }
    Some((base.clone(), quote))
}

struct Touch {
    guard: QuoteGuard,
    bid: f64,
    ask: f64,
    cut: u64,
    wall_ns: u64,
    monotonic_ns: u64,
}

fn touch(source: &dyn super::Source, origin: &str, instrument: &Agreement) -> Option<Touch> {
    touch_cell(source.cell_of(origin, instrument)?, origin, instrument)
}

fn touch_cell(cell: &view::market::Cell, origin: &str, instrument: &Agreement) -> Option<Touch> {
    let (book, top) = (cell.book.as_ref(), cell.top.as_ref());
    let (bid, ask, cut, stamp) = match (book, top) {
        (Some(b), t) if t.is_none_or(|q| q.cut <= b.cut) => {
            (b.bids.first()?, b.asks.first()?, b.cut, b.updated_at)
        }
        (_, Some(t)) => (t.bids.first()?, t.asks.first()?, t.cut, t.updated_at),
        _ => return None,
    };
    if !bid.qty.is_positive()
        || !ask.qty.is_positive()
        || bid.price.compare(&ask.price) == exact::num::Cmp::Greater
    {
        return None;
    }
    Some(Touch {
        cut,
        wall_ns: stamp.wall_ns,
        monotonic_ns: stamp.monotonic_ns,
        bid: q_f64(&bid.price),
        ask: q_f64(&ask.price),
        guard: QuoteGuard {
            source: GuardSource::Book {
                origin: origin.to_owned(),
                listing: instrument.clone(),
            },
            low: Some(bid.price),
            high: Some(ask.price),
        },
    })
}

#[derive(Clone, Copy)]
struct Midpoint {
    at_ms: Option<i64>,
    value: f64,
    cut: u64,
    wall_ns: u64,
    monotonic_ns: u64,
}

type Book = (String, Key);

type History = BTreeMap<u128, Option<Midpoint>>;

/// Direct view of a moving book for all publishers. The version of the
/// last price change selects the readers, while the latest restatement
/// still determines receipt order and the exact midpoint they observe.
#[derive(Clone)]
struct Movement {
    book: Book,
    source: Source,
    history: Arc<History>,
}

impl Movement {
    fn new(book: &Book, history: &Arc<History>) -> Self {
        Self {
            book: book.clone(),
            source: Source::Book(book.0.clone(), book.1.clone()),
            history: history.clone(),
        }
    }
}

/// One midpoint per book vintage shared by all publisher cursors. The
/// latest update index coalesces writes between observations. A vintage
/// survives a later write only while a cursor can still read it.
#[derive(Clone, Default)]
struct Vintages {
    through: u128,
    readers: BTreeMap<u128, usize>,
    history: BTreeMap<Book, Arc<History>>,
    // A restatement changes provenance but cannot nominate a new return.
    // Index only books whose midpoint changed between publisher reads.
    movement: BTreeMap<Book, u128>,
    moved: BTreeMap<u128, Movement>,
}

impl Vintages {
    fn freeze(
        &mut self,
        generation: u128,
        updates: &BTreeMap<u128, Book>,
        midpoint: &impl Fn(&Book) -> Option<Midpoint>,
    ) {
        if generation == self.through {
            return;
        }
        for (&version, book) in updates.range(self.through + 1..) {
            let history = self.history.entry(book.clone()).or_default();
            let current = midpoint(book);
            let changed = history.last_key_value().is_some_and(|(_, previous)| {
                previous.map(|p| p.value) != current.map(|p| p.value)
            });
            // Release this reader's index reference before mutating the
            // history. A separately cloned reader keeps its own vintage.
            let old = if changed {
                self.movement.insert(book.clone(), version)
            } else {
                self.movement.get(book).copied()
            };
            if let Some(id) = old {
                self.moved.remove(&id);
            }
            let points = Arc::make_mut(history);
            let mut end = version;
            let mut expired = Vec::new();
            for &start in points.keys().rev() {
                if self.readers.range(start..end).next().is_none() {
                    expired.push(start);
                }
                end = start;
            }
            for start in expired {
                points.remove(&start);
            }
            points.insert(version, current);
            if let Some(id) = changed.then_some(version).or(old) {
                self.moved.insert(id, Movement::new(book, history));
            }
        }
        self.through = generation;
    }

    fn at(&self, book: &Book, version: u128) -> Option<Midpoint> {
        *self.history.get(book)?.range(..=version).next_back()?.1
    }

    fn advance(&mut self, old: Option<u128>) {
        if old == Some(self.through) {
            return;
        }
        if let Some(version) = old {
            let count = self
                .readers
                .get_mut(&version)
                .expect("prior publisher cursor");
            *count -= 1;
            if *count == 0 {
                self.readers.remove(&version);
            }
        }
        *self.readers.entry(self.through).or_default() += 1;
    }
}

/// Live midpoint snapshot across all active books on the SHM overlay (zero static list).
#[derive(Clone, Default)]
pub(super) struct Anchors(BTreeMap<(String, Key), Midpoint>);

impl Anchors {
    pub(super) fn new(market: Option<&view::Market>) -> Self {
        let mut out = Self::default();
        if let Some(m) = market {
            for cell in m.cells() {
                if let Some(t) = touch_cell(cell, &cell.origin, &cell.listing) {
                    if t.bid > 0.0 {
                        // classified(wire_fact): arithmetic midpoint coefficient
                        let half = 0.5_f64;
                        out.0.insert(
                            (cell.origin.clone(), scoped_key(cell.listing.id())),
                            Midpoint {
                                value: (t.bid + t.ask) * half,
                                cut: t.cut,
                                wall_ns: t.wall_ns,
                                monotonic_ns: t.monotonic_ns,
                                at_ms: None,
                            },
                        );
                    }
                }
            }
        }
        out
    }

    pub(super) fn index(&self, public: &mut Public) {
        for (origin, key) in self.0.keys() {
            public.index_book(origin, key);
        }
    }

    pub(super) fn book(
        &mut self,
        origin: &str,
        listing: &Agreement,
        top: tape::shm::changes::Top,
        made: tape::shm::changes::Made,
    ) -> Book {
        let key = (origin.to_owned(), scoped_key(listing.id()));
        let mid = match (top.held, top.bid, top.ask) {
            (true, Some(bid), Some(ask))
                if bid.quantity > 0 && ask.quantity > 0 && bid.price > 0 =>
            {
                let price = |level: tape::shm::changes::Level| {
                    // classified(wire_fact): cell prices are decimal integers scaled by 10^price_scale
                    let ten = 10.0_f64;
                    super::fi(level.price) / ten.powi(i32::from(level.price_scale))
                };
                let (b, a) = (price(bid), price(ask));
                // classified(wire_fact): arithmetic midpoint coefficient
                let half = 0.5_f64;
                (b <= a).then_some(Midpoint {
                    value: (b + a) * half,
                    cut: made.receipt,
                    wall_ns: made.wall_ns,
                    monotonic_ns: made.monotonic_ns,
                    at_ms: None,
                })
            }
            _ => None,
        };
        match mid {
            Some(m) => {
                if let Some(current) = self.0.get_mut(&key) {
                    *current = m;
                } else {
                    self.0.insert(key.clone(), m);
                }
            }
            None => {
                self.0.remove(&key);
            }
        }
        key
    }
}

/// Test the conditional null E[x | past] <= 0 for the bounded relative
/// improvement x = (r² - e²)/(r² + e²). This is a score for return
/// coherence, not a test of raw MSE, causality, or profitability.
/// The stake uses only earlier scores. No independence is required.
#[derive(Default, Clone)]
struct EProcess {
    trials: u64,
    log_e: f64,
    sum_x: f64,
    sum_x2: f64,
    sum_r2: f64,
    sum_e2: f64,
    refuted: bool,
}

impl EProcess {
    fn update(&mut self, r: f64, m: f64, risk: f64) {
        if self.refuted {
            return;
        }
        let e = m - r;
        let r2 = r * r;
        let e2 = e * e;
        let denom = r2 + e2;
        if !(denom.is_finite() && denom > 0.0) {
            return;
        }
        let x = (r2 - e2) / denom;
        // classified(wire_fact): predictable Kelly betting fraction bounded to [0, 1/2] so 1 + lambda * x >= 1/2 > 0
        let half = 0.5_f64;
        let lambda = ((self.sum_x.max(0.0) + half) / (self.sum_x2 + 1.0)).clamp(0.0, half);
        self.log_e += (lambda * x).ln_1p();
        self.trials += 1;
        self.sum_x += x;
        self.sum_x2 += x * x;
        self.sum_r2 += r2;
        self.sum_e2 += e2;
        if self.log_e <= risk.ln() {
            self.refuted = true;
        }
    }

    fn is_promoted(&self, alpha: f64) -> bool {
        !self.refuted && self.trials > 0 && self.sum_e2 < self.sum_r2 && self.log_e >= -alpha.ln()
    }
}

#[derive(Default, Clone)]
struct Basis {
    reference_ms: i64,
    cut: u64,
    price: f64,
    reference: f64,
    reference_error: f64,
    error: f64,
    trials: u64,
    eproc: EProcess,
}

/// For a quiet predictor m=0, the relative score is zero and its
/// squared loss equals the reference loss. Keep that common increment
/// once per publisher, including the number of nonzero trials.
#[derive(Default, Clone, Copy)]
struct Quiet {
    count: u64,
    loss: f64,
}
impl Quiet {
    fn note(&mut self, r: f64) {
        let square = r * r;
        if square > 0.0 && square.is_finite() {
            self.loss += square;
            self.count += 1;
        }
    }
}

/// Allocate the error budget once, before the first scored observation.
/// Book retirement and stream resets never recycle this hypothesis number.
#[derive(Clone)]
struct Coherence {
    prefix: Quiet,
    book: f64,
    available: bool,
    alpha: f64,
    last_ms: i64,
    cut: u64,
    last_spot: f64,
    last_ratio: f64,
    eproc: EProcess,
}

impl Coherence {
    fn catch_up(&mut self, prior: Quiet, spot: f64) {
        if !self.available {
            return;
        }
        let loss = prior.loss - self.prefix.loss;
        self.eproc.trials += prior.count - self.prefix.count;
        self.eproc.sum_r2 += loss;
        self.eproc.sum_e2 += loss;
        self.last_spot = spot;
        self.prefix = prior;
    }

    fn is_promoted(&self) -> bool {
        self.eproc.is_promoted(self.alpha)
    }

    fn as_basis(&self) -> Basis {
        let n = f(self.eproc.trials.max(1));
        Basis {
            reference_ms: self.last_ms,
            cut: self.cut,
            price: self.last_ratio,
            reference: self.last_spot,
            reference_error: self.eproc.sum_r2 / n,
            error: self.eproc.sum_e2 / n,
            trials: self.eproc.trials,
            eproc: self.eproc.clone(),
        }
    }
}

/// Declaration-derived metadata catalog wrapped in `Arc` so `Head::snapshot` and
/// `evidence.obs.clone()` are O(1) zero-copy on 160k+ listing universes.
#[derive(Default, Clone)]
struct Catalog {
    book_meta: BTreeMap<Key, BookMeta>,
    series_aliases: BTreeMap<Vec<u8>, (String, String)>,
    origins_of_key: BTreeMap<Key, BTreeSet<String>>,
    price_books: BTreeSet<(String, Key)>,
    by_base: BTreeMap<String, BTreeSet<(String, Key)>>,
    by_direct_series: BTreeMap<Vec<u8>, BTreeSet<(String, Key)>>,
}

#[derive(Clone)]
pub(super) struct Public {
    commitment: Commitment,
    catalog: Arc<Catalog>,
    pub(super) discontinuity: u64,
    pub(super) aliases: super::maintenance::Signals<Vec<u8>>,
    pub(super) leads: super::maintenance::Signals,
    indexed: bool,
    risk: f64,
    nominations: u64,
    responses: BTreeMap<Series, Arc<response::Responses>>,
    // Includes dormant studies and pending response trials. A publisher
    // correction may leave a conservative entry until book retirement.
    readers: BTreeMap<Book, BTreeSet<Series>>,
    network: response::Network,
    updates: BTreeMap<u128, (String, Key)>,
    latest: HashMap<Book, u128>,
    generation: u128,
    basis: BTreeMap<(Series, String, Key), Basis>,
    // Only promoted edges participate in price, surface and guard walks.
    coherence: BTreeMap<LeadId, Coherence>,
    studies: BTreeMap<LeadId, Coherence>,
    study_readers: HashMap<Book, BTreeSet<Series>>,
    study_edits: BTreeMap<Series, BTreeSet<Book>>,
    quiet: BTreeMap<Series, Quiet>,
    last_discovery: BTreeMap<Series, (i64, f64, u128)>,
    vintages: Vintages,
}

type LeadId = (Series, String, Key);

fn lead_id(tag: &[u8], (series, origin, key): &LeadId) -> Hash {
    let mut h = identity(tag, series);
    for part in [origin.as_bytes(), &key.0, &key.1] {
        h.update(super::count(part.len()).to_le_bytes());
        h.update(part);
    }
    h.finalize().into()
}

fn basis_value(b: &Basis) -> Hash {
    let mut h = Sha256::new();
    h.update(b.cut.to_le_bytes());
    h.update(b.reference_ms.to_le_bytes());
    for x in [b.price, b.reference, b.reference_error, b.error] {
        h.update(x.to_le_bytes());
    }
    h.update(b.trials.to_le_bytes());
    h.finalize().into()
}

fn coherence_value(c: &Coherence) -> Hash {
    let mut h = Sha256::new();
    h.update(c.cut.to_le_bytes());
    h.update(c.last_ms.to_le_bytes());
    h.update(c.last_ratio.to_le_bytes());
    h.update(c.eproc.trials.to_le_bytes());
    h.update(c.eproc.sum_r2.to_le_bytes());
    h.update(c.eproc.sum_e2.to_le_bytes());
    h.finalize().into()
}

// Both discovery mechanisms spend from the same summable sequence.
fn allocate(risk: f64, nominations: &mut u64) -> Result<f64, String> {
    let alpha = risk / super::fk(*nominations);
    *nominations = nominations
        .checked_add(1)
        .ok_or("observation hypothesis count overflow")?;
    Ok(alpha)
}

impl Default for Public {
    fn default() -> Self {
        Self::new(0.0)
    }
}

impl Public {
    pub(super) fn new(risk: f64) -> Self {
        Self {
            commitment: Default::default(),
            catalog: Arc::default(),
            discontinuity: 0,
            aliases: Default::default(),
            leads: Default::default(),
            indexed: false,
            risk,
            nominations: 0,
            responses: BTreeMap::new(),
            readers: BTreeMap::new(),
            network: Default::default(),
            updates: BTreeMap::new(),
            latest: HashMap::new(),
            generation: 0,
            basis: BTreeMap::new(),
            coherence: BTreeMap::new(),
            studies: Default::default(),
            study_readers: Default::default(),
            study_edits: Default::default(),
            quiet: Default::default(),
            last_discovery: BTreeMap::new(),
            vintages: Default::default(),
        }
    }

    // Only promoted responses and active basis rows enter pricing.
    // In-flight labels and dormant hypotheses stay on the ordered writer.
    pub(super) fn pricing_snapshot(&self) -> Self {
        Self {
            commitment: self.commitment.clone(),
            catalog: self.catalog.clone(),
            discontinuity: self.discontinuity,
            aliases: self.aliases.clone(),
            leads: self.leads.clone(),
            nominations: self.nominations,
            responses: self
                .responses
                .iter()
                .filter_map(|(series, state)| {
                    state.pricing_snapshot().map(|live| (series.clone(), Arc::new(live)))
                })
                .collect(),
            network: self.pricing_network(),
            basis: self.basis.clone(),
            coherence: self.coherence.clone(),
            ..Self::new(self.risk)
        }
    }

    pub(super) fn index_book(&mut self, origin: &str, key: &Key) {
        self.index((origin.to_owned(), key.clone()));
    }

    pub(super) fn index(&mut self, entry: Book) {
        // One live position per book. Each series reads just the changes
        // since its previous publication, regardless of elapsed wall time.
        self.generation += 1;
        // Transfer this receipt's owned identity straight to the update
        // queue. Only the first observation needs another key for lookup.
        let previous = match self.latest.get_mut(&entry) {
            Some(slot) => {
                let old = std::mem::replace(slot, self.generation);
                self.updates.remove(&old);
                Some(old)
            }
            None => {
                self.latest.insert(entry.clone(), self.generation);
                None
            }
        };
        // A study consumes its pending book only at discovery. Keep every
        // generation for pricing and provenance, but wake each reader once
        // between its reads. The shared vintage rules out all reads at once.
        if previous.is_none_or(|old| old <= self.vintages.through) {
            for target in self.study_readers.get(&entry).into_iter().flatten() {
                if previous.zip(self.last_discovery.get(target))
                    .is_some_and(|(old, (_, _, seen))| old > *seen)
                {
                    continue;
                }
                self.study_edits
                    .entry(target.clone())
                    .or_default()
                    .insert(entry.clone());
            }
        }
        if previous.is_some() || self.catalog.price_books.contains(&entry) {
            self.updates.insert(self.generation, entry);
            return;
        }
        self.updates.insert(self.generation, entry.clone());
        let (origin, key) = &entry;
        let cat = Arc::make_mut(&mut self.catalog);
        cat.price_books.insert(entry.clone());
        cat.origins_of_key
            .entry(key.clone())
            .or_default()
            .insert(origin.to_owned());
        if let Some(meta) = cat.book_meta.get(key) {
            if let Some(base) = &meta.base {
                cat.by_base
                    .entry(base.clone())
                    .or_default()
                    .insert(entry.clone());
            }
            if let Some(direct) = &meta.direct_series {
                cat.by_direct_series
                    .entry(direct.clone())
                    .or_default()
                    .insert(entry);
            }
        }
    }

    pub(super) fn declare_listing(
        &mut self,
        listing: &Agreement,
        params: &[Param],
        has_legs: bool,
    ) {
        let key = scoped_key(listing.id());
        let meta = extract_book_meta(params, has_legs);
        let cat = Arc::make_mut(&mut self.catalog);
        if let (Some(idx), Some(sym)) = (
            param_text(params, b"index_symbol"),
            param_text(params, b"asset_symbol").or_else(|| param_text(params, b"base_currency")),
        ) {
            let ccy = match param_text(params, b"asset_price_currency")
                .or_else(|| param_text(params, b"quote_currency"))
            {
                Some(c) => c.to_ascii_uppercase(),
                None => String::new(),
            };
            let alias = idx.to_ascii_lowercase().into_bytes();
            let pair = (sym.to_ascii_uppercase(), ccy);
            if cat.series_aliases.get(&alias) != Some(&pair) {
                self.aliases.record(&alias);
                cat.series_aliases.insert(alias, pair);
            }
        }
        if cat.book_meta.get(&key) == Some(&meta) {
            return;
        }
        let Some(origins) = cat.origins_of_key.remove(&key) else {
            cat.book_meta.insert(key, meta);
            return;
        };
        for origin in &origins {
            self.remove_book(&(origin.clone(), key.clone()));
        }
        Arc::make_mut(&mut self.catalog).book_meta.insert(key.clone(), meta);
        for origin in origins {
            self.index_book(&origin, &key);
        }
    }

    fn remove_book(&mut self, book: &Book) {
        if let Some(version) = self.latest.remove(book) {
            self.updates.remove(&version);
        }
        for target in self.study_readers.remove(book).into_iter().flatten() {
            if let Some(edits) = self.study_edits.get_mut(&target) {
                edits.remove(book);
            }
        }
        self.vintages.history.remove(book);
        if let Some(version) = self.vintages.movement.remove(book) {
            self.vintages.moved.remove(&version);
        }
        let source = Source::Book(book.0.clone(), book.1.clone());
        for series in self.readers.remove(book).into_iter().flatten() {
            let id = (series.clone(), book.0.clone(), book.1.clone());
            if let Some(responses) = self.responses.get_mut(&series) {
                if Arc::make_mut(responses).retire(&series, &source, &mut self.commitment) {
                    self.leads.record(&series);
                }
            }
            if let Some(basis) = self.basis.remove(&id) {
                self.leads.record(&series);
                if !basis.eproc.refuted {
                    self.commitment.set(lead_id(b"basis", &id), None);
                }
            }
            self.studies.remove(&id);
            if let Some(coherence) = self.coherence.remove(&id) {
                self.leads.record(&series);
                if coherence.is_promoted() {
                    self.commitment.set(lead_id(b"coherence", &id), None);
                }
            }
        }
        if !self.catalog.price_books.contains(book) {
            return;
        }
        let cat = Arc::make_mut(&mut self.catalog);
        cat.price_books.remove(book);
        if let Some(origins) = cat.origins_of_key.get_mut(&book.1) {
            origins.remove(&book.0);
            if origins.is_empty() {
                cat.origins_of_key.remove(&book.1);
            }
        }
        if let Some(meta) = cat.book_meta.get(&book.1) {
            if let Some(set) = meta.base.as_ref().and_then(|base| cat.by_base.get_mut(base)) {
                set.remove(book);
            }
            if let Some(set) = meta
                .direct_series
                .as_ref()
                .and_then(|id| cat.by_direct_series.get_mut(id))
            {
                set.remove(book);
            }
        }
    }

    pub(super) fn reset_basis(&mut self) {
        self.discontinuity += 1;
        self.commitment = Commitment::default();
        self.basis.clear();
        self.coherence.clear();
        self.studies.clear();
        self.study_readers.clear();
        self.study_edits.clear();
        self.quiet.clear();
        self.responses.clear();
        self.readers.clear();
        self.network = Default::default();
        self.latest.clear();
        self.updates.clear();
        self.last_discovery.clear();
        self.vintages = Default::default();
    }

    pub(super) fn retire(
        &mut self,
        anchors: &mut Anchors,
        origin: &str,
        listing: Option<&Agreement>,
    ) {
        if let Some(listing) = listing {
            let book = (origin.to_owned(), scoped_key(listing.id()));
            anchors.0.remove(&book);
            self.remove_book(&book);
            return;
        }
        // Anchors may lack an indexed book with no usable midpoint.
        let start = (origin.to_owned(), Key::default());
        let books: BTreeSet<_> = self.catalog.price_books.range(start.clone()..)
            .take_while(|(who, _)| who == origin)
            .chain(anchors.0.range(start..).map(|(book, _)| book)
                .take_while(|(who, _)| who == origin))
            .cloned()
            .collect();
        for book in books {
            anchors.0.remove(&book);
            self.remove_book(&book);
        }
    }

    pub(super) fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"semarb:observation-public:v7");
        h.update(self.nominations.to_le_bytes());
        h.update(self.commitment.root());
        h.finalize().into()
    }

    pub(super) fn rebuild_commitment(&self) -> Commitment {
        let mut cold = Commitment::default();
        for (id, c) in self.coherence.iter().rev() {
            if c.is_promoted() {
                cold.set(lead_id(b"coherence", id), Some(coherence_value(c)));
            }
        }
        for (id, b) in self.basis.iter().rev() {
            if !b.eproc.refuted {
                cold.set(lead_id(b"basis", id), Some(basis_value(b)));
            }
        }
        for (series, responses) in &self.responses {
            responses.commit(series, &mut cold);
        }
        cold
    }

    #[cfg(test)]
    pub(super) fn check_commitment(&self) {
        assert_eq!(self.rebuild_commitment().root(), self.commitment.root());
    }

    pub(super) fn restore(&mut self) -> std::io::Result<()> {
        self.commitment = self.rebuild_commitment();
        for (series, origin, key) in self.studies.keys().chain(self.coherence.keys()) {
            let book = (origin.clone(), key.clone());
            if self.last_discovery.get(series).is_some_and(|(_, _, seen)| {
                self.latest.get(&book).is_some_and(|version| version > seen)
            }) {
                self.study_edits
                    .entry(series.clone())
                    .or_default()
                    .insert(book.clone());
            }
            self.study_readers
                .entry(book)
                .or_default()
                .insert(series.clone());
        }
        for (book, &version) in &self.vintages.movement {
            let history = self.vintages.history.get(book)
                .ok_or_else(super::checkpoint::malformed)?;
            if history.last_key_value().is_none_or(|(&last, _)| last < version)
                || self.vintages.moved.insert(version, Movement::new(book, history)).is_some()
            {
                return Err(super::checkpoint::malformed());
            }
        }
        for (book, &version) in &self.latest {
            self.updates.insert(version, book.clone());
        }
        Ok(())
    }

    fn declared_books_for(
        &self,
        series: &Series,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Vec<(String, Key)> {
        let mut out = BTreeSet::new();
        let id_lower = series.id.to_ascii_lowercase();
        if let Some(direct) = self.catalog.by_direct_series.get(&id_lower) {
            out.extend(direct.iter().cloned());
        }
        if let Some((base, quote)) = series_coordinate(series, units, &self.catalog.series_aliases)
        {
            if let Some(matched) = self.catalog.by_base.get(&base) {
                out.extend(
                    matched
                        .iter()
                        .filter(|(_, key)| {
                            self.catalog
                                .book_meta
                                .get(key)
                                .is_some_and(|m| m.asset_pair && m.quote.as_ref() == Some(&quote))
                        })
                        .cloned(),
                );
            }
        }
        out.into_iter().collect()
    }

    /// Whether the listing `key` names is indexed.
    pub(super) fn indexes(&self, key: &Key) -> bool {
        self.catalog.book_meta.contains_key(key)
    }

    /// Index every listing and book `view` holds that this does not: at the first record, and
    /// for a reader that crossed receipts without taking their declarations.
    pub(super) fn reindex(&mut self, view: &Folded) {
        self.indexed = true;
        for listing in view.resolved_listings() {
            let key = scoped_key(listing.agreement.id());
            if !self.catalog.book_meta.contains_key(&key) {
                self.declare_listing(&listing.agreement, &listing.params, !listing.legs.is_empty());
            }
        }
        for cell in view.market.cells() {
            let key = scoped_key(cell.listing.id());
            self.index_book(&cell.origin, &key);
        }
    }

    /// Anchor declared and empirically coherent leading books at the instant a
    /// benchmark becomes usable. Future book changes predict the next publication
    /// through log returns, invariant to quote currencies and contract multipliers.
    pub(super) fn record(
        &mut self,
        view: &Folded,
        events: &[Event],
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Result<(), String> {
        if !self.indexed {
            self.reindex(view);
        }
        for event in events {
            if let Event::ListingDeclared {
                listing,
                params,
                legs,
                ..
            } = event
            {
                self.declare_listing(listing, params, !legs.is_empty());
            } else if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                let key = scoped_key(listing.id());
                self.index_book(origin, &key);
            }
        }
        self.record_at(
            |(origin, key)| {
                let id = Agreement::of(Scoped::of(&key.0, &key.1));
                let t = touch(view, origin, &id)?;
                // classified(wire_fact): arithmetic midpoint coefficient
                let half = 0.5_f64;
                (t.bid > 0.0).then_some(Midpoint {
                    value: (t.bid + t.ask) * half,
                    cut: t.cut,
                    wall_ns: t.wall_ns,
                    monotonic_ns: t.monotonic_ns,
                    at_ms: None,
                })
            },
            events,
            cut,
            stamp,
            paths,
            units,
        )
    }

    pub(super) fn publication(
        &mut self,
        anchors: &Anchors,
        event: &Event,
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Result<(), String> {
        self.record_at(
            |book| anchors.0.get(book).copied(),
            std::slice::from_ref(event),
            cut,
            stamp,
            paths,
            units,
        )
    }

    fn record_at(
        &mut self,
        midpoint: impl Fn(&Book) -> Option<Midpoint>,
        events: &[Event],
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Result<(), String> {
        // classified(wire_fact): nanoseconds in a millisecond
        let ns_per_ms = 1_000_000_i128;
        let risk = self.risk;
        for event in events {
            let Event::StreamTick {
                party,
                quantity,
                valid_at: Some(at),
                value,
                unit,
                ..
            } = event
            else {
                continue;
            };
            if party.id().registry() != super::PUBLISHER
                || party.id().code() != quantity.id().registry()
            {
                continue;
            }
            let series = Series {
                publisher: scoped_key(party.id()),
                id: quantity.id().code().to_vec(),
            };
            let at_ms = i64::try_from(instant_ns(at)?.div_euclid(ns_per_ms))
                .map_err(|_| "publisher clock overflow")?;
            let spot = q_f64(&unit.quantity(value));
            let Some(path) = paths.get(&series) else {
                continue;
            };
            // Revisions of either training inputs or labels invalidate
            // the learned response. A fresh fit spends a new risk share.
            if path.disputed.contains(&at_ms)
                || units.get(&series).is_some_and(|original| {
                    original.numerator() != unit.numerator()
                        || original.denominator() != unit.denominator()
                })
            {
                self.invalidate_publisher(&series);
                continue;
            }
            if spot <= 0.0 || !spot.is_finite() {
                self.invalidate_publisher(&series);
                continue;
            }
            // Layer A: Tick-0 declared metadata links with continuous prospective e-process accountability.
            let declared = self.declared_books_for(&series, units);
            let mut declared_set = BTreeSet::new();
            for book in declared {
                declared_set.insert(book.clone());
                let Some(t) = midpoint(&book) else {
                    continue;
                };
                let (origin, key) = book;
                if t.cut >= cut || t.wall_ns > stamp.wall_ns || t.value <= 0.0 {
                    continue;
                }
                self.readers
                    .entry((origin.clone(), key.clone()))
                    .or_default()
                    .insert(series.clone());
                let id = (series.clone(), origin, key);
                let basis = self.basis.entry(id.clone()).or_default();
                if basis.cut != 0 && basis.reference_ms >= at_ms {
                    continue;
                }
                let was_live = !basis.eproc.refuted;
                let ratio = t.value / spot;
                if basis.price > 0.0 {
                    let residual = (ratio / basis.price).ln();
                    let unchanged = (spot / basis.reference).ln();
                    let book_move = residual + unchanged;
                    basis.trials += 1;
                    basis.reference_error +=
                        (unchanged * unchanged - basis.reference_error) / f(basis.trials);
                    basis.error += (residual * residual - basis.error) / f(basis.trials);
                    basis.eproc.update(unchanged, book_move, risk);
                }
                basis.reference_ms = at_ms;
                basis.reference = spot;
                basis.price = ratio;
                basis.cut = t.cut;
                if was_live {
                    self.commitment.set(
                        lead_id(b"basis", &id),
                        (!basis.eproc.refuted).then(|| basis_value(basis)),
                    );
                }
            }
            // A nominating return contributes zero wealth. All later
            // publications score an existing hypothesis, even on quiet books.
            let prev_disc = self.last_discovery.get(&series).copied();
            if prev_disc.is_none_or(|(ms, ..)| ms < at_ms) {
                self.last_discovery
                    .insert(series.clone(), (at_ms, spot, self.generation));
                let r_series = prev_disc.map(|(_, ps, _)| (spot / ps).ln());
                let clock = self.quiet.entry(series.clone()).or_default();
                let prior_clock = *clock;
                if let Some(r) = r_series {
                    clock.note(r);
                }
                let current_clock = *clock;
                let mut candidates = BTreeMap::new();
                // A published basis needs a new anchor. Unpublished studies
                // wake only on an input change and catch up in constant time.
                let start = (series.clone(), String::new(), (Vec::new(), Vec::new()));
                for ((_, origin, key), coh) in self
                    .coherence
                    .range(start..)
                    .take_while(|((s, ..), _)| s == &series)
                {
                    if !coh.eproc.refuted {
                        candidates.insert((origin.clone(), key.clone()), None);
                    }
                }
                let first_change = match prev_disc {
                    Some((_, _, last)) => last + 1,
                    None => self.generation + 1,
                };
                self.vintages
                    .freeze(self.generation, &self.updates, &midpoint);
                let responses = Arc::make_mut(self.responses.entry(series.clone()).or_default());
                let anchor = response::Anchor {
                    cut,
                    stamp,
                    at_ms,
                    spot,
                };
                let prior = responses.resolve(&series, anchor, path, &mut self.commitment);
                let publication = anchor.point();
                responses.observe(
                    &Source::Publication,
                    Some(publication),
                    prior.map(|a| (a.point(), a)),
                    || allocate(risk, &mut self.nominations),
                )?;
                // Spending order follows the latest receipt, even when a
                // later restatement supersedes the price-changing receipt.
                let mut movements: Vec<_> = self
                    .vintages
                    .moved
                    .range(first_change..)
                    .map(|(_, movement)| {
                        let (&version, &point) =
                            movement.history.last_key_value().expect("frozen book");
                        (version, point, movement)
                    })
                    .collect();
                movements.sort_unstable_by_key(|(version, ..)| *version);
                // Existing studies must score even a flat return, an
                // availability transition, or a newer equal-price cut.
                for book in self.study_edits.remove(&series).into_iter().flatten() {
                    if !declared_set.contains(&book) {
                        let source = self.vintages.at(&book, self.generation);
                        candidates.insert(book, Some((source, false)));
                    }
                }
                for (_, source, movement) in movements {
                    let pair = &movement.book;
                    let before = prior.zip(prev_disc).and_then(|(a, (_, _, generation))| {
                        movement.history.range(..=generation).next_back()
                            .and_then(|(_, point)| point.map(|p| (p, a)))
                    });
                    let observation = responses.observe(
                        &movement.source,
                        source,
                        before,
                        || allocate(risk, &mut self.nominations),
                    );
                    // An existing response slot already has a retirement
                    // edge. A failed issue can still have created a slot.
                    if matches!(observation, Ok(Some((_, false))) | Err(_)) {
                        self.readers.entry(pair.clone()).or_default().insert(series.clone());
                    }
                    // Existing studies already have a direct wake above.
                    // Only an eligible return can nominate another one.
                    if let (Some((previous, _)), Some(point), Some(r)) =
                        (observation?, source, r_series)
                    {
                        // The response already proved both prices positive
                        // and causal. Do the nomination test once, deferring
                        // risk spending to the canonical candidate order.
                        let error = (point.value / previous).ln() - r;
                        if error * error < r * r && !declared_set.contains(pair) {
                            candidates.insert(pair.clone(), Some((source, true)));
                        }
                    }
                }
                self.vintages
                    .advance(prev_disc.map(|(_, _, version)| version));
                responses.commit(&series, &mut self.commitment);
                self.propagate(&series, anchor)?;
                for (book, change) in candidates {
                    let (source, nominated) = match change {
                        Some(row) => row,
                        None => (midpoint(&book), false),
                    };
                    let coh_key = (series.clone(), book.0, book.1);
                    let source = source
                        .filter(|t| t.cut < cut && t.wall_ns <= stamp.wall_ns && t.value > 0.0);
                    let live = self.coherence.remove(&coh_key);
                    let was_live = live.is_some();
                    if let Some(mut coh) = live.or_else(|| self.studies.remove(&coh_key)) {
                        if !coh.eproc.refuted {
                            if let Some((_, prior_spot, _)) = prev_disc {
                                coh.catch_up(prior_clock, prior_spot);
                            }
                            coh.available = source.is_some();
                            if let Some(t) = source {
                                let r = (spot / coh.last_spot).ln();
                                let movement = (t.value / coh.book).ln();
                                coh.eproc.update(r, movement, coh.alpha);
                                coh.last_ms = at_ms;
                                coh.cut = t.cut;
                                coh.book = t.value;
                                coh.last_spot = spot;
                                coh.last_ratio = t.value / spot;
                                coh.prefix = current_clock;
                            }
                        }
                        let promoted = coh.available && coh.is_promoted();
                        if promoted || was_live {
                            self.commitment.set(
                                lead_id(b"coherence", &coh_key),
                                promoted.then(|| coherence_value(&coh)),
                            );
                        }
                        if promoted {
                            self.coherence.insert(coh_key, coh);
                        } else {
                            self.studies.insert(coh_key, coh);
                        }
                    } else if let (true, Some(t)) = (nominated, source) {
                        let ratio = t.value / spot;
                        let alpha = allocate(risk, &mut self.nominations)?;
                        self.study_readers
                            .entry((coh_key.1.clone(), coh_key.2.clone()))
                            .or_default()
                            .insert(series.clone());
                        self.studies.insert(
                            coh_key,
                            Coherence {
                                alpha,
                                prefix: current_clock,
                                book: t.value,
                                available: true,
                                last_ms: at_ms,
                                cut: t.cut,
                                last_spot: spot,
                                last_ratio: ratio,
                                eproc: EProcess::default(),
                            },
                        );
                    }
                }
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn at<'a>(
        &'a self,
        view: &'a Folded,
        units: &'a BTreeMap<Series, UnitSpec>,
    ) -> Market<'a> {
        let mut surfaces = Surfaces::default();
        let sources = view
            .market
            .stream_ticks()
            .keys()
            .map(|(p, q, _)| (p.clone(), q.clone()))
            .collect();
        surfaces.update(view, &sources, &BTreeSet::new());
        self.indexed_market(view, units, Arc::new(surfaces))
    }

    pub(super) fn indexed_market<'a>(
        &'a self,
        view: &'a dyn super::Source,
        units: &'a BTreeMap<Series, UnitSpec>,
        surfaces: Arc<Surfaces>,
    ) -> Market<'a> {
        Market {
            view,
            public: self,
            units,
            surfaces,
            leads: std::cell::RefCell::default(),
            bases: Default::default(),
        }
    }
}

type LeadKey = (Series, i64, u64, (i64, i64), u64, bool);

pub(super) struct Market<'a> {
    pub(super) view: &'a dyn super::Source,
    public: &'a Public,
    units: &'a BTreeMap<Series, UnitSpec>,
    surfaces: Arc<Surfaces>,
    leads: std::cell::RefCell<BTreeMap<LeadKey, Lead>>,
    bases: std::cell::RefCell<BTreeMap<(Series, i64, u64), BasisPool>>,
}

struct BasisPool {
    lead: Lead,
    lower: f64,
    upper: f64,
    weight: f64,
}

#[derive(Default, Clone)]
struct Lead {
    mean: Option<(f64, f64)>,
    engines: BTreeSet<String>,
    guards: Vec<QuoteGuard>,
}

#[derive(Default)]
pub(super) struct Price {
    time_weighted: bool,
    pub model: Option<Lognormal>,
    pub engines: BTreeSet<String>,
    pub guards: Vec<QuoteGuard>,
}

impl Market<'_> {
    pub(super) fn lead_inputs(&self, series: &Series) -> BTreeSet<(String, Key)> {
        let start = (series.clone(), String::new(), (Vec::new(), Vec::new()));
        let declared = self
            .public
            .basis
            .range(start.clone()..)
            .take_while(|((s, ..), _)| s == series)
            .filter(|(_, b)| !b.eproc.refuted)
            .map(|((_, o, k), _)| (o.clone(), k.clone()));
        let learned = self
            .public
            .coherence
            .range(start..)
            .take_while(|((s, ..), _)| s == series)
            .filter(|(_, c)| c.is_promoted())
            .map(|((_, o, k), _)| (o.clone(), k.clone()));
        let predictive = self
            .public
            .responses
            .get(series)
            .into_iter()
            .flat_map(|responses| {
                responses
                    .promoted()
                    .filter_map(|(_, source, _)| match source {
                        Source::Publication | Source::Stream(_) => None,
                        Source::Book(origin, key) => Some((origin.clone(), key.clone())),
                    })
            });
        declared.chain(learned).chain(predictive).collect()
    }

    pub(super) fn resolve_surface_pair(&self, target: &Series) -> Option<(String, String)> {
        if let Some(pair) =
            series_coordinate(target, self.units, &self.public.catalog.series_aliases)
        {
            return Some(pair);
        }
        // Transitive equivariance: if an empirically promoted predictor book declares a base
        // currency, inherit that base for options IV lookup (zero ticker-string guessing).
        let counter = unit_counter(self.units, target)?;
        let start = (target.clone(), String::new(), (Vec::new(), Vec::new()));
        for ((_, _, key), coh) in self
            .public
            .coherence
            .range(start..)
            .take_while(|((s, ..), _)| s == target)
        {
            if !coh.is_promoted() {
                continue;
            }
            if let Some(base) = self
                .public
                .catalog
                .book_meta
                .get(key)
                .and_then(|m| m.base.clone())
            {
                return Some((base, counter));
            }
        }
        None
    }

    fn quote_asset_of(&self, key: &Key) -> Option<String> {
        self.public
            .catalog
            .book_meta
            .get(key)
            .and_then(|m| m.quote.clone())
    }

    pub(super) fn iv_band(
        &self,
        series: &Series,
        law: &Law,
        levels: (f64, f64),
    ) -> Option<((f64, f64), Vec<QuoteGuard>)> {
        let (base, counter) = self.resolve_surface_pair(series)?;
        let mut band: Option<(f64, f64)> = None;
        let mut guards = Vec::new();
        for (i, level) in [levels.0, levels.1].into_iter().enumerate() {
            if i > 0 && level == levels.0 {
                continue;
            }
            let Some(iv) = self.surfaces.at(&base, &counter, law, level) else {
                continue;
            };
            band = Some(match band {
                None => iv.variance,
                Some((lo, hi)) => (lo.min(iv.variance.0), hi.max(iv.variance.1)),
            });
            for g in iv.guards {
                if !guards.contains(&g) {
                    guards.push(g);
                }
            }
        }
        band.map(|b| (b, guards))
    }

    pub(super) fn condition(
        &self,
        series: &Series,
        calibrated: &mut super::Calibrated,
        knots: &[exact::num::Q],
    ) -> Result<(BTreeSet<String>, Vec<QuoteGuard>), super::Refusal> {
        let mut engines = BTreeSet::new();
        let mut guards = Vec::new();
        let law = &calibrated.law;
        if law.n_observed == law.n_window {
            return Ok((engines, guards));
        }
        for k in knots {
            for strict in [true, false] {
                let (cut, tie) = law.boundary_tie(k, strict)?;
                if calibrated.statistic.crossed(&cut, tie).is_some() {
                    continue;
                }
                let c = q_f64(&cut);
                if calibrated.market.contains_key(&c.to_bits()) {
                    continue;
                }
                let levels = calibrated.statistic.thresholds(law, c)?;
                let price = self.price(series, law, levels);
                calibrated.time_weighted |= price.time_weighted;
                if let Some(model) = price.model {
                    calibrated.market.insert(c.to_bits(), model);
                    engines.extend(price.engines);
                    for guard in price.guards {
                        if !guards.contains(&guard) {
                            guards.push(guard);
                        }
                    }
                }
            }
        }
        Ok((engines, guards))
    }

    pub(super) fn price(&self, series: &Series, law: &Law, levels: (f64, f64)) -> Price {
        let mut out = Price::default();
        if law.n_window == law.n_observed {
            return out;
        }
        let mut variance = (law.s2_lo, law.s2_hi);
        if let Some((iv, guards)) = self.iv_band(series, law, levels) {
            out.guards.extend(guards);
            out.engines.insert("options surface".into());
            // Horizon-weighted convex variance combination: short horizons trust live local
            // realized variance; longer horizons transition smoothly to term-matched IV.
            if !law.realized_variance {
                variance = iv;
            } else {
                out.time_weighted = true;
                let span = law.history_seconds.max(0.0);
                let denom = span + law.exposure_seconds.max(0.0);
                let w_rv = if denom > 0.0 { span / denom } else { 0.0 };
                let w_iv = 1.0 - w_rv;
                variance = (
                    w_rv * variance.0 + w_iv * iv.0,
                    w_rv * variance.1 + w_iv * iv.1,
                );
            }
        }
        let key = (
            series.clone(),
            law.reference_ms,
            law.reference.to_bits(),
            law.program.window_bounds(),
            law.n_window - law.n_observed,
            law.program.trim == [0, 0] && law.program.running.is_none(),
        );
        let mut leads = self.leads.borrow_mut();
        let lead = leads.entry(key).or_insert_with(|| self.lead(series, law));
        out.engines.extend(lead.engines.iter().cloned());
        out.guards.extend(lead.guards.iter().cloned());
        if !out.engines.is_empty() {
            let mean = match lead.mean {
                Some(interval) => interval,
                None => (law.reference, law.reference),
            };
            let Ok(model) = Lognormal::new(mean, variance) else {
                return Price {
                    time_weighted: out.time_weighted,
                    ..Price::default()
                };
            };
            out.model = Some(model);
        }
        out
    }

    fn stream_guard(&self, series: &Series, source: Midpoint) -> Option<QuoteGuard> {
        let at = source.at_ms?;
        let q = (series.publisher.1.clone(), series.id.clone());
        let start = (series.publisher.clone(), q.clone(), String::new());
        let tick = self
            .view
            .stream_ticks()
            .range(start..)
            .take_while(|((p, k, _), _)| *p == series.publisher && *k == q)
            .map(|(_, tick)| tick)
            .find(|tick| {
                tick.cut == source.cut
                    && tick.stamp.wall_ns == source.wall_ns
                    && tick.stamp.monotonic_ns == source.monotonic_ns
                    && tick
                        .valid_at
                        .as_ref()
                        .is_some_and(|t| instant_ns(t) == Ok(i128::from(at) * 1_000_000))
            })?;
        let value = tick.unit.quantity(&tick.value);
        (q_f64(&value).to_bits() == source.value.to_bits()).then(|| QuoteGuard {
            source: GuardSource::Stream {
                party: tick.party.clone(),
                quantity: tick.quantity.clone(),
            },
            low: Some(value.clone()),
            high: Some(value),
        })
    }

    #[cfg(test)]
    pub(super) fn response_bounds(&self, series: &Series, law: &Law) -> Option<(f64, f64)> {
        self.lead(series, law).mean
    }

    fn basis_pool(&self, series: &Series, law: &Law) -> BasisPool {
        let series_counter = unit_counter(self.units, series);
        let mut out = Lead::default();
        let mut lower = 0.0;
        let mut upper = 0.0;
        let mut weight = 0.0;
        let mut seen = BTreeSet::new();
        let mut collect_basis = |origin: &str, key: &Key, b: &Basis, label: &str| {
            if b.eproc.refuted || !seen.insert((origin.to_owned(), key.clone())) {
                return;
            }
            let instrument = Agreement::of(Scoped::of(&key.0, &key.1));
            let Some(t) = touch(self.view, origin, &instrument) else {
                return;
            };
            if b.reference_ms != law.reference_ms
                || t.cut <= b.cut
                || t.bid <= 0.0
                || b.price <= 0.0
            {
                return;
            }
            let same_quote = match (&series_counter, self.quote_asset_of(key)) {
                (Some(c), Some(q)) => c == &q,
                _ => false,
            };
            // classified(estimated_band): one bp initial common-quote basis error,
            // three bps for distinct quote asset or cross-contract basis, updated by realized returns.
            let prior = if same_quote { 0.0001_f64 } else { 0.0003_f64 };
            let risk = prior.powi(2) + b.error * f(b.trials);
            let persistence = prior.powi(2) + b.reference_error * f(b.trials);
            let noise = (risk / (1.0 + f(b.trials))).sqrt();
            let half_spread = ((t.ask - t.bid) / (t.bid + t.ask)).max(0.0);
            let var = noise * noise + half_spread * half_spread;
            if !(var.is_finite() && var > 0.0) {
                return;
            }
            let w = persistence / (persistence + risk);
            let precision = 1.0 / var;
            lower += precision * (w * (t.bid / b.price * (-noise).exp() - law.reference));
            upper += precision * (w * (t.ask / b.price * noise.exp() - law.reference));
            weight += precision;
            out.guards.push(t.guard);
            out.engines.insert(format!("{origin} {label}"));
        };
        let start = (series.clone(), String::new(), (Vec::new(), Vec::new()));
        for ((_, origin, key), b) in self
            .public
            .basis
            .range(start.clone()..)
            .take_while(|((s, ..), _)| s == series)
        {
            collect_basis(origin, key, b, "lead");
        }
        for ((_, origin, key), coh) in self
            .public
            .coherence
            .range(start..)
            .take_while(|((s, ..), _)| s == series)
        {
            if coh.is_promoted() {
                let b = coh.as_basis();
                collect_basis(origin, key, &b, "empirical lead");
            }
        }
        BasisPool {
            lead: out,
            lower,
            upper,
            weight,
        }
    }

    fn lead(&self, series: &Series, law: &Law) -> Lead {
        let mut bases = self.bases.borrow_mut();
        let pool = bases
            .entry((series.clone(), law.reference_ms, law.reference.to_bits()))
            .or_insert_with(|| self.basis_pool(series, law));
        let mut out = pool.lead.clone();
        let (lower, upper, weight) = (pool.lower, pool.upper, pool.weight);
        // The book vintage that issued a forward signal is distinct
        // from the post-anchor updates used above. A new book supersedes
        // the issued input; never count the same price twice.
        let mut blocks = BTreeMap::<i64, (f64, f64, f64)>::new();
        let (start, end) = law.program.window_bounds();
        if let Some(responses) = self
            .public
            .responses
            .get(series)
            .filter(|_| law.program.trim == [0, 0] && law.program.running.is_none())
        {
            for (h, source, prediction) in responses.promoted() {
                let Some((first, last)) = response::block(law.reference_ms, h) else {
                    continue;
                };
                if first < start || last > end {
                    continue;
                }
                if prediction.reference_ms != law.reference_ms
                    || prediction.reference.to_bits() != law.reference.to_bits()
                {
                    continue;
                }
                let (spread, guard, engine) = match source {
                    Source::Publication => (0.0, None, String::from("publisher response")),
                    Source::Stream(other) => {
                        let Some(guard) = self.stream_guard(other, prediction.source) else {
                            continue;
                        };
                        (0.0, Some(guard), String::from("publisher lead"))
                    }
                    Source::Book(origin, key) => {
                        let instrument = Agreement::of(Scoped::of(&key.0, &key.1));
                        let Some(t) = touch(self.view, origin, &instrument) else {
                            continue;
                        };
                        if t.cut != prediction.source.cut || t.bid <= 0.0 {
                            continue;
                        }
                        let spread = prediction.slope.abs() * (t.ask - t.bid) / (t.ask + t.bid);
                        (
                            spread,
                            Some(t.guard),
                            format!("{origin} prospective response"),
                        )
                    }
                };
                let variance = prediction.residual + spread * spread;
                // Use the very log return frozen for prospective scoring.
                // Precision weights act only when pooling multiple sources.
                let movement = prediction.movement;
                let noise = variance.sqrt();
                let lo = law.reference * (movement - noise).exp_m1();
                let hi = law.reference * (movement + noise).exp_m1();
                let precision = 1.0 / (variance + prediction.baseline);
                if !lo.is_finite() || !hi.is_finite() || !precision.is_finite() {
                    continue;
                }
                let block = blocks.entry(h).or_default();
                block.0 += precision * lo;
                block.1 += precision * hi;
                block.2 += precision;
                if let Some(guard) = guard.filter(|g| !out.guards.contains(g)) {
                    out.guards.push(guard);
                }
                out.engines.insert(engine);
            }
        }
        // Pool within a block, then weight each block by its exact share
        // of the remaining arithmetic mean. Preserve the contemporaneous
        // basis on every uncovered sample.
        if weight > 0.0 || !blocks.is_empty() {
            let base = if weight > 0.0 {
                (lower / weight, upper / weight)
            } else {
                (0.0, 0.0)
            };
            let mut mean = (law.reference + base.0, law.reference + base.1);
            for (h, (lo, hi, w)) in blocks {
                let share = f((h / 2).max(1).unsigned_abs()) / f(law.n_window - law.n_observed);
                mean.0 += share * ((lower + lo) / (weight + w) - base.0);
                mean.1 += share * ((upper + hi) / (weight + w) - base.1);
            }
            out.mean = Some(mean);
        }
        out
    }
}

use super::checkpoint::{record, Store};
record!(BookMeta {
    base,
    quote,
    asset_pair,
    direct_series
});
record!(Catalog {
    book_meta,
    series_aliases,
    origins_of_key,
    price_books,
    by_base,
    by_direct_series
});
record!(Midpoint {
    at_ms,
    value,
    cut,
    wall_ns,
    monotonic_ns
});
record!(Vintages {through,readers,history,movement; derive moved});
record!(EProcess {
    trials,
    log_e,
    sum_x,
    sum_x2,
    sum_r2,
    sum_e2,
    refuted
});
record!(Basis {
    reference_ms,
    cut,
    price,
    reference,
    reference_error,
    error,
    trials,
    eproc
});
record!(Quiet { count, loss });
record!(Coherence {
    prefix,
    book,
    available,
    alpha,
    last_ms,
    cut,
    last_spot,
    last_ratio,
    eproc
});
record!(Public {
    catalog,discontinuity,indexed,risk,nominations,responses,readers,network,latest,
    generation,basis,coherence,studies,quiet,last_discovery,vintages
    ; derive commitment,aliases,leads,updates,study_readers,study_edits
});

// The hot index is queried by full identity. Version order comes only
// from updates. Keep the canonical book order on the checkpoint wire.
impl Store for HashMap<Book, u128> {
    fn save(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        let mut ordered: Vec<_> = self.iter().collect();
        ordered.sort_unstable_by_key(|(book, _)| *book);
        ordered.len().save(out)?;
        for (book, version) in ordered {
            book.save(out)?;
            version.save(out)?;
        }
        Ok(())
    }

    fn load(input: &mut impl std::io::Read) -> std::io::Result<Self> {
        Ok(BTreeMap::<Book, u128>::load(input)?.into_iter().collect())
    }
}

impl Store for Anchors {
    fn save(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        self.0.save(out)
    }
    fn load(input: &mut impl std::io::Read) -> std::io::Result<Self> {
        BTreeMap::load(input).map(Self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_retirement_matches_filtering_the_recorded_book_and_preserves_other_origins() {
        let snapshot = include_bytes!(
            "../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json"
        );
        let events = intake::declared_codecs()
            .unwrap()
            .decode("coinbase", "ws/advanced", "", 1, snapshot)
            .unwrap();
        let mut folded = Folded::default();
        for event in &events {
            folded.apply(1, view::Stamp { wall_ns: 1, monotonic_ns: 1 }, event);
        }
        let mut anchors = Anchors::new(Some(&folded.market));
        let ((origin, key), point) = anchors.0.first_key_value().unwrap();
        let origin = origin.clone();
        let key = key.clone();
        let listing = Agreement::of(Scoped::of(&key.0, &key.1));
        let peer = (format!("{origin}-peer"), key.clone());
        anchors.0.insert(peer.clone(), *point);
        let mut public = Public::default();
        anchors.index(&mut public);
        public.index_book(&origin, &key);
        public.vintages.freeze(public.generation, &public.updates, &|book| anchors.0.get(book).copied());
        assert!(public.vintages.moved.is_empty());
        let book = (origin.clone(), key.clone());
        let original = anchors.0[&book];
        public.vintages.advance(None);
        // Missing and recovered quotes change the candidate population.
        // A subsequent restatement must keep the transition visible to
        // a slower reader without nominating it for a current reader.
        for current in [None, Some(original), Some(original)] {
            public.index_book(&origin, &key);
            public
                .vintages
                .freeze(public.generation, &public.updates, &|_| current);
            assert_eq!(public.vintages.moved.len(), 1);
        }
        assert_eq!(public.vintages.movement[&book], public.generation - 1);
        // A newer unobserved receipt must survive checkpointing without
        // replacing the last frozen midpoint or changing its provenance.
        let frozen = public.clone();
        public.index_book(&origin, &key);
        let mut bytes = Vec::new();
        public.save(&mut bytes).unwrap();
        let mut attached = Public::load(&mut bytes.as_slice()).unwrap();
        attached.restore().unwrap();
        let mut broken = Public::load(&mut bytes.as_slice()).unwrap();
        broken.vintages.history.remove(&book);
        assert!(broken.restore().is_err());
        let observed = |state: &Public| {
            let (&change, entry) = state.vintages.moved.first_key_value().unwrap();
            assert_eq!(&entry.book, &book);
            assert!(entry.source == Source::Book(origin.clone(), key.clone()));
            let (&receipt, &point) = entry.history.last_key_value().unwrap();
            assert_eq!(change, state.vintages.movement[&book]);
            assert_eq!(point.map(|p| p.cut), state.vintages.at(&book, receipt).map(|p| p.cut));
            (change, receipt, point.map(|p| p.cut))
        };
        assert_eq!(observed(&attached), observed(&frozen));
        assert!(observed(&attached).1 < attached.latest[&book]);
        for state in [&mut public, &mut attached] {
            state.vintages.freeze(state.generation, &state.updates, &|_| None);
            assert_eq!(observed(state), (state.generation, state.generation, None));
        }
        assert_eq!(observed(&frozen).2, Some(original.cut));
        for listing in [Some(&listing), None] {
            let mut live = frozen.clone();
            let mut active = anchors.clone();
            let keep = |book: &Book| book.0 != origin || (listing.is_some() && book.1 != key);
            let mut expected = frozen.latest.clone();
            expected.retain(|book, _| keep(book));
            let mut changes = frozen.updates.clone();
            changes.retain(|_, book| keep(book));
            for _ in 0..2 {
                live.retire(&mut active, &origin, listing);
                assert!(live.vintages.moved.is_empty());
                assert!(live.vintages.movement.is_empty());
                assert_eq!(live.latest, expected);
                assert_eq!(live.updates, changes);
                let roster: BTreeSet<_> = expected.keys().collect();
                assert!(active.0.keys().eq(roster.iter().copied()));
                assert!(live.vintages.history.keys().eq(roster.iter().copied()));
                assert!(live.catalog.price_books.iter().eq(roster.iter().copied()));
                assert_eq!(live.catalog.origins_of_key[&key], BTreeSet::from([peer.0.clone()]));
                assert!(frozen.catalog.origins_of_key[&key].contains(&origin));
            }
            live.index_book(&origin, &key);
            assert!(live.latest[&(origin.clone(), key.clone())] > frozen.generation);
            assert_eq!(live.catalog.price_books, frozen.catalog.price_books);
        }
    }

    #[test]
    fn repeated_touches_preserve_the_pending_book_for_each_reader_across_restart() {
        let risk = crate::outcome::credal::source_risk(1);
        let mut head = super::super::Head::new(&risk);
        let book = ("coinbase".to_owned(), (b"coinbase product".to_vec(), b"BTC-USD".to_vec()));
        let rows = super::super::tests::rows();
        let spot = q_f64(&rows[0].value);
        let target = Series {
            publisher: (b"publisher".to_vec(), b"cf benchmarks".to_vec()),
            id: b"BRTI".to_vec(),
        };
        let public = &mut head.public;
        public.index_book(&book.0, &book.1);
        public.vintages.freeze(public.generation, &public.updates, &|_| None);
        public.vintages.advance(None);
        public.last_discovery.insert(target.clone(), (0, spot, public.generation));
        public.studies.insert((target.clone(), book.0.clone(), book.1.clone()), Coherence {
            prefix: Quiet::default(),
            alpha: q_f64(&risk),
            last_ms: 0,
            last_spot: spot,
            last_ratio: 1.0,
            book: spot,
            available: false,
            cut: 0,
            eproc: EProcess::default(),
        });
        public.restore().unwrap();
        let mut checkpoint = Vec::new();
        for (i, row) in rows.iter().take(4).enumerate() {
            let public = &mut head.public;
            public.index_book(&book.0, &book.1);
            let generation = public.generation;
            assert_eq!(public.latest[&book], generation);
            assert_eq!(public.updates.len(), 1);
            assert_eq!(public.study_edits[&target], BTreeSet::from([book.clone()]));
            checkpoint.clear();
            head.write_checkpoint(&mut checkpoint).unwrap();
            let restored = super::super::Head::read_checkpoint(&checkpoint[..]).unwrap();
            assert_eq!(head.public.study_edits, restored.public.study_edits);
            assert_eq!(head.public.updates, restored.public.updates);
            head = restored;
            let public = &mut head.public;
            if i == 1 {
                // A faster publisher freezes this book but the study still owes a read.
                public.vintages.freeze(generation, &public.updates, &|_| None);
            }
            if i == 2 {
                public.vintages.freeze(generation, &public.updates, &|_| None);
                public.vintages.advance(Some(public.last_discovery[&target].2));
                public.last_discovery.insert(target.clone(), (1, q_f64(&row.value), generation));
                public.study_edits.remove(&target);
            }
        }
        head.public.remove_book(&book);
        assert!(head.public.study_edits[&target].is_empty());
        head.public.index_book(&book.0, &book.1);
        assert!(head.public.study_edits[&target].is_empty());
    }

    #[test]
    fn recorded_small_returns_and_quiet_ticks_count_against_the_same_null() {
        let rows = super::super::tests::rows();
        let mut tracking = EProcess::default();
        let mut reversed = EProcess::default();
        let alpha = q_f64(&crate::outcome::credal::source_risk(1)) / super::super::fk(0);
        let prices: Vec<_> = rows.iter().map(|row| q_f64(&row.value)).collect();
        for pair in prices.windows(2) {
            let r = (pair[1] / pair[0]).ln();
            tracking.update(r, r, alpha);
            reversed.update(r, -r, alpha);
        }
        assert!(tracking.is_promoted(alpha));
        assert!(!reversed.is_promoted(alpha));
        let before = tracking.log_e;
        tracking.update(0.0, 0.001, alpha);
        assert!(tracking.log_e < before);
        let mut public = Public::new(alpha);
        public.nominations = tracking.trials;
        public.reset_basis();
        assert_eq!(public.nominations, tracking.trials);
    }

    #[test]
    fn publisher_cursors_share_quotes_and_expire_only_unreferenced_vintages() {
        let rows = super::super::tests::rows();
        let book = (String::from("observed"), (vec![], vec![]));
        let mut vintages = Vintages::default();
        let reads = std::cell::Cell::new(0);
        for i in 1..=4u128 {
            let updates = BTreeMap::from([(i, book.clone())]);
            let point = |_: &Book| {
                reads.set(reads.get() + 1);
                Some(Midpoint {
                    cut: u64::try_from(i).unwrap(),
                    wall_ns: 0,
                    monotonic_ns: 0,
                    at_ms: None,
                    value: q_f64(&rows[usize::try_from(i).unwrap()].value),
                })
            };
            vintages.freeze(i, &updates, &point);
            vintages.freeze(i, &updates, &point);
            if i == 1 {
                vintages.advance(None);
                vintages.advance(None);
            } else {
                if i < 4 {
                    assert_eq!(vintages.at(&book, 1).unwrap().cut, 1);
                }
                if i == 2 || i == 3 {
                    vintages.advance(Some(1));
                }
            }
        }
        assert_eq!(reads.get(), 4);
        assert!(vintages.at(&book, 1).is_none());
        assert_eq!(vintages.at(&book, 2).unwrap().cut, 2);
        assert_eq!(vintages.at(&book, 3).unwrap().cut, 3);
    }

    #[test]
    fn dormant_score_catches_up_exactly_on_recorded_returns() {
        let mut prefix = Quiet::default();
        let mut eager = EProcess::default();
        let rows = super::super::tests::rows();
        let alpha = q_f64(&crate::outcome::credal::source_risk(1));
        let mut study = Coherence {
            alpha,
            prefix,
            book: 1.0,
            available: true,
            last_ms: 0,
            cut: 0,
            last_spot: q_f64(&rows[0].value),
            last_ratio: 1.0,
            eproc: EProcess::default(),
        };
        let mut spot = study.last_spot;
        for row in &rows[1..] {
            let now = q_f64(&row.value);
            let r = (now / spot).ln();
            prefix.note(r);
            eager.update(r, 0.0, alpha);
            spot = now;
        }
        study.catch_up(prefix, spot);
        assert_eq!(study.eproc.trials, eager.trials);
        assert_eq!(study.eproc.sum_e2, eager.sum_e2);
        assert_eq!(study.eproc.sum_r2, eager.sum_r2);
        assert_eq!(study.eproc.log_e, eager.log_e);
        assert_eq!(study.last_spot, spot);
    }
}
