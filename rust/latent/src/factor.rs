//! Event-time public price factors. Measurements here are statistical forecasts
//! on an explicit binary hypothesis, not settlement, custody or admission logic.
//! Every loading is estimated from signed, synchronized changes in a continuous
//! observable. Independent noise includes the spread and unshared innovations.
mod copula;
mod driver;
mod fixing;
mod learn;
pub mod scenarios;
pub mod surface;
mod underlying;
pub use driver::{Binding, Source};
pub use fixing::Average;
pub use underlying::{Fixing, ProjectionBook, SourceQuote};

use crate::projection::real;
pub use copula::{Estimate, Exposure, Integration};
use exact::name::Agreement;
use exact::num::{Cmp, Q};
use exact::schema::Side;
pub use learn::{
    Action, Execution, Exposure as ExecutionTicket, Intervention, Marked, ResponseModel, Scores,
    WorkingOrders,
};
use learn::{Head, Prediction};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use view::{scoped_key, Book, Event, Key, RfqDetails, Stamp, View};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Error {
    Chronology,
    Dimension,
    Numerical,
    MissingSelection,
    MissingRule,
    MissingSide,
    DuplicateLeg,
    UnknownBook,
    MissingDriver,
    InvalidTouch,
    StaleBook,
    ConflictingGrade,
    GradedLeg,
    MissingClock,
}

fn count(n: usize) -> f64 {
    let v = u64::from_le_bytes(n.to_le_bytes());
    let lo = u32::try_from(v & 0xffff_ffff).expect("low word");
    let hi = u32::try_from(v >> 32).expect("high word");
    f64::from(hi) * 4294967296.0 + f64::from(lo)
}
fn unit(q: &Q) -> Result<f64, Error> {
    if q.compare(&Q::one()) == Cmp::Greater {
        return Err(Error::Numerical);
    }
    real(q).map_err(|_| Error::Numerical)
}

type Market = (String, Key);

/// The venue adapter, not the statistical model, resolves leg identities.
pub(crate) fn instrument(leg: &view::RfqLegSelection) -> Option<&Agreement> {
    leg.listing
        .as_ref()
        .filter(|m| !leg.market_id.is_empty() && m.id().code() == leg.market_id.as_bytes())
}

fn selection<'a>(
    view: &View,
    parent: &Agreement,
    leg: &'a view::RfqLegSelection,
    seen: &mut BTreeSet<Key>,
) -> Result<(&'a Agreement, bool), Error> {
    let claim = instrument(leg).ok_or(Error::MissingSelection)?;
    if !seen.insert(scoped_key(claim.id())) || claim == parent {
        return Err(Error::DuplicateLeg);
    }
    let selected = leg.side.ok_or(Error::MissingSide)? == Side::Buy;
    if let Some(other) = view.payout_fix(claim) {
        if other.disputed
            || other.preliminary
            || leg.yes_settlement_value.as_ref() != Some(&other.unit.quantity(&other.value))
        {
            return Err(Error::ConflictingGrade);
        }
    }
    if leg
        .yes_settlement_value
        .as_ref()
        .is_some_and(|v| !v.is_zero() && *v != Q::one())
    {
        return Err(Error::GradedLeg);
    }
    Ok((claim, selected))
}

#[derive(Clone, Copy)]
struct Touch {
    mid: f64,
    width: f64,
    imbalance: f64,
    depth: f64,
}
impl Touch {
    fn read(book: &Book) -> Result<Self, Error> {
        let bid = book.bids.first().ok_or(Error::InvalidTouch)?;
        let ask = book.asks.first().ok_or(Error::InvalidTouch)?;
        let b = unit(&bid.price).map_err(|_| Error::InvalidTouch)?;
        let a = unit(&ask.price).map_err(|_| Error::InvalidTouch)?;
        let (x, y) = (
            real(&bid.qty).map_err(|_| Error::InvalidTouch)?,
            real(&ask.qty).map_err(|_| Error::InvalidTouch)?,
        );
        if a <= b || x <= 0.0 || y <= 0.0 || !(x + y).is_finite() {
            return Err(Error::InvalidTouch);
        }
        Ok(Self {
            mid: 0.5 * (b + a),
            width: a - b,
            imbalance: (x - y) / (x + y),
            depth: (x + y).ln_1p(),
        })
    }
}

struct Mark {
    touch: Touch,
    stamp: Stamp,
    stream: (u64, u64),
    seq: u64,
    reprice: Prediction,
    race: Option<Prediction>,
    print: Prediction,
    post_print: Option<Prediction>,
    // Sparse clock buckets in a physical window, never a count-limited book.
    changes: VecDeque<(u64, f64)>,
    velocity: f64,
}

#[derive(Clone, Copy)]
pub struct Window {
    pub bucket_ns: u64,
    pub lookback_ns: u64,
    pub max_age_ns: u64,
}

impl Default for Window {
    fn default() -> Self {
        Self {
            bucket_ns: 1_000_000_000,
            lookback_ns: 60_000_000_000,
            max_age_ns: 30_000_000_000,
        }
    }
}

#[derive(Clone, Default)]
pub struct Parameters {
    reprice: Head,
    race: Head,
    print: Head,
    combo: Head,
    post_print: Head,
}

impl Parameters {
    /// Order and scale are fixed: next touch midpoint, trade before next
    /// reprice, conditional print price, conditional combination print price,
    /// next midpoint conditional on observing a public trade first.
    pub fn scores(&self) -> [Scores; 5] {
        [
            self.reprice.score(),
            self.race.score(),
            self.print.score(),
            self.combo.score(),
            self.post_print.score(),
        ]
    }
    pub fn values(&self) -> impl Iterator<Item = f64> + '_ {
        [
            &self.reprice,
            &self.race,
            &self.print,
            &self.combo,
            &self.post_print,
        ]
        .into_iter()
        .flat_map(Head::parameters)
    }
}

/// An open prediction is a single exposure to a subsequent market print. A
/// cancellation or a public print is never relabelled as our execution.
pub struct Price {
    pub law: Estimate,
    pub expected_print: f64,
    pub independent_midpoints: f64,
    pub issued_seq: u64,
    pub oldest_book_ns: u64,
    pub fixed: usize,
    pub legs: usize,
    pub misses: usize,
    pub book_seqs: Vec<u64>,
    pub source_seqs: Vec<u64>,
    parent: Market,
    pub issued_at: Stamp,
    issued: Prediction,
}

pub struct Filter {
    window: Window,
    first_sequence: u64,
    parameters: Parameters,
    drivers: driver::Drivers,
    quotes: fixing::Quotes,
    books: BTreeMap<Market, Mark>,
    last_seq: Option<u64>,
}

impl Filter {
    pub fn new(window: Window) -> Result<Self, Error> {
        if window.bucket_ns == 0 || window.lookback_ns < window.bucket_ns || window.max_age_ns == 0
        {
            return Err(Error::Dimension);
        }
        Ok(Self {
            window,
            first_sequence: 0,
            parameters: Parameters::default(),
            drivers: driver::Drivers::default(),
            quotes: fixing::Quotes::default(),
            books: BTreeMap::new(),
            last_seq: None,
        })
    }
    /// Import a previously trained public prior with a new observation bank.
    /// This does not restore pending exposures or authorize the model. A caller
    /// must bind source, window and the earliest eligible record separately.
    pub fn warm(window: Window, first_sequence: u64, parameters: &[u64]) -> Result<Self, Error> {
        let mut next = Self::new(window)?;
        next.first_sequence = first_sequence;
        let mut bits = parameters.iter().copied();
        next.parameters = Parameters {
            reprice: Head::read(&mut bits)?,
            race: Head::read(&mut bits)?,
            print: Head::read(&mut bits)?,
            combo: Head::read(&mut bits)?,
            post_print: Head::read(&mut bits)?,
        };
        if bits.next().is_some() {
            return Err(Error::Dimension);
        }
        Ok(next)
    }
    pub fn bind(&mut self, binding: Binding) -> Result<(), Error> {
        if self.last_seq.is_some() {
            return Err(Error::Chronology);
        }
        self.drivers.bind(binding)
    }
    pub fn driver_counts(&self) -> (u64, u64) {
        (self.drivers.observations, self.drivers.stale)
    }
    pub fn parameters(&self) -> &Parameters {
        &self.parameters
    }
    pub fn tracked(&self) -> usize {
        self.books.len()
    }
    pub(crate) fn heap_bytes(&self) -> usize {
        self.books
            .iter()
            .map(|((name, (reg, key)), m)| {
                std::mem::size_of::<(Market, Mark)>()
                    + name.capacity()
                    + reg.capacity()
                    + key.capacity()
                    + m.changes.capacity() * std::mem::size_of::<(u64, f64)>()
            })
            .sum()
    }
    /// No market exposure bridges a session boundary, but past lessons remain.
    pub fn reset_session(&mut self) {
        self.books.clear();
        self.drivers.reset();
        self.quotes = fixing::Quotes::default();
    }

    fn mark(&mut self, book: &Book, snapshot: bool) -> Result<(), Error> {
        let key = (book.origin.clone(), scoped_key(book.listing.id()));
        let prev = self.books.remove(&key);
        let touch = Touch::read(book)?;
        let stream = (book.epoch, book.stream_id);
        let stamp = book.updated_at;
        let now = stamp.monotonic_ns;
        let seq = book.cut;
        let mut velocity = 0.0;
        let mut changes = VecDeque::new();
        let mut reprice = None;
        let mut race = None;
        let mut post_print = None;
        if let Some(old) = prev.filter(|m| {
            !snapshot
                && m.stream == stream
                && m.seq < seq
                && m.stamp.monotonic_ns < now
                && now - m.stamp.monotonic_ns <= self.window.max_age_ns
        }) {
            let d = touch.mid - old.touch.mid;
            changes = old.changes;
            velocity = old.velocity;
            if d != 0.0 {
                self.parameters
                    .reprice
                    .observe(old.reprice, seq, touch.mid)?;
                if let Some(pred) = old.race {
                    self.parameters.race.observe(pred, seq, 0.0)?;
                }
                if let Some(pred) = old.post_print {
                    self.parameters.post_print.observe(pred, seq, touch.mid)?;
                }
                let bucket = now / self.window.bucket_ns;
                while changes.front().is_some_and(|(b, _)| {
                    bucket - *b > self.window.lookback_ns / self.window.bucket_ns
                }) {
                    changes.pop_front();
                }
                if let Some((_, ret)) = changes.back_mut().filter(|(b, _)| *b == bucket) {
                    *ret += d;
                } else {
                    changes.push_back((bucket, d));
                }
                velocity = 0.75 * velocity + 0.25 * (d / old.touch.width).tanh();
            } else {
                // Size-only updates change current pressure, not the event being
                // predicted. In particular they cannot manufacture no-fills.
                reprice = Some(old.reprice);
                race = Some(old.race);
                post_print = old.post_print;
            }
        }
        let (present, momentum) = match self.drivers.read(&key, stamp, self.window) {
            Ok(s) => (f64::from(!s.records.is_empty()), s.momentum),
            Err(Error::MissingDriver) => (-1.0, 0.0),
            Err(e) => return Err(e),
        };
        let tilt = 2.0 * touch.mid - 1.0;
        let x = [
            1.0,
            tilt,
            tilt.abs(),
            touch.imbalance,
            velocity,
            touch.width,
            (touch.depth / 10.0).tanh(),
            touch.imbalance * tilt.abs(),
            velocity * tilt.abs(),
            touch.imbalance * velocity,
            present,
            momentum,
        ];
        let reprice = match reprice {
            Some(r) => r,
            None => self.parameters.reprice.predict(seq, x, touch.mid),
        };
        let race = match race {
            Some(r) => r,
            None => Some(
                self.parameters
                    .race
                    .predict(seq, x, self.parameters.race.rate()),
            ),
        };
        let print = self.parameters.print.predict(seq, x, touch.mid);
        self.books.insert(
            key,
            Mark {
                touch,
                stamp,
                stream,
                seq,
                changes,
                velocity,
                reprice,
                race,
                print,
                post_print,
            },
        );
        Ok(())
    }

    /// Apply a unique public market observation, after its canonical View fold.
    /// The caller supplies *record* sequence (not exclusive cut). Duplicate
    /// trade IDs must be reconciled at the evidence boundary.
    pub fn observe(
        &mut self,
        view: &View,
        stamp: Stamp,
        seq: u64,
        event: &Event,
    ) -> Result<(), Error> {
        if seq < self.first_sequence
            || view.cut_u64() != seq.checked_add(1).ok_or(Error::Chronology)?
            || self.last_seq.is_some_and(|s| s > seq)
        {
            return Err(Error::Chronology);
        }
        self.last_seq = Some(seq);
        self.drivers.observe(event, stamp, seq, self.window)?;
        if let Event::BookSnapshot {
            origin,
            listing,
            extent: exact::schema::BookExtent::Top,
            ..
        } = event
        {
            if let Some(q) = view.top_quote(origin, listing).filter(|q| q.cut == seq) {
                self.quotes.update(
                    (origin.clone(), scoped_key(listing.id())),
                    q,
                    self.window.lookback_ns,
                )?;
            }
        }
        if let Event::BookSnapshot {
            origin,
            listing,
            extent: exact::schema::BookExtent::Full,
            ..
        }
        | Event::BookUpdates {
            origin, listing, ..
        } = event
        {
            match view.book(origin, listing) {
                Some(book) if book.cut == seq => {
                    self.mark(book, matches!(event, Event::BookSnapshot { .. }))?
                }
                Some(_) => (),
                None => {
                    self.books
                        .remove(&(origin.clone(), scoped_key(listing.id())));
                }
            }
        }
        if let Event::TradePrint {
            origin,
            listing,
            price,
            side,
            qty,
            ..
        } = event
        {
            let key = (origin.clone(), scoped_key(listing.id()));
            if let Some(mark) = self.books.get_mut(&key) {
                if view
                    .book(origin, listing)
                    .is_none_or(|book| book.cut != mark.seq)
                    || stamp
                        .monotonic_ns
                        .checked_sub(mark.stamp.monotonic_ns)
                        .is_none_or(|age| age > self.window.max_age_ns)
                {
                    self.books.remove(&key);
                    return Ok(());
                }
                if mark.seq < seq && mark.stamp.monotonic_ns < stamp.monotonic_ns {
                    if let Some(p) = mark.race.take() {
                        let target = unit(price)?;
                        self.parameters.race.observe(p, seq, 1.0)?;
                        self.parameters.print.observe(mark.print, seq, target)?;
                        // Label only the first later repricing, never a same-frame
                        // book or a mark taken after a stream reset. This is a
                        // public trade response, not our own fill markout.
                        let mut x = mark.print.x;
                        x[7] = match side {
                            Some(Side::Buy) => 1.0,
                            Some(Side::Sell) => -1.0,
                            None => 0.0,
                        };
                        x[8] = ((target - mark.touch.mid) / mark.touch.width).tanh();
                        x[9] = (real(qty).map_err(|_| Error::Numerical)?.ln_1p() / 4.0).tanh();
                        mark.post_print =
                            Some(self.parameters.post_print.predict(seq, x, mark.touch.mid));
                    }
                }
            }
        }
        if let Event::LifecycleSignal { origin, target, .. } = event {
            if view.book(origin, target).is_none() {
                self.books
                    .remove(&(origin.clone(), scoped_key(target.id())));
            }
        }
        Ok(())
    }

    /// Bind every selected leg, including its orientation and any known YES
    /// grade. No ticker features, imputed legs, Cartesian support or assumption
    /// that a missing miss rule means zero. Caller licenses the binary hypothesis.
    pub fn price(
        &self,
        view: &View,
        origin: &str,
        parent: &Agreement,
        details: &RfqDetails,
        at: Stamp,
        integration: Integration,
    ) -> Result<Price, Error> {
        let seq = view.cut_u64().checked_sub(1).ok_or(Error::Chronology)?;
        let now = at.monotonic_ns;
        if seq < self.first_sequence || self.last_seq.is_some_and(|s| s > seq) {
            return Err(Error::Chronology);
        }
        let n = details.legs.len();
        if n == 0 {
            return Err(Error::MissingSelection);
        }
        let misses = usize::from(details.allowed_leg_misses.ok_or(Error::MissingRule)?);
        let mut terms = Vec::with_capacity(n);
        let mut raw = Vec::with_capacity(n);
        let mut seen = BTreeSet::new();
        let mut fixed = 0;
        let mut oldest = 0;
        let mut book_seqs = Vec::new();
        let mut source_seqs = BTreeSet::new();
        let mut widths = Vec::new();
        for leg in &details.legs {
            let (claim, select_yes) = selection(view, parent, leg, &mut seen)?;
            let mut loadings = BTreeMap::new();
            let yes = if let Some(fix) = &leg.yes_settlement_value {
                fixed += 1;
                raw.push(Exposure {
                    yes: unit(fix)?,
                    select_yes,
                    loadings: BTreeMap::new(),
                });
                unit(fix)?
            } else {
                let book = view.book(origin, claim).ok_or(Error::UnknownBook)?;
                let key = (origin.to_owned(), scoped_key(claim.id()));
                let m = self.books.get(&key).ok_or(Error::InvalidTouch)?;
                let age = now
                    .checked_sub(m.stamp.monotonic_ns)
                    .ok_or(Error::Chronology)?;
                if m.seq != book.cut
                    || m.seq > seq
                    || m.stamp.wall_ns > at.wall_ns
                    || age > self.window.max_age_ns
                    || view.is_in_maintenance(origin)
                {
                    return Err(Error::StaleBook);
                }
                oldest = oldest.max(age);
                raw.push(Exposure {
                    yes: m.touch.mid,
                    select_yes,
                    loadings: BTreeMap::new(),
                });
                widths.push(m.touch.width);
                book_seqs.push(m.seq);
                let current = now / self.window.bucket_ns;
                // Signed empirical return vectors give a positive-semidefinite
                // shrinkage covariance. Spread is the private noise scale. Use
                // only completed synchronized buckets, never the future close.
                let mut variance = m.touch.width * m.touch.width;
                for &(bin, change) in &m.changes {
                    if bin < current
                        && current - bin <= self.window.lookback_ns / self.window.bucket_ns
                        && change != 0.0
                    {
                        variance += change * change;
                        loadings.insert(bin, change);
                    }
                }
                for b in loadings.values_mut() {
                    *b /= variance.sqrt();
                }
                let signal = self.drivers.read(&key, at, self.window)?;
                let mut x = m.print.x;
                x[10] = f64::from(!signal.records.is_empty());
                x[11] = signal.momentum;
                source_seqs.extend(signal.records);
                for (b, change) in signal.factors {
                    *loadings.entry(b).or_default() += change;
                }
                self.parameters.reprice.predict(seq, x, m.touch.mid).mean
            };
            terms.push(Exposure {
                yes,
                select_yes,
                loadings,
            });
        }
        let law = integration.estimate(&terms, misses)?;
        widths.sort_by(f64::total_cmp);
        let p = law.probability;
        let length = count(n);
        let x = [
            1.0,
            2.0 * p - 1.0,
            p * (1.0 - p),
            length.ln_1p() / 4.0,
            count(misses) / length,
            count(fixed) / length,
            widths.iter().sum::<f64>() / length,
            p - law.independent,
            count(law.shared_factors).ln_1p() / 4.0,
            f64::from(details.target_cost.is_some()),
            count(source_seqs.len()) / length,
            match &details.target_cost {
                Some(q) => (real(q).map_err(|_| Error::Numerical)?.ln_1p() / 4.0).tanh(),
                None => 0.0,
            },
        ];
        let issued = self.parameters.combo.predict(seq, x, p);
        Ok(Price {
            law,
            expected_print: issued.mean,
            independent_midpoints: integration.estimate(&raw, misses)?.probability,
            issued_seq: seq,
            oldest_book_ns: oldest,
            fixed,
            legs: n,
            misses,
            book_seqs,
            source_seqs: source_seqs.into_iter().collect(),
            parent: (origin.to_owned(), scoped_key(parent.id())),
            issued_at: at,
            issued,
        })
    }

    /// Conditional print-price supervision, not evidence that an RFQ filled.
    pub fn observe_print(
        &mut self,
        prediction: Price,
        stamp: Stamp,
        seq: u64,
        event: &Event,
        delay_ns: u64,
    ) -> Result<(), Error> {
        let Event::TradePrint {
            origin,
            listing,
            price,
            trade_id,
            qty,
            event_ts,
            sending_ts,
            ..
        } = event
        else {
            return Err(Error::MissingSelection);
        };
        if trade_id.is_empty()
            || !qty.is_positive()
            || prediction.parent != (origin.clone(), scoped_key(listing.id()))
        {
            return Err(Error::MissingSelection);
        }
        // The print may have entered the network BEFORE the observation.
        // Compare the entire native timestamp interval, not just tape order.
        let when = event_ts.as_ref().ok_or(Error::MissingClock)?;
        let eligible = prediction
            .issued_at
            .wall_ns
            .checked_add(delay_ns)
            .ok_or(Error::Chronology)?;
        if prediction.issued.at < self.first_sequence
            || stamp
                .monotonic_ns
                .checked_sub(prediction.issued_at.monotonic_ns)
                .is_none_or(|elapsed| elapsed <= delay_ns)
            || stamp.wall_ns <= eligible
            || !view::terms::utc_from_wall_ns(eligible).strictly_before(when)
            || sending_ts
                .as_ref()
                .is_some_and(|sent| sent.strictly_before(when))
            || self.last_seq.is_some_and(|s| s > seq)
        {
            return Err(Error::Chronology);
        }
        self.parameters
            .combo
            .observe(prediction.issued, seq, unit(price)?)?;
        self.last_seq = Some(seq);
        Ok(())
    }
}
