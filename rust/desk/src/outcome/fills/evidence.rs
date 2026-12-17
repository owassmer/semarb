//! What the fill laws read of the market at one cut, as an owned snapshot a pricing worker holds
//! without the fold's View, BookIndex or Fills (`FillEvidence`), and the one interface both read
//! through (`Reads`): the live fold prices from its own state, the worker from the snapshot the
//! fold sealed, and [`super::price`] is the same function for both.
//!
//! The fold writes in drain order, uncoalesced; the snapshot is taken at a seal, stamped with that
//! cut. Its per-key entries are shared: a book or listing whose inputs did not change since the
//! last snapshot keeps its entry, and no `Arc` of `PricingSnapshot.{books, index, claims, drivers,
//! ticks}` is retained, preserving `Projector::ready()`. A book's observed clock and coverage move
//! with its connection's publications, not only its own, so those two are stated afresh for every
//! projected book.
use super::{
    activity::{interval_active_at, Activity, SeriesKey},
    depth, resting, BookIndex, Count, FillIndex, FillLaws, Fills, Key, Kind, RoundTrips,
    Statistics,
};
use crate::outcome::{
    menu::{PricingSnapshot, Scoped},
    Leg,
};
use exact::num::Q;
use exact::schema::{BookLevel, Side};
use std::collections::BTreeMap;
use std::sync::Arc;
use view::state::QuoteExercise;

pub(super) type Name = (String, Key);
/// An authenticated quote contact: its origin, the exercises it permits, and the side it filled
/// and how much, where it filled.
pub(super) type Quote = (String, Vec<QuoteExercise>, Option<(Side, Q)>);
type Touch = (Option<Q>, Option<Q>);
type Ladder = Arc<[BookLevel]>;

/// What the fill laws read of the market, whichever state states it.
pub(super) trait Reads {
    /// Every authenticated quote contact.
    fn quotes(&self) -> Arc<Vec<Quote>>;
    /// Whether the print flow tracks prints on this book.
    fn tracks(&self, name: &Name) -> bool;
    /// The book's best bid and ask, as displayed.
    fn touch(&self, name: &Name) -> Option<Touch>;
    /// What a cold IOC reads of the book at `now`, conditioned on any active jump on `streams`.
    fn cold(&self, name: &Name, streams: &[SeriesKey], now: u64) -> depth::Read;
    /// Measured median round-trip latency for `origin` (used for sequential parent delay).
    fn rtt_ns(&self, origin: &str) -> Option<u64>;
    /// The print flow's contact rate for a resting leg at `at`.
    fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact>;
}

/// The live fold's own state paired with a pricing snapshot.
pub(super) struct LiveReads<'a> {
    pub fills: &'a Fills,
    pub snapshot: &'a PricingSnapshot,
    pub books: &'a BookIndex,
    pub routes: &'a RoundTrips,
}

fn quotes_of(snapshot: &PricingSnapshot) -> Vec<Quote> {
    snapshot
        .quotes
        .iter()
        .map(|c| (c.origin.clone(), c.exercises.clone(), c.fill.clone()))
        .collect()
}

impl Reads for LiveReads<'_> {
    fn quotes(&self) -> Arc<Vec<Quote>> {
        Arc::new(quotes_of(self.snapshot))
    }
    fn tracks(&self, name: &Name) -> bool {
        self.fills.flow.tracks(name)
    }
    fn touch(&self, name: &Name) -> Option<Touch> {
        self.books.touch(name).cloned()
    }
    fn cold(&self, name: &Name, streams: &[SeriesKey], now: u64) -> depth::Read {
        depth::Read::at(self.books, &self.fills.activity, self.routes, name, streams, now)
    }
    fn rtt_ns(&self, origin: &str) -> Option<u64> {
        self.routes.measured(origin)
    }
    fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact> {
        self.fills.flow.contact(self.snapshot, leg, at)
    }
}

/// What one projected book states, beyond its clock: its touch and displayed ladders.
struct BookEvidence {
    touch: Option<Touch>,
    levels: Option<(Ladder, Ladder)>,
}

/// A book's clock and coverage at the cut: the window's events and observed nanoseconds,
/// post-jump conditional exposures for triggered series, the instant it was last confirmed,
/// and its route's measured delay.
#[derive(Clone, PartialEq, Eq)]
struct Clock {
    span: Option<(u64, u64)>,
    cond: Box<[(SeriesKey, (u64, u64))]>,
    observed_ns: Option<u64>,
    rtt_ns: Option<u64>,
}

/// What the print flow reads of one listing: its print revision, prints by resting side, book
/// levels, and scheduled trading close.
struct PrintEvidence {
    version: Option<u64>,
    prints: resting::ListingPrints,
    book: Option<(Vec<BookLevel>, Vec<BookLevel>)>,
    close: resting::Close,
}

/// The fill laws' inputs at one cut, owned: a pricing worker reads nothing else, and retains no
/// `Arc` from `PricingSnapshot.{books, index, claims, drivers, ticks}`.
#[derive(Clone, Default)]
pub struct FillEvidence {
    /// The cut it was sealed at.
    pub cut: u64,
    books: BTreeMap<Name, Arc<BookEvidence>>,
    clocks: BTreeMap<Name, Clock>,
    routes: RoundTrips,
    triggers: Arc<BTreeMap<SeriesKey, Vec<(u64, u64)>>>,
    prints: BTreeMap<Name, Arc<PrintEvidence>>,
    flow: resting::FlowClock,
    kinds: Arc<BTreeMap<Kind, Count>>,
    pub unmeasured: u64,
    statistics: Arc<Statistics>,
    quotes: Arc<Vec<Quote>>,
}

impl Fills {
    /// The owned fill evidence at `snapshot.cut` for every projected book in `snapshot.index`:
    /// unchanged books keep `previous`'s `Arc<BookEvidence>`, unchanged listings whose print
    /// revision did not advance keep `previous`'s `Arc<PrintEvidence>`, and clocks/coverage are
    /// stated afresh for every projected book.
    pub fn evidence(
        &self,
        previous: &FillEvidence,
        snapshot: &PricingSnapshot,
        routes: &RoundTrips,
    ) -> FillEvidence {
        let books = &snapshot.index;
        let triggers = Arc::new(self.activity.trigger_windows());
        let mut next = FillEvidence {
            cut: snapshot.cut,
            books: BTreeMap::new(),
            clocks: BTreeMap::new(),
            routes: routes.clone(),
            triggers: Arc::clone(&triggers),
            prints: BTreeMap::new(),
            flow: self.flow.clock(),
            kinds: Arc::clone(&self.kinds),
            unmeasured: self.unmeasured,
            statistics: Arc::clone(&self.statistics),
            quotes: Arc::new(quotes_of(snapshot)),
        };
        for name in books.names() {
            let book_dirty = snapshot.book_changed(name);
            let book = match previous.books.get(name).filter(|_| !book_dirty) {
                Some(kept) => Arc::clone(kept),
                None => Arc::new(BookEvidence {
                    touch: books.touch(name).cloned(),
                    levels: books.displayed(name).cloned(),
                }),
            };
            next.books.insert(name.clone(), book);
            next.clocks.insert(
                name.clone(),
                clock_of(&self.activity, books, routes, name, &triggers),
            );
            let print_version = self.flow.version(name);
            let print_dirty = book_dirty || snapshot.listing_changed(&name.1);
            let prints = match previous
                .prints
                .get(name)
                .filter(|kept| !print_dirty && kept.version == print_version)
            {
                Some(kept) => Arc::clone(kept),
                None => Arc::new(PrintEvidence {
                    version: print_version,
                    prints: self.flow.prints_of(name),
                    book: resting::book_of(snapshot, name),
                    close: resting::close_of(snapshot, name),
                }),
            };
            next.prints.insert(name.clone(), prints);
        }
        next
    }
}

fn clock_of(
    activity: &Activity,
    books: &BookIndex,
    routes: &RoundTrips,
    name: &Name,
    triggers: &BTreeMap<SeriesKey, Vec<(u64, u64)>>,
) -> Clock {
    let (span, cond) = activity.span_and_cond_for(name, books, triggers);
    Clock {
        span,
        cond,
        observed_ns: books.observed(name),
        rtt_ns: routes.measured(&name.0),
    }
}

impl Reads for FillEvidence {
    fn quotes(&self) -> Arc<Vec<Quote>> {
        Arc::clone(&self.quotes)
    }
    fn tracks(&self, name: &Name) -> bool {
        self.prints.get(name).is_some_and(|p| p.prints.any())
    }
    fn touch(&self, name: &Name) -> Option<Touch> {
        self.books.get(name).and_then(|b| b.touch.clone())
    }
    fn cold(&self, name: &Name, streams: &[SeriesKey], now: u64) -> depth::Read {
        let levels = self.books.get(name).and_then(|b| b.levels.clone());
        match self.clocks.get(name) {
            Some(clock) => {
                let triggered = if streams.is_empty() || clock.cond.is_empty() {
                    None
                } else {
                    depth::worst_triggered(streams.iter().filter_map(|series_key| {
                        let intervals = self.triggers.get(series_key)?;
                        if !interval_active_at(intervals, now) {
                            return None;
                        }
                        clock
                            .cond
                            .iter()
                            .find(|(k, _)| k == series_key)
                            .map(|(_, exp)| *exp)
                    }))
                };
                depth::Read::of(levels, clock.span, triggered, clock.observed_ns, clock.rtt_ns, now)
            }
            None => depth::Read::of(levels, None, None, None, None, now),
        }
    }
    fn rtt_ns(&self, origin: &str) -> Option<u64> {
        self.routes.measured(origin)
    }
    fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact> {
        let evidence = self.prints.get(&(leg.origin.clone(), leg.listing.clone()))?;
        let (bids, asks) = evidence.book.as_ref()?;
        resting::contact_of(&evidence.prints, bids, asks, &evidence.close, self.flow, leg, at)
    }
}

impl FillEvidence {
    pub fn kinds(&self) -> &Arc<BTreeMap<Kind, Count>> {
        &self.kinds
    }

    pub(crate) fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact> {
        <Self as Reads>::contact(self, leg, at)
    }

    /// Every fill law the scope's menus admit, priced at `now_ns`: exactly what the fold's
    /// [`Fills::laws_indexed`] states at this cut.
    pub fn laws_indexed(
        &self,
        scoped: &Scoped,
        forecast: &crate::outcome::observation::ForecastDelta,
        index: &mut FillIndex,
        now_ns: u64,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        let incidence = forecast.incidence();
        super::price(
            self,
            &self.statistics,
            scoped,
            index,
            |key| {
                (
                    incidence.get(key).is_some_and(|output| !output.laws.is_empty()),
                    forecast.streams_for(key),
                )
            },
            Some(now_ns),
        )
    }

    /// The laws for every leg, as the controls price them.
    #[cfg(test)]
    pub(super) fn price_all(
        &self,
        scoped: &Scoped,
        index: &mut FillIndex,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        super::price(self, &self.statistics, scoped, index, |_| (true, Vec::new()), None)
    }

    /// The laws for every leg with explicit series coupling, for trigger-conditioned controls.
    #[cfg(test)]
    pub(super) fn price_all_with_streams(
        &self,
        scoped: &Scoped,
        index: &mut FillIndex,
        streams: impl Fn(&(String, Key)) -> Vec<SeriesKey>,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        super::price(self, &self.statistics, scoped, index, |key| (true, streams(key)), None)
    }
}
