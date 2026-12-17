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
    activity::{Activity, SeriesKey, TriggerSnapshot},
    depth, resting, BookIndex, Count, FillIndex, FillLaws, Fills, Key, Kind, RoundTrips,
    Statistics,
};
use crate::outcome::{
    menu::{PricingSnapshot, Scoped},
    Leg,
};
use exact::num::Q;
use exact::schema::{BookLevel, Side};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;
use view::state::QuoteExercise;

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
    fn tracks(&self, origin: &str, listing: &Key) -> bool;
    /// The book's best bid and ask, as displayed.
    fn touch(&self, origin: &str, listing: &Key) -> Option<Touch>;
    /// Borrowed touch comparison avoiding `Q` clones on unchanged segment reuse.
    fn touch_eq(&self, origin: &str, listing: &Key, expected: &Option<Touch>) -> bool;
    /// What a cold IOC reads of the book at `now`, conditioned on any active jump on `streams`.
    fn cold(&self, origin: &str, listing: &Key, streams: &[SeriesKey], now: u64) -> depth::Read;
    /// Borrowed cold-key comparison avoiding `Arc`/`String`/`Key` clones on unchanged segment reuse.
    fn cold_matches(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> bool;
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
    fn tracks(&self, origin: &str, listing: &Key) -> bool {
        self.fills.flow.tracks(&(origin.to_owned(), listing.clone()))
    }
    fn touch(&self, origin: &str, listing: &Key) -> Option<Touch> {
        self.books.touch(&(origin.to_owned(), listing.clone())).cloned()
    }
    fn touch_eq(&self, origin: &str, listing: &Key, expected: &Option<Touch>) -> bool {
        self.books.touch(&(origin.to_owned(), listing.clone())) == expected.as_ref()
    }
    fn cold(&self, origin: &str, listing: &Key, streams: &[SeriesKey], now: u64) -> depth::Read {
        depth::Read::at(
            self.books,
            &self.fills.activity,
            self.routes,
            &(origin.to_owned(), listing.clone()),
            streams,
            now,
        )
    }
    fn cold_matches(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> bool {
        self.cold(origin, listing, streams, now).cold_key(priced) == *prior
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
/// factored observation bounds plus sparse post-jump event counts for triggered series,
/// the instant it was last confirmed, and its route's measured delay.
#[derive(Clone, PartialEq, Eq)]
struct Clock {
    span: Option<(u64, u64)>,
    active_bounds: Option<(u64, u64)>,
    banked_windows: Box<[(u64, u64, u64)]>,
    cond_events: Box<[(u32, u64)]>,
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

#[derive(Clone)]
struct BookEntry {
    book: Arc<BookEvidence>,
    clock: Clock,
    prints: Arc<PrintEvidence>,
}

/// The fill laws' inputs at one cut, owned: a pricing worker reads nothing else, and retains no
/// `Arc` from `PricingSnapshot.{books, index, claims, drivers, ticks}`.
#[derive(Clone, Default)]
pub struct FillEvidence {
    /// The cut it was sealed at.
    pub cut: u64,
    entries: HashMap<String, HashMap<Key, BookEntry>>,
    routes: RoundTrips,
    triggers: Arc<TriggerSnapshot>,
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
        let triggers = Arc::new(self.activity.trigger_snapshot());
        let mut entries: HashMap<String, HashMap<Key, BookEntry>> =
            HashMap::with_capacity(previous.entries.len());
        for (origin, prev_origin) in &previous.entries {
            entries.insert(origin.clone(), HashMap::with_capacity(prev_origin.len()));
        }
        for name in books.names() {
            let prev_entry = previous
                .entries
                .get(name.0.as_str())
                .and_then(|by_listing| by_listing.get(&name.1));
            let book_dirty = snapshot.book_changed(name);
            let book = match prev_entry.filter(|_| !book_dirty) {
                Some(kept) => Arc::clone(&kept.book),
                None => Arc::new(BookEvidence {
                    touch: books.touch(name).cloned(),
                    levels: books.displayed(name).cloned(),
                }),
            };
            let clock = clock_of(&self.activity, books, routes, name, &triggers);
            let print_version = self.flow.version(name);
            let print_dirty = book_dirty || snapshot.listing_changed(&name.1);
            let prints = match prev_entry
                .filter(|kept| !print_dirty && kept.prints.version == print_version)
            {
                Some(kept) => Arc::clone(&kept.prints),
                None => Arc::new(PrintEvidence {
                    version: print_version,
                    prints: self.flow.prints_of(name),
                    book: resting::book_of(snapshot, name),
                    close: resting::close_of(snapshot, name),
                }),
            };
            let by_listing = match entries.get_mut(name.0.as_str()) {
                Some(map) => map,
                None => entries.entry(name.0.clone()).or_default(),
            };
            by_listing.insert(name.1.clone(), BookEntry { book, clock, prints });
        }
        FillEvidence {
            cut: snapshot.cut,
            entries,
            routes: routes.clone(),
            triggers,
            flow: self.flow.clock(),
            kinds: Arc::clone(&self.kinds),
            unmeasured: self.unmeasured,
            statistics: Arc::clone(&self.statistics),
            quotes: Arc::new(quotes_of(snapshot)),
        }
    }
}

fn clock_of(
    activity: &Activity,
    books: &BookIndex,
    routes: &RoundTrips,
    name: &(String, Key),
    triggers: &TriggerSnapshot,
) -> Clock {
    let cond = activity.book_cond_evidence(name, books, triggers);
    Clock {
        span: cond.span,
        active_bounds: cond.active_bounds,
        banked_windows: cond.banked_windows,
        cond_events: cond.cond_events,
        observed_ns: books.observed(name),
        rtt_ns: routes.measured(&name.0),
    }
}

impl FillEvidence {
    fn entry(&self, origin: &str, listing: &Key) -> Option<&BookEntry> {
        self.entries.get(origin)?.get(listing)
    }
}

impl Reads for FillEvidence {
    fn quotes(&self) -> Arc<Vec<Quote>> {
        Arc::clone(&self.quotes)
    }
    fn tracks(&self, origin: &str, listing: &Key) -> bool {
        self.entry(origin, listing)
            .is_some_and(|e| e.prints.prints.any())
    }
    fn touch(&self, origin: &str, listing: &Key) -> Option<Touch> {
        self.entry(origin, listing)?.book.touch.clone()
    }
    fn touch_eq(&self, origin: &str, listing: &Key, expected: &Option<Touch>) -> bool {
        match self.entry(origin, listing) {
            Some(entry) => &entry.book.touch == expected,
            None => expected.is_none(),
        }
    }
    fn cold(&self, origin: &str, listing: &Key, streams: &[SeriesKey], now: u64) -> depth::Read {
        match self.entry(origin, listing) {
            Some(entry) => {
                let clock = &entry.clock;
                let triggered = self.triggers.worst_triggered(
                    clock.active_bounds,
                    &clock.banked_windows,
                    &clock.cond_events,
                    streams,
                    now,
                );
                depth::Read::of(
                    entry.book.levels.clone(),
                    clock.span,
                    triggered,
                    clock.observed_ns,
                    clock.rtt_ns,
                    now,
                )
            }
            None => depth::Read::of(None, None, None, None, None, now),
        }
    }
    fn cold_matches(
        &self,
        origin: &str,
        listing: &Key,
        streams: &[SeriesKey],
        now: u64,
        priced: bool,
        prior: &depth::ColdKey,
    ) -> bool {
        match self.entry(origin, listing) {
            Some(entry) => {
                let clock = &entry.clock;
                let triggered = self.triggers.worst_triggered(
                    clock.active_bounds,
                    &clock.banked_windows,
                    &clock.cond_events,
                    streams,
                    now,
                );
                let floors = depth::floors_of(
                    clock.span,
                    triggered,
                    clock.observed_ns,
                    clock.rtt_ns,
                    now,
                    priced,
                );
                prior.matches(entry.book.levels.as_ref(), floors)
            }
            None => prior.matches(None, None),
        }
    }
    fn rtt_ns(&self, origin: &str) -> Option<u64> {
        self.routes.measured(origin)
    }
    fn contact(&self, leg: &Leg, at: view::Stamp) -> Option<resting::Contact> {
        let evidence = &self.entry(&leg.origin, &leg.listing)?.prints;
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
        let guards = forecast.guards();
        let priced_keys: HashSet<(&str, &Key)> = incidence
            .iter()
            .filter_map(|((o, k), output)| (!output.laws.is_empty()).then_some((o.as_str(), k)))
            .collect();
        let stream_keys: HashSet<(&str, &Key)> = guards
            .keys()
            .chain(incidence.keys())
            .map(|(o, k)| (o.as_str(), k))
            .collect();
        super::price(
            self,
            &self.statistics,
            scoped,
            index,
            |origin, listing| priced_keys.contains(&(origin, listing)),
            |origin, listing| {
                if stream_keys.contains(&(origin, listing)) {
                    forecast.streams_for(&(origin.to_owned(), listing.clone()))
                } else {
                    Vec::new()
                }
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
        super::price(self, &self.statistics, scoped, index, |_, _| true, |_, _| Vec::new(), None)
    }

    /// The laws for every leg with explicit series coupling, for trigger-conditioned controls.
    #[cfg(test)]
    pub(super) fn price_all_with_streams(
        &self,
        scoped: &Scoped,
        index: &mut FillIndex,
        streams: impl Fn(&(String, Key)) -> Vec<SeriesKey>,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        super::price(
            self,
            &self.statistics,
            scoped,
            index,
            |_, _| true,
            |origin, listing| streams(&(origin.to_owned(), listing.clone())),
            None,
        )
    }
}
