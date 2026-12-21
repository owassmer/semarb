//! Model whole-order arrival and outcome-conditioned execution together.
//! Counterfactual displayed contact and keeper-reported contact have
//! different evidentiary weight. No opposing quote means no displayed
//! immediate execution. Resting exposure is measured over its lifetime.

mod activity;
#[cfg(test)]
mod controls;
mod depth;
mod resting;
mod segments;
mod evidence;
pub use evidence::{FillEvidence, FillsSnapshot};
pub use segments::FillLaws;

use super::{
    bootstrap::{Trials, IOC},
    credal::{CredalSet, Law, OrderRef, OrderedQ, Part},
    menu::{BookIndex, Scoped},
    observation::{down, q_f64},
};
use crate::markout::{latency::{RoundTrips, Routes}, ActionId, Emitted, Kind as LabelKind};
use exact::{
    num::{Cmp, Q},
    schema::Side,
};
use intake::order_wire::format_ratio;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Weak};
use view::{scoped_key, Event, Folded, Key, View};

/// A quote is selected by one requester. Displayed queue arrivals cannot
/// label it. Pool across completed invitations on the same response side,
/// then update the price and size stratum with its own observations once.
#[derive(Clone, Copy, Default)]
struct Contacts {
    whole: Trials,
    any: Trials,
}

impl Contacts {
    fn observe(&mut self, size: &Q, filled: Option<&Q>) {
        self.whole.include(Trials::counts(1, u64::from(filled == Some(size))));
        self.any.include(Trials::counts(1, u64::from(filled.is_some_and(Q::is_positive))));
    }
}

// Condition both marginals on the same offered menu. Each local sample
// and its complement then share a denominator across mutually exclusive fills.
type Offered = Vec<(bool, String, String)>;

#[derive(Default)]
struct QuoteContacts {
    cohort: Contacts,
    local: BTreeMap<Offered, Contacts>,
}

impl QuoteContacts {
    fn laws(&self, key: &Offered, order: OrderRef, laws: &mut Vec<Law>) {
        // classified(estimated_band): exchangeable launch over no selection,
        // maker YES and maker NO. Use the same prior for each side so
        // enabling another side cannot manufacture extra contact.
        let launch = 1.0 / 3.0;
        let sample = match self.local.get(key) {
            Some(observed) => *observed,
            None => Contacts::default(),
        };
        let floor = sample.whole.band(self.cohort.whole.siblings(sample.whole, launch)).0;
        let ceiling = sample.any.band(self.cohort.any.siblings(sample.any, launch)).1;
        laws.push(Law::Contact {
            order: Box::new(order.clone()),
            upper: super::observation::up(ceiling),
        });
        if floor > 0.0 {
            laws.push(Law::Event {
                parts: vec![Part { order, filled: Some(true), paid: None }],
                lower: down(floor),
                upper: Q::one(),
            });
        }
    }
}

/// A kind of order: a fill law's coordinate.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Kind {
    pub origin: String,
    pub buy: bool,
    pub immediate: bool,
    pub post_only: bool,
    /// How far the limit stands through the opposite quote at issue: the limit less the ask for
    /// a buy, the bid less the limit for a sell. `None` where no opposite quote was displayed.
    pub through: Option<String>,
    /// Ask less bid at issue, where both were quoted.
    pub spread: Option<String>,
    /// Canonical exact issued quantity. Size is known before the label.
    pub quantity: String,
}

/// What has been counted of one kind: marginal arrival fills, plus settlement-conditioned fill
/// rates (one non-overlapping trial per distinct settled market, keeping adverse selection inside `K`).
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Count {
    /// Its order of first appearance: its share of the risk, fixed when it appears.
    pub first: u64,
    /// Orders labelled at their arrival delay, uncensored, and those of them filled whole.
    pub labels: u64,
    pub whole: u64,
    /// Distinct markets with positive final long award: trials and whole fills.
    pub paid_labels: u64,
    pub paid_whole: u64,
    /// Distinct markets with nonpositive final long award: trials and whole fills.
    pub unpaid_labels: u64,
    pub unpaid_whole: u64,
}

#[derive(Clone)]
struct Open {
    listing: Key,
    kind: Kind,
    arrival_ns: u64,
    quantity: Q,
}

/// The counts, kept current per step.
#[derive(Clone, Default)]
pub struct Fills {
    open: BTreeMap<ActionId, Open>,
    flow: resting::Flow,
    activity: activity::Activity,
    /// First labelled arrival trial per `(listing, kind)` awaiting that listing's final settlement
    /// (at most one trial per distinct market and kind so correlated same-market orders never
    /// inflate settlement counts).
    pending_settlement: BTreeMap<Key, BTreeMap<Kind, bool>>,
    kinds: Arc<BTreeMap<Kind, Count>>,
    statistics: Arc<Statistics>,
    /// Orders issued on a route with no measured delay: never counted.
    pub unmeasured: u64,
}

pub(super) fn through(buy: bool, limit: &Q, bid: Option<&Q>, ask: Option<&Q>) -> Option<String> {
    if buy {
        ask.map(|ask| format_ratio(&limit.sub(ask)))
    } else {
        bid.map(|bid| format_ratio(&bid.sub(limit)))
    }
}

pub(super) fn spread(bid: Option<&Q>, ask: Option<&Q>) -> Option<String> {
    match (bid, ask) {
        (Some(bid), Some(ask)) => Some(format_ratio(&ask.sub(bid))),
        (Some(_), None) | (None, Some(_)) | (None, None) => None,
    }
}

impl Fills {
    pub fn kinds(&self) -> &Arc<BTreeMap<Kind, Count>> {
        &self.kinds
    }

    /// Only a new parent or an attached root enumerates the count population.
    /// Build its index before publishing either half.
    pub fn replace_counts(&mut self, kinds: Arc<BTreeMap<Kind, Count>>) -> Result<(), String> {
        let mut statistics = Statistics::default();
        for (kind, count) in kinds.iter() {
            let size = intake::forecast::number(&kind.quantity)?;
            if !size.is_positive() || format_ratio(&size) != kind.quantity {
                return Err("invalid fill observation size".into());
            }
            statistics.depth(Context::of(kind)?).samples.push((size, count.clone()));
            if kind.immediate {
                statistics.peers.entry((kind.origin.clone(), kind.buy)).or_default()
                    .include(Trials::counts(count.labels, count.whole));
            }
        }
        for data in statistics.contexts.values_mut() {
            let data = Arc::make_mut(data);
            data.samples.sort_unstable_by(|(a, _), (b, _)| OrderedQ(b).cmp(&OrderedQ(a)));
            if !data.samples.is_sorted_by(|(a, _), (b, _)| a.compare(b) == Cmp::Greater) {
                return Err("duplicate fill observation coordinate".into());
            }
            data.extend_prefix();
        }
        self.kinds = kinds;
        self.statistics = Arc::new(statistics);
        Ok(())
    }

    fn revised(&mut self, kind: &Kind, arrival: Option<bool>) {
        let statistics = Arc::make_mut(&mut self.statistics);
        let context = Context::of(kind).expect("validated fill context");
        let size = intake::forecast::number(&kind.quantity).expect("validated positive order size");
        statistics.depth(context).replace(size, &self.kinds[kind]);
        if let Some(whole) = arrival.filter(|_| kind.immediate) {
            let peer = statistics.peers.entry((kind.origin.clone(), kind.buy)).or_default();
            // The spacing at one is radix^(1 - precision). Multiplying its
            // reciprocal by the radix gives the last consecutive integer.
            // Beyond it preserve the canonical sorted summation of the estimator.
            let consecutive_limit = f64::from(f64::RADIX) / f64::EPSILON;
            if peer.n < consecutive_limit {
                peer.include(Trials::counts(1, u64::from(whole)));
            } else {
                *peer = Trials::default();
                for (key, count) in self.kinds.iter() {
                    if key.immediate && key.origin == kind.origin && key.buy == kind.buy {
                        peer.include(Trials::counts(count.labels, count.whole));
                    }
                }
            }
        }
    }

    /// The clock begins with observed coverage, not the first success.
    pub fn start_flow(&mut self, at: u64) {
        self.flow.start(at);
    }

    pub fn print(&mut self, origin: &str, listing: Key, side: Option<Side>, price: &Q, size: &Q) {
        self.flow.print(origin, listing, side, price, size);
    }

    pub(crate) fn contact(&self, snapshot: &super::menu::PricingSnapshot, leg: &super::Leg, at: view::Stamp) -> Option<resting::Contact> {
        self.flow.contact(snapshot, leg, at)
    }

    /// Take one item the markout fold emitted, with the routes as measured at its cut.
    pub fn observe(&mut self, item: &Emitted, routes: &Routes) {
        match item {
            Emitted::Action(action, baseline) => {
                let arrival = match action.arrival_ns {
                    Some(ns) => Some(ns),
                    None => routes.round_trip_ns(&action.origin, action.cut),
                };
                let Some(arrival_ns) = arrival.filter(|ns| action.horizons.contains(ns)) else {
                    self.unmeasured += 1;
                    return;
                };
                self.open.insert(
                    action.id(),
                    Open {
                        listing: action.listing.clone(),
                        kind: Kind {
                            origin: action.origin.clone(),
                            buy: action.side == Side::Buy,
                            immediate: action.mode.immediate(),
                            post_only: action.mode.post_only,
                            through: through(
                                action.side == Side::Buy,
                                &action.limit,
                                baseline.bid.as_ref(),
                                baseline.ask.as_ref(),
                            ),
                            spread: spread(baseline.bid.as_ref(), baseline.ask.as_ref()),
                            quantity: format_ratio(&action.quantity),
                        },
                        arrival_ns,
                        quantity: action.quantity.clone(),
                    },
                );
            }
            Emitted::Label(label) => {
                let LabelKind::Fill { filled, .. } = &label.kind else {
                    return;
                };
                if label.change {
                    return;
                }
                let Some(arrival_ns) = self.open.get(&label.action).map(|open| open.arrival_ns)
                else {
                    return;
                };
                if label.horizon_ns > arrival_ns {
                    // Its label at arrival never came: it is counted nowhere and held no longer.
                    self.open.remove(&label.action);
                    return;
                }
                if label.horizon_ns != arrival_ns {
                    return;
                }
                let Some(open) = self.open.remove(&label.action) else {
                    return;
                };
                if label.censored {
                    return;
                }
                let whole = *filled == open.quantity;
                let first = u64::try_from(self.kinds.len()).expect("number of measured actions");
                let count = std::sync::Arc::make_mut(&mut self.kinds)
                    .entry(open.kind.clone())
                    .or_insert_with(|| Count {
                        first,
                        labels: 0,
                        whole: 0,
                        paid_labels: 0,
                        paid_whole: 0,
                        unpaid_labels: 0,
                        unpaid_whole: 0,
                    });
                count.labels += 1;
                count.whole += u64::from(whole);
                self.revised(&open.kind, Some(whole));
                self.pending_settlement
                    .entry(open.listing)
                    .or_default()
                    .entry(open.kind)
                    .or_insert(whole);
            }
        }
    }

    /// Grade pending arrival trials whose listing reached a final, undisputed payout fix on `step`,
    /// updating outcome-conditioned `(paid / unpaid)` fill counts so adverse selection enters `K`.
    pub fn observe_settlement(&mut self, view: &View, step: &intake::FoldOutcome) {
        if self.pending_settlement.is_empty() {
            return;
        }
        for event in &step.events {
            let (Event::Determination { listing, .. } | Event::SettlementFinalized { listing, .. }) =
                event
            else {
                continue;
            };
            self.settle(view, listing);
        }
    }

    /// Grade every pending trial whose listing `view` holds a final, undisputed payout fix for:
    /// a reader that crossed receipts without taking their determinations grades them here.
    pub fn settle_from(&mut self, view: &View) {
        let pending: Vec<Key> = self.pending_settlement.keys().cloned().collect();
        for key in pending {
            self.settle(view, &exact::name::Agreement::of(exact::name::Scoped::of(&key.0, &key.1)));
        }
    }

    fn settle(&mut self, view: &View, listing: &exact::name::Agreement) {
        let Some(fix) = view.payout_fix(listing) else {
            return;
        };
        if fix.preliminary || fix.disputed {
            return;
        }
        let listing_key = scoped_key(listing.id());
        let Some(trials) = self.pending_settlement.remove(&listing_key) else {
            return;
        };
        let long_paid = fix.value.is_positive();
        for (kind, filled_whole) in trials {
            let Some(count) = std::sync::Arc::make_mut(&mut self.kinds).get_mut(&kind) else {
                continue;
            };
            if long_paid {
                count.paid_labels += 1;
                if filled_whole {
                    count.paid_whole += 1;
                }
            } else {
                count.unpaid_labels += 1;
                if filled_whole {
                    count.unpaid_whole += 1;
                }
            }
            self.revised(&kind, None);
        }
    }

    /// The counts alone, as a reader of them holds them: no order awaiting its label.
    pub fn counts(&self) -> Fills {
        Fills {
            open: BTreeMap::new(),
            flow: self.flow.clone(),
            activity: self.activity.clone(),
            pending_settlement: BTreeMap::new(),
            kinds: self.kinds.clone(),
            statistics: self.statistics.clone(),
            unmeasured: self.unmeasured,
        }
    }

    /// A digest of every count: the kinds in order, each with what was counted of it.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = crate::markout::Sha256::new();
        h.update(b"semarb:fill-counts:v8");
        h.update(self.flow.digest());
        h.update(self.activity.digest());
        h.update(self.unmeasured.to_le_bytes());
        for (kind, count) in self.kinds.iter() {
            crate::markout::field(&mut h, format!("{kind:?}").as_bytes());
            h.update(count.first.to_le_bytes());
            h.update(count.labels.to_le_bytes());
            h.update(count.whole.to_le_bytes());
            h.update(count.paid_labels.to_le_bytes());
            h.update(count.paid_whole.to_le_bytes());
            h.update(count.unpaid_labels.to_le_bytes());
            h.update(count.unpaid_whole.to_le_bytes());
        }
        h.finalize()
    }

    /// The markout panel dropped its pending actions: no order awaiting a label
    /// will receive one. Depletion windows and print flow are kept.
    pub fn drop_pending_labels(&mut self) {
        self.open.clear();
    }

    /// A gap of unstated extent: a new capture run, retired session books or
    /// counts installed without their observations. Every depletion window
    /// closes into its book's banked exposure, the print flow banks its
    /// observed segment, and no order awaiting its label receives one.
    pub fn interrupt(&mut self) {
        self.flow.gap();
        self.activity.interrupt();
        self.open.clear();
    }

    /// Share strength on each route and side, then condition on exact
    /// distance, spread, executable size and observed final award.
    pub fn laws(
        &self,
        view: &Folded,
        scoped: &Scoped,
        pricing: &CredalSet,
        routes: &RoundTrips,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        let mut priced = std::collections::HashSet::new();
        for law in &pricing.laws {
            if let Law::World { at, .. } = law {
                for (origin, key, _) in at.iter() {
                    priced.insert((origin.as_str(), key));
                }
            }
        }
        let snapshot = super::menu::PricingSnapshot::of_market(view)?;
        let (groups, refusals) = self.price_orders(
            &snapshot,
            scoped,
            &snapshot.index,
            &mut FillIndex::default(),
            routes,
            |origin, listing| priced.contains(&(origin, listing)),
            |_, _| Vec::new(),
        )?;
        Ok((CredalSet { laws: groups.iter().cloned().collect() }, refusals))
    }

    /// The frozen publisher supplies complete current incidence, including
    /// after missed parents. System One contributes row and combination
    /// laws, so only the forecast supplies the World events at this stage.
    pub fn laws_indexed(
        &self,
        snapshot: &super::menu::PricingSnapshot,
        scoped: &Scoped,
        forecast: &super::observation::ForecastDelta,
        books: &BookIndex,
        index: &mut FillIndex,
        routes: &RoundTrips,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        let incidence = forecast.incidence();
        let guards = forecast.guards();
        let priced_keys: std::collections::HashSet<(&str, &Key)> = incidence
            .iter()
            .filter_map(|((o, k), output)| (!output.laws.is_empty()).then_some((o.as_str(), k)))
            .collect();
        let stream_keys: std::collections::HashSet<(&str, &Key)> = guards
            .keys()
            .chain(incidence.keys())
            .map(|(o, k)| (o.as_str(), k))
            .collect();
        self.price_orders(
            snapshot,
            scoped,
            books,
            index,
            routes,
            |origin, listing| priced_keys.contains(&(origin, listing)),
            |origin, listing| {
                if stream_keys.contains(&(origin, listing)) {
                    forecast.streams_for(&(origin.to_owned(), listing.clone()))
                } else {
                    Vec::new()
                }
            },
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn price_orders(
        &self,
        snapshot: &super::menu::PricingSnapshot,
        scoped: &Scoped,
        books: &BookIndex,
        index: &mut FillIndex,
        routes: &RoundTrips,
        is_priced: impl Fn(&str, &Key) -> bool,
        streams_for: impl Fn(&str, &Key) -> Vec<activity::SeriesKey>,
    ) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
        let reads = evidence::LiveReads { fills: self, snapshot, books, routes };
        price(&reads, &self.statistics, scoped, index, is_priced, streams_for, None)
    }
}

/// Recompute the market and time dependent prior before looking up the
/// calibration. Bitwise inputs preserve the exact estimator evaluation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct BandInputs {
    trials: [(u64, u64); 3],
    center: u64,
    conditions: bool,
    immediate: bool,
    buy: bool,
}

/// Prefix totals for sizes at least as large as the proposed order.
/// Every trial enters once. A larger full fill is sufficient for the
/// smaller quantity. A partial is conservatively left out of the hits.
#[derive(Clone, Default)]
struct DepthEvidence {
    samples: Vec<(Q, Count)>,
    prefix: Vec<[Trials; 3]>,
}

impl DepthEvidence {
    fn replace(&mut self, size: Q, count: &Count) {
        let at = self.samples.partition_point(|(q, _)| q.compare(&size) == Cmp::Greater);
        if self.samples.get(at).is_some_and(|(q, _)| q == &size) {
            self.samples[at].1 = count.clone();
        } else {
            self.samples.insert(at, (size, count.clone()));
        }
        self.prefix.truncate(at);
        self.extend_prefix();
    }

    fn extend_prefix(&mut self) {
        while self.prefix.len() < self.samples.len() {
            let (_, count) = &self.samples[self.prefix.len()];
            let mut data = match self.prefix.last() {
                Some(data) => *data,
                None => [Trials::default(); 3],
            };
            data[0].include(Trials::counts(count.labels, count.whole));
            data[1].include(Trials::counts(count.paid_labels, count.paid_whole));
            data[2].include(Trials::counts(count.unpaid_labels, count.unpaid_whole));
            self.prefix.push(data);
        }
    }

    fn at_size(&self, quantity: &Q) -> [Trials; 3] {
        let end = self.samples.partition_point(|(q, _)| q.compare(quantity) != Cmp::Less);
        match end.checked_sub(1) {
            Some(i) => self.prefix[i],
            None => [Trials::default(); 3],
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Context {
    origin: String,
    buy: bool,
    immediate: bool,
    post_only: bool,
    through: Option<OrderedQ>,
    spread: Option<OrderedQ>,
}

impl Context {
    fn of(kind: &Kind) -> Result<Self, String> {
        let parse = |text: &str| intake::forecast::number(text).map(OrderedQ);
        Ok(Self {
            origin: kind.origin.clone(),
            buy: kind.buy,
            immediate: kind.immediate,
            post_only: kind.post_only,
            through: kind.through.as_deref().map(parse).transpose()?,
            spread: kind.spread.as_deref().map(parse).transpose()?,
        })
    }
}

type Cohort = (String, bool);
type ContextGroup = (String, bool, bool, bool);

#[derive(Default, Clone)]
struct Statistics {
    contexts: BTreeMap<Context, Arc<DepthEvidence>>,
    cohorts: BTreeSet<ContextGroup>,
    peers: BTreeMap<Cohort, Trials>,
}

impl Statistics {
    fn depth(&mut self, context: Context) -> &mut DepthEvidence {
        self.cohorts.insert((
            context.origin.clone(),
            context.buy,
            context.immediate,
            context.post_only,
        ));
        Arc::make_mut(self.contexts.entry(context).or_default())
    }

    fn has_group(&self, origin: &str, buy: bool, immediate: bool, post_only: bool) -> bool {
        if self.cohorts.is_empty() {
            return false;
        }
        self.cohorts
            .iter()
            .any(|(o, b, i, p)| *b == buy && *i == immediate && *p == post_only && o == origin)
    }

    fn peer(&self, group: &Cohort) -> Trials {
        match self.peers.get(group) {
            Some(trials) => *trials,
            None => Trials::default(),
        }
    }
}

// A weak read never pins the old statistics. Arc::make_mut disassociates
// readers on a write even when the writer has the only strong reference.
type DepthRead = (Context, Option<Weak<DepthEvidence>>);
struct Support {
    cold: Option<depth::ColdKey>,
    empty_groups: Box<[ContextGroup]>,
    depth: Box<[DepthRead]>,
    peers: Box<[(Cohort, Trials)]>,
}

impl Support {
    fn current(&self, statistics: &Statistics) -> bool {
        self.empty_groups
            .iter()
            .all(|group| !statistics.cohorts.contains(group))
            && self.peers.iter().all(|(group, prior)| {
                let next = statistics.peer(group);
                (next.n, next.hits) == (prior.n, prior.hits)
            })
            && self.depth.iter().all(|(context, prior)| {
                match (prior, statistics.contexts.get(context)) {
                    (Some(old), Some(new)) => std::ptr::eq(old.as_ptr(), Arc::as_ptr(new)),
                    (None, None) => true,
                    _ => false,
                }
            })
    }
}

#[derive(Default)]
pub struct FillIndex {
    seen: bool,
    directory: segments::Directory,
    segments: std::collections::HashMap<String, std::collections::HashMap<Key, segments::Cached>>,
    bands: BTreeMap<BandInputs, (Q, Q, Q)>,
}

impl FillIndex {
    /// Lightweight collection-size counts for `SEMARB_DESK_PROFILE` memory audits:
    /// `(cached_segments, band_entries)`.
    pub fn audit_counts(&self) -> (usize, usize) {
        let segs: usize = self.segments.values().map(std::collections::HashMap::len).sum();
        (segs, self.bands.len())
    }
}

/// Every fill law of the scope's menus, from what `reads` states of the market at one cut. The
/// live fold and a cut's owned [`FillEvidence`] read through the same function, so the worker
/// prices exactly what the fold would. `now` replaces each menu's instant for a cold IOC's age,
/// where the worker prices at an instant of its own.
fn price(
reads: &impl evidence::Reads,
statistics: &Arc<Statistics>,
scoped: &Scoped,
index: &mut FillIndex,
is_priced: impl Fn(&str, &Key) -> bool,
streams_for: impl Fn(&str, &Key) -> Vec<activity::SeriesKey>,
now: Option<u64>,
) -> Result<(FillLaws, BTreeMap<String, u64>), String> {
    let mut bands = BTreeMap::new();
    let mut bilateral = BTreeMap::<_, QuoteContacts>::new();
    let quotes = reads.quotes();
    for (origin, exercises, fill) in quotes.iter() {
        let mut offered: Offered = exercises.iter().map(|s| {
            (s.side == Side::Buy, format_ratio(&s.limit), format_ratio(&s.quantity))
        }).collect();
        offered.sort();
        for side in exercises {
            let filled = fill.as_ref().filter(|(selected, _)| *selected == side.side).map(|(_, q)| q);
            let cohort = bilateral.entry((origin.as_str(), offered.len(), side.side == Side::Buy)).or_default();
            cohort.cohort.observe(&side.quantity, filled);
            cohort.local.entry(offered.clone()).or_default().observe(&side.quantity, filled);
        }
    }
    let mut output = FillLaws::start(index);
    // Toggle the visit mark once per complete pass. Unchanged segments
    // stay in place, and only departures require a retirement sweep.
    index.seen = !index.seen;
    let previous: usize = index.segments.values().map(std::collections::HashMap::len).sum();
    let mut unvisited = previous;
    let mut replaced = 0;
    let mut visited = 0;
    let mut unchanged = 0;
    let mut totals = segments::RefusalTotals::default();
    let mut seen = BTreeSet::new();
    let contexts_empty = statistics.contexts.is_empty();
    for menu in &scoped.menus {
        if menu.alternatives.len() <= 1 {
            continue;
        }
        visited += 1;
        let at = match now {
            Some(ns) => ns,
            None => menu.at.monotonic_ns,
        };
        // Fast path for unchanged single-claim cached segments (zero String/Key/Q clones),
        // including O(1) clock-only template refresh for cold IOC books whose levels did not move.
        if let [claim] = menu.domain.claims.as_slice() {
            let origin = claim.origin.as_str();
            let listing = &claim.listing;
            if let Some(reused) = index
                .segments
                .get_mut(origin)
                .and_then(|by_listing| by_listing.get_mut(listing))
            {
                if reused.orders.ptr_eq(&menu.alternatives.identity())
                    && !reads.tracks(origin, listing)
                {
                    let priced = is_priced(origin, listing);
                    if reused.inputs.priced == priced
                        && reads.touch_eq(origin, listing, &reused.inputs.touch)
                        && reused.matches_statistics(statistics)
                    {
                        let update = if let Some(prior_cold) = reused.cold_key() {
                            if reads.rtt_ns(origin).is_none() {
                                if reads.cold_levels_match(origin, listing, prior_cold) {
                                    if prior_cold.floors_match(None) {
                                        Some(None)
                                    } else {
                                        Some(Some(None))
                                    }
                                } else {
                                    None
                                }
                            } else {
                                let coupled = streams_for(origin, listing);
                                match reads.cold_floors_if_same_levels(
                                    origin, listing, &coupled, at, priced, prior_cold,
                                ) {
                                    Some(new_floors) if prior_cold.floors_match(new_floors) => Some(None),
                                    Some(new_floors) => Some(Some(new_floors)),
                                    None => None,
                                }
                            }
                        } else {
                            Some(None)
                        };
                        let hit = match update {
                            Some(None) => true,
                            Some(Some(new_floors)) => reused.refresh_cold(new_floors),
                            None => false,
                        };
                        if hit {
                            if reused.seen != index.seen {
                                reused.seen = index.seen;
                                unvisited -= 1;
                            }
                            unchanged += 1;
                            output.push(&reused.segment, &mut totals);
                            continue;
                        }
                    }
                }
            }
        }
        let inputs = segments::Inputs::of(menu, reads, &is_priced, &index.segments);
        let cold = |origin: &str, listing: &Key| {
            let coupled = streams_for(origin, listing);
            reads.cold(origin, listing, &coupled, at)
        };
        if let Some(key) = &inputs {
            if let Some(reused) = index
                .segments
                .get_mut(key.name.0.as_str())
                .and_then(|by_listing| by_listing.get_mut(&key.name.1))
            {
                let prior = reused.seen != index.seen;
                if prior {
                    reused.seen = index.seen;
                    unvisited -= 1;
                }
                if reused.matches(menu, key, statistics, |prior_cold| {
                    let coupled = streams_for(&key.name.0, &key.name.1);
                    reads.cold_matches(&key.name.0, &key.name.1, &coupled, at, key.priced, prior_cold)
                }) {
                    unchanged += 1;
                    output.push(&reused.segment, &mut totals);
                    continue;
                }
                replaced += usize::from(prior);
            }
        }
        let mut cold_read: Option<depth::Pricing> = None;
        let mut cold_orders: Vec<OrderRef> = Vec::new();
        let mut pure_cold = inputs.is_some();
        let mut empty_groups: Vec<ContextGroup> = Vec::new();
        let mut depth_reads = Vec::new();
        let mut peer_reads = BTreeMap::new();
        let mut laws = Vec::new();
        let mut refusals = BTreeMap::new();
        let flush_deferred_cold = |cold_orders: &mut Vec<OrderRef>,
                                   cold_read: &Option<depth::Pricing>,
                                   conditions: bool,
                                   laws: &mut Vec<Law>,
                                   refusals: &mut BTreeMap<String, u64>| {
            if cold_orders.is_empty() {
                return;
            }
            let floors = cold_read
                .as_ref()
                .and_then(|pricing| pricing.floors_grid_opt(conditions));
            let deferred = std::mem::take(cold_orders);
            match floors {
                Some((lo, fav, unfav)) if lo > 0 => {
                    let lo_q = super::observation::grid_q(lo);
                    let fav_q = (fav > 0).then(|| super::observation::grid_q(fav));
                    let unfav_q = (unfav > 0).then(|| super::observation::grid_q(unfav));
                    for order in deferred {
                        laws.push(Law::Event {
                            parts: vec![Part {
                                order: order.clone(),
                                filled: Some(true),
                                paid: None,
                            }],
                            lower: lo_q.clone(),
                            upper: Q::one(),
                        });
                        let (positive, nonpositive) = if order.buy {
                            (&fav_q, &unfav_q)
                        } else {
                            (&unfav_q, &fav_q)
                        };
                        if let Some(lower) = positive {
                            laws.push(Law::ConditionalFill {
                                order: Box::new(order.clone()),
                                positive: true,
                                lower: lower.clone(),
                            });
                        }
                        if let Some(lower) = nonpositive {
                            laws.push(Law::ConditionalFill {
                                order: Box::new(order),
                                positive: false,
                                lower: lower.clone(),
                            });
                        }
                    }
                }
                Some(_) => {
                    *refusals
                        .entry("fill law: measured whole-fill floor is zero".into())
                        .or_default() +=
                        u64::try_from(deferred.len()).expect("cold orders fit u64");
                }
                None => {
                    *refusals
                        .entry("fill law: cold IOC missing latency or depletion rate".into())
                        .or_default() +=
                        u64::try_from(deferred.len()).expect("cold orders fit u64");
                }
            }
        };
        let menu_spread = (!contexts_empty).then(|| {
            inputs.as_ref().and_then(|k| {
                k.touch
                    .as_ref()
                    .and_then(|(b, a)| b.as_ref().zip(a.as_ref()).map(|(b, a)| OrderedQ(a.sub(b))))
            })
        }).flatten();
        // All settlement-bearing alternatives on a listing have one
        // owning scope. Delivery and RFQ bundles retain joint deduplication.
        let mut local_seen = BTreeSet::new();
        let unique = if inputs.is_some() { &mut local_seen } else { &mut seen };
        let mut seen_seq = BTreeSet::new();
        for (alt, leg_index, leg) in menu.alternatives.iter().flat_map(|alt| {
            alt.legs.iter().enumerate().map(move |(i, leg)| (alt, i, leg))
        }) {
            let contingent_parent = (alt.sequential && leg_index > 0).then(|| &alt.legs[0]);
            if let Some(parent) = contingent_parent {
                if !seen_seq.insert((
                    super::credal::OrderKey::sized(parent),
                    super::credal::OrderKey::sized(leg),
                )) {
                    continue;
                }
            } else if !unique.insert(super::credal::OrderKey::sized(leg)) {
                continue;
            }
            let order = OrderRef::of(leg);
            if order.solicitation.is_some() {
                let mut offered: Offered = alt.legs.iter().map(|s| {
                    (s.side == Side::Buy, format_ratio(&s.limit), format_ratio(&s.quantity))
                }).collect();
                offered.sort();
                bilateral.entry((&leg.origin, offered.len(), order.buy)).or_default()
                    .laws(&offered, order, &mut laws);
                continue;
            }
            let owned_touch;
            let (origin, listing, touch, conditions) = match &inputs {
                Some(k) => (k.name.0.as_str(), &k.name.1, k.touch.as_ref(), k.priced),
                None => {
                    owned_touch = reads.touch(&leg.origin, &leg.listing);
                    let priced = is_priced(&leg.origin, &leg.listing);
                    (leg.origin.as_str(), &leg.listing, owned_touch.as_ref(), priced)
                }
            };
            let bid = touch.and_then(|t| t.0.as_ref());
            let ask = touch.and_then(|t| t.1.as_ref());
            let opposite = if order.buy { ask } else { bid };
            let trials = if !statistics.has_group(
                &leg.origin,
                order.buy,
                order.immediate,
                order.post_only,
            ) {
                if inputs.is_some()
                    && !empty_groups.iter().any(|(o, b, i, p)| {
                        *b == order.buy
                            && *i == order.immediate
                            && *p == order.post_only
                            && o == &leg.origin
                    })
                {
                    empty_groups.push((
                        leg.origin.clone(),
                        order.buy,
                        order.immediate,
                        order.post_only,
                    ));
                }
                [Trials::default(); 3]
            } else {
                let spread = match &inputs {
                    Some(_) => menu_spread.clone(),
                    None => bid.zip(ask).map(|(b, a)| OrderedQ(a.sub(b))),
                };
                let context = Context {
                    origin: leg.origin.clone(),
                    buy: order.buy,
                    immediate: order.immediate,
                    post_only: order.post_only,
                    through: opposite.map(|p| OrderedQ(if order.buy { leg.limit.sub(p) } else { p.sub(&leg.limit) })),
                    spread,
                };
                let observed = statistics.contexts.get(&context);
                let out = match observed {
                    Some(data) => data.at_size(&leg.quantity),
                    None => [Trials::default(); 3],
                };
                if inputs.is_some() {
                    depth_reads.push((context, observed.map(Arc::downgrade)));
                }
                out
            };
            let local = trials[0];
            let mut missing_contact = false;
            let mut estimated = |prior: f64| {
                let key = BandInputs {
                    trials: trials.map(|sample| (sample.n.to_bits(), sample.hits.to_bits())),
                    center: prior.to_bits(), conditions, immediate: order.immediate, buy: order.buy,
                };
                bands.entry(key).or_insert_with(|| {
                    if let Some(values) = index.bands.remove(&key) {
                        return values;
                    }
                    let [local, paid, unpaid] = trials;
                    if order.immediate {
                        let marginal = down(local.band(prior).0);
                        let conditional = |trials: Trials| {
                            if trials.n == 0.0 {
                                return Q::zero();
                            }
                            down(trials.band(prior).0)
                        };
                        (marginal, conditional(paid), conditional(unpaid))
                    } else {
                        let marginal = resting::floor(local, prior);
                        let conditional = |sample: Trials| {
                            if sample.n == 0.0 {
                                return Q::zero();
                            }
                            resting::floor(sample, prior)
                        };
                        (marginal, conditional(paid), conditional(unpaid))
                    }
                }).clone()
            };
            let (marginal, positive, nonpositive) = if order.immediate {
                let marketable = if order.buy {
                    ask.is_some_and(|px| leg.limit.compare(px) != Cmp::Less)
                } else {
                    bid.is_some_and(|px| leg.limit.compare(px) != Cmp::Greater)
                };
                if !marketable {
                    *refusals
                        .entry("fill law: IOC lacks opposing executable depth".into())
                        .or_default() += 1;
                    continue;
                }
                let group = (order.origin.clone(), order.buy);
                let cohort = statistics.peer(&group);
                if inputs.is_some() {
                    peer_reads.insert(group, cohort);
                }
                if let Some(parent) = contingent_parent {
                    let parent_rtt = reads.rtt_ns(&parent.origin);
                    if local.n == 0.0 && cohort.n == 0.0 {
                        let mut direct = depth::Pricing::new(
                            cold(origin, listing).with_extra_delay(parent_rtt),
                        );
                        match direct.bounds(order.buy, &leg.limit, &leg.quantity, conditions) {
                            Ok(bounds) => bounds,
                            Err(reason) => {
                                *refusals.entry(reason.into()).or_default() += 1;
                                continue;
                            }
                        }
                    } else {
                        let base_pricing = depth::Pricing::new(cold(origin, listing));
                        let Some(extra_ns) = parent_rtt else {
                            *refusals
                                .entry("fill law: cold IOC missing latency or depletion rate".into())
                                .or_default() += 1;
                            continue;
                        };
                        let Some(decay) = base_pricing.read.delay_survival(extra_ns) else {
                            *refusals
                                .entry("fill law: cold IOC missing latency or depletion rate".into())
                                .or_default() += 1;
                            continue;
                        };
                        let prior_base = match base_pricing.floors_grid_opt(conditions) {
                            Some((lo, _, _)) if lo > 0 => {
                                q_f64(&super::observation::grid_q(lo))
                            }
                            Some(_) | None => IOC,
                        };
                        estimated(cohort.siblings(local, prior_base) * decay)
                    }
                } else if local.n == 0.0 && cohort.n == 0.0 {
                    if pure_cold {
                        let read = cold_read.get_or_insert_with(|| depth::Pricing::new(cold(origin, listing)));
                        if !read.covers(order.buy, &leg.limit, &leg.quantity) {
                            *refusals
                                .entry("fill law: displayed depth below size".into())
                                .or_default() += 1;
                        } else {
                            cold_orders.push(order);
                        }
                        continue;
                    }
                    let mut direct;
                    let read = if inputs.is_some() {
                        cold_read.get_or_insert_with(|| depth::Pricing::new(cold(origin, listing)))
                    } else {
                        direct = depth::Pricing::new(cold(origin, listing));
                        &mut direct
                    };
                    match read.bounds(order.buy, &leg.limit, &leg.quantity, conditions) {
                        Ok(bounds) => bounds,
                        Err(reason) => {
                            *refusals.entry(reason.into()).or_default() += 1;
                            continue;
                        }
                    }
                } else {
                    if pure_cold {
                        flush_deferred_cold(&mut cold_orders, &cold_read, conditions, &mut laws, &mut refusals);
                        pure_cold = false;
                    }
                    let mut direct;
                    let read = if inputs.is_some() {
                        cold_read.get_or_insert_with(|| depth::Pricing::new(cold(origin, listing)))
                    } else {
                        direct = depth::Pricing::new(cold(origin, listing));
                        &mut direct
                    };
                    let prior_base = match read.floors_grid_opt(conditions) {
                        Some((lo, _, _)) if lo > 0 => q_f64(&super::observation::grid_q(lo)),
                        Some(_) | None => IOC,
                    };
                    estimated(cohort.siblings(local, prior_base))
                }
            } else {
                match reads.contact(leg, menu.at) {
                    Some(flow) => estimated(flow.whole),
                    None => {
                        missing_contact = true;
                        estimated(0.0)
                    }
                }
            };
            if let Some(parent) = contingent_parent {
                if pure_cold {
                    flush_deferred_cold(&mut cold_orders, &cold_read, conditions, &mut laws, &mut refusals);
                    pure_cold = false;
                }
                let parent_ref = OrderRef::of(parent);
                if marginal.is_positive() {
                    laws.push(Law::SequentialFill {
                        parent: Box::new(parent_ref.clone()),
                        child: Box::new(order.clone()),
                        lower: marginal,
                    });
                } else {
                    *refusals
                        .entry("fill law: measured whole-fill floor is zero".into())
                        .or_default() += 1;
                }
                for (positive, lower) in [(true, positive), (false, nonpositive)] {
                    if lower.is_positive() {
                        laws.push(Law::SequentialConditionalFill {
                            parent: Box::new(parent_ref.clone()),
                            child: Box::new(order.clone()),
                            positive,
                            lower,
                        });
                    }
                }
                continue;
            }
            if pure_cold
                && (marginal.is_positive() || positive.is_positive() || nonpositive.is_positive())
            {
                flush_deferred_cold(&mut cold_orders, &cold_read, conditions, &mut laws, &mut refusals);
                pure_cold = false;
            }
            if marginal.is_positive() {
                laws.push(Law::Event {
                    parts: vec![Part {
                        order: order.clone(),
                        filled: Some(true),
                        paid: None,
                    }],
                    lower: marginal,
                    upper: Q::one(),
                });
            } else {
                let reason = if missing_contact {
                    "fill law: no contact evidence for resting order"
                } else {
                    "fill law: measured whole-fill floor is zero"
                };
                *refusals.entry(reason.into()).or_default() += 1;
            }
            for (positive, lower) in [(true, positive), (false, nonpositive)] {
                if lower.is_positive() {
                    laws.push(Law::ConditionalFill {
                        order: Box::new(order.clone()),
                        positive,
                        lower,
                    });
                }
            }
        }
        let (segment, template) = if let (true, Some(key)) = (pure_cold && cold_read.is_some(), &inputs) {
            let floors = cold_read
                .as_ref()
                .and_then(|pricing| pricing.floors_grid_opt(key.priced));
            let template = Arc::new(super::joint::ColdTemplate::new(
                key.name.1.clone(),
                cold_orders,
                refusals,
            ));
            let seg = segments::cold_segment(&template, floors);
            (seg, Some(template))
        } else {
            if !cold_orders.is_empty() {
                let cond = inputs.as_ref().is_some_and(|k| k.priced);
                flush_deferred_cold(&mut cold_orders, &cold_read, cond, &mut laws, &mut refusals);
            }
            (
                segments::Segment::new(super::joint::FillBlock::new(laws), refusals),
                None,
            )
        };
        output.push(&segment, &mut totals);
        if let Some(inputs) = inputs {
            depth_reads.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            depth_reads.dedup_by(|a, b| a.0 == b.0);
            let support = Support {
                cold: cold_read.map(|pricing| pricing.read.cold_key(inputs.priced)),
                empty_groups: empty_groups.into_boxed_slice(),
                depth: depth_reads.into_boxed_slice(),
                peers: peer_reads.into_iter().collect(),
            };
            let origin_key = inputs.name.0.clone();
            let listing_key = inputs.name.1.clone();
            let cached = inputs.bind(menu, segment, index.seen, support, statistics, template);
            let by_listing = match index.segments.get_mut(origin_key.as_str()) {
                Some(map) => map,
                None => index.segments.entry(origin_key).or_default(),
            };
            by_listing.insert(listing_key, cached);
        }
    }
    if unvisited != 0 {
        for by_listing in index.segments.values_mut() {
            by_listing.retain(|_, cached| cached.seen == index.seen);
        }
        index.segments.retain(|_, by_listing| !by_listing.is_empty());
    }
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        eprintln!("fill_segments {}", serde_json::json!({
            "cut": scoped.cut, "visited": visited, "withdrawn": unvisited,
            "invalidated": replaced + unvisited,
            "recomputed": visited - unchanged, "unchanged": unchanged,
        }));
    }
    output.publish(index);
    index.bands = bands;
    Ok((output, totals.into_map()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::markout::bound::bound;
    use crate::outcome::credal::total_risk;
    use exact::num::{PosMag, PosQ, Sign};

    // First three Kalshi TCP samples in tape 20261215T194523Z,
    // ledger_00000006. The middle order statistic is neither extreme.
    pub(super) fn timings() -> Routes {
        let mut routes = Routes::default();
        for (cut, monotonic_ns, rtt_ns) in [
            (0, 13_302_485_414_697, 32_434_000),
            (1, 13_302_485_427_701, 35_162_000),
            (2, 13_302_485_448_681, 10_838_000),
        ] {
            routes.record(crate::markout::latency::Sample {
                origin: "kalshi".into(), cut, rtt_ns, at: tape::clock::Stamp { wall_ns: 0, monotonic_ns },
            }).unwrap();
        }
        routes
    }

    pub(super) fn tracked(view: &Folded, leg: &crate::outcome::Leg) -> Fills {
        let mut fills = Fills::default();
        let name = (leg.origin.clone(), leg.listing.clone());
        let books = BookIndex::at(view);
        let (stream_id, epoch) = books.clocks.continuity(&name).unwrap();
        let now = books.observed(&name).unwrap();
        let listing = exact::name::Agreement::of(exact::name::Scoped::of(&name.1.0, &name.1.1));
        for (receipt, monotonic_ns) in [(0, now - 1_000_000_000), (1, now)] {
            fills.activity.publish(&name.0, &listing, epoch, activity::Made {
                stream_id, receipt, monotonic_ns,
            });
        }
        fills
    }

    #[test]
    fn recorded_size_rejects_aliases_and_peer_updates_match_cold_at_binary64_boundary() {
        let (_, _, leg) = crate::outcome::tests::decision::one_take(10);
        let kind = Kind {
            origin: leg.origin.clone(), buy: true, immediate: true, post_only: false,
            through: Some("0".into()), spread: None, quantity: format_ratio(&leg.quantity),
        };
        let limit = 1_u64 << f64::MANTISSA_DIGITS;
        let count = Count {
            first: 0, labels: limit - 1, whole: limit - 1, paid_labels: 0, paid_whole: 0,
            unpaid_labels: 0, unpaid_whole: 0,
        };
        let root = Arc::new(BTreeMap::from([(kind.clone(), count.clone())]));
        let mut fills = Fills::default();
        fills.replace_counts(root.clone()).unwrap();
        let mut duplicate = root.clone();
        let alias = Kind { through: Some("0/1".into()), ..kind.clone() };
        Arc::make_mut(&mut duplicate).insert(alias, count);
        assert_eq!(fills.replace_counts(duplicate).unwrap_err(), "duplicate fill observation coordinate");
        assert!(Arc::ptr_eq(&root, fills.kinds()));

        // At limit + 1 the integer rounds down. Adding another one in
        // binary64 alone would lose both observations.
        let cohort = (kind.origin.clone(), kind.buy);
        for labels in [limit, limit + 1, limit + 2] {
            let row = Arc::make_mut(&mut fills.kinds).get_mut(&kind).unwrap();
            row.labels = labels;
            row.whole = labels;
            fills.revised(&kind, Some(true));
            let mut cold = Fills::default();
            cold.replace_counts(fills.kinds().clone()).unwrap();
            let actual = fills.statistics.peers[&cohort];
            let expected = cold.statistics.peers[&cohort];
            assert_eq!(actual.n.to_bits(), expected.n.to_bits());
            assert_eq!(actual.hits.to_bits(), expected.hits.to_bits());
        }
    }

    #[test]
    fn recorded_take_reuses_fill_rows_and_rebinds_after_withdrawal() {
        use crate::outcome::{joint::{assemble, LawBook, PricingCut}, tests::{decision::one_take, eth_market}};
        use exact::schema::{BookExtent, BookLevel};

        let (mut scoped, bankroll, leg) = one_take(10);
        scoped.menus[0].at.monotonic_ns = 13_303_485_448_681;
        let routes = timings().before(3);
        let (_, listing, _, _, _, ask, bid) = eth_market();
        let mut view = Folded::default();
        let level = |price| BookLevel { price, qty: leg.quantity.clone() };
        view.apply(1, scoped.menus[0].at, &Event::BookSnapshot {
            origin: leg.origin.clone(), listing, stream_id: 1, extent: BookExtent::Full,
            bids: vec![level(bid)], asks: vec![level(ask)], sequence: Some(1),
        });
        let books = BookIndex::at(&view);
        let snapshot = crate::outcome::menu::PricingSnapshot::of_market(&view).unwrap();
        let fills = tracked(&view, &leg);
        let mut cache = FillIndex::default();
        let mut price = |priced| fills.price_orders(&snapshot, &scoped, &books, &mut cache, &routes, |_, _| priced, |_, _| Vec::new()).unwrap();
        let (first, _) = price(true);
        let (second, counts) = price(true);
        assert!(first.law_count() > 0);
        assert!(std::ptr::eq(first.iter().next().unwrap(), second.iter().next().unwrap()));
        let (fresh, expected) = fills.price_orders(&snapshot, &scoped, &books, &mut FillIndex::default(), &routes, |_, _| true, |_, _| Vec::new()).unwrap();
        assert_eq!(counts, expected);
        let dense = CredalSet { laws: fresh.iter().cloned().collect() };
        let rates = BTreeMap::new();
        let cold = assemble(&scoped, &bankroll, &dense, &rates).unwrap();
        let active = LawBook::with_fills(&[], Some(&second), &[]);
        let warm = PricingCut::new(&scoped, &bankroll).assemble_bounded(&active, &rates, None).unwrap().unwrap();
        assert!(cold.problem.domain == warm.problem.domain);
        let (withdrawn, _) = price(false);
        assert_eq!(withdrawn.law_count(), second.law_count());
        assert_eq!(
            cache.segments.values().map(std::collections::HashMap::len).sum::<usize>(),
            1
        );
        let mut empty = scoped;
        let menus = std::mem::take(&mut empty.menus);
        let (retired, _) = fills.price_orders(&snapshot, &empty, &books, &mut cache, &routes, |_, _| true, |_, _| Vec::new()).unwrap();
        assert_eq!(retired.law_count(), 0);
        assert!(cache.segments.is_empty());
        empty.menus = menus;
        let (restored, _) = fills.price_orders(&snapshot, &empty, &books, &mut cache, &routes, |_, _| true, |_, _| Vec::new()).unwrap();
        assert_eq!(restored.law_count(), first.law_count());
        assert!(!std::ptr::eq(first.iter().next().unwrap(), restored.iter().next().unwrap()));
    }

    #[test]
    fn changed_arrival_and_settlement_reprice_only_dependent_take_rows() {
        use crate::outcome::tests::{decision::one_take, eth_market};
        use exact::schema::{BookExtent, BookLevel};
        let (mut scoped, _, leg) = one_take(10);
        scoped.menus[0].at.monotonic_ns = 13_303_485_448_681;
        let routes = timings().before(3);
        let (_, listing, _, _, _, ask, bid) = eth_market();
        let mut view = Folded::default();
        let level = |price| BookLevel { price, qty: leg.quantity.clone() };
        view.apply(1, scoped.menus[0].at, &Event::BookSnapshot {
            origin: leg.origin.clone(), listing, stream_id: 1, extent: BookExtent::Full,
            bids: vec![level(bid.clone())], asks: vec![level(ask.clone())], sequence: Some(1),
        });
        let books = BookIndex::at(&view);
        let snapshot = crate::outcome::menu::PricingSnapshot::of_market(&view).unwrap();
        let price = |fills: &Fills, index: &mut FillIndex| {
            fills.price_orders(&snapshot, &scoped, &books, index, &routes, |_, _| true, |_, _| Vec::new()).unwrap().0
        };
        let bounds = |rows: &FillLaws| rows.iter().map(|law| match law {
            Law::Event { lower, .. } | Law::SequentialFill { lower, .. } => (None, lower.clone()),
            Law::ConditionalFill { positive, lower, .. }
            | Law::SequentialConditionalFill { positive, lower, .. } => (Some(*positive), lower.clone()),
            Law::World { .. } | Law::Rows { .. } | Law::Combination { .. }
            | Law::Contact { .. } | Law::Accrual(_) => panic!("unexpected take law"),
        }).collect::<Vec<_>>();
        let mut fills = tracked(&view, &leg);
        let mut cache = FillIndex::default();
        let first = price(&fills, &mut cache);
        let kind = Kind {
            origin: leg.origin.clone(), buy: true, immediate: true, post_only: false,
            through: through(true, &leg.limit, Some(&bid), Some(&ask)),
            spread: spread(Some(&bid), Some(&ask)), quantity: format_ratio(&leg.quantity),
        };
        let arrival = |fills: &mut Fills, key: &Kind, whole: bool| {
            let first = u64::try_from(fills.kinds.len()).unwrap();
            let count = Arc::make_mut(&mut fills.kinds).entry(key.clone()).or_insert(Count {
                first, labels: 0, whole: 0, paid_labels: 0, paid_whole: 0,
                unpaid_labels: 0, unpaid_whole: 0,
            });
            count.labels += 1;
            count.whole += u64::from(whole);
            fills.revised(key, Some(whole));
        };
        let verify = |live: &Fills, cache: &mut FillIndex| {
            let mut cold = tracked(&view, &leg);
            cold.replace_counts(live.kinds().clone()).unwrap();
            let actual = price(live, cache);
            let expected = price(&cold, &mut FillIndex::default());
            assert!(bounds(&actual) == bounds(&expected));
            actual
        };
        arrival(&mut fills, &Kind { buy: false, ..kind.clone() }, true);
        let other = verify(&fills, &mut cache);
        assert!(std::ptr::eq(first.iter().next().unwrap(), other.iter().next().unwrap()));
        arrival(&mut fills, &kind, true);
        let after = verify(&fills, &mut cache);
        assert!(bounds(&first) != bounds(&after));
        let pinned = fills.counts();
        Arc::make_mut(&mut fills.kinds).get_mut(&kind).unwrap().paid_labels = 1;
        Arc::make_mut(&mut fills.kinds).get_mut(&kind).unwrap().paid_whole = 1;
        fills.revised(&kind, None);
        let graded = verify(&fills, &mut cache);
        assert!(bounds(&after) != bounds(&graded));
        assert!(bounds(&after) == bounds(&verify(&pinned, &mut cache)));
        // Positive + adversarial control on a 60 s calm book: winning Fill #1 must NOT crash off
        // the old hardcoded `IOC = 0.72` cliff (~0.51), while real missed fills pull it down cleanly.
        let mut calm_fills = Fills::default();
        let name = (leg.origin.clone(), leg.listing.clone());
        let (stream_id, epoch) = books.clocks.continuity(&name).unwrap();
        let now_ns = books.observed(&name).unwrap();
        let listing_ag = exact::name::Agreement::of(exact::name::Scoped::of(&name.1.0, &name.1.1));
        calm_fills.activity.publish(&name.0, &listing_ag, epoch, activity::Made {
            stream_id, receipt: 0, monotonic_ns: now_ns - 60_000_000_000,
        });
        calm_fills.activity.publish(&name.0, &listing_ag, epoch, activity::Made {
            stream_id, receipt: 1, monotonic_ns: now_ns,
        });
        let calm_cold = q_f64(&bounds(&price(&calm_fills, &mut FillIndex::default()))[0].1);
        assert!(calm_cold > 0.95, "60 s calm book cold survival: {calm_cold}");
        arrival(&mut calm_fills, &kind, true);
        let calm_after = q_f64(&bounds(&price(&calm_fills, &mut FillIndex::default()))[0].1);
        assert!(
            calm_after > 0.90,
            "first successful IOC fill on calm book must not crash to 0.72 cliff: got {calm_after}"
        );
        for _ in 0..5 {
            arrival(&mut calm_fills, &kind, false);
        }
        let calm_missed = q_f64(&bounds(&price(&calm_fills, &mut FillIndex::default()))[0].1);
        assert!(
            calm_missed < 0.55,
            "real missed fills must sharply reduce floor: before={calm_after}, after={calm_missed}"
        );
        fills.replace_counts(Arc::default()).unwrap();
        assert!(bounds(&first) == bounds(&verify(&fills, &mut cache)));
    }

    #[test]
    fn settled_joint_counts_distinguish_clean_fills_from_adverse_selection_in_k() {
        // Verify that our conditional fill bounds tighten when fills occur on winners (clean take)
        // and reflect adverse selection when fills occur predominantly on losers.
        let alpha = total_risk().over(Sign::Pos, &PosQ::whole(PosMag::from_u64(10).unwrap()));
        // Clean IOC take: 192/200 fills on winners, 190/200 fills on losers.
        let q_pos_lo = bound(200, 192, &alpha).unwrap();
        let q_neg_hi = Q::one().sub(&bound(200, 10, &alpha).unwrap());
        assert!(
            crate::outcome::observation::q_f64(&q_pos_lo) > 0.80,
            "clean take should have high P(fill | paid) lower bound: {}",
            crate::outcome::observation::q_f64(&q_pos_lo)
        );
        // Adverse-selected resting quote: 8/200 fills on winners, 192/200 fills on losers.
        let adv_pos_hi = Q::one().sub(&bound(200, 192, &alpha).unwrap());
        let adv_neg_lo = bound(200, 192, &alpha).unwrap();
        assert!(
            adv_pos_hi.compare(&adv_neg_lo) == Cmp::Less,
            "adverse selection puts P(fill|paid) strictly below P(fill|!paid)"
        );
        assert!(q_neg_hi.compare(&Q::one()) != Cmp::Greater);
    }

    #[test]
    fn a_single_measured_hit_gives_evidence_only_for_its_measured_category() {
        let count = Count {
            first: 0,
            labels: 1,
            whole: 1,
            paid_labels: 1,
            paid_whole: 1,
            unpaid_labels: 0,
            unpaid_whole: 0,
        };
        let mut observations = DepthEvidence::default();
        observations.replace(Q::one(), &count);
        let [all, positive, nonpositive] = observations.at_size(&Q::one());
        assert!(all.hits > 0.0 && positive.hits == all.hits && nonpositive.n == 0.0);
        assert_eq!(observations.at_size(&Q::from_u64(2))[0].n, 0.0);
    }
}

use super::observation::checkpoint::record;
record!(Open { listing, kind, arrival_ns, quantity });
record!(Kind { origin, buy, immediate, post_only, through, spread, quantity });
record!(Count { first, labels, whole, paid_labels, paid_whole, unpaid_labels, unpaid_whole });
record!(Fills { open, flow, activity, pending_settlement, kinds, unmeasured; derive statistics });
