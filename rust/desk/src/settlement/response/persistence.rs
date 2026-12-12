//! Displayed execution opportunities, not fills. A success witnesses that
//! every observed native book along one contiguous receipt path could have
//! absorbed the entire ordered basket, at its limits, through at least the
//! requested horizon. No assumption about unseen exchange events or queue
//! priority. Call once per envelope, on the same tape/run, before any filter.
use super::Leg;
use exact::instant::UtcInstant;
use exact::name::{Agreement, Scoped};
use exact::num::{Cmp, Mag, Q};
use exact::schema::{BookLevel, Side};
use view::{liquidity::retired, Book, ScheduledTradingClose, VenueTermRule, View};

#[derive(PartialEq, Eq)]
struct Route {
    native: Agreement,
    origin: String,
    canonical: Agreement,
    mirror: Option<(Vec<Mag>, Q)>,
}

fn open(view: &View, origin: &str, id: &Agreement, at: &UtcInstant) -> bool {
    view.listing(id).is_some_and(|listing| {
        !retired(view, origin, &listing, at)
            && match listing.scheduled_trading_close() {
                ScheduledTradingClose::Declared(close) => at.strictly_before(&close),
                ScheduledTradingClose::Conflicting(_) => false,
                ScheduledTradingClose::Absent => true,
            }
    })
}

fn route(view: &View, at: &UtcInstant, origin: &str, native: &Agreement) -> Option<Route> {
    if !open(view, origin, native, at) {
        return None;
    }
    let (canonical, mirror) = match view.shared_book_mirror_binding(origin, native, at) {
        Err(_) => return None,
        Ok(Some(m)) => {
            let VenueTermRule::SharedBookMirror(rule) = m.term.rule else {
                return None;
            };
            if !open(view, origin, &m.canonical_listing, at) {
                return None;
            }
            (m.canonical_listing, Some((m.records, rule.full_payout)))
        }
        Ok(None) => (native.clone(), None),
    };
    Some(Route {
        native: native.clone(),
        origin: origin.to_owned(),
        canonical,
        mirror,
    })
}

/// A prefix demand, not a marginal size. Earlier instructions at looser
/// limits still consume the best levels before a later, tighter instruction.
struct Demand {
    limit: Q,
    through: Q,
}

fn covers(levels: &[BookLevel], demands: &[Demand], buy: bool) -> bool {
    let mut cursor = 0;
    let mut available = Q::zero();
    for d in demands {
        while available.compare(&d.through) == Cmp::Less {
            let Some(level) = levels.get(cursor) else {
                return false;
            };
            if !level.qty.is_positive() {
                return false;
            }
            available = available.add(&level.qty);
            cursor += 1;
        }
        let price = &levels[cursor - 1].price;
        if price.compare(&d.limit) == if buy { Cmp::Greater } else { Cmp::Less } {
            return false;
        }
    }
    true
}

struct Ladder {
    origin: String,
    listing: Agreement,
    stream: u64,
    epoch: u64,
    run: u64,
    sequence: u64,
    cut: u64,
    buy: Vec<Demand>,
    sell: Vec<Demand>,
    covered_until: u64,
    sent: Option<u64>,
}

impl Ladder {
    fn new(book: &Book, start: u64) -> Option<Self> {
        Some(Self {
            origin: book.origin.clone(),
            listing: book.listing.clone(),
            stream: book.stream_id,
            epoch: book.epoch,
            run: book.sequence_run()?,
            sequence: book.last_sequence?,
            cut: book.cut,
            buy: Vec::new(),
            sell: Vec::new(),
            covered_until: start,
            sent: book.sending_wall_ns(),
        })
    }

    fn enough(&self, book: &Book) -> bool {
        if let (Some(bid), Some(ask)) = (book.bids.first(), book.asks.first()) {
            if bid.price.compare(&ask.price) != Cmp::Less {
                return false;
            }
        }
        covers(&book.asks, &self.buy, true) && covers(&book.bids, &self.sell, false)
    }

    fn advance(&mut self, view: &View, now: u64) -> bool {
        let Some(b) = view.book(&self.origin, &self.listing) else {
            return false;
        };
        if b.stream_id != self.stream
            || b.epoch != self.epoch
            || b.sequence_run() != Some(self.run)
            || b.updated_at.monotonic_ns > now
        {
            return false;
        }
        if self.cut == b.cut {
            return b.last_sequence == Some(self.sequence);
        }
        let Some(seq) = b.last_sequence else {
            return false;
        };
        if b.cut <= self.cut
            || b.cut.checked_add(1) != Some(view.cut_u64())
            || seq <= self.sequence
            || !self.enough(b)
        {
            return false;
        }
        self.cut = b.cut;
        self.sequence = seq;
        self.sent = b.sending_wall_ns();
        // A delayed callback with an older raw clock cannot by itself
        // certify fresh liquidity at the prefix maximum of another feed.
        self.covered_until = self.covered_until.max(b.updated_at.monotonic_ns);
        true
    }
}

#[derive(Default)]
struct Menu {
    routes: Vec<Route>,
    books: Vec<Ladder>,
}

impl Menu {
    fn compile(view: &View, legs: &[Leg], start: u64) -> Option<Self> {
        let at = view.current_utc()?;
        let mut menu = Self::default();
        for leg in legs {
            let native = Agreement::of(Scoped::of(&leg.listing.0, &leg.listing.1));
            let binding = route(view, &at, &leg.origin, &native)?;
            if let Some(seq) = leg.book_seq {
                if view.book(&leg.origin, &native)?.cut != seq {
                    return None;
                }
            }
            let b = view.book(&leg.origin, &binding.canonical)?;
            if b.cut >= view.cut_u64() || b.updated_at.monotonic_ns > start {
                return None;
            }
            let slot = menu
                .books
                .iter()
                .position(|x| x.origin == b.origin && x.listing == b.listing);
            let i = match slot {
                Some(i) => i,
                None => {
                    menu.books.push(Ladder::new(b, start)?);
                    menu.books.len() - 1
                }
            };
            let buy = matches!(leg.side, Side::Buy);
            let (buy, limit) = match &binding.mirror {
                Some((_, payout)) => (!buy, payout.sub(&leg.limit)),
                None => (buy, leg.limit.clone()),
            };
            let book = &mut menu.books[i];
            let demands = if buy { &mut book.buy } else { &mut book.sell };
            let through = match demands.last() {
                None => leg.quantity.clone(),
                Some(d) => d.through.add(&leg.quantity),
            };
            demands.push(Demand { limit, through });
            if !menu.routes.contains(&binding) {
                menu.routes.push(binding);
            }
        }
        for book in &menu.books {
            if !book.enough(view.book(&book.origin, &book.listing)?) {
                return None;
            }
        }
        Some(menu)
    }
}

/// The caller owns tape identity, reset handling and the precommitted
/// start/horizon. An invalidated opportunity never resurrects on replenishment.
pub struct Exposure {
    next: u64,
    stamp: u64,
    until: u64,
    menu: Option<Menu>,
    initial: bool,
    end: Option<bool>,
    gateway: Option<Gateway>,
}

// A gateway timestamp has millisecond resolution. Include a full quantum
// in either direction; do not assume truncation versus rounding. The source
// clock error is a precommitted model assumption, not a measured venue RTT.
struct Gateway {
    first: u64,
    run: u64,
    through: u64,
    error: u64,
    age: u64,
}
impl Gateway {
    fn lower(&self, sent: Option<u64>) -> Option<u64> {
        sent?.checked_sub(self.error)
    }
    fn fresh(&self, sent: Option<u64>, latest: u64) -> bool {
        self.lower(sent)
            .is_some_and(|s| s <= latest && latest - s <= self.age)
    }
}

impl Exposure {
    /// A tight interval around a clock with a large offset is not a tight
    /// interval around UTC. Only clocks measured in this capture run count.
    pub(super) fn clock_error(view: &View, run: u64) -> Option<u64> {
        view.clock_truths()
            .values()
            .filter(|c| c.cut > run)
            .map(|c| c.offset_ns?.unsigned_abs().checked_add(c.uncertainty_ns?))
            .try_fold(None, |largest: Option<u64>, n| {
                let n = n?;
                Some(Some(match largest {
                    Some(bound) => bound.max(n),
                    None => n,
                }))
            })?
    }
    pub fn start(view: &View, legs: &[Leg], start_ns: u64, until_ns: u64) -> Result<Self, String> {
        if until_ns <= start_ns
            || legs.is_empty()
            || legs.iter().any(|l| {
                !l.quantity.is_positive()
                    || l.origin.is_empty()
                    || l.listing.0.is_empty()
                    || l.listing.1.is_empty()
            })
        {
            return Err("invalid opportunity query".into());
        }
        let menu = Menu::compile(view, legs, start_ns);
        let initial = menu.is_some();
        Ok(Self {
            next: view.cut_u64(),
            stamp: start_ns,
            until: until_ns,
            menu,
            initial,
            end: (!initial).then_some(false),
            gateway: None,
        })
    }

    /// Both the raw receipt and the gateway must witness the horizon. A
    /// backlog can otherwise turn yesterday's packet into today's success.
    pub(super) fn with_clock(
        mut self,
        wall: u64,
        run: u64,
        uncertainty: Option<u64>,
        source_error: u64,
        age: u64,
    ) -> Self {
        let gate = uncertainty.and_then(|u| {
            let first = wall.checked_add(u)?;
            Some(Gateway {
                first,
                run,
                through: first.checked_add(self.until - self.stamp)?,
                error: source_error.checked_add(1_000_000)?,
                age,
            })
        });
        if !gate.as_ref().is_some_and(|g| {
            self.menu
                .as_ref()
                .is_some_and(|m| m.books.iter().all(|b| g.fresh(b.sent, g.first)))
        }) {
            self.initial = false;
            self.end = Some(false);
        }
        self.gateway = gate;
        self
    }

    pub fn start_covered(&self) -> bool {
        self.initial
    }

    pub fn observe(&mut self, view: &View, now_ns: u64) -> Result<Option<bool>, String> {
        if let Some(done) = self.end {
            return Ok(Some(done));
        }
        if self.next.checked_add(1) != Some(view.cut_u64()) || now_ns < self.stamp {
            self.menu = None;
            return Err("noncontiguous opportunity evidence".into());
        }
        self.next = view.cut_u64();
        self.stamp = now_ns;
        let menu = self.menu.as_mut().ok_or("invalidated opportunity cursor")?;
        let eligible = view.current_utc().is_some_and(|at| {
            menu.routes
                .iter()
                .all(|r| route(view, &at, &r.origin, &r.native).as_ref() == Some(r))
        });
        if !eligible || !menu.books.iter_mut().all(|b| b.advance(view, now_ns)) {
            self.end = Some(false);
        } else if let Some(g) = &self.gateway {
            let latest = view
                .last_stamp()
                .and_then(|s| s.wall_ns.checked_add(Self::clock_error(view, g.run)?));
            if !latest.is_some_and(|at| menu.books.iter().all(|b| g.fresh(b.sent, at))) {
                self.end = Some(false);
            } else if menu.books.iter().all(|b| {
                b.covered_until >= self.until
                    && g.lower(b.sent).is_some_and(|sent| sent >= g.through)
            }) {
                self.end = Some(true);
            }
        } else if menu.books.iter().all(|b| b.covered_until >= self.until) {
            self.end = Some(true);
        }
        Ok(self.end)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        decimal::{read, Exponents},
        name::Source,
        schema::BookExtent,
    };
    use view::{Event, LevelOp, LevelUpdate, Stamp};
    fn stamp(ns: u64) -> Stamp {
        Stamp {
            monotonic_ns: ns,
            wall_ns: 1_797_045_545_981_043_722 + ns,
        }
    }
    // Recorded ETH touch and sizes. Delivery sequences, gaps and mutations
    // are interventions on the replay, NOT evidence of an actual order.
    fn fixture(continuous: bool) -> (View, Leg, Event) {
        let rows: serde_json::Value =
            serde_json::from_str(include_str!("../../bin/zstar/eth_leg.json")).unwrap();
        let body: serde_json::Value =
            serde_json::from_str(rows[0]["body"].as_str().unwrap()).unwrap();
        let market = &body["markets"][0];
        let q = |k: &str| read(market[k].as_str().unwrap().as_bytes(), Exponents::None).unwrap();
        let listing = Agreement::of(Scoped::of(
            b"kalshi market",
            market["ticker"].as_str().unwrap().as_bytes(),
        ));
        let mut v = View::new();
        v.apply(
            0,
            stamp(1),
            &Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: Source::of(Scoped::of(b"issuer", b"terms")),
                params: vec![],
                legs: vec![],
            },
        );
        let ask = BookLevel {
            price: q("yes_ask_dollars"),
            qty: q("yes_ask_size_fp"),
        };
        let leg = Leg {
            origin: "kalshi".into(),
            listing: view::scoped_key(listing.id()),
            side: Side::Buy,
            limit: ask.price.clone(),
            quantity: ask.qty.clone(),
            condition: "limit_ioc".into(),
            reduce_only: false,
            book_seq: Some(1),
        };
        v.apply_delivery(
            1,
            stamp(2),
            &Event::BookSnapshot {
                origin: leg.origin.clone(),
                stream_id: 1,
                listing: listing.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q("yes_bid_dollars"),
                    qty: q("yes_bid_size_fp"),
                }],
                asks: vec![ask],
                sequence: Some(101),
            },
            continuous,
            Some(stamp(2).wall_ns),
        );
        let change = Event::BookUpdates {
            origin: leg.origin.clone(),
            stream_id: 1,
            listing,
            sequence: Some(109),
            updates: vec![LevelUpdate {
                side: Side::Sell,
                price: leg.limit.clone(),
                qty: Q::one(),
                op: LevelOp::AddDelta,
            }],
        };
        (v, leg, change)
    }
    #[test]
    fn queued_gateway_update_cannot_complete_the_horizon() {
        let (v, l, _) = fixture(true);
        let start = |bound| {
            Exposure::start(&v, std::slice::from_ref(&l), 2, 15_000_002)
                .unwrap()
                .with_clock(stamp(2).wall_ns, 0, bound, 100, 20_000_000)
        };
        assert!(!start(None).start_covered());
        let e = start(Some(200));
        assert!(e.start_covered());
        let guard = e.gateway.unwrap();
        assert!(guard.lower(Some(stamp(15_000_002).wall_ns)).unwrap() < guard.through);
        assert_eq!(
            guard.lower(Some(stamp(16_000_302).wall_ns)),
            Some(guard.through)
        );
        assert!(!guard.fresh(Some(stamp(2).wall_ns), stamp(21_000_002).wall_ns));
        let (mut v, l, mut change) = fixture(true);
        v.apply(
            2,
            stamp(3),
            &Event::ClockReading {
                authority: exact::name::Party::of(Scoped::of(b"clock", b"control")),
                server_utc: view::terms::utc_from_wall_ns(stamp(3).wall_ns),
                offset_ns: Some(-100),
                uncertainty_ns: Some(100),
            },
        );
        assert_eq!(Exposure::clock_error(&v, 2), None);
        let mut e = Exposure::start(&v, &[l], 3, 15_000_003)
            .unwrap()
            .with_clock(
                stamp(3).wall_ns,
                0,
                Exposure::clock_error(&v, 0),
                100,
                20_000_000,
            );
        v.apply_delivery(3, stamp(16_000_000), &change, true, Some(stamp(2).wall_ns));
        assert_eq!(e.observe(&v, 16_000_000).unwrap(), None);
        if let Event::BookUpdates { sequence, .. } = &mut change {
            *sequence = Some(110);
        }
        v.apply_delivery(
            4,
            stamp(17_000_000),
            &change,
            true,
            Some(stamp(16_000_303).wall_ns),
        );
        assert_eq!(e.observe(&v, 17_000_000).unwrap(), Some(true));
    }
    #[test]
    fn silence_is_not_evidence() {
        let (mut view, leg, change) = fixture(true);
        let mut tracker = Exposure::start(&view, &[leg], 2, 5).unwrap();
        assert!(tracker.start_covered());
        view.advance(2, stamp(7));
        assert_eq!(tracker.observe(&view, 7).unwrap(), None);
        view.apply_delivery(3, stamp(8), &change, true, None);
        assert_eq!(tracker.observe(&view, 8).unwrap(), Some(true));
    }
    #[test]
    fn one_capacity_and_conservative_gaps() {
        let (v, l, _) = fixture(false);
        assert!(!Exposure::start(&v, &[l], 2, 5).unwrap().start_covered());
        let (mut v, l, d) = fixture(true);
        let mut tracker = Exposure::start(&v, std::slice::from_ref(&l), 2, 5).unwrap();
        let (_, second, _) = fixture(true);
        assert!(!Exposure::start(&v, &[l, second], 2, 5)
            .unwrap()
            .start_covered());
        v.apply_delivery(2, stamp(8), &d, false, None);
        assert_eq!(tracker.observe(&v, 8).unwrap(), Some(false));
    }
    #[test]
    fn depletion_cannot_be_repaired_by_replenishment() {
        let (mut v, l, mut d) = fixture(true);
        let mut e = Exposure::start(&v, &[l], 2, 5).unwrap();
        if let Event::BookUpdates { updates, .. } = &mut d {
            updates[0].qty = Q::one().neg();
        }
        v.apply_delivery(2, stamp(3), &d, true, None);
        assert_eq!(e.observe(&v, 3).unwrap(), Some(false));
        if let Event::BookUpdates {
            updates, sequence, ..
        } = &mut d
        {
            updates[0].qty = Q::one();
            *sequence = Some(110);
        }
        v.apply_delivery(3, stamp(9), &d, true, None);
        assert_eq!(e.observe(&v, 9).unwrap(), Some(false));
        let (mut v, l, _) = fixture(true);
        let mut e = Exposure::start(&v, &[l], 2, 5).unwrap();
        v.advance(3, stamp(7));
        assert!(e.observe(&v, 7).is_err());
    }
}
