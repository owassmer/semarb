//! Public execution opportunities, not fills. A marketable order needs
//! continuous contra depth through arrival. A resting order needs opposing
//! volume strictly through its limit AFTER arrival. Neither proves the
//! order was accepted, had priority, or got paid. Observe each envelope.
use super::{Leg, Liquidity};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Scoped};
use exact::num::{Cmp, Mag, Q};
#[cfg(test)]
use exact::schema::BookLevel;
use exact::schema::Side;
use std::collections::BTreeSet;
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

fn covers(levels: &view::DepthSide, demands: &[Demand], buy: bool) -> bool {
    let mut cursor = levels.iter();
    let mut marginal = None;
    let mut available = Q::zero();
    for d in demands {
        while available.compare(&d.through) == Cmp::Less {
            let Some(level) = cursor.next() else {
                return false;
            };
            if !level.qty.is_positive() {
                return false;
            }
            available = available.add(&level.qty);
            marginal = Some(&level.price);
        }
        let Some(price) = marginal else {
            return false;
        };
        if price.compare(&d.limit) == if buy { Cmp::Greater } else { Cmp::Less } {
            return false;
        }
    }
    true
}

struct Resting {
    buy: bool,
    limit: Q,
    left: Q,
    through_ns: u64,
    until: u64,
}

impl Resting {
    fn passive(&self, b: &Book) -> bool {
        let contra = if self.buy {
            b.asks.first()
        } else {
            b.bids.first()
        };
        match contra {
            Some(level) => {
                level.price.compare(&self.limit) == if self.buy { Cmp::Greater } else { Cmp::Less }
            }
            None => matches!(b.extent, exact::schema::BookExtent::Full),
        }
    }

    fn accepts(&self, side: Side, price: &Q, upper: u64, g: &Gateway) -> Result<bool, String> {
        let end = g
            .earliest
            .checked_add(self.through_ns)
            .ok_or("resting clock overflow")?;
        Ok(!self.left.is_zero()
            && self.buy == matches!(side, Side::Sell)
            && price.compare(&self.limit) == if self.buy { Cmp::Less } else { Cmp::Greater }
            && upper <= end)
    }
}

enum Delivery {
    Published { run: u64, sequence: u64 },
    Ordered { snapshot: Mag, max_lag: u64 },
}
struct Ladder {
    resting: Vec<Resting>,
    // One actual print must cover the entire demand on this canonical
    // ladder. Splitting a receipt across aliases never creates volume.
    witness: Option<PrintWindow>,
    // A take starts at issued depth and can only lose it. A post starts
    // at zero and gains size solely from strict opposing through-prints.
    sweep: Option<Sweep>,
    trade_channel: Option<((u64, u64), Option<u64>)>,
    arrived: bool,
    origin: String,
    listing: Agreement,
    stream: u64,
    epoch: u64,
    delivery: Delivery,
    received: u64,
    cut: u64,
    buy: Vec<Demand>,
    sell: Vec<Demand>,
    covered_until: u64,
    sent: Option<u64>,
}

impl Ladder {
    fn new(
        book: &Book,
        start: u64,
        clock: Option<&super::transport::ReceiptClock>,
    ) -> Option<Self> {
        let delivery = match (book.sequence_run(), book.last_sequence) {
            (Some(run), Some(sequence)) => Delivery::Published { run, sequence },
            (None, None) if book.sending_wall_ns().is_none() => {
                let lag = clock
                    .filter(|c| c.origins.contains(&book.origin))?
                    .max_lag_ns;
                Delivery::Ordered {
                    snapshot: book.records.first()?.clone(),
                    max_lag: lag,
                }
            }
            _ => return None,
        };
        Some(Self {
            resting: Vec::new(),
            witness: None,
            sweep: None,
            trade_channel: None,
            arrived: false,
            origin: book.origin.clone(),
            listing: book.listing.clone(),
            stream: book.stream_id,
            epoch: book.epoch,
            delivery,
            received: book.updated_at.monotonic_ns,
            cut: book.cut,
            buy: Vec::new(),
            sell: Vec::new(),
            covered_until: start,
            sent: book.sending_wall_ns(),
        })
    }

    fn fresh(&self, g: &Gateway, latest: u64, now: u64) -> bool {
        match self.delivery {
            Delivery::Published { .. } => g.fresh(self.sent, latest),
            Delivery::Ordered { max_lag, .. } => now
                .checked_sub(self.received)
                .and_then(|age| age.checked_add(max_lag))
                .is_some_and(|age| age <= g.age),
        }
    }
    fn beyond(&self, g: &Gateway, until: u64) -> bool {
        match self.delivery {
            Delivery::Published { .. } => {
                self.covered_until >= until
                    && g.lower(self.sent).is_some_and(|sent| sent >= g.through)
            }
            Delivery::Ordered { max_lag, .. } => self
                .received
                .checked_sub(max_lag)
                .is_some_and(|lower| lower >= until),
        }
    }
    fn enough(&self, book: &Book) -> bool {
        if let (Some(bid), Some(ask)) = (book.bids.first(), book.asks.first()) {
            if bid.price.compare(&ask.price) != Cmp::Less {
                return false;
            }
        }
        self.arrived
            || (covers(&book.asks, &self.buy, true)
                && covers(&book.bids, &self.sell, false)
                && self.resting.iter().all(|r| r.passive(book)))
    }

    fn complete(&self) -> bool {
        self.arrived && self.witness.is_none() && self.resting.iter().all(|r| r.left.is_zero())
    }
    fn advance(&mut self, view: &View, now: u64) -> bool {
        if self.complete() {
            return true;
        }
        let Some(b) = view.book(&self.origin, &self.listing) else {
            return false;
        };
        if b.stream_id != self.stream || b.epoch != self.epoch || b.updated_at.monotonic_ns > now {
            return false;
        }
        match &mut self.delivery {
            Delivery::Published { run, sequence } => {
                let Some(seq) = b.last_sequence else {
                    return false;
                };
                if b.sequence_run() != Some(*run) {
                    return false;
                }
                if self.cut == b.cut {
                    return seq == *sequence;
                }
                if seq <= *sequence {
                    return false;
                }
                *sequence = seq;
            }
            Delivery::Ordered { snapshot, .. } => {
                if b.last_sequence.is_some()
                    || b.sequence_run().is_some()
                    || b.sending_wall_ns().is_some()
                    || b.records.first() != Some(snapshot)
                    || b.updated_at.monotonic_ns < self.received
                {
                    return false;
                }
                if self.cut == b.cut {
                    return true;
                }
                if b.records.iter().rev().nth(1) != Some(&Mag::from_u64(self.cut)) {
                    return false;
                }
            }
        }
        if !self.arrived && self.resting.is_empty() {
            if let Some(s) = &mut self.sweep {
                let (levels, demand, worse) = if let [d] = self.buy.as_mut_slice() {
                    (&b.asks, d, Cmp::Greater)
                } else if let [d] = self.sell.as_mut_slice() {
                    (&b.bids, d, Cmp::Less)
                } else {
                    return false;
                };
                let size = levels
                    .iter()
                    .take_while(|l| l.price.compare(&demand.limit) != worse)
                    .fold(Q::zero(), |q, l| q.add(&l.qty));
                demand.through = demand.through.min(&size);
                if !demand.through.is_positive() {
                    return false;
                }
                s.through = demand.through.clone();
            }
        }
        if b.cut <= self.cut || b.cut.checked_add(1) != Some(view.cut_u64()) || !self.enough(b) {
            return false;
        }
        self.cut = b.cut;
        self.received = b.updated_at.monotonic_ns;
        self.sent = b.sending_wall_ns();
        // A delayed callback with an older raw clock cannot by itself
        // certify fresh liquidity at the prefix maximum of another feed.
        self.covered_until = self.covered_until.max(b.updated_at.monotonic_ns);
        true
    }
}

struct Sweep {
    original: Q,
    through: Q,
    largest_print: Q,
}

#[derive(Clone, Copy)]
struct PrintWindow {
    // Exclusive of the arrival interval and inclusive of the deadline.
    wall_end: u64,
    end: u64,
    allow_unsigned: bool,
}

impl Ladder {
    // A print that might be ours is not external corroboration. Use only
    // matching actions and open orders here, never private cash, balances
    // or authorization. Inverse listings consume the same economic book.
    fn affected_by_us(&self, view: &View, out: Option<&intake::FoldOutcome>) -> bool {
        let related = |id: &Agreement| {
            if id == &self.listing {
                return true;
            }
            let Some(at) = view.current_utc() else {
                return true;
            };
            match view.shared_book_mirror_binding(&self.origin, id, &at) {
                Ok(Some(m)) => m.canonical_listing == self.listing,
                Ok(None) => false,
                Err(_) => true,
            }
        };
        view.open_reserves().values().any(|r| r.origin == self.origin && r.listing.as_ref().is_none_or(related))
            || view.accounts().values().filter(|a| a.origin == self.origin)
                .any(|a| a.orders.values().any(|o| !o.terminal && related(&o.listing)))
            || out.is_some_and(|o| o.events.iter().any(|event| {
                matches!(event, view::Event::Fill {origin,listing,..} | view::Event::OrderState {origin,listing,..} if *origin == self.origin && related(listing))
                || matches!(event,view::Event::OrderSubmitted {origin,listing,..} if *origin == self.origin && listing.as_ref().is_none_or(related))
            }))
    }

    fn corroborate(&mut self, g: &Gateway, latest: u64, out: &intake::FoldOutcome) {
        use exact::num::{Int, Sign};
        let Some(w) = self.witness else { return };
        if !self.arrived || !self.resting.is_empty() || out.stamp.monotonic_ns > w.end {
            return;
        }
        for event in &out.events {
            let view::Event::TradePrint {
                origin,
                listing,
                side,
                price,
                qty,
                trade_id,
                event_ts: Some(time),
                ..
            } = event
            else {
                continue;
            };
            if *origin != self.origin
                || *listing != self.listing
                || trade_id.is_empty()
                || !qty.is_positive()
                || !price.is_positive()
            {
                continue;
            }
            let Int::Of {
                sign: Sign::Pos,
                mag,
            } = time.ticks_ns()
            else {
                continue;
            };
            let Mag::Small { value: at } = mag.as_mag() else {
                continue;
            };
            let resolution = match (out.trade, side) {
                (Some(d), Some(s))
                    if d.event_wall_ns == *at
                        && d.resolution_ns > 0
                        && d.sending_wall_ns >= *at
                        && matches!(s, Side::Buy) != self.buy.is_empty() =>
                {
                    d.resolution_ns
                }
                // No directional claim for an unsigned broker print. Only
                // eligible on an explicitly registered ordered feed.
                (None, None)
                    if w.allow_unsigned && matches!(self.delivery, Delivery::Ordered { .. }) =>
                {
                    let Some(report) = out.reportable else {
                        continue;
                    };
                    if report.stream != self.stream
                        || report.event_wall_ns != *at
                        || report.resolution_ns == 0
                    {
                        continue;
                    }
                    report.resolution_ns
                }
                _ => continue,
            };
            let Some(error) = g.source_error.checked_add(resolution) else {
                continue;
            };
            let Some(earliest) = at.checked_sub(error) else {
                continue;
            };
            let Some(last) = at.checked_add(error) else {
                continue;
            };
            if earliest <= g.through
                || last > w.wall_end
                || earliest > latest
                || latest - earliest > g.age
            {
                continue;
            }
            let buy = !self.buy.is_empty();
            let demands = if buy { &self.buy } else { &self.sell };
            if !demands
                .iter()
                .all(|d| price.compare(&d.limit) != if buy { Cmp::Greater } else { Cmp::Less })
            {
                continue;
            }
            if let Some(s) = &mut self.sweep {
                s.largest_print = s.largest_print.max(qty);
            }
            if demands
                .last()
                .is_some_and(|d| qty.compare(&d.through) != Cmp::Less)
            {
                self.witness = None;
                return;
            }
        }
    }
}

#[derive(Default)]
struct Menu {
    routes: Vec<Route>,
    books: Vec<Ladder>,
    prints: BTreeSet<(String, String)>,
}

impl Menu {
    fn apply_trade(
        &mut self,
        g: &Gateway,
        latest: u64,
        out: &intake::FoldOutcome,
    ) -> Result<bool, String> {
        let d = out.trade.ok_or("missing trade metadata")?;
        let mut prints = out
            .events
            .iter()
            .filter(|e| matches!(e, view::Event::TradePrint { .. }));
        let Some(view::Event::TradePrint {
            origin,
            listing,
            side: Some(side),
            price,
            qty,
            trade_id,
            ..
        }) = prints.next()
        else {
            return Err("unmatched trade delivery".into());
        };
        if prints.next().is_some()
            || trade_id.is_empty()
            || !qty.is_positive()
            || d.resolution_ns == 0
        {
            return Err("ambiguous trade delivery".into());
        }
        let Some(b) = self.books.iter_mut().find(|b| {
            b.origin == *origin && b.listing == *listing && !b.resting.is_empty() && !b.complete()
        }) else {
            return Ok(true);
        };
        if !self.prints.insert((origin.clone(), trade_id.clone())) {
            return Ok(true);
        }
        let error = g
            .source_error
            .checked_add(d.resolution_ns)
            .ok_or("trade clock overflow")?;
        let lower = d.event_wall_ns.checked_sub(error);
        let upper = d
            .event_wall_ns
            .checked_add(error)
            .ok_or("trade timestamp overflow")?;
        let sent = d.sending_wall_ns.checked_sub(error);
        if lower.is_none_or(|at| at <= g.through)
            || d.sending_wall_ns < d.event_wall_ns
            || sent.is_none_or(|at| at > latest || latest - at > g.age)
        {
            return Ok(true);
        }
        let channel = (d.stream, d.sid);
        if let Some((source, prev)) = b.trade_channel {
            if source != channel
                || match (prev, d.sequence) {
                    // Public trades multiplex listings. A missing print
                    // never contributes volume. Require source order, not
                    // adjacent numbers on this instrument; the BOOK run
                    // independently needs a gapless multiplexed sequence.
                    (Some(p), Some(q)) => q <= p,
                    (None, None) => false,
                    _ => true,
                }
            {
                return Ok(false);
            }
        }
        b.trade_channel = Some((channel, d.sequence));
        if let Some(w) = b.witness {
            // A corroborated plan requires a single signed print covering
            // the entire resting direction. A second print cannot top up
            // the first. Smaller registered orders share its one quantity.
            if upper > w.wall_end || out.stamp.monotonic_ns > w.end {
                return Ok(true);
            }
            let mut required = Q::zero();
            for r in &b.resting {
                if !r.accepts(*side, price, upper, g)? {
                    return Ok(true);
                }
                required = required.add(&r.left);
            }
            if let Some(s) = &mut b.sweep {
                s.through = s.through.max(&qty.min(&s.original));
            }
            if qty.compare(&required) == Cmp::Less {
                return Ok(true);
            }
            b.witness = None;
        }
        let mut volume = qty.clone();
        for r in &mut b.resting {
            if volume.is_zero() {
                break;
            }
            if !r.accepts(*side, price, upper, g)? {
                continue;
            }
            let used = volume.min(&r.left);
            volume = volume.sub(&used);
            r.left = r.left.sub(&used);
            if let Some(s) = &mut b.sweep {
                s.through = s.original.sub(&r.left);
            }
        }
        Ok(true)
    }

    fn compile(
        view: &View,
        legs: &[Leg],
        start: u64,
        clock: Option<&super::transport::ReceiptClock>,
    ) -> Option<Self> {
        let at = view.current_utc()?;
        let mut menu = Self::default();
        for leg in legs {
            let native = Agreement::of(Scoped::of(&leg.listing.0, &leg.listing.1));
            let binding = route(view, &at, &leg.origin, &native)?;
            let b = view.book(&leg.origin, &binding.canonical)?;
            if leg.book_seq.is_some_and(|seq| b.cut != seq) {
                return None;
            }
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
                    menu.books.push(Ladder::new(b, start, clock)?);
                    menu.books.len() - 1
                }
            };
            let buy = matches!(leg.side, Side::Buy);
            let (buy, limit) = match &binding.mirror {
                Some((_, payout)) => (!buy, payout.sub(&leg.limit)),
                None => (buy, leg.limit.clone()),
            };
            let book = &mut menu.books[i];
            match leg.liquidity {
                Liquidity::Marketable => {
                    let demands = if buy { &mut book.buy } else { &mut book.sell };
                    let through = match demands.last() {
                        None => leg.quantity.clone(),
                        Some(d) => d.through.add(&leg.quantity),
                    };
                    demands.push(Demand { limit, through });
                }
                Liquidity::Resting { through_ns } => {
                    let end = through_ns?;
                    if book.affected_by_us(view, None) {
                        return None;
                    }
                    book.resting.push(Resting {
                        buy,
                        limit,
                        left: leg.quantity.clone(),
                        through_ns: end,
                        until: start.checked_add(end)?,
                    });
                }
            }
            if !menu.routes.contains(&binding) {
                menu.routes.push(binding);
            }
        }
        for book in &mut menu.books {
            // Stable price-time order. A print's quantity is shared by the
            // entire ordered basket, including native mirror aliases.
            book.resting.sort_by(|a, b| {
                a.buy.cmp(&b.buy).then_with(|| {
                    if a.buy {
                        proposer::qmath::q_cmp(&b.limit, &a.limit)
                    } else {
                        proposer::qmath::q_cmp(&a.limit, &b.limit)
                    }
                })
            });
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
    earliest: u64,
    run: u64,
    through: u64,
    source_error: u64,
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
        Self::start_bound(view, legs, start_ns, until_ns, None)
    }
    pub(super) fn start_bound(
        view: &View,
        legs: &[Leg],
        start_ns: u64,
        until_ns: u64,
        clock: Option<&super::transport::ReceiptClock>,
    ) -> Result<Self, String> {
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
        let menu = Menu::compile(view, legs, start_ns, clock);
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
                earliest: wall.checked_sub(u)?,
                run,
                through: first.checked_add(self.until - self.stamp)?,
                source_error,
                error: source_error.checked_add(1_000_000)?,
                age,
            })
        });
        if !gate.as_ref().is_some_and(|g| {
            self.menu
                .as_ref()
                .is_some_and(|m| m.books.iter().all(|b| b.fresh(g, g.first, self.stamp)))
        }) {
            self.initial = false;
            self.end = Some(false);
        }
        self.gateway = gate;
        self
    }

    pub(super) fn require_print(
        mut self,
        matched_by_ns: u64,
        allow_unsigned: bool,
    ) -> Result<Self, String> {
        if !self.initial {
            return Ok(self);
        }
        let g = self.gateway.as_ref().ok_or("unbound corroboration clock")?;
        let w = PrintWindow {
            wall_end: g
                .earliest
                .checked_add(matched_by_ns)
                .ok_or("corroboration wall overflow")?,
            end: self
                .stamp
                .checked_add(matched_by_ns)
                .ok_or("corroboration clock overflow")?,
            allow_unsigned,
        };
        if w.end <= self.until || w.wall_end <= g.through {
            return Err("empty post-arrival evidence window".into());
        }
        for b in &mut self.menu.as_mut().ok_or("missing ladder")?.books {
            let one_side = match b.resting.first() {
                Some(first) => {
                    b.buy.is_empty()
                        && b.sell.is_empty()
                        && b.resting.iter().all(|r| r.buy == first.buy)
                }
                None => b.buy.is_empty() != b.sell.is_empty(),
            };
            if !one_side {
                return Err("corroboration requires one direction per physical book".into());
            }
            b.witness = Some(w);
        }
        Ok(self)
    }
    /// Only a registered singleton can generate a family of size events.
    /// Preserve non-sweep and whole-portfolio truth unchanged.
    pub(super) fn track_sizes(&mut self) -> Result<(), String> {
        let [book] = self
            .menu
            .as_mut()
            .ok_or("no executable ladder")?
            .books
            .as_mut_slice()
        else {
            return Err("multiple sweep books".into());
        };
        let (original, through) = match (
            book.buy.as_slice(),
            book.sell.as_slice(),
            book.resting.as_slice(),
        ) {
            ([d], [], []) | ([], [d], []) => (d.through.clone(), d.through.clone()),
            ([], [], [r]) => (r.left.clone(), Q::zero()),
            _ => return Err("non-singleton sweep".into()),
        };
        book.sweep = Some(Sweep {
            original,
            through,
            largest_print: Q::zero(),
        });
        Ok(())
    }
    pub(super) fn retained_size(&self) -> Option<(&Q, &Q)> {
        let [book] = self.menu.as_ref()?.books.as_slice() else {
            return None;
        };
        let s = book.sweep.as_ref()?;
        // On a later gap or interruption a smaller passive order may
        // already have its complete external print. A take still needs
        // continuous coverage through arrival and any required witness.
        if self.end != Some(true) && (book.resting.is_empty() || !s.through.is_positive()) {
            return None;
        }
        Some((&s.original, &s.through))
    }
    pub fn start_covered(&self) -> bool {
        self.initial
    }

    pub fn observe(&mut self, view: &View, now_ns: u64) -> Result<Option<bool>, String> {
        self.advance(view, now_ns, None)
    }
    pub(super) fn receipt(
        &mut self,
        view: &View,
        now_ns: u64,
        out: &intake::FoldOutcome,
    ) -> Result<Option<bool>, String> {
        if out.cut.checked_add(1) != Some(view.cut_u64()) || out.decode_error.is_some() {
            return Err("unbound market receipt".into());
        }
        self.advance(view, now_ns, Some(out))
    }
    fn advance(
        &mut self,
        view: &View,
        now_ns: u64,
        out: Option<&intake::FoldOutcome>,
    ) -> Result<Option<bool>, String> {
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
            let Some(latest) = latest else {
                self.end = Some(false);
                return Ok(self.end);
            };
            for b in &mut menu.books {
                if b.complete() {
                    continue;
                }
                if (!b.resting.is_empty() || b.witness.is_some()) && b.affected_by_us(view, out) {
                    self.end = Some(false);
                    return Ok(self.end);
                }
                if b.witness.is_some_and(|w| now_ns > w.end) && b.arrived && b.resting.is_empty() {
                    if let Some(s) = &mut b.sweep {
                        if s.largest_print.is_positive() {
                            s.through = s.through.min(&s.largest_print);
                            b.witness = None;
                        }
                    }
                }
                if b.witness.is_some_and(|w| now_ns > w.end)
                    || !b.arrived && !b.fresh(g, latest, now_ns)
                    || b.resting
                        .iter()
                        .any(|r| !r.left.is_zero() && now_ns > r.until)
                {
                    self.end = Some(false);
                    return Ok(self.end);
                }
                // For resting flow the execution's own timestamp is the
                // affirmative post-arrival observation, not a book debit.
                if b.buy.is_empty() && b.sell.is_empty() && now_ns >= self.until
                    || b.beyond(g, self.until)
                {
                    b.arrived = true;
                }
                if let Some(receipt) = out.filter(|o| o.stamp.monotonic_ns >= self.until) {
                    b.corroborate(g, latest, receipt);
                }
            }
            if let Some(out) =
                out.filter(|o| o.trade.is_some() && o.stamp.monotonic_ns >= self.until)
            {
                if !menu.apply_trade(g, latest, out)? {
                    self.end = Some(false);
                    return Ok(self.end);
                }
            }
            if menu.books.iter().all(Ladder::complete) {
                self.end = Some(true);
            }
        } else if menu.books.iter().any(|b| !b.resting.is_empty()) {
            self.end = Some(false);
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
            liquidity: crate::settlement::response::Liquidity::Marketable,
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
    /// One received public trade through the actual codec/intake path.
    /// The surrounding book and clock are controlled; the print itself is
    /// the retained 96-unit sale at .20, not a claim about our order.
    #[test]
    fn declared_orders_share_one_opposing_print_but_never_borrow_taker_depth() {
        use intake::{
            forecast::{NativeDomain, NativeFactor},
            Fold,
        };
        use serde_json::{json, Value};
        use tape::record::{Direction, Envelope, Record, Seq};
        let raw: Value = serde_json::from_str(include_str!(
            "../../../../../rows/evidence/fixtures/kalshi/trade_print.json"
        ))
        .unwrap();
        let msg = &raw["payload"];
        let name = msg["msg"]["market_ticker"].as_str().unwrap();
        let listing = Agreement::of(Scoped::of(b"kalshi market", name.as_bytes()));
        let domain = NativeDomain {
            factors: vec![NativeFactor {
                grading: None,
                id: name.into(),
                asset: (b"asset".to_vec(), b"USD".to_vec()),
                claims: vec![view::scoped_key(listing.id())],
                outcomes: vec![vec!["0".into()], vec!["1".into()]],
                authority: vec![],
            }],
            rows: vec![vec![0], vec![1]],
        };
        let mut f = Fold::new();
        let start = msg["msg"]["ts_ms"].as_u64().unwrap() * 1_000_000 - 20_000_000;
        let stamp = Stamp {
            wall_ns: start,
            monotonic_ns: 1,
        };
        f.view_mut().apply(
            0,
            stamp,
            &Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: Source::of(Scoped::of(b"test", b"market")),
                params: vec![],
                legs: vec![],
            },
        );
        f.view_mut().apply(
            1,
            stamp,
            &Event::ClockReading {
                authority: exact::name::Party::of(Scoped::of(b"clock", b"control")),
                server_utc: view::terms::utc_from_wall_ns(start),
                offset_ns: Some(0),
                uncertainty_ns: Some(100),
            },
        );
        let qty = Q::from_u64(100);
        f.view_mut().apply_delivery(
            2,
            stamp,
            &Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 55,
                listing,
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: read(b"0.21", Exponents::None).unwrap(),
                    qty: qty.clone(),
                }],
                asks: vec![BookLevel {
                    price: read(b"0.22", Exponents::None).unwrap(),
                    qty,
                }],
                sequence: Some(1),
            },
            true,
            Some(start),
        );
        let t:super::super::transport::Transfer=serde_json::from_value(json!({"write_ns":1000000,"arrival_ns":10000000,"max_age_ns":50000000,"issuer_clock_error_ns":100,"drift":"0","displacement":"0","late_or_rejected":"0","unpaid_at_horizon":"0","opportunity_cost":"0"})).unwrap();
        let bind = |buy, limit: &str, tif: &str, rest: Option<u64>, amount: &str| {
            let a:super::super::Offer=serde_json::from_value(json!({"tag":"arbitrary","legs":[{"origin":"kalshi","claim":0,"buy":buy,"limit":limit,"quantity":amount,"condition":tif,"rest_until_ns":rest}],"outcomes":[]})).unwrap();
            a.bind(f.view(), &domain, Some(&t), 100_000_000)
                .map(|mut v| v.remove(0))
        };
        let end = Some(40_000_000);
        for (buy, same, opposite) in [(true, "bid", "ask"), (false, "ask", "bid")] {
            assert!(bind(buy, same, "limit_ioc", end, "1").is_err());
            assert!(bind(buy, same, "limit_gtc", None, "1").is_err());
            assert!(bind(buy, same, "limit_gtc", Some(t.arrival_ns), "1").is_err());
            assert!(bind(buy, opposite, "limit_gtc", end, "1").is_err());
            assert!(
                bind(buy, opposite, "limit_ioc", None, "1")
                    .unwrap()
                    .liquidity
                    == Liquidity::Marketable
            );
        }
        let watch = |legs: &[Leg]| {
            Exposure::start(f.view(), legs, 1, 10_000_001)
                .unwrap()
                .with_clock(start, 0, Some(100), 100, 50_000_000)
        };
        let buy = |amount| bind(true, "bid", "limit_gtc", end, amount).unwrap();
        let mut good = watch(&[buy("96")]);
        let mut split = watch(&[buy("48"), buy("49")]);
        let mut equal = watch(&[bind(true, "0.20", "limit_gtc", end, "1").unwrap()]);
        let mut wrong = watch(&[bind(false, "ask", "limit_gtc", end, "1").unwrap()]);
        let mut late = watch(&[bind(true, "bid", "limit_gtc", Some(19_000_000), "1").unwrap()]);
        let mut taker = watch(&[bind(true, "ask", "limit_ioc", None, "1").unwrap()]);
        assert!(good.start_covered() && split.start_covered() && taker.start_covered());
        let receive = |f: &mut Fold, v: &Value, ns| {
            f.take(&Envelope {
                seq: Seq(f.view().cut_u64()),
                stamp: tape::clock::Stamp {
                    wall_ns: start + ns,
                    monotonic_ns: ns,
                },
                record: Record::Frame {
                    origin: "kalshi".into(),
                    stream_id: 55,
                    channel: "ws/v2".into(),
                    account: String::new(),
                    kind: 1,
                    direction: Direction::In,
                    payload: serde_json::to_vec(v).unwrap(),
                },
            })
        };
        // Original 96-unit aggressive sale: sufficient for one canonical
        // sale at .20 after arrival, never for 97 or the opposite side.
        let corroborated = |legs: &[Leg]| watch(legs).require_print(40_000_000, false).unwrap();
        let sale = |amount| bind(false, "0.20", "limit_ioc", None, amount).unwrap();
        let mut matched = corroborated(&[sale("96")]);
        let mut self_print = corroborated(&[sale("96")]);
        let post = bind(true, "bid", "limit_post_only", end, "193").unwrap();
        let mut cumulative = watch(std::slice::from_ref(&post));
        let mut single = corroborated(std::slice::from_ref(&post));
        let mut own_post = watch(std::slice::from_ref(&post));
        for e in [
            &mut cumulative,
            &mut single,
            &mut own_post,
            &mut equal,
            &mut wrong,
        ] {
            e.track_sizes().unwrap();
            assert!(e.retained_size().is_none());
        }
        let mut insufficient = corroborated(&[sale("48"), sale("49")]);
        let mut other = corroborated(&[bind(true, "ask", "limit_ioc", None, "1").unwrap()]);
        let update = Event::BookUpdates {
            origin: "kalshi".into(),
            stream_id: 55,
            listing: Agreement::of(Scoped::of(b"kalshi market", name.as_bytes())),
            sequence: Some(2),
            updates: vec![LevelUpdate {
                side: Side::Buy,
                price: read(b"0.21", Exponents::None).unwrap(),
                qty: Q::one(),
                op: LevelOp::AddDelta,
            }],
        };
        let stamp = Stamp {
            wall_ns: start + 15_000_000,
            monotonic_ns: 15_000_000,
        };
        f.view_mut()
            .apply_delivery(3, stamp, &update, true, Some(stamp.wall_ns));
        for e in [&mut matched, &mut self_print, &mut insufficient, &mut other] {
            assert_eq!(e.observe(f.view(), stamp.monotonic_ns).unwrap(), None);
        }
        // The original passive controls used no post-arrival book event.
        // Here they receive the same sequence, so the taker depth alone is
        // already established before any matching flow arrives.
        for e in [
            &mut good,
            &mut split,
            &mut equal,
            &mut wrong,
            &mut late,
            &mut cumulative,
            &mut single,
            &mut own_post,
        ] {
            assert_eq!(e.observe(f.view(), stamp.monotonic_ns).unwrap(), None);
            assert!(e.retained_size().is_none());
        }
        assert_eq!(
            taker.observe(f.view(), stamp.monotonic_ns).unwrap(),
            Some(true)
        );
        let mut block = msg.clone();
        block["msg"]["is_block_trade"] = json!(true);
        let out = receive(&mut f, &block, 22_000_000);
        for e in [
            &mut good,
            &mut split,
            &mut equal,
            &mut wrong,
            &mut matched,
            &mut self_print,
            &mut cumulative,
            &mut single,
            &mut own_post,
            &mut insufficient,
            &mut other,
        ] {
            assert_eq!(
                e.receipt(f.view(), out.stamp.monotonic_ns, &out).unwrap(),
                None
            );
        }
        assert_eq!(
            late.receipt(f.view(), out.stamp.monotonic_ns, &out)
                .unwrap(),
            Some(false)
        );
        for ns in [23_000_000, 24_000_000] {
            let mut out = receive(&mut f, msg, ns);
            assert!(out.trade.is_some());
            // Same public print plus an observed execution on the same
            // instrument is not a clean external trial for our own order.
            out.events.push(Event::Fill {
                origin: "kalshi".into(),
                account: "control".into(),
                asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
                listing: Agreement::of(Scoped::of(b"kalshi market", name.as_bytes())),
                order_id: "control".into(),
                trade_id: "control".into(),
                side: Side::Sell,
                intent: view::OrderIntent::SellLong,
                price: read(b"0.20", Exponents::None).unwrap(),
                qty: Q::one(),
                fee: Q::zero(),
            });
            assert_eq!(self_print.receipt(f.view(), ns, &out).unwrap(), Some(false));
            assert_eq!(own_post.receipt(f.view(), ns, &out).unwrap(), Some(false));
            assert!(own_post.retained_size().is_none());
            out.events.pop();
            assert_eq!(good.receipt(f.view(), ns, &out).unwrap(), Some(true));
            assert_eq!(matched.receipt(f.view(), ns, &out).unwrap(), Some(true));
            for e in [
                &mut split,
                &mut equal,
                &mut wrong,
                &mut insufficient,
                &mut other,
                &mut cumulative,
                &mut single,
            ] {
                assert_eq!(e.receipt(f.view(), ns, &out).unwrap(), None);
            }
            for e in [&cumulative, &single] {
                let (issued, confirmed) = e.retained_size().unwrap();
                assert!(*issued == Q::from_u64(193) && *confirmed == Q::from_u64(96));
            }
            assert!(equal.retained_size().is_none() && wrong.retained_size().is_none());
        }
        let mut second = msg.clone();
        second["msg"]["trade_id"] = json!("different-print");
        second["seq"] = json!(1176008);
        let out = receive(&mut f, &second, 25_000_000);
        assert_eq!(
            split.receipt(f.view(), 25_000_000, &out).unwrap(),
            Some(true)
        );
        for e in [&mut cumulative, &mut single] {
            assert_eq!(e.receipt(f.view(), 25_000_000, &out).unwrap(), None);
        }
        let out = receive(&mut f, &block, 41_000_000);
        for (e, size) in [(&mut cumulative, 192), (&mut single, 96)] {
            assert_eq!(e.receipt(f.view(), 41_000_000, &out).unwrap(), Some(false));
            let (issued, confirmed) = e.retained_size().unwrap();
            assert!(*issued == Q::from_u64(193) && *confirmed == Q::from_u64(size));
        }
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
    fn receipt_bound_needs_fresh_same_stream_confirmation_and_cannot_repair_gaps() {
        let clock = super::super::transport::ReceiptClock {
            origins: BTreeSet::from(["kalshi".into()]),
            max_lag_ns: 3,
            violation: "1/20".into(),
        };
        let (mut v, mut leg, mut change) = fixture(false);
        // An interrupted published sequence cannot be reinterpreted as an
        // ordered-only transport. Re-use the retained quote on a new stream.
        let start = |v: &View, l: &Leg| {
            Exposure::start_bound(v, std::slice::from_ref(l), 4, 8, Some(&clock))
                .unwrap()
                .with_clock(stamp(4).wall_ns, 0, Some(0), 0, 100)
        };
        assert!(!start(&v, &leg).start_covered());
        let listing = Agreement::of(Scoped::of(&leg.listing.0, &leg.listing.1));
        let b = v.book("kalshi", &listing).unwrap();
        let snapshot = Event::BookSnapshot {
            origin: "kalshi".into(),
            stream_id: 7,
            listing,
            bids: b.bids.iter().cloned().collect(),
            asks: b.asks.iter().cloned().collect(),
            extent: BookExtent::Full,
            sequence: None,
        };
        v.apply(2, stamp(3), &snapshot);
        v.apply(
            3,
            stamp(4),
            &Event::ClockReading {
                authority: exact::name::Party::of(Scoped::of(b"clock", b"control")),
                server_utc: view::terms::utc_from_wall_ns(stamp(4).wall_ns),
                offset_ns: Some(0),
                uncertainty_ns: Some(0),
            },
        );
        leg.book_seq = Some(2);
        if let Event::BookUpdates {
            stream_id,
            sequence,
            ..
        } = &mut change
        {
            *stream_id = 7;
            *sequence = None;
        }
        assert!(!Exposure::start(&v, std::slice::from_ref(&leg), 4, 8)
            .unwrap()
            .start_covered());
        let mut tracker = start(&v, &leg);
        let mut reset = start(&v, &leg);
        assert!(tracker.start_covered());
        v.advance(4, stamp(8));
        assert_eq!(tracker.observe(&v, 8).unwrap(), None);
        assert_eq!(reset.observe(&v, 8).unwrap(), None);
        v.apply(5, stamp(10), &change);
        assert_eq!(tracker.observe(&v, 10).unwrap(), None);
        assert_eq!(reset.observe(&v, 10).unwrap(), None);
        v.apply(6, stamp(11), &change);
        assert_eq!(tracker.observe(&v, 11).unwrap(), Some(true));
        v.apply(7, stamp(12), &snapshot);
        assert!(reset.observe(&v, 12).is_err());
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
    fn sweep_keeps_the_minimum_not_replenished_or_initial_depth() {
        let (mut v, mut leg, mut change) = fixture(true);
        let initial = leg.quantity.clone();
        let half = initial.mul(&read(b"0.5", Exponents::None).unwrap());
        let mut exposure = Exposure::start(&v, std::slice::from_ref(&leg), 2, 5).unwrap();
        exposure.track_sizes().unwrap();
        if let Event::BookUpdates { updates, .. } = &mut change {
            updates[0].qty = half.neg();
        }
        v.apply_delivery(2, stamp(3), &change, true, None);
        assert_eq!(exposure.observe(&v, 3).unwrap(), None);
        if let Event::BookUpdates {
            updates, sequence, ..
        } = &mut change
        {
            *sequence = Some(110);
            updates[0].qty = half.clone();
        }
        v.apply_delivery(3, stamp(9), &change, true, None);
        assert_eq!(exposure.observe(&v, 9).unwrap(), Some(true));
        let (original, minimum) = exposure.retained_size().unwrap();
        assert!(*original == initial && *minimum == half);
        leg.quantity = half;
        let mut split = Exposure::start(&v, &[leg], 10, 20).unwrap();
        assert!(split.track_sizes().is_err());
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
