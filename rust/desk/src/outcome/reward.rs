//! What a venue pays a resting order for resting: the reward side of a maker's quote.
//!
//! A venue's incentive program is an agreement of its own that names the market it rewards and
//! states its terms: a reward in an asset over a period, a target size, a discount factor, and
//! the rule a resting order is scored by. The rule, as both venues that run one state it: once
//! per snapshot interval each side of the book is walked from its best price outward; an order
//! scores while the size walked before it is short of the target; the anchor price is the first
//! level at which the walk reaches a declared share of the target (none of it: the best price);
//! an order at or better than the anchor scores its size, one behind it its size times the
//! discount factor to the number of ticks behind; a side's scores are normalised to one, a
//! snapshot counts where the side reaches the target (and, where the program says so, the other
//! side does too, within its Max Spread), and an uncounted snapshot's share is forfeited. So a
//! counted side-snapshot is worth the reward over twice the snapshots in the period, and an
//! order's part of it is its share of the side's scores. All of that is a function of the book.
//!
//! What the rule does not give is the book's future. A quote of size `q` at the touch has, at
//! the cut, the share `q / (D + q)`, `D` the scores of the others the walk qualifies. Over the
//! time it rests the others move: `D` grows, the best price moves away, a side falls short of
//! its target. For every `q` the share later, over the share at the cut, is at least
//! `min(1, m · D0 / D)` where the snapshot counts (`m` the quote's own multiplier then) and
//! nothing where it does not. That retention is counted here on the tape: for every program
//! market and side, a quote joining the touch is followed for each of a ladder of doubling
//! horizons (one window at a time per horizon, so windows never overlap), integrating its
//! retention to the horizon and noting whether anything could have filled it: a print at or
//! through its price, or the opposite quote reaching it. A window that a fill may have ended
//! retains nothing. From those counts, valid at every count (`markout::bound`), come the two
//! laws a resting quote needs, together, of one horizon: the most the chance it fills while it
//! rests can be, and the least the chance it is unfilled with its reward accrued can be. The
//! accrued reward is a share in `[0, 1]` of the reward at full retention; stating it as an event
//! of that chance is conservative, since the logarithm is concave.
//!
//! The reward is concave in the quote's size, so a part of the quote earns at least its part of
//! the whole quote's reward: the law is stated of the whole quote and holds for any less.
//!
//! Two things are not the book's and not counted. A period that states no end has no count of
//! snapshots, so its reward is worth nothing here. And a program pays nothing below its minimum
//! payout for the period: a window's accrual is counted only where resting on at the window's
//! bounded rate reaches that minimum by the period's end. Whether the desk rests on is its own
//! later decisions', so that condition is the desk's plan and not a law.
use super::{
    credal::{Accrual, CredalSet, Law, OrderRef, Part},
    menu::{ActKind, Scoped},
};
use crate::markout::bound::{bound, bound_q};
use exact::{
    instant::UtcInstant,
    num::{Cmp, Int, PosMag, PosQ, Sign, Q},
    schema::{BookLevel, Param, ParamValue, Side},
};
use intake::order_wire::format_ratio;
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Event, Folded, Key, Op, View};

// classified(wire_fact): nanoseconds in a second of the tape's clocks
const NS_PER_SECOND: u64 = 1_000_000_000;
// classified(wire_fact): retention is kept on a grid of 2^-16, rounded down
const GRID: u64 = 65_536;

/// One incentive program as its agreement states it.
#[derive(Clone, PartialEq, Eq)]
pub struct Program {
    pub market: Key,
    /// The reward of the whole period, in `asset`.
    pub reward: Q,
    pub asset: Key,
    pub start: UtcInstant,
    pub end: UtcInstant,
    pub target: Q,
    pub discount: Q,
    pub max_spread: Option<Q>,
    pub snapshot_seconds: PosQ,
    /// The share of the target the walk reaches at the anchor price.
    pub anchor_share: Q,
    /// Whether a snapshot counts only where both sides reach the target.
    pub both_sides: bool,
    /// Whether every order at the price level where the walk reaches the target scores. Where
    /// it does not, an order of the desk's is taken as the last at its level.
    pub whole_level: bool,
    pub minimum_payout: Q,
    /// Business days after the period's end by which the reward is credited, where stated.
    pub payout_business_days: Option<u32>,
}

fn positive(q: &Q) -> Option<PosQ> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Some(size.clone()),
        Q::Zero | Q::Of { .. } => None,
    }
}

/// A whole count held in one machine word.
fn count_of(q: &Q) -> Option<u64> {
    let floored = q.floored();
    if floored.part != exact::num::Part::Whole {
        return None;
    }
    word(&floored.floor)
}

fn word(n: &Int) -> Option<u64> {
    match n {
        Int::Zero => Some(0),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } if mag.as_mag().limb_len() <= 1 => Some(mag.as_mag().limb_at(0)),
        Int::Of { .. } => None,
    }
}

impl Program {
    /// The program `params` state. `Ok(None)` where they state no program (no market with a
    /// target size); an error naming the term a program lacks.
    pub fn read(params: &[Param]) -> Result<Option<Program>, String> {
        let find = |name: &[u8]| {
            params
                .iter()
                .find(|p| p.quantity.id().code() == name)
                .map(|p| &p.value)
        };
        let scalar = |name: &[u8]| match find(name) {
            Some(ParamValue::Scalar { value }) => Some(value.clone()),
            Some(_) | None => None,
        };
        let instant = |name: &[u8]| match find(name) {
            Some(ParamValue::Instant { value }) => Some(value.clone()),
            Some(_) | None => None,
        };
        // classified(venue_cited): a program names the market it rewards as its `market`
        let market = match find(b"market") {
            Some(ParamValue::Agreement { agreement }) => scoped_key(agreement.id()),
            Some(_) | None => return Ok(None),
        };
        // classified(venue_cited): a program states its `target_size`, in contracts
        let Some(target) = scalar(b"target_size") else {
            return Ok(None);
        };
        // classified(venue_cited): the period's reward, as an amount of `reward_asset`
        let reward = scalar(b"reward").ok_or("program: states its reward in no amount of an asset")?;
        // classified(venue_cited): the asset the reward is paid in
        let asset = match find(b"reward_asset") {
            Some(ParamValue::Asset { asset }) => scoped_key(asset.id()),
            Some(_) | None => return Err("program: states its reward in no amount of an asset".into()),
        };
        // classified(venue_cited): the period's `start`
        let start = instant(b"start").ok_or("program: states no start")?;
        // classified(venue_cited): the period's `end`; a period with none has no count of snapshots
        let end = instant(b"end").ok_or("program: states no end, so no count of its snapshots")?;
        // classified(venue_cited): the discount per tick behind the anchor, a fraction
        let discount = scalar(b"discount_factor").ok_or("program: states no discount factor")?;
        // classified(venue_cited): the Max Spread, in price units, where the program sets one
        let max_spread = scalar(b"max_spread");
        // classified(venue_cited): seconds between scored snapshots
        let snapshot_seconds = scalar(b"snapshot_seconds")
            .as_ref()
            .and_then(positive)
            .ok_or("program: states no snapshot interval")?;
        // classified(venue_cited): the share of the target the walk reaches at the anchor price
        let anchor_share = scalar(b"anchor_share_of_target")
            .ok_or("program: states no anchor for its discount")?;
        // classified(venue_cited): whether a snapshot counts only with both sides at target
        let both_sides = match find(b"both_sides") {
            Some(ParamValue::Flag { value }) => *value,
            Some(_) | None => return Err("program: does not state whether both sides must reach target".into()),
        };
        // classified(venue_cited): whether every order at the level reaching the target scores
        let whole_level = match find(b"scores_whole_level") {
            Some(ParamValue::Flag { value }) => *value,
            Some(_) | None => {
                return Err("program: does not state whether the level reaching target scores whole".into())
            }
        };
        // classified(venue_cited): the least a period pays; below it, nothing
        let minimum_payout = scalar(b"minimum_payout").ok_or("program: states no minimum payout")?;
        // classified(venue_cited): business days after the end by which the reward is credited
        let payout_business_days = match scalar(b"payout_business_days").as_ref().and_then(count_of) {
            Some(days) => match u32::try_from(days) {
                Ok(days) => Some(days),
                Err(_) => return Err("program: its stated terms are no program".into()),
            },
            None => None,
        };
        if !target.is_positive()
            || reward.is_negative()
            || discount.is_negative()
            || discount.compare(&Q::one()) == Cmp::Greater
            || anchor_share.is_negative()
            || anchor_share.compare(&Q::one()) == Cmp::Greater
            || end.ticks_ns().to_q().compare(&start.ticks_ns().to_q()) != Cmp::Greater
        {
            return Err("program: its stated terms are no program".into());
        }
        Ok(Some(Program {
            market,
            reward,
            asset,
            start,
            end,
            target,
            discount,
            max_spread,
            snapshot_seconds,
            anchor_share,
            both_sides,
            whole_level,
            minimum_payout,
            payout_business_days,
        }))
    }

    /// The period's length in seconds.
    fn period_seconds(&self) -> Q {
        self.end
            .ticks_ns()
            .to_q()
            .sub(&self.start.ticks_ns().to_q())
            .over(Sign::Pos, &PosQ::whole(PosMag::from_u64(NS_PER_SECOND).expect("positive")))
    }

    /// What one counted snapshot of one side is worth, in the reward's asset: the reward over
    /// twice the snapshots in the period.
    pub fn side_snapshot(&self) -> Q {
        let Some(period) = positive(&self.period_seconds()) else {
            return Q::zero();
        };
        self.reward
            .mul(&self.snapshot_seconds.to_q())
            .over(Sign::Pos, &period)
            .over(Sign::Pos, &PosQ::whole(PosMag::one().plus(&exact::num::Mag::one())))
    }

    fn active(&self, now: &Q) -> bool {
        self.start.ticks_ns().to_q().compare(now) != Cmp::Greater
            && self.end.ticks_ns().to_q().compare(now) == Cmp::Greater
    }
}

/// One side of a book as a program walks it.
#[derive(Clone, PartialEq, Eq)]
pub struct Walk {
    /// Whether the side's resting size reaches the target.
    pub reaches: bool,
    /// The price at which the walk reaches the target: the side's size-adjusted price.
    pub adjusted: Option<Q>,
    /// The anchor price the discount is counted from.
    pub anchor: Option<Q>,
    /// The scores of every order the walk qualifies.
    pub scores: Q,
    /// The best price.
    pub best: Option<Q>,
}

/// How many ticks `price` stands behind `anchor` on a side (`bids`: below it), rounded down or
/// up; nothing where it stands at or better.
fn ticks_behind(bids: bool, anchor: &Q, price: &Q, tick: &PosQ, up: bool) -> Option<u64> {
    let behind = if bids { anchor.sub(price) } else { price.sub(anchor) };
    if !behind.is_positive() {
        return Some(0);
    }
    let floored = behind.over(Sign::Pos, tick).floored();
    let whole = word(&floored.floor)?;
    if up && floored.part != exact::num::Part::Whole {
        whole.checked_add(1)
    } else {
        Some(whole)
    }
}

fn power(base: &Q, exponent: u64) -> Q {
    let mut out = Q::one();
    let mut square = base.clone();
    let mut left = exponent;
    while left > 0 {
        if left % 2 == 1 {
            out = out.mul(&square);
        }
        square = square.mul(&square);
        left /= 2;
    }
    out
}

/// Walk one side of a book, best price first, as `program` scores it. The others' multipliers
/// are taken at the ticks behind rounded down, so their scores are no less than the venue's.
pub fn walk(program: &Program, tick: &PosQ, bids: bool, levels: &[BookLevel]) -> Walk {
    let threshold = program.anchor_share.mul(&program.target);
    let mut walked = Q::zero();
    let mut anchor: Option<Q> = None;
    let mut adjusted: Option<Q> = None;
    let mut qualified: Vec<&BookLevel> = Vec::new();
    for level in levels {
        if !level.qty.is_positive() {
            continue;
        }
        if walked.compare(&program.target) != Cmp::Less {
            break;
        }
        qualified.push(level);
        walked = walked.add(&level.qty);
        if anchor.is_none() && walked.compare(&threshold) != Cmp::Less {
            anchor = Some(level.price.clone());
        }
        if adjusted.is_none() && walked.compare(&program.target) != Cmp::Less {
            adjusted = Some(level.price.clone());
        }
    }
    let mut scores = Q::zero();
    if let Some(anchor) = &anchor {
        for level in &qualified {
            let multiplier = match ticks_behind(bids, anchor, &level.price, tick, false) {
                Some(ticks) => power(&program.discount, ticks),
                None => Q::zero(),
            };
            scores = scores.add(&level.qty.mul(&multiplier));
        }
    }
    Walk {
        reaches: adjusted.is_some(),
        adjusted,
        anchor,
        scores,
        best: qualified.first().map(|l| l.price.clone()),
    }
}

/// The multiplier of an order of the desk's resting at `price` on a side whose book, without
/// it, is `levels`: nothing where the size ahead of it already reaches the target (the size at
/// better prices where a level scores whole, and its own level's too where it does not), else
/// one at or better than the anchor and the discount to the ticks behind it, rounded up.
pub fn multiplier(
    program: &Program,
    tick: &PosQ,
    bids: bool,
    levels: &[BookLevel],
    side: &Walk,
    price: &Q,
) -> Q {
    let mut ahead = Q::zero();
    for level in levels {
        let order = if bids {
            level.price.compare(price)
        } else {
            price.compare(&level.price)
        };
        let is_ahead = match order {
            Cmp::Greater => true,
            Cmp::Equal => !program.whole_level,
            Cmp::Less => false,
        };
        if !is_ahead {
            break;
        }
        ahead = ahead.add(&level.qty);
    }
    if ahead.compare(&program.target) != Cmp::Less {
        return Q::zero();
    }
    let Some(anchor) = &side.anchor else {
        return Q::zero();
    };
    match ticks_behind(bids, anchor, price, tick, true) {
        Some(ticks) => power(&program.discount, ticks),
        None => Q::zero(),
    }
}

/// Whether a snapshot of the book counts for the side walked as `own`, the other side being
/// `other`.
pub fn counts(program: &Program, own: &Walk, other: &Walk) -> bool {
    if !own.reaches {
        return false;
    }
    if let Some(max) = &program.max_spread {
        let (Some(a), Some(b)) = (&own.adjusted, &other.adjusted) else {
            return false;
        };
        return a.sub(b).abs().compare(&max.add(max)) != Cmp::Greater;
    }
    !program.both_sides || other.reaches
}

/// A kind of resting quote: a reward law's coordinate.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Kind {
    pub origin: String,
    pub buy: bool,
    /// The horizon: two to this many seconds.
    pub octave: u32,
    /// Ask less bid when the quote joined the touch, where both were quoted.
    pub spread: Option<String>,
}

/// What has been counted of one kind.
#[derive(Clone)]
pub struct Count {
    /// Its order of first appearance: its share of the risk, fixed when it appears.
    pub first: u64,
    pub windows: u64,
    /// Windows in which something could have filled the quote.
    pub filled: u64,
    /// The retention of the windows nothing could have filled, summed, on the grid.
    pub retained: u128,
}

struct Window {
    start_ns: u64,
    price: Q,
    scores: Q,
    spread: Option<String>,
    last_ns: u64,
    // The retention standing since `last_ns`, on the grid.
    factor: u64,
    integral: u128,
    filled: bool,
}

type Seat = (String, Key, bool);

/// The programs the tape has stated and the counts of what a quote joining the touch retained.
#[derive(Default)]
pub struct Rewards {
    programs: BTreeMap<Key, Program>,
    of_market: BTreeMap<Key, Vec<Key>>,
    ticks: BTreeMap<(String, Key), PosQ>,
    // Per origin, program and side: the open window of each octave.
    open: BTreeMap<Seat, Vec<Option<Window>>>,
    pub kinds: BTreeMap<Kind, Count>,
    // Origins whose prints have been observed since the last interruption.
    printed: BTreeSet<String>,
    pub refusals: BTreeMap<String, u64>,
}

fn horizon_ns(octave: u32) -> Option<u64> {
    1u64.checked_shl(octave)?.checked_mul(NS_PER_SECOND)
}

/// `q` in `[0, 1]` on the grid, rounded down.
fn on_grid(q: &Q) -> u64 {
    let clipped = q.max(&Q::zero()).min(&Q::one());
    word(&clipped.mul(&Q::from_u64(GRID)).floored().floor).expect("a share of one on the grid")
}

impl Rewards {
    pub fn programs(&self) -> usize {
        self.programs.len()
    }

    fn refuse(&mut self, why: &str) {
        *self.refusals.entry(why.to_owned()).or_default() += 1;
    }

    /// Take one step, after the view has taken it.
    pub fn observe(&mut self, view: &Folded, step: &intake::FoldOutcome) {
        for op in &step.transition.ops {
            if let Op::RetireSessionBooks = op {
                self.interrupt();
            }
        }
        let now_ns = step.stamp.monotonic_ns;
        let mut changed: BTreeMap<(String, Key), &exact::name::Agreement> = BTreeMap::new();
        for event in &step.events {
            if let Event::AgreementTerms { agreement, params } = event {
                let key = scoped_key(agreement.id());
                self.ticks.retain(|(_, listing), _| listing != &key);
                match Program::read(params) {
                    Ok(Some(program)) => self.state(key, program),
                    Ok(None) => {}
                    Err(reason) => self.refuse(&reason),
                }
            }
            if let Event::TradePrint {
                origin,
                listing,
                price,
                qty,
                ..
            } = event
            {
                self.print(origin, &scoped_key(listing.id()), price, qty);
            }
            if let Event::BookSnapshot { origin, listing, .. } | Event::BookUpdates { origin, listing, .. } = event {
                let market = scoped_key(listing.id());
                if self.of_market.contains_key(&market) {
                    changed.insert((origin.clone(), market), listing);
                }
            }
        }
        let Some(now) = view.current_utc().map(|at| at.ticks_ns().to_q()) else {
            return;
        };
        for ((origin, market), listing) in changed {
            self.rescore(view, &origin, &market, listing, now_ns, &now);
        }
    }

    /// A gap in the tape: every open window is let go uncounted.
    pub fn interrupt(&mut self) {
        self.open.clear();
        self.printed.clear();
    }

    fn tick(&mut self, view: &View, origin: &str, market: &Key, listing: &exact::name::Agreement) -> Option<PosQ> {
        if let Some(tick) = self.ticks.get(&(origin.to_owned(), market.clone())) {
            return Some(tick.clone());
        }
        match crate::markout::Fold::venue(view, origin, listing) {
            Ok((_, _, tick, _, _)) => {
                self.ticks.insert((origin.to_owned(), market.clone()), tick.clone());
                Some(tick)
            }
            Err(_) => None,
        }
    }

    fn rescore(
        &mut self,
        view: &Folded,
        origin: &str,
        market: &Key,
        listing: &exact::name::Agreement,
        now_ns: u64,
        now: &Q,
    ) {
        let Some(book) = view.market.book(origin, listing) else {
            self.refuse("reward: a program's market shows no full book to walk");
            return;
        };
        let bids: Vec<BookLevel> = book.bids.iter().collect();
        let asks: Vec<BookLevel> = book.asks.iter().collect();
        let Some(tick) = self.tick(view, origin, market, listing) else {
            self.refuse("reward: a program's market resolves no price tick");
            return;
        };
        let programs = match self.of_market.get(market) {
            Some(programs) => programs.clone(),
            None => return,
        };
        for id in programs {
            let Some(program) = self.programs.get(&id).cloned() else {
                continue;
            };
            if !program.active(now) {
                self.open.retain(|(at, of, _), _| at != origin || of != &id);
                continue;
            }
            self.score(origin, &id, &program, &tick, &bids, &asks, now_ns);
        }
    }

    /// State a program under the name of its agreement.
    pub fn state(&mut self, id: Key, program: Program) {
        let listed = self.of_market.entry(program.market.clone()).or_default();
        if !listed.contains(&id) {
            listed.push(id.clone());
        }
        if self.programs.get(&id) != Some(&program) {
            // Restated terms: what was counted under the old ones stands, and the windows open
            // under them are let go.
            self.open.retain(|(_, of, _), _| of != &id);
            self.programs.insert(id, program);
        }
    }

    /// A print on `market` at `origin`: every open window whose quote it traded at or through
    /// may have been filled by it.
    pub fn print(&mut self, origin: &str, market: &Key, price: &Q, qty: &Q) {
        self.printed.insert(origin.to_owned());
        if !qty.is_positive() {
            return;
        }
        let Some(programs) = self.of_market.get(market) else {
            return;
        };
        for program in programs {
            for buy in [true, false] {
                let Some(windows) = self.open.get_mut(&(origin.to_owned(), program.clone(), buy)) else {
                    continue;
                };
                for w in windows.iter_mut().flatten() {
                    let through = if buy {
                        price.compare(&w.price) != Cmp::Greater
                    } else {
                        price.compare(&w.price) != Cmp::Less
                    };
                    if through {
                        w.filled = true;
                    }
                }
            }
        }
    }

    /// Score the book of an active program's market as it stands at `now_ns`: carry every open
    /// window of each side to now, count those whose horizon has passed, and open a window at
    /// the touch for every horizon that has none.
    #[allow(clippy::too_many_arguments)]
    pub fn score(
        &mut self,
        origin: &str,
        id: &Key,
        program: &Program,
        tick: &PosQ,
        bids: &[BookLevel],
        asks: &[BookLevel],
        now_ns: u64,
    ) {
        let printed = self.printed.contains(origin);
        let bid_walk = walk(program, tick, true, bids);
        let ask_walk = walk(program, tick, false, asks);
        let spread = match (&bid_walk.best, &ask_walk.best) {
            (Some(bid), Some(ask)) => Some(format_ratio(&ask.sub(bid))),
            (Some(_), None) | (None, Some(_)) | (None, None) => None,
        };
        let period_ns = program.period_seconds().mul(&Q::from_u64(NS_PER_SECOND));
        for buy in [true, false] {
            let (own, other, levels, opposite) = if buy {
                (&bid_walk, &ask_walk, bids, &ask_walk.best)
            } else {
                (&ask_walk, &bid_walk, asks, &bid_walk.best)
            };
            let counted = counts(program, own, other);
            let mut closed: Vec<(u32, bool, u128, Option<String>)> = Vec::new();
            let windows = self.open.entry((origin.to_owned(), id.clone(), buy)).or_default();
            let mut octave = 0u32;
            while let Some(horizon) = horizon_ns(octave) {
                // A horizon longer than the period is no window of it.
                if Q::from_u64(horizon).compare(&period_ns) == Cmp::Greater {
                    break;
                }
                let slot = usize::try_from(octave).expect("an octave");
                if windows.len() <= slot {
                    windows.push(None);
                }
                let mut ended = false;
                if let Some(w) = &mut windows[slot] {
                    let end = w.start_ns.checked_add(horizon);
                    let upto = match end {
                        Some(end) if end < now_ns => end,
                        Some(_) | None => now_ns,
                    };
                    if upto > w.last_ns {
                        w.integral += u128::from(w.factor) * u128::from(upto - w.last_ns);
                        w.last_ns = upto;
                    }
                    if end.is_some_and(|end| end <= now_ns) {
                        closed.push((octave, w.filled, w.integral / u128::from(horizon), w.spread.clone()));
                        ended = true;
                    } else {
                        // The opposite quote at the quote's price may have filled it.
                        let crossed = match opposite {
                            Some(o) if buy => o.compare(&w.price) != Cmp::Greater,
                            Some(o) => o.compare(&w.price) != Cmp::Less,
                            None => false,
                        };
                        if crossed {
                            w.filled = true;
                        }
                        w.factor = match positive(&own.scores) {
                            Some(scores) if counted => {
                                let m = multiplier(program, tick, buy, levels, own, &w.price);
                                on_grid(&m.mul(&w.scores).over(Sign::Pos, &scores))
                            }
                            Some(_) | None => 0,
                        };
                    }
                }
                if ended {
                    windows[slot] = None;
                }
                if windows[slot].is_none() && printed && counted && own.scores.is_positive() {
                    if let Some(best) = &own.best {
                        windows[slot] = Some(Window {
                            start_ns: now_ns,
                            price: best.clone(),
                            scores: own.scores.clone(),
                            spread: spread.clone(),
                            last_ns: now_ns,
                            factor: GRID,
                            integral: 0,
                            filled: false,
                        });
                    }
                }
                octave += 1;
            }
            for (octave, filled, retained, spread) in closed {
                let next = u64::try_from(self.kinds.len()).expect("a count of kinds");
                let count = self
                    .kinds
                    .entry(Kind {
                        origin: origin.to_owned(),
                        buy,
                        octave,
                        spread,
                    })
                    .or_insert(Count {
                        first: next,
                        windows: 0,
                        filled: 0,
                        retained: 0,
                    });
                count.windows += 1;
                if filled {
                    count.filled += 1;
                } else {
                    count.retained += retained;
                }
            }
        }
    }

    /// The laws of the menus' resting quotes at the touch on markets a program rewards now. For
    /// each, at the horizon whose counts value it most: the chance it fills while it rests is at
    /// most what its kind's counts bound, and the chance it is unfilled with its reward accrued
    /// at least what they bound, each at half its kind's share of `risk` (the k-th kind to
    /// appear taking `1/((k+1)(k+2))` of it). Also the quotes no law is stated of, by why.
    pub fn laws(
        &mut self,
        view: &Folded,
        scoped: &Scoped,
        risk: &Q,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        let mut laws = Vec::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        let mut refuse = |why: &str| *refusals.entry(why.to_owned()).or_default() += 1;
        let Some(now) = view.current_utc().map(|at| at.ticks_ns().to_q()) else {
            return Ok((CredalSet { laws }, refusals));
        };
        let per_second = PosQ::whole(PosMag::from_u64(NS_PER_SECOND).ok_or("ns")?);
        let two = PosQ::whole(PosMag::one().plus(&exact::num::Mag::one()));
        let mut seen: BTreeSet<Seat> = BTreeSet::new();
        // Every full book of a market some program names, by where it is and its listing.
        let mut books: BTreeMap<(String, Key), &view::market::Cell> = BTreeMap::new();
        for cell in view.market.cells() {
            let listing = scoped_key(cell.listing.id());
            if cell.book.is_some() && self.of_market.contains_key(&listing) {
                books.insert((cell.origin.clone(), listing), cell);
            }
        }
        for menu in &scoped.menus {
            for alternative in &menu.alternatives {
                let [leg] = alternative.legs.as_slice() else {
                    continue;
                };
                if alternative.kind != ActKind::PassiveQuote || leg.mode.immediate() {
                    continue;
                }
                let Some(programs) = self.of_market.get(&leg.listing).cloned() else {
                    continue;
                };
                let buy = leg.side == Side::Buy;
                let Some((cell, book)) = books
                    .get(&(leg.origin.clone(), leg.listing.clone()))
                    .and_then(|cell| cell.book.as_ref().map(|book| (cell, book)))
                else {
                    refuse("reward: a program's market shows no full book to walk");
                    continue;
                };
                let listing = cell.listing.clone();
                let bids: Vec<BookLevel> = book.bids.iter().collect();
                let asks: Vec<BookLevel> = book.asks.iter().collect();
                let Some(tick) = self.tick(view, &leg.origin, &leg.listing, &listing) else {
                    refuse("reward: a program's market resolves no price tick");
                    continue;
                };
                let own_best = if buy { bids.first() } else { asks.first() };
                if own_best.map(|l| &l.price) != Some(&leg.limit) {
                    refuse("reward: no count speaks to a quote off the touch");
                    continue;
                }
                if !seen.insert((leg.origin.clone(), leg.listing.clone(), buy)) {
                    continue;
                }
                let spread = match (bids.first(), asks.first()) {
                    (Some(bid), Some(ask)) => Some(format_ratio(&ask.price.sub(&bid.price))),
                    (Some(_), None) | (None, Some(_)) | (None, None) => None,
                };
                let mut reserve = Q::zero();
                for p in leg.reserve()? {
                    if p.amount.is_negative() {
                        reserve = reserve.add(&p.amount.neg());
                    }
                }
                // Per program active now: what the whole quote earns per second at full
                // retention, the seconds left of its period, and when its reward is credited.
                let mut active: Vec<(Program, Q, Q)> = Vec::new();
                for id in &programs {
                    let Some(program) = self.programs.get(id) else {
                        continue;
                    };
                    if !program.active(&now) {
                        continue;
                    }
                    let (own, other, levels) = {
                        let bid_walk = walk(program, &tick, true, &bids);
                        let ask_walk = walk(program, &tick, false, &asks);
                        if buy {
                            (bid_walk, ask_walk, &bids)
                        } else {
                            (ask_walk, bid_walk, &asks)
                        }
                    };
                    if !counts(program, &own, &other) {
                        refuse("reward: the book's snapshot does not count for its program now");
                        continue;
                    }
                    let m = multiplier(program, &tick, buy, levels, &own, &leg.limit);
                    let mine = leg.quantity.mul(&m);
                    let Some(all) = positive(&own.scores.add(&mine)) else {
                        continue;
                    };
                    let rate = program
                        .side_snapshot()
                        .mul(&mine.over(Sign::Pos, &all))
                        .over(Sign::Pos, &program.snapshot_seconds);
                    let left = program
                        .end
                        .ticks_ns()
                        .to_q()
                        .sub(&now)
                        .over(Sign::Pos, &per_second);
                    active.push((program.clone(), rate, left));
                }
                if active.is_empty() {
                    continue;
                }
                // The horizon the counts value most: bounded accrual less bounded fill.
                let mut best: Option<(Q, Q, Q, Q, Option<Q>, Key)> = None;
                let mut counted_any = false;
                let mut octave = 0u32;
                while let Some(horizon) = horizon_ns(octave) {
                    let seconds = Q::from_u64(horizon).over(Sign::Pos, &per_second);
                    let kind = Kind {
                        origin: leg.origin.clone(),
                        buy,
                        octave,
                        spread: spread.clone(),
                    };
                    octave += 1;
                    if active.iter().all(|(_, _, left)| left.compare(&seconds) == Cmp::Less) {
                        break;
                    }
                    let Some(count) = self.kinds.get(&kind) else {
                        continue;
                    };
                    counted_any = true;
                    let share = (count.first + 1) * (count.first + 2);
                    let alpha = risk
                        .over(Sign::Pos, &PosQ::whole(PosMag::from_u64(share).ok_or("a share")?))
                        .over(Sign::Pos, &two);
                    let unfilled = bound(count.windows, count.windows - count.filled, &alpha)?;
                    let fill_most = Q::one().sub(&unfilled);
                    let retained = Q::from_ratio(
                        Sign::Pos,
                        exact::num::Mag::from_u128(count.retained),
                        PosMag::from_u64(GRID).ok_or("grid")?,
                    );
                    let accrued = bound_q(count.windows, &retained, &alpha)?;
                    let mut amount = Q::zero();
                    let mut asset: Option<Key> = None;
                    let mut release: Option<Q> = Some(Q::zero());
                    for (program, rate, left) in &active {
                        if left.compare(&seconds) == Cmp::Less {
                            continue;
                        }
                        // Resting on at this bounded rate to the period's end must reach the
                        // program's minimum payout, or it pays nothing.
                        if rate.mul(&accrued).mul(left).compare(&program.minimum_payout) == Cmp::Less {
                            continue;
                        }
                        match &asset {
                            Some(a) if a != &program.asset => continue,
                            Some(_) => {}
                            None => asset = Some(program.asset.clone()),
                        }
                        amount = amount.add(&rate.mul(&seconds));
                        let credited = match program.payout_business_days {
                            Some(days) => Some(
                                super::joint::after_business_days(&program.end.ticks_ns().to_q(), days)?
                                    .sub(&now)
                                    .max(&Q::zero())
                                    .over(Sign::Pos, &per_second),
                            ),
                            None => None,
                        };
                        release = match (release, credited) {
                            (Some(a), Some(b)) => Some(a.max(&b)),
                            (None, _) | (_, None) => None,
                        };
                    }
                    let Some(asset) = asset else {
                        continue;
                    };
                    let value = accrued.mul(&amount).sub(&fill_most.mul(&reserve));
                    if best.as_ref().is_none_or(|b| value.compare(&b.0) == Cmp::Greater) {
                        best = Some((value, fill_most, accrued, amount, release, asset));
                    }
                }
                let Some((_, fill_most, accrued, amount, release, asset)) = best else {
                    refuse(if counted_any {
                        "reward: at its bounded rate the period's end is short of the minimum payout"
                    } else {
                        "reward: no quote of this kind has been followed to a horizon"
                    });
                    continue;
                };
                let order = OrderRef::of(leg);
                if fill_most.compare(&Q::one()) == Cmp::Less {
                    laws.push(Law::Event {
                        parts: vec![Part {
                            order: order.clone(),
                            filled: Some(true),
                            paid: None,
                        }],
                        lower: Q::zero(),
                        upper: fill_most,
                    });
                }
                if accrued.is_positive() && amount.is_positive() {
                    laws.push(Law::Accrual(Box::new(Accrual {
                        order,
                        asset,
                        amount,
                        release,
                        lower: accrued,
                    })));
                } else {
                    refuse("reward: its counts bound the accrual by nothing");
                }
            }
        }
        Ok((CredalSet { laws }, refusals))
    }
}

#[cfg(test)]
mod tests {
    //! The scoring walk held to the venues' own worked examples (Polymarket US's Liquidity
    //! Incentive Program page and Kalshi's, archived under rows/evidence/sources), and the
    //! counted retention of a followed quote.
    use super::*;
    use exact::name::{Agreement, Asset, Scoped as Name};

    fn q(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap())
    }
    fn level(price: Q, qty: u64) -> BookLevel {
        BookLevel {
            price,
            qty: Q::from_u64(qty),
        }
    }
    fn cent() -> PosQ {
        positive(&q(1, 100)).unwrap()
    }
    fn market() -> Key {
        scoped_key(Agreement::of(Name::of(b"control market", b"m")).id())
    }
    /// A program of `reward` dollars over `seconds` from the epoch's first second.
    fn program(target: u64, discount: Q, anchor_share: Q, both_sides: bool, max_spread: Option<Q>) -> Program {
        Program {
            market: market(),
            reward: Q::from_u64(100),
            asset: scoped_key(Asset::of(Name::of(b"asset", b"USD")).id()),
            start: view::terms::utc_from_wall_ns(NS_PER_SECOND),
            end: view::terms::utc_from_wall_ns(10_001 * NS_PER_SECOND),
            target: Q::from_u64(target),
            discount,
            max_spread,
            snapshot_seconds: PosQ::one(),
            anchor_share,
            both_sides,
            whole_level: true,
            minimum_payout: Q::one(),
            payout_business_days: None,
        }
    }

    #[test]
    fn a_discount_of_three_tenths_scores_each_tick_behind_the_best_as_the_page_works_it() {
        let p = program(4000, q(3, 10), Q::zero(), false, None);
        let bids = [level(q(50, 100), 1000), level(q(49, 100), 1000), level(q(48, 100), 1000), level(q(47, 100), 1000)];
        let side = walk(&p, &cent(), true, &bids);
        // 1,000 + 300 + 90 + 27.
        assert!(side.scores == Q::from_u64(1417));
        assert!(side.reaches && side.adjusted == Some(q(47, 100)) && side.anchor == Some(q(50, 100)));
        assert!(multiplier(&p, &cent(), true, &bids, &side, &q(50, 100)) == Q::one());
        assert!(multiplier(&p, &cent(), true, &bids, &side, &q(49, 100)) == q(3, 10));
        // Offers are walked upward from the best the same way.
        let asks = [level(q(51, 100), 1000), level(q(53, 100), 3000)];
        let offered = walk(&p, &cent(), false, &asks);
        assert!(offered.scores == Q::from_u64(1000).add(&Q::from_u64(3000).mul(&q(9, 100))));
    }

    #[test]
    fn a_best_level_past_the_target_leaves_the_second_level_no_score() {
        let p = program(20_000, q(3, 10), Q::zero(), false, None);
        let bids = [level(q(50, 100), 25_000), level(q(49, 100), 500)];
        let side = walk(&p, &cent(), true, &bids);
        assert!(side.scores == Q::from_u64(25_000) && side.adjusted == Some(q(50, 100)));
        assert!(multiplier(&p, &cent(), true, &bids, &side, &q(49, 100)).is_zero());
        // Joining the best level scores where the level scores whole, and not where the desk's
        // order is taken as last behind a level already at target.
        assert!(multiplier(&p, &cent(), true, &bids, &side, &q(50, 100)) == Q::one());
        let last = Program {
            whole_level: false,
            ..p
        };
        assert!(multiplier(&last, &cent(), true, &bids, &side, &q(50, 100)).is_zero());
    }

    #[test]
    fn a_max_spread_counts_a_snapshot_by_the_two_size_adjusted_prices() {
        let p = program(1000, q(3, 10), Q::zero(), false, Some(q(35, 1000)));
        let side = |bids: bool, levels: &[BookLevel]| walk(&p, &cent(), bids, levels);
        let bid = side(true, &[level(q(49, 100), 1000)]);
        assert!(counts(&p, &bid, &side(false, &[level(q(51, 100), 1000)])));
        // Offers reaching the target only by 57 cents: 8 cents apart, more than twice 3.5.
        assert!(!counts(&p, &bid, &side(false, &[level(q(51, 100), 400), level(q(57, 100), 600)])));
        // Exactly on the limit still counts; a side short of target counts for neither.
        let low = side(true, &[level(q(47, 100), 1000)]);
        assert!(counts(&p, &low, &side(false, &[level(q(54, 100), 1000)])));
        assert!(!counts(&p, &bid, &side(false, &[level(q(51, 100), 999)])));
    }

    #[test]
    fn an_anchor_at_a_fifth_of_the_target_is_not_set_by_a_small_order_at_the_top() {
        let p = program(1000, q(1, 2), q(1, 5), true, None);
        let bids = [level(q(60, 100), 10), level(q(58, 100), 300), level(q(57, 100), 800)];
        let side = walk(&p, &cent(), true, &bids);
        assert!(side.anchor == Some(q(58, 100)));
        // At or better than the anchor in full, one tick behind at the discount.
        assert!(side.scores == Q::from_u64(710));
        assert!(multiplier(&p, &cent(), true, &bids, &side, &q(60, 100)) == Q::one());
        assert!(multiplier(&p, &cent(), true, &bids, &side, &q(57, 100)) == q(1, 2));
        // Both sides must reach the target for the snapshot to count.
        let short = walk(&p, &cent(), false, &[level(q(62, 100), 999)]);
        let full = walk(&p, &cent(), false, &[level(q(62, 100), 1000)]);
        assert!(!counts(&p, &side, &short) && counts(&p, &side, &full));
    }

    #[test]
    fn a_fifth_of_the_scores_over_eight_tenths_of_the_snapshots_pays_sixteen_of_a_hundred() {
        // Kalshi's example: $100, 10,000 snapshots, 8,000 counted, a 20% share of the period's
        // score. Each counted snapshot is worth 2 across both sides, so the share is 3,200
        // side-snapshots.
        let p = program(1000, q(1, 2), q(1, 5), true, None);
        assert!(p.side_snapshot() == q(1, 200));
        assert!(p.side_snapshot().mul(&Q::from_u64(3200)) == Q::from_u64(16));
    }

    #[test]
    fn a_followed_quote_retains_its_share_as_the_others_scores_grow_and_nothing_once_it_may_have_filled() {
        let p = program(1000, q(1, 2), Q::zero(), false, None);
        let id = scoped_key(Agreement::of(Name::of(b"control program", b"p")).id());
        let mut rewards = Rewards::default();
        rewards.state(id.clone(), p.clone());
        // Nothing is followed before the origin's prints are observed.
        let bids = [level(q(50, 100), 1000)];
        let asks = [level(q(52, 100), 1000)];
        let second = NS_PER_SECOND;
        rewards.score("control", &id, &p, &cent(), &bids, &asks, second);
        assert!(rewards.open.values().all(|w| w.iter().all(Option::is_none)));
        rewards.print("control", &market(), &q(51, 100), &Q::zero());
        rewards.score("control", &id, &p, &cent(), &bids, &asks, second);
        // A second later the others at the bid have doubled: the quote's share is at least half.
        let doubled = [level(q(50, 100), 2000)];
        rewards.score("control", &id, &p, &cent(), &doubled, &asks, 2 * second);
        let kind = |buy: bool, octave: u32| Kind {
            origin: "control".into(),
            buy,
            octave,
            spread: Some(format_ratio(&q(2, 100))),
        };
        let one_second = rewards.kinds.get(&kind(true, 0)).unwrap();
        assert!(one_second.windows == 1 && one_second.filled == 0 && one_second.retained == u128::from(GRID));
        rewards.score("control", &id, &p, &cent(), &doubled, &asks, 3 * second);
        // The two-second window: a whole second, then a second at one half.
        let two_seconds = rewards.kinds.get(&kind(true, 1)).unwrap();
        assert!(two_seconds.windows == 1 && two_seconds.retained == u128::from(GRID / 4 * 3));
        // A print at the offer may have filled the offers followed since: they retain nothing.
        rewards.print("control", &market(), &q(52, 100), &Q::one());
        rewards.score("control", &id, &p, &cent(), &doubled, &asks, 4 * second);
        let offers: u64 = rewards.kinds.iter().filter(|(k, _)| !k.buy).map(|(_, c)| c.filled).sum();
        let bids_filled: u64 = rewards.kinds.iter().filter(|(k, _)| k.buy).map(|(_, c)| c.filled).sum();
        assert!(offers > 0 && bids_filled == 0);
    }
}
