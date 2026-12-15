//! The fill side of `K`, counted: how often an order of a kind, issued on an observed book, was
//! filled whole by the book standing when it would have arrived.
//!
//! `markout::Fold` issues, at every change of a book, the orders the venue's rules would have
//! accepted there, and labels each with what the book standing at each of its delays would have
//! filled. The delay a count is read at is the order's arrival: the measured send-to-venue delay
//! of the desk's own orders on that route where there is one, and the route's measured round
//! trip where the desk has sent nothing yet (a round trip is no sooner than an arrival, so the
//! book it meets is no fresher). A kind of order is where
//! it is sent, its side, how it executes, how far its limit stands through the opposite quote at
//! issue (on the venue's own price grid: nothing for an order at the touch) and the quoted spread
//! there. Whether the standing book fills an order turns on where its limit stands against the
//! quotes, not on the level of its price, so orders of one stance at every price are one kind. For each kind this counts the orders labelled at their arrival delay and those
//! filled whole, and states, valid at every count (`markout::bound`), the least the chance of a
//! whole fill can be.
//!
//! The marginal law leaves payment free. Where a claim has a world law, settlement-labelled
//! orders can also bound fills on winners and on losers separately. A whole fill at a larger
//! size implies a whole fill at a smaller one in the same book. A miss need not carry over.
use super::{
    credal::{CredalSet, Law, OrderRef, Part},
    menu::Scoped,
    Leg, Resolution,
};
use crate::markout::{bound::bound, latency::Routes, ActionId, Emitted, Kind as LabelKind, Source};
use exact::{
    num::{Cmp, PosMag, PosQ, Sign, Q},
    schema::Side,
};
use intake::order_wire::format_ratio;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use view::{scoped_key, Event, Folded, Key, View};

// classified(wire_fact): five one-sided bounds per fill kind (1 marginal + 4 outcome-conditioned)
const JOINT_BOUNDS_PER_KIND: u64 = 5;
// classified(measured_machine): 6 predictable decimal size tiers (0.01, 1, 10, 100, 1_000, 10_000) keep Chernoff union bounds sharp while preventing 1-lot books from poisoning multi-lot fill laws
const SIZE_TIER_COUNT: u8 = 6;

/// Exact threshold `Q` for predictable size tier `tier ∈ 0..SIZE_TIER_COUNT`:
/// `0 => 1/100`, `1 => 1`, `2 => 10`, `3 => 100`, `4 => 1_000`, `5 => 10_000`.
fn tier_floor_q(tier: u8) -> Q {
    match tier {
        // classified(measured_machine): fractional tier 0 floor = 1/100 lot
        0 => Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(100).expect("positive")),
        1 => Q::one(),
        // classified(measured_machine): tier 2 floor = 10 lots
        2 => Q::from_u64(10),
        // classified(measured_machine): tier 3 floor = 100 lots
        3 => Q::from_u64(100),
        // classified(measured_machine): tier 4 floor = 1_000 lots
        4 => Q::from_u64(1_000),
        // classified(measured_machine): tier 5 floor = 10_000 lots
        _ => Q::from_u64(10_000),
    }
}

/// Largest size tier `t` with `tier_floor_q(t) <= q`, or `None` when `q < 1/100`.
fn size_tier_floor(q: &Q) -> Option<u8> {
    if !q.is_positive() {
        return None;
    }
    (0..SIZE_TIER_COUNT)
        .rev()
        .find(|&t| tier_floor_q(t).compare(q) != Cmp::Greater)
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
    /// Predictable decimal size tier (`0 => >= 0.01`, `1 => >= 1`, `2 => >= 10`, `3 => >= 100`,
    /// `4 => >= 1_000`, `5 => >= 10_000`).
    pub min_size_tier: u8,
}

/// What has been counted of one kind: marginal arrival fills, plus settlement-conditioned fill
/// rates (one non-overlapping trial per distinct settled market, keeping adverse selection inside `K`).
#[derive(Clone)]
pub struct Count {
    /// Its order of first appearance: its share of the risk, fixed when it appears.
    pub first: u64,
    /// Orders labelled at their arrival delay, uncensored, and those of them filled whole.
    pub labels: u64,
    pub whole: u64,
    /// Distinct settled markets where this kind's side was PAID: trials and whole fills.
    pub paid_labels: u64,
    pub paid_whole: u64,
    /// Distinct settled markets where this kind's side was NOT PAID: trials and whole fills.
    pub unpaid_labels: u64,
    pub unpaid_whole: u64,
    /// The least quantity counted: an order no larger fills whole at least as often.
    pub least: Q,
}

/// One simultaneous read per counted tier, reusable across sizes and listings. Keep the two
/// reverse-tail risk shares unspent. A tier pools orders of varying size, so a bound on how
/// often those orders *miss* gives no lower bound on misses even at the tier's smallest size.
struct Lower {
    whole: Q,
    paid: Q,
    unpaid: Q,
}

impl Count {
    fn lower(&self, risk: &Q) -> Result<Lower, String> {
        let share = self
            .first
            .checked_add(2)
            .and_then(|n| n.checked_mul(n - 1))
            .and_then(PosMag::from_u64)
            .ok_or("invalid fill risk share")?;
        let five = PosQ::whole(PosMag::from_u64(JOINT_BOUNDS_PER_KIND).ok_or("five")?);
        let alpha = risk
            .over(Sign::Pos, &PosQ::whole(share))
            .over(Sign::Pos, &five);
        Ok(Lower {
            whole: bound(self.labels, self.whole, &alpha)?,
            paid: bound(self.paid_labels, self.paid_whole, &alpha)?,
            unpaid: bound(self.unpaid_labels, self.unpaid_whole, &alpha)?,
        })
    }
}

/// The lower bounds that are strongest for at least one quantity. A point is redundant only
/// when another bound is at least as strong *and* covers at least as many contracts.
#[derive(Default)]
struct Support(Vec<(Q, Q)>);

impl Support {
    fn add(&mut self, quantity: &Q, lower: &Q) {
        let covers = |a: &Q, b: &Q| a.compare(b) != Cmp::Less;
        if !quantity.is_positive()
            || !lower.is_positive()
            || self
                .0
                .iter()
                .any(|(q, p)| covers(q, quantity) && covers(p, lower))
        {
            return;
        }
        self.0
            .retain(|(q, p)| !(covers(quantity, q) && covers(lower, p)));
        self.0.push((quantity.clone(), lower.clone()));
    }
}

struct Open {
    listing: Key,
    kind: Kind,
    arrival_ns: u64,
    quantity: Q,
}

/// The counts, kept current per step.
#[derive(Default)]
pub struct Fills {
    open: BTreeMap<ActionId, Open>,
    /// First labelled arrival trial per `(listing, kind)` awaiting that listing's final settlement
    /// (at most one trial per distinct market and kind so correlated same-market orders never
    /// inflate settlement counts).
    pending_settlement: BTreeMap<Key, BTreeMap<Kind, bool>>,
    pub kinds: BTreeMap<Kind, Count>,
    /// Orders issued on a route with no measured delay: never counted.
    pub unmeasured: u64,
}

fn through(buy: bool, limit: &Q, bid: Option<&Q>, ask: Option<&Q>) -> Option<String> {
    if buy {
        ask.map(|ask| format_ratio(&limit.sub(ask)))
    } else {
        bid.map(|bid| format_ratio(&bid.sub(limit)))
    }
}

fn spread(bid: Option<&Q>, ask: Option<&Q>) -> Option<String> {
    match (bid, ask) {
        (Some(bid), Some(ask)) => Some(format_ratio(&ask.sub(bid))),
        (Some(_), None) | (None, Some(_)) | (None, None) => None,
    }
}

impl Fills {
    /// Take one item the markout fold emitted, with the routes as measured at its cut.
    pub fn observe(&mut self, item: &Emitted, routes: &Routes) {
        match item {
            Emitted::Action(action, baseline) => {
                let Source::Counterfactual = &action.source else {
                    return;
                };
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
                            min_size_tier: 0,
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
                let Some(top_t) = size_tier_floor(&open.quantity) else {
                    return;
                };
                let bot_t = if top_t >= 1 { 1 } else { 0 };
                let filled_whole = *filled == open.quantity;
                for tier in bot_t..=top_t {
                    let kind = Kind {
                        min_size_tier: tier,
                        ..open.kind.clone()
                    };
                    let next = u64::try_from(self.kinds.len()).expect("a count of kinds");
                    let count = self.kinds.entry(kind.clone()).or_insert_with(|| Count {
                        first: next,
                        labels: 0,
                        whole: 0,
                        paid_labels: 0,
                        paid_whole: 0,
                        unpaid_labels: 0,
                        unpaid_whole: 0,
                        least: open.quantity.clone(),
                    });
                    count.labels += 1;
                    if filled_whole {
                        count.whole += 1;
                    }
                    count.least = count.least.min(&open.quantity);
                    // Record at most one arrival trial per `(listing, kind)` to grade on final settlement.
                    self.pending_settlement
                        .entry(open.listing.clone())
                        .or_default()
                        .entry(kind)
                        .or_insert(filled_whole);
                }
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
            let Some(fix) = view.payout_fix(listing) else {
                continue;
            };
            if fix.preliminary || fix.disputed {
                continue;
            }
            let listing_key = scoped_key(listing.id());
            let Some(trials) = self.pending_settlement.remove(&listing_key) else {
                continue;
            };
            let long_paid = fix.value.is_positive();
            for (kind, filled_whole) in trials {
                let Some(count) = self.kinds.get_mut(&kind) else {
                    continue;
                };
                let side_paid = if kind.buy { long_paid } else { !long_paid };
                if side_paid {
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
            }
        }
    }

    /// The counts alone, as a reader of them holds them: no order awaiting its label.
    pub fn counts(&self) -> Fills {
        Fills {
            open: BTreeMap::new(),
            pending_settlement: BTreeMap::new(),
            kinds: self.kinds.clone(),
            unmeasured: self.unmeasured,
        }
    }

    /// A digest of every count: the kinds in order, each with what was counted of it.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = crate::markout::Sha256::new();
        h.update(b"semarb:fill-counts:v4");
        h.update(self.unmeasured.to_le_bytes());
        for (kind, count) in &self.kinds {
            crate::markout::field(&mut h, format!("{kind:?}").as_bytes());
            h.update(count.first.to_le_bytes());
            h.update(count.labels.to_le_bytes());
            h.update(count.whole.to_le_bytes());
            h.update(count.paid_labels.to_le_bytes());
            h.update(count.paid_whole.to_le_bytes());
            h.update(count.unpaid_labels.to_le_bytes());
            h.update(count.unpaid_whole.to_le_bytes());
            crate::markout::field(&mut h, format_ratio(&count.least).as_bytes());
        }
        h.finalize()
    }

    /// A gap in the tape: every order awaiting its label is left unlabelled.
    pub fn interrupt(&mut self) {
        self.open.clear();
    }

    /// Read each immediate order up to the quantities its evidence covers. A displayed depth is
    /// a maximum, not a minimum order. Different tiers can give the strongest whole-fill and
    /// settlement-conditioned bounds at different sizes.
    pub fn laws(
        &self,
        view: &Folded,
        scoped: &Scoped,
        risk: &Q,
        world_laws: &CredalSet,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        let mut laws = Vec::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        let mut refuse = |why: &str| *refusals.entry(why.to_owned()).or_default() += 1;
        let touches = touches(view);
        let world_paid = extract_world_paid_bounds(world_laws, scoped);
        let mut requests: BTreeMap<(&str, &Key, bool, bool, String), Vec<&Leg>> = BTreeMap::new();
        for menu in &scoped.menus {
            for alternative in &menu.alternatives {
                let single_claim_take =
                    alternative.kind == super::menu::ActKind::Take && menu.domain.claims.len() == 1;
                for leg in &alternative.legs {
                    if !leg.mode.immediate() {
                        continue;
                    }
                    let buy = leg.side == Side::Buy;
                    // A lone uncoupled take without a world law cannot beat holding.
                    if single_claim_take
                        && !world_paid.contains_key(&(leg.origin.clone(), leg.listing.clone()))
                    {
                        continue;
                    }
                    requests
                        .entry((
                            &leg.origin,
                            &leg.listing,
                            buy,
                            leg.mode.post_only,
                            format_ratio(&leg.limit),
                        ))
                        .or_default()
                        .push(leg);
                }
            }
        }

        let mut measured = BTreeMap::new();
        for ((_, _, buy, post_only, _), legs) in requests {
            let leg = legs[0];
            let requested = legs.iter().fold(Q::zero(), |q, l| q.max(&l.quantity));
            let key = (leg.origin.clone(), leg.listing.clone());
            let (bid, ask) = match touches.get(&key) {
                Some((b, a)) => (b.as_ref(), a.as_ref()),
                None => (None, None),
            };
            let at_touch = if buy {
                ask.is_some_and(|a| leg.limit.compare(a) != Cmp::Less)
            } else {
                bid.is_some_and(|b| leg.limit.compare(b) != Cmp::Greater)
            };
            let mut kind = Kind {
                origin: leg.origin.clone(),
                buy,
                immediate: true,
                post_only,
                through: through(buy, &leg.limit, bid, ask),
                spread: spread(bid, ask),
                min_size_tier: 0,
            };
            let payout = world_paid.get(&key).filter(|p| p.binary);
            let mut whole = Support::default();
            let mut paid = Support::default();
            let mut unpaid = Support::default();
            let mut covered = Q::zero();
            let mut counted = false;
            let mut prior = Q::zero();
            for tier in 0..SIZE_TIER_COUNT {
                kind.min_size_tier = tier;
                let Some((kind, count)) = self.kinds.get_key_value(&kind) else {
                    continue;
                };
                counted = true;
                let lower = match measured.entry(kind) {
                    std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                    std::collections::btree_map::Entry::Vacant(e) => e.insert(count.lower(risk)?),
                };
                let size = requested.min(&count.least);
                whole.add(&size, &lower.whole);
                if payout.is_some() {
                    paid.add(&size, &lower.paid);
                    unpaid.add(&size, &lower.unpaid);
                }

                // C3 applies only to an actual menu request at the first tier that covers it.
                // Clipping a deeper quote to the observed size never creates a new prior.
                // classified(owner_directive): existing IOC cold-start policy (0c8d99b7), fewer than 20 labels
                let cold_min_labels = 20u64;
                if at_touch
                    && !lower.whole.is_positive()
                    && count.labels > 0
                    && count.labels < cold_min_labels
                    && count
                        .whole
                        .checked_mul(2)
                        .is_some_and(|w| w >= count.labels)
                {
                    for l in &legs {
                        if l.quantity.compare(&covered) == Cmp::Greater
                            && l.quantity.compare(&size) != Cmp::Greater
                        {
                            prior = prior.max(&l.quantity);
                        }
                    }
                }
                covered = covered.max(&size);
            }
            if !counted {
                if !at_touch {
                    refuse("fill law: no order of this kind has been labelled at its arrival");
                    continue;
                }
                prior = requested;
            }
            if prior.is_positive() {
                // classified(owner_directive): existing 50% IOC cold-start prior (0c8d99b7)
                let half = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).ok_or("two")?);
                whole.add(&prior, &half);
                refuse("fill law: cold_start_c3_prior_used");
            }
            if whole.0.is_empty() {
                refuse("fill law: its counts bound a whole fill by nothing");
            }
            if counted && payout.is_some() && paid.0.is_empty() && unpaid.0.is_empty() {
                refuse("fill law: no positive settled joint fill bound");
            }
            let mut emit = |quantity: &Q, paid, filled, lower, upper| {
                laws.push(Law::Event {
                    parts: vec![Part {
                        order: OrderRef {
                            quantity: quantity.clone(),
                            ..OrderRef::of(leg)
                        },
                        filled: Some(filled),
                        paid,
                    }],
                    lower,
                    upper,
                });
            };
            for (quantity, lower) in whole.0 {
                emit(&quantity, None, true, lower, Q::one());
            }
            let Some(payout) = payout else { continue };
            for (wins, support) in [(true, paid), (false, unpaid)] {
                let (lo, hi) = if buy == wins { &payout.yes } else { &payout.no };
                for (quantity, rate) in support.0 {
                    if lo.is_positive() {
                        emit(&quantity, Some(wins), true, lo.mul(&rate), Q::one());
                    }
                    // P(miss and paid) <= P(paid) (1 - rate). For a fixed mass this follows
                    // from the fill floor already. Voids also match 'unpaid' in the solver,
                    // but never entered our settled trials, so cannot be bounded as losses.
                    if (wins || !payout.voidable) && lo.compare(hi) == Cmp::Less {
                        emit(
                            &quantity,
                            Some(wins),
                            false,
                            Q::zero(),
                            hi.mul(&Q::one().sub(&rate)),
                        );
                    }
                }
            }
        }
        Ok((CredalSet { laws }, refusals))
    }
}

/// Bounds on determined YES and NO outcomes. A void pays neither predicate used in the
/// solver and did not enter the settlement counts. A bound on one side's probability then
/// caps the other side's mass but cannot establish a positive floor for it.
struct Payout {
    yes: (Q, Q),
    no: (Q, Q),
    voidable: bool,
    binary: bool,
}

impl Payout {
    fn intersect(&mut self) {
        self.yes.1 = self.yes.1.min(&Q::one().sub(&self.no.0));
        self.no.1 = self.no.1.min(&Q::one().sub(&self.yes.0));
        if !self.voidable {
            self.yes.0 = self.yes.0.max(&Q::one().sub(&self.no.1));
            self.no.0 = self.no.0.max(&Q::one().sub(&self.yes.1));
        }
    }
}

fn extract_world_paid_bounds(
    world_laws: &CredalSet,
    scoped: &Scoped,
) -> BTreeMap<(String, Key), Payout> {
    let mut out = BTreeMap::new();
    for law in &world_laws.laws {
        let Law::World { at, lower, upper } = law else {
            continue;
        };
        let [(origin, listing, Resolution::Determined(award))] = at.as_slice() else {
            continue;
        };
        if !lower.is_positive() && *upper == Q::one() {
            continue;
        }
        let payout = out
            .entry((origin.clone(), listing.clone()))
            .or_insert_with(|| Payout {
                yes: (Q::zero(), Q::one()),
                no: (Q::zero(), Q::one()),
                voidable: false,
                binary: true,
            });
        let interval = if award.is_positive() {
            &mut payout.yes
        } else {
            &mut payout.no
        };
        interval.0 = interval.0.max(lower);
        interval.1 = interval.1.min(upper);
    }
    for menu in &scoped.menus {
        for (i, claim) in menu.domain.claims.iter().enumerate() {
            let Some(payout) = out.get_mut(&(claim.origin.clone(), claim.listing.clone())) else {
                continue;
            };
            // Counts grade a sell as paid only on a zero long award. Interior grades can pay
            // both sides, so retain only the marginal fill read in such a world domain.
            let reading::outcome::Law::Complement { full, .. } = &claim.settlement.law else {
                payout.binary = false;
                continue;
            };
            payout.voidable |= claim.admits_void_refund;
            for world in &menu.domain.worlds {
                match &world.resolutions[i] {
                    Resolution::Determined(q) => payout.binary &= q.is_zero() || q == full,
                    Resolution::VoidRefund => payout.voidable = true,
                    Resolution::Pending => payout.binary = false,
                }
            }
        }
    }
    out.retain(|_, p| {
        if !p.binary {
            return true;
        }
        p.intersect();
        p.yes.0.compare(&p.yes.1) != Cmp::Greater && p.no.0.compare(&p.no.1) != Cmp::Greater
    });
    out
}

/// The best bid and ask displayed for every listing at the cut, a full book before its top quote.
fn touches(view: &Folded) -> BTreeMap<(String, Key), (Option<Q>, Option<Q>)> {
    let price = |l: exact::schema::BookLevel| l.price;
    let mut out = BTreeMap::new();
    for cell in view.market.cells() {
        let touch = match (&cell.book, &cell.top) {
            (Some(book), _) => (book.bids.first().map(price), book.asks.first().map(price)),
            (None, Some(top)) => (top.bids.first().map(price), top.asks.first().map(price)),
            (None, None) => continue,
        };
        out.insert(
            (cell.origin.clone(), view::scoped_key(cell.listing.id())),
            touch,
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::credal::total_risk;

    fn q(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap())
    }

    #[test]
    fn extract_world_paid_bounds_intersects_yes_and_no_world_laws_for_both_sides() {
        let m: Key = (b"kalshi market".to_vec(), b"KXBTC-TEST".to_vec());
        let laws = CredalSet {
            laws: vec![
                Law::World {
                    at: vec![("kalshi".into(), m.clone(), Resolution::Determined(Q::one()))],
                    lower: q(7, 10),
                    upper: q(9, 10),
                },
                Law::World {
                    at: vec![(
                        "kalshi".into(),
                        m.clone(),
                        Resolution::Determined(Q::zero()),
                    )],
                    lower: q(15, 100),
                    upper: q(35, 100),
                },
            ],
        };
        let scoped = Scoped {
            cut: 0,
            chain: [0; 32],
            menus: Vec::new(),
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let bounds = extract_world_paid_bounds(&laws, &scoped);
        let payout = bounds.get(&("kalshi".into(), m)).unwrap();
        // Buy YES paid: [0.70, 0.90] ∩ [1 - 0.35, 1 - 0.15] = [0.70, 0.85].
        let buy = &payout.yes;
        assert!(buy.0 == q(7, 10) && buy.1 == q(85, 100));
        // Sell YES (paid when award == 0): [0.15, 0.30].
        let sell = &payout.no;
        assert!(sell.0 == q(15, 100) && sell.1 == q(3, 10));
    }

    /// The recorded ETH ask is 1,099 contracts. The counts and the world law in these
    /// controls are synthetic, independent of the market's actual resolution.
    fn eth_ask() -> (Folded, Scoped, Kind, CredalSet) {
        use crate::outcome::tests::{decision::one_take, eth_market};
        use exact::schema::{BookExtent, BookLevel};
        let (_, listing, _, _, lot, ask, bid) = eth_market();
        let rows: Vec<serde_json::Value> =
            serde_json::from_str(include_str!("eth_leg.json")).unwrap();
        let data: serde_json::Value =
            serde_json::from_str(rows[0]["body"].as_str().unwrap()).unwrap();
        let qty = |field: &str| {
            intake::forecast::number(data["markets"][0][field].as_str().unwrap()).unwrap()
        };
        let size = qty("yes_ask_size_fp");
        let lots = format_ratio(&size.over(Sign::Pos, &lot)).parse().unwrap();
        let (scoped, _, leg) = one_take(lots);
        assert!(leg.quantity == size && leg.limit == ask);
        let kind = Kind {
            origin: leg.origin.clone(),
            buy: true,
            immediate: true,
            post_only: false,
            through: Some("0".into()),
            spread: Some(format_ratio(&ask.sub(&bid))),
            min_size_tier: 1,
        };
        let mut view = Folded::default();
        view.apply(
            1,
            scoped.menus[0].at,
            &Event::BookSnapshot {
                origin: leg.origin.clone(),
                stream_id: 1,
                listing,
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: bid,
                    qty: qty("yes_bid_size_fp"),
                }],
                asks: vec![BookLevel {
                    price: ask,
                    qty: size,
                }],
                sequence: Some(1),
            },
        );
        let payout = CredalSet {
            laws: vec![Law::World {
                at: vec![(leg.origin, leg.listing, Resolution::Determined(Q::one()))],
                lower: q(7, 10),
                upper: q(8, 10),
            }],
        };
        (view, scoped, kind, payout)
    }

    fn count(first: u64, labels: u64, whole: u64, least: u64) -> Count {
        Count {
            first,
            labels,
            whole,
            paid_labels: 0,
            paid_whole: 0,
            unpaid_labels: 0,
            unpaid_whole: 0,
            least: Q::from_u64(least),
        }
    }

    #[test]
    fn arrival_counts_change_the_order_sent_on_the_same_recorded_book() {
        use crate::outcome::{
            credal::source_risk,
            joint::{decide_priced, orders, Tier},
            tests::decision::sizing::{book, check_wire},
        };
        let (fold, scoped, bankroll, ask) = book();
        let (_, _, mut kind, payout) = eth_ask();
        // The same 200 large trials (100 fills) are included in each wider sample.
        // The 1,800 added fills occur only at the indicated small size. Neither
        // experiment changes displayed liquidity or the assumed settlement interval.
        for size in [0, 1, 10] {
            let mut history = Fills::default();
            for tier in 1..=3 {
                kind.min_size_tier = tier;
                let record = if tier_floor_q(tier).compare(&Q::from_u64(size)) != Cmp::Greater {
                    count(u64::from(tier - 1), 2000, 1900, size)
                } else {
                    count(u64::from(tier - 1), 200, 100, 125)
                };
                history.kinds.insert(kind.clone(), record);
            }
            let (fills, _) = history
                .laws(fold.folded(), &scoped, &source_risk(3), &payout)
                .unwrap();
            let laws = CredalSet {
                laws: payout.laws.clone(),
            }
            .with(fills);
            let priced = decide_priced(&scoped, &bankroll, &laws, &BTreeMap::new()).unwrap();
            let (send, cancel) = orders(&priced.joint, &priced.decision).unwrap();
            assert!(cancel.is_empty() && !priced.decision.timed_out);
            if size == 0 {
                assert!(send.is_empty() && priced.decision.tier.is_none());
                continue;
            }
            let [(c, _, leg)] = send.as_slice() else {
                panic!("one supported take")
            };
            assert!(priced.decision.tier == Some(Tier::CredalGrowth));
            assert!(OrderRef::of(&ask).covers(leg) && leg.quantity == Q::from_u64(size));
            if size == 10 {
                let reserved = priced.joint.reserved[*c][0].mul(&priced.decision.units[*c]);
                assert!(reserved == q(39_642, 10_000));
                check_wire(&fold, leg, reserved);
            }
        }
    }

    #[test]
    fn deeper_quote_preserves_every_strict_improvement_in_fill_support() {
        let (view, scoped, mut kind, payout) = eth_ask();
        let mut fills = Fills::default();
        // Nested observations. The 1-contract tier is stronger than the 125-contract one.
        // With no 10..99 trials, tiers 2 and 3 cover the same size. Retain just the stronger.
        fills.kinds.insert(kind.clone(), count(0, 2_000, 1_900, 1));
        kind.min_size_tier = 2;
        fills.kinds.insert(kind.clone(), count(1, 200, 100, 125));
        kind.min_size_tier = 3;
        fills.kinds.insert(kind, count(2, 200, 100, 125));
        let risk = total_risk();
        let (laws, refused) = fills.laws(&view, &scoped, &risk, &payout).unwrap();
        assert!(!refused.contains_key("fill law: cold_start_c3_prior_used"));
        assert_eq!(laws.laws.len(), 2);
        for (i, (size, trials, hits, share)) in [(1, 2_000, 1_900, 10), (125, 200, 100, 30)]
            .into_iter()
            .enumerate()
        {
            let Law::Event {
                parts,
                lower,
                upper,
            } = &laws.laws[i]
            else {
                panic!("event")
            };
            let alpha = risk.over(Sign::Pos, &PosQ::whole(PosMag::from_u64(share).unwrap()));
            assert!(parts[0].order.quantity == Q::from_u64(size));
            assert!(parts[0].filled == Some(true) && parts[0].paid.is_none());
            assert!(*lower == bound(trials, hits, &alpha).unwrap() && *upper == Q::one());
        }
        let unknown = CredalSet { laws: Vec::new() };
        assert!(fills
            .laws(&view, &scoped, &risk, &unknown)
            .unwrap()
            .0
            .laws
            .is_empty());
    }

    #[test]
    fn clipping_never_creates_a_cold_start_prior() {
        let (view, mut scoped, kind, payout) = eth_ask();
        let mut fills = Fills::default();
        let read = |f: &Fills, s: &Scoped| f.laws(&view, s, &total_risk(), &payout).unwrap().0;
        assert_eq!(read(&fills, &scoped).laws.len(), 1);
        fills.kinds.insert(kind, count(0, 1, 1, 1));
        assert!(read(&fills, &scoped).laws.is_empty());
        // A real one-contract request is still eligible, only up to its requested quantity.
        let mut smaller = scoped.menus[0].alternatives[1].clone();
        smaller.legs[0].quantity = Q::one();
        scoped.menus[0].alternatives.push(smaller);
        let laws = read(&fills, &scoped);
        assert_eq!(laws.laws.len(), 1);
        let Law::Event { parts, lower, .. } = &laws.laws[0] else {
            panic!("event")
        };
        assert!(parts[0].order.quantity == Q::one() && *lower == q(1, 2));
    }

    #[test]
    fn pooled_sizes_bound_only_fills_from_below_and_void_is_not_a_settled_loss() {
        let (view, scoped, kind, payout) = eth_ask();
        let mut fills = Fills::default();
        let mut history = count(0, 500, 300, 1);
        history.paid_labels = 200;
        history.paid_whole = 100;
        history.unpaid_labels = 200;
        history.unpaid_whole = 100;
        fills.kinds.insert(kind, history);
        let (laws, _) = fills.laws(&view, &scoped, &total_risk(), &payout).unwrap();
        let rate = bound(200, 100, &q(1, 1_000)).unwrap();
        assert_eq!(laws.laws.len(), 3);
        for law in &laws.laws {
            let Law::Event {
                parts,
                lower,
                upper,
            } = law
            else {
                panic!("event")
            };
            assert!(parts[0].order.quantity == Q::one());
            match (parts[0].filled, parts[0].paid) {
                (Some(true), None) => assert!(*upper == Q::one()),
                (Some(true), Some(true)) => {
                    assert!(*lower == q(7, 10).mul(&rate) && *upper == Q::one());
                }
                (Some(false), Some(true)) => {
                    assert!(lower.is_zero() && *upper == q(8, 10).mul(&Q::one().sub(&rate)));
                }
                _ => panic!("unmeasured void mass cannot establish losses"),
            }
        }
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
    fn size_tiers_prevent_one_lot_trials_from_poisoning_multi_lot_fill_laws() {
        assert_eq!(size_tier_floor(&q(5, 100)), Some(0));
        assert_eq!(size_tier_floor(&Q::from_u64(1)), Some(1));
        assert_eq!(size_tier_floor(&Q::from_u64(50)), Some(2));
        assert_eq!(size_tier_floor(&Q::from_u64(100)), Some(3));
        // 100-lot trials populate tiers 1..=3; a 1-lot trial populates tier 1 only,
        // leaving tier 3 (`least = 100 >= 25`) intact for a 25-lot unwind, or up to
        // 100 lots on a 500-lot book.
        assert!(tier_floor_q(3).compare(&Q::from_u64(25)) != Cmp::Less);
        assert!(tier_floor_q(3).compare(&Q::from_u64(100)) != Cmp::Greater);
        assert!(tier_floor_q(3).compare(&Q::from_u64(500)) == Cmp::Less);
    }
}
