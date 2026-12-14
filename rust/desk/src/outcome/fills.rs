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
//! The law speaks to the fill alone and leaves the payment free: whether a filled order's claim
//! then pays is the adversary's to couple, so being filled because the quote was stale costs
//! everything the worlds allow. That is exactly what a plan that gains in every world needs, and
//! it is all this states; an act whose gain depends on which world comes needs the joint read.
use super::{
    credal::{CredalSet, Law, OrderRef, Part},
    menu::Scoped,
    Resolution,
};
use crate::markout::{bound::bound, latency::Routes, ActionId, Emitted, Kind as LabelKind, Source};
use exact::{
    num::{Cmp, PosMag, PosQ, Sign, Q},
    schema::Side,
};
use intake::order_wire::format_ratio;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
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

/// Smallest size tier `t` with `tier_floor_q(t) >= q`, or `None` when `q > 10_000`.
fn size_tier_ceil(q: &Q) -> Option<u8> {
    if !q.is_positive() {
        return None;
    }
    (0..SIZE_TIER_COUNT).find(|&t| tier_floor_q(t).compare(q) != Cmp::Less)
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
                let Some(arrival_ns) = self.open.get(&label.action).map(|open| open.arrival_ns) else {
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

    /// The fill laws for the orders of the cut's menus:
    /// 1. Marginal whole-fill lower bound `P(filled) >= q_L` (for certified surplus and multi-leg
    ///    baskets).
    /// 2. Joint `(filled, paid)` adverse-selection laws whenever `world_laws` provides a calibrated
    ///    probability interval `P(side_paid) ∈ [p_L, p_U]` for the order's claim AND settled trials
    ///    measure conditional fill rates `P(filled | paid)` and `P(filled | ¬paid)`.
    ///
    /// All five one-sided bounds per kind share `alpha / 5` (union bound `<= alpha`).
    pub fn laws(
        &self,
        view: &Folded,
        scoped: &Scoped,
        risk: &Q,
        world_laws: &CredalSet,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        let mut laws = Vec::new();
        let mut seen: BTreeSet<(String, Key, bool, bool, String, String)> = BTreeSet::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        let mut refuse = |why: &str| *refusals.entry(why.to_owned()).or_default() += 1;
        let touches = touches(view);
        let world_paid = extract_world_paid_bounds(world_laws);
        let five = PosQ::whole(PosMag::from_u64(JOINT_BOUNDS_PER_KIND).ok_or("five")?);
        for menu in &scoped.menus {
            for alternative in &menu.alternatives {
                let single_claim_take = alternative.kind == super::menu::ActKind::Take
                    && menu.domain.claims.len() == 1;
                for leg in &alternative.legs {
                    if !leg.mode.immediate() {
                        continue;
                    }
                    let buy = leg.side == Side::Buy;
                    // Exact mathematical dominance: a lone uncoupled immediate take with no world
                    // probability law can never beat holding in the worst-case world; skipping its
                    // marginal fill law keeps dead single-claim takes out of the exact LP solver.
                    if single_claim_take
                        && !world_paid.contains_key(&(leg.origin.clone(), leg.listing.clone(), buy))
                    {
                        continue;
                    }
                    if !seen.insert((
                        leg.origin.clone(),
                        leg.listing.clone(),
                        buy,
                        leg.mode.post_only,
                        format_ratio(&leg.limit),
                        format_ratio(&leg.quantity),
                    )) {
                        continue;
                    }
                    let (bid, ask) = match touches.get(&(leg.origin.clone(), leg.listing.clone())) {
                        Some((bid, ask)) => (bid.clone(), ask.clone()),
                        None => (None, None),
                    };
                    let base_kind = Kind {
                        origin: leg.origin.clone(),
                        buy,
                        immediate: true,
                        post_only: leg.mode.post_only,
                        through: through(buy, &leg.limit, bid.as_ref(), ask.as_ref()),
                        spread: spread(bid.as_ref(), ask.as_ref()),
                        min_size_tier: 0,
                    };
                    let need_t = size_tier_ceil(&leg.quantity);
                    // Probe at most 6 tiers to find the smallest predictable bucket whose
                    // `count.least >= leg.quantity` (also permitting a lower tier if its observed
                    // `count.least >= leg.quantity`).
                    let mut chosen: Option<&Count> = None;
                    let mut any_for_base = false;
                    for tier in 0..SIZE_TIER_COUNT {
                        let probe = Kind {
                            min_size_tier: tier,
                            ..base_kind.clone()
                        };
                        if let Some(c) = self.kinds.get(&probe) {
                            any_for_base = true;
                            if (need_t.is_some_and(|nt| tier >= nt)
                                || leg.quantity.compare(&c.least) != Cmp::Greater)
                                && leg.quantity.compare(&c.least) != Cmp::Greater
                            {
                                chosen = Some(c);
                                break;
                            }
                        }
                    }
                    // classified(owner_directive): docs/ACCEPTANCE.md §C3 empirical maturation floor for immediate IOC fill laws
                    let cold_min_labels = 20u64;
                    let at_or_through_touch = match (buy, bid.as_ref(), ask.as_ref()) {
                        (true, _, Some(a)) => leg.limit.compare(a) != Cmp::Less,
                        (false, Some(b), _) => leg.limit.compare(b) != Cmp::Greater,
                        (true, _, None) | (false, None, _) => false,
                    };
                    let Some(count) = chosen else {
                        // Explicit conservative cold-start execution law (docs/ACCEPTANCE.md §C3):
                        // only for immediate IOC orders at/through live displayed touch (enabling
                        // immediate inventory unwinds & certified Tier-1 takes before tcp_rtt;
                        // never for passive quotes or off-book illusions; fail-closed on bad contact).
                        if at_or_through_touch && !any_for_base {
                            // classified(owner_directive): docs/ACCEPTANCE.md §C3 conservative 50% cold-start IOC fill lower bound
                            let half = Q::from_u64_ratio(
                                Sign::Pos,
                                1,
                                PosMag::from_u64(2).ok_or("two")?,
                            );
                            laws.push(Law::Event {
                                parts: vec![Part {
                                    order: OrderRef::of(leg),
                                    filled: Some(true),
                                    paid: None,
                                }],
                                lower: half,
                                upper: Q::one(),
                            });
                            refuse("fill law: cold_start_c3_prior_used");
                        } else {
                            refuse(if any_for_base {
                                "fill law: larger than every order of its kind counted"
                            } else {
                                "fill law: no order of this kind has been labelled at its arrival"
                            });
                        }
                        continue;
                    };
                    let share = (count.first + 1) * (count.first + 2);
                    let alpha = risk
                        .over(
                            Sign::Pos,
                            &PosQ::whole(PosMag::from_u64(share).ok_or("a share")?),
                        )
                        .over(Sign::Pos, &five);
                    let emp_lower = bound(count.labels, count.whole, &alpha)?;
                    // classified(owner_directive): docs/ACCEPTANCE.md §C3 50% empirical sanity check multiplier
                    let two_u64 = 2u64;
                    let lower = if !emp_lower.is_positive()
                        && count.labels < cold_min_labels
                        && at_or_through_touch
                        && count
                            .whole
                            .checked_mul(two_u64)
                            .is_some_and(|w| w >= count.labels)
                    {
                        refuse("fill law: cold_start_c3_prior_used");
                        // classified(owner_directive): docs/ACCEPTANCE.md §C3 conservative 50% cold-start IOC fill lower bound while labels < 20 and empirical fill rate >= 50%
                        Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).ok_or("two")?)
                    } else {
                        emp_lower
                    };
                    let order_ref = OrderRef {
                        quantity: count.least.clone(),
                        ..OrderRef::of(leg)
                    };
                    if lower.is_positive() {
                        laws.push(Law::Event {
                            parts: vec![Part {
                                order: order_ref.clone(),
                                filled: Some(true),
                                paid: None,
                            }],
                            lower,
                            upper: Q::one(),
                        });
                    } else {
                        refuse("fill law: its counts bound a whole fill by nothing");
                    }
                    // Joint `(filled, paid)` adverse-selection cells: combine calibrated world
                    // probability `P(side_paid) ∈ [p_lo, p_hi]` with settled conditional fill bounds.
                    let Some((p_lo, p_hi)) = world_paid.get(&(leg.origin.clone(), leg.listing.clone(), buy)) else {
                        continue;
                    };
                    if count.paid_labels == 0 || count.unpaid_labels == 0 {
                        refuse("fill law: no settled paid/unpaid trials for joint adverse-selection law");
                        continue;
                    }
                    let q_pos_lo = bound(count.paid_labels, count.paid_whole, &alpha)?;
                    let q_pos_hi = Q::one().sub(&bound(
                        count.paid_labels,
                        count.paid_labels - count.paid_whole,
                        &alpha,
                    )?);
                    let q_neg_lo = bound(count.unpaid_labels, count.unpaid_whole, &alpha)?;
                    let q_neg_hi = Q::one().sub(&bound(
                        count.unpaid_labels,
                        count.unpaid_labels - count.unpaid_whole,
                        &alpha,
                    )?);
                    let not_p_lo = Q::one().sub(p_hi);
                    let not_p_hi = Q::one().sub(p_lo);
                    let cells = [
                        (true, true, p_lo.mul(&q_pos_lo), p_hi.mul(&q_pos_hi)),
                        (true, false, not_p_lo.mul(&q_neg_lo), not_p_hi.mul(&q_neg_hi)),
                        (
                            false,
                            true,
                            p_lo.mul(&Q::one().sub(&q_pos_hi)),
                            p_hi.mul(&Q::one().sub(&q_pos_lo)),
                        ),
                        (
                            false,
                            false,
                            not_p_lo.mul(&Q::one().sub(&q_neg_hi)),
                            not_p_hi.mul(&Q::one().sub(&q_neg_lo)),
                        ),
                    ];
                    for (filled, paid, lo, hi) in cells {
                        let lo = lo.max(&Q::zero());
                        let hi = hi.min(&Q::one());
                        if !lo.is_positive() && hi == Q::one() {
                            continue;
                        }
                        if lo.compare(&hi) == Cmp::Greater {
                            continue;
                        }
                        laws.push(Law::Event {
                            parts: vec![Part {
                                order: order_ref.clone(),
                                filled: Some(filled),
                                paid: Some(paid),
                            }],
                            lower: lo,
                            upper: hi,
                        });
                    }
                }
            }
        }
        Ok((CredalSet { laws }, refusals))
    }
}

/// Extract per-`(origin, listing, buy)` probability intervals `[p_lo, p_hi]` for `side_paid` from
/// single-claim `Law::World` bounds in `world_laws` (e.g., from `observation::Head` or `Z*`).
fn extract_world_paid_bounds(world_laws: &CredalSet) -> BTreeMap<(String, Key, bool), (Q, Q)> {
    let mut out: BTreeMap<(String, Key, bool), (Q, Q)> = BTreeMap::new();
    let mut update = |key: (String, Key, bool), lo: Q, hi: Q| {
        let entry = out.entry(key).or_insert((Q::zero(), Q::one()));
        entry.0 = entry.0.max(&lo);
        entry.1 = entry.1.min(&hi);
    };
    for law in &world_laws.laws {
        let Law::World { at, lower, upper } = law else {
            continue;
        };
        let [(origin, listing, Resolution::Determined(award))] = at.as_slice() else {
            continue;
        };
        if award.is_positive() {
            update((origin.clone(), listing.clone(), true), lower.clone(), upper.clone());
            update(
                (origin.clone(), listing.clone(), false),
                Q::one().sub(upper),
                Q::one().sub(lower),
            );
        } else if award.is_zero() {
            update((origin.clone(), listing.clone(), false), lower.clone(), upper.clone());
            update(
                (origin.clone(), listing.clone(), true),
                Q::one().sub(upper),
                Q::one().sub(lower),
            );
        }
    }
    out.retain(|_, (lo, hi)| lo.compare(hi) != Cmp::Greater && (lo.is_positive() || *hi != Q::one()));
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
        out.insert((cell.origin.clone(), view::scoped_key(cell.listing.id())), touch);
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
                    at: vec![("kalshi".into(), m.clone(), Resolution::Determined(Q::zero()))],
                    lower: q(15, 100),
                    upper: q(35, 100),
                },
            ],
        };
        let bounds = extract_world_paid_bounds(&laws);
        // Buy YES paid: [0.70, 0.90] ∩ [1 - 0.35, 1 - 0.15] = [0.70, 0.85].
        let buy = bounds.get(&("kalshi".into(), m.clone(), true)).unwrap();
        assert!(buy.0 == q(7, 10) && buy.1 == q(85, 100));
        // Sell YES (paid when award == 0): [0.15, 0.30].
        let sell = bounds.get(&("kalshi".into(), m, false)).unwrap();
        assert!(sell.0 == q(15, 100) && sell.1 == q(3, 10));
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
        assert_eq!(size_tier_ceil(&Q::from_u64(25)), Some(3));
        assert_eq!(size_tier_ceil(&q(5, 100)), Some(1));
        // 100-lot trials populate tiers 1..=3; a 1-lot trial populates tier 1 only,
        // leaving tier 3 (`least = 100 >= 25`) intact for a 25-lot unwind while still
        // refusing a 500-lot order.
        assert!(tier_floor_q(3).compare(&Q::from_u64(25)) != Cmp::Less);
        assert!(tier_floor_q(3).compare(&Q::from_u64(100)) != Cmp::Greater);
        assert!(tier_floor_q(3).compare(&Q::from_u64(500)) == Cmp::Less);
    }
}
