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
};
use crate::markout::{bound::bound, latency::Routes, ActionId, Emitted, Kind as LabelKind, Source};
use exact::{
    num::{Cmp, PosMag, PosQ, Sign, Q},
    schema::Side,
};
use intake::order_wire::format_ratio;
use std::collections::{BTreeMap, BTreeSet};
use view::{Folded, Key};

/// A kind of order: a fill law's coordinate.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
}

/// What has been counted of one kind.
#[derive(Clone)]
pub struct Count {
    /// Its order of first appearance: its share of the risk, fixed when it appears.
    pub first: u64,
    /// Orders labelled at their arrival delay, uncensored, and those of them filled whole.
    pub labels: u64,
    pub whole: u64,
    /// The least quantity counted: an order no larger fills whole at least as often.
    pub least: Q,
}

struct Open {
    kind: Kind,
    arrival_ns: u64,
    quantity: Q,
}

/// The counts, kept current per step.
#[derive(Default)]
pub struct Fills {
    open: BTreeMap<ActionId, Open>,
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
                let next = u64::try_from(self.kinds.len()).expect("a count of kinds");
                let count = self.kinds.entry(open.kind).or_insert_with(|| Count {
                    first: next,
                    labels: 0,
                    whole: 0,
                    least: open.quantity.clone(),
                });
                count.labels += 1;
                if *filled == open.quantity {
                    count.whole += 1;
                }
                count.least = count.least.min(&open.quantity);
            }
        }
    }

    /// The counts alone, as a reader of them holds them: no order awaiting its label.
    pub fn counts(&self) -> Fills {
        Fills {
            open: BTreeMap::new(),
            kinds: self.kinds.clone(),
            unmeasured: self.unmeasured,
        }
    }

    /// A digest of every count: the kinds in order, each with what was counted of it.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = crate::markout::Sha256::new();
        h.update(b"semarb:fill-counts:v1");
        h.update(self.unmeasured.to_le_bytes());
        for (kind, count) in &self.kinds {
            crate::markout::field(&mut h, format!("{kind:?}").as_bytes());
            h.update(count.first.to_le_bytes());
            h.update(count.labels.to_le_bytes());
            h.update(count.whole.to_le_bytes());
            crate::markout::field(&mut h, format_ratio(&count.least).as_bytes());
        }
        h.finalize()
    }

    /// A gap in the tape: every order awaiting its label is left unlabelled.
    pub fn interrupt(&mut self) {
        self.open.clear();
    }

    /// The fill laws for the orders of the cut's menus: for each immediate order whose kind has
    /// been counted, at no more than the least quantity counted, the chance it fills whole is at
    /// least the bound its counts give at its share of `risk` (the k-th kind to appear taking
    /// `1/((k+1)(k+2))` of it). Also how many of the menus' orders no count speaks to, by why.
    pub fn laws(
        &self,
        view: &Folded,
        scoped: &Scoped,
        risk: &Q,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        let mut laws = Vec::new();
        let mut seen: BTreeSet<(String, Key, bool, bool, String, String)> = BTreeSet::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        let mut refuse = |why: &str| *refusals.entry(why.to_owned()).or_default() += 1;
        let touches = touches(view);
        for menu in &scoped.menus {
            for alternative in &menu.alternatives {
                for leg in &alternative.legs {
                    if !leg.mode.immediate() {
                        continue;
                    }
                    if !seen.insert((
                        leg.origin.clone(),
                        leg.listing.clone(),
                        leg.side == Side::Buy,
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
                    let kind = Kind {
                        origin: leg.origin.clone(),
                        buy: leg.side == Side::Buy,
                        immediate: true,
                        post_only: leg.mode.post_only,
                        through: through(leg.side == Side::Buy, &leg.limit, bid.as_ref(), ask.as_ref()),
                        spread: spread(bid.as_ref(), ask.as_ref()),
                    };
                    let Some(count) = self.kinds.get(&kind) else {
                        refuse("fill law: no order of this kind has been labelled at its arrival");
                        continue;
                    };
                    if leg.quantity.compare(&count.least) == Cmp::Greater {
                        refuse("fill law: larger than every order of its kind counted");
                        continue;
                    }
                    let share = (count.first + 1) * (count.first + 2);
                    let alpha = risk.over(
                        Sign::Pos,
                        &PosQ::whole(PosMag::from_u64(share).ok_or("a share")?),
                    );
                    let lower = bound(count.labels, count.whole, &alpha)?;
                    if !lower.is_positive() {
                        refuse("fill law: its counts bound a whole fill by nothing");
                        continue;
                    }
                    laws.push(Law::Event {
                        parts: vec![Part {
                            order: OrderRef {
                                quantity: count.least.clone(),
                                ..OrderRef::of(leg)
                            },
                            filled: Some(true),
                            paid: None,
                        }],
                        lower,
                        upper: Q::one(),
                    });
                }
            }
        }
        Ok((CredalSet { laws }, refusals))
    }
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
