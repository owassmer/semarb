//! What one order leaves in cash and in open positions, by the venue's order
//! rule and the listing's cited settlement terms. There is one such function.
//! The selector values an order by it and the fold labels what happened by
//! it, so a decision and its label cannot price one course two ways.
//!
//! Nothing here is a probability, and no private amount enters: a posting
//! names its origin and asset, and which pool it lands in is decided where
//! the pools are known. A venue that does not follow its own rules is not a
//! course of an order; that exposure is a limit on what is held at the venue.
use crate::markout::cash::Venue;
use exact::{
    funding::spot_exchange,
    num::{Cmp, Q},
    opt::Opt,
    schema::{BookLevel, Side},
};
use intake::admission::LimitMode;
use reading::outcome::{Schedule, Settlement};
use std::sync::Arc;
use view::{scoped_key, Key, TermRole};

/// When a posting can be spent.
#[derive(Clone, PartialEq, Eq)]
pub enum Due {
    /// With the execution that causes it.
    Execution,
    /// After the listing's determination, on the payment schedule its
    /// settlement terms state.
    Settlement(Schedule),
}

/// A signed amount of one asset at one origin: negative is paid.
#[derive(Clone, PartialEq, Eq)]
pub struct Posting {
    pub origin: String,
    pub asset: Key,
    pub amount: Q,
    pub due: Due,
}

/// A quantity of a claim held on one side.
#[derive(Clone, PartialEq, Eq)]
pub struct Holding {
    pub listing: Key,
    pub side: Side,
    pub quantity: Q,
}

/// What a course of an order does to the positions held.
#[derive(Clone, PartialEq, Eq)]
pub enum Position {
    /// Nothing is held that was not held before.
    Unchanged,
    /// A claim is held until its listing is determined.
    Opened(Holding),
    /// A claim that was held is disposed of. The holding named is the one
    /// the order closes: the opposite side of the order.
    Closed(Holding),
}

/// The postings of one course and the position it leaves.
#[derive(Clone, PartialEq, Eq)]
pub struct Outcome {
    pub postings: Vec<Posting>,
    pub position: Position,
}

/// What the terms of a listing make of an order on it.
#[derive(Clone)]
enum Instrument {
    /// A claim on a cash award. It trades under the venue's terms and pays
    /// under its cited settlement terms.
    Claim(Arc<Venue>, Arc<Settlement>),
    /// An exchange of one asset for another, complete at execution.
    Delivery(Arc<Venue>),
}

/// One order on one listing, with the terms it trades and settles under.
#[derive(Clone)]
pub struct Leg {
    pub origin: String,
    pub listing: Key,
    pub side: Side,
    pub mode: LimitMode,
    pub limit: Q,
    pub quantity: Q,
    /// The order disposes of a position the opposite order opened.
    pub closing: bool,
    instrument: Instrument,
}

/// One course of a leg: what executed, at which prices and in which
/// liquidity role, and, for a claim whose listing has been determined, the
/// award one long unit was determined to pay.
pub struct Course<'a> {
    pub slices: &'a [BookLevel],
    pub role: TermRole,
    pub unit: Option<&'a Q>,
}

/// The order's own description, before its terms are bound.
pub struct Order {
    pub origin: String,
    pub listing: Key,
    pub side: Side,
    pub mode: LimitMode,
    pub limit: Q,
    pub quantity: Q,
    pub closing: bool,
}

fn opposite(side: Side) -> Side {
    match side {
        Side::Buy => Side::Sell,
        Side::Sell => Side::Buy,
    }
}

impl Leg {
    /// An order on a claim. Its settlement terms are the ones cited for the
    /// listing the order names.
    pub fn claim(
        order: Order,
        venue: Arc<Venue>,
        settlement: Arc<Settlement>,
    ) -> Result<Self, String> {
        if !matches!(&*venue, Venue::Claim(_)) {
            return Err("a claim trades under a claim's terms".into());
        }
        if settlement.listing != order.listing || settlement.origin != order.origin {
            return Err("settlement terms cited for another listing".into());
        }
        Self::bind(order, Instrument::Claim(venue, settlement))
    }

    /// An order exchanging one asset for another.
    pub fn delivery(order: Order, venue: Arc<Venue>) -> Result<Self, String> {
        if !matches!(&*venue, Venue::Delivery(..)) {
            return Err("a delivery trades under an exchange's terms".into());
        }
        if order.closing {
            return Err("an exchange of assets closes no claim".into());
        }
        Self::bind(order, Instrument::Delivery(venue))
    }

    fn bind(order: Order, instrument: Instrument) -> Result<Self, String> {
        if !order.quantity.is_positive() || !order.limit.is_positive() {
            return Err("an order has a positive quantity and limit".into());
        }
        if order.mode.immediate() && order.mode.post_only {
            return Err("an order cannot both take at once and only rest".into());
        }
        Ok(Self {
            origin: order.origin,
            listing: order.listing,
            side: order.side,
            mode: order.mode,
            limit: order.limit,
            quantity: order.quantity,
            closing: order.closing,
            instrument,
        })
    }

    /// The payment schedule of the claim's award, where the leg is a claim.
    pub fn schedule(&self) -> Option<&Schedule> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => Some(&settlement.schedule),
            Instrument::Delivery(_) => None,
        }
    }

    /// The settlement law of the claim, where the leg is a claim.
    pub fn law(&self) -> Option<&reading::outcome::Law> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => Some(&settlement.law),
            Instrument::Delivery(_) => None,
        }
    }

    /// What `quantity` of this leg's claim held on `side` is paid where one
    /// long unit is determined at `unit`.
    pub fn award(&self, side: Side, quantity: &Q, unit: &Q) -> Result<Q, String> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => settlement.pay(side, quantity, unit),
            Instrument::Delivery(_) => Err("an exchange of assets pays no award".into()),
        }
    }

    /// The asset the leg's cash is in: a claim's settlement asset, an
    /// exchange's quote asset.
    pub fn asset(&self) -> Result<Key, String> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => Ok(scoped_key(settlement.asset.id())),
            Instrument::Delivery(venue) => match &**venue {
                Venue::Delivery(_, exchange) => Ok(scoped_key(exchange.quote.id())),
                Venue::Claim(_) => Err("a delivery trades under an exchange's terms".into()),
            },
        }
    }

    /// The postings and the position of one course of this order.
    ///
    /// What does not execute posts nothing: the venue reserved the order's
    /// principal and returns the part that did not fill, at once for an
    /// immediate order and when it is cancelled or its market closes for a
    /// resting one. So a course is priced on what executed alone.
    pub fn cash(&self, course: &Course<'_>) -> Result<Outcome, String> {
        let mut filled = Q::zero();
        for slice in course.slices {
            if !slice.qty.is_positive() {
                return Err("an execution has a positive quantity".into());
            }
            let outside = match self.side {
                Side::Buy => Cmp::Greater,
                Side::Sell => Cmp::Less,
            };
            if slice.price.compare(&self.limit) == outside {
                return Err("execution outside the order's limit".into());
            }
            filled = filled.add(&slice.qty);
        }
        if filled.compare(&self.quantity) == Cmp::Greater {
            return Err("execution exceeds the order".into());
        }
        if self.mode.post_only && course.role == TermRole::Taker && !filled.is_zero() {
            return Err("a resting-only order does not take".into());
        }
        if filled.is_zero() {
            return Ok(Outcome {
                postings: Vec::new(),
                position: Position::Unchanged,
            });
        }
        match &self.instrument {
            Instrument::Claim(venue, settlement) => {
                let asset = scoped_key(settlement.asset.id());
                let mut postings = vec![Posting {
                    origin: self.origin.clone(),
                    asset: asset.clone(),
                    amount: venue.execution(self.side, course.role, course.slices, self.closing)?,
                    due: Due::Execution,
                }];
                if self.closing {
                    // The venue returns the closed position's collateral with
                    // the execution, inside the amount above. No award
                    // follows, whatever the listing is later determined at.
                    return Ok(Outcome {
                        postings,
                        position: Position::Closed(Holding {
                            listing: self.listing.clone(),
                            side: opposite(self.side),
                            quantity: filled,
                        }),
                    });
                }
                let Some(unit) = course.unit else {
                    return Ok(Outcome {
                        postings,
                        position: Position::Opened(Holding {
                            listing: self.listing.clone(),
                            side: self.side,
                            quantity: filled,
                        }),
                    });
                };
                postings.push(Posting {
                    origin: self.origin.clone(),
                    asset,
                    amount: settlement.pay(self.side, &filled, unit)?,
                    due: Due::Settlement(settlement.schedule.clone()),
                });
                Ok(Outcome {
                    postings,
                    position: Position::Unchanged,
                })
            }
            Instrument::Delivery(venue) => {
                let Venue::Delivery(terms, exchange) = &**venue else {
                    return Err("a delivery trades under an exchange's terms".into());
                };
                if course.unit.is_some() {
                    return Err("an exchange of assets has no determination".into());
                }
                let mut base = Q::zero();
                for slice in course.slices {
                    let Opt::Some { value } =
                        spot_exchange(self.side, &slice.qty, &terms.contract_size, &slice.price)
                    else {
                        return Err("invalid delivery quantity or price".into());
                    };
                    base = base.add(&value.base);
                }
                Ok(Outcome {
                    postings: vec![
                        Posting {
                            origin: self.origin.clone(),
                            asset: scoped_key(exchange.quote.id()),
                            amount: venue.execution(self.side, course.role, course.slices, false)?,
                            due: Due::Execution,
                        },
                        Posting {
                            origin: self.origin.clone(),
                            asset: scoped_key(exchange.base.id()),
                            amount: base,
                            due: Due::Execution,
                        },
                    ],
                    position: Position::Unchanged,
                })
            }
        }
    }
}

#[cfg(test)]
mod tests;
