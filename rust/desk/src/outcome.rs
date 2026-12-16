//! What an order or capital transfer leaves in cash and in open positions, by
//! the venue's order rule and the listing's cited settlement terms. There is
//! one such function: the selector values policies by it and the fold labels
//! realized courses by it, so a decision and its label never price one course
//! two ways.
//!
//! Nothing here is a probability, and no private balance enters: a posting
//! names its origin and asset, and which pool it lands in is decided where
//! the pools are known. Every governing settlement basis (nominal determination,
//! graded/measured payoff, delayed fallback, review interval, void/return of
//! consideration, multi-asset spot/physical delivery, and cross-pool treasury
//! transfer) enters explicitly without binary collapse.
mod bootstrap;
pub mod credal;
pub mod fills;
pub mod forecast;
pub mod joint;
pub mod menu;
pub mod observation;
pub mod reward;
pub mod rfq;
pub mod sleeve;
pub mod upstream;
pub mod world;

use crate::markout::cash::Venue;
use exact::{
    funding::{binary_unit_outlay, spot_exchange, AwardFunding, OrderSpec},
    num::{Cmp, Q},
    opt::Opt,
    schema::{BookLevel, Side},
};
use intake::admission::LimitMode;
use reading::outcome::{Schedule, Settlement};
use std::sync::Arc;
use view::{scoped_key, Key, OrderIntent, TermRole};

/// When a posting becomes spendable.
#[derive(Clone, PartialEq, Eq)]
pub enum Due {
    /// Immediately with the execution that causes it.
    Execution,
    /// At the common decision epoch boundary (e.g., returned unfilled reserve
    /// or stage-1 recourse execution).
    Epoch,
    /// After the listing's determination, on the payment schedule its
    /// settlement terms state.
    Settlement(Schedule),
}

/// Governing settlement resolution of a claim on a world path.
#[derive(Clone, PartialEq, Eq)]
pub enum Resolution {
    /// Unresolved at the current decision epoch: the position remains open in
    /// the successor state and carries continuation value.
    Pending,
    /// Determined at `long_unit` per long contract (covering nominal binary,
    /// interior scalar/graded awards, piecewise-affine `MeasuredAward` points,
    /// delayed fallback awards, and review-discretion endpoints).
    Determined(Q),
    /// Voided / return-of-consideration: original principal outlay paid to
    /// open the position is refunded on the governing settlement schedule (not
    /// collapsed into `"no"`), and the opened claim position cancels cleanly.
    VoidRefund,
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
    /// A claim is held until its listing is determined or unwound.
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

/// What the terms of a listing or capital rail make of an act on it.
#[derive(Clone)]
enum Instrument {
    /// A claim on a cash award. It trades under the venue's terms and pays
    /// under its cited settlement terms.
    Claim(Arc<Venue>, Arc<Settlement>),
    /// An exchange of one asset for another, complete at execution.
    Delivery(Arc<Venue>),
    /// A direct treasury transfer of `asset` from `origin` (`from`) to
    /// `to_origin`, deducting `fee` in `asset` at `origin`.
    Transfer {
        to_origin: String,
        asset: Key,
        fee: Q,
        schedule: Schedule,
    },
}

/// One order or capital-rail transfer leg, bound to the terms it executes and
/// settles under.
#[derive(Clone)]
pub struct Leg {
    pub origin: String,
    /// Set at book binding and retained on quantity changes and liquidation.
    pub account: Option<String>,
    pub listing: Key,
    pub side: Side,
    pub mode: LimitMode,
    pub limit: Q,
    pub quantity: Q,
    /// The order disposes of a position the opposite order opened.
    pub closing: bool,
    pub quote: Option<Arc<rfq::QuotePlan>>,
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
#[derive(Clone)]
pub struct Order {
    pub origin: String,
    pub listing: Key,
    pub side: Side,
    pub mode: LimitMode,
    pub limit: Q,
    pub quantity: Q,
    pub closing: bool,
}

pub fn opposite(side: Side) -> Side {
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

    /// A treasury transfer of `quantity` of `asset` from `from_origin` to
    /// `to_origin`, paying `fee` in `asset` at `from_origin`.
    pub fn transfer(
        from_origin: String,
        to_origin: String,
        rail_key: Key,
        asset: Key,
        quantity: Q,
        fee: Q,
        schedule: Schedule,
    ) -> Result<Self, String> {
        if from_origin.is_empty() || to_origin.is_empty() || from_origin == to_origin {
            return Err("a transfer moves an asset between two distinct origins".into());
        }
        if !quantity.is_positive() || fee.is_negative() {
            return Err("a transfer has positive quantity and nonnegative fee".into());
        }
        Ok(Self {
            origin: from_origin,
            account: None,
            listing: rail_key,
            side: Side::Buy,
            mode: LimitMode::IOC,
            limit: Q::one(),
            quantity,
            closing: false,
            quote: None,
            instrument: Instrument::Transfer {
                to_origin,
                asset,
                fee,
                schedule,
            },
        })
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
            account: None,
            listing: order.listing,
            side: order.side,
            mode: order.mode,
            limit: order.limit,
            quantity: order.quantity,
            closing: order.closing,
            quote: None,
            instrument,
        })
    }

    /// Construct the opposite-side leg that closes (or trades back) `quantity`
    /// of what this leg opened, at `limit` under `mode`. Works for both
    /// partial and whole fills across claims (`Complement` and `Premium`) and
    /// multi-asset deliveries.
    pub fn close_leg(&self, quantity: &Q, limit: &Q, mode: LimitMode) -> Result<Self, String> {
        let rev_side = opposite(self.side);
        let mut close = match &self.instrument {
            Instrument::Claim(venue, settlement) => {
                if self.closing {
                    return Err("a closing leg does not open a claim to close".into());
                }
                Self::claim(
                    Order {
                        origin: self.origin.clone(),
                        listing: self.listing.clone(),
                        side: rev_side,
                        mode,
                        limit: limit.clone(),
                        quantity: quantity.clone(),
                        closing: true,
                    },
                    venue.clone(),
                    settlement.clone(),
                )
            }
            Instrument::Delivery(venue) => Self::delivery(
                Order {
                    origin: self.origin.clone(),
                    listing: self.listing.clone(),
                    side: rev_side,
                    mode,
                    limit: limit.clone(),
                    quantity: quantity.clone(),
                    closing: false,
                },
                venue.clone(),
            ),
            Instrument::Transfer { .. } => {
                Err("a treasury transfer is reversed by an explicit return transfer".into())
            }
        }?;
        close.account.clone_from(&self.account);
        Ok(close)
    }

    pub fn in_account(mut self, account: &str) -> Self {
        self.account = Some(account.to_owned());
        self
    }

    /// Clone this leg with a scaled order quantity (for on-grid portfolio sizing).
    pub fn with_quantity(&self, quantity: Q) -> Result<Self, String> {
        if !quantity.is_positive() {
            return Err("an order has a positive quantity".into());
        }
        let mut copy = self.clone();
        copy.quantity = quantity;
        Ok(copy)
    }

    /// The liquidity roles an order of this mode can execute in.
    pub fn roles(&self) -> &'static [TermRole] {
        if self.mode.immediate() {
            &[TermRole::Taker]
        } else if self.mode.post_only {
            &[TermRole::Maker]
        } else {
            &[TermRole::Taker, TermRole::Maker]
        }
    }

    /// Underlying venue handle where this leg is a venue order.
    pub fn venue(&self) -> Option<&Arc<Venue>> {
        match &self.instrument {
            Instrument::Claim(venue, _) | Instrument::Delivery(venue) => Some(venue),
            Instrument::Transfer { .. } => None,
        }
    }

    /// Underlying settlement handle where this leg is a claim.
    pub fn settlement(&self) -> Option<&Arc<Settlement>> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => Some(settlement),
            Instrument::Delivery(_) | Instrument::Transfer { .. } => None,
        }
    }

    /// The payment schedule of the leg's settlement or transfer, where applicable.
    pub fn schedule(&self) -> Option<&Schedule> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => Some(&settlement.schedule),
            Instrument::Delivery(_) => None,
            Instrument::Transfer { schedule, .. } => Some(schedule),
        }
    }

    /// The settlement law of the claim, where the leg is a claim.
    pub fn law(&self) -> Option<&reading::outcome::Law> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => Some(&settlement.law),
            Instrument::Delivery(_) | Instrument::Transfer { .. } => None,
        }
    }

    /// What `quantity` of this leg's claim held on `side` is paid where one
    /// long unit is determined at `unit`.
    pub fn award(&self, side: Side, quantity: &Q, unit: &Q) -> Result<Q, String> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => settlement.pay(side, quantity, unit),
            Instrument::Delivery(_) => Err("an exchange of assets pays no award".into()),
            Instrument::Transfer { .. } => Err("a treasury transfer pays no claim award".into()),
        }
    }

    /// What `quantity` of this leg's claim held on `side` receives under a
    /// general [`Resolution`], given the original principal outlay `principal_paid`
    /// spent to acquire that quantity.
    pub fn resolve_award(
        &self,
        side: Side,
        quantity: &Q,
        principal_paid: &Q,
        resolution: &Resolution,
    ) -> Result<Option<Q>, String> {
        match resolution {
            Resolution::Pending => Ok(None),
            Resolution::Determined(unit) => self.award(side, quantity, unit).map(Some),
            Resolution::VoidRefund => {
                if principal_paid.is_negative() {
                    return Err("refunded consideration cannot be negative".into());
                }
                Ok(Some(principal_paid.clone()))
            }
        }
    }

    /// Payout of a complementary pair in the settlement asset, when the instrument has one.
    pub fn complement_scale(&self) -> Result<Option<Q>, String> {
        match &self.instrument {
            Instrument::Claim(venue, _) => match venue.terms().award_funding()? {
                AwardFunding::Complement { full } => Ok(Some(full)),
                AwardFunding::Premium { .. } => Ok(None),
            },
            Instrument::Delivery(_) | Instrument::Transfer { .. } => Ok(None),
        }
    }

    /// Translate the priced listing-side direction into the native exposure being
    /// acquired or disposed of. Selling the listing to open a complementary claim
    /// buys NO, whereas selling a delivered asset gives up the base itself.
    pub fn order_intent(&self) -> Result<OrderIntent, String> {
        match &self.instrument {
            Instrument::Claim(venue, _) => match venue.terms().award_funding()? {
                AwardFunding::Complement { .. } => Ok(match (self.side, self.closing) {
                    (Side::Buy, false) => OrderIntent::BuyLong,
                    (Side::Sell, false) => OrderIntent::BuyShort,
                    (Side::Sell, true) => OrderIntent::SellLong,
                    (Side::Buy, true) => OrderIntent::SellShort,
                }),
                AwardFunding::Premium { .. } => match (self.side, self.closing) {
                    (Side::Buy, false) => Ok(OrderIntent::BuyLong),
                    (Side::Sell, true) => Ok(OrderIntent::SellLong),
                    (Side::Sell, false) | (Side::Buy, true) => {
                        Err("paid-premium claims open on buy and close on sell".into())
                    }
                },
            },
            Instrument::Delivery(_) => Ok(OrderIntent::from_two_way_side(self.side)),
            Instrument::Transfer { .. } => Err("a treasury transfer is not a limit order".into()),
        }
    }

    /// The asset the leg's primary cash posting is in: a claim's settlement
    /// asset, an exchange's quote asset, or a transfer's asset.
    pub fn asset(&self) -> Result<Key, String> {
        match &self.instrument {
            Instrument::Claim(_, settlement) => Ok(scoped_key(settlement.asset.id())),
            Instrument::Delivery(venue) => match &**venue {
                Venue::Delivery(_, exchange) => Ok(scoped_key(exchange.quote.id())),
                Venue::Claim(_) => Err("a delivery trades under an exchange's terms".into()),
            },
            Instrument::Transfer { asset, .. } => Ok(asset.clone()),
        }
    }

    /// A spot sale delivers base from the selling account. Other entries draw on
    /// the settlement asset or quote balance.
    pub fn funding_asset(&self) -> Result<Key, String> {
        if let Instrument::Delivery(venue) = &self.instrument {
            if let (Side::Sell, Venue::Delivery(_, exchange)) = (self.side, &**venue) {
                return Ok(scoped_key(exchange.base.id()));
            }
        }
        self.asset()
    }

    /// Exact worst-case entry reservation required across pools when this leg
    /// is submitted (as negative postings at [`Due::Execution`]), computed
    /// directly by `#![no_std]` `exact::funding` across every admissible role.
    pub fn reserve(&self) -> Result<Vec<Posting>, String> {
        match &self.instrument {
            Instrument::Claim(venue, settlement) => {
                let asset = scoped_key(settlement.asset.id());
                if self.closing {
                    // Closing a held claim disposes of existing collateralized
                    // inventory; worst-case cash debit is any flat/order fee
                    // beyond zero proceeds at the limit.
                    let slice = [BookLevel {
                        price: self.limit.clone(),
                        qty: self.quantity.clone(),
                    }];
                    let mut worst = Q::zero();
                    for &role in self.roles() {
                        let net = venue.execution(self.side, role, &slice, true)?;
                        if net.compare(&worst) == Cmp::Less {
                            worst = net;
                        }
                    }
                    if worst.is_negative() {
                        return Ok(vec![Posting {
                            origin: self.origin.clone(),
                            asset,
                            amount: worst,
                            due: Due::Execution,
                        }]);
                    }
                    return Ok(Vec::new());
                }
                let terms = venue.terms();
                let schedules = terms.fee_schedules(self.mode.immediate(), self.mode.post_only)?;
                let spec = OrderSpec {
                    side: self.side,
                    quantity: self.quantity.clone(),
                    limit: self.limit.clone(),
                    least_fill: terms.least_fill.clone(),
                    // The limit must be valid in its band, while an improved fill can
                    // land in any finer band. Custody bounds the same rounding exposure.
                    price_tick: terms.finest_tick(),
                };
                let Opt::Some { value: debit } =
                    terms
                        .award_funding()?
                        .debit(&spec, &schedules, &terms.balance_grid)
                else {
                    return Err("exact funding kernel rejected claim order debit".into());
                };
                if debit.is_positive() {
                    Ok(vec![Posting {
                        origin: self.origin.clone(),
                        asset,
                        amount: debit.neg(),
                        due: Due::Execution,
                    }])
                } else {
                    Ok(Vec::new())
                }
            }
            Instrument::Delivery(venue) => {
                let Venue::Delivery(terms, exchange) = &**venue else {
                    return Err("a delivery trades under an exchange's terms".into());
                };
                let schedules = terms.fee_schedules(self.mode.immediate(), self.mode.post_only)?;
                let Opt::Some { value: res } = terms.spot_reserve(
                    self.side,
                    &self.quantity,
                    &self.limit,
                    &schedules,
                    &Opt::None,
                ) else {
                    return Err("exact funding kernel rejected delivery reserve".into());
                };
                let mut postings = Vec::new();
                if res.quote.is_positive() {
                    postings.push(Posting {
                        origin: self.origin.clone(),
                        asset: scoped_key(exchange.quote.id()),
                        amount: res.quote.neg(),
                        due: Due::Execution,
                    });
                }
                if res.base.is_positive() {
                    postings.push(Posting {
                        origin: self.origin.clone(),
                        asset: scoped_key(exchange.base.id()),
                        amount: res.base.neg(),
                        due: Due::Execution,
                    });
                }
                Ok(postings)
            }
            Instrument::Transfer { asset, fee, .. } => Ok(vec![Posting {
                origin: self.origin.clone(),
                asset: asset.clone(),
                amount: self.quantity.add(fee).neg(),
                due: Due::Execution,
            }]),
        }
    }

    /// Principal outlay (excluding fees) paid to open `slices` of a claim, used
    /// strictly when a governing void / return-of-consideration clause refunds
    /// original consideration.
    pub fn principal_outlay(&self, slices: &[BookLevel]) -> Result<Q, String> {
        let Instrument::Claim(venue, _) = &self.instrument else {
            return Ok(Q::zero());
        };
        if self.closing {
            return Ok(Q::zero());
        }
        let funding = venue.terms().award_funding()?;
        let mut total = Q::zero();
        for slice in slices {
            let unit = match &funding {
                AwardFunding::Complement { full } => {
                    let Opt::Some { value } = binary_unit_outlay(self.side, &slice.price, full)
                    else {
                        return Err("price outside native payout range".into());
                    };
                    value
                }
                AwardFunding::Premium { .. } => {
                    let Opt::Some { value } = funding.outlay(self.side, &slice.price) else {
                        return Err("price outside native payout range".into());
                    };
                    value
                }
            };
            total = total.add(&slice.qty.mul(&unit));
        }
        Ok(total)
    }

    /// The postings and the position of one course of this order under a
    /// general [`Resolution`].
    pub fn cash_resolved(
        &self,
        slices: &[BookLevel],
        role: TermRole,
        resolution: &Resolution,
    ) -> Result<Outcome, String> {
        if let Instrument::Transfer {
            to_origin,
            asset,
            fee,
            schedule,
        } = &self.instrument
        {
            if slices.is_empty() {
                return Ok(Outcome {
                    postings: Vec::new(),
                    position: Position::Unchanged,
                });
            }
            let mut moved = Q::zero();
            for s in slices {
                if !s.qty.is_positive() {
                    return Err("an execution has a positive quantity".into());
                }
                moved = moved.add(&s.qty);
            }
            if moved.compare(&self.quantity) == Cmp::Greater {
                return Err("execution exceeds the transfer".into());
            }
            return Ok(Outcome {
                postings: vec![
                    Posting {
                        origin: self.origin.clone(),
                        asset: asset.clone(),
                        amount: moved.add(fee).neg(),
                        due: Due::Execution,
                    },
                    Posting {
                        origin: to_origin.clone(),
                        asset: asset.clone(),
                        amount: moved,
                        due: Due::Settlement(schedule.clone()),
                    },
                ],
                position: Position::Unchanged,
            });
        }

        let mut filled = Q::zero();
        for slice in slices {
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
        if self.mode.post_only && role == TermRole::Taker && !filled.is_zero() {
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
                    amount: venue.execution(self.side, role, slices, self.closing)?,
                    due: Due::Execution,
                }];
                if self.closing {
                    // The venue returns the closed position's collateral (or
                    // pays disposal proceeds) with the execution, inside the
                    // amount above. No award follows on the closed portion.
                    return Ok(Outcome {
                        postings,
                        position: Position::Closed(Holding {
                            listing: self.listing.clone(),
                            side: opposite(self.side),
                            quantity: filled,
                        }),
                    });
                }
                match resolution {
                    Resolution::Pending => Ok(Outcome {
                        postings,
                        position: Position::Opened(Holding {
                            listing: self.listing.clone(),
                            side: self.side,
                            quantity: filled,
                        }),
                    }),
                    Resolution::Determined(unit) => {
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
                    Resolution::VoidRefund => {
                        let refund = self.principal_outlay(slices)?;
                        postings.push(Posting {
                            origin: self.origin.clone(),
                            asset,
                            amount: refund,
                            due: Due::Settlement(settlement.schedule.clone()),
                        });
                        Ok(Outcome {
                            postings,
                            position: Position::Unchanged,
                        })
                    }
                }
            }
            Instrument::Delivery(venue) => {
                let Venue::Delivery(terms, exchange) = &**venue else {
                    return Err("a delivery trades under an exchange's terms".into());
                };
                if !matches!(resolution, Resolution::Pending) {
                    return Err("an exchange of assets has no determination".into());
                }
                let mut base = Q::zero();
                for slice in slices {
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
                            amount: venue.execution(self.side, role, slices, false)?,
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
            Instrument::Transfer { .. } => Err("transfer handled above".into()),
        }
    }

    /// The postings `quantity` of this order would make at its limit with no
    /// fee charged and no balance rounding: principal at the limit, and the
    /// award or refund `resolution` pays. Every fee schedule charges at least
    /// zero and every debit rounds up to the balance grid (`exact::fees`,
    /// `exact::funding::fill_debit`), so each posting here is at least what
    /// any course of `quantity` posts in every role; and each is exactly
    /// linear in `quantity`, since a claim's award is `quantity · unit` plus a
    /// fixed entitlement per contract (`exact::conservation::claim_value`).
    pub fn affine_cash(&self, quantity: &Q, resolution: &Resolution) -> Result<Vec<Posting>, String> {
        if !quantity.is_positive() {
            return Ok(Vec::new());
        }
        match &self.instrument {
            Instrument::Transfer {
                to_origin,
                asset,
                schedule,
                ..
            } => Ok(vec![
                Posting {
                    origin: self.origin.clone(),
                    asset: asset.clone(),
                    amount: quantity.neg(),
                    due: Due::Execution,
                },
                Posting {
                    origin: to_origin.clone(),
                    asset: asset.clone(),
                    amount: quantity.clone(),
                    due: Due::Settlement(schedule.clone()),
                },
            ]),
            Instrument::Claim(venue, settlement) => {
                let asset = scoped_key(settlement.asset.id());
                let funding = venue.terms().award_funding()?;
                let unit = match &funding {
                    AwardFunding::Complement { full } => {
                        let Opt::Some { value: outlay } = binary_unit_outlay(self.side, &self.limit, full)
                        else {
                            return Err("price outside native payout range".into());
                        };
                        if self.closing {
                            outlay.sub(full)
                        } else {
                            outlay
                        }
                    }
                    AwardFunding::Premium { .. } => {
                        let Opt::Some { value: outlay } = funding.outlay(Side::Buy, &self.limit) else {
                            return Err("price outside native payout range".into());
                        };
                        if self.closing {
                            outlay.neg()
                        } else {
                            outlay
                        }
                    }
                };
                let mut postings = vec![Posting {
                    origin: self.origin.clone(),
                    asset: asset.clone(),
                    amount: quantity.mul(&unit).neg(),
                    due: Due::Execution,
                }];
                if self.closing {
                    return Ok(postings);
                }
                let award = match resolution {
                    Resolution::Pending => None,
                    Resolution::Determined(long_unit) => {
                        Some(settlement.pay(self.side, quantity, long_unit)?)
                    }
                    Resolution::VoidRefund => Some(quantity.mul(&unit)),
                };
                if let Some(amount) = award {
                    postings.push(Posting {
                        origin: self.origin.clone(),
                        asset,
                        amount,
                        due: Due::Settlement(settlement.schedule.clone()),
                    });
                }
                Ok(postings)
            }
            Instrument::Delivery(venue) => {
                let Venue::Delivery(terms, exchange) = &**venue else {
                    return Err("a delivery trades under an exchange's terms".into());
                };
                if !matches!(resolution, Resolution::Pending) {
                    return Err("an exchange of assets has no determination".into());
                }
                let Opt::Some { value } =
                    spot_exchange(self.side, quantity, &terms.contract_size, &self.limit)
                else {
                    return Err("invalid delivery quantity or price".into());
                };
                Ok(vec![
                    Posting {
                        origin: self.origin.clone(),
                        asset: scoped_key(exchange.quote.id()),
                        amount: value.quote,
                        due: Due::Execution,
                    },
                    Posting {
                        origin: self.origin.clone(),
                        asset: scoped_key(exchange.base.id()),
                        amount: value.base,
                        due: Due::Execution,
                    },
                ])
            }
        }
    }

    /// The postings and the position of one course of this order.
    ///
    /// What does not execute posts nothing: the venue reserved the order's
    /// principal and returns the part that did not fill, at once for an
    /// immediate order and when it is cancelled or its market closes for a
    /// resting one. So a course is priced on what executed alone.
    pub fn cash(&self, course: &Course<'_>) -> Result<Outcome, String> {
        let resolution = match course.unit {
            Some(unit) => Resolution::Determined(unit.clone()),
            None => Resolution::Pending,
        };
        self.cash_resolved(course.slices, course.role, &resolution)
    }
}

#[cfg(test)]
mod tests;
