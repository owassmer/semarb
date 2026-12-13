//! A stated lot at a stated limit spends one unit and earns another.
//! The two amounts are positive and denominated in their own assets.
//! A chain can spend a delivery only after its recovery has been proved.
//! These maps also answer the inverse question before a quote is funded.

use super::{le_q, LotRange};
use crate::amount::Rounding;
use crate::num::{PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::Side;

#[derive(Clone, PartialEq, Eq)]
pub struct Conversion {
    pub spend: PosQ,
    pub receive: PosQ,
    pub lots: LotRange,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Movement {
    pub lots: Q,
    pub paid: Q,
    pub delivered: Q,
}

impl Conversion {
    /// Invert a common all-in charge as a fraction of gross quote
    /// notional. A purchase pays more quote, a sale returns less. Each
    /// amount is still denominated in its own asset. A nonpositive
    /// delivery cannot finance another order.
    pub fn charged(&self, side: Side, rate: &Q) -> Opt<Conversion> {
        if rate.is_negative() {
            return Opt::None;
        }
        let factor = match side {
            Side::Buy => Q::one().add(rate),
            Side::Sell => Q::one().sub(rate),
        };
        let Q::Of { sign: Sign::Pos, size } = factor else {
            return Opt::None;
        };
        let (spend, receive) = match side {
            Side::Buy => (self.spend.times(&size), self.receive.clone()),
            Side::Sell => (self.spend.clone(), self.receive.times(&size)),
        };
        Opt::Some {
            value: Conversion { spend, receive, lots: self.lots.clone() },
        }
    }

    pub fn valid(&self) -> bool {
        self.lots.first.is_positive()
            && self.lots.contains(&self.lots.first)
            && self.lots.contains(&self.lots.last)
    }

    pub fn at(&self, lots: &Q) -> Opt<Movement> {
        if !self.valid() || !self.lots.contains(lots) {
            return Opt::None;
        }
        Opt::Some {
            value: Movement {
                lots: lots.clone(),
                paid: lots.mul(&self.spend.to_q()),
                delivered: lots.mul(&self.receive.to_q()),
            },
        }
    }

    /// Greatest legal quantity for this budget, inclusive of the last
    /// available lot. No value is assigned to any unspent remainder.
    pub fn through(&self, available: &Q) -> Opt<Movement> {
        let supported = available.over(Sign::Pos, &self.spend);
        let whole = Rounding::Down.apply(&PosQ::one(), &supported);
        self.at(&whole.min(&self.lots.last))
    }

    /// Strict budget. At a binding fee threshold even an arbitrarily
    /// small additional charge consumes a whole lot of capacity.
    pub fn below(&self, available: &Q) -> Opt<Movement> {
        let supported = available.over(Sign::Pos, &self.spend);
        let count = Rounding::Up.apply(&PosQ::one(), &supported).sub(&Q::one());
        self.at(&count.min(&self.lots.last))
    }

    /// Least legal quantity for a target delivery. Minimum order size
    /// is respected even when the next venue consumes a smaller amount.
    pub fn require(&self, target: &Q) -> Opt<Movement> {
        if target.is_negative() {
            return Opt::None;
        }
        let required = target.over(Sign::Pos, &self.receive);
        let whole = Rounding::Up.apply(&PosQ::one(), &required);
        self.at(&whole.max(&self.lots.first))
    }

    /// Least order delivering strictly more than the next debit.
    pub fn above(&self, target: &Q) -> Opt<Movement> {
        if target.is_negative() {
            return Opt::None;
        }
        let required = target.over(Sign::Pos, &self.receive);
        let count = Rounding::Down.apply(&PosQ::one(), &required).add(&Q::one());
        self.at(&count.max(&self.lots.first))
    }

    /// Rebind a proposed movement to its own lot, budget and the next
    /// obligation. No amount may be inferred from the following receipt.
    pub fn within(&self, free: &Q, flow: &Movement, required: &Q) -> bool {
        if !le_q(&flow.paid, free) || !le_q(required, &flow.delivered) {
            return false;
        }
        match self.at(&flow.lots) {
            Opt::None => false,
            Opt::Some { value } => &value == flow,
        }
    }
}
