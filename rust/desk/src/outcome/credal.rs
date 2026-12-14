//! The credal set `K`: every law of a decision's joint worlds and fills that the evidence allows.
//! A law restricts the joint law; none removes a world from `Γ`, and solvency is held at every
//! joint world whatever mass a law leaves it.
//!
//! Fill and payment are one event, never two marginals. Whether an order fills and whether its
//! claim then pays its side depend on each other (being filled because the order was stale is
//! adverse selection), and both depend on the state at the cut: the book and its queue, time to
//! close, the upstream series the claim reads, the route's latency. So the evidence is a
//! conditional joint read: for an act the desk may send, the state model's chance of every joint
//! cell of its orders' fills and their claims' payments given the whole state at the cut, with
//! the radius its calibration gives it (the committed e-process over its past reads, scored on
//! the fold's joint labels). A read within total-variation radius `r` of the truth puts every
//! event's chance within `r` of the read's, so each cell is a law with that interval. Several
//! orders of one act are one read, so their joint fills (who else races for the same mispricing)
//! are in it too.
//!
//! The fold's counted joint table (`markout::table`) is the label stream these reads are trained
//! on and scored against, and the baseline they must beat. It is not itself a law: a cell keyed
//! by an order's price alone conditions on almost nothing the fill and payment depend on.

use super::{Leg, Resolution};
use exact::{
    num::{PosMag, Sign, Q},
    schema::Side,
};
use intake::order_wire::format_ratio;
use view::Key;

/// The desk's total risk: the chance it accepts that some evidence bound it trades on fails,
/// across every bound and all time. Every calibration that states a read's radius states it at
/// a share of this.
pub fn total_risk() -> Q {
    // classified(owner_directive): Owen 2026-12-14 04:2xZ chose a 1% total evidence risk
    Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(100).expect("positive"))
}

/// A claim at a resolution.
pub type At = (String, Key, Resolution);

/// What identifies an order a read speaks to: where it is sent, on which listing, its side, how
/// it executes, its limit, and the quantity it was read at. An order of the same identity at a
/// smaller quantity fills whole at least as often.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderRef {
    pub origin: String,
    pub listing: Key,
    pub buy: bool,
    pub immediate: bool,
    pub post_only: bool,
    pub limit: String,
    pub quantity: Q,
}

impl OrderRef {
    pub fn of(leg: &Leg) -> Self {
        Self {
            origin: leg.origin.clone(),
            listing: leg.listing.clone(),
            buy: leg.side == Side::Buy,
            immediate: leg.mode.immediate(),
            post_only: leg.mode.post_only,
            limit: format_ratio(&leg.limit),
            quantity: leg.quantity.clone(),
        }
    }

    /// Whether `leg` is this order at no more than the quantity read.
    pub fn covers(&self, leg: &Leg) -> bool {
        leg.origin == self.origin
            && leg.listing == self.listing
            && (leg.side == Side::Buy) == self.buy
            && leg.mode.immediate() == self.immediate
            && leg.mode.post_only == self.post_only
            && format_ratio(&leg.limit) == self.limit
            && leg.quantity.compare(&self.quantity) != exact::num::Cmp::Greater
    }
}

/// One order's part of an event: whether it fills whole, whether its own claim pays its side,
/// or both; `None` leaves that part free.
#[derive(Clone, PartialEq, Eq)]
pub struct Part {
    pub order: OrderRef,
    pub filled: Option<bool>,
    pub paid: Option<bool>,
}

/// One law of the credal set.
#[derive(Clone)]
pub enum Law {
    /// `lower <= P(every named claim at its resolution) <= upper`.
    World { at: Vec<At>, lower: Q, upper: Q },
    /// `lower <= P(every part holds) <= upper`, for the orders the parts name sent together.
    Event { parts: Vec<Part>, lower: Q, upper: Q },
}

/// A conditional joint read at a cut: for the orders of one act, the chance of each joint cell
/// of their fills and payments, given the state at `cut`, within total-variation `radius`.
#[derive(Clone)]
pub struct JointRead {
    pub cut: u64,
    pub orders: Vec<OrderRef>,
    /// Each cell: per order, whether it filled whole and whether its claim paid its side; and
    /// the read's chance of it. The cells are every combination, each once.
    pub cells: Vec<(Vec<(bool, bool)>, Q)>,
    pub radius: Q,
}

/// The credal set: every law the evidence states.
#[derive(Clone, Default)]
pub struct CredalSet {
    pub laws: Vec<Law>,
}

impl CredalSet {
    /// No evidence: every law over the joint worlds and fills.
    pub fn vacuous() -> Self {
        Self::default()
    }

    /// The laws the conditional joint reads issued at or before `cut` state: every cell's chance
    /// within its read's radius. A read issued after the cut is not evidence at the cut.
    pub fn from_reads(reads: &[JointRead], cut: u64) -> Result<Self, String> {
        let mut laws = Vec::new();
        for read in reads {
            if read.cut > cut {
                return Err("a read issued after the decision's cut".into());
            }
            let n = read.orders.len();
            let expected = 1usize
                .checked_shl(u32::try_from(2 * n).map_err(|_| "read too wide")?)
                .ok_or("read too wide")?;
            if n == 0 || read.cells.len() != expected || read.radius.is_negative() {
                return Err("a read states every joint cell of its orders once".into());
            }
            let mut total = Q::zero();
            for (cell, mass) in &read.cells {
                if cell.len() != n || mass.is_negative() {
                    return Err("a read's cell names every order".into());
                }
                total = total.add(mass);
            }
            if total != Q::one() {
                return Err("a read's cells are a law".into());
            }
            for (cell, mass) in &read.cells {
                let lower = mass.sub(&read.radius).max(&Q::zero());
                let upper = mass.add(&read.radius).min(&Q::one());
                if !lower.is_positive() && upper == Q::one() {
                    continue;
                }
                laws.push(Law::Event {
                    parts: read
                        .orders
                        .iter()
                        .zip(cell)
                        .map(|(order, &(filled, paid))| Part {
                            order: order.clone(),
                            filled: Some(filled),
                            paid: Some(paid),
                        })
                        .collect(),
                    lower,
                    upper,
                });
            }
        }
        Ok(Self { laws })
    }

    /// The same set with the laws `other` states added.
    pub fn with(mut self, other: CredalSet) -> Self {
        self.laws.extend(other.laws);
        self
    }
}
