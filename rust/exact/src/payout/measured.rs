//! Single-threshold affine amounts in a shared reported quantity.
//! Equality, both limits and both infinite tails are separate witnesses.
//! The native strike and the official measurement can use different units.

use crate::certificate::{CertAffinePiece, CertPayoffBasis, UnderlyingDomain};
use crate::num::{Cmp, PosQ, Sign, Q};
use crate::opt::Opt;
use alloc::vec::Vec;

#[derive(Clone, PartialEq, Eq)]
pub struct Shape {
    pub below_slope: Q,
    pub below: Q,
    pub at_knot: Q,
    pub above: Q,
    pub above_slope: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Measured {
    pub left_slope: Q,
    pub left_limit: Q,
    pub piece: CertAffinePiece,
}

impl Shape {
    /// The published number times `scale` is in the strike's units.
    /// One contract pays `multiplier` currency units per quoted point.
    pub fn bind(&self, strike: &Q, scale: &PosQ, multiplier: &PosQ) -> Measured {
        let cash = multiplier.to_q();
        let rate = scale.to_q().mul(&cash);
        Measured {
            left_slope: self.below_slope.mul(&rate),
            left_limit: self.below.mul(&cash),
            piece: CertAffinePiece {
                start_knot: strike.over(Sign::Pos, scale),
                at_knot: self.at_knot.mul(&cash),
                right_limit: self.above.mul(&cash),
                slope: self.above_slope.mul(&rate),
            },
        }
    }
}

impl Measured {
    pub fn amount(&self, reported: &Q) -> Q {
        let offset = reported.sub(&self.piece.start_knot);
        match offset.compare(&Q::zero()) {
            Cmp::Less => self.left_limit.add(&self.left_slope.mul(&offset)),
            Cmp::Equal => self.piece.at_knot.clone(),
            Cmp::Greater => self.piece.right_limit.add(&self.piece.slope.mul(&offset)),
        }
    }

    pub fn scale(&self, contracts: &Q) -> Measured {
        Measured {
            left_slope: self.left_slope.mul(contracts),
            left_limit: self.left_limit.mul(contracts),
            piece: CertAffinePiece {
                start_knot: self.piece.start_knot.clone(),
                at_knot: self.piece.at_knot.mul(contracts),
                right_limit: self.piece.right_limit.mul(contracts),
                slope: self.piece.slope.mul(contracts),
            },
        }
    }
}

// A knot is an isolated equality event. Its outgoing slope is taken on
// the open interval to the right. Intermediate knots from another leg
// split that interval without introducing a jump.
fn piece_at(leg: &Measured, knot: &Q) -> (Q, Q, Q) {
    match knot.compare(&leg.piece.start_knot) {
        Cmp::Equal => (
            leg.piece.at_knot.clone(),
            leg.piece.right_limit.clone(),
            leg.piece.slope.clone(),
        ),
        Cmp::Less => {
            let value = leg.amount(knot);
            (value.clone(), value, leg.left_slope.clone())
        }
        Cmp::Greater => {
            let value = leg.amount(knot);
            (value.clone(), value, leg.piece.slope.clone())
        }
    }
}

fn total_piece(legs: &[Measured], knot: &Q) -> CertAffinePiece {
    let mut point = Q::zero();
    let mut limit = Q::zero();
    let mut slope = Q::zero();
    let mut i = 0;
    while i < legs.len() {
        let (at, right, rate) = piece_at(&legs[i], knot);
        point = point.add(&at);
        limit = limit.add(&right);
        slope = slope.add(&rate);
        i += 1;
    }
    CertAffinePiece {
        start_knot: knot.clone(),
        at_knot: point,
        right_limit: limit,
        slope,
    }
}

fn incoming(legs: &[Measured], knot: &Q) -> (Q, Q) {
    let mut slope = Q::zero();
    let mut limit = Q::zero();
    let mut i = 0;
    while i < legs.len() {
        let leg = &legs[i];
        let dx = knot.sub(&leg.piece.start_knot);
        slope = slope.add(&leg.left_slope);
        limit = limit.add(&leg.left_limit.add(&leg.left_slope.mul(&dx)));
        i += 1;
    }
    (slope, limit)
}

fn in_domain(domain: UnderlyingDomain, x: &Q) -> bool {
    match domain {
        UnderlyingDomain::FullLine => true,
        UnderlyingDomain::NonNegative => !x.is_negative(),
    }
}

fn boundaries(domain: UnderlyingDomain, legs: &[Measured]) -> Vec<Q> {
    let mut keys = Vec::new();
    if matches!(domain, UnderlyingDomain::NonNegative) {
        keys.push(Q::zero());
    }
    let mut i = 0;
    while i < legs.len() {
        let k = &legs[i].piece.start_knot;
        if in_domain(domain, k) {
            keys.push(k.clone());
        }
        i += 1;
    }
    keys
}

/// Compile signed positions sharing one fixing to the same piecewise
/// certificate checked for individual and multi-basis solvency. Empty
/// input leaves an empty certificate, rejected by the checker.
pub fn joint_basis(domain: UnderlyingDomain, legs: &[Measured]) -> CertPayoffBasis {
    let keys = super::ascending(&boundaries(domain, legs));
    let mut pieces = Vec::new();
    let mut slope = Opt::None;
    let mut limit = Opt::None;
    if !legs.is_empty() {
        let mut i = 0;
        while i < keys.len() {
            pieces.push(total_piece(legs, &keys[i]));
            i += 1;
        }
        if matches!(domain, UnderlyingDomain::FullLine) && !keys.is_empty() {
            let (rate, value) = incoming(legs, &keys[0]);
            slope = Opt::Some { value: rate };
            limit = Opt::Some { value };
        }
    }
    CertPayoffBasis::Piecewise {
        domain,
        left_tail_slope: slope,
        left_limit_at_first_knot: limit,
        pieces,
    }
}

fn add_root(keys: &mut Vec<Q>, k: &Q, limit: &Q, slope: &Q, paid: &Q) {
    if let Q::Of { sign, size } = slope {
        keys.push(k.add(&paid.sub(limit).over(*sign, size)));
    }
}

fn realizes(legs: &[Measured], paid: &[Q], x: &Q) -> bool {
    let mut i = 0;
    while i < legs.len() {
        if !matches!(legs[i].amount(x).compare(&paid[i]), Cmp::Equal) {
            return false;
        }
        i += 1;
    }
    true
}

/// A rational observation between consecutive intervention or payout
/// thresholds. The threshold itself is a separate cell.
pub struct Report {
    pub point: Q,
    interval: super::Interval,
}

pub struct Mark {
    pub column: usize,
    pub amount: Q,
}

fn keep_cell(out: &mut Vec<Report>, domain: UnderlyingDomain, cell: &super::Cut) {
    if in_domain(domain, &cell.point) {
        out.push(Report {
            point: cell.point.clone(),
            interval: cell.interval.clone(),
        });
    }
}

/// Construct the common refinement of every knot and every crossing of
/// a committed cash mark. The marks for each leg are in cash per contract.
pub fn partition(domain: UnderlyingDomain, legs: &[Measured], marks: &[Mark]) -> Opt<Vec<Report>> {
    if legs.is_empty() {
        return Opt::None;
    }
    let mut keys = boundaries(domain, legs);
    let mut i = 0;
    while i < marks.len() {
        let mark = &marks[i];
        if mark.column >= legs.len() {
            return Opt::None;
        }
        let leg = &legs[mark.column];
        let k = &leg.piece.start_knot;
        add_root(&mut keys, k, &leg.left_limit, &leg.left_slope, &mark.amount);
        add_root(
            &mut keys,
            k,
            &leg.piece.right_limit,
            &leg.piece.slope,
            &mark.amount,
        );
        i += 1;
    }
    let cells = super::cuts(&keys);
    let mut result = Vec::new();
    let mut j = 0;
    while j < cells.len() {
        keep_cell(&mut result, domain, &cells[j]);
        j += 1;
    }
    Opt::Some { value: result }
}

/// A point award, or the open payoff interval of a nonconstant cell.
/// `sample` names a score. The two limits govern robust cash amounts.
pub struct AwardCell {
    pub sample: Q,
    pub low: Opt<Q>,
    pub high: Opt<Q>,
}

fn at_end(end: &super::End, point: &Q, amount: &Q, slope: &Q) -> Opt<Q> {
    match end {
        super::End::Unbounded => Opt::None,
        super::End::Open { value } | super::End::Closed { value } => {
            let dx = value.sub(point);
            Opt::Some {
                value: amount.add(&slope.mul(&dx)),
            }
        }
    }
}

impl Report {
    pub fn award(&self, leg: &Measured) -> AwardCell {
        let sample = leg.amount(&self.point);
        let slope = match self.point.compare(&leg.piece.start_knot) {
            Cmp::Less => leg.left_slope.clone(),
            Cmp::Equal => Q::zero(),
            Cmp::Greater => leg.piece.slope.clone(),
        };
        if slope.is_zero() {
            return AwardCell {
                low: Opt::Some {
                    value: sample.clone(),
                },
                high: Opt::Some {
                    value: sample.clone(),
                },
                sample,
            };
        }
        let left = at_end(&self.interval.low, &self.point, &sample, &slope);
        let right = at_end(&self.interval.high, &self.point, &sample, &slope);
        if slope.is_negative() {
            AwardCell {
                sample,
                low: right,
                high: left,
            }
        } else {
            AwardCell {
                sample,
                low: left,
                high: right,
            }
        }
    }
}

/// Intersect inverse images on one reported quantity. Between the knots
/// and the affine roots each test is constant. Include each cut itself,
/// both tails and an interior rational in every open cell.
pub fn preimage(domain: UnderlyingDomain, legs: &[Measured], paid: &[Q]) -> Opt<Q> {
    if legs.is_empty() || legs.len() != paid.len() {
        return Opt::None;
    }
    let mut marks = Vec::new();
    let mut i = 0;
    while i < paid.len() {
        marks.push(Mark {
            column: i,
            amount: paid[i].clone(),
        });
        i += 1;
    }
    let Opt::Some { value: cells } = partition(domain, legs, &marks) else {
        return Opt::None;
    };
    let mut j = 0;
    while j < cells.len() {
        let x = &cells[j].point;
        if realizes(legs, paid, x) {
            return Opt::Some { value: x.clone() };
        }
        j += 1;
    }
    Opt::None
}
