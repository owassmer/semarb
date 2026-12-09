//! Exact, equivariant feature encoding of canonical [`view::Event`]s and [`exact::schema::Param`]s.
//!
//! Every `view::Event` variant has its own `Kind` (zero wildcards). Numbers enter from exact
//! rationals, unit-valued numbers normalize by unit scale (`UnitSpec::quantity`), instants enter
//! as both interval ends relative to the record stamp, sets (bids, asks, params, legs) enter as
//! unordered exact-summed members, and names enter strictly by structural identity relations
//! (never by raw bytes).

use exact::instant::UtcInstant;
use exact::name::{Agreement, Quantity};
use exact::num::{Int, Mag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, FixBasis, Leg, Param, ParamValue, Side};
use exact::unit::{Denominator, Dimension, UnitSpec};
use view::{Event, Stamp};

use crate::number::{count_of, integer, offset, positive, rational, NUMBER};
use crate::subject::Subject;

/// Number of distinct encoded record kinds (17 `view::Event` variants + `Owed`).
pub(crate) const KINDS: usize = 18;
/// Width of each record feature row.
pub(crate) const WIDTH: usize = 64;
/// Number of exact-sum set channels (`Bids`, `Asks`, `Params`, `Legs`).
pub(crate) const SETS: usize = 4;
/// Width of each set member row.
pub(crate) const MEMBER: usize = 20;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    ListingDeclared,
    AgreementTerms,
    BookSnapshot,
    BookDelta,
    TradePrint,
    Determination,
    Report,
    BalanceAttested,
    CashPosting,
    Fill,
    OrderState,
    SourceServed,
    Maintenance,
    WordStated,
    OrderSubmitted,
    OrderDispatched,
    ForecastIssued,
    Owed,
}

impl Kind {
    pub(crate) fn index(self) -> usize {
        match self {
            Kind::ListingDeclared => 0,
            Kind::AgreementTerms => 1,
            Kind::BookSnapshot => 2,
            Kind::BookDelta => 3,
            Kind::TradePrint => 4,
            Kind::Determination => 5,
            Kind::Report => 6,
            Kind::BalanceAttested => 7,
            Kind::CashPosting => 8,
            Kind::Fill => 9,
            Kind::OrderState => 10,
            Kind::SourceServed => 11,
            Kind::Maintenance => 12,
            Kind::WordStated => 13,
            Kind::OrderSubmitted => 14,
            Kind::OrderDispatched => 15,
            Kind::ForecastIssued => 16,
            Kind::Owed => 17,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Set {
    Bids,
    Asks,
    Params,
    Legs,
}

impl Set {
    pub(crate) fn index(self) -> usize {
        match self {
            Set::Bids => 0,
            Set::Asks => 1,
            Set::Params => 2,
            Set::Legs => 3,
        }
    }
}

pub(crate) struct Member {
    pub(crate) set: Set,
    pub(crate) at: [f32; MEMBER],
}

pub(crate) struct Encoded {
    pub(crate) kind: Kind,
    pub(crate) row: [f32; WIDTH],
    pub(crate) members: Vec<Member>,
}

pub(crate) struct EncodingOverflow {
    pub(crate) kind: Kind,
}

fn subject_role(subject: &Subject) -> [f32; 5] {
    match subject {
        Subject::Agreement(_) => [1.0, 0.0, 0.0, 0.0, 0.0],
        Subject::Account { .. } => [0.0, 1.0, 0.0, 0.0, 0.0],
        Subject::Source(_) => [0.0, 0.0, 1.0, 0.0, 0.0],
        Subject::Reported { .. } => [0.0, 0.0, 0.0, 1.0, 0.0],
        Subject::Desk => [0.0, 0.0, 0.0, 0.0, 1.0],
    }
}

fn side_bits(side: Side) -> [f32; 2] {
    match side {
        Side::Buy => [1.0, 0.0],
        Side::Sell => [0.0, 1.0],
    }
}

fn basis_bits(basis: Option<FixBasis>) -> [f32; 4] {
    match basis {
        None => [1.0, 0.0, 0.0, 0.0],
        Some(FixBasis::Nominal) => [0.0, 1.0, 0.0, 0.0],
        Some(FixBasis::Fallback) => [0.0, 0.0, 1.0, 0.0],
        Some(FixBasis::Review) => [0.0, 0.0, 0.0, 1.0],
    }
}

fn dimension_bits(d: &Dimension) -> [f32; 5] {
    match d {
        Dimension::Asset { .. } => [1.0, 0.0, 0.0, 0.0, 0.0],
        Dimension::Nanoseconds => [0.0, 1.0, 0.0, 0.0, 0.0],
        Dimension::Ratio => [0.0, 0.0, 1.0, 0.0, 0.0],
        Dimension::Probability => [0.0, 0.0, 0.0, 1.0, 0.0],
        Dimension::Count => [0.0, 0.0, 0.0, 0.0, 1.0],
    }
}

fn instant_ends(instant: &UtcInstant, origin_wall: Option<&Mag>) -> [f32; 2 * NUMBER] {
    let start = instant.ticks_ns();
    let end = start.plus(instant.precision().step_ns().as_mag());
    let (s, e) = match origin_wall {
        Some(wall) => (offset(start, wall), offset(&end, wall)),
        None => (start.clone(), end),
    };
    let a = integer(&s);
    let b = integer(&e);
    [a[0], a[1], a[2], b[0], b[1], b[2]]
}

fn level_row(lvl: &BookLevel) -> Vec<f32> {
    let mut v = Vec::with_capacity(2 * NUMBER);
    v.extend_from_slice(&rational(&lvl.price));
    v.extend_from_slice(&rational(&lvl.qty));
    v
}

fn leg_row(leg: &Leg) -> Vec<f32> {
    let mut v = Vec::with_capacity(3);
    let sign_bits = match leg.sign {
        Sign::Pos => [1.0, 0.0],
        Sign::Neg => [0.0, 1.0],
    };
    v.extend_from_slice(&sign_bits);
    v.push(positive(&leg.ratio));
    v
}

fn param_is_subject_agreement(subject: &Subject, agreement: &Agreement) -> bool {
    match subject {
        Subject::Agreement(own) => own == agreement,
        Subject::Account { .. }
        | Subject::Source(_)
        | Subject::Reported { .. }
        | Subject::Desk => false,
    }
}

fn param_is_subject_quantity(subject: &Subject, quantity: &Quantity) -> bool {
    match subject {
        Subject::Reported { quantity: own, .. } => own == quantity,
        Subject::Agreement(_) | Subject::Account { .. } | Subject::Source(_) | Subject::Desk => {
            false
        }
    }
}

/// Encode one [`Param`] into a fixed-width `MEMBER` vector (used both by event encoding and by
/// `read.rs` when fusing listing terms at query time).
pub(crate) fn term(
    p: &Param,
    subject: &Subject,
    now: Option<Stamp>,
) -> Result<[f32; MEMBER], EncodingOverflow> {
    let wall = now.map(|s| Mag::from_u64(s.wall_ns));
    let mut scalar = [0.0f32; NUMBER];
    let mut inst = [0.0f32; 2 * NUMBER];
    let mut flag = 0.0f32;
    let mut extra = 0.0f32;
    let kind_idx: usize = match &p.value {
        ParamValue::Scalar { value } => {
            scalar = rational(value);
            0
        }
        ParamValue::Instant { value } => {
            inst = instant_ends(value, wall.as_ref());
            1
        }
        ParamValue::Asset { .. } => 2,
        ParamValue::Quantity { quantity } => {
            extra = if param_is_subject_quantity(subject, quantity) {
                1.0
            } else {
                0.0
            };
            3
        }
        ParamValue::Flag { value } => {
            flag = if *value { 1.0 } else { 0.0 };
            4
        }
        ParamValue::Source { .. } => 5,
        ParamValue::Inline { text, .. } => {
            extra = count_of(text.bytes().len());
            6
        }
        ParamValue::Legs { items } => {
            extra = count_of(items.len());
            7
        }
        ParamValue::Agreement { agreement } => {
            extra = if param_is_subject_agreement(subject, agreement) {
                1.0
            } else {
                0.0
            };
            8
        }
    };
    let mut out = [0.0f32; MEMBER];
    // 9 kind indicators + 3 scalar + 6 instant + 1 flag + 1 extra = 20 == MEMBER.
    out[kind_idx] = 1.0;
    out[9..12].copy_from_slice(&scalar);
    out[12..18].copy_from_slice(&inst);
    out[18] = flag;
    out[19] = extra;
    Ok(out)
}

struct Builder {
    kind: Kind,
    row: [f32; WIDTH],
    at: usize,
    overflowed: bool,
    members: Vec<Member>,
}

impl Builder {
    fn new(kind: Kind, subject: &Subject, since_ns: Option<&Int>) -> Builder {
        let mut b = Builder {
            kind,
            row: [0.0; WIDTH],
            at: 0,
            overflowed: false,
            members: Vec::new(),
        };
        b.extend(&subject_role(subject));
        match since_ns {
            Some(dt) => {
                b.flag(true);
                b.extend(&integer(dt));
            }
            None => {
                b.flag(false);
                b.zeros(NUMBER);
            }
        }
        b
    }

    fn push(&mut self, value: f32) {
        if self.at < WIDTH {
            self.row[self.at] = value;
            self.at += 1;
        } else {
            self.overflowed = true;
        }
    }

    fn extend(&mut self, values: &[f32]) {
        for &v in values {
            self.push(v);
        }
    }

    fn flag(&mut self, value: bool) {
        self.push(if value { 1.0 } else { 0.0 });
    }

    fn zeros(&mut self, n: usize) {
        for _ in 0..n {
            self.push(0.0);
        }
    }

    fn q(&mut self, value: &Q) {
        self.extend(&rational(value));
    }

    fn unit(&mut self, u: &UnitSpec) {
        self.extend(&dimension_bits(u.numerator()));
        match u.denominator() {
            Denominator::One => {
                self.flag(true);
                self.zeros(5);
            }
            Denominator::Of { dimension } => {
                self.flag(false);
                self.extend(&dimension_bits(dimension));
            }
        }
    }

    fn valued(&mut self, value: &Q, u: &UnitSpec) {
        self.q(&u.quantity(value));
        self.unit(u);
    }

    fn opt_instant(&mut self, instant: Option<&UtcInstant>, wall: &Mag) {
        match instant {
            Some(ts) => {
                self.flag(true);
                self.extend(&instant_ends(ts, Some(wall)));
            }
            None => {
                self.flag(false);
                self.zeros(2 * NUMBER);
            }
        }
    }

    fn member(&mut self, set: Set, values: &[f32]) {
        if values.len() > MEMBER {
            self.overflowed = true;
            return;
        }
        let mut at = [0.0f32; MEMBER];
        at[..values.len()].copy_from_slice(values);
        self.members.push(Member { set, at });
    }

    fn finish(self) -> Result<Encoded, EncodingOverflow> {
        if self.overflowed {
            Err(EncodingOverflow { kind: self.kind })
        } else {
            Ok(Encoded {
                kind: self.kind,
                row: self.row,
                members: self.members,
            })
        }
    }
}

/// Encode one canonical `view::Event` for `subject` at host `stamp`.
pub(crate) fn event(
    ev: &Event,
    subject: &Subject,
    stamp: Stamp,
    since_ns: Option<&Int>,
) -> Result<Encoded, EncodingOverflow> {
    let wall = Mag::from_u64(stamp.wall_ns);
    match ev {
        Event::ListingDeclared { params, legs, .. } => {
            let mut b = Builder::new(Kind::ListingDeclared, subject, since_ns);
            b.push(count_of(params.len()));
            b.push(count_of(legs.len()));
            for p in params {
                let row = term(p, subject, Some(stamp))?;
                b.member(Set::Params, &row);
            }
            for leg in legs {
                b.member(Set::Legs, &leg_row(leg));
            }
            b.finish()
        }
        Event::AgreementTerms { params, .. } => {
            let mut b = Builder::new(Kind::AgreementTerms, subject, since_ns);
            b.push(count_of(params.len()));
            for p in params {
                let row = term(p, subject, Some(stamp))?;
                b.member(Set::Params, &row);
            }
            b.finish()
        }
        Event::BookSnapshot {
            extent,
            bids,
            asks,
            sequence,
            ..
        } => {
            let mut b = Builder::new(Kind::BookSnapshot, subject, since_ns);
            match extent {
                BookExtent::Full => {
                    b.flag(true);
                    b.flag(false);
                }
                BookExtent::Top => {
                    b.flag(false);
                    b.flag(true);
                }
            }
            b.push(count_of(bids.len()));
            b.push(count_of(asks.len()));
            b.flag(sequence.is_some());
            for lvl in bids {
                b.member(Set::Bids, &level_row(lvl));
            }
            for lvl in asks {
                b.member(Set::Asks, &level_row(lvl));
            }
            b.finish()
        }
        Event::BookDelta {
            side,
            price,
            delta_qty,
            sequence,
            ..
        } => {
            let mut b = Builder::new(Kind::BookDelta, subject, since_ns);
            b.extend(&side_bits(*side));
            b.q(price);
            b.q(delta_qty);
            b.flag(sequence.is_some());
            b.finish()
        }
        Event::TradePrint {
            side, price, qty, ..
        } => {
            let mut b = Builder::new(Kind::TradePrint, subject, since_ns);
            match side {
                Some(s) => {
                    b.flag(true);
                    b.extend(&side_bits(*s));
                }
                None => {
                    b.flag(false);
                    b.zeros(2);
                }
            }
            b.q(price);
            b.q(qty);
            b.finish()
        }
        Event::Determination {
            value,
            unit,
            basis,
            preliminary,
            ..
        } => {
            let mut b = Builder::new(Kind::Determination, subject, since_ns);
            b.valued(value, unit);
            b.extend(&basis_bits(*basis));
            b.flag(*preliminary);
            b.finish()
        }
        Event::Report {
            value,
            unit,
            valid_at,
            ..
        } => {
            let mut b = Builder::new(Kind::Report, subject, since_ns);
            b.valued(value, unit);
            b.opt_instant(valid_at.as_ref(), &wall);
            b.finish()
        }
        Event::BalanceAttested {
            balance,
            available,
            hold,
            ..
        } => {
            let mut b = Builder::new(Kind::BalanceAttested, subject, since_ns);
            b.q(balance);
            b.q(available);
            b.q(hold);
            b.finish()
        }
        Event::CashPosting {
            amount,
            effective_at,
            ..
        } => {
            let mut b = Builder::new(Kind::CashPosting, subject, since_ns);
            b.q(amount);
            b.opt_instant(effective_at.as_ref(), &wall);
            b.finish()
        }
        Event::Fill {
            side,
            price,
            qty,
            fee,
            ..
        } => {
            let mut b = Builder::new(Kind::Fill, subject, since_ns);
            b.extend(&side_bits(*side));
            b.q(price);
            b.q(qty);
            b.q(fee);
            b.finish()
        }
        Event::OrderState {
            side,
            limit,
            qty,
            filled,
            terminal,
            ..
        } => {
            let mut b = Builder::new(Kind::OrderState, subject, since_ns);
            b.extend(&side_bits(*side));
            b.q(limit);
            b.q(qty);
            b.q(filled);
            b.flag(*terminal);
            b.finish()
        }
        Event::SourceServed { .. } => {
            let b = Builder::new(Kind::SourceServed, subject, since_ns);
            b.finish()
        }
        Event::Maintenance { active, .. } => {
            let mut b = Builder::new(Kind::Maintenance, subject, since_ns);
            b.flag(*active);
            b.finish()
        }
        Event::WordStated {
            bound_loss, acting, ..
        } => {
            let mut b = Builder::new(Kind::WordStated, subject, since_ns);
            b.q(bound_loss);
            b.push(count_of(acting.len()));
            b.finish()
        }
        Event::OrderSubmitted {
            worst_debit,
            worst_loss,
            ..
        } => {
            let mut b = Builder::new(Kind::OrderSubmitted, subject, since_ns);
            b.q(worst_debit);
            b.q(worst_loss);
            b.finish()
        }
        Event::OrderDispatched { sent, .. } => {
            let mut b = Builder::new(Kind::OrderDispatched, subject, since_ns);
            b.flag(*sent);
            b.finish()
        }
        Event::ForecastIssued { probabilities, .. } => {
            let mut b = Builder::new(Kind::ForecastIssued, subject, since_ns);
            b.push(count_of(probabilities.len()));
            for p in probabilities.iter().take(9) {
                b.q(p);
            }
            b.finish()
        }
    }
}

/// Encode an unparseable/owed frame event widening uncertainty on `subject`.
pub(crate) fn owed(subject: &Subject) -> Result<Encoded, EncodingOverflow> {
    let b = Builder::new(Kind::Owed, subject, None);
    b.finish()
}
