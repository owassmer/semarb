//! Exact, equivariant feature encoding of canonical [`view::Event`]s and [`exact::schema::Param`]s.
//!
//! Every `view::Event` variant has its own `Kind` (zero wildcards). Numbers enter from exact
//! rationals, unit-valued numbers normalize by unit scale (`UnitSpec::quantity`), instants enter
//! with an explicit presence flag alongside both interval ends relative to `now` (never colliding
//! missing time with a `0.0` relative offset), sets (bids, asks, params, legs) enter as unordered
//! exact-summed members, and names enter strictly by structural identity relations (never raw
//! bytes).

use exact::instant::UtcInstant;
use exact::name::{Agreement, Quantity};
use exact::num::{Int, Mag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, FixBasis, Leg, Param, ParamValue, Side};
use exact::unit::{Denominator, Dimension, UnitSpec};
use view::{DispatchOutcome, Event, LevelOp, LevelUpdate, ReconciliationWindow, Stamp};

use crate::number::{count_of, integer, offset, positive, rational, since, NUMBER};
use crate::subject::Subject;

/// Number of distinct encoded record kinds (19 `view::Event` variants + `Owed`).
pub(crate) const KINDS: usize = 21;
/// Width of each record feature row.
pub(crate) const WIDTH: usize = 64;
/// Number of exact-sum set channels (`Bids`, `Asks`, `Params`, `Legs`).
pub(crate) const SETS: usize = 4;
/// Width of each set member row:
/// `term`: 9 kind indicators + 3 scalar + 1 has_instant_offset + 6 instant + 1 flag + 1 extra = 21.
/// `level_update`: 3 price + 3 qty + 2 op indicators = 8 (<= 21).
pub(crate) const MEMBER: usize = 21;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    ListingDeclared,
    AgreementTerms,
    BookSnapshot,
    BookUpdates,
    TradePrint,
    Determination,
    SettlementFinalized,
    Report,
    BalanceAttested,
    CashPosting,
    HistoryWindow,
    Fill,
    OrderState,
    SourceServed,
    Maintenance,
    WordStated,
    OrderSubmitted,
    OrderDispatched,
    ForecastIssued,
    Owed,
    AccountEvidence,
}

impl Kind {
    pub(crate) fn index(self) -> usize {
        match self {
            Kind::ListingDeclared => 0,
            Kind::AgreementTerms => 1,
            Kind::BookSnapshot => 2,
            Kind::BookUpdates => 3,
            Kind::TradePrint => 4,
            Kind::Determination => 5,
            Kind::SettlementFinalized => 6,
            Kind::Report => 7,
            Kind::BalanceAttested => 8,
            Kind::CashPosting => 9,
            Kind::HistoryWindow => 10,
            Kind::Fill => 11,
            Kind::OrderState => 12,
            Kind::SourceServed => 13,
            Kind::Maintenance => 14,
            Kind::WordStated => 15,
            Kind::OrderSubmitted => 16,
            Kind::OrderDispatched => 17,
            Kind::ForecastIssued => 18,
            Kind::Owed => 19,
            Kind::AccountEvidence => 20,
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

/// Encode an instant's `[start, end]` interval strictly relative to `origin_wall`.
/// Returns `(false, [0.0; 6])` when `origin_wall` is absent so missing time NEVER leaks raw Unix
/// epoch nanoseconds into relative-offset slots and NEVER collides with a true `0.0` offset
/// `(true, [0.0; 6])`.
fn instant_ends(instant: &UtcInstant, origin_wall: Option<&Mag>) -> (bool, [f32; 2 * NUMBER]) {
    let Some(wall) = origin_wall else {
        return (false, [0.0; 2 * NUMBER]);
    };
    let start = instant.ticks_ns();
    let end = start.plus(instant.precision().step_ns().as_mag());
    let s = offset(start, wall);
    let e = offset(&end, wall);
    let a = integer(&s);
    let b = integer(&e);
    (true, [a[0], a[1], a[2], b[0], b[1], b[2]])
}

fn level_row(lvl: &BookLevel) -> Vec<f32> {
    let mut v = Vec::with_capacity(2 * NUMBER);
    v.extend_from_slice(&rational(&lvl.price));
    v.extend_from_slice(&rational(&lvl.qty));
    v
}

fn level_update_row(upd: &LevelUpdate) -> Vec<f32> {
    let mut v = Vec::with_capacity(2 * NUMBER + 2);
    v.extend_from_slice(&rational(&upd.price));
    v.extend_from_slice(&rational(&upd.qty));
    match upd.op {
        LevelOp::AddDelta => v.extend_from_slice(&[1.0, 0.0]),
        LevelOp::SetLevel => v.extend_from_slice(&[0.0, 1.0]),
    }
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
        Subject::Account { .. } | Subject::Source(_) | Subject::Reported { .. } | Subject::Desk => {
            false
        }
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

/// Encode one [`Param`] into a fixed-width `MEMBER` vector using an exact `Option<&Mag>` wall
/// reference (zero `Mag::Wide` truncation, explicit `has_instant_offset` presence bit).
pub(crate) fn term(
    p: &Param,
    subject: &Subject,
    now_wall: Option<&Mag>,
) -> Result<[f32; MEMBER], EncodingOverflow> {
    let mut scalar = [0.0f32; NUMBER];
    let mut has_inst = 0.0f32;
    let mut inst = [0.0f32; 2 * NUMBER];
    let mut flag = 0.0f32;
    let mut extra = 0.0f32;
    let kind_idx: usize = match &p.value {
        ParamValue::Scalar { value } => {
            scalar = rational(value);
            0
        }
        ParamValue::Instant { value } => {
            let (present, ends) = instant_ends(value, now_wall);
            has_inst = if present { 1.0 } else { 0.0 };
            inst = ends;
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
    // 9 kind indicators + 3 scalar + 1 has_inst + 6 instant + 1 flag + 1 extra = 21 == MEMBER.
    out[kind_idx] = 1.0;
    out[9..12].copy_from_slice(&scalar);
    out[12] = has_inst;
    out[13..19].copy_from_slice(&inst);
    out[19] = flag;
    out[20] = extra;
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

    fn opt_q(&mut self, value: Option<&Q>) {
        match value {
            Some(v) => {
                self.flag(true);
                self.q(v);
            }
            None => {
                self.flag(false);
                self.zeros(NUMBER);
            }
        }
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
                let (present, ends) = instant_ends(ts, Some(wall));
                self.flag(present);
                self.extend(&ends);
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
                let row = term(p, subject, Some(&wall))?;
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
                let row = term(p, subject, Some(&wall))?;
                b.member(Set::Params, &row);
            }
            b.finish()
        }
        Event::AgreementTermsRevision { revision, .. } => {
            let mut b = Builder::new(Kind::AgreementTerms, subject, since_ns);
            b.push(count_of(revision.params.len()));
            b.opt_instant(Some(&revision.effective_at), &wall);
            b.flag(matches!(subject, Subject::Source(source) if source == &revision.source.source));
            for parameter in &revision.params {
                let row = term(parameter, subject, Some(&wall))?;
                b.member(Set::Params, &row);
            }
            b.finish()
        }
        Event::AgreementTermsHistory(history) => {
            let mut b = Builder::new(Kind::AgreementTerms, subject, since_ns);
            b.push(count_of(history.revisions.len()));
            b.opt_instant(Some(&history.observed_at), &wall);
            b.flag(history.sources.iter().any(|source|
                matches!(subject, Subject::Source(value) if value == &source.source)));
            b.finish()
        }
        Event::VenueTermDeclared(_) => {
            let b = Builder::new(Kind::AgreementTerms, subject, since_ns);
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
        Event::BookUpdates {
            updates, sequence, ..
        } => {
            let mut b = Builder::new(Kind::BookUpdates, subject, since_ns);
            b.push(count_of(updates.len()));
            b.flag(sequence.is_some());
            for upd in updates {
                let set = match upd.side {
                    Side::Buy => Set::Bids,
                    Side::Sell => Set::Asks,
                };
                b.member(set, &level_update_row(upd));
            }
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
        Event::RfqSignal {
            side, qty, price, ..
        } => {
            let mut b = Builder::new(Kind::TradePrint, subject, since_ns);
            match side {
                Some(s) => b.extend(&side_bits(*s)),
                None => b.extend(&[0.0, 0.0]),
            }
            b.opt_q(price.as_ref());
            b.opt_q(qty.as_ref());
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
        Event::SettlementFinalized { .. } => {
            let b = Builder::new(Kind::SettlementFinalized, subject, since_ns);
            b.finish()
        }
        Event::StreamTick {
            value,
            unit,
            valid_at,
            ..
        }
        | Event::OfficialRelease {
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
        Event::LifecycleSignal {
            kind, effective_at, ..
        } => {
            let mut b = Builder::new(Kind::Maintenance, subject, since_ns);
            b.flag(matches!(
                kind,
                view::LifecycleKind::Halted
                    | view::LifecycleKind::Closed
                    | view::LifecycleKind::Finalized
            ));
            b.opt_instant(effective_at.as_ref(), &wall);
            b.finish()
        }
        Event::ClockReading {
            server_utc,
            uncertainty_ns,
            ..
        } => {
            let mut b = Builder::new(Kind::Report, subject, since_ns);
            b.opt_instant(Some(server_utc), &wall);
            b.push(match uncertainty_ns {
                Some(ns) => match usize::try_from(*ns) {
                    Ok(u) => count_of(u),
                    Err(_) => count_of(usize::MAX),
                },
                None => 0.0,
            });
            b.finish()
        }
        Event::BalanceAttested {
            total_cash,
            available,
            hold,
            net_liquidation,
            ..
        } => {
            let mut b = Builder::new(Kind::BalanceAttested, subject, since_ns);
            b.opt_q(total_cash.as_ref());
            b.opt_q(available.as_ref());
            b.opt_q(hold.as_ref());
            b.opt_q(net_liquidation.as_ref());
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
        Event::AgreementTermsObservation { .. }
        | Event::AccountEvidence { .. }
        | Event::AccountStatement { .. }
        | Event::OrderInventory { .. }
        | Event::PositionEvidence { .. }
        | Event::PositionAttested { .. } => {
            // Authoritative accounting evidence stays in the exact account fold and has no
            // predictive subject (Subject::of_event returns an empty set for this variant).
            let b = Builder::new(Kind::AccountEvidence, subject, since_ns);
            b.finish()
        }
        Event::HistoryWindow {
            required_streams,
            window,
            ..
        } => {
            let mut b = Builder::new(Kind::HistoryWindow, subject, since_ns);
            b.push(count_of(required_streams.len()));
            match window {
                ReconciliationWindow::Unestablished | ReconciliationWindow::CompleteTraversal => {
                    b.extend(&[1.0, 0.0, 0.0]);
                    b.opt_q(None);
                    b.opt_instant(None, &wall);
                }
                ReconciliationWindow::CompleteFromGenesis => {
                    b.extend(&[0.0, 1.0, 0.0]);
                    b.opt_q(Some(&Q::zero()));
                    b.opt_instant(None, &wall);
                }
                ReconciliationWindow::FromWitnessedOpening {
                    opening,
                    effective_from,
                } => {
                    b.extend(&[0.0, 0.0, 1.0]);
                    b.opt_q(Some(opening));
                    b.opt_instant(effective_from.as_ref(), &wall);
                }
            }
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
            asset,
            side,
            limit,
            size,
            filled,
            terminal,
            ..
        } => {
            let mut b = Builder::new(Kind::OrderState, subject, since_ns);
            b.extend(&side_bits(*side));
            b.q(limit);
            b.valued(&size.amount, &size.unit);
            b.flag(matches!(size.unit.numerator(), Dimension::Asset { asset: sized } if sized == asset));
            match filled {
                Some(quantity) => {
                    b.flag(true);
                    b.valued(&quantity.amount, &quantity.unit);
                    b.flag(quantity.unit == size.unit);
                }
                None => { b.flag(false); b.zeros(NUMBER + 12); }
            }
            b.flag(*terminal);
            b.finish()
        }
        Event::SourceServed { .. } | Event::SourceUnavailable { .. } => {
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
        Event::OrderDispatched { outcome, .. } => {
            let mut b = Builder::new(Kind::OrderDispatched, subject, since_ns);
            match outcome {
                DispatchOutcome::PreSendRefused => b.extend(&[1.0, 0.0, 0.0, 0.0]),
                DispatchOutcome::Accepted => b.extend(&[0.0, 1.0, 0.0, 0.0]),
                DispatchOutcome::VenueRejected => b.extend(&[0.0, 0.0, 1.0, 0.0]),
                DispatchOutcome::WireUncertain => b.extend(&[0.0, 0.0, 0.0, 1.0]),
            }
            b.finish()
        }
        Event::ForecastIssued {
            cut,
            model_training_cut,
            probabilities,
            ..
        } => {
            if probabilities.len() > 9 {
                return Err(EncodingOverflow {
                    kind: Kind::ForecastIssued,
                });
            }
            let mut b = Builder::new(Kind::ForecastIssued, subject, since_ns);
            let lag = since(&Mag::from_u64(*cut), &Mag::from_u64(*model_training_cut));
            b.extend(&integer(&lag));
            b.push(count_of(probabilities.len()));
            for p in probabilities {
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
