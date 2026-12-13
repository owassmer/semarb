//! Exact, equivariant feature encoding of canonical [`view::Event`]s and [`exact::schema::Param`]s.
//!
//! Encode only public observations and desk interventions. Numbers enter from exact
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
use view::{Event, LevelOp, LevelUpdate, Stamp};

use crate::number::{count_of, integer, offset, positive, rational, NUMBER};
use crate::subject::Subject;

/// Number of encoded kinds; custody never occupies a trainable row.
pub(crate) const KINDS: usize = Kind::Clock.index() + 1;
/// Width of each record feature row.
pub(crate) const WIDTH: usize = 64;
/// Public set channels, including position-bearing content blocks.
pub(crate) const SETS: usize = 5;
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
    Fill,
    OrderState,
    SourceServed,
    Maintenance,
    Unavailable,
    Release,
    Lifecycle,
    Request,
    Clock,
}

impl Kind {
    pub(crate) const fn index(self) -> usize {
        match self {
            Self::ListingDeclared => 0,
            Self::AgreementTerms => 1,
            Self::BookSnapshot => 2,
            Self::BookUpdates => 3,
            Self::TradePrint => 4,
            Self::Determination => 5,
            Self::SettlementFinalized => 6,
            Self::Report => 7,
            Self::Fill => 8,
            Self::OrderState => 9,
            Self::SourceServed => 10,
            Self::Maintenance => 11,
            Self::Unavailable => 12,
            Self::Release => 13,
            Self::Lifecycle => 14,
            Self::Request => 15,
            Self::Clock => 16,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Set {
    Bids,
    Asks,
    Params,
    Legs,
    Content,
}

impl Set {
    pub(crate) fn index(self) -> usize {
        match self {
            Set::Bids => 0,
            Set::Asks => 1,
            Set::Params => 2,
            Set::Legs => 3,
            Set::Content => 4,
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
        Subject::Intervention(_) => [0.0, 1.0, 0.0, 0.0, 0.0],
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
        Subject::Intervention(_)
        | Subject::Source(_)
        | Subject::Reported { .. }
        | Subject::Desk => false,
    }
}

fn param_is_subject_quantity(subject: &Subject, quantity: &Quantity) -> bool {
    match subject {
        Subject::Reported { quantity: own, .. } => own == quantity,
        Subject::Agreement(_) | Subject::Intervention(_) | Subject::Source(_) | Subject::Desk => {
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

    fn intent(&mut self, intent: view::OrderIntent) {
        use view::OrderIntent::{BuyLong, BuyShort, SellLong, SellShort};
        for direction in [BuyLong, SellLong, BuyShort, SellShort] {
            self.flag(intent == direction);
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

    /// Every byte participates, including repeated blocks and trailing NULs. Absolute
    /// block coordinates preserve word order without relying on catalog identifiers.
    fn content(&mut self, bytes: &[u8]) {
        self.content_field(bytes, 0.0);
    }

    fn content_field(&mut self, bytes: &[u8], field: f32) {
        for (i, chunk) in bytes.chunks(8).enumerate() {
            let mut at = [0.0; MEMBER];
            for (slot, b) in at.iter_mut().zip(i.to_le_bytes()) {
                *slot = f32::from(b) / 255.0;
            }
            for (slot, &b) in at[8..16].iter_mut().zip(chunk) {
                *slot = (f32::from(b) - 127.5) / 127.5;
            }
            at[16] = count_of(chunk.len());
            at[17] = count_of(bytes.len());
            at[18] = field;
            self.members.push(Member {
                set: Set::Content,
                at,
            });
        }
    }

    fn parameter(
        &mut self,
        p: &Param,
        subject: &Subject,
        wall: Option<&Mag>,
        bytes: bool,
    ) -> Result<(), EncodingOverflow> {
        self.member(Set::Params, &term(p, subject, wall)?);
        match &p.value {
            ParamValue::Inline { text, .. } => {
                if bytes {
                    self.content(text.bytes());
                }
            }
            ParamValue::Legs { items } => {
                for leg in items {
                    self.member(Set::Legs, &leg_row(leg));
                }
            }
            ParamValue::Agreement { .. }
            | ParamValue::Scalar { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Quantity { .. }
            | ParamValue::Source { .. }
            | ParamValue::Asset { .. } => {}
        }
        Ok(())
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

/// Historical catalogs provide declarations without a prospective receipt
/// clock. In that case all instant coordinates have their missing-time bit.
pub(crate) fn declaration(
    params: &[Param],
    legs: &[Leg],
    subject: &Subject,
    since_ns: Option<&Int>,
    wall: Option<&Mag>,
) -> Result<Encoded, EncodingOverflow> {
    declaration_fields(params, legs, subject, since_ns, wall, true)
}

pub(crate) fn numeric_declaration(
    params: &[Param],
    legs: &[Leg],
    subject: &Subject,
    since_ns: Option<&Int>,
    wall: Option<&Mag>,
) -> Result<Encoded, EncodingOverflow> {
    declaration_fields(params, legs, subject, since_ns, wall, false)
}

fn declaration_fields(
    params: &[Param],
    legs: &[Leg],
    subject: &Subject,
    since_ns: Option<&Int>,
    wall: Option<&Mag>,
    bytes: bool,
) -> Result<Encoded, EncodingOverflow> {
    let mut b = Builder::new(Kind::ListingDeclared, subject, since_ns);
    b.push(count_of(params.len()));
    b.push(count_of(legs.len()));
    for p in params {
        b.parameter(p, subject, wall, bytes)?;
    }
    for leg in legs {
        b.member(Set::Legs, &leg_row(leg));
    }
    b.finish()
}

/// Encode one canonical `view::Event` for `subject` at host `stamp`.
pub(crate) fn event(
    ev: &Event,
    subject: &Subject,
    stamp: Stamp,
    since_ns: Option<&Int>,
    view: &view::View,
) -> Result<Option<Encoded>, EncodingOverflow> {
    event_fields(ev, subject, stamp, since_ns, view, true)
}

pub(crate) fn numeric(
    ev: &Event,
    subject: &Subject,
    stamp: Stamp,
    since_ns: Option<&Int>,
    view: &view::View,
) -> Result<Option<Encoded>, EncodingOverflow> {
    event_fields(ev, subject, stamp, since_ns, view, false)
}

fn event_fields(
    ev: &Event,
    subject: &Subject,
    stamp: Stamp,
    since_ns: Option<&Int>,
    view: &view::View,
    bytes: bool,
) -> Result<Option<Encoded>, EncodingOverflow> {
    let wall = Mag::from_u64(stamp.wall_ns);
    match ev {
        Event::ListingDeclared { params, legs, .. } => {
            declaration_fields(params, legs, subject, since_ns, Some(&wall), bytes)
        }
        Event::AgreementTerms { params, .. } => {
            let mut b = Builder::new(Kind::AgreementTerms, subject, since_ns);
            b.push(count_of(params.len()));
            for p in params {
                b.parameter(p, subject, Some(&wall), bytes)?;
            }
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
            origin,
            side,
            qty,
            price,
            action,
            details,
            ..
        } => {
            use view::RfqAction::*;
            let mut b = Builder::new(Kind::Request, subject, since_ns);
            for a in [Created, Deleted, QuoteCreated, QuoteAccepted, QuoteExecuted] {
                b.flag(action == &a);
            }
            match side {
                Some(s) => b.extend(&side_bits(*s)),
                None => b.extend(&[0.0, 0.0]),
            }
            b.opt_q(price.as_ref());
            b.opt_q(qty.as_ref());
            // Scope names are joins, never regressors. Bind side and known
            // fix to the referenced leg BEFORE the unordered set reduction.
            // Neither account routing nor requester/quote identifiers enter.
            b.flag(details.is_some());
            if let Some(d) = details {
                b.push(count_of(d.legs.len()));
                b.flag(d.allowed_leg_misses.is_some());
                b.push(match d.allowed_leg_misses {
                    Some(n) => f32::from(n),
                    None => 0.0,
                });
                b.opt_q(d.target_cost.as_ref());
                for q in [&d.yes_bid, &d.no_bid, &d.yes_qty, &d.no_qty] {
                    b.opt_q(q.as_ref());
                }
                b.opt_instant(d.native_ts.as_ref(), &wall);
                b.opt_instant(d.sending_ts.as_ref(), &wall);
                b.flag(d.target_cost_excludes_fees.is_some());
                b.flag(d.target_cost_excludes_fees == Some(true));
                let mut groups = std::collections::BTreeMap::new();
                for name in d.legs.iter().filter_map(|l| l.event_id.as_ref()) {
                    *groups.entry(name).or_insert(0usize) += 1;
                }
                for leg in &d.legs {
                    let mut row = [0.0; MEMBER];
                    if let Some(side) = &leg.side {
                        row[..2].copy_from_slice(&side_bits(*side));
                    }
                    if let Some(grade) = &leg.yes_settlement_value {
                        row[2] = 1.0;
                        row[3..6].copy_from_slice(&rational(grade));
                    }
                    if let Some(book) =
                        crate::factor::instrument(leg).and_then(|claim| view.book(origin, claim))
                    {
                        for (i, level) in [(6, book.bids.first()), (13, book.asks.first())] {
                            if let Some(level) = level {
                                row[i] = 1.0;
                                row[i + 1..i + 4].copy_from_slice(&rational(&level.price));
                                row[i + 4..i + 7].copy_from_slice(&rational(&level.qty));
                            }
                        }
                    }
                    if let Some(group) = &leg.event_id {
                        row[20] = count_of(groups[group]);
                    }
                    b.member(Set::Legs, &row);
                }
            }
            b.finish()
        }
        Event::Determination {
            value,
            unit,
            basis,
            preliminary,
            label,
            stated_underlying,
            ..
        } => {
            let mut b = Builder::new(Kind::Determination, subject, since_ns);
            b.valued(value, unit);
            b.extend(&basis_bits(*basis));
            b.flag(*preliminary);
            // The issuer can report the same award for different fixings.
            // Preserve the published spelling, numeric value and their
            // presence independently, only on receipt of the determination.
            b.content(label.as_bytes());
            b.flag(stated_underlying.is_some());
            if let Some(report) = stated_underlying {
                b.opt_q(report.value.as_ref());
                b.content_field(report.text.as_bytes(), 1.0);
            }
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
        } => {
            let mut b = Builder::new(Kind::Report, subject, since_ns);
            b.valued(value, unit);
            b.opt_instant(valid_at.as_ref(), &wall);
            b.finish()
        }
        Event::OfficialRelease {
            value,
            unit,
            valid_at,
            period,
            revision_seq,
            published_at,
            ..
        } => {
            let mut b = Builder::new(Kind::Release, subject, since_ns);
            b.content(period.as_bytes());
            b.q(&Q::from_u64(u64::from(*revision_seq)));
            b.opt_instant(published_at.as_ref(), &wall);
            b.valued(value, unit);
            b.opt_instant(valid_at.as_ref(), &wall);
            b.finish()
        }
        Event::LifecycleSignal {
            kind, effective_at, ..
        } => {
            use view::LifecycleKind::*;
            let mut b = Builder::new(Kind::Lifecycle, subject, since_ns);
            for k in [
                Created,
                Activated,
                Halted,
                Resumed,
                Closed,
                Finalized,
                CorporateAction,
            ] {
                b.flag(kind == &k);
            }
            b.opt_instant(effective_at.as_ref(), &wall);
            b.finish()
        }
        Event::ClockReading {
            server_utc,
            uncertainty_ns,
            ..
        } => {
            let mut b = Builder::new(Kind::Clock, subject, since_ns);
            b.opt_instant(Some(server_utc), &wall);
            b.flag(uncertainty_ns.is_some());
            b.push(match uncertainty_ns {
                Some(ns) => match usize::try_from(*ns) {
                    Ok(u) => count_of(u),
                    Err(_) => count_of(usize::MAX),
                },
                None => 0.0,
            });
            b.finish()
        }
        Event::BalanceAttested { .. }
        | Event::CashPosting { .. }
        | Event::AccountTerms { .. }
        | Event::AccountLifecycle { .. }
        | Event::AccountSourceServed { .. }
        | Event::AccountEvidence { .. }
        | Event::PositionEvidence { .. }
        | Event::PositionAttested { .. }
        | Event::HistoryWindow { .. }
        | Event::WordStated { .. }
        | Event::OrderSubmitted { .. }
        | Event::OrderDispatched { .. }
        | Event::ForecastIssued { .. } => return Ok(None),
        Event::Fill {
            intent, price, qty, ..
        } => {
            let mut b = Builder::new(Kind::Fill, subject, since_ns);
            b.intent(*intent);
            b.q(price);
            b.q(qty);
            b.finish()
        }
        Event::OrderState {
            intent,
            limit,
            qty,
            filled,
            terminal,
            ..
        } => {
            let mut b = Builder::new(Kind::OrderState, subject, since_ns);
            b.intent(*intent);
            b.q(limit);
            b.q(qty);
            b.opt_q(filled.as_ref());
            b.flag(*terminal);
            b.finish()
        }
        Event::SourceServed {
            body,
            published_at,
            effective_at,
            supersedes,
            ..
        } => {
            let mut b = Builder::new(Kind::SourceServed, subject, since_ns);
            b.opt_instant(published_at.as_ref(), &wall);
            b.opt_instant(effective_at.as_ref(), &wall);
            b.flag(supersedes.is_some());
            b.flag(body.is_some());
            if bytes {
                if let Some(body) = body {
                    b.content(body);
                }
            }
            b.finish()
        }
        Event::SourceUnavailable {
            status_code,
            observed_utc,
            ..
        } => {
            let mut b = Builder::new(Kind::Unavailable, subject, since_ns);
            b.q(&Q::from_u64(u64::from(*status_code)));
            b.opt_instant(observed_utc.as_ref(), &wall);
            b.finish()
        }
        Event::Maintenance { active, .. } => {
            let mut b = Builder::new(Kind::Maintenance, subject, since_ns);
            b.flag(*active);
            b.finish()
        }
    }
    .map(Some)
}
