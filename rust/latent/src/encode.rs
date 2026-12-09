//! A record as the model takes it: the kind of entry it is, a row of coordinates, and the members
//! of its sets.
//!
//! Every entry the kernel has is encoded here, and every match is over the kernel's own types
//! with no wildcard, so a new kind of entry or of part does not compile until it says how it
//! enters. Each kind of entry has its own row: the model reads a kind's row with the kind's own
//! weights, so a coordinate means one thing within a kind.
//!
//! How each kind of part enters:
//!
//! - **A number** by its three coordinates (`number`). A number in a unit enters as the quantity
//!   it is in the unit's dimensions, with the dimensions beside it, and the unit's scale does not
//!   enter: a cent written in cents and the same cent written in dollars are one quantity.
//! - **An instant** by both ends of its interval, each as nanoseconds from the record's stamp.
//! - **A name** by its relations alone: whether it is the subject's own name, or the speaker's.
//!   Its bytes never enter, so renaming every name at once changes no coordinate. A name with no
//!   relation here enters by nothing, and an optional one by whether it was said.
//! - **A part its writer may leave unsaid** has a coordinate that says whether it was said, and
//!   its own coordinates are zero where it was not. So unsaid is never zero: a balance of zero is
//!   said, with zero's coordinates.
//! - **A set** (a side of a book, a trade's legs, a step's fields, a listing's terms, an
//!   agreement's legs) by its members, each a row of its own, which the model sums exactly.
//! - **A text** no law reads (a reason, a label) by its length: what it says is read by the text
//!   encoder, which is not this one.
//! - **The desk's own records** (an instruction, and the custodian's tie, attempt, withhold and
//!   holding) by what the kernel judged of each and by the act it names: what the act asks of its
//!   origin, as its row read it (the account and listing by their relation to the subject, the
//!   side, the step's named numbers), whether by the origin's terms its effect outlives its
//!   sending, where the act stands, and how long its deadline has left on the record's own clock.
//!   An attempt adds how long the write took, or that it failed. What a step of a protocol is
//!   enters only by what the terms say of it, never by its name.
//!
//! The envelope comes first in every row: the force of the statement, the kind of flow, the time
//! since the subject's last record, and the instants the entry is valid at and filed under.

use exact::evidence::{BootClock, Flow, Reading, Stamp};
use exact::history::{
    BookExtent, BookLevel, DeskEntry, EntryKey, ExerciseEntry, FixBasis, IssuerEntry, KeeperEntry,
    LegDelivery, NamedNumber, Occurrence, PartiesEntry, RailEntry, ReportEntry, Reported, Side,
    VenueEntry, Written,
};
use exact::instant::UtcInstant;
use exact::instruct::{
    Attempt, Deadline, Holding, Instructed as Kept, Returned, Standing, Why, Word,
};
use exact::name::{Agreement, Asset, Party, Quantity, Source};
use exact::num::{Int, Mag, Q};
use exact::opt::Opt;
use exact::schema::{
    AccountEntitlement, Leg, NettingMode, Param, ParamValue, PostingTarget, ProvisionId,
    SourceVersion, ValuationRule,
};
use exact::text::Text;
use exact::unit::{Denominator, Dimension, UnitSpec};
use exact::view::{Force, Judged, Used, Verdict};

use crate::number::{count, count_of, integer, offset, positive, rational, since, NUMBER};
use crate::subject::Subject;

/// How many kinds of entry the model reads, each with its own weights.
pub(crate) const KINDS: usize = 45;
/// How many coordinates a record's row has.
pub(crate) const WIDTH: usize = 64;
/// How many kinds of set there are.
pub(crate) const SETS: usize = 6;
/// How many coordinates a member of a set has.
pub(crate) const MEMBER: usize = 20;

/// The kinds of entry, one more for a record whose frame was not as described, and the desk's own
/// records.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    ReportNumber,
    ReportCode,
    ReportInstant,
    Fix,
    Convert,
    Halt,
    Bust,
    Liquidate,
    Amend,
    Terminate,
    BookSnapshot,
    LevelNow,
    LevelChange,
    RowInserted,
    RowUpdated,
    RowDeleted,
    Trade,
    Fill,
    InterestStep,
    Refusal,
    ListingTerms,
    VenueAttestation,
    RailStep,
    Posting,
    KeeperAttestation,
    Entitlement,
    VersionIssued,
    Withdrawn,
    Begun,
    RoleAssigned,
    Ended,
    Owed,
    Instructed,
    Tied,
    Attempted,
    Withheld,
    Holding,
    InterestState,
    BookHidden,
    RowsReset,
    Alias,
    Served,
    Opening,
    Word,
    AgreementTerms,
}

impl Kind {
    pub(crate) fn index(self) -> usize {
        match self {
            Kind::ReportNumber => 0,
            Kind::ReportCode => 1,
            Kind::ReportInstant => 2,
            Kind::Fix => 3,
            Kind::Convert => 4,
            Kind::Halt => 5,
            Kind::Bust => 6,
            Kind::Liquidate => 7,
            Kind::Amend => 8,
            Kind::Terminate => 9,
            Kind::BookSnapshot => 10,
            Kind::LevelNow => 11,
            Kind::LevelChange => 12,
            Kind::RowInserted => 13,
            Kind::RowUpdated => 14,
            Kind::RowDeleted => 15,
            Kind::Trade => 16,
            Kind::Fill => 17,
            Kind::InterestStep => 18,
            Kind::Refusal => 19,
            Kind::ListingTerms => 20,
            Kind::VenueAttestation => 21,
            Kind::RailStep => 22,
            Kind::Posting => 23,
            Kind::KeeperAttestation => 24,
            Kind::Entitlement => 25,
            Kind::VersionIssued => 26,
            Kind::Withdrawn => 27,
            Kind::Begun => 28,
            Kind::RoleAssigned => 29,
            Kind::Ended => 30,
            Kind::Owed => 31,
            Kind::Instructed => 32,
            Kind::Tied => 33,
            Kind::Attempted => 34,
            Kind::Withheld => 35,
            Kind::Holding => 36,
            Kind::InterestState => 37,
            Kind::BookHidden => 38,
            Kind::RowsReset => 39,
            Kind::Alias => 40,
            Kind::Served => 41,
            Kind::Opening => 42,
            Kind::Word => 43,
            Kind::AgreementTerms => 44,
        }
    }
}

/// The kinds of set, each with its own weights.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Set {
    Bids,
    Asks,
    Deliveries,
    Named,
    Params,
    Legs,
}

impl Set {
    pub(crate) fn index(self) -> usize {
        match self {
            Set::Bids => 0,
            Set::Asks => 1,
            Set::Deliveries => 2,
            Set::Named => 3,
            Set::Params => 4,
            Set::Legs => 5,
        }
    }
}

/// One member of one of a record's sets.
pub(crate) struct Member {
    pub(crate) set: Set,
    pub(crate) at: [f32; MEMBER],
}

/// A record as the model takes it.
pub(crate) struct Encoded {
    pub(crate) kind: Kind,
    pub(crate) row: [f32; WIDTH],
    pub(crate) members: Vec<Member>,
}

/// What a record's names are related to: the subject it moves, and the party who spoke it.
pub(crate) struct Around<'a> {
    pub(crate) subject: &'a Subject,
    pub(crate) speaker: Option<&'a Party>,
}

/// What a record says beside its entry.
pub(crate) struct Envelope<'a> {
    /// The statement's force, where it is a statement of the world.
    pub(crate) force: Option<Force>,
    pub(crate) flow: &'a Flow,
    /// When its record happened, where the record says.
    pub(crate) stamp: Option<&'a Stamp>,
    /// How long after the subject's previous record this one came, where it has one.
    pub(crate) since: Option<Int>,
    /// The instant the entry is valid at, where the message says one.
    pub(crate) valid: &'a Opt<UtcInstant>,
    /// The key its writer filed it under, where it is an entry.
    pub(crate) key: Option<&'a EntryKey>,
}

/// A row that would hold more coordinates than it has, which is a defect of this file.
pub(crate) struct Overflow {
    pub(crate) kind: Kind,
}

struct Builder<'a> {
    row: [f32; WIDTH],
    at: usize,
    members: Vec<Member>,
    around: &'a Around<'a>,
    stamp: Option<&'a Stamp>,
    overflowed: bool,
}

fn said<T>(part: &Opt<T>) -> bool {
    match part {
        Opt::None => false,
        Opt::Some { value: _ } => true,
    }
}

fn one_hot(index: usize, of: usize) -> Vec<f32> {
    (0..of)
        .map(|i| if i == index { 1.0 } else { 0.0 })
        .collect()
}

/// An instant's two ends as nanoseconds from a stamp, or zeros where there is no stamp.
fn ends(at: &UtcInstant, stamp: Option<&Stamp>) -> Vec<f32> {
    match stamp {
        None => vec![0.0; 2 * NUMBER],
        Some(stamp) => {
            let start = offset(at.ticks_ns(), &stamp.wall_ns);
            let end = start.plus(at.precision().step_ns().as_mag());
            let mut out = integer(&start).to_vec();
            out.extend_from_slice(&integer(&end));
            out
        }
    }
}

fn dimension(d: &Dimension) -> Vec<f32> {
    let index = match d {
        Dimension::Asset { asset: _ } => 0,
        Dimension::Nanoseconds => 1,
        Dimension::Ratio => 2,
        Dimension::Probability => 3,
        Dimension::Count => 4,
    };
    one_hot(index, 5)
}

fn level(l: &BookLevel) -> Vec<f32> {
    let mut out = rational(&l.price).to_vec();
    out.extend_from_slice(&rational(&l.qty));
    out
}

fn delivery(d: &LegDelivery) -> Vec<f32> {
    let mut out = rational(&d.signed_qty).to_vec();
    match &d.price {
        Opt::None => out.extend_from_slice(&[0.0; 1 + NUMBER]),
        Opt::Some { value } => {
            out.push(1.0);
            out.extend_from_slice(&rational(value));
        }
    }
    out
}

fn leg(l: &Leg) -> Vec<f32> {
    let negative = match l.sign {
        exact::num::Sign::Neg => 1.0,
        exact::num::Sign::Pos => 0.0,
    };
    vec![negative, positive(&l.ratio)]
}

impl<'a> Builder<'a> {
    fn new(around: &'a Around<'a>, stamp: Option<&'a Stamp>) -> Builder<'a> {
        Builder {
            row: [0.0; WIDTH],
            at: 0,
            members: Vec::new(),
            around,
            stamp,
            overflowed: false,
        }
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
        for v in values {
            self.push(*v);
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

    fn number(&mut self, q: &Q) {
        self.extend(&rational(q));
    }

    fn opt_number(&mut self, q: &Opt<Q>) {
        match q {
            Opt::None => {
                self.flag(false);
                self.zeros(NUMBER);
            }
            Opt::Some { value } => {
                self.flag(true);
                self.number(value);
            }
        }
    }

    fn count(&mut self, m: &Mag) {
        self.push(count(m));
    }

    fn text(&mut self, t: &Text) {
        self.push(count_of(t.bytes().len()));
    }

    fn opt_text(&mut self, t: &Opt<Text>) {
        match t {
            Opt::None => self.zeros(2),
            Opt::Some { value } => {
                self.flag(true);
                self.text(value);
            }
        }
    }

    fn said<T>(&mut self, part: &Opt<T>) {
        self.flag(said(part));
    }

    fn side(&mut self, s: Side) {
        self.flag(match s {
            Side::Buy => true,
            Side::Sell => false,
        });
    }

    fn basis(&mut self, b: FixBasis) {
        let index = match b {
            FixBasis::Nominal => 0,
            FixBasis::Fallback => 1,
            FixBasis::Review => 2,
        };
        self.extend(&one_hot(index, 3));
    }

    /// A basis, where the writer says it: whether it does, and which.
    fn opt_basis(&mut self, b: &Opt<FixBasis>) {
        match b {
            Opt::None => self.zeros(4),
            Opt::Some { value } => {
                self.flag(true);
                self.basis(*value);
            }
        }
    }

    fn opt_flag(&mut self, f: &Opt<bool>) {
        match f {
            Opt::None => self.zeros(2),
            Opt::Some { value } => {
                self.flag(true);
                self.flag(*value);
            }
        }
    }

    /// Whether an agreement is the subject.
    fn agreement(&mut self, a: &Agreement) {
        let same = match self.around.subject {
            Subject::Agreement(subject) => subject == a,
            Subject::Source(_) => false,
            Subject::Reported {
                party: _,
                quantity: _,
            } => false,
            Subject::Desk => false,
        };
        self.flag(same);
    }

    fn opt_agreement(&mut self, a: &Opt<Agreement>) {
        match a {
            Opt::None => self.zeros(2),
            Opt::Some { value } => {
                self.flag(true);
                self.agreement(value);
            }
        }
    }

    /// Whether a source is the subject.
    fn source(&mut self, s: &Source) {
        let same = match self.around.subject {
            Subject::Source(subject) => subject == s,
            Subject::Agreement(_) => false,
            Subject::Reported {
                party: _,
                quantity: _,
            } => false,
            Subject::Desk => false,
        };
        self.flag(same);
    }

    /// Whether a party is the one who spoke, and whether it is the subject's publisher.
    fn party(&mut self, p: &Party) {
        let speaks = match self.around.speaker {
            Some(speaker) => speaker == p,
            None => false,
        };
        let publishes = match self.around.subject {
            Subject::Reported { party, quantity: _ } => party == p,
            Subject::Agreement(_) => false,
            Subject::Source(_) => false,
            Subject::Desk => false,
        };
        self.flag(speaks);
        self.flag(publishes);
    }

    /// Whether a quantity is the one the subject is.
    fn quantity(&mut self, q: &Quantity) {
        self.flag(quantity_is_subject(self.around, q));
    }

    fn instant(&mut self, at: &UtcInstant) {
        let values = ends(at, self.stamp);
        self.extend(&values);
    }

    fn opt_instant(&mut self, at: &Opt<UtcInstant>) {
        match at {
            Opt::None => self.zeros(1 + 2 * NUMBER),
            Opt::Some { value } => {
                self.flag(true);
                self.instant(value);
            }
        }
    }

    fn unit(&mut self, u: &UnitSpec) {
        self.extend(&dimension(u.numerator()));
        match u.denominator() {
            Denominator::One => {
                self.flag(true);
                self.zeros(5);
            }
            Denominator::Of { dimension: d } => {
                self.flag(false);
                self.extend(&dimension(d));
            }
        }
    }

    /// A number in a unit: the quantity it is in the unit's dimensions, then those dimensions.
    fn valued(&mut self, value: &Q, u: &UnitSpec) {
        self.number(&u.quantity(value));
        self.unit(u);
    }

    /// Whether an asset is the one a unit counts.
    fn asset_of_unit(&mut self, asset: &Asset, u: &UnitSpec) {
        let same = match u.numerator() {
            Dimension::Asset { asset: counted } => counted == asset,
            Dimension::Nanoseconds => false,
            Dimension::Ratio => false,
            Dimension::Probability => false,
            Dimension::Count => false,
        };
        self.flag(same);
    }

    fn provision(&mut self, p: &ProvisionId) {
        self.source(&p.source);
        self.text(&p.locator);
    }

    fn target(&mut self, t: &PostingTarget) {
        match t {
            PostingTarget::Balance => {
                self.flag(true);
                self.flag(false);
                self.zeros(2);
            }
            PostingTarget::Encumbrance { purpose } => {
                self.flag(false);
                self.flag(true);
                self.provision(purpose);
            }
        }
    }

    fn version(&mut self, v: &SourceVersion) {
        self.source(&v.source);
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

    fn levels(&mut self, set: Set, levels: &[BookLevel]) {
        for l in levels {
            self.member(set, &level(l));
        }
    }

    fn deliveries(&mut self, legs: &[LegDelivery]) {
        for d in legs {
            self.member(Set::Deliveries, &delivery(d));
        }
    }

    fn opt_deliveries(&mut self, legs: &Opt<Vec<LegDelivery>>) {
        match legs {
            Opt::None => self.flag(false),
            Opt::Some { value } => {
                self.flag(true);
                self.deliveries(value);
            }
        }
    }

    fn named(&mut self, fields: &[NamedNumber]) {
        for n in fields {
            let mut values = rational(&n.value).to_vec();
            values.push(if quantity_is_subject(self.around, &n.quantity) {
                1.0
            } else {
                0.0
            });
            self.member(Set::Named, &values);
        }
    }

    fn params(&mut self, params: &[Param]) {
        for p in params {
            let values = self.param(p);
            self.member(Set::Params, &values);
        }
    }

    /// A parameter: which kind of value it holds, that value in the places of its kind, and
    /// whether it is the subject's quantity.
    fn param(&self, p: &Param) -> Vec<f32> {
        let mut scalar = vec![0.0; NUMBER];
        let mut instant = vec![0.0; 2 * NUMBER];
        let mut flag = 0.0;
        let mut legs = 0.0;
        let index = match &p.value {
            ParamValue::Scalar { value } => {
                scalar = rational(value).to_vec();
                0
            }
            ParamValue::Instant { value } => {
                instant = ends(value, self.stamp);
                1
            }
            ParamValue::Asset { asset: _ } => 2,
            ParamValue::Quantity { quantity: _ } => 3,
            ParamValue::Flag { value } => {
                flag = if *value { 1.0 } else { 0.0 };
                4
            }
            ParamValue::Legs { items } => {
                legs = count_of(items.len());
                5
            }
            ParamValue::Agreement { agreement: _ } => 6,
            ParamValue::Source { source: _ } | ParamValue::Inline { source: _, text: _ } => 7,
        };
        let mut out = one_hot(index, 8);
        out.extend_from_slice(&scalar);
        out.extend_from_slice(&instant);
        out.push(flag);
        out.push(legs);
        out.push(if quantity_is_subject(self.around, &p.quantity) {
            1.0
        } else {
            0.0
        });
        out
    }

    fn legs(&mut self, legs: &[Leg]) {
        for l in legs {
            self.member(Set::Legs, &leg(l));
        }
    }

    /// How long a deadline has left at a reading: said where the reading is of the deadline's own
    /// clock, as the signed nanoseconds from the reading to the deadline's last reading. Readings
    /// of two clocks are not ordered, so a reading of another clock says nothing of it.
    fn left(&mut self, deadline: &Deadline, clock: Option<&BootClock>, reading: Option<&Mag>) {
        match (clock, reading) {
            (Some(clock), Some(reading)) => {
                if *clock == deadline.clock {
                    self.flag(true);
                    self.extend(&integer(&since(&deadline.last, reading)));
                } else {
                    self.zeros(1 + NUMBER);
                }
            }
            (Some(_), None) | (None, Some(_)) | (None, None) => self.zeros(1 + NUMBER),
        }
    }

    fn standing(&mut self, s: Standing) {
        let index = match s {
            Standing::Admitted => 0,
            Standing::Refused => 1,
            Standing::Spent => 2,
            Standing::Eligible => 3,
            Standing::Attempted => 4,
            Standing::Withheld => 5,
            Standing::Settled => 6,
        };
        self.extend(&one_hot(index, 7));
    }

    fn used(&mut self, u: &Used) {
        let index = match u {
            Used::Permitted => 0,
            Used::NotPermitted => 1,
            Used::NoRight => 2,
        };
        self.extend(&one_hot(index, 3));
    }

    /// The act as the desk's log keeps it, where it still keeps it: whether its effect outlives
    /// its sending by the origin's terms, where it stands, whether a tie reached it, whether it goes
    /// under a credential, and how long its deadline has left at the record.
    fn kept(&mut self, act: Option<&Kept>, clock: Option<&BootClock>) {
        match act {
            None => self.zeros(KEPT),
            Some(kept) => {
                self.flag(true);
                self.flag(kept.lasting());
                self.standing(kept.standing());
                self.said(kept.tied());
                self.said(&kept.act().credential);
                let reading = self.stamp.map(|stamp| &stamp.monotonic_ns);
                self.left(kept.deadline(), clock, reading);
            }
        }
    }

    /// What an act asks of its origin, where its row reads it: whether it acts on an interest, the
    /// account and the listing by their relation to the subject, its side, and the step's named
    /// numbers, each a member. The protocol and the step enter by nothing: what they mean is what
    /// the origin's terms say of them.
    fn asks(&mut self, asks: &Opt<DeskEntry>) {
        match asks {
            Opt::None => self.zeros(ASKS),
            Opt::Some {
                value:
                    DeskEntry::Requested {
                        protocol: _,
                        step: _,
                        interest,
                        account,
                        listing,
                        side,
                        fields,
                        terms,
                    },
            } => {
                self.flag(true);
                self.said(interest);
                self.opt_agreement(account);
                self.opt_agreement(listing);
                match side {
                    Opt::None => self.zeros(2),
                    Opt::Some { value } => {
                        self.flag(true);
                        self.side(*value);
                    }
                }
                self.named(fields);
                self.params(terms);
            }
        }
    }

    fn opt_legs(&mut self, legs: &Opt<Vec<Leg>>) {
        match legs {
            Opt::None => self.flag(false),
            Opt::Some { value } => {
                self.flag(true);
                self.legs(value);
            }
        }
    }

    /// The envelope: the force, the kind of flow, the time since the subject's previous record,
    /// the instant the entry is valid at, and the instant and sequence it is filed under.
    fn envelope(&mut self, e: &Envelope) {
        let (constitutive, reportive) = match e.force {
            Some(Force::Constitutive) => (true, false),
            Some(Force::Reportive) => (false, true),
            None => (false, false),
        };
        self.flag(constitutive);
        self.flag(reportive);
        let flow = match e.flow {
            Flow::Received {
                origin: _,
                channel: _,
            } => 0,
            Flow::Sent {
                origin: _,
                channel: _,
            } => 1,
            Flow::Stated { channel: _ } => 2,
        };
        self.extend(&one_hot(flow, 3));
        match e.stamp {
            None => self.zeros(2 + NUMBER),
            Some(_) => {
                self.flag(true);
                match &e.since {
                    None => {
                        self.flag(true);
                        self.zeros(NUMBER);
                    }
                    Some(gap) => {
                        self.flag(false);
                        self.extend(&integer(gap));
                    }
                }
            }
        }
        self.opt_instant(e.valid);
        match e.key {
            None => self.zeros(2 + 2 * NUMBER),
            Some(key) => {
                self.opt_instant(&key.at_utc);
                self.said(&key.seq);
            }
        }
    }

    fn finish(self, kind: Kind) -> Result<Encoded, Overflow> {
        if self.overflowed {
            Err(Overflow { kind })
        } else {
            Ok(Encoded {
                kind,
                row: self.row,
                members: self.members,
            })
        }
    }
}

/// How many coordinates `Builder::kept` writes.
const KEPT: usize = 4 + 7 + 1 + NUMBER;

/// How many coordinates `Builder::asks` writes in the row; its named numbers are members.
const ASKS: usize = 8;

fn quantity_is_subject(around: &Around, q: &Quantity) -> bool {
    match around.subject {
        Subject::Reported { party: _, quantity } => quantity == q,
        Subject::Agreement(_) => false,
        Subject::Source(_) => false,
        Subject::Desk => false,
    }
}

/// One of the desk's own records as a step takes it, each with the act it names where the desk's
/// log still keeps it at the record.
pub(crate) enum DeskRecord<'a> {
    /// An instruction, as the fold judged it at its record.
    Instructed {
        judged: &'a Judged,
        act: Option<&'a Kept>,
    },
    /// A tie of the custodian's, as the fold judged it, and whether it names a key of the venue's.
    Tied {
        verdict: &'a Verdict,
        keyed: bool,
        act: Option<&'a Kept>,
    },
    /// A write the custodian entered, as the fold judged the use, and what its act asks, which the
    /// fold gives whatever the verdict, since the write may have reached the venue.
    Attempted {
        used: &'a Used,
        attempt: &'a Attempt,
        asks: &'a Opt<DeskEntry>,
        act: Option<&'a Kept>,
    },
    /// The right to send an act used without a write, as the fold judged the use, and why.
    Withheld {
        used: &'a Used,
        why: &'a Why,
        act: Option<&'a Kept>,
    },
    /// The custodian's statement that its run carries acts to an origin, under a key or none.
    Holding { holding: &'a Holding },
    /// A connection its run opened and whether the run carries a key for that origin.
    Opening { keyed: bool },
    /// The loss bound and holdings in the word its run was started on.
    Word { word: &'a Word },
}

/// One of the desk's own records, with the envelope of the record that carries it and the clock
/// its stamp is on.
pub(crate) fn desk(
    record: &DeskRecord,
    around: &Around,
    envelope: &Envelope,
    clock: &BootClock,
) -> Result<Encoded, Overflow> {
    let mut b = Builder::new(around, envelope.stamp);
    b.envelope(envelope);
    let clock = Some(clock);
    let kind = match record {
        DeskRecord::Instructed { judged, act } => {
            let index = match judged {
                Judged::Admitted => 0,
                Judged::Refused { why: _ } => 1,
                Judged::Unmeetable => 2,
                Judged::Again => 3,
            };
            b.extend(&one_hot(index, 4));
            b.kept(*act, clock);
            b.asks(&asks_of(*act));
            Kind::Instructed
        }
        DeskRecord::Tied {
            verdict,
            keyed,
            act,
        } => {
            let index = match verdict {
                Verdict::Eligible { deadline: _ } => 0,
                Verdict::Late => 1,
                Verdict::NotAwaited => 2,
            };
            b.extend(&one_hot(index, 3));
            b.flag(*keyed);
            b.kept(*act, clock);
            b.asks(&asks_of(*act));
            Kind::Tied
        }
        DeskRecord::Attempted {
            used,
            attempt,
            asks,
            act,
        } => {
            b.used(used);
            b.kept(*act, clock);
            b.asks(asks);
            match &attempt.returned {
                Returned::Whole { after } => {
                    b.flag(true);
                    b.extend(&integer(&since(after, &attempt.before)));
                    b.zeros(2);
                }
                Returned::Failed { reason } => {
                    b.zeros(1 + NUMBER);
                    b.flag(true);
                    b.text(reason);
                }
            }
            match act {
                Some(kept) => b.left(kept.deadline(), clock, Some(&attempt.before)),
                None => b.zeros(1 + NUMBER),
            }
            Kind::Attempted
        }
        DeskRecord::Withheld { used, why, act } => {
            b.used(used);
            match why {
                Why::Late { before } => {
                    b.extend(&one_hot(0, 3));
                    match act {
                        Some(kept) => b.left(kept.deadline(), clock, Some(before)),
                        None => b.zeros(1 + NUMBER),
                    }
                    b.zeros(1);
                }
                Why::Unready { reason } => {
                    b.extend(&one_hot(1, 3));
                    b.zeros(1 + NUMBER);
                    b.text(reason);
                }
                Why::OutOfScope => {
                    b.extend(&one_hot(2, 3));
                    b.zeros(2 + NUMBER);
                }
            }
            b.kept(*act, clock);
            b.asks(&asks_of(*act));
            Kind::Withheld
        }
        DeskRecord::Holding { holding } => {
            b.said(&holding.credential);
            Kind::Holding
        }
        DeskRecord::Opening { keyed } => {
            b.flag(*keyed);
            Kind::Opening
        }
        DeskRecord::Word { word } => {
            b.push(positive(&word.bound.loss));
            let keyed = word
                .acting
                .iter()
                .filter(|holding| said(&holding.credential))
                .count();
            b.push(count_of(keyed));
            b.push(count_of(word.acting.len() - keyed));
            Kind::Word
        }
    };
    b.finish(kind)
}

/// What a kept act asks, where the log keeps the act and its row read what it asks.
fn asks_of(act: Option<&Kept>) -> Opt<DeskEntry> {
    match act {
        Some(kept) => kept.asks().clone(),
        None => Opt::None,
    }
}

/// An entry of the world's logs, with the envelope of the record that established it.
pub(crate) fn entry(
    occurrence: &Occurrence,
    around: &Around,
    envelope: &Envelope,
) -> Result<Encoded, Overflow> {
    let mut b = Builder::new(around, envelope.stamp);
    b.envelope(envelope);
    let kind = match &occurrence.written {
        Written::Publisher {
            party: _,
            quantity: _,
            entry,
        } => report(&mut b, entry),
        Written::Power {
            agreement: _,
            provision,
            entry,
        } => {
            b.provision(provision);
            exercise(&mut b, entry)
        }
        Written::Venue { listing: _, entry } => venue(&mut b, entry),
        Written::Rail {
            rail_agreement: _,
            entry,
        } => rail(&mut b, entry),
        Written::Keeper { account: _, entry } => keeper(&mut b, entry),
        Written::Issuer { source: _, entry } => issuer(&mut b, entry),
        Written::Parties {
            agreement: _,
            entry,
        } => parties(&mut b, entry),
    };
    b.finish(kind)
}

/// A parameter of an agreement's terms as a read takes it: a member of the read's set of the
/// terms, each instant it holds measured from the read's now, where the read has one.
pub(crate) fn term(
    param: &Param,
    subject: &Subject,
    now: Option<&Stamp>,
) -> Result<[f32; MEMBER], Overflow> {
    let around = Around {
        subject,
        speaker: None,
    };
    let values = Builder::new(&around, now).param(param);
    if values.len() > MEMBER {
        return Err(Overflow {
            kind: Kind::ListingTerms,
        });
    }
    let mut at = [0.0f32; MEMBER];
    for (slot, value) in at.iter_mut().zip(values) {
        *slot = value;
    }
    Ok(at)
}

/// A record whose frame was not as described, as it reaches a subject that was seen on its flow:
/// which description was being read, and how deep into the frame the two parted.
pub(crate) fn owed(
    around: &Around,
    envelope: &Envelope,
    reading: &Reading,
    depth: usize,
) -> Result<Encoded, Overflow> {
    let mut b = Builder::new(around, envelope.stamp);
    b.envelope(envelope);
    let index = match reading {
        Reading::Codec => 0,
        Reading::Channel => 1,
        Reading::Row { index: _ } => 2,
        Reading::Statement => 3,
    };
    b.extend(&one_hot(index, 4));
    b.push(count_of(depth));
    b.finish(Kind::Owed)
}

fn report(b: &mut Builder, entry: &ReportEntry) -> Kind {
    let ReportEntry { reported, revises } = entry;
    let kind = match reported {
        Reported::Number { value, unit } => {
            b.valued(value, unit);
            Kind::ReportNumber
        }
        Reported::Code { code: _ } => Kind::ReportCode,
        Reported::Instant { at } => {
            b.instant(at);
            Kind::ReportInstant
        }
    };
    b.said(revises);
    kind
}

fn exercise(b: &mut Builder, entry: &ExerciseEntry) -> Kind {
    match entry {
        ExerciseEntry::Fix {
            value,
            unit,
            basis,
            preliminary,
            revises,
            result_label,
        } => {
            b.valued(value, unit);
            b.opt_basis(basis);
            b.opt_flag(preliminary);
            b.said(revises);
            b.opt_text(result_label);
            Kind::Fix
        }
        ExerciseEntry::Convert {
            account,
            units,
            delivered_legs,
            cash_asset: _,
            cash_paid,
        } => {
            b.agreement(account);
            b.number(units);
            b.deliveries(delivered_legs);
            b.number(cash_paid);
            Kind::Convert
        }
        ExerciseEntry::Halt { halted } => {
            b.flag(*halted);
            Kind::Halt
        }
        ExerciseEntry::Bust {
            trade_id: _,
            reason,
        } => {
            b.text(reason);
            Kind::Bust
        }
        ExerciseEntry::Liquidate {
            account,
            margin_group: _,
            closed_legs,
            proceeds_asset: _,
            proceeds,
        } => {
            b.agreement(account);
            b.deliveries(closed_legs);
            b.number(proceeds);
            Kind::Liquidate
        }
        ExerciseEntry::Amend {
            updated_params,
            updated_legs,
        } => {
            b.params(updated_params);
            b.opt_legs(updated_legs);
            Kind::Amend
        }
        ExerciseEntry::Terminate { effective_at } => {
            b.instant(effective_at);
            Kind::Terminate
        }
    }
}

fn venue(b: &mut Builder, entry: &VenueEntry) -> Kind {
    match entry {
        VenueEntry::BookSnapshot {
            protocol: _,
            bids,
            asks,
            extent,
        } => {
            b.levels(Set::Bids, bids);
            b.levels(Set::Asks, asks);
            b.flag(*extent == BookExtent::Whole);
            Kind::BookSnapshot
        }
        VenueEntry::BookHidden { protocol: _ } => Kind::BookHidden,
        VenueEntry::RowsReset { protocol: _ } => Kind::RowsReset,
        VenueEntry::LevelNow {
            protocol: _,
            side,
            price,
            qty,
        } => {
            b.side(*side);
            b.number(price);
            b.number(qty);
            Kind::LevelNow
        }
        VenueEntry::LevelChange {
            protocol: _,
            side,
            price,
            by,
        } => {
            b.side(*side);
            b.number(price);
            b.number(by);
            Kind::LevelChange
        }
        VenueEntry::RowInserted {
            protocol: _,
            side,
            position,
            price,
            qty,
        } => {
            b.side(*side);
            b.count(position);
            b.number(price);
            b.number(qty);
            Kind::RowInserted
        }
        VenueEntry::RowUpdated {
            protocol: _,
            side,
            position,
            price,
            qty,
        } => {
            b.side(*side);
            b.count(position);
            b.number(price);
            b.number(qty);
            Kind::RowUpdated
        }
        VenueEntry::RowDeleted {
            protocol: _,
            side,
            position,
        } => {
            b.side(*side);
            b.count(position);
            Kind::RowDeleted
        }
        VenueEntry::Trade {
            protocol: _,
            trade_id: _,
            aggressor_side,
            price,
            qty,
            legs,
        } => {
            b.side(*aggressor_side);
            b.number(price);
            b.number(qty);
            b.opt_deliveries(legs);
            Kind::Trade
        }
        VenueEntry::Fill {
            interest: _,
            account,
            liquidity_role,
            trade_id: _,
            price,
            qty,
            delivered_legs,
            spawned_interest,
        } => {
            b.agreement(account);
            b.said(liquidity_role);
            b.number(price);
            b.number(qty);
            b.opt_deliveries(delivered_legs);
            b.said(spawned_interest);
            Kind::Fill
        }
        VenueEntry::InterestStep {
            interest: _,
            protocol: _,
            step: _,
            account,
            fields,
            deadline,
            causing_act,
            spawned_interest,
        } => {
            b.opt_agreement(account);
            b.named(fields);
            b.opt_instant(deadline);
            b.said(causing_act);
            b.said(spawned_interest);
            Kind::InterestStep
        }
        VenueEntry::InterestState {
            interest: _,
            protocol: _,
            state: _,
            account,
            fields,
        } => {
            b.opt_agreement(account);
            b.named(fields);
            Kind::InterestState
        }
        // Both are names, which enter by their relations alone.
        VenueEntry::Alias {
            interest: _,
            alias: _,
        } => Kind::Alias,
        VenueEntry::Refusal {
            causing_act: _,
            code,
            reason,
        } => {
            b.text(code);
            b.text(reason);
            Kind::Refusal
        }
        VenueEntry::ListingTerms {
            params,
            legs,
            trading_state,
        } => {
            b.params(params);
            b.opt_legs(legs);
            b.said(trading_state);
            Kind::ListingTerms
        }
        VenueEntry::AgreementTerms { params } => {
            b.params(params);
            Kind::AgreementTerms
        }
        VenueEntry::Attestation { projection, value } => {
            b.quantity(projection);
            b.number(value);
            Kind::VenueAttestation
        }
    }
}

fn rail(b: &mut Builder, entry: &RailEntry) -> Kind {
    let RailEntry {
        transfer_key: _,
        from_account,
        to_account,
        asset: _,
        moved,
        step: _,
        causing_act,
    } = entry;
    b.agreement(from_account);
    b.agreement(to_account);
    b.number(moved);
    b.said(causing_act);
    Kind::RailStep
}

fn keeper(b: &mut Builder, entry: &KeeperEntry) -> Kind {
    match entry {
        KeeperEntry::Posting {
            term,
            cause: _,
            asset: _,
            target,
            amount,
            resulting_balance,
        } => {
            b.provision(term);
            b.target(target);
            b.number(amount);
            b.opt_number(resulting_balance);
            Kind::Posting
        }
        KeeperEntry::Attestation {
            projection,
            asset,
            valuation_basis,
            value,
            unit,
            prospective_act,
        } => {
            b.quantity(projection);
            b.quantity(valuation_basis);
            b.asset_of_unit(asset, unit);
            b.valued(value, unit);
            b.said(prospective_act);
            Kind::KeeperAttestation
        }
        KeeperEntry::Entitlement { value } => {
            entitlement(b, value);
            Kind::Entitlement
        }
    }
}

/// An account's entitlement: which of the five it is, then each one's parts in places of their
/// own.
fn entitlement(b: &mut Builder, value: &AccountEntitlement) {
    let mut netting = vec![0.0; 5];
    let mut tier = 0.0;
    let mut quantum = vec![0.0; 1];
    let mut regime = 0.0;
    let mut allowance = vec![0.0; 2];
    let index = match value {
        AccountEntitlement::Netting { mode, fixed_at } => {
            let m = match mode {
                NettingMode::Gross => 0,
                NettingMode::EventNetting => 1,
                NettingMode::SubaccountNetting => 2,
            };
            let f = match fixed_at {
                ValuationRule::AsOfCause => 0,
                ValuationRule::AsOfInterestOpening => 1,
            };
            netting = one_hot(m, 3);
            netting.extend_from_slice(&one_hot(f, 2));
            0
        }
        AccountEntitlement::FeeTier { tier: t } => {
            tier = count_of(t.bytes().len());
            1
        }
        AccountEntitlement::BalancePrecision {
            asset: _,
            quantum: q,
        } => {
            quantum = vec![positive(q)];
            2
        }
        AccountEntitlement::MarginRegime { regime: r } => {
            regime = count_of(r.bytes().len());
            3
        }
        AccountEntitlement::RateAllowance {
            window,
            max_requests,
        } => {
            allowance = vec![count(window.ns.as_mag()), count(max_requests)];
            4
        }
    };
    b.extend(&one_hot(index, 5));
    b.extend(&netting);
    b.push(tier);
    b.extend(&quantum);
    b.push(regime);
    b.extend(&allowance);
}

fn issuer(b: &mut Builder, entry: &IssuerEntry) -> Kind {
    match entry {
        IssuerEntry::VersionIssued {
            version,
            effective_at,
        } => {
            b.version(version);
            b.instant(effective_at);
            Kind::VersionIssued
        }
        IssuerEntry::Withdrawn {
            version,
            effective_at,
        } => {
            b.version(version);
            b.instant(effective_at);
            Kind::Withdrawn
        }
        IssuerEntry::Served { version } => {
            b.version(version);
            Kind::Served
        }
    }
}

fn parties(b: &mut Builder, entry: &PartiesEntry) -> Kind {
    match entry {
        PartiesEntry::Begun { spec, effective_at } => {
            b.agreement(&spec.agreement);
            b.source(&spec.constituting_source);
            b.params(&spec.params);
            b.legs(&spec.legs);
            b.instant(effective_at);
            Kind::Begun
        }
        PartiesEntry::RoleAssigned {
            role: _,
            party,
            effective_at,
        } => {
            b.party(party);
            b.instant(effective_at);
            Kind::RoleAssigned
        }
        PartiesEntry::Ended { effective_at } => {
            b.instant(effective_at);
            Kind::Ended
        }
    }
}
