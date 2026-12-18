//! The bytes of a transition.
//!
//! A [`Transition`] is made in the one process that decodes the wire and applied in every process
//! that follows it, so it has to cross a process boundary as bytes and come back equal. This
//! module is that form, for `Transition` and every type reachable from it.
//!
//! The form of a type is stated beside its name, once: a record is its fields in the order
//! written here, a choice is a one-byte tag and then the fields of the variant the tag names.
//! Each statement is checked against the type by the compiler. The patterns are exhaustive, so a
//! field or variant added to a type and not stated here stops the build at the statement that
//! lacks it.
//!
//! Every type also states its form as data ([`Encoded::form`]): the statements write it from
//! the same names they encode by, the compiler supplying each field's type, and a form written
//! by hand is stated beside the hand-written encoder. [`Forms::of`] collects the forms of a set
//! of root types and every type within them, and [`Forms::identity`] is their SHA-256: two
//! builds whose forms of the same roots are equal write the same bytes for the same values. A
//! reader of bytes another build wrote reads them when its forms read that build's
//! ([`Forms::reads`]): the same records, and every variant of a choice the writer had, with the
//! same fields. A form changed anywhere else is named, with the type it is in.
//!
//! Integers are little-endian base-128, lengths included. A length is checked against the bytes
//! that remain before anything is allocated for it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::num::NonZeroUsize;
use std::sync::Arc;

use exact::amount::ScalarExpr;
use exact::instant::{Precision, UtcInstant};
use exact::name::{Agreement, Asset, Clock, Party, Quantity, Scoped, Source};
use exact::num::{Mag, PosMag, PosQ};
use exact::opt::Opt;
use exact::schema::{ByteSpan, Digest};
use exact::text::Text;
use exact::unit::UnitSpec;

use crate::event::AccountFact;
use crate::event::DispatchOutcome;
use crate::event::Event;
use crate::event::LevelOp;
use crate::event::LevelUpdate;
use crate::event::LifecycleKind;
use crate::event::OrderIntent;
use crate::event::PositionFact;
use crate::event::PostingOrder;
use crate::event::RfqAction;
use crate::event::RfqDetails;
use crate::event::RfqLegSelection;
use crate::event::SettlementClaimInput;
use crate::event::Stamp;
use crate::event::{PositionBasis, StatedValue};
use crate::event::WalletLeg;
use crate::liquidity::BookObservation;
use crate::liquidity::NativeRouteKey;
use crate::liquidity::RecordedLiquidityReservation;
use crate::liquidity::RecordedRouteUse;
use crate::release::Bulletin;
use crate::release::Observation;
use crate::release::Series;
use crate::source::OccurrenceSource;
use crate::source::OrderFeeInputs;
use crate::source::PostingInputs;
use crate::state::SharedResourceKey;
use crate::state::SourceResolution;
use crate::state::keeper::Delivery;
use crate::state::keeper::Executions;
use crate::state::keeper::Managed;
use crate::state::keeper::Positions;
use crate::state::keeper::Preview;
use crate::state::keeper::Record;
use crate::state::keeper::Report;
use crate::state::keeper::Summary;
use crate::state::keeper::Window;
use crate::terms::BrokerageSessionSpec;
use crate::terms::{AccountRole, AccountRoute, CapitalEnvironmentSpec};
use crate::terms::CashHistorySpec;
use crate::terms::FixingRounding;
use exact::amount::NearestRule;
use crate::terms::CellRange;
use crate::terms::ContractDiscoveryQuery;
use crate::terms::ContractSpecRule;
use crate::terms::ExchangeRule;
use crate::terms::FeeFormulaSpec;
use crate::terms::FeedManifestSpec;
use crate::terms::FeedPriority;
use crate::terms::GoverningRootKind;
use crate::terms::GoverningRootSpec;
use crate::terms::NtpServerSpec;
use crate::terms::KeyPair;
use crate::terms::KeyQuery;
use crate::terms::KeyRows;
use crate::terms::LifecycleQuery;
use crate::terms::{Bound, DeclaredOperator, FurtherLeg, MeasurementRule, ObservationTerm, PublishedSeries, SeriesBound};
use crate::terms::OrderEndpointConfig;
use crate::terms::{CancelForm, CancelQuery, CancelValue, OrderEndpointRule, QuoteForm, PeriodEnd, PeriodStart, RestingRewardSpec, ConversionEndpointSpec, TransferEndpointSpec};
use crate::terms::OrderFeeFoldSpec;
use crate::terms::OrderTransport;
use crate::terms::PaginationSpec;
use crate::terms::PostingFormulaSpec;
use crate::terms::RateQuotaSpec;
use crate::terms::RateSource;
use crate::terms::RebateSpec;
use crate::terms::RebateTiming;
use crate::terms::{RestEndpointSpec, TimeWindowQuery};
use crate::terms::RestHostKind;
use crate::terms::SharedBookMirrorRule;
use crate::terms::SymbolExtractSpec;
use crate::terms::TermCitation;
use crate::terms::TermCondition;
use crate::terms::TermRole;
use crate::terms::TermScope;
use crate::terms::VenueTermRecord;
use crate::terms::VenueTermRule;
use crate::terms::WsAuthMode;
use crate::terms::WsStreamSpec;
use crate::terms::{WsNumbered, WsSubscribe};
use crate::transition::Act;
use crate::transition::ContingentParent;
use crate::transition::DecisionRef;
use crate::transition::GuardSource;
use crate::transition::{Exercise, MarketRead};
mod trigger;
pub use trigger::GrantTrigger;
use crate::transition::Op;
use crate::transition::OrderRequest;
use crate::transition::QuoteGuard;
use crate::transition::SemanticGuard;
use crate::transition::Transition;
use exact::amount::Rounding;
use exact::certificate::UnderlyingDomain;
use exact::conservation::Occurrence;
use exact::conservation::PostingTerm;
use exact::instant::Offset;
use exact::num::Int;
use exact::num::Q;
use exact::num::Sign;
use exact::payout::Determination;
use exact::payout::measured::Shape;
use exact::schema::BookExtent;
use exact::schema::BookLevel;
use exact::schema::Code;
use exact::schema::FixBasis;
use exact::schema::Leg;
use exact::schema::Param;
use exact::schema::ParamValue;
use exact::schema::Passage;
use exact::schema::Side;
use exact::schema::SourceVersion;
use exact::unit::Denominator;
use exact::unit::Dimension;

/// Bytes that are not the form of the type they were read as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed {
    /// The type being read when the bytes stopped making sense.
    pub reading: &'static str,
}

impl std::fmt::Display for Malformed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "bytes that are not the form of {}", self.reading)
    }
}

impl std::error::Error for Malformed {}

/// Bytes that are not the form of `reading`.
pub fn malformed<T>(reading: &'static str) -> Result<T, Malformed> {
    Err(Malformed { reading })
}

/// The bytes still to be read.
pub struct Input<'a> {
    rest: &'a [u8],
}

impl<'a> Input<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Input { rest: bytes }
    }

    /// Whether every byte has been read.
    pub fn is_empty(&self) -> bool {
        self.rest.is_empty()
    }

    /// How many bytes are still to be read.
    pub fn remaining(&self) -> usize {
        self.rest.len()
    }

    fn take(&mut self, len: usize, reading: &'static str) -> Result<&'a [u8], Malformed> {
        match self.rest.split_at_checked(len) {
            Some((head, tail)) => {
                self.rest = tail;
                Ok(head)
            }
            None => malformed(reading),
        }
    }

    /// A count of things that each take at least one byte: more of them than bytes remain is
    /// malformed, and is found before a vector of that size is asked for.
    fn count(&mut self, reading: &'static str) -> Result<usize, Malformed> {
        match usize::try_from(u64::decode(self)?) {
            Ok(count) if count <= self.rest.len() => Ok(count),
            Ok(_) | Err(_) => malformed(reading),
        }
    }
}

/// A type with a byte form: what [`Encoded::decode`] reads back from the bytes
/// [`Encoded::encode`] appended is equal to the value encoded, and [`Encoded::form`] states that
/// form as data.
pub trait Encoded: Sized {
    fn encode(&self, out: &mut Vec<u8>);
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed>;
    /// Write this type's form at `form`'s place: a word for a form of its own, or the name of a
    /// record, a choice or a form stated by hand, whose form is stated once.
    fn form(form: &mut Form);
}

/// A named type's form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stated {
    /// A record: its fields in order, each named, with its type's form.
    Record { fields: Vec<(String, String)> },
    /// A choice: each variant by its tag, with its name and its fields.
    Choice { variants: BTreeMap<u8, (String, Vec<(String, String)>)> },
    /// A form stated by hand beside its encoder.
    Words { words: String },
}

/// The forms of a set of root types and of every named type within them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forms {
    /// Each root's form, in order.
    pub roots: Vec<String>,
    /// Every named type's form, by its name ([`std::any::type_name`]).
    pub named: BTreeMap<String, Stated>,
}

/// A form being written: the text at the current place, and every named type stated so far
/// (`None` while its own form is being written, so a type that holds itself is named, not
/// written again).
pub struct Form {
    text: String,
    named: BTreeMap<String, Option<Stated>>,
}

/// What a field's form is written by: its type's [`Encoded::form`].
pub type FieldForm = fn(&mut Form);

/// A field of a record or a variant: its name and its form.
pub type Field = (&'static str, FieldForm);

/// A variant of a choice: its tag, its name and its fields.
pub type Variant = (u8, &'static str, Vec<Field>);

impl Form {
    /// Append `word` at the current place.
    pub fn word(&mut self, word: &str) {
        self.text.push_str(word);
    }

    /// `T`'s form at the current place.
    pub fn of<T: Encoded>(&mut self) {
        T::form(self);
    }

    /// What `write` writes, as its own text, leaving the current place as it was.
    fn apart(&mut self, write: impl FnOnce(&mut Form)) -> String {
        let outer = std::mem::take(&mut self.text);
        write(self);
        std::mem::replace(&mut self.text, outer)
    }

    /// The type `name` at the current place, its form stated by `state` the first time.
    fn named(&mut self, name: &str, state: impl FnOnce(&mut Form) -> Stated) {
        self.text.push_str(name);
        if self.named.contains_key(name) {
            return;
        }
        self.named.insert(name.to_owned(), None);
        let outer = std::mem::take(&mut self.text);
        let stated = state(self);
        self.text = outer;
        self.named.insert(name.to_owned(), Some(stated));
    }

    fn fields(&mut self, fields: Vec<Field>) -> Vec<(String, String)> {
        fields
            .into_iter()
            .map(|(field, form)| (field.to_owned(), self.apart(form)))
            .collect()
    }

    /// A record named `name`: its fields in order.
    pub fn record(&mut self, name: &str, fields: Vec<Field>) {
        self.named(name, |form| Stated::Record { fields: form.fields(fields) });
    }

    /// A choice named `name`: each variant's tag, name and fields.
    pub fn choice(&mut self, name: &str, variants: Vec<Variant>) {
        self.named(name, |form| Stated::Choice {
            variants: variants
                .into_iter()
                .map(|(tag, variant, fields)| (tag, (variant.to_owned(), form.fields(fields))))
                .collect(),
        });
    }

    /// A type named `name` whose form is stated by hand: what `words` writes.
    pub fn stated(&mut self, name: &str, words: impl FnOnce(&mut Form)) {
        self.named(name, |form| Stated::Words { words: form.apart(words) });
    }
}

/// The form of the field `of` reads: what a statement passes for each field of a record, the
/// compiler finding the field's type from `of`, which is never called.
#[doc(hidden)]
pub fn field<S, T: Encoded>(_of: fn(S) -> T) -> FieldForm {
    T::form
}

/// [`field`] for a field of a choice's variant.
#[doc(hidden)]
pub fn variant_field<S, T: Encoded>(_of: fn(S) -> Option<T>) -> FieldForm {
    T::form
}

/// The fields of a tuple variant, named as its statement names them.
#[doc(hidden)]
pub fn tuple_fields<S, F: Fields>(names: &[&'static str], _of: fn(S) -> Option<F>) -> Vec<Field> {
    names.iter().copied().zip(F::forms()).collect()
}

/// The fields of a tuple variant, as a tuple of their types.
#[doc(hidden)]
pub trait Fields {
    fn forms() -> Vec<FieldForm>;
}

macro_rules! fields {
    ($($t:ident),+) => {
        impl<$($t: Encoded),+> Fields for ($($t,)+) {
            fn forms() -> Vec<FieldForm> {
                let forms: Vec<FieldForm> = vec![$(<$t as Encoded>::form),+];
                forms
            }
        }
    };
}
fields!(A);
fields!(A, B);
fields!(A, B, C);
fields!(A, B, C, D);
fields!(A, B, C, D, E);
fields!(A, B, C, D, E, F);

/// A byte string: a length, then the bytes.
fn bytes_form(form: &mut Form) {
    form.word("bytes");
}

impl Forms {
    /// The forms of the types whose forms `roots` write, and of every type within them.
    pub fn of(roots: &[FieldForm]) -> Forms {
        let mut form = Form { text: String::new(), named: BTreeMap::new() };
        let roots = roots.iter().map(|root| form.apart(*root)).collect();
        let named = form
            .named
            .into_iter()
            .filter_map(|(name, stated)| stated.map(|stated| (name, stated)))
            .collect();
        Forms { roots, named }
    }

    /// The SHA-256 of these forms' own bytes: equal exactly when the forms are.
    pub fn identity(&self) -> [u8; 32] {
        use sha2::Digest as _;
        let mut bytes = Vec::new();
        self.encode(&mut bytes);
        sha2::Sha256::digest(&bytes).into()
    }

    /// Whether every value `older`'s forms write reads back, the same, through these: the same
    /// roots, and for every named type of `older`, the same form here, except that a choice may
    /// have variants `older` lacks. The first difference otherwise, named with its type.
    pub fn reads(&self, older: &Forms) -> Result<(), String> {
        if self.roots != older.roots {
            return Err(format!("the roots are {:?} here and {:?} in the bytes' forms", self.roots, older.roots));
        }
        for (name, theirs) in &older.named {
            let Some(ours) = self.named.get(name) else {
                return Err(format!("{name} is not among this build's types"));
            };
            reads_type(name, ours, theirs)?;
        }
        Ok(())
    }

    /// Whether every value of these forms' roots that `older`'s forms write reads back, the same,
    /// through these, where `older` states other roots too: each root here is one of `older`'s,
    /// and every named type within these roots that `older` states has the same form here,
    /// except that a choice may have variants `older` lacks. A reader of some of what a writer
    /// wrote checks these: the forms of the rest do not reach the bytes it reads.
    ///
    /// A type within these roots that `older` does not state is one `older` never writes within
    /// them. From a root down, each type `older` writes there has its form here, so the types it
    /// holds are among these, and a type held only by a variant `older` lacks is never written.
    /// The check is the stricter where `older` states a type within these roots only under
    /// another of its roots: that type's form is compared though these roots never hold it.
    pub fn reads_roots(&self, older: &Forms) -> Result<(), String> {
        for root in &self.roots {
            if !older.roots.contains(root) {
                return Err(format!("{root} is not among the roots {:?} of the bytes' forms", older.roots));
            }
        }
        for (name, ours) in &self.named {
            if let Some(theirs) = older.named.get(name) {
                reads_type(name, ours, theirs)?;
            }
        }
        Ok(())
    }
}

/// Whether every value of the type `name` written in the form `theirs` reads back, the same,
/// through `ours`: the same form, except that a choice may have variants `theirs` lacks.
fn reads_type(name: &str, ours: &Stated, theirs: &Stated) -> Result<(), String> {
    match (ours, theirs) {
        (Stated::Choice { variants: ours }, Stated::Choice { variants: theirs }) => {
            for (tag, variant) in theirs {
                match ours.get(tag) {
                    Some(our) if our == variant => {}
                    Some(our) => {
                        return Err(format!("{name}'s variant {tag} is {our:?} here and {variant:?} in the bytes' forms"));
                    }
                    None => return Err(format!("{name} has no variant {tag} here; the bytes' forms have {variant:?}")),
                }
            }
            Ok(())
        }
        (
            Stated::Record { .. } | Stated::Words { .. } | Stated::Choice { .. },
            Stated::Record { .. } | Stated::Words { .. } | Stated::Choice { .. },
        ) => {
            if ours == theirs {
                Ok(())
            } else {
                Err(format!("{name} is {ours:?} here and {theirs:?} in the bytes' forms"))
            }
        }
    }
}

/// The whole of `bytes` as one `T`.
pub fn decode_all<T: Encoded>(bytes: &[u8]) -> Result<T, Malformed> {
    let mut input = Input::new(bytes);
    let value = T::decode(&mut input)?;
    if input.is_empty() {
        Ok(value)
    } else {
        malformed("bytes after the value")
    }
}

fn put_len(len: usize, out: &mut Vec<u8>) {
    // A length of something in memory fits sixty-four bits on every target this builds for.
    u64::try_from(len).expect("a length fits u64").encode(out);
}

fn put_bytes(bytes: &[u8], out: &mut Vec<u8>) {
    put_len(bytes.len(), out);
    out.extend_from_slice(bytes);
}

fn take_bytes<'a>(input: &mut Input<'a>, reading: &'static str) -> Result<&'a [u8], Malformed> {
    let len = input.count(reading)?;
    input.take(len, reading)
}

impl Encoded for u64 {
    fn encode(&self, out: &mut Vec<u8>) {
        let mut rest = *self;
        loop {
            let low = rest.to_le_bytes()[0] & 0x7f;
            rest >>= 7;
            if rest == 0 {
                out.push(low);
                return;
            }
            out.push(low | 0x80);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let mut value = 0u64;
        let mut shift = 0u32;
        loop {
            let byte = input.take(1, "u64")?[0];
            let low = u64::from(byte & 0x7f);
            // The tenth byte holds the one bit left of sixty-four.
            if shift == 63 && low > 1 {
                return malformed("u64");
            }
            value |= low << shift;
            if byte & 0x80 == 0 {
                return Ok(value);
            }
            if shift == 63 {
                return malformed("u64");
            }
            shift += 7;
        }
    }
    fn form(form: &mut Form) {
        form.word("u64");
    }
}

macro_rules! narrower {
    ($($ty:ident),+) => {
        $(
            impl Encoded for $ty {
                fn encode(&self, out: &mut Vec<u8>) {
                    u64::from(*self).encode(out);
                }
                fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
                    match $ty::try_from(u64::decode(input)?) {
                        Ok(value) => Ok(value),
                        Err(_) => malformed(stringify!($ty)),
                    }
                }
                fn form(form: &mut Form) {
                    form.word(stringify!($ty));
                }
            }
        )+
    };
}
narrower!(u16, u32);

impl Encoded for u8 {
    fn encode(&self, out: &mut Vec<u8>) {
        out.push(*self);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(input.take(1, "u8")?[0])
    }
    fn form(form: &mut Form) {
        form.word("u8");
    }
}

impl<const N: usize> Encoded for [u8; N] {
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(input.take(N, "byte array")?.try_into().expect("its length was taken"))
    }
    fn form(form: &mut Form) {
        form.word(&format!("bytes[{N}]"));
    }
}

impl Encoded for usize {
    fn encode(&self, out: &mut Vec<u8>) {
        put_len(*self, out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match usize::try_from(u64::decode(input)?) {
            Ok(value) => Ok(value),
            Err(_) => malformed("usize"),
        }
    }
    fn form(form: &mut Form) {
        form.word("usize");
    }
}

impl Encoded for NonZeroUsize {
    fn encode(&self, out: &mut Vec<u8>) {
        self.get().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match NonZeroUsize::new(usize::decode(input)?) {
            Some(value) => Ok(value),
            None => malformed("NonZeroUsize"),
        }
    }
    fn form(form: &mut Form) {
        form.word("nonzero usize");
    }
}

macro_rules! signed {
    ($($ty:ident),+) => {
        $(
            impl Encoded for $ty {
                fn encode(&self, out: &mut Vec<u8>) {
                    out.extend_from_slice(&self.to_le_bytes());
                }
                fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
                    let bytes = input.take(size_of::<$ty>(), stringify!($ty))?;
                    Ok($ty::from_le_bytes(bytes.try_into().expect("its width was taken")))
                }
                fn form(form: &mut Form) {
                    form.word(concat!(stringify!($ty), " little-endian"));
                }
            }
        )+
    };
}
signed!(i32, i64);

impl Encoded for bool {
    fn encode(&self, out: &mut Vec<u8>) {
        out.push(u8::from(*self));
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match u8::decode(input)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => malformed("bool"),
        }
    }
    fn form(form: &mut Form) {
        form.word("bool");
    }
}

impl Encoded for String {
    fn encode(&self, out: &mut Vec<u8>) {
        put_bytes(self.as_bytes(), out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match std::str::from_utf8(take_bytes(input, "String")?) {
            Ok(text) => Ok(text.to_owned()),
            Err(_) => malformed("String"),
        }
    }
    fn form(form: &mut Form) {
        form.word("string");
    }
}

impl<T: Encoded> Encoded for Vec<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        put_len(self.len(), out);
        for item in self {
            item.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let count = input.count("Vec")?;
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push(T::decode(input)?);
        }
        Ok(items)
    }
    fn form(form: &mut Form) {
        form.word("seq(");
        form.of::<T>();
        form.word(")");
    }
}

impl<T: Encoded> Encoded for Option<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            None => out.push(0),
            Some(value) => {
                out.push(1);
                value.encode(out);
            }
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match u8::decode(input)? {
            0 => Ok(None),
            1 => Ok(Some(T::decode(input)?)),
            _ => malformed("Option"),
        }
    }
    fn form(form: &mut Form) {
        form.word("option(");
        form.of::<T>();
        form.word(")");
    }
}

impl<T: Encoded> Encoded for Box<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        T::encode(self, out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Box::new(T::decode(input)?))
    }
    fn form(form: &mut Form) {
        form.of::<T>();
    }
}

impl<T: Encoded> Encoded for Arc<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        T::encode(self, out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Arc::new(T::decode(input)?))
    }
    fn form(form: &mut Form) {
        form.of::<T>();
    }
}

impl<A: Encoded, B: Encoded> Encoded for (A, B) {
    fn encode(&self, out: &mut Vec<u8>) {
        self.0.encode(out);
        self.1.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok((A::decode(input)?, B::decode(input)?))
    }
    fn form(form: &mut Form) {
        form.word("(");
        form.of::<A>();
        form.word(", ");
        form.of::<B>();
        form.word(")");
    }
}

impl<A: Encoded, B: Encoded, C: Encoded> Encoded for (A, B, C) {
    fn encode(&self, out: &mut Vec<u8>) {
        self.0.encode(out);
        self.1.encode(out);
        self.2.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok((A::decode(input)?, B::decode(input)?, C::decode(input)?))
    }
    fn form(form: &mut Form) {
        form.word("(");
        form.of::<A>();
        form.word(", ");
        form.of::<B>();
        form.word(", ");
        form.of::<C>();
        form.word(")");
    }
}

impl<A: Encoded, B: Encoded, C: Encoded, D: Encoded> Encoded for (A, B, C, D) {
    fn encode(&self, out: &mut Vec<u8>) {
        self.0.encode(out);
        self.1.encode(out);
        self.2.encode(out);
        self.3.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok((A::decode(input)?, B::decode(input)?, C::decode(input)?, D::decode(input)?))
    }
    fn form(form: &mut Form) {
        form.word("(");
        form.of::<A>();
        form.word(", ");
        form.of::<B>();
        form.word(", ");
        form.of::<C>();
        form.word(", ");
        form.of::<D>();
        form.word(")");
    }
}

impl<T: Encoded> Encoded for VecDeque<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        put_len(self.len(), out);
        for item in self {
            item.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Vec::<T>::decode(input)?.into())
    }
    fn form(form: &mut Form) {
        // The bytes of a `Vec` of the same items, in order.
        form.word("seq(");
        form.of::<T>();
        form.word(")");
    }
}

/// A shared sequence: the bytes of a `Vec` of the same items, in order, so sharing a sequence
/// changes no state's bytes.
impl<T: Encoded> Encoded for Arc<[T]> {
    fn encode(&self, out: &mut Vec<u8>) {
        put_len(self.len(), out);
        for item in self.iter() {
            item.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Vec::<T>::decode(input)?.into())
    }
    fn form(form: &mut Form) {
        form.word("seq(");
        form.of::<T>();
        form.word(")");
    }
}

impl<T: Encoded> Encoded for Box<[T]> {
    fn encode(&self, out: &mut Vec<u8>) {
        put_len(self.len(), out);
        for item in self.iter() {
            item.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Vec::<T>::decode(input)?.into_boxed_slice())
    }
    fn form(form: &mut Form) {
        form.word("seq(");
        form.of::<T>();
        form.word(")");
    }
}

/// An array of anything but bytes: its items in order, with no length, as the type fixes it.
macro_rules! array {
    ($($item:ty; $len:literal),+ $(,)?) => {
        $(
            impl Encoded for [$item; $len] {
                fn encode(&self, out: &mut Vec<u8>) {
                    for item in self {
                        item.encode(out);
                    }
                }
                fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
                    let mut items = Vec::with_capacity($len);
                    for _ in 0..$len {
                        items.push(<$item>::decode(input)?);
                    }
                    match <[$item; $len]>::try_from(items) {
                        Ok(array) => Ok(array),
                        Err(_) => malformed("array"),
                    }
                }
                fn form(form: &mut Form) {
                    form.word("[");
                    form.of::<$item>();
                    form.word(concat!("; ", stringify!($len), "]"));
                }
            }
        )+
    };
}
array!(u64; 3, u32; 3, usize; 5, SourceVersion; 2);

impl<K: Encoded + Ord, V: Encoded> Encoded for BTreeMap<K, V> {
    fn encode(&self, out: &mut Vec<u8>) {
        put_len(self.len(), out);
        for (key, value) in self {
            key.encode(out);
            value.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let count = input.count("BTreeMap")?;
        let mut map = BTreeMap::new();
        for _ in 0..count {
            let key = K::decode(input)?;
            // Keys are written in order and once each; anything else is not a map's form.
            if map.last_key_value().is_some_and(|(last, _)| *last >= key) {
                return malformed("BTreeMap");
            }
            map.insert(key, V::decode(input)?);
        }
        Ok(map)
    }
    fn form(form: &mut Form) {
        form.word("map(");
        form.of::<K>();
        form.word(", ");
        form.of::<V>();
        form.word(")");
    }
}

impl<T: Encoded + Ord> Encoded for BTreeSet<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        put_len(self.len(), out);
        for item in self {
            item.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let count = input.count("BTreeSet")?;
        let mut set = BTreeSet::new();
        for _ in 0..count {
            let item = T::decode(input)?;
            if set.last().is_some_and(|last| *last >= item) {
                return malformed("BTreeSet");
            }
            set.insert(item);
        }
        Ok(set)
    }
    fn form(form: &mut Form) {
        form.word("set(");
        form.of::<T>();
        form.word(")");
    }
}

/// A hash map: the bytes of the `BTreeMap` of the same entries, its keys in order, so how a map
/// is held changes no state's bytes.
impl<K: Encoded + Ord + std::hash::Hash, V: Encoded> Encoded for std::collections::HashMap<K, V> {
    fn encode(&self, out: &mut Vec<u8>) {
        let mut entries: Vec<(&K, &V)> = self.iter().collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
        put_len(entries.len(), out);
        for (key, value) in entries {
            key.encode(out);
            value.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(BTreeMap::<K, V>::decode(input)?.into_iter().collect())
    }
    fn form(form: &mut Form) {
        BTreeMap::<K, V>::form(form);
    }
}

/// A hash set: the bytes of the `BTreeSet` of the same items, in order.
impl<T: Encoded + Ord + std::hash::Hash> Encoded for std::collections::HashSet<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        let mut items: Vec<&T> = self.iter().collect();
        items.sort_unstable();
        put_len(items.len(), out);
        for item in items {
            item.encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(BTreeSet::<T>::decode(input)?.into_iter().collect())
    }
    fn form(form: &mut Form) {
        BTreeSet::<T>::form(form);
    }
}

/// A cell of a value that is copied out: the bytes of the value it holds.
impl<T: Encoded + Copy> Encoded for std::cell::Cell<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        self.get().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(std::cell::Cell::new(T::decode(input)?))
    }
    fn form(form: &mut Form) {
        form.of::<T>();
    }
}

/// Shared text: the bytes of a `String` of the same text.
impl Encoded for Arc<str> {
    fn encode(&self, out: &mut Vec<u8>) {
        put_bytes(self.as_bytes(), out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Arc::from(String::decode(input)?))
    }
    fn form(form: &mut Form) {
        String::form(form);
    }
}

/// A half-open range: its start, then its end.
impl<T: Encoded> Encoded for std::ops::Range<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        self.start.encode(out);
        self.end.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let start = T::decode(input)?;
        Ok(start..T::decode(input)?)
    }
    fn form(form: &mut Form) {
        form.word("range(");
        form.of::<T>();
        form.word(")");
    }
}

// ---- `exact`'s types whose fields are its own. Each is read through the one constructor the
// crate gives and written through its accessors, so nothing here can make a value `exact`
// would not.

impl Encoded for Mag {
    fn encode(&self, out: &mut Vec<u8>) {
        let limbs = self.limb_len();
        put_len(limbs, out);
        for index in 0..limbs {
            self.limb_at(index).encode(out);
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let words: Vec<u64> = Encoded::decode(input)?;
        let limbs = words.len();
        let mag = Mag::from_limbs(words);
        // `from_limbs` drops high zero limbs. The writer never wrote one, so a form that has
        // them is not a form of any `Mag`.
        if mag.limb_len() == limbs {
            Ok(mag)
        } else {
            malformed("Mag")
        }
    }
    fn form(form: &mut Form) {
        form.stated(std::any::type_name::<Self>(), |form| {
            form.word("limbs, no high zero limb: ");
            form.of::<Vec<u64>>();
        });
    }
}

impl Encoded for PosMag {
    fn encode(&self, out: &mut Vec<u8>) {
        self.as_mag().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match PosMag::from_mag(Mag::decode(input)?) {
            Some(value) => Ok(value),
            None => malformed("PosMag"),
        }
    }
    fn form(form: &mut Form) {
        form.stated(std::any::type_name::<Self>(), |form| {
            form.word("positive ");
            form.of::<Mag>();
        });
    }
}

impl Encoded for PosQ {
    fn encode(&self, out: &mut Vec<u8>) {
        self.numer().encode(out);
        self.denom().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let numer = PosMag::decode(input)?;
        let denom = PosMag::decode(input)?;
        Ok(PosQ::of(numer, denom))
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("numer", PosMag::form), ("denom", PosMag::form)]);
    }
}

impl Encoded for Text {
    fn encode(&self, out: &mut Vec<u8>) {
        put_bytes(self.bytes(), out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Text::from_bytes(take_bytes(input, "Text")?))
    }
    fn form(form: &mut Form) {
        form.stated(std::any::type_name::<Self>(), bytes_form);
    }
}

impl Encoded for Scoped {
    fn encode(&self, out: &mut Vec<u8>) {
        put_bytes(self.registry(), out);
        put_bytes(self.code(), out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let registry = take_bytes(input, "Scoped")?;
        let code = take_bytes(input, "Scoped")?;
        Ok(Scoped::of(registry, code))
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("registry", bytes_form), ("code", bytes_form)]);
    }
}

macro_rules! name {
    ($($ty:ident),+) => {
        $(
            impl Encoded for $ty {
                fn encode(&self, out: &mut Vec<u8>) {
                    self.id().encode(out);
                }
                fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
                    Ok($ty::of(Scoped::decode(input)?))
                }
                fn form(form: &mut Form) {
                    form.stated(std::any::type_name::<Self>(), |form| form.of::<Scoped>());
                }
            }
        )+
    };
}
name!(Agreement, Asset, Clock, Party, Quantity, Source);

impl Encoded for Digest {
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self.bytes());
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match Digest::from_bytes(input.take(32, "Digest")?) {
            Some(digest) => Ok(digest),
            None => malformed("Digest"),
        }
    }
    fn form(form: &mut Form) {
        form.stated(std::any::type_name::<Self>(), |form| form.word("bytes[32]"));
    }
}

impl Encoded for ByteSpan {
    fn encode(&self, out: &mut Vec<u8>) {
        self.start().encode(out);
        self.stop().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let start = Mag::decode(input)?;
        let stop = Mag::decode(input)?;
        match ByteSpan::of(start, stop) {
            Some(span) => Ok(span),
            None => malformed("ByteSpan"),
        }
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("start", Mag::form), ("stop", Mag::form)]);
    }
}

impl Encoded for Precision {
    fn encode(&self, out: &mut Vec<u8>) {
        self.step_ns().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Precision::of(PosMag::decode(input)?))
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("step_ns", PosMag::form)]);
    }
}

impl Encoded for UtcInstant {
    fn encode(&self, out: &mut Vec<u8>) {
        self.clock().encode(out);
        self.ticks_ns().encode(out);
        self.precision().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let clock = Clock::decode(input)?;
        let ticks_ns = Int::decode(input)?;
        let precision = Precision::decode(input)?;
        Ok(UtcInstant::on(clock, ticks_ns, precision))
    }
    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![("clock", Clock::form), ("ticks_ns", Int::form), ("precision", Precision::form)],
        );
    }
}

impl Encoded for UnitSpec {
    fn encode(&self, out: &mut Vec<u8>) {
        self.numerator().encode(out);
        self.denominator().encode(out);
        self.scale().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let numerator = Dimension::decode(input)?;
        let denominator = Denominator::decode(input)?;
        let scale = PosQ::decode(input)?;
        Ok(UnitSpec::of(numerator, denominator, scale))
    }
    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![("numerator", Dimension::form), ("denominator", Denominator::form), ("scale", PosQ::form)],
        );
    }
}

impl<T: Encoded> Encoded for Opt<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Opt::None => out.push(0),
            Opt::Some { value } => {
                out.push(1);
                value.encode(out);
            }
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        match u8::decode(input)? {
            0 => Ok(Opt::None),
            1 => Ok(Opt::Some {
                value: T::decode(input)?,
            }),
            _ => malformed("Opt"),
        }
    }
    fn form(form: &mut Form) {
        form.word("option(");
        form.of::<T>();
        form.word(")");
    }
}

impl<I: Encoded> Encoded for ScalarExpr<I> {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            ScalarExpr::Const { value } => {
                out.push(0);
                value.encode(out);
            }
            ScalarExpr::Input { name } => {
                out.push(1);
                name.encode(out);
            }
            ScalarExpr::Add { a, b } => {
                out.push(2);
                a.encode(out);
                b.encode(out);
            }
            ScalarExpr::Mul { a, b } => {
                out.push(3);
                a.encode(out);
                b.encode(out);
            }
            ScalarExpr::Neg { a } => {
                out.push(4);
                a.encode(out);
            }
            ScalarExpr::DivOr { a, b, otherwise } => {
                out.push(5);
                a.encode(out);
                b.encode(out);
                otherwise.encode(out);
            }
            ScalarExpr::Least { a, b } => {
                out.push(6);
                a.encode(out);
                b.encode(out);
            }
            ScalarExpr::Greatest { a, b } => {
                out.push(7);
                a.encode(out);
                b.encode(out);
            }
            ScalarExpr::IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => {
                out.push(8);
                a.encode(out);
                b.encode(out);
                when_le.encode(out);
                otherwise.encode(out);
            }
            ScalarExpr::Round { mode, quantum, a } => {
                out.push(9);
                mode.encode(out);
                quantum.encode(out);
                a.encode(out);
            }
        }
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(match u8::decode(input)? {
            0 => ScalarExpr::Const {
                value: Encoded::decode(input)?,
            },
            1 => ScalarExpr::Input {
                name: Encoded::decode(input)?,
            },
            2 => ScalarExpr::Add {
                a: Encoded::decode(input)?,
                b: Encoded::decode(input)?,
            },
            3 => ScalarExpr::Mul {
                a: Encoded::decode(input)?,
                b: Encoded::decode(input)?,
            },
            4 => ScalarExpr::Neg {
                a: Encoded::decode(input)?,
            },
            5 => ScalarExpr::DivOr {
                a: Encoded::decode(input)?,
                b: Encoded::decode(input)?,
                otherwise: Encoded::decode(input)?,
            },
            6 => ScalarExpr::Least {
                a: Encoded::decode(input)?,
                b: Encoded::decode(input)?,
            },
            7 => ScalarExpr::Greatest {
                a: Encoded::decode(input)?,
                b: Encoded::decode(input)?,
            },
            8 => ScalarExpr::IfLe {
                a: Encoded::decode(input)?,
                b: Encoded::decode(input)?,
                when_le: Encoded::decode(input)?,
                otherwise: Encoded::decode(input)?,
            },
            9 => ScalarExpr::Round {
                mode: Encoded::decode(input)?,
                quantum: Encoded::decode(input)?,
                a: Encoded::decode(input)?,
            },
            _ => return malformed("ScalarExpr"),
        })
    }
    fn form(form: &mut Form) {
        form.choice(
            std::any::type_name::<Self>(),
            vec![
                (0, "Const", vec![("value", variant_field(|e: Self| if let ScalarExpr::Const { value } = e { Some(value) } else { None }))]),
                (1, "Input", vec![("name", variant_field(|e: Self| if let ScalarExpr::Input { name } = e { Some(name) } else { None }))]),
                (2, "Add", vec![
                    ("a", variant_field(|e: Self| if let ScalarExpr::Add { a, .. } = e { Some(a) } else { None })),
                    ("b", variant_field(|e: Self| if let ScalarExpr::Add { b, .. } = e { Some(b) } else { None })),
                ]),
                (3, "Mul", vec![
                    ("a", variant_field(|e: Self| if let ScalarExpr::Mul { a, .. } = e { Some(a) } else { None })),
                    ("b", variant_field(|e: Self| if let ScalarExpr::Mul { b, .. } = e { Some(b) } else { None })),
                ]),
                (4, "Neg", vec![("a", variant_field(|e: Self| if let ScalarExpr::Neg { a } = e { Some(a) } else { None }))]),
                (5, "DivOr", vec![
                    ("a", variant_field(|e: Self| if let ScalarExpr::DivOr { a, .. } = e { Some(a) } else { None })),
                    ("b", variant_field(|e: Self| if let ScalarExpr::DivOr { b, .. } = e { Some(b) } else { None })),
                    ("otherwise", variant_field(|e: Self| if let ScalarExpr::DivOr { otherwise, .. } = e { Some(otherwise) } else { None })),
                ]),
                (6, "Least", vec![
                    ("a", variant_field(|e: Self| if let ScalarExpr::Least { a, .. } = e { Some(a) } else { None })),
                    ("b", variant_field(|e: Self| if let ScalarExpr::Least { b, .. } = e { Some(b) } else { None })),
                ]),
                (7, "Greatest", vec![
                    ("a", variant_field(|e: Self| if let ScalarExpr::Greatest { a, .. } = e { Some(a) } else { None })),
                    ("b", variant_field(|e: Self| if let ScalarExpr::Greatest { b, .. } = e { Some(b) } else { None })),
                ]),
                (8, "IfLe", vec![
                    ("a", variant_field(|e: Self| if let ScalarExpr::IfLe { a, .. } = e { Some(a) } else { None })),
                    ("b", variant_field(|e: Self| if let ScalarExpr::IfLe { b, .. } = e { Some(b) } else { None })),
                    ("when_le", variant_field(|e: Self| if let ScalarExpr::IfLe { when_le, .. } = e { Some(when_le) } else { None })),
                    ("otherwise", variant_field(|e: Self| if let ScalarExpr::IfLe { otherwise, .. } = e { Some(otherwise) } else { None })),
                ]),
                (9, "Round", vec![
                    ("mode", variant_field(|e: Self| if let ScalarExpr::Round { mode, .. } = e { Some(mode) } else { None })),
                    ("quantum", variant_field(|e: Self| if let ScalarExpr::Round { quantum, .. } = e { Some(quantum) } else { None })),
                    ("a", variant_field(|e: Self| if let ScalarExpr::Round { a, .. } = e { Some(a) } else { None })),
                ]),
            ],
        );
    }
}

// ---- The statements. A record is its fields in this order; a choice is its tag, then the
// fields of the variant the tag names. A tag is never reused: a variant that is removed leaves
// its number unused.

/// A record's form, stated beside the type in whatever crate or module can see its fields:
/// `encoded_record!(Type { field, field })`. The destructuring is exhaustive, so a field added to
/// the type and not stated stops the build here.
#[doc(hidden)]
#[macro_export]
macro_rules! encoded_record {
    ($ty:ident { $($field:ident),* $(,)? $(; derived $($derived:ident),+)? }) => {
        impl $crate::encoding::Encoded for $ty {
            fn encode(&self, out: &mut ::std::vec::Vec<u8>) {
                let $ty { $($field,)* $($($derived: _,)+)? } = self;
                $($crate::encoding::Encoded::encode($field, out);)*
            }
            fn decode(
                input: &mut $crate::encoding::Input<'_>,
            ) -> ::std::result::Result<Self, $crate::encoding::Malformed> {
                ::std::result::Result::Ok($ty { $($field: $crate::encoding::Encoded::decode(input)?,)* $($($derived: ::std::default::Default::default(),)+)? })
            }
            fn form(form: &mut $crate::encoding::Form) {
                form.record(
                    ::std::any::type_name::<$ty>(),
                    ::std::vec![$((stringify!($field), $crate::encoding::field(|value: $ty| value.$field))),*],
                );
            }
        }
    };
}

/// A choice's form: `encoded_choice!(Type { 0 => Unit, 1 => Tuple(f0), 2 => Named { a, b }, })`.
/// The match is exhaustive, so a variant added and not stated stops the build here.
#[doc(hidden)]
#[macro_export]
macro_rules! encoded_choice {
    ($ty:ident { $($body:tt)* }) => {
        impl $crate::encoding::Encoded for $ty {
            fn encode(&self, out: &mut ::std::vec::Vec<u8>) {
                $crate::encoded_choice!(@encode $ty, self, out, [] $($body)*)
            }
            fn decode(
                input: &mut $crate::encoding::Input<'_>,
            ) -> ::std::result::Result<Self, $crate::encoding::Malformed> {
                let tag = <u8 as $crate::encoding::Encoded>::decode(input)?;
                $crate::encoded_choice!(@decode $ty, tag, input, [] $($body)*)
            }
            fn form(form: &mut $crate::encoding::Form) {
                form.choice(::std::any::type_name::<$ty>(), $crate::encoded_choice!(@form $ty, [] $($body)*));
            }
        }
    };
    (@form $ty:ident, [$($arms:tt)*]) => {
        ::std::vec![$($arms)*]
    };
    (@form $ty:ident, [$($arms:tt)*] $tag:literal => $variant:ident, $($rest:tt)*) => {
        $crate::encoded_choice!(@form $ty, [$($arms)* ($tag, stringify!($variant), ::std::vec::Vec::new()),] $($rest)*)
    };
    (@form $ty:ident, [$($arms:tt)*] $tag:literal => $variant:ident ( $($field:ident),* ), $($rest:tt)*) => {
        $crate::encoded_choice!(@form $ty, [$($arms)* (
            $tag,
            stringify!($variant),
            $crate::encoding::tuple_fields(&[$(stringify!($field)),*], |value: $ty| {
                if let $ty::$variant($($field),*) = value {
                    ::std::option::Option::Some(($($field,)*))
                } else {
                    ::std::option::Option::None
                }
            }),
        ),] $($rest)*)
    };
    (@form $ty:ident, [$($arms:tt)*] $tag:literal => $variant:ident { $($field:ident),* }, $($rest:tt)*) => {
        $crate::encoded_choice!(@form $ty, [$($arms)* (
            $tag,
            stringify!($variant),
            ::std::vec![$((
                stringify!($field),
                $crate::encoding::variant_field(|value: $ty| {
                    if let $ty::$variant { $field, .. } = value {
                        ::std::option::Option::Some($field)
                    } else {
                        ::std::option::Option::None
                    }
                }),
            )),*],
        ),] $($rest)*)
    };
    (@encode $ty:ident, $me:tt, $out:ident, [$($arms:tt)*]) => {
        match $me { $($arms)* }
    };
    (@encode $ty:ident, $me:tt, $out:ident, [$($arms:tt)*] $tag:literal => $variant:ident, $($rest:tt)*) => {
        $crate::encoded_choice!(@encode $ty, $me, $out, [$($arms)* $ty::$variant => $out.push($tag),] $($rest)*)
    };
    (@encode $ty:ident, $me:tt, $out:ident, [$($arms:tt)*] $tag:literal => $variant:ident ( $($field:ident),* ), $($rest:tt)*) => {
        $crate::encoded_choice!(@encode $ty, $me, $out, [$($arms)* $ty::$variant($($field),*) => {
            $out.push($tag);
            $($crate::encoding::Encoded::encode($field, $out);)*
        }] $($rest)*)
    };
    (@encode $ty:ident, $me:tt, $out:ident, [$($arms:tt)*] $tag:literal => $variant:ident { $($field:ident),* }, $($rest:tt)*) => {
        $crate::encoded_choice!(@encode $ty, $me, $out, [$($arms)* $ty::$variant { $($field),* } => {
            $out.push($tag);
            $($crate::encoding::Encoded::encode($field, $out);)*
        }] $($rest)*)
    };
    (@decode $ty:ident, $tag_read:ident, $input:ident, [$($arms:tt)*]) => {
        match $tag_read {
            $($arms)*
            _ => $crate::encoding::malformed(stringify!($ty)),
        }
    };
    (@decode $ty:ident, $tag_read:ident, $input:ident, [$($arms:tt)*] $tag:literal => $variant:ident, $($rest:tt)*) => {
        $crate::encoded_choice!(@decode $ty, $tag_read, $input, [$($arms)* $tag => ::std::result::Result::Ok($ty::$variant),] $($rest)*)
    };
    (@decode $ty:ident, $tag_read:ident, $input:ident, [$($arms:tt)*] $tag:literal => $variant:ident ( $($field:ident),* ), $($rest:tt)*) => {
        $crate::encoded_choice!(@decode $ty, $tag_read, $input, [$($arms)* $tag => {
            $(let $field = $crate::encoding::Encoded::decode($input)?;)*
            ::std::result::Result::Ok($ty::$variant($($field),*))
        }] $($rest)*)
    };
    (@decode $ty:ident, $tag_read:ident, $input:ident, [$($arms:tt)*] $tag:literal => $variant:ident { $($field:ident),* }, $($rest:tt)*) => {
        $crate::encoded_choice!(@decode $ty, $tag_read, $input, [$($arms)* $tag => {
            $(let $field = $crate::encoding::Encoded::decode($input)?;)*
            ::std::result::Result::Ok($ty::$variant { $($field),* })
        }] $($rest)*)
    };
}

macro_rules! record {
    ($($statement:tt)*) => { $crate::encoded_record!($($statement)*); };
}
pub(crate) use record;

macro_rules! choice {
    ($($statement:tt)*) => { $crate::encoded_choice!($($statement)*); };
}
pub(crate) use choice;

record!(Forms { roots, named });
choice!(Stated {
    0 => Record { fields },
    1 => Choice { variants },
    2 => Words { words },
});
record!(Transition { cut, stamp, ops });
record!(Bulletin { version, product, office, heading, issued, issue_label, seq, text, boundaries });
record!(Stamp { wall_ns, monotonic_ns });
record!(DecisionRef { menu, alternative, chain, cut });
choice!(GuardSource {
    0 => Book { origin, listing },
    1 => Stream { party, quantity },
});
record!(QuoteGuard { source, low, high });
record!(SemanticGuard { declarations, open_listings, sources, valid_until_ns, sem_gens });
// One field order defines both the canonical record and the fragments
// custody can encode independently before and after a crossing.
macro_rules! staged_record {
    ($ty:ident { $($part:ident($($field:ident),+)),+ $(,)? }) => {
        record!($ty { $($($field),+),+ });
        impl $ty {
            $(pub fn $part(&self, out: &mut Vec<u8>) {
                $(self.$field.encode(out);)+
            })+
        }
    };
}

staged_record!(MarketRead {
    encode_source(source, stream_label, run, slot),
    encode_sequence(cell_sequence),
    encode_binding(epoch, stream_id, generation, version),
    encode_publication(cut, stamp, valid_ns),
    encode_age(max_age_ns),
});
record!(ContingentParent {
    client_order_id,
    origin,
    account,
    parent_quantity,
    child_lot
});
record!(Exercise { request, reads });
staged_record!(OrderRequest {
    encode_action(client_order_id, origin, account, act),
    encode_deadline(deadline_monotonic_ns),
    encode_authority(decision, guards, contingent, semantic),
});
choice!(Act {
    0 => Enter { listing, intent, quantity, limit, immediate, post_only },
    1 => Cancel { client_order_id },
    2 => RfqQuote { rfq_id, rfq_cut, observed, listing, yes_bid, no_bid, rest_remainder },
});
choice!(Op {
    0 => Advance,
    1 => Apply { event, sequenced, sending_wall_ns },
    2 => RetireSubscription { origin, stream_id, listing, extent },
    3 => RetireStreamBooks { origin, stream_id },
    4 => RetireSessionBooks,
    5 => DesignateAccount { origin, account },
    6 => Observation(f0),
    7 => DecisionReceipt { valuation },
    8 => OrderEntered { key, listing, side, intent, immediate, post_only, limit, quantity, decision },
    9 => LiquidityReservation { key, reservation, exercises },
    10 => BindEntry { key, id, request, reply },
    11 => RetireKeeperStream { origin, stream },
    12 => KeeperDelivery(f0),
    14 => HistoryRevision { stream, id, sources },
    15 => PinListing { agreement, held },
    16 => OpenSet { origin, channel, path, stated, completes },
    17 => CatalogRetention { proof },
    18 => HistoryCoverage { origin, through, pins },
});
choice!(Event {
    0 => ListingDeclared { listing, constituting_source, params, legs },
    1 => AgreementTerms { agreement, params },
    2 => AccountTerms { replace_scope, origin, account, scope, params },
    3 => AccountLifecycle { origin, account, target, kind, detail, effective_at },
    4 => VenueTermDeclared(f0),
    5 => BookSnapshot { origin, stream_id, listing, extent, bids, asks, sequence },
    6 => BookUpdates { origin, stream_id, listing, updates, sequence },
    7 => TradePrint { origin, listing, side, price, qty, trade_id, event_ts, sending_ts },
    8 => RfqSignal { origin, listing, rfq_id, action, side, qty, price, details },
    9 => Determination { listing, value, unit, basis, label, preliminary, stated_underlying },
    10 => SettlementFinalized { listing },
    11 => StreamTick { party, quantity, stream_label, value, unit, valid_at },
    12 => OfficialRelease { party, quantity, period, value, unit, revision_seq, published_at, valid_at },
    13 => LifecycleSignal { origin, target, kind, detail, effective_at },
    14 => ClockReading { authority, server_utc, offset_ns, uncertainty_ns },
    15 => BalanceAttested { origin, account, asset, total_cash, available, hold, net_liquidation, as_of, includes, params },
    16 => PositionAttested { origin, account, asset, listing, qty, basis, realized_pnl, unrealized_pnl },
    17 => CashPosting { origin, account, asset, posting_id, amount, kind, effective_at, order },
    18 => AccountEvidence { origin, account, asset, fact },
    19 => PositionEvidence { origin, account, fact },
    21 => Fill { origin, account, asset, listing, order_id, trade_id, side, intent, price, qty, fee },
    22 => OrderState { origin, account, asset, listing, order_id, client_order_id, side, intent, limit, qty, filled, terminal, status },
    23 => SourceServed { source, digest, version_tag, published_at, effective_at, supersedes, content_type, body, body_len, body_stored },
    24 => AccountSourceServed { origin, account, source, digest, body, body_len, body_stored },
    25 => SourceUnavailable { source, status_code, detail, observed_utc },
    26 => Maintenance { origin, active },
    27 => WordStated { acting },
    28 => OrderSubmitted { client_order_id, origin, account, asset, worst_debit, worst_loss, order_intent, listing, body_sha256, body_bytes, governing_term_sources },
    29 => OrderDispatched { client_order_id, origin, account, outcome },
    30 => ForecastIssued { cut, model_training_cut, listing, probabilities },
});
choice!(BookExtent {
    0 => Full,
    1 => Top,
});
record!(Observation { series, aliases, fields, value, literal, status, official, numeric, scale, published_at, valid_at, revision_seq, supersedes, seq, stamp });
choice!(Q {
    0 => Zero,
    1 => Of { sign, size },
});
record!(RecordedLiquidityReservation { cut, uses, solicitation });
record!(SourceVersion { source, digest });
record!(FixingRounding { places, mode });
choice!(NearestRule {
    0 => HalfUp,
    1 => HalfEven,
    2 => TieOpen,
});
choice!(SourceResolution {
    0 => Active { version, record, has_body, revision_count },
    1 => NormativeConflict { competing },
    2 => Unavailable { status_code, detail },
    3 => Unacquired,
});
record!(Delivery { origin, account, report });
record!(Param { quantity, value });
record!(Leg { instrument, sign, ratio });
choice!(PostingOrder {
    0 => Numbered { stream, number },
    1 => Chained { before, after },
});
choice!(LifecycleKind {
    0 => Created,
    1 => Activated,
    2 => Halted,
    3 => Resumed,
    4 => Closed,
    5 => Finalized,
    6 => CorporateAction,
});
record!(VenueTermRecord { id, origin, effective_from, effective_until, provenance, why, scope, rule });
record!(BookLevel { price, qty });
record!(LevelUpdate { side, price, qty, op });
choice!(Side {
    0 => Buy,
    1 => Sell,
});
choice!(RfqAction {
    0 => Created,
    1 => Deleted,
    2 => QuoteCreated,
    3 => QuoteAccepted,
    4 => QuoteExecuted,
    5 => QuoteConfirmed,
    6 => QuoteDeleted,
});
record!(RfqDetails { quote_id, tick_size, confirmation_deadline, execution_deadline, batch_id, batch_child_index, collection_id, allowed_leg_misses, legs, target_cost, target_cost_excludes_fees, yes_bid, yes_qty, no_bid, no_qty, order_id, requester_order_id, client_order_id, native_ts, sending_ts, subaccount });
record!(Determination { listing, least, most, sum });
choice!(FixBasis {
    0 => Nominal,
    1 => Fallback,
    2 => Review,
});
record!(PositionBasis { principal, average_cost, entry_price, position_fee_cost, fees_paid });
record!(StatedValue { text, value });
choice!(AccountFact {
    0 => Recourse { origin, account, asset },
    1 => PhysicalFill { trade_id, base, quote_sized },
    2 => WalletLeg { posting_id, leg },
    3 => AttestationSource { source },
    4 => PostingInputs { posting },
    5 => OrderFeeInputs(f0),
    6 => ExecutionPosting { order_id, trade_id, posting_id },
    7 => SeparateCommission { trade_id, posting_id },
    8 => OrderAddress { order_id, api_client, address },
    9 => OccurrenceSource { occurrence_id, source, record_id },
    11 => Occurrence { occurrence },
    12 => PostingTerm { term, source },
    13 => PostingCause { posting_id, occurrence_id, term_id, order_id },
    14 => OrderCancellation { order_id, client_order_id, canceled_quantity, effective_at, source },
    15 => OrderPostingClosure { client_order_id, posting_ids, remaining_debit },
    16 => SettlementClaim(f0),
    17 => HeldOrder { client_order_id, order_id, order_intent, listing, qty, adopted_filled, limit, worst_debit, worst_loss },
});
choice!(PositionFact {
    0 => AbsentFromInventory { listing, inventory_source, source_cut, source_stamp },
    1 => PostingInputs { posting },
    2 => OccurrenceSource { occurrence_id, source, record_id },
    3 => Posting { listing, posting_id, quantity },
    4 => Attestation { listing, quantity },
    5 => Inventory { attestations },
    6 => WholeInventory { listings },
    7 => Occurrence { occurrence },
    8 => PostingTerm { term, source },
    9 => PostingCause { listing, posting_id, occurrence_id, term_id },
});
choice!(OrderIntent {
    0 => BuyLong,
    1 => SellLong,
    2 => BuyShort,
    3 => SellShort,
});
choice!(DispatchOutcome {
    0 => PreSendRefused,
    1 => Accepted,
    2 => VenueRejected,
    3 => WireUncertain,
});
record!(Series { party, quantity, subject, period, unit });
record!(Passage { version, span });
choice!(Sign {
    0 => Pos,
    1 => Neg,
});
record!(RecordedRouteUse { native, resource, observation, quantity, mirror_term });
choice!(Report {
    0 => Managed(f0),
    1 => Summary { asset, summary },
    2 => SummaryUpdate { asset, stream, id, row },
    3 => Positions(f0),
    4 => Preview(f0),
    5 => Executions(f0),
});
choice!(ParamValue {
    0 => Scalar { value },
    1 => Instant { value },
    2 => Asset { asset },
    3 => Quantity { quantity },
    4 => Flag { value },
    5 => Legs { items },
    6 => Agreement { agreement },
    7 => Source { source },
    8 => Inline { source, text },
});
choice!(Int {
    0 => Zero,
    1 => Of { sign, mag },
});
record!(TermCitation { version, file, from, through, cells });
record!(TermScope { role, when });
choice!(VenueTermRule {
    0 => PostingFormula(f0),
    1 => FeeFormula(f0),
    2 => OrderFeeFold(f0),
    3 => Rebate(f0),
    4 => BalancePrecision { asset, quantum },
    5 => LeastFill { quantum },
    6 => PriceTick { quantum },
    7 => TradingClose { field, fixing_underlier },
    8 => ContractSpec(f0),
    9 => OrderEndpoints(f0),
    10 => RateQuota(f0),
    11 => SharedBookMirror(f0),
    12 => CashHistoryStreams(f0),
    13 => FeedManifest(f0),
    14 => CapitalEnvironment(f0),
    15 => TransferEndpoint(f0),
    16 => RestingReward(f0),
    17 => ConversionEndpoint(f0),
});
choice!(LevelOp {
    0 => AddDelta,
    1 => SetLevel,
});
record!(RfqLegSelection { event_id, market_id, listing, side, yes_settlement_value });
record!(Code { registry, code });
choice!(Dimension {
    0 => Asset { asset },
    1 => Nanoseconds,
    2 => Ratio,
    3 => Probability,
    4 => Count,
});
choice!(Denominator {
    0 => One,
    1 => Of { dimension },
});
record!(WalletLeg { order_id, listing, side, price, commission });
record!(PostingInputs { occurrence_id, record_id, posting_id, kind, listing, inputs, effective_at, order_id });
record!(OrderFeeInputs { occurrence_id, record_id, posting_id, order_id, listing, role, context, quantity, yes_price, outlay_price, cumulative_quantity, cumulative_fee, effective_at });
record!(OccurrenceSource { source, record_id, first_received_cut });
record!(Occurrence { id, inputs });
record!(PostingTerm { id, input_count, expression });
record!(SettlementClaimInput { occurrence_id, record_id, posting_id, listing, before_quantity, after_quantity, yes_payout, no_payout, resolution_side, effective_at, stated_cash_amount });
record!(NativeRouteKey { origin, listing, side, price });
record!(SharedResourceKey { origin, canonical_listing, canonical_side, canonical_price });
record!(BookObservation { origin, listing, stream_id, epoch, cut, sequence });
record!(Managed { stream, began, run_id, source });
record!(Summary { window, total, available, net_liquidation, fields });
record!(Record { seq, stamp, digest });
record!(Positions { window, rows });
record!(Preview { window, listing, contract, exchange, asset, side, quantity, limit, tif, initial, maintenance, equity_with_loan, fee, fee_currency });
record!(Executions { window, days, rows });
record!(CellRange { sheet, from, through });
choice!(TermRole {
    0 => Taker,
    1 => Maker,
});
record!(TermCondition { term, values });
record!(PostingFormulaSpec { posting_kind, inputs, expression });
choice!(FeeFormulaSpec {
    0 => Zero,
    1 => Quadratic { rate, trade_rounding },
    2 => Notional { rate, rounding, quantum },
    3 => PerContract { rate, rounding, quantum },
    4 => MinTicketPerContract { rate, min_fee, rounding, quantum },
    5 => MinTicketNotional { rate, min_fee, rounding, quantum },
    6 => FlatTicket { fee },
    7 => Sum { parts, rounding },
});
choice!(OrderFeeFoldSpec {
    0 => PerFill,
    1 => CumulativeCap { rounding, quantum, empirical_buy_per_price_level },
    2 => FeeAccumulator,
    3 => PerFillNetted,
});
record!(RebateSpec { rate, rounding, quantum, timing });
record!(ContractSpecRule { is_binary, full_payout, settlement_currency, trading_close, answer_side, contract_size, short_unbounded, admits_sell, exchange, measured });
record!(OrderEndpointConfig { transport, default_host, ack_channel, idempotency_body_keys, reply_order_id_path, endpoints });
record!(RateQuotaSpec { permits_per_sec, burst, cancel_reserve });
record!(SharedBookMirrorRule { canonical_suffix, mirror_suffix, full_payout });
record!(CashHistorySpec { balance_stream, history_streams, unfiltered_paths, position_inventory_stream });
record!(FeedManifestSpec { unauthenticated_ws_messages_per_sec, rest_host, public_rest_host, poll_interval_secs, rest_endpoints, ws_streams, brokerage_session, governing_roots, ntp_servers });
record!(AccountRoute { listings, subaccount });
record!(AccountRole { registry, code, field, value });
record!(CapitalEnvironmentSpec { statement_entity, hosts, domain, account_routes });
record!(Window { run_id, began, stream, roster, request, id, end });
choice!(RateSource {
    0 => Const(f0),
    1 => ListingParam(f0),
    2 => ListingParamScaled { param, factor },
    3 => AccountParam(f0),
    4 => AccountListingParam { scope, param },
});
choice!(Rounding {
    0 => Down,
    1 => Up,
    2 => HalfUp,
    3 => HalfEven,
});
choice!(RebateTiming {
    0 => InArrearsDaily,
    1 => AtFill,
});
record!(ExchangeRule { base, fee, quote_increment });
record!(MeasurementRule { observation, threshold, unit_registry, domain, scale, shape, payment_business_days, delayed, determination, further });
record!(FurtherLeg { threshold, shape });
record!(ObservationTerm { series, provenance, operators });
record!(PublishedSeries { publisher, id });
choice!(SeriesBound {
    0 => Stated(f0),
    1 => FromListing { publisher, parameter },
});
record!(DeclaredOperator { op, params, provenance });
choice!(Bound {
    0 => Value(f0),
    1 => FromListing(f0),
    2 => Checked { parameter, expected },
    3 => Cited { parameter, source },
});
choice!(OrderTransport {
    0 => Http1Tls,
    1 => TwsProto,
});
record!(QuoteForm { solicitation, receipt, long_bid, short_bid, rest, post_only, requires_post_only, subaccount, leg_misses, short_as_ask, cash_at_limit, decimals });
record!(OrderEndpointRule { method, path, is_cancel, allowed_query_keys, cancel, quote });
record!(CancelForm { query, body });
record!(RestingRewardSpec { program_registry, applies, market, asset, reward, start, end, period_kind, period_ends, period_starts, event_start, target_size, discount_factor, max_spread, max_reward_per_account, snapshot_seconds, anchor_share_of_target, both_sides, side_share, minimum_payout, credited_within_business_days });
choice!(PeriodEnd {
    0 => LocalMidnight { zone },
    1 => BeforeEventStart { seconds },
    2 => Settlement,
});
choice!(PeriodStart {
    0 => LocalMidnight { zone },
    1 => BeforeEventStart { seconds },
});
record!(ConversionEndpointSpec { pairs, quote_path, trade_path, source_field, target_field, amount_field, scope_registry, quote_status, quote_channel, commit_channel, status_channel });
record!(TransferEndpointSpec { method, path, scope_registry, body, amount_per_unit, asset, reply_channel, history_stream });
record!(CancelQuery { key, value });
choice!(CancelValue {
    0 => Literal(f0),
    1 => OrderId,
    2 => Listing,
});
record!(TimeWindowQuery { parameter, lookback_s, initial_lookback_s });
record!(RestEndpointSpec { channel, path, key_query, time_window, host_kind, require_auth, auth_only, priority, pagination, every_n_cycles, phase_offset, accept_statuses, extract_governing_urls, extract_symbols, extract_wallet_uuids, live_rate_limit_path, live_rate_limit_divisor, dedup_unchanged, dedicated_quota, states_whole_set });
record!(WsStreamSpec { channel, default_hosts, server_override_key, path, subprotocol, auth_mode, shards, chunk_size, max_symbols_per_connection, max_subs_per_connection, subscribe, symbols_expiring_within_secs, symbol_source, uses_discovered_symbols, wait_for_symbols });
record!(BrokerageSessionSpec { channel, max_depth_subs, max_top_subs, market_data_type, account_summary_tags, execution_lookback_days, refresh_interval_secs, discovery_queries });
record!(GoverningRootSpec { name, kind, every_n_cycles, min_interval_ms });
record!(NtpServerSpec { channel, host });
choice!(UnderlyingDomain {
    0 => NonNegative,
    1 => FullLine,
});
record!(Shape { below_slope, below, at_knot, above, above_slope });
record!(KeyQuery { parameter, batch_size, repeat_parameter, inputs, lifecycle });
choice!(RestHostKind {
    0 => Primary,
    1 => Public,
});
choice!(FeedPriority {
    0 => LiveDiscovery,
    1 => HistoryBackfill,
});
choice!(PaginationSpec {
    0 => Single,
    1 => Cursor { cursor_param, cursor_field, limit, eof_field, has_next_field, end_cursor, full_walk_once, stamp_complete },
    2 => Offset { limit, array_field, full_walk_once },
    3 => PageToken { token_param, token_field },
    4 => PerAccountWallet { path_template, cursor_param, cursor_path, limit, stamp_complete },
});
choice!(SymbolExtractSpec {
    0 => NestedEventMarkets { events_field, markets_field, symbol_field },
    1 => OnlineProducts { array_field, symbol_field, status_field, online_value, disabled_field, allowed_quotes, expiry },
});
choice!(WsAuthMode {
    0 => None,
    1 => OptionalHeader,
    2 => RequiredHeader,
    3 => PerMessageJwt,
    4 => RequiredPerMessageJwt,
});
record!(WsSubscribe { connect, fixed_topics, symbols, symbol_topics, symbols_need_auth, remove, numbered, refused, keepalive });
record!(WsNumbered { id, kind, opened, opened_channel, opened_number, amended, amended_number, roster });
record!(ContractDiscoveryQuery { symbol, sec_type, exchange, currency, right, expand_options, canonical_suffix_filter, subscribe_depth, subscribe_top, whatif_preview, whatif_bag_spread });
choice!(GoverningRootKind {
    0 => DailyDocuments { url_template, first_unix_day },
    1 => JsonIndex { index_url, entries, link, continuation, document_prefix },
    2 => S3ListV2 { bucket_host, prefix, allowed_suffixes },
    3 => HtmlIndex { index_url, allowed_hosts, allowed_path_prefixes, attachment_path_prefixes, max_depth },
});
record!(KeyPair { nested_array, object_path, prefix_field, strip_prefix, value_field, separator, exclude_prefixes });
record!(KeyRows { channel, array, fields, pair });
choice!(LifecycleQuery {
    0 => Parent { message, field },
    1 => Symbol { unlisted_only },
});
choice!(Offset {
    0 => Universal,
    1 => Ahead { hours, minutes },
    2 => Behind { hours, minutes },
});

#[cfg(test)]
mod tests {
    use super::*;

    fn round<T: Encoded + PartialEq>(value: &T) -> bool {
        let mut bytes = Vec::new();
        value.encode(&mut bytes);
        matches!(decode_all::<T>(&bytes), Ok(back) if back == *value)
    }

    #[test]
    fn integers_come_back_equal_at_every_width_of_their_form() {
        for value in [0u64, 1, 127, 128, 16_383, 16_384, u64::from(u32::MAX), u64::MAX - 1, u64::MAX] {
            assert!(round(&value));
        }
        assert!(round(&i64::MIN) && round(&i64::MAX) && round(&-1i64));
        assert!(round(&u32::MAX) && round(&u16::MAX) && round(&usize::MAX));
    }

    #[test]
    fn a_form_that_is_not_the_types_is_refused_and_nothing_past_its_end_is_read() {
        // Eleven continuation bytes are no u64.
        assert!(decode_all::<u64>(&[0xff; 11]).is_err());
        // The tenth byte carries one bit; two is a sixty-fifth.
        assert!(decode_all::<u64>(&[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02]).is_err());
        // A u16 that does not fit, a bool that is neither, a string that is not UTF-8.
        assert!(decode_all::<u16>(&[0x80, 0x80, 0x04]).is_err());
        assert!(decode_all::<bool>(&[2]).is_err());
        assert!(decode_all::<String>(&[1, 0xff]).is_err());
        // A length that claims more than the bytes that remain, refused before it is allocated.
        assert!(decode_all::<Vec<u64>>(&[0xff, 0xff, 0xff, 0xff, 0x0f]).is_err());
        // A whole value followed by a byte nobody asked for.
        assert!(decode_all::<bool>(&[1, 0]).is_err());
        // A tag no variant has.
        assert!(decode_all::<Op>(&[200]).is_err());
        // A map whose keys are out of order is not a map's form.
        assert!(decode_all::<BTreeMap<u64, u64>>(&[2, 5, 0, 4, 0]).is_err());
    }

    /// A record that holds itself, stated as every record is.
    struct Probe {
        count: u64,
        label: String,
        inner: Option<Vec<Probe>>,
    }
    record!(Probe { count, label, inner });

    #[test]
    fn a_statement_states_each_fields_type_and_a_type_that_holds_itself_is_named() {
        let forms = Forms::of(&[Probe::form]);
        let name = std::any::type_name::<Probe>();
        assert_eq!(forms.roots, vec![name.to_owned()]);
        assert_eq!(forms.named.len(), 1);
        assert_eq!(
            forms.named.get(name),
            Some(&Stated::Record {
                fields: vec![
                    ("count".to_owned(), "u64".to_owned()),
                    ("label".to_owned(), "string".to_owned()),
                    ("inner".to_owned(), format!("option(seq({name}))")),
                ],
            })
        );
    }

    #[test]
    fn forms_read_what_they_read_and_name_what_they_do_not() {
        let ours = Forms::of(&[Transition::form]);
        assert!(ours == Forms::of(&[Transition::form]) && ours.identity() == Forms::of(&[Transition::form]).identity());
        let mut bytes = Vec::new();
        ours.encode(&mut bytes);
        assert!(matches!(decode_all::<Forms>(&bytes), Ok(back) if back == ours));
        let op = std::any::type_name::<Op>();
        assert!(matches!(ours.named.get(op), Some(Stated::Choice { variants }) if variants.contains_key(&14)));

        // Bytes written by a build whose choice had a variant fewer read here; bytes written here
        // do not read there, and the variant is named.
        let mut fewer = ours.clone();
        if let Some(Stated::Choice { variants }) = fewer.named.get_mut(op) {
            variants.remove(&14);
        }
        assert!(ours.reads(&fewer).is_ok());
        assert!(fewer.reads(&ours).is_err_and(|why| why.split_whitespace().any(|word| word == "14")));
        assert!(fewer.identity() != ours.identity());

        // A field whose type changed under the same name is refused, with its type named.
        let stamp = std::any::type_name::<Stamp>();
        let mut changed = ours.clone();
        if let Some(Stated::Record { fields }) = changed.named.get_mut(stamp) {
            fields[0].1 = "string".to_owned();
        }
        assert!(ours.reads(&changed).is_err_and(|why| why.split_whitespace().next() == Some(stamp)));
        assert!(changed.reads(&ours).is_err());
    }

    #[test]
    fn a_reader_of_some_roots_reads_a_writer_whose_other_roots_changed() {
        // The writer states two roots; the reader reads one of them.
        let writer = Forms::of(&[Transition::form, Probe::form]);
        let reader = Forms::of(&[Transition::form]);
        assert!(reader.reads_roots(&writer).is_ok());

        // The writer's other root changed: read by a reader of the first root, refused by a
        // reader of both, with the type named.
        let probe = std::any::type_name::<Probe>();
        assert!(!reader.named.contains_key(probe));
        let mut other = writer.clone();
        match other.named.get_mut(probe) {
            Some(Stated::Record { fields }) => fields.reverse(),
            found => panic!("{probe} is not a record: {found:?}"),
        }
        assert!(reader.reads_roots(&other).is_ok());
        assert!(writer.reads(&other).is_err_and(|why| why.split_whitespace().next() == Some(probe)));
        assert!(writer.reads_roots(&other).is_err_and(|why| why.split_whitespace().next() == Some(probe)));

        // A type within the reader's root changed: refused, with the type named.
        let stamp = std::any::type_name::<Stamp>();
        let mut within = writer.clone();
        match within.named.get_mut(stamp) {
            Some(Stated::Record { fields }) => fields[0].1 = "string".to_owned(),
            found => panic!("{stamp} is not a record: {found:?}"),
        }
        assert!(reader.reads_roots(&within).is_err_and(|why| why.split_whitespace().next() == Some(stamp)));

        // Within the reader's root a choice may have fewer variants in the writer, not more.
        let op = std::any::type_name::<Op>();
        let mut fewer = writer.clone();
        let mut reader_fewer = reader.clone();
        for forms in [&mut fewer, &mut reader_fewer] {
            match forms.named.get_mut(op) {
                Some(Stated::Choice { variants }) => assert!(variants.remove(&14).is_some()),
                found => panic!("{op} is not a choice: {found:?}"),
            }
        }
        assert!(reader.reads_roots(&fewer).is_ok());
        assert!(reader_fewer.reads_roots(&writer).is_err_and(|why| why.split_whitespace().any(|word| word == "14")));

        // A writer that does not state the reader's root.
        let probe_only = Forms::of(&[Probe::form]);
        assert!(reader.reads_roots(&probe_only).is_err());
    }

    #[test]
    fn exact_numbers_come_back_equal_through_their_own_constructors() {
        let wide = Mag::from_limbs(vec![7, 0, 9]);
        assert!(round(&wide) && round(&Mag::zero()) && round(&Mag::from_u64(u64::MAX)));
        // A high zero limb is not a form the writer makes.
        assert!(decode_all::<Mag>(&[2, 7, 0]).is_err());
        let third = PosQ::of(PosMag::one(), PosMag::from_u64(3).expect("three is positive"));
        assert!(round(&third));
        assert!(round(&Q::Of { sign: Sign::Neg, size: third }) && round(&Q::Zero));
        assert!(decode_all::<PosMag>(&[0]).is_err());
    }

    #[test]
    fn a_transition_comes_back_equal() {
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXTEST-26"));
        let transition = Transition {
            cut: 41,
            stamp: Stamp { wall_ns: 1_797_000_000_000_000_000, monotonic_ns: 77 },
            ops: vec![
                Op::Advance,
                Op::Apply {
                    event: Event::SettlementFinalized { listing: listing.clone() },
                    sequenced: true,
                    sending_wall_ns: Some(1_797_000_000_000_000_001),
                },
                Op::RetireStreamBooks { origin: "kalshi".to_owned(), stream_id: 9 },
                Op::OrderEntered {
                    key: ("kalshi".to_owned(), "acct".to_owned(), "order-1".to_owned()),
                    listing: Some(listing.clone()),
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    immediate: false,
                    post_only: true,
                    limit: Q::Zero,
                    quantity: Mag::from_u64(3).difference(&Mag::zero()).to_q(),
                    decision: Some(DecisionRef {
                        menu: [7; 32],
                        alternative: 1,
                        chain: [9; 32],
                        cut: 39,
                    }),
                },
            ],
        };
        assert!(round(&transition));
    }

    #[test]
    fn an_order_request_comes_back_equal_and_a_cut_short_one_is_refused() {
        let enter = OrderRequest {
            client_order_id: "first-contact-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: Agreement::of(Scoped::of(b"kalshi market", b"KXTEST-26")),
                intent: OrderIntent::BuyLong,
                quantity: Mag::from_u64(1).difference(&Mag::zero()).to_q(),
                limit: Q::Of {
                    sign: Sign::Pos,
                    size: PosQ::of(PosMag::one(), PosMag::from_u64(100).expect("positive")),
                },
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: 77,
            decision: None,
            guards: vec![
                QuoteGuard {
                    source: GuardSource::Book {
                        origin: "coinbase".to_owned(),
                        listing: Agreement::of(Scoped::of(b"coinbase product", b"BTC-USD")),
                    },
                    low: Some(Q::Of {
                        sign: Sign::Pos,
                        size: PosQ::whole(PosMag::from_u64(90_000).expect("positive")),
                    }),
                    high: None,
                },
                QuoteGuard {
                    source: GuardSource::Stream {
                        party: exact::name::Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
                        quantity: exact::name::Quantity::of(Scoped::of(b"cf benchmarks", b"BRTI")),
                    },
                    low: Some(Q::Of {
                        sign: Sign::Pos,
                        size: PosQ::whole(PosMag::from_u64(89_500).expect("positive")),
                    }),
                    high: Some(Q::Of {
                        sign: Sign::Pos,
                        size: PosQ::whole(PosMag::from_u64(95_000).expect("positive")),
                    }),
                },
            ],
            contingent: Some(ContingentParent {
                client_order_id: "probe-parent-1".to_owned(),
                origin: "polymarket-us".to_owned(),
                account: Some("acct-1".to_owned()),
                parent_quantity: Q::Of {
                    sign: Sign::Pos,
                    size: PosQ::whole(PosMag::from_u64(10).expect("positive")),
                },
                child_lot: PosQ::one(),
            }),
            semantic: Some(SemanticGuard {
                declarations: vec![(b"Ldemo".to_vec(), [0x11; 32])],
                open_listings: vec![(b"kalshi market".to_vec(), b"KXTEST-26".to_vec())],
                sources: vec![((b"issuer".to_vec(), b"rulebook".to_vec()), [0x22; 32])],
                valid_until_ns: Some(1_800_000_000_000_000_000),
                sem_gens: vec![(0xdead_beef, 0xcafe_babe)],
            }),
        };
        let cancel = OrderRequest {
            client_order_id: "first-contact-1-cancel".to_owned(),
            origin: "kalshi".to_owned(),
            account: Some("keeper".to_owned()),
            act: Act::Cancel { client_order_id: "first-contact-1".to_owned() },
            deadline_monotonic_ns: 78,
            decision: Some(DecisionRef { menu: [7; 32], alternative: 2, chain: [9; 32], cut: 39 }),
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };
        assert!(round(&enter) && round(&cancel));
        let reads: Vec<_> = enter.guards.iter().enumerate().map(|(slot, guard)| MarketRead {
            source: guard.source.clone(),
            stream_label: (slot == 1).then(|| "index".to_owned()),
            run: 29,
            slot: u32::try_from(slot).expect("two guards"),
            cell_sequence: 66,
            epoch: (slot == 0).then_some(5),
            stream_id: Some(90),
            generation: 24,
            version: [31; 32],
            cut: 509,
            stamp: Stamp { wall_ns: 12_000, monotonic_ns: 99 },
            valid_ns: (slot == 1).then_some(30),
            max_age_ns: 75,
        }).collect();
        assert!(round(&reads));
        let mut observed = Vec::new();
        reads.encode(&mut observed);
        observed.pop();
        assert!(decode_all::<Vec<MarketRead>>(&observed).is_err());
        let grant = MarketRead::commitment(&reads);
        let exercise = Exercise { request: enter.clone(), reads };
        let mut bytes = Vec::new();
        exercise.encode(&mut bytes);
        assert!(decode_all::<Exercise>(&bytes).expect("exercise") == exercise);
        assert!(decode_all::<OrderRequest>(&bytes).is_err());
        let mut frame = Vec::new();
        for original in [&exercise, &Exercise { request: cancel.clone(), reads: Vec::new() }] {
            let mut template = original.clone();
            GrantTrigger::reset(&mut template);
            GrantTrigger::write(&mut frame, 100, 3, original.request.deadline_monotonic_ns, &original.reads);
            assert!(decode_all::<OrderRequest>(&frame).is_err());
            assert!(decode_all::<Exercise>(&frame).is_err());
            let trigger = GrantTrigger::decode(&frame).unwrap().unwrap();
            assert_eq!((trigger.seq, trigger.slot), (100, 3));
            trigger.apply(&mut template).unwrap();
            assert!(template == *original);
            assert!(trigger.apply(&mut template).is_err());
            frame.pop();
            assert!(GrantTrigger::decode(&frame).is_err());
        }
        assert!(GrantTrigger::decode(&bytes).unwrap().is_none());
        let mut fresh = exercise.reads;
        fresh[0].cell_sequence += 2;
        fresh[0].cut += 1;
        fresh[0].stamp.monotonic_ns += 1;
        fresh[0].valid_ns = None;
        assert_eq!(grant, MarketRead::commitment(&fresh));
        fresh[0].generation += 1;
        assert_ne!(grant, MarketRead::commitment(&fresh));
        let mut bytes = Vec::new();
        enter.encode(&mut bytes);
        bytes.pop();
        assert!(decode_all::<OrderRequest>(&bytes).is_err());
        // A venue's JSON body is not an order request.
        assert!(decode_all::<OrderRequest>(br#"{"client_order_id":"x"}"#).is_err());
    }
}
