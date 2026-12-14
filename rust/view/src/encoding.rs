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
//! The bytes are read only by the release that wrote them. A ring or a store of transitions
//! names its release, and a reader of another release rebuilds from the recording, which is the
//! durable form of everything here.
//!
//! Integers are little-endian base-128, lengths included. A length is checked against the bytes
//! that remain before anything is allocated for it.

use std::collections::{BTreeMap, BTreeSet};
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
use crate::event::StatedValue;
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
use crate::terms::CapitalEnvironmentSpec;
use crate::terms::CashHistorySpec;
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
use crate::terms::KeyQuery;
use crate::terms::KeyRows;
use crate::terms::LifecycleQuery;
use crate::terms::{Bound, DeclaredOperator, MeasurementRule, ObservationTerm, PublishedSeries};
use crate::terms::OrderEndpointConfig;
use crate::terms::{CancelForm, CancelQuery, CancelValue, OrderEndpointRule, TransferEndpointSpec};
use crate::terms::OrderFeeFoldSpec;
use crate::terms::OrderTransport;
use crate::terms::PaginationSpec;
use crate::terms::PostingFormulaSpec;
use crate::terms::RateQuotaSpec;
use crate::terms::RateSource;
use crate::terms::RebateSpec;
use crate::terms::RebateTiming;
use crate::terms::RestEndpointSpec;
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
use crate::terms::WsSubscribeGrammar;
use crate::transition::Act;
use crate::transition::DecisionRef;
use crate::transition::Op;
use crate::transition::OrderRequest;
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
/// [`Encoded::encode`] appended is equal to the value encoded.
pub trait Encoded: Sized {
    fn encode(&self, out: &mut Vec<u8>);
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed>;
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
}

impl<const N: usize> Encoded for [u8; N] {
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(input.take(N, "byte array")?.try_into().expect("its length was taken"))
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
}

impl<T: Encoded> Encoded for Box<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        T::encode(self, out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Box::new(T::decode(input)?))
    }
}

impl<T: Encoded> Encoded for Arc<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        T::encode(self, out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Arc::new(T::decode(input)?))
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
            }
        )+
    };
}
array!(u64; 3, SourceVersion; 2);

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
}

impl Encoded for Text {
    fn encode(&self, out: &mut Vec<u8>) {
        put_bytes(self.bytes(), out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Text::from_bytes(take_bytes(input, "Text")?))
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
}

impl Encoded for Precision {
    fn encode(&self, out: &mut Vec<u8>) {
        self.step_ns().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Precision::of(PosMag::decode(input)?))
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
    ($ty:ident { $($field:ident),* $(,)? }) => {
        impl $crate::encoding::Encoded for $ty {
            fn encode(&self, out: &mut ::std::vec::Vec<u8>) {
                let $ty { $($field),* } = self;
                $($crate::encoding::Encoded::encode($field, out);)*
            }
            fn decode(
                input: &mut $crate::encoding::Input<'_>,
            ) -> ::std::result::Result<Self, $crate::encoding::Malformed> {
                ::std::result::Result::Ok($ty { $($field: $crate::encoding::Encoded::decode(input)?),* })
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
        }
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

record!(Transition { cut, stamp, ops });
record!(Bulletin { version, product, office, heading, issued, issue_label, seq, text, boundaries });
record!(Stamp { wall_ns, monotonic_ns });
record!(DecisionRef { menu, alternative, chain, cut });
record!(OrderRequest { client_order_id, origin, account, act, deadline_monotonic_ns, decision });
choice!(Act {
    0 => Enter { listing, intent, quantity, limit, immediate, post_only },
    1 => Cancel { client_order_id },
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
    9 => LiquidityReservation { key, reservation },
    10 => BindEntry { key, id, request, reply },
    11 => RetireKeeperStream { origin, stream },
    12 => KeeperDelivery(f0),
    14 => HistoryRevision { stream, id, sources },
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
    16 => PositionAttested { origin, account, asset, listing, qty, cost_basis, realized_pnl, unrealized_pnl },
    17 => CashPosting { origin, account, asset, posting_id, amount, kind, effective_at, order },
    18 => AccountEvidence { origin, account, asset, fact },
    19 => PositionEvidence { origin, account, fact },
    21 => Fill { origin, account, asset, listing, order_id, trade_id, side, intent, price, qty, fee },
    22 => OrderState { origin, account, asset, listing, order_id, client_order_id, side, intent, limit, qty, filled, terminal, status },
    23 => SourceServed { source, digest, version_tag, published_at, effective_at, supersedes, content_type, body, body_len, body_stored },
    24 => AccountSourceServed { origin, account, source, digest, body, body_len },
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
record!(RecordedLiquidityReservation { cut, uses });
record!(SourceVersion { source, digest });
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
});
record!(RfqDetails { quote_id, batch_id, batch_child_index, collection_id, allowed_leg_misses, legs, target_cost, target_cost_excludes_fees, yes_bid, yes_qty, no_bid, no_qty, order_id, client_order_id, native_ts, sending_ts, subaccount });
record!(Determination { listing, least, most, sum });
choice!(FixBasis {
    0 => Nominal,
    1 => Fallback,
    2 => Review,
});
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
    17 => HeldOrder { client_order_id, order_id, order_intent, listing, qty, limit, worst_debit, worst_loss },
});
choice!(PositionFact {
    0 => AbsentFromInventory { listing, inventory_source, source_cut, source_stamp },
    1 => PostingInputs { posting },
    2 => OccurrenceSource { occurrence_id, source, record_id },
    3 => Posting { listing, posting_id, quantity },
    4 => Attestation { listing, quantity },
    5 => Inventory { attestations },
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
});
choice!(OrderFeeFoldSpec {
    0 => PerFill,
    1 => CumulativeCap { rounding, quantum, empirical_buy_per_price_level },
    2 => FeeAccumulator,
});
record!(RebateSpec { rate, rounding, quantum, timing });
record!(ContractSpecRule { is_binary, full_payout, settlement_currency, trading_close, answer_side, contract_size, short_unbounded, admits_sell, exchange, measured });
record!(OrderEndpointConfig { transport, default_host, ack_channel, idempotency_body_keys, endpoints });
record!(RateQuotaSpec { permits_per_sec, burst, cancel_reserve });
record!(SharedBookMirrorRule { canonical_suffix, mirror_suffix, full_payout });
record!(CashHistorySpec { balance_stream, supports_genesis_from_api, required_streams, unfiltered_paths, position_inventory_stream });
record!(FeedManifestSpec { unauthenticated_ws_messages_per_sec, rest_host, public_rest_host, poll_interval_secs, rest_endpoints, ws_streams, brokerage_session, governing_roots, ntp_servers });
record!(CapitalEnvironmentSpec { statement_entity, hosts, domain });
record!(Window { run_id, began, stream, roster, request, id, end });
choice!(RateSource {
    0 => Const(f0),
    1 => ListingParam(f0),
    2 => ListingParamScaled { param, factor },
    3 => AccountParam(f0),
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
record!(MeasurementRule { observation, threshold, unit_registry, domain, scale, shape, payment_business_days, delayed, determination });
record!(ObservationTerm { series, provenance, operators });
record!(PublishedSeries { publisher, id });
record!(DeclaredOperator { op, params, provenance });
choice!(Bound {
    0 => Value(f0),
    1 => FromListing(f0),
});
choice!(OrderTransport {
    0 => Http1Tls,
    1 => TwsProto,
});
record!(OrderEndpointRule { method, path, is_cancel, allowed_query_keys, cancel });
record!(CancelForm { query, body });
record!(TransferEndpointSpec { method, path, scope_registry, body, amount_per_unit, asset, reply_channel, history_stream });
record!(CancelQuery { key, value });
choice!(CancelValue {
    0 => Literal(f0),
    1 => OrderId,
    2 => Listing,
});
record!(RestEndpointSpec { channel, path, key_query, host_kind, require_auth, auth_only, priority, pagination, every_n_cycles, phase_offset, accept_statuses, extract_governing_urls, extract_symbols, extract_wallet_uuids, live_rate_limit_path, live_rate_limit_divisor, dedup_unchanged, dedicated_quota, states_whole_set });
record!(WsStreamSpec { channel, default_hosts, server_override_key, path, subprotocol, auth_mode, shards, chunk_size, max_symbols_per_connection, max_subs_per_connection, grammar, global_channels, authed_channels, uses_discovered_symbols, wait_for_symbols });
record!(BrokerageSessionSpec { channel, max_depth_subs, max_top_subs, market_data_type, account_summary_tags, execution_lookback_days, refresh_interval_secs, discovery_queries });
record!(GoverningRootSpec { name, kind, every_n_cycles, min_interval_ms });
record!(NtpServerSpec { channel, host });
choice!(UnderlyingDomain {
    0 => NonNegative,
    1 => FullLine,
});
record!(Shape { below_slope, below, at_knot, above, above_slope });
record!(KeyQuery { parameter, batch_size, inputs, lifecycle });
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
    1 => Cursor { cursor_param, cursor_field, limit, eof_field, has_next_field, full_walk_once, stamp_genesis },
    2 => Offset { limit, array_field, full_walk_once },
    3 => PageToken { token_param, token_field },
    4 => PerAccountWallet { path_template, cursor_param, cursor_path, limit, stamp_genesis },
});
choice!(SymbolExtractSpec {
    0 => NestedEventMarkets { events_field, markets_field, symbol_field },
    1 => OnlineProducts { array_field, symbol_field, status_field, online_value, disabled_field, allowed_quotes },
});
choice!(WsAuthMode {
    0 => None,
    1 => OptionalHeader,
    2 => RequiredHeader,
    3 => PerMessageJwt,
    4 => RequiredPerMessageJwt,
});
choice!(WsSubscribeGrammar {
    0 => JsonCmdParams { symbol_field, symbol_channels, symbol_requires_auth, delete_action, extra_params, server_shard },
    1 => NestedSubscribeObject { type_field, symbol_field, symbol_channels, empty_symbol_channels },
    2 => TypedChannelEnvelope { symbol_field, symbol_channels },
});
record!(ContractDiscoveryQuery { symbol, sec_type, exchange, currency, right, expand_options, canonical_suffix_filter, subscribe_depth, subscribe_top, whatif_preview, whatif_bag_spread });
choice!(GoverningRootKind {
    0 => DailyDocuments { url_template, first_unix_day },
    1 => JsonIndex { index_url, entries, link, continuation, document_prefix },
    2 => S3ListV2 { bucket_host, prefix, allowed_suffixes },
    3 => HtmlIndex { index_url, allowed_hosts, allowed_path_prefixes, attachment_path_prefixes, max_depth },
});
record!(KeyRows { channel, array, fields });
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
        };
        let cancel = OrderRequest {
            client_order_id: "first-contact-1-cancel".to_owned(),
            origin: "kalshi".to_owned(),
            account: Some("keeper".to_owned()),
            act: Act::Cancel { client_order_id: "first-contact-1".to_owned() },
            deadline_monotonic_ns: 78,
            decision: Some(DecisionRef { menu: [7; 32], alternative: 2, chain: [9; 32], cut: 39 }),
        };
        assert!(round(&enter) && round(&cancel));
        let mut bytes = Vec::new();
        enter.encode(&mut bytes);
        bytes.pop();
        assert!(decode_all::<OrderRequest>(&bytes).is_err());
        // A venue's JSON body is not an order request.
        assert!(decode_all::<OrderRequest>(br#"{"client_order_id":"x"}"#).is_err());
    }
}
