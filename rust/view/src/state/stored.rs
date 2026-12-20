//! What the state keeps of a declared listing or agreement, with each name held once.
//!
//! A declaration states a listing in exact's types, in which every name is two byte strings of
//! its own (a registry and a code). Kept in that form, a state of millions of listings holds the
//! same few dozen names (a registry, each parameter's name, the agreements and assets it points
//! at) millions of times, each in allocations of its own. The state keeps each distinct byte
//! string once, in [`Names`], and a stored listing refers to its names by number.
//!
//! Numbers, instants and ratios repeat across listings as names do (a tick, a price band, a
//! close time), so they are kept the same way: by their canonical bytes (`crate::encoding`),
//! once each.
//!
//! A reader gets exact's types back, built from the table. A name has equality and nothing else
//! (`exact::name`), and two names are one number exactly when their bytes are the same bytes; a
//! number or an instant is one number exactly when its encoding is the same, and both the
//! encoding and the types' equality are structural. So whatever the state compares or returns
//! is what it was when it kept the types whole.
use std::collections::HashMap;
use std::sync::Arc;

use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Quantity, Scoped, Source};
use exact::num::{Mag, PosQ, Sign, Q};
use exact::schema::{Leg, Param, ParamValue};
use exact::text::Text;

use crate::encoding::{decode_all, Encoded};

/// Every distinct byte string a stored name or inline passage has, once, by number.
#[derive(Clone, Default)]
pub(crate) struct Names {
    numbers: HashMap<Arc<[u8]>, u32>,
    bytes: Vec<Arc<[u8]>>,
}

/// A name of the state: its registry's number and its code's number in [`Names`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Name {
    pub(crate) registry: u32,
    pub(crate) code: u32,
}

/// A parameter's value, as [`ParamValue`] with every name, passage, number and instant by
/// number.
#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Value {
    Scalar(u32),
    Instant(u32),
    Asset(Name),
    Quantity(Name),
    Flag(bool),
    Legs(Box<[StoredLeg]>),
    Agreement(Name),
    Source(Name),
    Inline { source: Name, text: u32 },
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct StoredLeg {
    instrument: Name,
    sign: Sign,
    ratio: u32,
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct StoredParam {
    pub(crate) quantity: Name,
    pub(crate) value: Value,
}

/// A declared listing as the state keeps it. What a reader is given is built from this and the
/// agreements above it (`View::resolved_listing`).
#[derive(Clone)]
pub(crate) struct StoredListing {
    pub(crate) agreement: Name,
    pub(crate) constituting_source: Name,
    pub(crate) params: Vec<StoredParam>,
    pub(crate) legs: Vec<StoredLeg>,
    pub(crate) records: Vec<Mag>,
}

/// The terms stated on a public agreement above listings (a series, an event), as kept.
#[derive(Clone, Default)]
pub(crate) struct StoredAgreement {
    pub(crate) params: Vec<StoredParam>,
    pub(crate) records: Vec<Mag>,
}

impl Names {
    fn number(&mut self, bytes: &[u8]) -> u32 {
        if let Some(number) = self.numbers.get(bytes) {
            return *number;
        }
        let number = u32::try_from(self.bytes.len()).expect("a name's number fits u32");
        let shared: Arc<[u8]> = Arc::from(bytes);
        self.bytes.push(Arc::clone(&shared));
        self.numbers.insert(shared, number);
        number
    }

    /// How many distinct byte strings are held, and their bytes in all.
    pub(crate) fn held(&self) -> (u64, u64) {
        let count = |len: usize| u64::try_from(len).expect("a count fits u64");
        let bytes = self.bytes.iter().map(|b| count(b.len())).sum();
        (count(self.bytes.len()), bytes)
    }

    /// The number these bytes have, if any stored name or passage has them.
    pub(crate) fn find(&self, bytes: &[u8]) -> Option<u32> {
        self.numbers.get(bytes).copied()
    }

    pub(crate) fn bytes(&self, number: u32) -> &[u8] {
        &self.bytes[usize::try_from(number).expect("a number this table gave")]
    }

    fn encoded<T: Encoded>(&mut self, value: &T) -> u32 {
        let mut bytes = Vec::new();
        value.encode(&mut bytes);
        self.number(&bytes)
    }

    fn decoded<T: Encoded>(&self, number: u32) -> T {
        decode_all(self.bytes(number)).expect("bytes this table encoded")
    }

    /// The number a stored scalar holds.
    pub(crate) fn scalar(&self, number: u32) -> Q {
        self.decoded(number)
    }

    /// The instant a stored instant holds.
    pub(crate) fn instant(&self, number: u32) -> UtcInstant {
        self.decoded(number)
    }

    pub(crate) fn name(&mut self, id: &Scoped) -> Name {
        Name {
            registry: self.number(id.registry()),
            code: self.number(id.code()),
        }
    }

    pub(crate) fn scoped(&self, name: Name) -> Scoped {
        Scoped::of(self.bytes(name.registry), self.bytes(name.code))
    }

    /// The map key of a stored name, as `scoped_key` gives it for exact's.
    pub(crate) fn key(&self, name: Name) -> (Vec<u8>, Vec<u8>) {
        (
            self.bytes(name.registry).to_vec(),
            self.bytes(name.code).to_vec(),
        )
    }

    pub(crate) fn store_param(&mut self, param: &Param) -> StoredParam {
        StoredParam {
            quantity: self.name(param.quantity.id()),
            value: self.store_value(&param.value),
        }
    }

    fn store_value(&mut self, value: &ParamValue) -> Value {
        match value {
            ParamValue::Scalar { value } => Value::Scalar(self.encoded(value)),
            ParamValue::Instant { value } => Value::Instant(self.encoded(value)),
            ParamValue::Asset { asset } => Value::Asset(self.name(asset.id())),
            ParamValue::Quantity { quantity } => Value::Quantity(self.name(quantity.id())),
            ParamValue::Flag { value } => Value::Flag(*value),
            ParamValue::Legs { items } => {
                Value::Legs(items.iter().map(|leg| self.store_leg(leg)).collect())
            }
            ParamValue::Agreement { agreement } => Value::Agreement(self.name(agreement.id())),
            ParamValue::Source { source } => Value::Source(self.name(source.id())),
            ParamValue::Inline { source, text } => Value::Inline {
                source: self.name(source.id()),
                text: self.number(text.bytes()),
            },
        }
    }

    pub(crate) fn store_leg(&mut self, leg: &Leg) -> StoredLeg {
        StoredLeg {
            instrument: self.name(leg.instrument.id()),
            sign: leg.sign,
            ratio: self.encoded(&leg.ratio),
        }
    }

    pub(crate) fn find_name(&self, id: &Scoped) -> Option<Name> {
        Some(Name {
            registry: self.find(id.registry())?,
            code: self.find(id.code())?,
        })
    }

    fn find_encoded<T: Encoded>(&self, value: &T, scratch: &mut Vec<u8>) -> Option<u32> {
        scratch.clear();
        value.encode(scratch);
        self.find(scratch)
    }

    pub(crate) fn find_leg_with(&self, leg: &Leg, scratch: &mut Vec<u8>) -> Option<StoredLeg> {
        Some(StoredLeg {
            instrument: self.find_name(leg.instrument.id())?,
            sign: leg.sign,
            ratio: self.find_encoded(&leg.ratio, scratch)?,
        })
    }

    fn find_value_with(&self, value: &ParamValue, scratch: &mut Vec<u8>) -> Option<Value> {
        Some(match value {
            ParamValue::Scalar { value } => Value::Scalar(self.find_encoded(value, scratch)?),
            ParamValue::Instant { value } => Value::Instant(self.find_encoded(value, scratch)?),
            ParamValue::Asset { asset } => Value::Asset(self.find_name(asset.id())?),
            ParamValue::Quantity { quantity } => Value::Quantity(self.find_name(quantity.id())?),
            ParamValue::Flag { value } => Value::Flag(*value),
            ParamValue::Legs { items } => {
                let mut legs = Vec::with_capacity(items.len());
                for leg in items {
                    legs.push(self.find_leg_with(leg, scratch)?);
                }
                Value::Legs(legs.into_boxed_slice())
            }
            ParamValue::Agreement { agreement } => Value::Agreement(self.find_name(agreement.id())?),
            ParamValue::Source { source } => Value::Source(self.find_name(source.id())?),
            ParamValue::Inline { source, text } => Value::Inline {
                source: self.find_name(source.id())?,
                text: self.find(text.bytes())?,
            },
        })
    }

    pub(crate) fn find_param_with(&self, param: &Param, scratch: &mut Vec<u8>) -> Option<StoredParam> {
        Some(StoredParam {
            quantity: self.find_name(param.quantity.id())?,
            value: self.find_value_with(&param.value, scratch)?,
        })
    }

    pub(crate) fn param(&self, param: &StoredParam) -> Param {
        Param {
            quantity: Quantity::of(self.scoped(param.quantity)),
            value: self.value(&param.value),
        }
    }

    fn value(&self, value: &Value) -> ParamValue {
        match value {
            Value::Scalar(number) => ParamValue::Scalar {
                value: self.decoded::<Q>(*number),
            },
            Value::Instant(number) => ParamValue::Instant {
                value: self.decoded::<UtcInstant>(*number),
            },
            Value::Asset(name) => ParamValue::Asset {
                asset: Asset::of(self.scoped(*name)),
            },
            Value::Quantity(name) => ParamValue::Quantity {
                quantity: Quantity::of(self.scoped(*name)),
            },
            Value::Flag(value) => ParamValue::Flag { value: *value },
            Value::Legs(items) => ParamValue::Legs {
                items: items.iter().map(|leg| self.leg(leg)).collect(),
            },
            Value::Agreement(name) => ParamValue::Agreement {
                agreement: Agreement::of(self.scoped(*name)),
            },
            Value::Source(name) => ParamValue::Source {
                source: Source::of(self.scoped(*name)),
            },
            Value::Inline { source, text } => ParamValue::Inline {
                source: Source::of(self.scoped(*source)),
                text: Text::of(self.bytes(*text).to_vec()),
            },
        }
    }

    pub(crate) fn leg(&self, leg: &StoredLeg) -> Leg {
        Leg {
            instrument: Asset::of(self.scoped(leg.instrument)),
            sign: leg.sign,
            ratio: self.decoded::<PosQ>(leg.ratio),
        }
    }
}

impl Names {
    /// How many byte strings the table holds.
    pub(crate) fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Keep the strings `live` marks, in number order, each numbered by its place among them;
    /// the rest go. The renumbering comes back, old number to new (`None` for a string that
    /// went). Numbers keep their order, so whatever is ordered by them stays in order.
    pub(crate) fn keep(&mut self, live: &[bool]) -> Vec<Option<u32>> {
        let mut renumbered = Vec::with_capacity(self.bytes.len());
        let mut kept = Vec::new();
        for (string, alive) in std::mem::take(&mut self.bytes).into_iter().zip(live) {
            if *alive {
                renumbered.push(Some(u32::try_from(kept.len()).expect("a name's number fits u32")));
                kept.push(string);
            } else {
                renumbered.push(None);
            }
        }
        self.numbers = kept
            .iter()
            .zip(0u32..)
            .map(|(string, number)| (Arc::clone(string), number))
            .collect();
        self.bytes = kept;
        renumbered
    }
}

impl Name {
    /// Each number this name holds, to read or change.
    pub(crate) fn each_number(&mut self, visit: &mut impl FnMut(&mut u32)) {
        let Name { registry, code } = self;
        visit(registry);
        visit(code);
    }
}

impl Value {
    /// Each number this value holds ([`Name::each_number`]).
    fn each_number(&mut self, visit: &mut impl FnMut(&mut u32)) {
        match self {
            Value::Scalar(number) | Value::Instant(number) => visit(number),
            Value::Asset(name) | Value::Quantity(name) | Value::Agreement(name) | Value::Source(name) => {
                name.each_number(visit);
            }
            Value::Flag(_) => {}
            Value::Legs(legs) => {
                for leg in legs.iter_mut() {
                    leg.each_number(visit);
                }
            }
            Value::Inline { source, text } => {
                source.each_number(visit);
                visit(text);
            }
        }
    }
}

impl StoredLeg {
    fn each_number(&mut self, visit: &mut impl FnMut(&mut u32)) {
        let StoredLeg { instrument, sign: _, ratio } = self;
        instrument.each_number(visit);
        visit(ratio);
    }
}

impl StoredParam {
    fn each_number(&mut self, visit: &mut impl FnMut(&mut u32)) {
        let StoredParam { quantity, value } = self;
        quantity.each_number(visit);
        value.each_number(visit);
    }
}

impl StoredListing {
    /// Each number this listing holds in the names table ([`Name::each_number`]).
    pub(crate) fn each_number(&mut self, visit: &mut impl FnMut(&mut u32)) {
        let StoredListing { agreement, constituting_source, params, legs, records: _ } = self;
        agreement.each_number(visit);
        constituting_source.each_number(visit);
        for param in params {
            param.each_number(visit);
        }
        for leg in legs {
            leg.each_number(visit);
        }
    }
}

impl StoredAgreement {
    /// Each number these terms hold in the names table ([`Name::each_number`]).
    pub(crate) fn each_number(&mut self, visit: &mut impl FnMut(&mut u32)) {
        let StoredAgreement { params, records: _ } = self;
        for param in params {
            param.each_number(visit);
        }
    }
}

/// Each incoming parameter replaces the stored one of its name, or is added.
pub(crate) fn upsert(target: &mut Vec<StoredParam>, incoming: Vec<StoredParam>) {
    for param in incoming {
        if let Some(slot) = target.iter_mut().find(|old| old.quantity == param.quantity) {
            slot.value = param.value;
        } else {
            target.push(param);
        }
    }
}

/// Whether a listing's registry is the origin's: the registry is the origin, or begins with it
/// followed by `/` or a space (`kalshi market`, `ibkr/forecastex`).
pub(crate) fn registry_belongs_to(registry: &[u8], origin: &str) -> bool {
    registry == origin.as_bytes()
        || registry.split(|&b| b == b'/' || b == b' ').next() == Some(origin.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(registry: &[u8], code: &[u8]) -> Scoped {
        Scoped::of(registry, code)
    }

    /// Every kind of value comes back as it went in, and equal parameters are one stored value.
    #[test]
    fn a_parameter_comes_back_whole_and_equal_names_are_one_number() {
        let mut names = Names::default();
        let params = [
            Param {
                quantity: Quantity::of(name(b"kalshi market", b"floor_strike")),
                value: ParamValue::Scalar { value: Q::from_u64(3) },
            },
            Param {
                quantity: Quantity::of(name(b"kalshi market", b"event")),
                value: ParamValue::Agreement {
                    agreement: Agreement::of(name(b"kalshi event", b"KXEV-1")),
                },
            },
            Param {
                quantity: Quantity::of(name(b"kalshi market", b"rules_secondary")),
                value: ParamValue::Inline {
                    source: Source::of(name(b"kalshi", b"rules")),
                    text: Text::from_bytes(b"the same disclaimer"),
                },
            },
            Param {
                quantity: Quantity::of(name(b"kalshi market", b"legs")),
                value: ParamValue::Legs {
                    items: vec![Leg {
                        instrument: Asset::of(name(b"kalshi market", b"KXEV-1-A")),
                        sign: Sign::Pos,
                        ratio: PosQ::one(),
                    }],
                },
            },
            Param {
                quantity: Quantity::of(name(b"kalshi market", b"fractional")),
                value: ParamValue::Flag { value: true },
            },
            Param {
                quantity: Quantity::of(name(b"kalshi market", b"close time")),
                value: ParamValue::Instant {
                    value: crate::terms::utc_from_wall_ns(1_797_000_000_000_000_000),
                },
            },
        ];
        for param in &params {
            let stored = names.store_param(param);
            assert!(names.param(&stored) == *param);
            assert!(names.store_param(param) == stored);
        }
        // Two listings' parameters of one name share its number: the registry and the code are
        // each kept once however many listings name them.
        let first = names.name(&name(b"kalshi market", b"floor_strike"));
        let second = names.name(&name(b"kalshi market", b"floor_strike"));
        assert!(first == second);
        let distinct = names.bytes.len();
        names.store_param(&params[2]);
        assert_eq!(names.bytes.len(), distinct);
        assert!(names.find(b"never stated").is_none());
        assert!(registry_belongs_to(b"kalshi market", "kalshi"));
        assert!(registry_belongs_to(b"ibkr/forecastex", "ibkr"));
        assert!(!registry_belongs_to(b"kalshi-margin market", "kalshi"));
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
crate::encoding::record!(Name { registry, code });
crate::encoding::choice!(Value {
    0 => Scalar(f0),
    1 => Instant(f0),
    2 => Asset(f0),
    3 => Quantity(f0),
    4 => Flag(f0),
    5 => Legs(f0),
    6 => Agreement(f0),
    7 => Source(f0),
    8 => Inline { source, text },
});
crate::encoding::record!(StoredLeg { instrument, sign, ratio });
crate::encoding::record!(StoredParam { quantity, value });
crate::encoding::record!(StoredListing { agreement, constituting_source, params, legs, records });
crate::encoding::record!(StoredAgreement { params, records });

/// The table's form is its byte strings in number order: a string's number is its place, so the
/// lookup by bytes is rebuilt from them, and two equal strings (which no table holds, since a
/// string gets a number once) are not the form of any table.
impl Encoded for Names {
    fn encode(&self, out: &mut Vec<u8>) {
        let Names { numbers: _, bytes } = self;
        u64::try_from(bytes.len()).expect("a count fits u64").encode(out);
        for string in bytes {
            // The form of a `Vec<u8>`: its length, then its bytes, each one byte.
            u64::try_from(string.len()).expect("a length fits u64").encode(out);
            out.extend_from_slice(string);
        }
    }
    fn decode(input: &mut crate::encoding::Input<'_>) -> Result<Self, crate::encoding::Malformed> {
        let strings: Vec<Vec<u8>> = Encoded::decode(input)?;
        let mut names = Names::default();
        for string in strings {
            let number = u32::try_from(names.bytes.len()).map_err(|_| crate::encoding::Malformed { reading: "Names" })?;
            let shared: Arc<[u8]> = Arc::from(string);
            if names.numbers.insert(Arc::clone(&shared), number).is_some() {
                return crate::encoding::malformed("Names");
            }
            names.bytes.push(shared);
        }
        Ok(names)
    }
    fn form(form: &mut crate::encoding::Form) {
        // Each name's bytes in number order: the form of `Vec<Vec<u8>>`.
        form.stated(std::any::type_name::<Self>(), |form| {
            form.word("in number order: ");
            form.of::<Vec<Vec<u8>>>();
        });
    }
}
