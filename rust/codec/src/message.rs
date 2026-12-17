//! Messages read by their declaration.
//!
//! A source declaration states the records its venue's messages hold and where each message
//! holds them (`rows/sources/<origin>.json`, `"records"` and `"messages"`). `build.rs` writes
//! one reader per record and per message from those statements, and this module is what those
//! readers call: a payload scanned with every token's place kept ([`scan`]), and a
//! [`Statement`] that reads each token as the declaration says it is encoded.
//!
//! What a statement keeps of a token that is not encoded as declared, or that the declaration
//! does not name, is what the token itself says: a number is a number, a flag a flag, a text a
//! text, under the member's own path. Nothing is read out of how a value happens to be spelled,
//! and nothing a record holds is left out unless the declaration withholds it. A `null`, an
//! empty text and an empty name state nothing.
//!
//! Every parameter comes with the bytes it was read from, so that a statement can be cited to
//! its place in the payload as recorded.

mod binary;
pub mod scan;

use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Quantity, Scoped, Source};
use exact::num::{Cmp, Part, Q, Sign};
use exact::schema::{BookExtent, BookLevel, Leg, Param, ParamValue, Side};
use exact::unit::{Denominator, Dimension, UnitSpec};
use exact::text::Text;
use view::{Event, LevelOp, LevelUpdate, LifecycleKind, StatedValue};

use crate::num;
use crate::DecodeError;
use scan::{Doc, Kind, Value};

/// Declarative specification for constructing a canonical `<lower(prefix)><sep><value>` quantity.
pub struct AssetKeySpec<'a> {
    pub registry: &'a str,
    pub prefix: &'a str,
    pub strip: &'a str,
    pub value: &'a str,
    pub separator: &'a str,
}

/// The token a message's frames are told apart by: the text at the members `path` of the
/// frame, cut at `cut`, its piece at `index`, whole. A frame that states no such text has none.
fn dispatch_token(root: Value<'_>, path: &[&str], cut: char, index: usize) -> Option<String> {
    text_at(root, path)?.split(cut).nth(index).map(str::to_owned)
}

/// The whole text at the members `path` of a frame, where it states one.
fn text_at(root: Value<'_>, path: &[&str]) -> Option<String> {
    let mut at = root;
    for name in path {
        at = at.member(name)?;
    }
    stated_text(at).map(std::borrow::Cow::into_owned)
}

/// The piece of the text at the members `path` of a frame that a message's frames are told apart
/// by, borrowed from the frame where its text holds no escape.
fn dispatch_piece<'d>(root: Value<'d>, path: &[&str], cut: char, index: usize) -> Option<std::borrow::Cow<'d, str>> {
    match stated_at(root, path)? {
        std::borrow::Cow::Borrowed(text) => text.split(cut).nth(index).map(std::borrow::Cow::Borrowed),
        std::borrow::Cow::Owned(text) => text.split(cut).nth(index).map(|piece| std::borrow::Cow::Owned(piece.to_owned())),
    }
}

/// The whole text at the members `path` of a frame, where it states one, borrowed from the frame
/// where it holds no escape.
fn stated_at<'d>(root: Value<'d>, path: &[&str]) -> Option<std::borrow::Cow<'d, str>> {
    let mut at = root;
    for name in path {
        at = at.member(name)?;
    }
    stated_text(at)
}

pub mod books;
pub mod ticks;

/// Whether a declared message states any series' value.
pub(crate) fn states_ticks(message: Message) -> bool {
    generated::states_ticks(message)
}

mod generated {
    use super::books::{BookFrame, BookStatement};
    use super::{dispatch_token, Frame, Kind, Scale, SeriesMeaning, Stated, Statement, TickUnit, Value};
    use crate::DecodeError;

    include!(concat!(env!("OUT_DIR"), "/messages.rs"));
}

pub use generated::Message;

/// A power of ten a declared series' figure is multiplied by to be a quantity in its unit: a
/// numerator and a denominator, one of them 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scale {
    pub numer: u64,
    pub denom: u64,
}

impl Scale {
    /// The scale as an exact positive fraction; `None` where either part is zero, which no
    /// declaration states.
    pub fn q(&self) -> Option<exact::num::PosQ> {
        Some(exact::num::PosQ::of(exact::num::PosMag::from_u64(self.numer)?, exact::num::PosMag::from_u64(self.denom)?))
    }
}

/// What a declared series' number is in: a pure number, a probability or a count, or an amount
/// of an asset, which is the asset the record's asset slot names or, named by reference, the one
/// the series' subject states as `parameter`; each with the scale its figure is multiplied by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TickUnit {
    Ratio(Scale),
    Probability(Scale),
    Count(Scale),
    Asset(Scale),
    AssetOf { registry: &'static str, parameter: &'static str, scale: Scale },
}

impl TickUnit {
    /// The scale the venue's figure is multiplied by.
    pub fn scale(&self) -> Scale {
        match self {
            TickUnit::Ratio(scale)
            | TickUnit::Probability(scale)
            | TickUnit::Count(scale)
            | TickUnit::Asset(scale)
            | TickUnit::AssetOf { scale, .. } => *scale,
        }
    }
}

/// What one declared series is: who publishes it, what it measures, what its number is (its
/// role: a kind, and whatever else the declaration states of it, such as a side or a basis), its
/// unit, and the registry its series' codes name things in.
#[derive(Clone, Copy, Debug)]
pub struct SeriesMeaning {
    pub publisher: &'static str,
    pub measure: &'static str,
    pub role: &'static [(&'static str, &'static str)],
    pub unit: TickUnit,
    pub subject: Option<&'static str>,
}

impl SeriesMeaning {
    /// What the role states as `key`.
    pub fn role(&self, key: &str) -> Option<&'static str> {
        self.role.iter().find(|(stated, _)| *stated == key).map(|(_, value)| *value)
    }

    /// The thing the series `series` of this meaning is of, where its declaration names the
    /// registry its codes are in: a typed name, never a match on how a publisher spells it.
    pub fn subject_of(&self, series: &str) -> Option<Agreement> {
        self.subject.map(|registry| Agreement::of(Scoped::of(registry.as_bytes(), series.as_bytes())))
    }
}

/// What a declaration states the series `publisher` publishes under `measure` is.
pub fn series_meaning(publisher: &str, measure: &str) -> Option<&'static SeriesMeaning> {
    generated::SERIES_MEANINGS
        .iter()
        .find(|meaning| meaning.publisher == publisher && meaning.measure == measure)
}

/// Every series meaning this build's declarations state.
pub fn series_meanings() -> &'static [SeriesMeaning] {
    generated::SERIES_MEANINGS
}

/// The unit a declared series' value of `series` is in: the declared dimension and scale, the
/// asset being the one the record's own slot names (`stated`) or, named by reference, the one the
/// series' subject states as a parameter.
fn declared_unit(declared: TickUnit, series: &str, stated: Option<Asset>) -> Result<UnitSpec, &'static str> {
    let scale = declared.scale().q().ok_or("states its unit's scale as no power of ten")?;
    let dimension = match (declared, stated) {
        (TickUnit::Ratio(_), None) => Dimension::Ratio,
        (TickUnit::Probability(_), None) => Dimension::Probability,
        (TickUnit::Count(_), None) => Dimension::Count,
        (TickUnit::Asset(_), Some(asset)) => Dimension::Asset { asset },
        (TickUnit::Asset(_), None) => return Err("states no asset its value is an amount of"),
        // The asset the series' subject states as the parameter, named as itself: that it is one
        // asset or another is what the subject's terms say, and a law reading them uses it.
        (TickUnit::AssetOf { registry, parameter, .. }, None) => Dimension::Asset {
            asset: Asset::of(Scoped::of(format!("{registry} {parameter}").as_bytes(), series.as_bytes())),
        },
        (TickUnit::Ratio(_) | TickUnit::Probability(_) | TickUnit::Count(_) | TickUnit::AssetOf { .. }, Some(_)) => {
            return Err("states an asset for a value its unit makes no amount of one")
        }
    };
    Ok(UnitSpec::of(dimension, Denominator::One, scale))
}

/// A value of a declared series as a reader other than its record states it (a REST summary of
/// the same instrument a socket's ticker states): under the party, measure, label and unit the
/// declaration gives the series, so both readings are one series. `None` for a series no
/// declaration states, or one whose asset only its record's own slot names.
pub(crate) fn declared_tick(publisher: &str, measure: &str, series: &str, value: Q, valid_at: Option<UtcInstant>) -> Option<Event> {
    let meaning = series_meaning(publisher, measure)?;
    let unit = match declared_unit(meaning.unit, series, None) {
        Ok(unit) => unit,
        Err(_) => return None,
    };
    Some(Event::StreamTick {
        party: exact::name::Party::of(Scoped::of(b"party", publisher.as_bytes())),
        quantity: Quantity::of(Scoped::of(measure.as_bytes(), series.as_bytes())),
        stream_label: series.to_owned(),
        value,
        unit,
        valid_at,
    })
}

/// The frame a message arrived as: who fetched it, on what channel, and the account the
/// connection is signed in as (empty for a public one).
#[derive(Clone, Copy, Debug)]
pub struct Frame<'a> {
    pub origin: &'a str,
    pub channel: &'a str,
    pub account: &'a str,
    /// The connection or poll the frame was read on; a book is kept per stream.
    pub stream_id: u64,
}

/// A run of a payload's bytes: its first, and one past its last.
pub type Span = (usize, usize);

/// Where one statement was read: the frame, the venue whose record it is, for each of its
/// parameters, in order, the tokens the parameter was read from, and for each slot of a typed
/// event filled from the record, the token that filled it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cited {
    pub origin: String,
    pub channel: String,
    pub venue: &'static str,
    pub spans: Vec<Vec<Span>>,
    pub slots: Vec<(&'static str, Span)>,
}

/// The addends of a decimal slot stated as a sum: each as the record states it, in the order
/// the declaration lists them, with the token it was read from.
type Addends = Vec<Option<(Q, Span)>>;

/// The value one slot of an event attached to a listing holds.
#[derive(Clone, PartialEq, Eq)]
enum AttachedValue {
    Decimal(Q),
    Instant(UtcInstant),
    Name(String),
    /// One of the slot's values by its declared name: from a table over a token, or stated by
    /// the declaration.
    Named(&'static str),
    Stated(StatedValue),
}

/// The lifecycle kind a declaration names.
fn lifecycle_kind(name: &str) -> Option<LifecycleKind> {
    Some(match name {
        "created" => LifecycleKind::Created,
        "activated" => LifecycleKind::Activated,
        "halted" => LifecycleKind::Halted,
        "resumed" => LifecycleKind::Resumed,
        "closed" => LifecycleKind::Closed,
        "finalized" => LifecycleKind::Finalized,
        "corporate_action" => LifecycleKind::CorporateAction,
        _ => return None,
    })
}

/// The value one slot of a typed event holds.
#[derive(Clone, PartialEq, Eq)]
enum SlotValue {
    Decimal(Q),
    Instant(UtcInstant),
    Asset(Asset),
    Name(String),
    Agreement(Agreement),
}

/// What one payload states: its events, and beside each where it was read.
#[derive(Default)]
pub struct Stated {
    pub events: Vec<Event>,
    pub cited: Vec<Cited>,
}

/// Read one payload as the message a declaration says it is.
pub fn read(message: Message, frame: Frame<'_>, payload: &[u8]) -> Result<Stated, DecodeError> {
    if generated::literal(message, payload) {
        return Ok(Stated::default());
    }
    let doc = Doc::scan(payload)
        .map_err(|why| DecodeError::new(frame.origin, frame.channel, format!("json: {why}")))?;
    let mut stated = Stated::default();
    generated::read(message, frame, doc.root(), &mut stated)?;
    Ok(stated)
}

pub(crate) fn subaccount_label(account: &str, sub: Option<i64>) -> Result<String, String> {
    match sub {
        None | Some(0) => Ok(account.to_owned()),
        Some(n) if n > 0 => Ok(format!("{account}:sub:{n}")),
        Some(neg) => Err(format!("negative subaccount {neg}")),
    }
}

fn term(name: &str) -> Quantity {
    Quantity::of(Scoped::of(b"term", name.as_bytes()))
}

/// The decimal a number or a string token writes, exactly.
fn decimal(value: Value<'_>) -> Option<exact::num::Q> {
    match value.kind() {
        Kind::Number => num::read_q(value.written().as_bytes()),
        Kind::String => value.text().and_then(|text| num::read_q(text.as_bytes())),
        Kind::Object | Kind::Array | Kind::Flag(_) | Kind::Null => None,
    }
}

/// The amount a token writes as a whole number of cents, exactly.
fn cents(value: Value<'_>) -> Option<exact::num::Q> {
    match value.kind() {
        Kind::Number => match value.written().parse::<i64>() {
            Ok(whole) => Some(num::cents_to_q(whole)),
            Err(_) => None,
        },
        Kind::String | Kind::Object | Kind::Array | Kind::Flag(_) | Kind::Null => None,
    }
}

/// A string token's text, where it has any.
fn stated_text(value: Value<'_>) -> Option<std::borrow::Cow<'_, str>> {
    value.text().filter(|text| !text.is_empty())
}

struct DimensionRule {
    when: &'static str,
    equals: &'static str,
    symbol: &'static str,
    registry: &'static str,
    states: &'static str,
    amount: &'static str,
    number: &'static str,
    unit: &'static str,
    present: &'static str,
}

struct UnitAssertion {
    asset: Option<Asset>,
    dimension: Option<&'static DimensionRule>,
    span: Span,
}

/// What one record states, as it is read: of its subject, or as the slots of a typed event.
pub struct Statement<'f> {
    frame: Frame<'f>,
    venue: &'static str,
    record: &'static str,
    /// The registry the record names its subject in, and the subject; none for a typed event.
    subject: Option<(&'static str, String)>,
    account: std::borrow::Cow<'f, str>,
    params: Vec<Param>,
    spans: Vec<Vec<Span>>,
    /// Each slot's value as the record fills it, with its token and its rank: a slot declared as
    /// the first of several places takes the value of the lowest-ranked place the record states.
    slots: Vec<(&'static str, SlotValue, Option<Span>, usize)>,
    /// The conditions under which the record states anything, in declared order: for each,
    /// whether its token must be one of the declared values (true) or none of them (false), and
    /// whether the record's token was one of them, where the record states the token.
    conditions: Vec<(bool, Option<bool>)>,
    /// The decimal slots the record states as a sum of fields.
    sums: Vec<(&'static str, Addends)>,
    /// The values each reduced parameter is the coarsest of, with their tokens.
    reductions: Vec<(&'static str, Vec<(Q, Span)>)>,
    /// The assets each parameter reduced to one asset is stated as, with their tokens.
    ones: Vec<(&'static str, Vec<UnitAssertion>)>,
    /// Each mapped name slot's token in the venue's own words, as the record states it.
    words: Vec<(&'static str, String)>,
    /// The record states nothing but parameters reduced across arrays: where nothing reduces, it
    /// states nothing at all.
    reduced_alone: bool,
    /// The slots of events attached to a listing, as the record fills them.
    attached: Vec<(&'static str, &'static str, AttachedValue, Option<Span>)>,
}

impl<'f> Statement<'f> {
    /// Begin the statement of one record of `venue`, about the subject its declaration says
    /// the record names. A record that names none states nothing a reader could attribute.
    pub fn about(
        frame: Frame<'f>,
        venue: &'static str,
        record: &'static str,
        registry: &'static str,
        subject: Option<Value<'_>>,
    ) -> Result<Self, DecodeError> {
        let Some(subject) = subject.and_then(stated_text) else {
            return Err(DecodeError::new(
                frame.origin,
                frame.channel,
                format!("a {venue} {record} record names no subject"),
            ));
        };
        Ok(Self {
            subject: Some((registry, subject.into_owned())),
            ..Self::of(frame, venue, record)
        })
    }

    /// Begin the statement of one record of `venue` that declares a typed event, whose slots
    /// the record fills.
    pub fn of(frame: Frame<'f>, venue: &'static str, record: &'static str) -> Self {
        Self {
            frame,
            venue,
            record,
            subject: None,
            account: std::borrow::Cow::Borrowed(frame.account),
            params: Vec::new(),
            spans: Vec::new(),
            slots: Vec::new(),
            conditions: Vec::new(),
            sums: Vec::new(),
            reductions: Vec::new(),
            ones: Vec::new(),
            words: Vec::new(),
            reduced_alone: false,
            attached: Vec::new(),
        }
    }

    /// The asset a figure is in, stated by the figure's token being there: the unit the venue's
    /// schema gives the field. A null or empty token states no figure and no unit.
    pub fn denomination(&mut self, name: &str, code: &str, value: Value<'_>) {
        let stated = match value.kind() {
            Kind::Number => true,
            Kind::String => stated_text(value).is_some(),
            Kind::Null | Kind::Object | Kind::Array | Kind::Flag(_) => false,
        };
        if stated {
            self.push(name, ParamValue::Asset { asset: num::asset(code) }, value);
        }
    }

    /// One of the values reduced into `name`, a positive decimal.
    pub fn reduce_coarsest(&mut self, name: &'static str, value: Value<'_>) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let q = decimal(value)
            .filter(Q::is_positive)
            .ok_or_else(|| self.refused(format!("states a value of {name} as {}", value.written())))?;
        match self.reductions.iter_mut().find(|(reduced, _)| *reduced == name) {
            Some((_, values)) => values.push((q, value.span())),
            None => self.reductions.push((name, vec![(q, value.span())])),
        }
        Ok(())
    }

    /// The record's declaration states nothing but reductions.
    pub fn reduced_alone(&mut self) {
        self.reduced_alone = true;
    }

    /// Read all denominations before consulting the record's other fields.
    fn reduce_one(
        &mut self,
        name: &'static str,
        value: Value<'_>,
        dimension: Option<&'static DimensionRule>,
    ) -> Result<(), DecodeError> {
        let value = if let Some(rule) = dimension {
            // A publisher can retract a stamped amount with explicit null.
            // Retain that assertion separately from a pending display price.
            self.push(rule.present, ParamValue::Flag { value: !value.is_null() }, value);
            if value.is_null() {
                return Ok(());
            }
            let mut denomination = None;
            let mut number = None;
            for member in value.members() {
                match member.name().as_deref() {
                    Some(key) if key == rule.unit || key == rule.number => {
                        let slot = if key == rule.unit { &mut denomination } else { &mut number };
                        if slot.replace(member).is_some() {
                            return Err(self.refused(format!("duplicate {}.{key}", rule.amount)));
                        }
                    }
                    Some(key) => self.unlisted(&format!("{}.{key}", rule.amount), member),
                    None => return Err(self.refused(format!("invalid {}", rule.amount))),
                }
            }
            let missing = || self.refused(format!("incomplete {}", rule.amount));
            let token = number.ok_or_else(missing)?;
            let scalar = decimal(token).ok_or_else(missing)?;
            let unit = denomination.ok_or_else(missing)?;
            self.push(rule.amount, ParamValue::Scalar { value: scalar }, token);
            unit
        } else if value.is_null() {
            return Ok(());
        } else {
            value
        };
        let asset = match value.text() {
            Some(code) if !code.is_empty() => Some(num::asset(&code)),
            Some(_) if dimension.is_some() => None,
            _ => return Err(self.refused(format!("states {name} as {}", value.written()))),
        };
        let assertion = UnitAssertion { asset, dimension, span: value.span() };
        match self.ones.iter_mut().find(|(reduced, _)| *reduced == name) {
            Some((_, units)) => units.push(assertion),
            None => self.ones.push((name, vec![assertion])),
        }
        Ok(())
    }

    fn symbolic_field(&self, name: &str) -> Result<Option<(&Quantity, &[Span])>, DecodeError> {
        let parameter = term(name);
        let mut fields = self.params.iter().zip(&self.spans)
            .filter(|(param, _)| param.quantity == parameter);
        let Some((first, spans)) = fields.next() else {
            return Ok(None);
        };
        if fields.any(|(other, _)| other.value != first.value) {
            return Err(self.refused(format!("conflicting {name}")));
        }
        let ParamValue::Quantity { quantity } = &first.value else {
            return Err(self.refused(format!("nonsymbolic {name}")));
        };
        Ok(Some((quantity, spans)))
    }

    /// Each reduction as the parameter it states: the coarsest of its values, which every one of
    /// them divides, citing every token it was read from. Values of which no one is a multiple
    /// of all the others state no common step, and the record is refused.
    fn reduce(&mut self) -> Result<(), DecodeError> {
        for (name, values) in std::mem::take(&mut self.reductions) {
            let mut coarsest: Option<&Q> = None;
            for (q, _) in &values {
                coarsest = match coarsest {
                    Some(c) if !matches!(q.compare(c), Cmp::Greater) => Some(c),
                    Some(_) | None => Some(q),
                };
            }
            let Some(coarsest) = coarsest.cloned() else {
                continue;
            };
            for (q, _) in &values {
                let divides = match q {
                    Q::Of { sign: Sign::Pos, size } => {
                        matches!(coarsest.over(Sign::Pos, size).floored().part, Part::Whole)
                    }
                    Q::Of { sign: Sign::Neg, .. } | Q::Zero => false,
                };
                if !divides {
                    return Err(self.refused(format!(
                        "states values of {name} of which none is a multiple of all the others"
                    )));
                }
            }
            self.params.push(Param { quantity: term(name), value: ParamValue::Scalar { value: coarsest } });
            self.spans.push(values.iter().map(|(_, at)| *at).collect());
        }
        for (name, units) in std::mem::take(&mut self.ones) {
            let mut spans = Vec::new();
            let mut resolved = None;
            for unit in units {
                spans.push(unit.span);
                let mut dimension = None;
                if let Some(rule) = unit.dimension {
                    if let Some((class, evidence)) = self.symbolic_field(rule.when)? {
                        if class.id().code() == rule.equals.as_bytes() {
                            let (symbol, source) = self.symbolic_field(rule.symbol)?
                                .ok_or_else(|| self.refused(format!("missing {}", rule.symbol)))?;
                            spans.extend_from_slice(evidence);
                            spans.extend_from_slice(source);
                            let quantity = Quantity::of(Scoped::of(rule.registry.as_bytes(), symbol.id().code()));
                            dimension = Some((rule.states, ParamValue::Quantity { quantity }));
                        }
                    }
                }
                let asserted = match (unit.asset, dimension) {
                    (Some(asset), None) => (name, ParamValue::Asset { asset }),
                    (None, Some(binding)) => binding,
                    _ => return Err(self.refused(format!("inconsistent {name} dimension"))),
                };
                if resolved.as_ref().is_some_and(|first| first != &asserted) {
                    return Err(self.refused(format!("states two values of {name}")));
                }
                resolved = Some(asserted);
            }
            if let Some((field, value)) = resolved {
                self.params.push(Param { quantity: term(field), value });
                self.spans.push(spans);
            }
        }
        Ok(())
    }

    fn attach(&mut self, event: &'static str, slot: &'static str, value: AttachedValue, at: Option<Span>) {
        self.attached.push((event, slot, value, at));
    }

    /// A slot of an attached event, read as a decimal. A null fills nothing.
    pub fn event_decimal(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let q = decimal(value)
            .ok_or_else(|| self.refused(format!("states {event} {slot} as {}", value.written())))?;
        self.attach(event, slot, AttachedValue::Decimal(q), Some(value.span()));
        Ok(())
    }

    fn event_instant(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
        read: Option<UtcInstant>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let instant =
            read.ok_or_else(|| self.refused(format!("states {event} {slot} as {}", value.written())))?;
        self.attach(event, slot, AttachedValue::Instant(instant), Some(value.span()));
        Ok(())
    }

    /// A slot of an attached event, read as an RFC 3339 instant on the venue's clock.
    pub fn event_rfc3339(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = stated_text(value).and_then(|text| num::parse_rfc3339(self.venue, &text));
        self.event_instant(event, slot, value, read)
    }

    /// A slot of an attached event, read as whole seconds since the Unix epoch.
    pub fn event_unix_seconds(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = match value.number().map(str::parse::<i64>) {
            Some(Ok(seconds)) => Some(num::unix_secs_instant(self.venue, seconds)),
            Some(Err(_)) | None => None,
        };
        self.event_instant(event, slot, value, read)
    }

    /// A slot of an attached event, read as whole milliseconds since the Unix epoch.
    pub fn event_unix_millis(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = match value.number().map(str::parse::<i64>) {
            Some(Ok(millis)) => Some(num::unix_millis_instant(self.venue, millis)),
            Some(Err(_)) | None => None,
        };
        self.event_instant(event, slot, value, read)
    }

    /// A slot of an attached event, read as a name: a string's text, or a number as written.
    pub fn event_name(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let name = match value.kind() {
            Kind::Null => return Ok(()),
            Kind::Number => value.written().to_owned(),
            Kind::String => match stated_text(value) {
                Some(text) => text.into_owned(),
                None => return Ok(()),
            },
            Kind::Object | Kind::Array | Kind::Flag(_) => {
                return Err(self.refused(format!("states {event} {slot} as {}", value.written())))
            }
        };
        self.attach(event, slot, AttachedValue::Name(name), Some(value.span()));
        Ok(())
    }

    /// A slot of an attached event that holds a value as the venue writes it, with the decimal
    /// it writes where it writes one. An empty text states nothing.
    pub fn event_stated(&mut self, event: &'static str, slot: &'static str, value: Value<'_>) {
        let text = match value.kind() {
            Kind::String => match value.text() {
                Some(text) => text.into_owned(),
                None => return,
            },
            Kind::Number => value.written().to_owned(),
            Kind::Null | Kind::Object | Kind::Array | Kind::Flag(_) => return,
        };
        let written = text.trim();
        if written.is_empty() {
            return;
        }
        let stated = StatedValue { value: num::read_q(written.as_bytes()), text };
        self.attach(event, slot, AttachedValue::Stated(stated), Some(value.span()));
    }

    /// A slot of an attached event that a declared table names by the token's text, whole. A
    /// token the table does not name fills nothing.
    pub fn event_mapped(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
        table: &[(&str, &'static str)],
    ) {
        let Some(text) = value.text() else {
            return;
        };
        if let Some((_, named)) = table.iter().find(|(token, _)| *token == &*text) {
            self.attach(event, slot, AttachedValue::Named(named), Some(value.span()));
        }
    }

    /// A slot of an attached event that a declared table names by the token's text, whole, where
    /// the declaration refuses a word it does not name. A null or an empty text fills nothing.
    pub fn event_mapped_refusing(
        &mut self,
        event: &'static str,
        slot: &'static str,
        value: Value<'_>,
        table: &[(&str, &'static str)],
    ) -> Result<(), DecodeError> {
        let Some(text) = stated_text(value) else {
            return Ok(());
        };
        let Some((_, named)) = table.iter().find(|(token, _)| *token == &*text) else {
            return Err(self.refused(format!("states {event} {slot} as {text:?}, a word its declaration does not map")));
        };
        self.attach(event, slot, AttachedValue::Named(named), Some(value.span()));
        Ok(())
    }

    /// A slot of an attached event the declaration states.
    pub fn event_constant(&mut self, event: &'static str, slot: &'static str, value: &'static str) {
        self.attach(event, slot, AttachedValue::Named(value), None);
    }

    fn take_attached(&mut self, event: &str, slot: &str) -> Option<AttachedValue> {
        let at = self.attached.iter().position(|(e, s, _, _)| *e == event && *s == slot)?;
        Some(self.attached.remove(at).2)
    }

    fn attached_cited(&self, event: &str) -> Cited {
        Cited {
            origin: self.frame.origin.to_owned(),
            channel: self.frame.channel.to_owned(),
            venue: self.venue,
            spans: Vec::new(),
            slots: self
                .attached
                .iter()
                .filter(|(e, _, _, _)| *e == event)
                .filter_map(|(_, slot, _, at)| at.map(|at| (*slot, at)))
                .collect(),
        }
    }

    /// The lifecycle signal a listing's record states beside it, where its kind is stated.
    fn attached_lifecycle(&mut self, listing: &Agreement, out: &mut Stated) -> Result<(), DecodeError> {
        let cited = self.attached_cited("lifecycle");
        let kind = match self.take_attached("lifecycle", "kind") {
            None => return Ok(()),
            Some(AttachedValue::Named(name)) => lifecycle_kind(name)
                .ok_or_else(|| self.refused(format!("names no lifecycle kind {name:?}")))?,
            Some(
                AttachedValue::Decimal(_)
                | AttachedValue::Instant(_)
                | AttachedValue::Name(_)
                | AttachedValue::Stated(_),
            ) => return Err(self.refused("fills a lifecycle kind with another kind of value".into())),
        };
        let detail = match self.take_attached("lifecycle", "detail") {
            Some(AttachedValue::Name(text)) => text,
            None => String::new(),
            Some(
                AttachedValue::Decimal(_)
                | AttachedValue::Instant(_)
                | AttachedValue::Named(_)
                | AttachedValue::Stated(_),
            ) => return Err(self.refused("fills a lifecycle detail with another kind of value".into())),
        };
        let effective_at = match self.take_attached("lifecycle", "effective_at") {
            Some(AttachedValue::Instant(instant)) => Some(instant),
            None => None,
            Some(
                AttachedValue::Decimal(_)
                | AttachedValue::Name(_)
                | AttachedValue::Named(_)
                | AttachedValue::Stated(_),
            ) => return Err(self.refused("fills a lifecycle instant with another kind of value".into())),
        };
        out.cited.push(cited);
        out.events.push(Event::LifecycleSignal {
            origin: self.venue.to_owned(),
            target: listing.clone(),
            kind,
            detail,
            effective_at,
        });
        Ok(())
    }

    /// The determination a listing's record states beside it, where it states whether it is
    /// preliminary: with its value, the determination; final without its value, the settling
    /// of the determination already stated. A preliminary one without its value states nothing.
    fn determination(&mut self, listing: &Agreement, out: &mut Stated) -> Result<(), DecodeError> {
        let cited = self.attached_cited("determination");
        let value = match self.take_attached("determination", "value") {
            None => None,
            Some(AttachedValue::Decimal(q)) => Some(q),
            Some(
                AttachedValue::Instant(_)
                | AttachedValue::Name(_)
                | AttachedValue::Named(_)
                | AttachedValue::Stated(_),
            ) => return Err(self.refused("fills a determination with another kind of value".into())),
        };
        let preliminary = match self.take_attached("determination", "preliminary") {
            None => return Ok(()),
            Some(AttachedValue::Named("true")) => true,
            Some(AttachedValue::Named("false")) => false,
            Some(
                AttachedValue::Named(_)
                | AttachedValue::Decimal(_)
                | AttachedValue::Instant(_)
                | AttachedValue::Name(_)
                | AttachedValue::Stated(_),
            ) => return Err(self.refused("states whether a determination is preliminary otherwise".into())),
        };
        let Some(value) = value else {
            if !preliminary {
                out.cited.push(cited);
                out.events.push(Event::SettlementFinalized { listing: listing.clone() });
            }
            return Ok(());
        };
        let unit = match self.take_attached("determination", "unit") {
            Some(AttachedValue::Named("usd_per_contract")) => num::usd_per_contract(),
            None
            | Some(
                AttachedValue::Named(_)
                | AttachedValue::Decimal(_)
                | AttachedValue::Instant(_)
                | AttachedValue::Name(_)
                | AttachedValue::Stated(_),
            ) => return Err(self.refused("states a determination in no unit it names".into())),
        };
        let label = match self.take_attached("determination", "label") {
            Some(AttachedValue::Name(text)) => text,
            None => String::new(),
            Some(
                AttachedValue::Decimal(_)
                | AttachedValue::Instant(_)
                | AttachedValue::Named(_)
                | AttachedValue::Stated(_),
            ) => return Err(self.refused("fills a determination label with another kind of value".into())),
        };
        let stated_underlying = match self.take_attached("determination", "stated_underlying") {
            Some(AttachedValue::Stated(stated)) => Some(stated),
            None => None,
            Some(
                AttachedValue::Decimal(_)
                | AttachedValue::Instant(_)
                | AttachedValue::Name(_)
                | AttachedValue::Named(_),
            ) => return Err(self.refused("fills a stated underlying with another kind of value".into())),
        };
        out.cited.push(cited);
        out.events.push(Event::Determination {
            listing: listing.clone(),
            value,
            unit,
            basis: None,
            label,
            preliminary,
            stated_underlying,
        });
        Ok(())
    }

    /// A decimal slot the declaration states as the sum of `addends` fields of the record.
    pub fn sum_of(&mut self, slot: &'static str, addends: usize) {
        self.sums.push((slot, vec![None; addends]));
    }

    /// One addend of a slot stated as a sum, read as a decimal. A null is no addend.
    pub fn addend_decimal(
        &mut self,
        slot: &'static str,
        index: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = decimal(value);
        self.addend(slot, index, value, read)
    }

    /// One addend of a slot stated as a sum, read as a whole number of cents.
    pub fn addend_cents(
        &mut self,
        slot: &'static str,
        index: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = cents(value);
        self.addend(slot, index, value, read)
    }

    /// One subtracted term of a slot stated as a difference, read as a decimal. A null is no term.
    pub fn subtrahend_decimal(
        &mut self,
        slot: &'static str,
        index: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = decimal(value).map(|q| q.neg());
        self.addend(slot, index, value, read)
    }

    /// One subtracted term of a slot stated as a difference, read as a whole number of cents.
    pub fn subtrahend_cents(
        &mut self,
        slot: &'static str,
        index: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = cents(value).map(|q| q.neg());
        self.addend(slot, index, value, read)
    }

    fn addend(
        &mut self,
        slot: &'static str,
        index: usize,
        value: Value<'_>,
        read: Option<Q>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let q = read
            .ok_or_else(|| self.refused(format!("states an addend of {slot} as {}", value.written())))?;
        let place = self
            .sums
            .iter_mut()
            .find(|(name, _)| *name == slot)
            .and_then(|(_, addends)| addends.get_mut(index));
        match place {
            Some(place) => {
                *place = Some((q, value.span()));
                Ok(())
            }
            None => Err(self.refused(format!("has no addend {index} of {slot}"))),
        }
    }

    fn refused(&self, why: String) -> DecodeError {
        DecodeError::new(
            self.frame.origin,
            self.frame.channel,
            format!("a {} {} record {why}", self.venue, self.record),
        )
    }

    fn fill(&mut self, slot: &'static str, rank: usize, value: SlotValue, at: Option<Span>) {
        self.slots.push((slot, value, at, rank));
    }

    /// A slot's token, read as a decimal. A null fills nothing; any other token that is not a
    /// decimal is refused, because a slot holds its kind of value or nothing.
    pub fn slot_decimal(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let q = decimal(value)
            .ok_or_else(|| self.refused(format!("states {slot} as {}", value.written())))?;
        self.fill(slot, rank, SlotValue::Decimal(q), Some(value.span()));
        Ok(())
    }

    /// A slot's token, read as a whole number of cents. A null fills nothing.
    pub fn slot_cents(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let q = cents(value)
            .ok_or_else(|| self.refused(format!("states {slot} as {} cents", value.written())))?;
        self.fill(slot, rank, SlotValue::Decimal(q), Some(value.span()));
        Ok(())
    }

    fn slot_instant(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
        read: Option<UtcInstant>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let instant =
            read.ok_or_else(|| self.refused(format!("states {slot} as {}", value.written())))?;
        self.fill(slot, rank, SlotValue::Instant(instant), Some(value.span()));
        Ok(())
    }

    /// A slot's token, read as an RFC 3339 instant on the venue's clock.
    pub fn slot_rfc3339(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = stated_text(value).and_then(|text| num::parse_rfc3339(self.venue, &text));
        self.slot_instant(slot, rank, value, read)
    }

    /// A slot's token, read as whole seconds since the Unix epoch on the venue's clock.
    pub fn slot_unix_seconds(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let read = match value.number().map(str::parse::<i64>) {
            Some(Ok(seconds)) => Some(num::unix_secs_instant(self.venue, seconds)),
            Some(Err(_)) | None => None,
        };
        self.slot_instant(slot, rank, value, read)
    }

    /// A slot's token, read as whole milliseconds since the Unix epoch on the venue's clock.
    pub fn slot_unix_millis(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        // A venue that writes its integers as JSON strings (OKX) writes the same digits.
        let written = match value.kind() {
            Kind::Number => Some(value.written().to_owned()),
            Kind::String => value.text().map(std::borrow::Cow::into_owned),
            Kind::Object | Kind::Array | Kind::Flag(_) | Kind::Null => None,
        };
        let read = match written.as_deref().map(str::parse::<i64>) {
            Some(Ok(millis)) => Some(num::unix_millis_instant(self.venue, millis)),
            Some(Err(_)) | None => None,
        };
        self.slot_instant(slot, rank, value, read)
    }

    /// A slot's token, read as an asset by its code.
    pub fn slot_asset(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let code = stated_text(value)
            .ok_or_else(|| self.refused(format!("states {slot} as {}", value.written())))?;
        self.fill(slot, rank, SlotValue::Asset(num::asset(&code)), Some(value.span()));
        Ok(())
    }

    /// An asset slot the declaration states as a constant code, cited by the record.
    pub fn slot_asset_code(&mut self, slot: &'static str, code: &str) {
        self.fill(slot, 0, SlotValue::Asset(num::asset(code)), None);
    }

    /// A name slot the declaration states as a constant, cited by the record.
    pub fn slot_name_code(&mut self, slot: &'static str, name: &str) {
        self.fill(slot, 0, SlotValue::Name(name.to_owned()), None);
    }

    /// A slot's token, read as the name of an agreement in `registry`.
    pub fn slot_agreement(
        &mut self,
        slot: &'static str,
        registry: &str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        if value.is_null() {
            return Ok(());
        }
        let code = stated_text(value)
            .ok_or_else(|| self.refused(format!("states {slot} as {}", value.written())))?;
        let agreement = Agreement::of(Scoped::of(registry.as_bytes(), code.as_bytes()));
        self.fill(slot, rank, SlotValue::Agreement(agreement), Some(value.span()));
        Ok(())
    }

    /// The conditions under which the record states anything, as its declaration lists them:
    /// for each, whether its token must be one of the declared values (true) or none (false).
    pub fn conditions(&mut self, kinds: &[bool]) {
        self.conditions = kinds.iter().map(|must_be| (*must_be, None)).collect();
    }

    /// The token of one declared condition: whether it is one of the condition's values, as a
    /// string's text or a number as written. A string the venue writes empty is a token like any
    /// other, so a condition can list it (OKX writes an unopened swap's contract as "").
    pub fn condition(&mut self, index: usize, value: Value<'_>, values: &[&str]) {
        let text = match value.kind() {
            Kind::Number => Some(value.written().to_owned()),
            Kind::String => value.text().map(std::borrow::Cow::into_owned),
            Kind::Null | Kind::Object | Kind::Array | Kind::Flag(_) => None,
        };
        let listed = text.is_some_and(|text| values.contains(&text.as_str()));
        if let Some((_, seen)) = self.conditions.get_mut(index) {
            *seen = Some(listed);
        }
    }

    /// The token of a condition on a member being stated at all: whether the venue writes a
    /// number or a text there.
    pub fn condition_stated(&mut self, index: usize, value: Value<'_>) {
        let stated = match value.kind() {
            Kind::Number | Kind::String => true,
            Kind::Null | Kind::Object | Kind::Array | Kind::Flag(_) => false,
        };
        if let Some((_, seen)) = self.conditions.get_mut(index) {
            *seen = Some(stated);
        }
    }

    /// Whether the record states anything: every condition whose token must be one of its
    /// values has such a token, and no condition whose token must be none of them has one.
    pub fn holds(&self) -> bool {
        self.conditions.iter().all(|condition| match condition {
            (true, Some(listed)) => *listed,
            (true, None) => false,
            (false, Some(listed)) => !*listed,
            (false, None) => true,
        })
    }

    /// A slot's token, read as a name: a string's text, or a number as written.
    pub fn slot_name(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
    ) -> Result<(), DecodeError> {
        let name = match value.kind() {
            Kind::Null => return Ok(()),
            Kind::Number => value.written().to_owned(),
            Kind::String => match stated_text(value) {
                Some(text) => text.into_owned(),
                None => return Ok(()),
            },
            Kind::Object | Kind::Array | Kind::Flag(_) => {
                return Err(self.refused(format!("states {slot} as {}", value.written())))
            }
        };
        self.fill(slot, rank, SlotValue::Name(name), Some(value.span()));
        Ok(())
    }

    /// The value of the lowest-ranked place that filled `slot`; every other filling is set aside.
    /// A name slot's token in the venue's own words, stated as the name its declaration maps it
    /// to. A token the map does not name is refused: the declaration says what each word means,
    /// and a word it has not seen means nothing yet.
    pub fn slot_name_mapped(
        &mut self,
        slot: &'static str,
        rank: usize,
        value: Value<'_>,
        table: &[(&str, &str)],
    ) -> Result<(), DecodeError> {
        let token = match value.kind() {
            Kind::Null => return Ok(()),
            Kind::Number => value.written().to_owned(),
            Kind::String => match stated_text(value) {
                Some(text) => text.into_owned(),
                None => return Ok(()),
            },
            Kind::Object | Kind::Array | Kind::Flag(_) => {
                return Err(self.refused(format!("states {slot} as {}", value.written())))
            }
        };
        let Some((_, name)) = table.iter().find(|(written, _)| *written == token) else {
            return Err(self.refused(format!("states {slot} as {token:?}, a word its declaration does not map")));
        };
        self.fill(slot, rank, SlotValue::Name((*name).to_owned()), Some(value.span()));
        self.words.push((slot, token));
        Ok(())
    }

    /// Every fill of a slot read once per element of an array (a book's levels), each with the
    /// element it was read in, in the order of the elements.
    fn take_all(&mut self, slot: &str) -> Vec<(usize, SlotValue)> {
        let (taken, kept): (Vec<_>, Vec<_>) =
            std::mem::take(&mut self.slots).into_iter().partition(|(name, _, _, _)| *name == slot);
        self.slots = kept;
        let mut taken: Vec<(usize, SlotValue)> =
            taken.into_iter().map(|(_, value, _, rank)| (rank, value)).collect();
        taken.sort_by_key(|(rank, _)| *rank);
        taken
    }

    /// A market record states only what its declaration names: a member it neither reads nor
    /// withholds is refused, so a field a venue adds is seen at its first frame and declared,
    /// never folded unread.
    fn market_members(&mut self) -> Result<(), DecodeError> {
        if self.params.is_empty() {
            return Ok(());
        }
        let names = self
            .params
            .iter()
            .map(|param| String::from_utf8_lossy(param.quantity.id().code()).into_owned())
            .collect::<Vec<_>>()
            .join(", ");
        Err(self.refused(format!("states members its declaration does not name: {names}")))
    }

    /// The listing a market record is about.
    fn take_listing(&mut self) -> Result<Agreement, DecodeError> {
        match self.take("listing") {
            Some(SlotValue::Agreement(listing)) => Ok(listing),
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Asset(_) | SlotValue::Name(_)) | None => {
                Err(self.refused("names no listing".into()))
            }
        }
    }

    fn take_name(&mut self, slot: &str) -> Result<Option<String>, DecodeError> {
        match self.take(slot) {
            None => Ok(None),
            Some(SlotValue::Name(name)) => Ok(Some(name)),
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Asset(_) | SlotValue::Agreement(_)) => {
                Err(self.refused(format!("fills {slot} with another kind of value")))
            }
        }
    }

    fn take_instant(&mut self, slot: &str) -> Result<Option<UtcInstant>, DecodeError> {
        match self.take(slot) {
            None => Ok(None),
            Some(SlotValue::Instant(instant)) => Ok(Some(instant)),
            Some(SlotValue::Decimal(_) | SlotValue::Name(_) | SlotValue::Asset(_) | SlotValue::Agreement(_)) => {
                Err(self.refused(format!("fills {slot} with another kind of value")))
            }
        }
    }

    /// A top of book's best level on one side: stated where the record states both its price and
    /// its size and the size is positive. A side quoted with nothing resting, or without its price
    /// or its size, has no best level.
    fn top_levels(&mut self, price: &str, size: &str) -> Vec<(Q, Q)> {
        let prices = self.take_all(price);
        let sizes = self.take_all(size);
        let mut levels = Vec::new();
        for (at, price) in prices {
            let Some((_, size)) = sizes.iter().find(|(size_at, _)| *size_at == at) else {
                continue;
            };
            if let (SlotValue::Decimal(price), SlotValue::Decimal(size)) = (price, size) {
                if size.is_positive() {
                    levels.push((price, size.clone()));
                }
            }
        }
        levels
    }

    /// The levels a record states on one side, each a price and a size read in one element.
    fn side_levels(&mut self, price: &str, size: &str) -> Result<Vec<(Q, Q)>, DecodeError> {
        let prices = self.take_all(price);
        let sizes = self.take_all(size);
        if prices.len() != sizes.len() {
            return Err(self.refused(format!("states {} {price} against {} {size}", prices.len(), sizes.len())));
        }
        let mut levels = Vec::with_capacity(prices.len());
        for ((at, price_value), (size_at, size_value)) in prices.into_iter().zip(sizes) {
            let (SlotValue::Decimal(price_q), SlotValue::Decimal(size_q), true) = (price_value, size_value, at == size_at) else {
                return Err(self.refused(format!("states a level's {price} and {size} in different elements")));
            };
            levels.push((price_q, size_q));
        }
        Ok(levels)
    }

    fn take(&mut self, slot: &str) -> Option<SlotValue> {
        let rank = self
            .slots
            .iter()
            .filter(|(name, _, _, _)| *name == slot)
            .map(|(_, _, _, rank)| *rank)
            .min()?;
        let at = self
            .slots
            .iter()
            .position(|(name, _, _, held)| *name == slot && *held == rank)?;
        let value = self.slots.remove(at).1;
        self.slots.retain(|(name, _, _, _)| *name != slot);
        Some(value)
    }

    fn take_decimal(&mut self, slot: &str) -> Result<Option<Q>, DecodeError> {
        if let Some(at) = self.sums.iter().position(|(name, _)| *name == slot) {
            // A sum is stated where the record states every addend, and not where it states
            // none; a record that states some of them states no sum and is refused.
            let (_, addends) = self.sums.remove(at);
            let stated: Vec<(Q, Span)> = addends.iter().flatten().cloned().collect();
            if stated.is_empty() {
                return Ok(None);
            }
            if stated.len() != addends.len() {
                return Err(self.refused(format!("states some of the addends of {slot}")));
            }
            let mut total = Q::zero();
            for (q, _) in &stated {
                total = total.add(q);
            }
            return Ok(Some(total));
        }
        match self.take(slot) {
            None => Ok(None),
            Some(SlotValue::Decimal(q)) => Ok(Some(q)),
            Some(SlotValue::Instant(_) | SlotValue::Asset(_) | SlotValue::Name(_) | SlotValue::Agreement(_)) => {
                Err(self.refused(format!("fills {slot} with another kind of value")))
            }
        }
    }

    /// Whether the record has stated the parameter `name`.
    pub fn states(&self, name: &str) -> bool {
        let quantity = term(name);
        self.params.iter().any(|param| param.quantity == quantity)
    }

    /// Name the record's subject by a further member of the record, where the venue names it by
    /// several. A record that lacks the member is refused.
    pub fn subject_with(&mut self, part: Option<Value<'_>>) -> Result<(), DecodeError> {
        let Some(part) = part.and_then(stated_text) else {
            return Err(self.refused("lacks a member its subject is named by".into()));
        };
        if let Some((_, subject)) = &mut self.subject {
            *subject = format!("{subject}/{part}");
        }
        Ok(())
    }

    /// Name the record's subject within the record holding it: what the holder names there,
    /// then the record's own name. A record whose holder names nothing there is refused.
    pub fn within(&mut self, holder: Option<Value<'_>>) -> Result<(), DecodeError> {
        let Some(holder) = holder.and_then(stated_text) else {
            return Err(self.refused("is held by a record that does not name it".into()));
        };
        if let Some((_, subject)) = &mut self.subject {
            *subject = format!("{holder}/{subject}");
        }
        Ok(())
    }

    fn push(&mut self, name: &str, value: ParamValue, at: Value<'_>) {
        self.params.push(Param { quantity: term(name), value });
        self.spans.push(vec![at.span()]);
    }

    /// A text the venue states in the message itself: a source named by the field it is in
    /// and by this record's subject, or by the record where it names none.
    fn inline(&mut self, name: &str, registry: &str, text: &str, at: Value<'_>) {
        let named = match &self.subject {
            Some((_, subject)) => subject.as_str(),
            None => self.record,
        };
        let source = Source::of(Scoped::of(registry.as_bytes(), named.as_bytes()));
        let text = Text::from_bytes(text.as_bytes());
        self.push(name, ParamValue::Inline { source, text }, at);
    }

    /// An exact decimal, written as a JSON number or inside a string.
    pub fn decimal(&mut self, name: &str, value: Value<'_>) {
        match decimal(value) {
            Some(q) => self.push(name, ParamValue::Scalar { value: q }, value),
            None => self.unlisted(name, value),
        }
    }

    /// A figure written as a whole number of cents.
    pub fn cents(&mut self, name: &str, value: Value<'_>) {
        match cents(value) {
            Some(q) => self.push(name, ParamValue::Scalar { value: q }, value),
            None => self.unlisted(name, value),
        }
    }

    /// A flag the venue states by naming it in a member of its own: true where the token is
    /// `word`, and nothing stated of it where the token names anything else.
    pub fn flag_when(&mut self, name: &str, word: &str, value: Value<'_>) {
        if value.text().is_some_and(|text| text == word) {
            self.push(name, ParamValue::Flag { value: true }, value);
        }
    }

    /// A canonical `<lower(prefix without leading strip)><sep><value>` quantity built from an
    /// object's prefix and value fields.
    pub fn asset_key(
        &mut self,
        name: &str,
        spec: AssetKeySpec<'_>,
        value: Value<'_>,
    ) {
        let Some(raw_prefix) = value.member(spec.prefix).and_then(stated_text) else {
            return;
        };
        let Some(raw_value) = value.member(spec.value).and_then(stated_text) else {
            return;
        };
        let p_bytes = raw_prefix.as_bytes();
        let s_bytes = spec.strip.as_bytes();
        if p_bytes.len() <= s_bytes.len() || &p_bytes[..s_bytes.len()] != s_bytes {
            return;
        }
        let stripped = &raw_prefix[s_bytes.len()..];
        let key = format!("{}{}{raw_value}", stripped.to_ascii_lowercase(), spec.separator);
        let quantity = Quantity::of(Scoped::of(spec.registry.as_bytes(), key.as_bytes()));
        self.push(name, ParamValue::Quantity { quantity }, value);
    }

    pub fn flag(&mut self, name: &str, value: Value<'_>) {
        match value.flag() {
            Some(flag) => self.push(name, ParamValue::Flag { value: flag }, value),
            None => self.unlisted(name, value),
        }
    }

    /// An instant written as RFC 3339, on the venue's clock.
    pub fn rfc3339(&mut self, name: &str, value: Value<'_>) {
        let read = stated_text(value).and_then(|text| num::parse_rfc3339(self.venue, &text));
        match read {
            Some(instant) => self.push(name, ParamValue::Instant { value: instant }, value),
            None => self.unlisted(name, value),
        }
    }

    /// An instant written as an ISO 8601 date and time, on the venue's clock.
    pub fn iso8601(&mut self, name: &str, value: Value<'_>) {
        let read = stated_text(value).and_then(|text| num::parse_iso8601(self.venue, &text));
        match read {
            Some(instant) => self.push(name, ParamValue::Instant { value: instant }, value),
            None => self.unlisted(name, value),
        }
    }

    /// An instant written as whole seconds since the Unix epoch, on the venue's clock.
    pub fn unix_seconds(&mut self, name: &str, value: Value<'_>) {
        match value.number().map(str::parse::<i64>) {
            Some(Ok(seconds)) => {
                let instant = num::unix_secs_instant(self.venue, seconds);
                self.push(name, ParamValue::Instant { value: instant }, value);
            }
            Some(Err(_)) | None => self.unlisted(name, value),
        }
    }

    /// An instant written as whole milliseconds since the Unix epoch, on the venue's clock.
    pub fn unix_millis(&mut self, name: &str, value: Value<'_>) {
        match value.number().map(str::parse::<i64>) {
            Some(Ok(millis)) => {
                let instant = num::unix_millis_instant(self.venue, millis);
                self.push(name, ParamValue::Instant { value: instant }, value);
            }
            Some(Err(_)) | None => self.unlisted(name, value),
        }
    }

    /// An asset, by its code.
    pub fn asset(&mut self, name: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(code) => self.push(name, ParamValue::Asset { asset: num::asset(&code) }, value),
            None => self.unlisted(name, value),
        }
    }

    /// A text of a source in `registry`.
    pub fn text(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(text) => self.inline(name, registry, &text, value),
            None => self.unlisted(name, value),
        }
    }

    /// Another agreement, by its name in `registry`.
    pub fn agreement(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(id) => {
                let agreement = Agreement::of(Scoped::of(registry.as_bytes(), id.as_bytes()));
                self.push(name, ParamValue::Agreement { agreement }, value);
            }
            None => self.unlisted(name, value),
        }
    }

    /// One of the values a venue names in `registry`.
    pub fn quantity(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(id) => {
                let quantity = Quantity::of(Scoped::of(registry.as_bytes(), id.as_bytes()));
                self.push(name, ParamValue::Quantity { quantity }, value);
            }
            None => self.unlisted(name, value),
        }
    }

    /// A document, by its name in `registry`.
    pub fn source(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(id) => {
                let source = Source::of(Scoped::of(registry.as_bytes(), id.as_bytes()));
                self.push(name, ParamValue::Source { source }, value);
            }
            None => self.unlisted(name, value),
        }
    }

    /// Keep a value as its tokens say, each leaf under its own path from `name`: a number as a
    /// decimal, a flag as a flag, a text as the text of a source named by the venue, the
    /// record and the path.
    pub fn unlisted(&mut self, name: &str, value: Value<'_>) {
        let mut pending = vec![(name.to_owned(), value)];
        while let Some((name, value)) = pending.pop() {
            match value.kind() {
                Kind::Object => {
                    let from = pending.len();
                    for member in value.members() {
                        if let Some(key) = member.name() {
                            pending.push((format!("{name}.{key}"), member));
                        }
                    }
                    pending[from..].reverse();
                }
                Kind::Array => {
                    let from = pending.len();
                    for (index, element) in value.elements().enumerate() {
                        pending.push((format!("{name}[{index}]"), element));
                    }
                    pending[from..].reverse();
                }
                Kind::Number => match decimal(value) {
                    Some(q) => self.push(&name, ParamValue::Scalar { value: q }, value),
                    None => self.written(&name, value.written(), value),
                },
                Kind::Flag(flag) => self.push(&name, ParamValue::Flag { value: flag }, value),
                Kind::String => {
                    if let Some(text) = stated_text(value) {
                        self.written(&name, &text, value);
                    }
                }
                Kind::Null => {}
            }
        }
    }

    fn written(&mut self, name: &str, text: &str, at: Value<'_>) {
        let registry = format!("{} {}_field:{name}", self.venue, self.record);
        self.inline(name, &registry, text, at);
    }

    fn cited(&mut self) -> Cited {
        Cited {
            origin: self.frame.origin.to_owned(),
            channel: self.frame.channel.to_owned(),
            venue: self.venue,
            spans: std::mem::take(&mut self.spans),
            slots: self
                .slots
                .iter()
                .filter_map(|(slot, _, at, _)| at.map(|at| (*slot, at)))
                .chain(self.sums.iter().flat_map(|(slot, addends)| {
                    addends.iter().flatten().map(move |(_, at)| (*slot, *at))
                }))
                .collect(),
        }
    }

    fn subject(&self) -> Result<Agreement, DecodeError> {
        let (registry, subject) = self
            .subject
            .as_ref()
            .ok_or_else(|| self.refused("declares terms of no subject".into()))?;
        Ok(Agreement::of(Scoped::of(registry.as_bytes(), subject.as_bytes())))
    }

    /// The legs of a listing the venue states as a combination of others: the declaration names
    /// the parameter that holds each leg's instrument (an agreement, in the order the venue
    /// lists the legs) and the one that holds its side, with the side's token for a leg held
    /// long and for one held short. One of each leg to one of the whole. A record that states
    /// instruments and sides of different counts, or a side that is neither token, is refused.
    fn legs(&self, [instrument, side, long, short]: [&str; 4]) -> Result<Vec<Leg>, DecodeError> {
        // An element of a list the venue writes is stated under the field's name and its place,
        // `name[0]`, `name[1]`, so the legs are read in the venue's order until neither is stated.
        let stated = |name: &str, index: usize| {
            let named = term(&format!("{name}[{index}]"));
            self.params.iter().find(|param| param.quantity == named).map(|param| &param.value)
        };
        let mut legs = Vec::new();
        loop {
            let index = legs.len();
            let (agreement, sign) = match (stated(instrument, index), stated(side, index)) {
                (None, None) => break,
                (Some(ParamValue::Agreement { agreement }), Some(ParamValue::Quantity { quantity })) => {
                    let token = quantity.id().code();
                    if token == long.as_bytes() {
                        (agreement, Sign::Pos)
                    } else if token == short.as_bytes() {
                        (agreement, Sign::Neg)
                    } else {
                        return Err(self.refused(format!("states the side of leg {index} as neither declared token")));
                    }
                }
                (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) => {
                    return Err(self.refused(format!("states leg {index} without both its instrument and its side")));
                }
            };
            legs.push(Leg {
                instrument: Asset::of(Scoped::of(agreement.id().registry(), agreement.id().code())),
                sign,
                ratio: exact::num::PosQ::one(),
            });
        }
        Ok(legs)
    }

    /// End the statement as the declaration of a listing constituted by the source `code` of
    /// `registry`, with the legs it states where the declaration names them, and, where the
    /// declaration names the field whose words name the outcome the listing pays on and the
    /// record states that field, the parameter saying so: `outcome`, naming that field as a
    /// declared parameter. A record that states no parameter of the listing declares nothing of
    /// it; what it states beside the listing (a lifecycle signal, a determination) stands.
    pub fn listing(
        mut self,
        registry: &str,
        code: &str,
        legs: Option<[&str; 4]>,
        outcome: Option<&str>,
        determination_first: bool,
        out: &mut Stated,
    ) -> Result<(), DecodeError> {
        self.reduce()?;
        let listing = self.subject()?;
        let legs = match legs {
            Some(named) => self.legs(named)?,
            None => Vec::new(),
        };
        // The role is read from the named field's own token: that the record states the field.
        if let Some(field) = outcome {
            if let Some(at) = self.params.iter().position(|p| p.quantity == term(field)) {
                let spans = self.spans.get(at).cloned().ok_or_else(|| self.refused("a parameter with no citation".into()))?;
                self.params.push(Param {
                    quantity: term("outcome"),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(b"declared parameter", field.as_bytes())),
                    },
                });
                self.spans.push(spans);
            }
        }
        if !self.params.is_empty() {
            out.cited.push(self.cited());
            out.events.push(Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: Source::of(Scoped::of(registry.as_bytes(), code.as_bytes())),
                params: std::mem::take(&mut self.params),
                legs,
            });
        }
        if determination_first {
            self.determination(&listing, out)?;
            self.attached_lifecycle(&listing, out)
        } else {
            self.attached_lifecycle(&listing, out)?;
            self.determination(&listing, out)
        }
    }

    /// End the statement as terms of an agreement that listings are under.
    pub fn agreement_terms(mut self, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        if self.reduced_alone && self.params.is_empty() {
            return Ok(());
        }
        let agreement = self.subject()?;
        out.cited.push(self.cited());
        out.events.push(Event::AgreementTerms { agreement, params: self.params });
        Ok(())
    }

    /// A numbered private account uses the same identity on REST and the binary socket.
    pub fn subaccount(&mut self, value: Option<Value<'_>>) -> Result<(), DecodeError> {
        let token = value.and_then(|v| v.number())
            .ok_or_else(|| self.refused("lacks an integer subaccount".into()))?;
        let number = token.parse().map_err(|why| self.refused(format!("invalid subaccount: {why}")))?;
        let account = subaccount_label(self.frame.account, Some(number)).map_err(|why| self.refused(why))?;
        self.account = std::borrow::Cow::Owned(account);
        Ok(())
    }

    /// A whole schedule must state each column once. Extra members could otherwise
    /// impersonate a named rate via an undeclared dotted path.
    pub fn require_columns(&self, value: Value<'_>, columns: &[&str]) -> Result<(), DecodeError> {
        let mut missing = columns.to_vec();
        for member in value.members() {
            let name = member.name().ok_or_else(|| self.refused("unnamed column".into()))?;
            let Some(index) = missing.iter().position(|column| *column == name) else {
                return Err(self.refused(format!("unexpected or repeated column {name}")));
            };
            missing.swap_remove(index);
        }
        if !missing.is_empty() {
            return Err(self.refused(format!("missing columns {missing:?}")));
        }
        Ok(())
    }

    /// Named decimal observations, each cited to its own original token.
    pub fn decimal_map(&mut self, name: &str, column: Value<'_>) -> Result<(), DecodeError> {
        if column.kind() != Kind::Object {
            return Err(self.refused(format!("{name} requires a map")));
        }
        let mut keys = std::collections::BTreeSet::new();
        for member in column.members() {
            let key = member.name().filter(|key| !key.is_empty())
                .ok_or_else(|| self.refused(format!("{name} has an empty key")))?;
            let field = format!("{name}.{key}");
            if !keys.insert(key) {
                return Err(self.refused(format!("repeats {field}")));
            }
            let value = decimal(member).ok_or_else(|| self.refused(format!("{field} requires a decimal")))?;
            self.push(&field, ParamValue::Scalar { value }, member);
        }
        Ok(())
    }

    /// End the statement as terms of the frame's account at the venue, scoped by the subject.
    /// `whole` where the record is the venue's whole statement of that scope, so that a
    /// quantity it no longer states is withdrawn.
    pub fn account_terms(mut self, whole: bool, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        let scope = self.subject()?;
        out.cited.push(self.cited());
        out.events.push(Event::AccountTerms {
            replace_scope: whole,
            origin: self.venue.to_owned(),
            account: self.account.into_owned(),
            scope,
            params: self.params,
        });
        Ok(())
    }

    /// End the statement as the settlement of a position in a binary market: the revenue the
    /// venue paid and the redemption of each YES and NO pair (the smaller count, one unit
    /// each) as cash postings, with the inputs of their declared terms (the counts, and the
    /// payouts the result implies); the position the settlement closes (NO less YES); and the
    /// determination, where the venue states the YES side's payout. A result its schema does
    /// not name is refused. Members the declaration neither types nor withholds are kept as the
    /// settlement's terms.
    pub fn settlement(mut self, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        let cited = self.cited();
        let listing = match self.take("listing") {
            Some(SlotValue::Agreement(listing)) => listing,
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Asset(_) | SlotValue::Name(_))
            | None => return Err(self.refused("names no market".into())),
        };
        let result = match self.take("result") {
            Some(SlotValue::Name(result)) => result,
            None => String::new(),
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Asset(_) | SlotValue::Agreement(_)) => {
                return Err(self.refused("fills result with another kind of value".into()))
            }
        };
        let yes = self
            .take_decimal("yes_count")?
            .ok_or_else(|| self.refused("states no YES count".into()))?;
        let no = self
            .take_decimal("no_count")?
            .ok_or_else(|| self.refused("states no NO count".into()))?;
        let revenue = self
            .take_decimal("revenue")?
            .ok_or_else(|| self.refused("states no revenue".into()))?;
        let value = self.take_decimal("value")?;
        let asset = match self.take("asset") {
            Some(SlotValue::Asset(asset)) => asset,
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Name(_) | SlotValue::Agreement(_))
            | None => return Err(self.refused("names no asset".into())),
        };
        let at = match self.take("at") {
            None => None,
            Some(SlotValue::Instant(instant)) => Some(instant),
            Some(SlotValue::Decimal(_) | SlotValue::Asset(_) | SlotValue::Name(_) | SlotValue::Agreement(_)) => {
                return Err(self.refused("fills at with another kind of value".into()))
            }
        };
        let payouts = match result.as_str() {
            "yes" => Some((Q::one(), Q::zero())),
            "no" => Some((Q::zero(), Q::one())),
            "scalar" => value.clone().map(|paid| {
                let rest = Q::one().sub(&paid);
                (paid, rest)
            }),
            "" => None,
            other => return Err(self.refused(format!("states a result {other:?} its schema does not name"))),
        };
        let venue = self.venue;
        let account = self.frame.account;
        let code = String::from_utf8_lossy(listing.id().code()).into_owned();
        let identity = |kind: &str| crate::accounting::identity(&[venue, account, kind, code.as_str()]);
        let inputs = |posting_id: String, kind: &str, occurrence: &str, inputs: Vec<(String, Q)>| {
            view::PostingInputs {
                occurrence_id: identity(occurrence),
                record_id: code.clone(),
                posting_id,
                kind: kind.to_owned(),
                listing: listing.clone(),
                inputs,
                effective_at: at.clone(),
                order_id: None,
            }
        };
        let settle = format!("settle:{code}");
        let pair = format!("pair:{code}");
        let resolution = format!("resolution:{code}");
        let push = |out: &mut Stated, event: Event| {
            out.cited.push(cited.clone());
            out.events.push(event);
        };
        push(out, Event::CashPosting {
            origin: venue.to_owned(),
            account: account.to_owned(),
            asset: asset.clone(),
            posting_id: settle.clone(),
            amount: revenue,
            kind: "settlement_revenue".to_owned(),
            effective_at: at.clone(),
            order: None,
        });
        push(out, Event::CashPosting {
            origin: venue.to_owned(),
            account: account.to_owned(),
            asset: asset.clone(),
            posting_id: pair.clone(),
            amount: yes.min(&no),
            kind: "pair_redemption".to_owned(),
            effective_at: at.clone(),
            order: None,
        });
        push(out, Event::AccountEvidence {
            origin: venue.to_owned(),
            account: account.to_owned(),
            asset: asset.clone(),
            fact: view::AccountFact::PostingInputs {
                posting: inputs(
                    pair,
                    "pair_redemption",
                    "settlement-pair",
                    vec![("yes_count".to_owned(), yes.clone()), ("no_count".to_owned(), no.clone())],
                ),
            },
        });
        if let Some((yes_payout, no_payout)) = payouts {
            push(out, Event::AccountEvidence {
                origin: venue.to_owned(),
                account: account.to_owned(),
                asset,
                fact: view::AccountFact::PostingInputs {
                    posting: inputs(
                        settle,
                        "settlement_revenue",
                        "settlement-revenue",
                        vec![
                            ("yes_count".to_owned(), yes.clone()),
                            ("yes_payout".to_owned(), yes_payout),
                            ("no_count".to_owned(), no.clone()),
                            ("no_payout".to_owned(), no_payout),
                        ],
                    ),
                },
            });
        }
        push(out, Event::PositionEvidence {
            origin: venue.to_owned(),
            account: account.to_owned(),
            fact: view::PositionFact::Posting {
                listing: listing.clone(),
                posting_id: resolution.clone(),
                quantity: no.sub(&yes),
            },
        });
        push(out, Event::PositionEvidence {
            origin: venue.to_owned(),
            account: account.to_owned(),
            fact: view::PositionFact::PostingInputs {
                posting: inputs(
                    resolution,
                    "settlement_position",
                    "settlement-position",
                    vec![("yes_count".to_owned(), yes), ("no_count".to_owned(), no)],
                ),
            },
        });
        if let Some(value) = value {
            push(out, Event::Determination {
                listing: listing.clone(),
                value,
                unit: num::usd_per_contract(),
                basis: None,
                label: result,
                preliminary: false,
                stated_underlying: None,
            });
        }
        if !self.params.is_empty() {
            push(out, Event::AccountTerms {
                replace_scope: false,
                origin: venue.to_owned(),
                account: account.to_owned(),
                scope: Agreement::of(Scoped::of(format!("{venue} settlement").as_bytes(), code.as_bytes())),
                params: std::mem::take(&mut self.params),
            });
        }
        Ok(())
    }

    /// End the statement as cash moved into or out of the frame's account by a transfer the
    /// venue records: the cash posting, signed by its direction, and the inputs the declared
    /// cash_transfer posting term reads (the instructed amount and the direction), both under the
    /// posting id the declared prefix and the venue's record id make. Members the declaration
    /// neither types nor withholds are kept as terms of that transfer.
    pub fn cash_transfer(mut self, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        let cited = self.cited();
        let name = |this: &mut Self, slot: &str| match this.take(slot) {
            Some(SlotValue::Name(name)) => Ok(name),
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Asset(_) | SlotValue::Agreement(_)) | None => {
                Err(this.refused(format!("states no {slot}")))
            }
        };
        let id = name(&mut self, "id")?;
        let kind = name(&mut self, "kind")?;
        let prefix = name(&mut self, "posting")?;
        let direction = match name(&mut self, "direction")?.as_str() {
            "in" => Q::one(),
            "out" => Q::one().neg(),
            other => return Err(self.refused(format!("moves cash {other:?}, neither in nor out"))),
        };
        let amount = self
            .take_decimal("amount")?
            .ok_or_else(|| self.refused("states no amount".into()))?;
        let asset = match self.take("asset") {
            Some(SlotValue::Asset(asset)) => asset,
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Name(_) | SlotValue::Agreement(_)) | None => {
                return Err(self.refused("names no asset".into()))
            }
        };
        let at = match self.take("at") {
            None => None,
            Some(SlotValue::Instant(instant)) => Some(instant),
            Some(SlotValue::Decimal(_) | SlotValue::Asset(_) | SlotValue::Name(_) | SlotValue::Agreement(_)) => {
                return Err(self.refused("fills at with another kind of value".into()))
            }
        };
        let venue = self.venue;
        let account = self.frame.account;
        let posting_id = format!("{prefix}:{id}");
        out.cited.push(cited.clone());
        out.events.push(Event::CashPosting {
            origin: venue.to_owned(),
            account: account.to_owned(),
            asset: asset.clone(),
            posting_id: posting_id.clone(),
            amount: amount.mul(&direction),
            kind: kind.clone(),
            effective_at: at.clone(),
            order: None,
        });
        out.cited.push(cited.clone());
        out.events.push(Event::AccountEvidence {
            origin: venue.to_owned(),
            account: account.to_owned(),
            asset,
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: crate::accounting::identity(&[
                        venue,
                        account,
                        kind.as_str(),
                        id.as_str(),
                    ]),
                    record_id: id.clone(),
                    posting_id,
                    kind: "cash_transfer".to_owned(),
                    listing: Agreement::of(Scoped::of(
                        format!("{venue} account").as_bytes(),
                        account.as_bytes(),
                    )),
                    inputs: vec![
                        ("instructed_amount".to_owned(), amount),
                        ("direction".to_owned(), direction),
                    ],
                    effective_at: at,
                    order_id: None,
                },
            },
        });
        if !self.params.is_empty() {
            out.cited.push(cited);
            out.events.push(Event::AccountTerms {
                replace_scope: false,
                origin: venue.to_owned(),
                account: account.to_owned(),
                scope: Agreement::of(Scoped::of(
                    format!("{venue} {}", self.record).as_bytes(),
                    id.as_bytes(),
                )),
                params: std::mem::take(&mut self.params),
            });
        }
        Ok(())
    }

    /// End the statement as one frame's statement of a listing's book: the whole book
    /// ("snapshot"), or changes to its levels ("update"), each level's new resting size, zero
    /// where the level is gone, with the venue's sequence where it numbers its frames. The levels
    /// are stated per side, one per element of the venue's arrays, or each with its side. Changes
    /// one frame states for one listing are one atomic batch, so a frame that states them record
    /// by record extends the batch its previous record began.
    pub fn book(mut self, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        self.market_members()?;
        let cited = self.cited();
        let listing = self.take_listing()?;
        let book = self.take_name("book")?.ok_or_else(|| self.refused("states no book".into()))?;
        let extent = match self.take_name("extent")?.as_deref() {
            Some("full") => BookExtent::Full,
            Some("top") => BookExtent::Top,
            Some(other) => return Err(self.refused(format!("states a book's extent {other:?}, neither full nor top"))),
            None => return Err(self.refused("states no book extent".into())),
        };
        let sequence = match self.take_name("sequence")? {
            None => None,
            Some(written) => Some(
                written
                    .parse::<u64>()
                    .map_err(|_| self.refused(format!("numbers its frame {written:?}, not a whole number")))?,
            ),
        };
        let top = matches!(extent, BookExtent::Top);
        let (bids, asks) = if top {
            (self.top_levels("bid_price", "bid_size"), self.top_levels("ask_price", "ask_size"))
        } else {
            (self.side_levels("bid_price", "bid_size")?, self.side_levels("ask_price", "ask_size")?)
        };
        let sides = self.take_all("side");
        let prices = self.take_all("price");
        let sizes = self.take_all("size");
        if sides.len() != prices.len() || prices.len() != sizes.len() {
            return Err(self.refused("states a level without its side, price or size".into()));
        }
        let mut sided = Vec::with_capacity(sides.len());
        for (((at, side), (price_at, price)), (size_at, size)) in sides.into_iter().zip(prices).zip(sizes) {
            let (SlotValue::Name(side), SlotValue::Decimal(price), SlotValue::Decimal(size), true) =
                (side, price, size, at == price_at && at == size_at)
            else {
                return Err(self.refused("states a level's side, price and size in different elements".into()));
            };
            let side = match side.as_str() {
                "bid" => Side::Buy,
                "ask" => Side::Sell,
                other => return Err(self.refused(format!("names a level's side {other:?}, neither bid nor ask"))),
            };
            sided.push((side, price, size));
        }
        // A top of book that quotes neither side states nothing: it is no statement that the book
        // is empty, which only a full book states.
        if top && bids.is_empty() && asks.is_empty() && sided.is_empty() {
            return match book.as_str() {
                "snapshot" => Ok(()),
                "update" => Err(self.refused("states changes to a top of book, which has no levels to change".into())),
                other => Err(self.refused(format!("states a book {other:?}, neither snapshot nor update"))),
            };
        }
        let origin = self.frame.origin.to_owned();
        let stream_id = self.frame.stream_id;
        let levels = bids
            .into_iter()
            .map(|(price, qty)| (Side::Buy, price, qty))
            .chain(asks.into_iter().map(|(price, qty)| (Side::Sell, price, qty)))
            .chain(sided);
        match book.as_str() {
            "snapshot" => {
                let (mut bid_levels, mut ask_levels) = (Vec::new(), Vec::new());
                for (side, price, qty) in levels {
                    match side {
                        Side::Buy => bid_levels.push(BookLevel { price, qty }),
                        Side::Sell => ask_levels.push(BookLevel { price, qty }),
                    }
                }
                out.cited.push(cited);
                out.events.push(Event::BookSnapshot {
                    origin,
                    stream_id,
                    listing,
                    extent,
                    bids: bid_levels,
                    asks: ask_levels,
                    sequence,
                });
            }
            "update" => {
                if matches!(extent, BookExtent::Top) {
                    return Err(self.refused("states changes to a top of book, which has no levels to change".into()));
                }
                let updates: Vec<LevelUpdate> = levels
                    .map(|(side, price, qty)| LevelUpdate { side, price, qty, op: LevelOp::SetLevel })
                    .collect();
                if let Some(Event::BookUpdates { stream_id: last_stream, listing: last_listing, updates: batch, sequence: last_sequence, .. }) =
                    out.events.last_mut()
                {
                    if *last_stream == stream_id && *last_listing == listing && *last_sequence == sequence {
                        batch.extend(updates);
                        if let Some(batch_cited) = out.cited.last_mut() {
                            batch_cited.spans.extend(cited.spans);
                            batch_cited.slots.extend(cited.slots);
                        }
                        return Ok(());
                    }
                }
                out.cited.push(cited);
                out.events.push(Event::BookUpdates { origin, stream_id, listing, updates, sequence });
            }
            other => return Err(self.refused(format!("states a book {other:?}, neither snapshot nor update"))),
        }
        Ok(())
    }

    /// End the statement as a change in a listing's lifecycle: the listing, the kind its
    /// declaration maps the venue's word to, the venue's own word as the detail where no other
    /// place states one, and when the change took effect where the venue states that.
    pub fn lifecycle(mut self, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        self.market_members()?;
        let cited = self.cited();
        let target = self.take_listing()?;
        let word = self.words.iter().find(|(slot, _)| *slot == "kind").map(|(_, word)| word.clone());
        let Some(kind) = self.take_name("kind")? else {
            return Err(self.refused("states no lifecycle kind".into()));
        };
        let Some(kind) = lifecycle_kind(&kind) else {
            return Err(self.refused(format!("names a lifecycle kind {kind:?} the desk has none of")));
        };
        let Some(detail) = self.take_name("detail")?.or(word) else {
            return Err(self.refused("states its lifecycle change in no words of the venue".into()));
        };
        let effective_at = self.take_instant("at")?;
        out.cited.push(cited);
        out.events.push(Event::LifecycleSignal { origin: self.frame.origin.to_owned(), target, kind, detail, effective_at });
        Ok(())
    }

    /// End the statement as a public trade on a listing: the taker's side where the venue states
    /// it, the price, the quantity in the listing's contracts, the venue's trade id where it
    /// states one, and when it traded.
    pub fn trade(mut self, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        self.market_members()?;
        let cited = self.cited();
        let listing = self.take_listing()?;
        // "unknown" is the venue stating that it does not know which side took.
        let side = match self.take_name("side")?.as_deref() {
            None | Some("unknown") => None,
            Some("buy") => Some(Side::Buy),
            Some("sell") => Some(Side::Sell),
            Some(other) => return Err(self.refused(format!("names a taker side {other:?}, neither buy, sell nor unknown"))),
        };
        let price = self.take_decimal("price")?.ok_or_else(|| self.refused("states no price".into()))?;
        let qty = self.take_decimal("quantity")?.ok_or_else(|| self.refused("states no quantity".into()))?;
        // A venue that names its trades states the name; one that does not (Polymarket's
        // last_trade_price carries an empty transaction_hash) states a print all the same, and
        // its id is empty, as it is on every reader of a venue's unnamed print.
        let mut trade_id = String::new();
        if let Some(id) = self.take_name("id")? {
            trade_id = id;
        }
        let event_ts = self.take_instant("at")?;
        out.cited.push(cited);
        out.events.push(Event::TradePrint {
            origin: self.frame.origin.to_owned(),
            listing,
            side,
            price,
            qty,
            trade_id,
            event_ts,
            sending_ts: None,
        });
        Ok(())
    }

    /// End the statement as a value of a series its publisher states continuously: the value as
    /// the venue writes it, in the unit its declaration states (`declared`: a pure number, a
    /// probability, a count, or an amount of an asset, each scaled by a power of ten), at the
    /// instant the publisher says it is the value at.
    pub fn tick(mut self, out: &mut Stated, declared: TickUnit) -> Result<(), DecodeError> {
        self.reduce()?;
        self.market_members()?;
        let cited = self.cited();
        let publisher = self.take_name("publisher")?.ok_or_else(|| self.refused("names no publisher".into()))?;
        let measure = self.take_name("measure")?.ok_or_else(|| self.refused("names no measure".into()))?;
        let series = self.take_name("series")?.ok_or_else(|| self.refused("names no series".into()))?;
        let value = self.take_decimal("value")?.ok_or_else(|| self.refused("states no value".into()))?;
        let stated = match self.take("asset") {
            None => None,
            Some(SlotValue::Asset(asset)) => Some(asset),
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Name(_) | SlotValue::Agreement(_)) => {
                return Err(self.refused("fills asset with another kind of value".into()))
            }
        };
        let unit = declared_unit(declared, &series, stated).map_err(|why| self.refused(why.into()))?;
        let valid_at = self.take_instant("at")?;
        out.cited.push(cited);
        out.events.push(Event::StreamTick {
            party: exact::name::Party::of(Scoped::of(b"party", publisher.as_bytes())),
            quantity: Quantity::of(Scoped::of(measure.as_bytes(), series.as_bytes())),
            stream_label: series,
            value,
            unit,
            valid_at,
        });
        Ok(())
    }

    /// End the statement as an attestation of the frame's account's balance in one asset, from
    /// the slots the record filled. A balance names its asset.
    pub fn balance(mut self, out: &mut Stated) -> Result<(), DecodeError> {
        self.reduce()?;
        let cited = self.cited();
        let asset = match self.take("asset") {
            Some(SlotValue::Asset(asset)) => asset,
            Some(SlotValue::Decimal(_) | SlotValue::Instant(_) | SlotValue::Name(_) | SlotValue::Agreement(_)) | None => {
                return Err(self.refused("names no asset".into()))
            }
        };
        let total_cash = self.take_decimal("total_cash")?;
        let available = self.take_decimal("available")?;
        let hold = self.take_decimal("hold")?;
        let net_liquidation = self.take_decimal("net_liquidation")?;
        let as_of = match self.take("as_of") {
            None => None,
            Some(SlotValue::Instant(instant)) => Some(instant),
            Some(SlotValue::Decimal(_) | SlotValue::Asset(_) | SlotValue::Name(_) | SlotValue::Agreement(_)) => {
                return Err(self.refused("fills as_of with another kind of value".into()))
            }
        };
        let includes = match self.take("includes") {
            None => None,
            Some(SlotValue::Name(name)) => Some(name),
            Some(SlotValue::Decimal(_) | SlotValue::Asset(_) | SlotValue::Instant(_) | SlotValue::Agreement(_)) => {
                return Err(self.refused("fills includes with another kind of value".into()))
            }
        };
        // A restricted statement can omit the account-wide total and state only its
        // numbered account balances. There is then no root attestation to retain.
        if total_cash.is_none() && available.is_none() && hold.is_none() && net_liquidation.is_none()
            && as_of.is_none() && includes.is_none() && self.params.is_empty()
        {
            return Ok(());
        }
        out.cited.push(cited);
        out.events.push(Event::BalanceAttested {
            origin: self.venue.to_owned(),
            account: self.account.into_owned(),
            asset,
            total_cash,
            available,
            hold,
            net_liquidation,
            as_of,
            includes,
            params: self.params,
        });
        Ok(())
    }
}

/// A message's byte form is its declared name, so the form does not depend on how many messages
/// this build declares or in what order: a name this build does not declare is not a message.
impl view::encoding::Encoded for Message {
    fn encode(&self, out: &mut Vec<u8>) {
        view::encoding::Encoded::encode(&self.name().to_owned(), out);
    }
    fn decode(input: &mut view::encoding::Input<'_>) -> Result<Self, view::encoding::Malformed> {
        let name = <String as view::encoding::Encoded>::decode(input)?;
        match Message::named(&name) {
            Some(message) => Ok(message),
            None => view::encoding::malformed("Message"),
        }
    }
    fn form(form: &mut view::encoding::Form) {
        // Written by name, so a message added later needs nothing here.
        form.stated(std::any::type_name::<Self>(), |form| {
            form.word("by name: ");
            form.of::<String>();
        });
    }
}
