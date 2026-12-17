//! Writes the readers of declared messages.
//!
//! A source declaration (`rows/sources/<origin>.json`) states the records its venue's messages
//! hold: for each record, which member names its subject, what each field states and how its
//! token encodes the value, which fields are live state that a declaration of terms leaves out,
//! and the passage of the venue's own schema that defines the record (`"records"`). It states
//! each message by where its records sit in the payload, citing the schema of the reply
//! (`"messages"`). This program turns those statements into Rust: one function per record that
//! matches each member name it declares and calls the typed read for it, and one per message
//! that walks to each record. `src/message.rs` includes the result; nothing reads a declared
//! record's layout while the program runs.
//!
//! A member of a record that the declaration neither types nor withholds is kept as its token
//! says, under its path, so a field a venue adds is stated the day it appears.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use serde_json::Value;

#[path = "build_sbe.rs"]
mod sbe;

/// One step of a path into a record: `.name`, `[*]`, or `[n]`, the element at position `n` of
/// an array the venue writes as a tuple (a book level's `[action, price, amount]`).
#[derive(Clone, Debug, PartialEq, Eq)]
enum Step {
    Member(String),
    Each,
    Index(usize),
}

/// The paths this program reads: `$`, then member names and `[*]` (RFC 9535's name and
/// wildcard selectors, in its shorthand). A name is letters, digits, `_` and `-`.
fn path(text: &str) -> Result<Vec<Step>, String> {
    let bytes = text.as_bytes();
    let bad = || format!("{text:?} is not a path of member names, [*] and [n] from $");
    if bytes.first() != Some(&b'$') {
        return Err(bad());
    }
    let mut steps = Vec::new();
    let mut i = 1;
    while i < bytes.len() {
        match bytes[i] {
            b'.' => {
                let from = i + 1;
                let mut to = from;
                while let Some(b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_' | b'-') =
                    bytes.get(to)
                {
                    to += 1;
                }
                if to == from {
                    return Err(bad());
                }
                steps.push(Step::Member(text[from..to].to_owned()));
                i = to;
            }
            b'[' if bytes.get(i..i + 3) == Some(b"[*]".as_slice()) => {
                steps.push(Step::Each);
                i += 3;
            }
            b'[' => {
                let from = i + 1;
                let mut to = from;
                while let Some(b'0'..=b'9') = bytes.get(to) {
                    to += 1;
                }
                if to == from || bytes.get(to) != Some(&b']') {
                    return Err(bad());
                }
                steps.push(Step::Index(text[from..to].parse().map_err(|_| bad())?));
                i = to + 1;
            }
            _ => return Err(bad()),
        }
    }
    Ok(steps)
}

/// How a token encodes a field's value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Encoding {
    Decimal,
    /// A whole number of cents.
    Cents,
    Flag,
    Rfc3339,
    /// An ISO 8601 date and time as venues also write it: a space for the `T`, an offset of
    /// hours alone. Read as a parameter only.
    Iso8601,
    UnixSeconds,
    UnixMillis,
    Asset,
    /// A name as the token writes it: a string's text, or a number as written.
    Name,
    /// A value of any shape, kept as its tokens say under the declared name: each leaf under its
    /// path from it.
    Tree,
    DecimalMap,
    /// The asset a figure is in, by its code, stated by the figure's token being there: the unit
    /// the venue's schema gives that field.
    Denomination(String),
    /// The text of a source in this registry, named by the record's subject.
    Text(String),
    Agreement(String),
    Quantity(String),
    Source(String),
    /// A flag that holds where the token is this word: the venue states the parameter by naming
    /// it in a member of its own (a product's status "limit_only"), and a token naming anything
    /// else states nothing of it.
    FlagWhen(String),
    /// A canonical `<lower(prefix.strip_prefix)><sep><value>` quantity built from an object's
    /// prefix and value fields (e.g. PMUS `assetPriceTerms.asset` -> `"commodity:gold"`).
    AssetKey(Box<AssetKeyFields>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AssetKeyFields {
    registry: String,
    prefix: String,
    strip: String,
    value: String,
    separator: String,
}

fn encoding(stated: &Value) -> Result<Encoding, String> {
    if let Some(name) = stated.as_str() {
        return match name {
            "decimal" => Ok(Encoding::Decimal),
            "cents" => Ok(Encoding::Cents),
            "flag" => Ok(Encoding::Flag),
            "rfc3339" => Ok(Encoding::Rfc3339),
            "iso8601" => Ok(Encoding::Iso8601),
            "unix_seconds" => Ok(Encoding::UnixSeconds),
            "unix_millis" => Ok(Encoding::UnixMillis),
            "asset" => Ok(Encoding::Asset),
            "name" => Ok(Encoding::Name),
            "decimal_map" => Ok(Encoding::DecimalMap),
            "tree" => Ok(Encoding::Tree),
            _ => Err(format!("unknown encoding {name:?}")),
        };
    }
    if let Some(obj) = stated
        .as_object()
        .filter(|map| map.len() == 1)
        .and_then(|map| map.get("asset_key"))
        .and_then(Value::as_object)
    {
        let req = |k: &str| {
            obj.get(k)
                .and_then(Value::as_str)
                .ok_or_else(|| format!("asset_key missing string {k:?}"))
        };
        return Ok(Encoding::AssetKey(Box::new(AssetKeyFields {
            registry: req("registry")?.to_owned(),
            prefix: req("prefix")?.to_owned(),
            strip: req("strip")?.to_owned(),
            value: req("value")?.to_owned(),
            separator: req("separator")?.to_owned(),
        })));
    }
    let named = stated
        .as_object()
        .filter(|map| map.len() == 1)
        .and_then(|map| map.iter().next())
        .and_then(|(kind, registry)| registry.as_str().map(|registry| (kind.as_str(), registry)));
    match named {
        Some(("text", registry)) => Ok(Encoding::Text(registry.to_owned())),
        Some(("agreement", registry)) => Ok(Encoding::Agreement(registry.to_owned())),
        Some(("quantity", registry)) => Ok(Encoding::Quantity(registry.to_owned())),
        Some(("source", registry)) => Ok(Encoding::Source(registry.to_owned())),
        Some(("denomination", code)) => Ok(Encoding::Denomination(code.to_owned())),
        Some(("flag_when", word)) => Ok(Encoding::FlagWhen(word.to_owned())),
        Some(_) | None => Err(format!("unknown encoding {stated}")),
    }
}

/// One declared field: the parameter it states, how its token encodes the value, and the
/// token the venue writes where the field has no value.
#[derive(Clone, Debug)]
struct Field {
    states: Option<String>,
    encoding: Encoding,
    absent: Option<String>,
}

fn field(stated: &Value) -> Result<(Vec<Step>, Field), String> {
    let map = stated.as_object().ok_or("a field is not an object")?;
    for key in map.keys() {
        if !matches!(key.as_str(), "at" | "states" | "as" | "absent") {
            return Err(format!("a field states an unknown member {key:?}"));
        }
    }
    let at = map.get("at").and_then(Value::as_str).ok_or("a field states no path")?;
    let states = match map.get("states") {
        None => None,
        Some(name) => Some(
            name.as_str()
                .filter(|name| !name.is_empty())
                .ok_or(format!("{at}: states is not a name"))?
                .to_owned(),
        ),
    };
    let absent = match map.get("absent") {
        None => None,
        Some(Value::Number(n)) => Some(n.to_string()),
        Some(other) => return Err(format!("{at}: absent is not a number: {other}")),
    };
    let encoding =
        encoding(map.get("as").ok_or(format!("{at}: no encoding"))?).map_err(|e| format!("{at}: {e}"))?;
    if encoding == Encoding::Name {
        return Err(format!("{at}: a name fills a slot; a field states a typed value"));
    }
    Ok((path(at)?, Field { states, encoding, absent }))
}

/// A record's declared members, by path.
#[derive(Debug, Default)]
struct Shape {
    members: BTreeMap<String, Shape>,
    each: Option<Box<Shape>>,
    /// The elements of an array the venue writes as a tuple, by position.
    positions: BTreeMap<usize, Shape>,
    /// Whether the slot this place fills is ranked by the element of the array it is in (a book
    /// level, one per element), not by a declared rank.
    by_element: bool,
    /// How a name slot's token maps to the name it states, where the declaration maps it.
    mapped: Vec<(String, String)>,
    /// The parameters this place's token states; one token can state several, as a figure and
    /// the unit its schema gives it.
    fields: Vec<Field>,
    /// The slot of the declared event this place fills, and how its token encodes the value.
    /// The slot of the declared event this place fills, how its token encodes the value, and
    /// its rank among the places the slot is declared the first of (0 for a slot of one place).
    slot: Option<(String, Encoding, usize)>,
    /// The decimal slots this place's token is a term of, each with its place in the sum/difference
    /// and whether it is negated (`true` for subtrahends of `difference`).
    addends: Vec<(String, usize, Encoding, bool)>,
    /// The record's conditions this place's token decides: each by its index and the values
    /// the declaration lists for it.
    conditions: Vec<(usize, Vec<String>)>,
    /// The parameters this place's tokens are reduced into, across the arrays on the way, each
    /// with how: the coarsest of decimals, or the one asset every token states.
    reductions: Vec<(String, Reduce)>,
    /// The slots of events attached to the record that this place's token fills.
    attached: Vec<(String, String, Attached)>,
    withheld: bool,
}

/// How the tokens at a place under arrays reduce into one parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Reduce {
    /// The coarsest of decimals: the step every one of them divides.
    Coarsest,
    /// The one asset every token states; tokens that state two are refused.
    One,
    /// An empty currency names a dimension only under this declared class.
    Dimension(Box<DimensionFields>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DimensionFields {
    when: String,
    equals: String,
    symbol: String,
    registry: String,
    states: String,
    amount: String,
    number: String,
    unit: String,
    present: String,
}

/// How a token fills a slot of an event attached to a record.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Attached {
    /// Read as the token encodes it.
    Read(Encoding),
    /// The token's text names one of the slot's values by a declared table; a token the table
    /// does not name fills nothing.
    Map(Vec<(String, String)>),
    /// A value as the venue writes it, with the decimal it writes where it writes one.
    Stated,
    /// The token's text names one of the slot's values by a declared table, and a token the
    /// table does not name is refused: the declaration says what each of the venue's words
    /// means, and a word it has not seen means nothing yet.
    MapRefusing(Vec<(String, String)>),
}

/// The kind of value a slot of an attached event holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AttachedType {
    Decimal,
    Instant,
    Name,
    Stated,
    /// One of these named values, by a declared table over the token's text.
    Map(&'static [&'static str]),
    /// One of these named values, stated by the declaration.
    Constant(&'static [&'static str]),
}

/// The events a record of a listing can state beside it, each with its slots and whether the
/// event is stated without that slot filled. Every slot is stated in the declaration, as a path,
/// a table, a constant, or "none" where the event can be stated without it.
/// One slot of an attached event: its name, its kind of value, and whether the event is stated
/// only with it filled.
type AttachedSlot = (&'static str, AttachedType, bool);

const ATTACHED: &[(&str, &[AttachedSlot])] = &[
    (
        "lifecycle",
        &[
            (
                "kind",
                AttachedType::Map(&[
                    "created",
                    "activated",
                    "halted",
                    "resumed",
                    "closed",
                    "finalized",
                    "corporate_action",
                ]),
                true,
            ),
            ("detail", AttachedType::Name, false),
            ("effective_at", AttachedType::Instant, false),
        ],
    ),
    (
        "determination",
        &[
            // A final determination stated without its value settles the one already stated.
            ("value", AttachedType::Decimal, false),
            ("preliminary", AttachedType::Map(&["true", "false"]), true),
            ("label", AttachedType::Name, false),
            ("stated_underlying", AttachedType::Stated, false),
            ("unit", AttachedType::Constant(&["usd_per_contract"]), true),
        ],
    ),
];

/// The kind of value a slot of a typed event holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotType {
    Decimal,
    Instant,
    Asset,
    Name,
    /// An agreement, by its name in the registry its encoding gives.
    Agreement,
}

impl SlotType {
    fn reads(self, encoding: &Encoding) -> bool {
        match (self, encoding) {
            (SlotType::Decimal, Encoding::Decimal | Encoding::Cents)
            | (SlotType::Instant, Encoding::Rfc3339 | Encoding::UnixSeconds | Encoding::UnixMillis)
            | (SlotType::Asset, Encoding::Asset)
            | (SlotType::Name, Encoding::Name)
            | (SlotType::Agreement, Encoding::Agreement(_)) => true,
            (
                SlotType::Decimal
                | SlotType::Instant
                | SlotType::Asset
                | SlotType::Name
                | SlotType::Agreement,
                Encoding::Decimal
                | Encoding::Cents
                | Encoding::Flag
                | Encoding::Rfc3339
                | Encoding::Iso8601
                | Encoding::UnixSeconds
                | Encoding::UnixMillis
                | Encoding::Asset
                | Encoding::Name
                | Encoding::Tree
                | Encoding::DecimalMap
                | Encoding::Denomination(_)
                | Encoding::Text(_)
                | Encoding::Agreement(_)
                | Encoding::Quantity(_)
                | Encoding::Source(_)
                | Encoding::FlagWhen(_)
                | Encoding::AssetKey(_),
            ) => false,
        }
    }
}

/// The typed events a record can declare, each with its slots. A record that declares one
/// states every slot: from a field, as a cited constant, or as one the venue states none of.
const EVENTS: &[(&str, &[(&str, SlotType)])] = &[
    (
        "balance",
        &[
            ("asset", SlotType::Asset),
            ("total_cash", SlotType::Decimal),
            ("available", SlotType::Decimal),
            ("hold", SlotType::Decimal),
            ("net_liquidation", SlotType::Decimal),
            ("as_of", SlotType::Instant),
            ("includes", SlotType::Name),
        ],
    ),
    // Cash moved into or out of the account by a transfer the venue records (a deposit, a
    // withdrawal, a credit, a fee on one): the venue's id of the record, the amount as the
    // venue states it, which way it moved ("in" or "out"), the posting's kind and the prefix
    // its id carries, the asset, and when it took effect.
    (
        "cash_transfer",
        &[
            ("id", SlotType::Name),
            ("amount", SlotType::Decimal),
            ("direction", SlotType::Name),
            ("kind", SlotType::Name),
            ("posting", SlotType::Name),
            ("asset", SlotType::Asset),
            ("at", SlotType::Instant),
        ],
    ),
    // The settlement of a position in a binary market (a YES and a NO side, paying their
    // determined payouts per contract): the market, its result ("yes", "no", "scalar", or ""
    // where it has none), the YES and NO contracts held, the revenue the venue paid, the YES
    // side's payout where the venue states one, the asset, and when it settled.
    (
        "settlement",
        &[
            ("listing", SlotType::Agreement),
            ("result", SlotType::Name),
            ("yes_count", SlotType::Decimal),
            ("no_count", SlotType::Decimal),
            ("revenue", SlotType::Decimal),
            ("value", SlotType::Decimal),
            ("asset", SlotType::Asset),
            ("at", SlotType::Instant),
        ],
    ),
    // A listing's order book as one frame states it: the whole book ("snapshot") or changes to
    // its levels ("update", each level's new resting size, zero where the level is gone), with the
    // venue's sequence where it numbers its frames. Levels are stated per side (bid_price and
    // bid_size, ask_price and ask_size, one level per element of the venue's arrays) or each with
    // its side (side, price and size).
    (
        "book",
        &[
            ("listing", SlotType::Agreement),
            ("book", SlotType::Name),
            ("extent", SlotType::Name),
            ("sequence", SlotType::Name),
            ("bid_price", SlotType::Decimal),
            ("bid_size", SlotType::Decimal),
            ("ask_price", SlotType::Decimal),
            ("ask_size", SlotType::Decimal),
            ("side", SlotType::Name),
            ("price", SlotType::Decimal),
            ("size", SlotType::Decimal),
        ],
    ),
    // A change in a listing's lifecycle as one frame states it: the listing, which change (by the
    // venue's word for it, mapped to the desk's kinds), the venue's own word where no other place
    // states the detail, and when it took effect where the venue states that.
    (
        "lifecycle",
        &[
            ("listing", SlotType::Agreement),
            ("kind", SlotType::Name),
            ("detail", SlotType::Name),
            ("at", SlotType::Instant),
        ],
    ),
    // A public trade on a listing: the taker's side where the venue states it ("buy" or "sell"),
    // the price, the quantity in the listing's contracts, the venue's trade id, and when it traded.
    (
        "trade",
        &[
            ("listing", SlotType::Agreement),
            ("side", SlotType::Name),
            ("price", SlotType::Decimal),
            ("quantity", SlotType::Decimal),
            ("id", SlotType::Name),
            ("at", SlotType::Instant),
        ],
    ),
    // A value of a series its publisher states continuously (an index, a benchmark): the
    // publisher, what it measures (the registry its series are named in) and the series, the
    // value, the asset it is an amount of where it is one (else a plain number), and the instant
    // it is the value at.
    (
        "tick",
        &[
            ("publisher", SlotType::Name),
            ("measure", SlotType::Name),
            ("series", SlotType::Name),
            ("value", SlotType::Decimal),
            ("asset", SlotType::Asset),
            ("at", SlotType::Instant),
        ],
    ),
];

/// The slots of a book read once per element of the venue's arrays.
const LEVEL_SLOTS: &[&str] = &["bid_price", "bid_size", "ask_price", "ask_size", "side", "price", "size"];

impl Shape {
    fn at(&mut self, steps: &[Step]) -> &mut Shape {
        let mut node = self;
        for step in steps {
            node = match step {
                Step::Member(name) => node.members.entry(name.clone()).or_default(),
                Step::Each => &mut **node.each.get_or_insert_with(Box::default),
                Step::Index(position) => node.positions.entry(*position).or_default(),
            };
        }
        node
    }

    /// A named tree supplies the path prefix for any members outside its typed children.
    fn tree_prefix(&self) -> Option<&str> {
        match self.fields.as_slice() {
            [Field { states: Some(name), encoding: Encoding::Tree, absent: None }] if !self.members.is_empty() => Some(name),
            _ => None,
        }
    }

    /// A place is one thing: a leaf that is read, withheld, an object of declared members, or
    /// an array. A leaf is a field or a slot (never both), and may also be an addend of a sum,
    /// reduced into a parameter, or fill slots of attached events.
    fn check(&self, place: &str) -> Result<(), String> {
        if !self.fields.is_empty() && (self.slot.is_some() || !self.addends.is_empty()) {
            return Err(format!("{place} is both a field and a slot"));
        }
        if self.withheld && !self.conditions.is_empty() {
            return Err(format!("{place} is withheld and a condition"));
        }
        let has_leaf_fields = self
            .fields
            .iter()
            .any(|f| !matches!(f.encoding, Encoding::AssetKey(_)));
        let leaf = (has_leaf_fields && self.tree_prefix().is_none())
            || self.slot.is_some()
            || !self.addends.is_empty()
            || !self.reductions.is_empty()
            || !self.attached.is_empty()
            || !self.conditions.is_empty();
        let ways = usize::from(leaf)
            + usize::from(self.withheld)
            + usize::from(!self.members.is_empty())
            + usize::from(self.each.is_some())
            + usize::from(!self.positions.is_empty());
        if ways > 1 {
            return Err(format!("{place} is declared in more than one way"));
        }
        for (name, member) in &self.members {
            member.check(&format!("{place}.{name}"))?;
        }
        if let Some(each) = &self.each {
            each.check(&format!("{place}[*]"))?;
        }
        for (position, element) in &self.positions {
            element.check(&format!("{place}[{position}]"))?;
        }
        if (self.by_element || !self.mapped.is_empty()) && self.slot.is_none() {
            return Err(format!("{place} maps or ranks a token that fills no slot"));
        }
        Ok(())
    }
}

/// What a record declares of its subject.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Declares {
    /// A listing, constituted by the source `code` in `registry`. Where the venue states the
    /// listing as a combination of others, `legs` names the declared parameters that hold each
    /// leg's instrument and its side, and the side's token for a leg held long and for one
    /// held short.
    ///
    /// `outcome` names the field whose words name the outcome the listing pays on.
    Listing { registry: String, code: String, legs: Option<[String; 4]>, outcome: Option<String> },
    /// Terms of an agreement that listings are under.
    Agreement,
    /// Terms of an account at the venue, scoped by the subject. `whole` where each record is
    /// the venue's whole statement of its scope, so that a quantity it stops stating is
    /// withdrawn.
    AccountTerms { whole: bool },
    /// A typed event of [`EVENTS`], with the slots stated as constants (by their code), the
    /// slots stated as the sum of several fields (by how many), and the slots the place holding
    /// the record states ("held": a frame's sequence, stated once for every record it holds),
    /// each with its kind of value.
    Event {
        kind: String,
        constants: Vec<(String, String, SlotType)>,
        sums: Vec<(String, usize)>,
        held: Vec<(String, SlotType)>,
    },
}

#[derive(Debug)]
enum Subject {
    Member(String),
    Fixed(String),
}

#[derive(Debug)]
struct Record {
    binary: Option<String>,
    venue: String,
    name: String,
    function: String,
    declares: Declares,
    /// A member or fixed scope names the subject in a registry. Typed events have slots.
    subject: Option<(Subject, String)>,
    subaccount: Option<String>,
    /// Further members that name the subject with it, where the venue names it by several.
    subject_with: Vec<String>,
    shape: Shape,
    /// Slots of attached events the declaration states, by event, slot and value.
    attached_constants: Vec<(String, String, String)>,
    /// The conditions under which the record states anything, in declared order: for each,
    /// whether its token must be one of the declared values (true) or none of them (false).
    conditions: Vec<bool>,
    /// What a tick's number is; no other record states one.
    tick: Option<TickDecl>,
}

/// A declaration's citation of the passages that define what it states: each a document by
/// its key, digest and archived file, and the first and last text of the passage.
fn provenance(stated: Option<&Value>) -> Result<(), String> {
    let citations = stated
        .and_then(Value::as_array)
        .filter(|citations| !citations.is_empty())
        .ok_or("cites no provenance")?;
    for citation in citations {
        let map = citation.as_object().ok_or("a citation is not an object")?;
        for key in map.keys() {
            if !matches!(key.as_str(), "doc_key" | "sha256" | "file" | "from" | "through") {
                return Err(format!("a citation states an unknown member {key:?}"));
            }
        }
        for key in ["doc_key", "sha256", "file", "from", "through"] {
            if !map.get(key).and_then(Value::as_str).is_some_and(|text| !text.is_empty()) {
                return Err(format!("a citation states no {key}"));
            }
        }
    }
    Ok(())
}

/// A string as a Rust string literal.
fn lit(text: &str) -> String {
    format!("{text:?}")
}

/// A name as part of a Rust identifier.
fn ident(text: &str) -> String {
    text.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '_' })
        .collect()
}

fn variant(text: &str) -> String {
    let mut out = String::new();
    let mut upper = true;
    for c in text.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(if upper { c.to_ascii_uppercase() } else { c });
            upper = false;
        } else {
            upper = true;
        }
    }
    out
}

fn record(venue: &str, origin: &str, name: &str, stated: &Value) -> Result<Record, String> {
    let map = stated.as_object().ok_or("a record is not an object")?;
    for key in map.keys() {
        if !matches!(
            key.as_str(),
            "declares"
                | "binary"
                | "subject"
                | "subaccount"
                | "constituting_source"
                | "whole"
                | "slots"
                | "events"
                | "provenance"
                | "fields"
                | "withheld"
                | "when"
                | "legs"
                | "unit"
                | "role"
                | "outcome"
        ) {
            return Err(format!("unknown member {key:?}"));
        }
    }
    // The field whose words name the outcome a listing pays on, where the record names one.
    let outcome = match map.get("outcome") {
        None => None,
        Some(Value::String(name)) if !name.is_empty() => Some(name.clone()),
        Some(_) => return Err("outcome names one of the record's fields by what it states".into()),
    };
    if outcome.is_some() && map.get("declares").and_then(Value::as_str) != Some("listing") {
        return Err("only a listing names its outcome".into());
    }
    provenance(map.get("provenance"))?;
    let text = |of: &Value, key: &str| {
        of.get(key)
            .and_then(Value::as_str)
            .filter(|text| !text.is_empty())
            .map(str::to_owned)
    };
    let mut shape = Shape::default();
    let kind = map.get("declares").and_then(Value::as_str);
    let event = EVENTS.iter().find(|(event, _)| Some(*event) == kind);
    let mut subject_with = Vec::new();
    let mut subject_at = None;
    // A tick states what its number is: its unit, its role, and the registry its series' codes
    // name things in. Its unit gives the record the asset slot it reads.
    let tick = match kind {
        Some("tick") => Some(tick_meaning(map)?),
        Some(_) | None => {
            if map.contains_key("unit") || map.contains_key("role") {
                return Err("only a tick states a unit and a role".into());
            }
            None
        }
    };
    let subject_member = match &tick {
        Some(_) => None,
        None => map.get("subject"),
    };
    let tick_slots = match &tick {
        Some((_, asset)) => {
            let mut slots = map
                .get("slots")
                .and_then(Value::as_object)
                .cloned()
                .ok_or("a tick states its slots")?;
            if slots.contains_key("asset") {
                return Err("a tick states its asset in its unit, not among its slots".into());
            }
            slots.insert("asset".to_owned(), asset.clone());
            Some(Value::Object(slots))
        }
        None => None,
    };
    let subaccount = match map.get("subaccount") {
        Some(Value::String(at)) if matches!(kind, Some("balance" | "account_terms")) => {
            let steps = path(at)?;
            let [Step::Member(member)] = steps.as_slice() else {
                return Err("a subaccount is named by one member".into());
            };
            Some(member.clone())
        }
        Some(_) => return Err("subaccount requires a balance or private terms and a path".into()),
        None => None,
    };
    let subject = match (event, subject_member) {
        (None, Some(subject)) if subject.get("value").is_some() => {
            if kind != Some("account_terms") || subject.get("at").is_some() || subject.get("with").is_some() {
                return Err("only a single private scope may be named by a constant".into());
            }
            let code = text(subject, "value").ok_or("empty subject")?;
            let registry = text(subject, "registry").ok_or("subject states no registry")?;
            Some((Subject::Fixed(code), registry))
        }
        (None, Some(subject)) => {
            let at = path(&text(subject, "at").ok_or("subject states no path")?)?;
            let [Step::Member(member)] = at.as_slice() else {
                return Err("a subject is one member of its record".into());
            };
            let registry = text(subject, "registry").ok_or("subject states no registry")?;
            subject_at = Some(at.clone());
            if let Some(stated) = subject.get("with") {
                for part in stated.as_array().ok_or("subject with is a list of paths")? {
                    let at = path(part.as_str().ok_or("subject with is a list of paths")?)?;
                    let [Step::Member(member)] = at.as_slice() else {
                        return Err("a subject is named by members of its record".into());
                    };
                    subject_with.push(member.clone());
                }
            }
            Some((Subject::Member(member.clone()), registry))
        }
        (None, None) => return Err("a record of terms states its subject".into()),
        (Some(_), Some(_)) => return Err("a typed event has slots, not a subject".into()),
        (Some(_), None) => None,
    };
    let stated = (
        kind,
        map.get("constituting_source"),
        map.get("whole"),
        tick_slots.as_ref().or(map.get("slots")),
    );
    let declares = match (stated, event) {
        ((Some("listing"), Some(source), None, None), None) => Declares::Listing {
            registry: text(source, "registry").ok_or("constituting_source states no registry")?,
            code: text(source, "code").ok_or("constituting_source states no code")?,
            outcome: outcome.clone(),
            legs: match map.get("legs") {
                None => None,
                Some(stated) => {
                    let stated = stated.as_object().ok_or("legs is not an object")?;
                    if let Some(key) = stated.keys().find(|key| !matches!(key.as_str(), "instrument" | "side" | "long" | "short")) {
                        return Err(format!("legs states an unknown member {key:?}"));
                    }
                    let named = |key: &str| {
                        stated
                            .get(key)
                            .and_then(Value::as_str)
                            .filter(|text| !text.is_empty())
                            .map(str::to_owned)
                            .ok_or(format!("legs states no {key}"))
                    };
                    Some([named("instrument")?, named("side")?, named("long")?, named("short")?])
                }
            },
        },
        ((Some("listing"), None, _, _), None) => {
            return Err("a listing states no constituting_source".into())
        }
        ((Some("agreement"), None, None, None), None) => Declares::Agreement,
        ((Some("account_terms"), None, Some(Value::Bool(whole)), None), None) => {
            Declares::AccountTerms { whole: *whole }
        }
        ((Some("account_terms"), None, _, None), None) => {
            return Err("account terms state whether each record is the whole statement of its \
                        scope (\"whole\": true or false)"
                .into())
        }
        ((Some(kind), None, None, Some(Value::Object(slots))), Some((_, table))) => {
            let mut constants = Vec::new();
            let mut sums = Vec::new();
            let mut held = Vec::new();
            for (slot, slot_type) in *table {
                let within = |why: &str| format!("slot {slot:?}: {why}");
                match slots.get(*slot) {
                    None => {
                        return Err(within(
                            "not stated: from a field, a constant, \"held\" by the place holding the record, or \"none\"",
                        ))
                    }
                    Some(Value::String(none)) if none == "none" => {}
                    Some(Value::String(stated)) if stated == "held" => {
                        held.push(((*slot).to_owned(), *slot_type));
                    }
                    Some(Value::Object(declared)) => {
                        for key in declared.keys() {
                            if !matches!(
                                key.as_str(),
                                "at" | "value" | "sum" | "difference" | "first_of" | "as" | "map"
                            ) {
                                return Err(within(&format!("unknown member {key:?}")));
                            }
                        }
                        // A name slot whose token the venue writes in its own words, each mapped to
                        // the name the slot states; a token the map does not name is refused.
                        let mapped = match declared.get("map") {
                            None => Vec::new(),
                            Some(Value::Object(pairs)) if *slot_type == SlotType::Name && declared.get("at").is_some() => {
                                let mut table = Vec::new();
                                for (token, name) in pairs {
                                    table.push((
                                        token.clone(),
                                        name.as_str().ok_or(within("a map gives each token a name"))?.to_owned(),
                                    ));
                                }
                                if table.is_empty() {
                                    return Err(within("a map names at least one token"));
                                }
                                table
                            }
                            Some(_) => return Err(within("only a name slot read from a path maps its token")),
                        };
                        let encoding = encoding(declared.get("as").ok_or(within("no encoding"))?)
                            .map_err(|why| within(&why))?;
                        if !slot_type.reads(&encoding) {
                            return Err(within("its encoding does not give the slot's kind of value"));
                        }
                        if let Some(addends) = declared.get("sum") {
                            // A decimal the venue states as the sum of figures it states.
                            let addends = addends
                                .as_array()
                                .filter(|addends| addends.len() > 1)
                                .ok_or(within("a sum is a list of two or more paths"))?;
                            if *slot_type != SlotType::Decimal
                                || declared.get("at").is_some()
                                || declared.get("value").is_some()
                                || declared.get("difference").is_some()
                                || declared.get("first_of").is_some()
                            {
                                return Err(within("only a decimal slot is a sum, and of paths alone"));
                            }
                            for (index, addend) in addends.iter().enumerate() {
                                let at = path(addend.as_str().ok_or(within("a path is text"))?)?;
                                shape
                                    .at(&at)
                                    .addends
                                    .push(((*slot).to_owned(), index, encoding.clone(), false));
                            }
                            sums.push(((*slot).to_owned(), addends.len()));
                            continue;
                        }
                        if let Some(terms) = declared.get("difference") {
                            // A decimal the venue states as the first figure less the remaining figures
                            // (e.g. PMUS collateralized cash = currentBalance - marginRequirement).
                            let terms = terms
                                .as_array()
                                .filter(|terms| terms.len() > 1)
                                .ok_or(within("a difference is a list of two or more paths"))?;
                            if *slot_type != SlotType::Decimal
                                || declared.get("at").is_some()
                                || declared.get("value").is_some()
                                || declared.get("first_of").is_some()
                            {
                                return Err(within(
                                    "only a decimal slot is a difference, and of paths alone",
                                ));
                            }
                            for (index, term) in terms.iter().enumerate() {
                                let at = path(term.as_str().ok_or(within("a path is text"))?)?;
                                shape.at(&at).addends.push((
                                    (*slot).to_owned(),
                                    index,
                                    encoding.clone(),
                                    index > 0,
                                ));
                            }
                            sums.push(((*slot).to_owned(), terms.len()));
                            continue;
                        }
                        if let Some(places) = declared.get("first_of") {
                            // A value the venue states at the first of several places it states,
                            // in the declared order.
                            let places = places
                                .as_array()
                                .filter(|places| places.len() > 1)
                                .ok_or(within("first_of is a list of two or more paths"))?;
                            if declared.get("at").is_some() || declared.get("value").is_some() {
                                return Err(within("first_of is a list of paths alone"));
                            }
                            for (rank, place) in places.iter().enumerate() {
                                // A place is a path, read as the slot's encoding, or a path with
                                // the encoding that place is written in.
                                let (at, written) = match place {
                                    Value::String(at) => (at.as_str(), encoding.clone()),
                                    Value::Object(place) => {
                                        let at = place
                                            .get("at")
                                            .and_then(Value::as_str)
                                            .ok_or(within("a first_of place states its path"))?;
                                        let written = crate::encoding(
                                            place.get("as").ok_or(within("a first_of place states its encoding"))?,
                                        )
                                        .map_err(|why| within(&why))?;
                                        if !slot_type.reads(&written) {
                                            return Err(within("a place's encoding does not give the slot's kind of value"));
                                        }
                                        (at, written)
                                    }
                                    Value::Null | Value::Bool(_) | Value::Number(_) | Value::Array(_) => {
                                        return Err(within("a first_of place is a path or a path with its encoding"));
                                    }
                                };
                                let at = path(at)?;
                                let node = shape.at(&at);
                                if node.slot.is_some() {
                                    return Err(within("its place fills another slot too"));
                                }
                                node.slot = Some(((*slot).to_owned(), written, rank));
                            }
                            continue;
                        }
                        match (declared.get("at"), declared.get("value")) {
                            (Some(at), None) => {
                                let at = path(at.as_str().ok_or(within("a path is text"))?)?;
                                // A slot read under an array is one level of a book, one per
                                // element, and only a book's level slots are.
                                let by_element = at.iter().any(|step| match step {
                                    Step::Each => true,
                                    Step::Member(_) | Step::Index(_) => false,
                                });
                                if by_element && !(kind == "book" && LEVEL_SLOTS.contains(slot)) {
                                    return Err(within("only a book's level slots are read under an array"));
                                }
                                let node = shape.at(&at);
                                if node.slot.is_some() {
                                    return Err(within("its place fills another slot too"));
                                }
                                node.slot = Some(((*slot).to_owned(), encoding, 0));
                                node.by_element = by_element;
                                node.mapped = mapped;
                            }
                            (None, Some(Value::String(code)))
                                if matches!(slot_type, SlotType::Asset | SlotType::Name) =>
                            {
                                constants.push(((*slot).to_owned(), code.clone(), *slot_type));
                            }
                            (None, Some(_)) => {
                                return Err(within("only an asset or a name slot is stated as a constant"))
                            }
                            (Some(_), Some(_)) | (None, None) => {
                                return Err(within("states a path or a value, one of them"))
                            }
                        }
                    }
                    Some(other) => return Err(within(&format!("not a slot statement: {other}"))),
                }
            }
            if let Some(unknown) = slots.keys().find(|slot| !table.iter().any(|(name, _)| name == slot)) {
                return Err(format!("a {kind} has no slot {unknown:?}"));
            }
            Declares::Event { kind: kind.to_owned(), constants, sums, held }
        }
        (_, Some(_)) => {
            return Err("a typed event states its slots, and no constituting_source or whole".into())
        }
        ((Some("listing" | "agreement" | "account_terms"), _, _, _), None) => {
            return Err("only a listing states a constituting_source, only account terms state \
                        \"whole\", and only a typed event states slots"
                .into())
        }
        ((Some(_) | None, _, _, _), None) => {
            return Err(format!(
                "declares is not \"listing\", \"agreement\", \"account_terms\" or a typed event ({})",
                EVENTS.iter().map(|(kind, _)| *kind).collect::<Vec<_>>().join(", ")
            ))
        }
    };
    let mut declared_fields: Vec<String> = Vec::new();
    for stated in map.get("fields").and_then(Value::as_array).ok_or("no fields")? {
        let within = |why: &str| format!("field {stated}: {why}");
        if let Some(reduce) = stated.get("reduce") {
            // The tokens at a place under arrays as one parameter: the coarsest of decimals (the
            // step every one of them divides, held to that when read), or the one asset every
            // token states (a denomination the venue repeats on every level of a book).
            let at = path(stated.get("at").and_then(Value::as_str).ok_or(within("no path"))?)?;
            let states = stated.get("states").and_then(Value::as_str).ok_or(within("states no name"))?;
            let under_array = at.iter().any(|step| match step {
                Step::Each => true,
                Step::Member(_) | Step::Index(_) => false,
            });
            let how = match (reduce.as_str(), stated.get("as").and_then(Value::as_str)) {
                (Some("coarsest"), Some("decimal")) if under_array => Reduce::Coarsest,
                (Some("one"), Some("asset")) => Reduce::One,
                (None, Some("asset")) if reduce.as_object().is_some_and(|map| map.len() == 9) => {
                    let field = |key: &str| {
                        reduce.get(key).and_then(Value::as_str).filter(|v| !v.trim().is_empty())
                            .map(str::to_owned).ok_or_else(|| within(&format!("invalid dimension {key}")))
                    };
                    Reduce::Dimension(Box::new(DimensionFields {
                        when: field("when")?,
                        equals: field("equals")?,
                        symbol: field("symbol")?,
                        registry: field("registry")?,
                        states: field("states")?,
                        amount: field("amount")?,
                        number: field("number")?,
                        unit: field("unit")?,
                        present: field("present")?,
                    }))
                }
                _ => {
                    return Err(within(
                        "a reduction is \"coarsest\" of decimals under an array or \"one\" of assets or a conditional dimension",
                    ))
                }
            };
            shape.at(&at).reductions.push((states.to_owned(), how));
            continue;
        }
        let (at, field) = field(stated)?;
        let node = shape.at(&at);
        if node.fields.iter().any(|known| known.states == field.states) {
            return Err(format!("a field is declared twice: {stated}"));
        }
        if let Some(states) = &field.states {
            declared_fields.push(states.clone());
        }
        node.fields.push(field);
    }
    if let Some(name) = &outcome {
        if !declared_fields.contains(name) {
            return Err(format!("outcome {name:?} names no field the record declares"));
        }
    }
    let mut attached_constants = Vec::new();
    if let Some(events) = map.get("events") {
        let events = events.as_object().ok_or("events is not a map")?;
        if !matches!(declares, Declares::Listing { .. }) {
            return Err("only a listing states attached events".into());
        }
        for (event, slots) in events {
            let (_, table) = ATTACHED
                .iter()
                .find(|(name, _)| name == event)
                .ok_or(format!("no attached event {event:?}"))?;
            let slots = slots.as_object().ok_or(format!("{event}: slots are not a map"))?;
            if let Some(unknown) = slots.keys().find(|slot| !table.iter().any(|(name, _, _)| name == slot)) {
                return Err(format!("{event} has no slot {unknown:?}"));
            }
            for (slot, kind, required) in *table {
                let within = |why: &str| format!("{event}.{slot}: {why}");
                let stated = slots.get(*slot).ok_or(within("not stated"))?;
                if stated.as_str() == Some("none") {
                    if *required {
                        return Err(within("the event is not stated without it"));
                    }
                    continue;
                }
                let stated = stated.as_object().ok_or(within("not a slot statement"))?;
                for key in stated.keys() {
                    if !matches!(key.as_str(), "at" | "as" | "map" | "value" | "unmapped") {
                        return Err(within(&format!("unknown member {key:?}")));
                    }
                }
                // What a token the table does not name states: nothing (the default), or the
                // record is refused ("refused").
                let refusing = match stated.get("unmapped") {
                    None => false,
                    Some(Value::String(word)) if word == "refused" && stated.get("map").is_some() => true,
                    Some(_) => return Err(within("only a mapped slot states \"unmapped\": \"refused\"")),
                };
                let at = match stated.get("at") {
                    Some(at) => Some(path(at.as_str().ok_or(within("a path is text"))?)?),
                    None => None,
                };
                let how = match (kind, at.as_ref(), stated.get("as"), stated.get("map"), stated.get("value")) {
                    (AttachedType::Constant(values), None, None, None, Some(Value::String(value))) => {
                        if !values.contains(&value.as_str()) {
                            return Err(within(&format!("no value {value:?}")));
                        }
                        attached_constants.push((event.clone(), (*slot).to_owned(), value.clone()));
                        continue;
                    }
                    (AttachedType::Map(values), Some(_), None, Some(Value::Object(table)), None) => {
                        let mut pairs = Vec::new();
                        for (token, value) in table {
                            let value = value.as_str().ok_or(within("a table names values by text"))?;
                            if !values.contains(&value) {
                                return Err(within(&format!("no value {value:?}")));
                            }
                            pairs.push((token.clone(), value.to_owned()));
                        }
                        if refusing {
                            Attached::MapRefusing(pairs)
                        } else {
                            Attached::Map(pairs)
                        }
                    }
                    (AttachedType::Stated, Some(_), Some(Value::String(stated)), None, None) if stated == "stated" => {
                        Attached::Stated
                    }
                    (AttachedType::Decimal | AttachedType::Instant | AttachedType::Name, Some(_), Some(encoded), None, None) => {
                        let encoding = encoding(encoded).map_err(|why| within(&why))?;
                        let reads = matches!(
                            (kind, &encoding),
                            (AttachedType::Decimal, Encoding::Decimal)
                                | (
                                    AttachedType::Instant,
                                    Encoding::Rfc3339 | Encoding::UnixSeconds | Encoding::UnixMillis
                                )
                                | (AttachedType::Name, Encoding::Name)
                        );
                        if !reads {
                            return Err(within("its encoding does not give the slot's kind of value"));
                        }
                        Attached::Read(encoding)
                    }
                    (
                        AttachedType::Decimal
                        | AttachedType::Instant
                        | AttachedType::Name
                        | AttachedType::Stated
                        | AttachedType::Map(_)
                        | AttachedType::Constant(_),
                        _,
                        _,
                        _,
                        _,
                    ) => return Err(within("not stated the way this slot is")),
                };
                let at = at.ok_or(within("no path"))?;
                shape.at(&at).attached.push((event.clone(), (*slot).to_owned(), how));
            }
        }
    }
    if let Some(withheld) = map.get("withheld") {
        for stated in withheld.as_array().ok_or("withheld is not a list")? {
            let at = path(stated.as_str().ok_or("a withheld path is not text")?)?;
            shape.at(&at).withheld = true;
        }
    }
    // The conditions the venue's schema states for a record to mean what the declaration says
    // (a deposit is in the balance once its status is applied): each a token that must be one
    // of the listed values ("in"), or none of them ("not_in").
    let mut conditions = Vec::new();
    if let Some(when) = map.get("when") {
        for stated in when.as_array().ok_or("when is not a list")? {
            let condition = stated.as_object().ok_or("a condition is not an object")?;
            for key in condition.keys() {
                if !matches!(key.as_str(), "at" | "in" | "not_in" | "stated") {
                    return Err(format!("a condition states an unknown member {key:?}"));
                }
            }
            let at = path(condition.get("at").and_then(Value::as_str).ok_or("a condition states no path")?)?;
            // A condition on the member being stated at all lists no values: the record states
            // something only where the venue writes a number or a text there.
            if let Some(stated) = condition.get("stated") {
                if stated != &Value::Bool(true) || condition.len() != 2 {
                    return Err("a condition on a member being stated is {\"at\": path, \"stated\": true}".into());
                }
                shape.at(&at).conditions.push((conditions.len(), Vec::new()));
                conditions.push(true);
                continue;
            }
            let (must_be, values) = match (condition.get("in"), condition.get("not_in")) {
                (Some(values), None) => (true, values),
                (None, Some(values)) => (false, values),
                (Some(_), Some(_)) | (None, None) => {
                    return Err("a condition states \"in\", \"not_in\" or \"stated\", one of them".into())
                }
            };
            let values: Vec<String> = values
                .as_array()
                .filter(|values| !values.is_empty())
                .ok_or("a condition lists its values")?
                .iter()
                .map(|value| value.as_str().map(str::to_owned).ok_or("a condition's value is text"))
                .collect::<Result<_, _>>()?;
            shape.at(&at).conditions.push((conditions.len(), values));
            conditions.push(must_be);
        }
    }
    // The subject names the record; it is not one of its parameters unless a field reads it as
    // one too.
    if let Some(at) = subject_at {
        if shape.at(&at).fields.is_empty() {
            shape.at(&at).withheld = true;
        }
    }
    shape.check("$")?;
    let binary = match map.get("binary") {
        Some(layout) if kind == Some("listing") && !map.contains_key("events") => {
            let layout = layout.as_object().ok_or("binary is a layout")?;
            let mut fields = Vec::new();
            for key in ["id", "sides", "side_id", "parent", "identifier", "direction", "description",
                        "price", "status", "closed", "closed_status", "resolved", "terms", "settlement",
                        "legs", "long_text", "short_text", "side_registry", "product_registry",
                        "schedule_registry", "unit", "value", "currency"] {
                let token = layout.get(key).and_then(Value::as_str).filter(|s| !s.is_empty())
                    .ok_or_else(|| format!("binary lacks {key}"))?;
                fields.push(format!("{key}: {}", lit(token)));
            }
            if fields.len() != layout.len() || layout["unit"] != "usd_per_contract" {
                return Err("unknown binary member or payout unit".into());
            }
            Some(fields.join(", "))
        }
        Some(_) => return Err("binary belongs to a listing and supplies its attached events".into()),
        None => None,
    };
    Ok(Record {
        binary,
        venue: venue.to_owned(),
        name: name.to_owned(),
        function: format!("record_{}_{}", ident(origin), ident(name)),
        declares,
        subject,
        subject_with,
        subaccount,
        shape,
        attached_constants,
        conditions,
        tick: tick.map(|(declared, _)| declared),
    })
}

/// What a declared series' number is: the unit it is in, what it is (its role, by kind and
/// whatever else the declaration states of it), and the registry its series' codes name things in.
#[derive(Debug)]
struct TickDecl {
    unit: TickUnitDecl,
    /// The power of ten the venue's figure is multiplied by to be a quantity in the unit, as a
    /// numerator and a denominator.
    scale: (u64, u64),
    role: Vec<(String, String)>,
    subject: Option<String>,
}

/// The dimension of a declared series' unit.
#[derive(Debug)]
enum TickUnitDecl {
    Ratio,
    Probability,
    Count,
    /// An amount of the asset the record's asset slot names.
    Asset,
    /// An amount of the asset the series' subject states as this parameter, named by reference.
    AssetOf(String),
}

/// A tick record's `unit`, `role` and `subject`, and the asset slot its unit gives the record:
/// a code, a slot as any other slot states one, or "none" where the unit is no amount of an asset
/// the frame or the declaration names.
fn tick_meaning(map: &serde_json::Map<String, Value>) -> Result<(TickDecl, Value), String> {
    let stated_unit = map
        .get("unit")
        .and_then(Value::as_object)
        .ok_or("a tick states its unit: a ratio, a probability, a count, or an asset with its scale")?;
    if let Some(key) = stated_unit.keys().find(|key| !matches!(key.as_str(), "ratio" | "probability" | "count" | "asset" | "scale")) {
        return Err(format!("a tick's unit states an unknown member {key:?}"));
    }
    let subject = match map.get("subject") {
        None => None,
        Some(Value::Object(stated)) => {
            if let Some(key) = stated.keys().find(|key| key.as_str() != "registry") {
                return Err(format!("a tick's subject states its registry alone, not {key:?}"));
            }
            let registry = stated
                .get("registry")
                .and_then(Value::as_str)
                .filter(|registry| !registry.is_empty())
                .ok_or("a tick's subject states its registry")?;
            Some(registry.to_owned())
        }
        Some(_) => return Err("a tick's subject is an object that states its registry".into()),
    };
    let role = match map.get("role") {
        Some(Value::Object(stated)) => {
            let mut role = Vec::new();
            for (key, value) in stated {
                let value = value
                    .as_str()
                    .filter(|value| !value.is_empty())
                    .ok_or(format!("a tick's role states {key:?} as a text"))?;
                role.push((key.clone(), value.to_owned()));
            }
            if !role.iter().any(|(key, _)| key == "kind") {
                return Err("a tick's role states its kind".into());
            }
            role
        }
        Some(_) | None => return Err("a tick states its role: what its number is, by kind".into()),
    };
    let none = Value::String("none".to_owned());
    let (unit, scale, asset) = match (stated_unit.get("ratio"), stated_unit.get("probability"), stated_unit.get("count"), stated_unit.get("asset")) {
        (Some(scale), None, None, None) => (TickUnitDecl::Ratio, scale, none),
        (None, Some(scale), None, None) => (TickUnitDecl::Probability, scale, none),
        (None, None, Some(scale), None) => (TickUnitDecl::Count, scale, none),
        (None, None, None, Some(asset)) => {
            let scale = stated_unit.get("scale").ok_or("a tick whose unit is an asset states its scale")?;
            match asset {
                Value::String(code) if !code.is_empty() => (TickUnitDecl::Asset, scale, serde_json::json!({"value": code, "as": "asset"})),
                Value::Object(stated) if stated.contains_key("subject") => {
                    if stated.len() != 1 {
                        return Err("an asset a tick's subject states is named by its parameter alone".into());
                    }
                    let parameter = stated
                        .get("subject")
                        .and_then(Value::as_str)
                        .filter(|parameter| !parameter.is_empty())
                        .ok_or("an asset a tick's subject states is named by the parameter that states it")?;
                    if subject.is_none() {
                        return Err("a tick whose asset its subject states names its subject's registry".into());
                    }
                    (TickUnitDecl::AssetOf(parameter.to_owned()), scale, none)
                }
                Value::Object(_) => (TickUnitDecl::Asset, scale, asset.clone()),
                Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => {
                    return Err("a tick's asset is a code, a slot, or the parameter of its subject that states it".into())
                }
            }
        }
        _ => return Err("a tick's unit is one of a ratio, a probability, a count or an asset".into()),
    };
    if stated_unit.get("scale").is_some() && !matches!(unit, TickUnitDecl::Asset | TickUnitDecl::AssetOf(_)) {
        return Err("a tick's scale is stated beside an asset; a ratio, a probability or a count is its scale".into());
    }
    Ok((TickDecl { unit, scale: power_of_ten(scale)?, role, subject }, asset))
}

/// A scale stated as a power of ten ("1", "100", "1/100"), as a numerator and a denominator. A
/// cell holds a series' value as decimal digits, which a power of ten keeps exact.
fn power_of_ten(stated: &Value) -> Result<(u64, u64), String> {
    let refused = || format!("a scale is a power of ten such as \"1\" or \"1/100\", not {stated}");
    let text = stated.as_str().ok_or_else(refused)?;
    let (inverse, digits) = match text.split_once('/') {
        Some(("1", digits)) => (true, digits),
        Some(_) => return Err(refused()),
        None => (false, text),
    };
    let Some((first, zeros)) = digits.as_bytes().split_first() else {
        return Err(refused());
    };
    if *first != b'1' || zeros.iter().any(|digit| *digit != b'0') {
        return Err(refused());
    }
    let power = 10u64
        .checked_pow(u32::try_from(zeros.len()).map_err(|_| refused())?)
        .filter(|power| *power <= 1_000_000_000_000_000_000)
        .ok_or_else(refused)?;
    Ok(if inverse { (1, power) } else { (power, 1) })
}

/// The runtime's statement of a declared series' unit.
fn tick_unit(tick: &TickDecl) -> String {
    let (numer, denom) = tick.scale;
    let scale = format!("Scale {{ numer: {numer}, denom: {denom} }}");
    match (&tick.unit, &tick.subject) {
        (TickUnitDecl::Ratio, _) => format!("TickUnit::Ratio({scale})"),
        (TickUnitDecl::Probability, _) => format!("TickUnit::Probability({scale})"),
        (TickUnitDecl::Count, _) => format!("TickUnit::Count({scale})"),
        (TickUnitDecl::Asset, _) => format!("TickUnit::Asset({scale})"),
        (TickUnitDecl::AssetOf(parameter), Some(registry)) => format!(
            "TickUnit::AssetOf {{ registry: {}, parameter: {}, scale: {scale} }}",
            lit(registry),
            lit(parameter)
        ),
        // Refused where the record is read; were one to reach here, the build stops.
        (TickUnitDecl::AssetOf(_), None) => "compile_error!(\"a tick's asset is its subject's, and it names no subject\")".to_owned(),
    }
}

/// The name of a parameter read at a place: the declared one, or the place's own path, each
/// with the index of every array on the way. An expression of type `&str`.
fn name_expr(states: Option<&str>, place: &[String], indices: usize) -> String {
    let braces = |text: &str| text.replace('{', "{{").replace('}', "}}");
    match states {
        Some(states) if indices == 0 => lit(states),
        Some(states) => {
            let mut format = braces(states);
            for k in 0..indices {
                let _ = write!(format, "[{{_i{k}}}]");
            }
            format!("&format!({})", lit(&format))
        }
        None => {
            let format = place.iter().map(|part| part.as_str()).collect::<String>();
            if indices == 0 {
                // No placeholder was written, so the braces are the text's own.
                lit(&format.replace("{{", "{").replace("}}", "}"))
            } else {
                format!("&format!({})", lit(&format))
            }
        }
    }
}

/// The read of one declared field from `var`.
fn read_field(out: &mut String, pad: &str, field: &Field, name: &str, var: &str) {
    let call = match &field.encoding {
        Encoding::Decimal => format!("st.decimal({name}, {var});"),
        Encoding::Cents => format!("st.cents({name}, {var});"),
        Encoding::Flag => format!("st.flag({name}, {var});"),
        Encoding::Rfc3339 => format!("st.rfc3339({name}, {var});"),
        Encoding::Iso8601 => format!("st.iso8601({name}, {var});"),
        Encoding::UnixSeconds => format!("st.unix_seconds({name}, {var});"),
        Encoding::UnixMillis => format!("st.unix_millis({name}, {var});"),
        Encoding::Asset => format!("st.asset({name}, {var});"),
        // field() refuses a field encoded as a name; were one to reach here, the build stops.
        Encoding::Name => "compile_error!(\"a field is not encoded as a name\");".to_owned(),
        Encoding::DecimalMap => format!("st.decimal_map({name}, {var})?;"),
        Encoding::Tree => format!("st.unlisted({name}, {var});"),
        Encoding::Denomination(code) => format!("st.denomination({name}, {}, {var});", lit(code)),
        Encoding::Text(registry) => format!("st.text({name}, {}, {var});", lit(registry)),
        Encoding::Agreement(registry) => {
            format!("st.agreement({name}, {}, {var});", lit(registry))
        }
        Encoding::Quantity(registry) => format!("st.quantity({name}, {}, {var});", lit(registry)),
        Encoding::Source(registry) => format!("st.source({name}, {}, {var});", lit(registry)),
        Encoding::FlagWhen(word) => format!("st.flag_when({name}, {}, {var});", lit(word)),
        Encoding::AssetKey(spec) => format!(
            "st.asset_key({name}, crate::message::AssetKeySpec {{ registry: {}, prefix: {}, strip: {}, value: {}, separator: {} }}, {var});",
            lit(&spec.registry),
            lit(&spec.prefix),
            lit(&spec.strip),
            lit(&spec.value),
            lit(&spec.separator),
        ),
    };
    match &field.absent {
        None => {
            let _ = writeln!(out, "{pad}{call}");
        }
        Some(token) => {
            let _ = writeln!(out, "{pad}if {var}.number() != Some({}) {{", lit(token));
            let _ = writeln!(out, "{pad}    {call}");
            let _ = writeln!(out, "{pad}}}");
        }
    }
}

/// The read of everything declared at one place of a record, from `var`. `place` is the
/// place's path as the parts of a format string; `indices` counts the arrays on the way.
fn read_shape(
    out: &mut String,
    depth: usize,
    shape: &Shape,
    var: &str,
    place: &[String],
    indices: usize,
) {
    let pad = "    ".repeat(depth);
    if shape.withheld {
        return;
    }
    for (index, values) in &shape.conditions {
        if values.is_empty() {
            let _ = writeln!(out, "{pad}st.condition_stated({index}, {var});");
            continue;
        }
        let values = values.iter().map(|value| lit(value)).collect::<Vec<_>>().join(", ");
        let _ = writeln!(out, "{pad}st.condition({index}, {var}, &[{values}]);");
    }
    for (slot, index, encoding, negate) in &shape.addends {
        let read = match (encoding, *negate) {
            (Encoding::Cents, false) => "addend_cents",
            (Encoding::Cents, true) => "subtrahend_cents",
            // record() admits a sum/difference only of decimals; every other encoding reads as one.
            (
                Encoding::Decimal
                | Encoding::Flag
                | Encoding::Rfc3339
                | Encoding::Iso8601
                | Encoding::UnixSeconds
                | Encoding::UnixMillis
                | Encoding::Asset
                | Encoding::Name
                | Encoding::Tree
                | Encoding::DecimalMap
                | Encoding::Denomination(_)
                | Encoding::Text(_)
                | Encoding::Agreement(_)
                | Encoding::Quantity(_)
                | Encoding::Source(_)
                | Encoding::FlagWhen(_)
                | Encoding::AssetKey(_),
                false,
            ) => "addend_decimal",
            (
                Encoding::Decimal
                | Encoding::Flag
                | Encoding::Rfc3339
                | Encoding::Iso8601
                | Encoding::UnixSeconds
                | Encoding::UnixMillis
                | Encoding::Asset
                | Encoding::Name
                | Encoding::Tree
                | Encoding::DecimalMap
                | Encoding::Denomination(_)
                | Encoding::Text(_)
                | Encoding::Agreement(_)
                | Encoding::Quantity(_)
                | Encoding::Source(_)
                | Encoding::FlagWhen(_)
                | Encoding::AssetKey(_),
                true,
            ) => "subtrahend_decimal",
        };
        let _ = writeln!(out, "{pad}st.{read}({}, {index}, {var})?;", lit(slot));
    }
    for (states, how) in &shape.reductions {
        let name = lit(states);
        let _ = match how {
            Reduce::Coarsest => writeln!(out, "{pad}st.reduce_coarsest({name}, {var})?;"),
            Reduce::One => writeln!(out, "{pad}st.reduce_one({name}, {var}, None)?;"),
            Reduce::Dimension(fields) => {
                let DimensionFields { when, equals, symbol, registry, states, amount, number, unit, present } = fields.as_ref();
                writeln!(
                    out,
                "{pad}st.reduce_one({name}, {var}, Some(&super::DimensionRule {{
                    when: {when:?}, equals: {equals:?}, symbol: {symbol:?},
                    registry: {registry:?}, states: {states:?}, amount: {amount:?},
                    number: {number:?}, unit: {unit:?}, present: {present:?},
                }}))?;"
                )
            }
        };
    }
    for (event, slot, how) in &shape.attached {
        let (event, slot) = (lit(event), lit(slot));
        let line = match how {
            Attached::Read(Encoding::Decimal) => format!("st.event_decimal({event}, {slot}, {var})?;"),
            Attached::Read(Encoding::Rfc3339) => format!("st.event_rfc3339({event}, {slot}, {var})?;"),
            Attached::Read(Encoding::UnixSeconds) => {
                format!("st.event_unix_seconds({event}, {slot}, {var})?;")
            }
            Attached::Read(Encoding::UnixMillis) => {
                format!("st.event_unix_millis({event}, {slot}, {var})?;")
            }
            Attached::Read(Encoding::Name) => format!("st.event_name({event}, {slot}, {var})?;"),
            Attached::Stated => format!("st.event_stated({event}, {slot}, {var});"),
            Attached::Map(pairs) => {
                let table = pairs
                    .iter()
                    .map(|(token, value)| format!("({}, {})", lit(token), lit(value)))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("st.event_mapped({event}, {slot}, {var}, &[{table}]);")
            }
            Attached::MapRefusing(pairs) => {
                let table = pairs
                    .iter()
                    .map(|(token, value)| format!("({}, {})", lit(token), lit(value)))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("st.event_mapped_refusing({event}, {slot}, {var}, &[{table}])?;")
            }
            // record() admits only the encodings an attached slot's kind reads; were another
            // to reach here, the build stops.
            Attached::Read(
                Encoding::Cents
                | Encoding::Iso8601
                | Encoding::Flag
                | Encoding::Asset
                | Encoding::Tree
                | Encoding::DecimalMap
                | Encoding::Denomination(_)
                | Encoding::Text(_)
                | Encoding::Agreement(_)
                | Encoding::Quantity(_)
                | Encoding::Source(_)
                | Encoding::FlagWhen(_)
                | Encoding::AssetKey(_),
            ) => "compile_error!(\"an attached slot is not read from this encoding\");".to_owned(),
        };
        let _ = writeln!(out, "{pad}{line}");
    }
    let mut prefix;
    let place = if let Some(name) = shape.tree_prefix() {
        prefix = vec![name.replace('{', "{{").replace('}', "}}")];
        for index in 0..indices {
            prefix.push(format!("[{{_i{index}}}]"));
        }
        prefix.as_slice()
    } else if shape.fields.is_empty() {
        place
    } else {
        for field in &shape.fields {
            let name = name_expr(field.states.as_deref(), place, indices);
            read_field(out, &pad, field, &name, var);
        }
        if shape.members.is_empty() {
            return;
        }
        place
    };
    // A book level's slot is ranked by the element of the array it is read in, one level per
    // element; every other slot by its declared rank.
    let ranked = |rank: &usize| match (shape.by_element, indices.checked_sub(1)) {
        (true, Some(innermost)) => format!("_i{innermost}"),
        // record() admits a level slot only under an array; were one to reach here outside it,
        // the build stops.
        (true, None) => "compile_error!(\"a level slot is read outside an array\")".to_owned(),
        (false, _) => rank.to_string(),
    };
    if let (Some((slot, Encoding::Name, rank)), false) = (&shape.slot, shape.mapped.is_empty()) {
        let table = shape
            .mapped
            .iter()
            .map(|(token, name)| format!("({}, {})", lit(token), lit(name)))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "{pad}st.slot_name_mapped({}, {}, {var}, &[{table}])?;",
            lit(slot),
            ranked(rank)
        );
        return;
    }
    if let Some((slot, encoding, rank)) = &shape.slot {
        let _ = writeln!(out, "{pad}{}", slot_read(slot, encoding, &ranked(rank), var));
        return;
    }
    if !shape.positions.is_empty() {
        // An array the venue writes as a tuple: each declared position read as declared, and an
        // element at a position the declaration does not name kept as its tokens say.
        let here = name_expr(None, place, indices);
        let element = format!("t{depth}");
        let position = format!("_p{depth}");
        let _ = writeln!(out, "{pad}match {var}.kind() {{");
        let _ = writeln!(out, "{pad}    Kind::Array => {{");
        let _ = writeln!(out, "{pad}        for ({position}, {element}) in {var}.elements().enumerate() {{");
        let _ = writeln!(out, "{pad}            match {position} {{");
        for (at, inner_shape) in &shape.positions {
            let mut inner = place.to_vec();
            inner.push(format!("[{at}]"));
            let _ = writeln!(out, "{pad}                {at} => {{");
            read_shape(out, depth + 5, inner_shape, &element, &inner, indices);
            let _ = writeln!(out, "{pad}                }}");
        }
        let mut format = place.iter().map(|part| part.as_str()).collect::<String>();
        let _ = write!(format, "[{{{position}}}]");
        let _ = writeln!(
            out,
            "{pad}                _ => st.unlisted(&format!({}), {element}),",
            lit(&format)
        );
        let _ = writeln!(out, "{pad}            }}");
        let _ = writeln!(out, "{pad}        }}");
        let _ = writeln!(out, "{pad}    }}");
        let _ = writeln!(out, "{pad}    Kind::Null => {{}}");
        let _ = writeln!(
            out,
            "{pad}    Kind::Object | Kind::String | Kind::Number | Kind::Flag(_) => st.unlisted({here}, {var}),"
        );
        let _ = writeln!(out, "{pad}}}");
        return;
    }
    if shape.members.is_empty() && shape.each.is_none() {
        // A leaf read only as an addend, a reduction or an attached slot.
        return;
    }
    let here = name_expr(None, place, indices);
    let _ = writeln!(out, "{pad}match {var}.kind() {{");
    if let Some(each) = &shape.each {
        let element = format!("e{depth}");
        let _ = writeln!(out, "{pad}    Kind::Array => {{");
        let _ = writeln!(
            out,
            "{pad}        for (_i{indices}, {element}) in {var}.elements().enumerate() {{"
        );
        let mut inner = place.to_vec();
        inner.push(format!("[{{_i{indices}}}]"));
        read_shape(out, depth + 3, each, &element, &inner, indices + 1);
        let _ = writeln!(out, "{pad}        }}");
        let _ = writeln!(out, "{pad}    }}");
        let _ = writeln!(out, "{pad}    Kind::Null => {{}}");
        let _ = writeln!(
            out,
            "{pad}    Kind::Object | Kind::String | Kind::Number | Kind::Flag(_) => st.unlisted({here}, {var}),"
        );
    } else {
        let member = format!("m{depth}");
        let named = format!("n{depth}");
        let _ = writeln!(out, "{pad}    Kind::Object => {{");
        let _ = writeln!(out, "{pad}        for {member} in {var}.members() {{");
        let _ = writeln!(out, "{pad}            let Some({named}) = {member}.name() else {{");
        let _ = writeln!(out, "{pad}                continue;");
        let _ = writeln!(out, "{pad}            }};");
        let _ = writeln!(out, "{pad}            match &*{named} {{");
        for (name, inner_shape) in &shape.members {
            let mut inner = place.to_vec();
            if !inner.is_empty() {
                inner.push(".".to_owned());
            }
            inner.push(name.replace('{', "{{").replace('}', "}}"));
            let _ = writeln!(out, "{pad}                {} => {{", lit(name));
            read_shape(out, depth + 5, inner_shape, &member, &inner, indices);
            let _ = writeln!(out, "{pad}                }}");
        }
        let unlisted = if place.is_empty() {
            format!("&{named}")
        } else {
            let mut format = place.iter().map(|part| part.as_str()).collect::<String>();
            let _ = write!(format, ".{{{named}}}");
            format!("&format!({})", lit(&format))
        };
        let _ = writeln!(out, "{pad}                _ => st.unlisted({unlisted}, {member}),");
        let _ = writeln!(out, "{pad}            }}");
        let _ = writeln!(out, "{pad}        }}");
        let _ = writeln!(out, "{pad}    }}");
        let _ = writeln!(out, "{pad}    Kind::Null => {{}}");
        if place.is_empty() {
            let _ = writeln!(
                out,
                "{pad}    Kind::Array | Kind::String | Kind::Number | Kind::Flag(_) => {{}}"
            );
        } else {
            let _ = writeln!(
                out,
                "{pad}    Kind::Array | Kind::String | Kind::Number | Kind::Flag(_) => st.unlisted({here}, {var}),"
            );
        }
    }
    let _ = writeln!(out, "{pad}}}");
}

/// The read of one slot of the event a record declares, from `var`, at `rank`: the call that
/// fills it as its encoding gives the value.
fn slot_read(slot: &str, encoding: &Encoding, rank: &str, var: &str) -> String {
    let read = match encoding {
        Encoding::Agreement(registry) => {
            return format!("st.slot_agreement({}, {}, {rank}, {var})?;", lit(slot), lit(registry));
        }
        Encoding::Decimal => "slot_decimal",
        Encoding::Cents => "slot_cents",
        Encoding::Rfc3339 => "slot_rfc3339",
        Encoding::UnixSeconds => "slot_unix_seconds",
        Encoding::UnixMillis => "slot_unix_millis",
        Encoding::Asset => "slot_asset",
        Encoding::Name => "slot_name",
        // record() and place() admit only the encodings a slot's kind reads; were another to
        // reach here, the build stops.
        Encoding::Flag
        | Encoding::Iso8601
        | Encoding::Tree
        | Encoding::DecimalMap
        | Encoding::Denomination(_)
        | Encoding::Text(_)
        | Encoding::Quantity(_)
        | Encoding::Source(_)
        | Encoding::FlagWhen(_)
        | Encoding::AssetKey(_) => return "compile_error!(\"a slot is not read from this encoding\");".to_owned(),
    };
    format!("st.{read}({}, {rank}, {var})?;", lit(slot))
}

fn write_record(out: &mut String, record: &Record) {
    let _ = writeln!(
        out,
        "\n/// `{}`'s `{}` record: its subject and what it states of it.",
        record.venue, record.name
    );
    let _ = writeln!(
        out,
        "fn {}<'f>(frame: Frame<'f>, r: Value<'_>) -> Result<Statement<'f>, DecodeError> {{",
        record.function
    );
    match &record.subject {
        Some((Subject::Fixed(code), registry)) => {
            let _ = writeln!(out, "    let mut st = Statement::of(frame, {}, {});", lit(&record.venue), lit(&record.name));
            let _ = writeln!(out, "    st.subject = Some(({}, {}.to_owned()));", lit(registry), lit(code));
        }
        Some((Subject::Member(member), registry)) => {
            let _ = writeln!(
                out,
                "    let mut st = Statement::about(frame, {}, {}, {}, r.member({}))?;",
                lit(&record.venue),
                lit(&record.name),
                lit(registry),
                lit(member)
            );
            for member in &record.subject_with {
                let _ = writeln!(out, "    st.subject_with(r.member({}))?;", lit(member));
            }
        }
        None => {
            let _ = writeln!(
                out,
                "    let mut st = Statement::of(frame, {}, {});",
                lit(&record.venue),
                lit(&record.name)
            );
        }
    }
    if !record.conditions.is_empty() {
        let kinds = record.conditions.iter().map(bool::to_string).collect::<Vec<_>>().join(", ");
        let _ = writeln!(out, "    st.conditions(&[{kinds}]);");
    }
    if let Declares::Event { constants, sums, .. } = &record.declares {
        for (slot, code, slot_type) in constants {
            let constant = match slot_type {
                SlotType::Name => "slot_name_code",
                // record() admits a constant only for an asset or a name slot.
                SlotType::Asset | SlotType::Decimal | SlotType::Instant | SlotType::Agreement => {
                    "slot_asset_code"
                }
            };
            let _ = writeln!(out, "    st.{constant}({}, {});", lit(slot), lit(code));
        }
        for (slot, addends) in sums {
            let _ = writeln!(out, "    st.sum_of({}, {addends});", lit(slot));
        }
    }
    for (event, slot, value) in &record.attached_constants {
        let _ = writeln!(out, "    st.event_constant({}, {}, {});", lit(event), lit(slot), lit(value));
    }
    if matches!(record.declares, Declares::Agreement) && reduces_alone(&record.shape) {
        let _ = writeln!(out, "    st.reduced_alone();");
    }
    if let Some(member) = &record.subaccount {
        let _ = writeln!(out, "    st.subaccount(r.member({}))?;", lit(member));
    }
    let columns: Vec<_> = record.shape.members.iter()
        .filter(|(_, shape)| shape.fields.iter().any(|field| field.encoding == Encoding::DecimalMap))
        .map(|(member, _)| member)
        .collect();
    if !columns.is_empty() {
        let _ = writeln!(out, "    st.require_columns(r, &{columns:?})?;");
    }
    read_shape(out, 1, &record.shape, "r", &[], 0);
    if let Some(fields) = &record.binary {
        let _ = writeln!(out, "    st.binary(r, &super::binary::Layout {{ {fields} }})?;");
    }
    let _ = writeln!(out, "    Ok(st)");
    let _ = writeln!(out, "}}");
}

/// Whether a shape states nothing but parameters reduced across arrays, and at least one.
fn reduces_alone(shape: &Shape) -> bool {
    fn states_other(shape: &Shape) -> bool {
        !shape.fields.is_empty()
            || shape.slot.is_some()
            || !shape.addends.is_empty()
            || !shape.attached.is_empty()
            || shape.members.values().any(states_other)
            || shape.each.as_deref().is_some_and(states_other)
            || shape.positions.values().any(states_other)
    }
    fn reduces(shape: &Shape) -> bool {
        !shape.reductions.is_empty()
            || shape.members.values().any(reduces)
            || shape.each.as_deref().is_some_and(reduces)
            || shape.positions.values().any(reduces)
    }
    reduces(shape) && !states_other(shape)
}

/// Whether a record declares a listing's book.
fn declares_book(record: &Record) -> bool {
    matches!(&record.declares, Declares::Event { kind, .. } if kind == "book")
}

/// A book record read a second way, for its book alone: the same walk of the same declaration,
/// each token handed to a [`BookStatement`] that reads a level's figures from the venue's digits
/// as whole numbers of decimal units, with no rational in between and nothing allocated once its
/// buffers have grown.
fn write_book_twin(out: &mut String, record: &Record) {
    let Declares::Event { constants, .. } = &record.declares else {
        return;
    };
    let _ = writeln!(
        out,
        "\n/// `{}`'s `{}` record, read for its book alone.",
        record.venue, record.name
    );
    let _ = writeln!(
        out,
        "fn books_{}(st: &mut BookStatement, r: Value<'_>) -> Result<(), DecodeError> {{",
        record.function
    );
    let _ = writeln!(out, "    st.begin({}, {});", lit(&record.venue), lit(&record.name));
    if !record.conditions.is_empty() {
        let kinds = record.conditions.iter().map(bool::to_string).collect::<Vec<_>>().join(", ");
        let _ = writeln!(out, "    st.conditions(&[{kinds}]);");
    }
    for (slot, code, slot_type) in constants {
        match slot_type {
            SlotType::Name => {
                let _ = writeln!(out, "    st.slot_name_code({}, {});", lit(slot), lit(code));
            }
            // A book's constants are names; were another to reach here, the build stops.
            SlotType::Asset | SlotType::Decimal | SlotType::Instant | SlotType::Agreement => {
                let _ = writeln!(out, "    compile_error!(\"a book states a constant that is no name\");");
            }
        }
    }
    read_shape(out, 1, &record.shape, "r", &[], 0);
    let _ = writeln!(out, "    Ok(())");
    let _ = writeln!(out, "}}");
}

/// The walk from `from` to each record of one place, read for books alone: a book record by its
/// twin, and any other record found only as a statement between books, which ends a batch of
/// updates as its event does in the full reading.
fn write_book_place(
    out: &mut String,
    depth: usize,
    counter: &mut usize,
    records: &BTreeMap<String, Record>,
    stated: &Place,
    from: &str,
) -> Result<(), String> {
    let record = records
        .get(&stated.record)
        .ok_or(format!("no record {:?} is declared", stated.record))?;
    let pad = "    ".repeat(depth);
    *counter += 1;
    let label = format!("'b{counter}");
    let leaves = stated.each.iter().any(|step| match step {
        Step::Member(_) | Step::Index(_) => true,
        Step::Each => false,
    });
    let on = stated.on.iter().map(|token| lit(token)).collect::<Vec<_>>().join(" | ");
    if !on.is_empty() {
        let _ = writeln!(out, "{pad}if matches!(&*dispatch, {on}) {{");
    }
    if leaves {
        let _ = writeln!(out, "{pad}{label}: {{");
    } else {
        let _ = writeln!(out, "{pad}{{");
    }
    let mut var = from.to_owned();
    let mut level = depth + 1;
    let mut closers = Vec::new();
    for step in &stated.each {
        *counter += 1;
        let next = format!("v{counter}");
        let pad = "    ".repeat(level);
        match step {
            Step::Member(name) => {
                let _ = writeln!(out, "{pad}let Some({next}) = {var}.member({}) else {{", lit(name));
                let _ = writeln!(out, "{pad}    break {label};");
                let _ = writeln!(out, "{pad}}};");
            }
            Step::Index(position) => {
                let _ = writeln!(out, "{pad}let Some({next}) = {var}.elements().nth({position}) else {{");
                let _ = writeln!(out, "{pad}    break {label};");
                let _ = writeln!(out, "{pad}}};");
            }
            Step::Each => {
                let _ = writeln!(out, "{pad}for {next} in {var}.elements() {{");
                closers.push(level);
                level += 1;
            }
        }
        var = next;
    }
    let pad = "    ".repeat(level);
    if declares_book(record) {
        let _ = writeln!(out, "{pad}books_{}(st, {var})?;", record.function);
        write_fills(out, &pad, stated, from);
        let _ = writeln!(out, "{pad}if st.holds() {{");
        let _ = writeln!(out, "{pad}    st.finish(out)?;");
        let _ = writeln!(out, "{pad}}}");
        // What a book record holds is stated after it.
        if !stated.holds.is_empty() {
            let _ = writeln!(out, "{pad}out.barrier();");
        }
    } else {
        let _ = writeln!(out, "{pad}let _ = {var};");
        let _ = writeln!(out, "{pad}out.barrier();");
    }
    for level in closers.iter().rev() {
        let _ = writeln!(out, "{}}}", "    ".repeat(*level));
    }
    let _ = writeln!(out, "{}}}", "    ".repeat(depth));
    if !on.is_empty() {
        let _ = writeln!(out, "{}}}", "    ".repeat(depth));
    }
    Ok(())
}

/// The statement a record's reading ends in.
fn finish(record: &Record) -> String {
    let end = match &record.declares {
        Declares::Listing { registry, code, legs, outcome } => {
            let legs = match legs {
                None => "None".to_owned(),
                Some([instrument, side, long, short]) => {
                    format!("Some([{}, {}, {}, {}])", lit(instrument), lit(side), lit(long), lit(short))
                }
            };
            let outcome = match outcome {
                None => "None".to_owned(),
                Some(name) => format!("Some({})", lit(name)),
            };
            format!("st.listing({}, {}, {legs}, {outcome}, {}, out)?;", lit(registry), lit(code), record.binary.is_some())
        }
        Declares::Agreement => "st.agreement_terms(out)?;".into(),
        Declares::AccountTerms { whole } => format!("st.account_terms({whole}, out)?;"),
        Declares::Event { kind, .. } => match &record.tick {
            Some(tick) => format!("st.tick(out, {})?;", tick_unit(tick)),
            None => format!("st.{}(out)?;", ident(kind)),
        },
    };
    // A record whose declared conditions do not hold states nothing.
    if record.conditions.is_empty() {
        end
    } else {
        format!("if st.holds() {{ {end} }}")
    }
}

/// One place a message holds records, and the records each of those holds in turn.
struct Place {
    grouping: Option<[String; 3]>,
    each: Vec<Step>,
    record: String,
    inherits: Vec<(String, Field)>,
    /// The slots of the record's event this place states for every record it holds, each from
    /// a member of what holds them (the frame, for a message's own place): the member, the slot
    /// and how its token encodes the value.
    fills: Vec<(String, String, Encoding)>,
    /// The member of the holding record that this record's subject is named within, where the
    /// venue names it only among that holder's records.
    within: Option<String>,
    holds: Vec<Place>,
    /// The dispatch tokens of the frames this place holds records in, where its message tells
    /// its frames apart; every frame where it does not.
    on: Vec<String>,
}

fn place(stated: &Value, nested: bool) -> Result<Place, String> {
    let map = stated.as_object().ok_or("a place is not an object")?;
    for key in map.keys() {
        if !matches!(key.as_str(), "each" | "record" | "grouping" | "holds" | "inherits" | "within" | "on") {
            return Err(format!("a place states an unknown member {key:?}"));
        }
    }
    let each = path(map.get("each").and_then(Value::as_str).ok_or("a place states no path")?)?;
    // A message whose whole payload is one record holds it at "$"; a record held inside another
    // is at least one step from it.
    if each.is_empty() && nested {
        return Err("a held record is at least one step from the record holding it".into());
    }
    let record = map
        .get("record")
        .and_then(Value::as_str)
        .ok_or("a place names no record")?
        .to_owned();
    let mut inherits = Vec::new();
    let mut fills = Vec::new();
    if let Some(stated) = map.get("inherits") {
        for stated in stated.as_array().ok_or("inherits is not a list")? {
            // A slot the record declares held, stated once by what holds the records (a frame's
            // sequence for each book the frame states).
            if let Some(slot) = stated.get("fills") {
                let fill = stated.as_object().ok_or("an inherited slot is an object")?;
                if let Some(key) = fill.keys().find(|key| !matches!(key.as_str(), "at" | "fills" | "as")) {
                    return Err(format!("an inherited slot states an unknown member {key:?}"));
                }
                let slot = slot.as_str().filter(|slot| !slot.is_empty()).ok_or("fills names a slot")?;
                let at = path(fill.get("at").and_then(Value::as_str).ok_or("an inherited slot states no path")?)?;
                let [Step::Member(member)] = at.as_slice() else {
                    return Err("an inherited slot is one named member of what holds the record".into());
                };
                let encoding = encoding(fill.get("as").ok_or("an inherited slot states no encoding")?)?;
                fills.push((member.clone(), slot.to_owned(), encoding));
                continue;
            }
            if !nested {
                return Err("only a record held in another inherits a field from it".into());
            }
            let (at, field) = field(stated)?;
            let ([Step::Member(member)], Some(_)) = (at.as_slice(), &field.states) else {
                return Err("an inherited field is one named member of the holding record".into());
            };
            inherits.push((member.clone(), field));
        }
    }
    let within = match map.get("within") {
        None => None,
        Some(stated) => {
            if !nested {
                return Err("only a record held in another is named within it".into());
            }
            let at = path(stated.as_str().ok_or("within is a path")?)?;
            let [Step::Member(member)] = at.as_slice() else {
                return Err("within is one named member of the holding record".into());
            };
            Some(member.clone())
        }
    };
    let mut holds = Vec::new();
    if let Some(stated) = map.get("holds") {
        for stated in stated.as_array().ok_or("holds is not a list")? {
            holds.push(place(stated, true)?);
        }
    }
    let mut on = Vec::new();
    if let Some(stated) = map.get("on") {
        if nested {
            return Err("only a message's own place reads its dispatch token".into());
        }
        for token in stated.as_array().filter(|tokens| !tokens.is_empty()).ok_or("on is a list of tokens")? {
            on.push(token.as_str().ok_or("a dispatch token is text")?.to_owned());
        }
    }
    let grouping = match map.get("grouping") {
        Some(value) => {
            if !matches!(each.as_slice(), [.., Step::Each, Step::Member(_), Step::Each]) {
                return Err("grouping requires records nested under an array of groups".into());
            }
            let named = |key: &str| value.get(key).and_then(Value::as_str).filter(|s| !s.is_empty())
                .map(str::to_owned).ok_or("grouping needs member, registry and membership");
            if value.as_object().map(|v| v.len()) != Some(3) {
                return Err("invalid grouping".into());
            }
            Some([named("member")?, named("registry")?, named("membership")?])
        }
        None => None,
    };
    Ok(Place { grouping, each, record, inherits, fills, within, holds, on })
}

/// The slots a place states for each record it holds are exactly the slots the record declares
/// held, each read as that slot's kind of value.
fn check_fills(record: &Record, stated: &Place) -> Result<(), String> {
    let held: &[(String, SlotType)] = match &record.declares {
        Declares::Event { held, .. } => held,
        Declares::Listing { .. } | Declares::Agreement | Declares::AccountTerms { .. } => &[],
    };
    for (slot, slot_type) in held {
        let Some((_, _, encoding)) = stated.fills.iter().find(|(_, filled, _)| filled == slot) else {
            return Err(format!("record {:?} declares {slot:?} held, and a place holding it states none", stated.record));
        };
        if !slot_type.reads(encoding) {
            return Err(format!("a place states {slot:?} of {:?} in an encoding that does not give its kind of value", stated.record));
        }
    }
    let mut seen = BTreeSet::new();
    for (_, slot, _) in &stated.fills {
        if !held.iter().any(|(declared, _)| declared == slot) || !seen.insert(slot.as_str()) {
            return Err(format!("a place states {slot:?} of {:?}, which the record does not declare held, or states it twice", stated.record));
        }
    }
    Ok(())
}

/// The reads of the slots a place states for a record it holds, from `from`, what holds it.
fn write_fills(out: &mut String, pad: &str, stated: &Place, from: &str) {
    for (member, slot, encoding) in &stated.fills {
        let _ = writeln!(out, "{pad}if let Some(held) = {from}.member({}) {{", lit(member));
        let _ = writeln!(out, "{pad}    {}", slot_read(slot, encoding, "0", "held"));
        let _ = writeln!(out, "{pad}}}");
    }
}

/// The walk from `from` to each record of one place, and the read of each.
fn write_place(
    out: &mut String,
    depth: usize,
    counter: &mut usize,
    records: &BTreeMap<String, Record>,
    stated: &Place,
    from: &str,
    top: bool,
) -> Result<(), String> {
    let record = records
        .get(&stated.record)
        .ok_or(format!("no record {:?} is declared", stated.record))?;
    check_fills(record, stated)?;
    let pad = "    ".repeat(depth);
    *counter += 1;
    let label = format!("'p{counter}");
    // A block left at the first member the payload does not hold. Only a path with a member
    // step leaves it, and a label nothing breaks to is not written.
    let leaves = stated.each.iter().any(|step| match step {
        Step::Member(_) | Step::Index(_) => true,
        Step::Each => false,
    });
    let on = stated
        .on
        .iter()
        .map(|token| lit(token))
        .collect::<Vec<_>>()
        .join(" | ");
    // A place of a message that tells its frames apart reads only the frames its tokens name.
    if !on.is_empty() {
        let _ = writeln!(out, "{pad}if matches!(dispatch.as_str(), {on}) {{");
    }
    if leaves {
        let _ = writeln!(out, "{pad}{label}: {{");
    } else {
        let _ = writeln!(out, "{pad}{{");
    }
    let mut var = from.to_owned();
    let mut level = depth + 1;
    let mut closers = Vec::new();
    let mut found = !top;
    let mut holder = String::new();
    for (index, step) in stated.each.iter().enumerate() {
        if index + 2 == stated.each.len() {
            holder.clone_from(&var);
        }
        *counter += 1;
        let next = format!("v{counter}");
        let pad = "    ".repeat(level);
        match step {
            Step::Member(name) => {
                let _ = writeln!(out, "{pad}let Some({next}) = {var}.member({}) else {{", lit(name));
                let _ = writeln!(out, "{pad}    break {label};");
                let _ = writeln!(out, "{pad}}};");
            }
            Step::Index(position) => {
                let _ = writeln!(out, "{pad}let Some({next}) = {var}.elements().nth({position}) else {{");
                let _ = writeln!(out, "{pad}    break {label};");
                let _ = writeln!(out, "{pad}}};");
            }
            Step::Each => {
                // A message held as an array is found where the array is, holding records or not.
                if !found {
                    let _ = writeln!(out, "{pad}if {var}.kind() == Kind::Array {{");
                    let _ = writeln!(out, "{pad}    found = true;");
                    let _ = writeln!(out, "{pad}}}");
                    found = true;
                }
                let _ = writeln!(out, "{pad}for {next} in {var}.elements() {{");
                closers.push(level);
                level += 1;
            }
        }
        if !found {
            let _ = writeln!(out, "{}found = true;", "    ".repeat(level));
            found = true;
        }
        var = next;
    }
    if !found {
        // The payload is the record.
        let _ = writeln!(out, "{}found = true;", "    ".repeat(level));
    }
    let pad = "    ".repeat(level);
    let binding = if stated.grouping.is_none() && stated.inherits.is_empty() && stated.within.is_none() && stated.fills.is_empty() {
        "st"
    } else {
        "mut st"
    };
    let _ = writeln!(out, "{pad}let {binding} = {}(frame, {var})?;", record.function);
    if let Some([member, registry, membership]) = &stated.grouping {
        let _ = writeln!(out, "{pad}st.grouping({holder}.member({}), {}, {})?;",
            lit(member), lit(registry), lit(membership));
    }
    write_fills(out, &pad, stated, from);
    if let Some(member) = &stated.within {
        if record.subject.is_none() {
            return Err(format!("record {:?} names no subject to be within another", stated.record));
        }
        let _ = writeln!(out, "{pad}st.within({from}.member({}))?;", lit(member));
    }
    for (member, field) in &stated.inherits {
        let states = field.states.as_deref().ok_or("an inherited field states no name")?;
        // What the holding record states holds for each record it holds, where that record
        // does not state it itself.
        *counter += 1;
        let inherit = format!("'i{counter}");
        let _ = writeln!(out, "{pad}{inherit}: {{");
        let _ = writeln!(out, "{pad}    if st.states({}) {{", lit(states));
        let _ = writeln!(out, "{pad}        break {inherit};");
        let _ = writeln!(out, "{pad}    }}");
        let _ = writeln!(out, "{pad}    let Some(held) = {from}.member({}) else {{", lit(member));
        let _ = writeln!(out, "{pad}        break {inherit};");
        let _ = writeln!(out, "{pad}    }};");
        read_field(out, &format!("{pad}    "), field, &lit(states), "held");
        let _ = writeln!(out, "{pad}}}");
    }
    let _ = writeln!(out, "{pad}{}", finish(record));
    for held in &stated.holds {
        write_place(out, level, counter, records, held, &var, false)?;
    }
    for level in closers.iter().rev() {
        let _ = writeln!(out, "{}}}", "    ".repeat(*level));
    }
    let _ = writeln!(out, "{}}}", "    ".repeat(depth));
    if !on.is_empty() {
        let _ = writeln!(out, "{}}}", "    ".repeat(depth));
    }
    Ok(())
}

/// A fixed unit for a relayed series or for a named denomination of its quote asset.
fn relay_dimension(unit: &Value) -> Result<String, String> {
    let (dimension, scale) = match (unit.get("asset"), unit.get("ratio")) {
        (Some(Value::String(code)), None) if !code.is_empty() => {
            let scale = power_of_ten(&unit["scale"])?;
            (format!("Dimension::Asset {{ asset: crate::num::asset({}) }}", lit(code)), scale)
        }
        (None, Some(scale)) => ("Dimension::Ratio".to_owned(), power_of_ten(scale)?),
        _ => return Err(format!("invalid relay unit {unit}")),
    };
    let (numer, denom) = scale;
    Ok(format!("Some(UnitSpec::of({dimension}, Denominator::One, Scale {{ numer: {numer}, denom: {denom} }}.q()?))"))
}

/// Compile the same unit and alias readers for text and binary relays. A series with an explicit
/// unit takes precedence over its symbol grammar, including for symbols without a quote.
fn relay_units(sources: &[(String, Value)]) -> Result<String, String> {
    let mut out = String::from("fn unit(origin: &str, channel: &str, series: &str) -> Option<UnitSpec> {\n");
    out.push_str("match (origin, channel) {\n");
    let mut aliases_out = String::from(
        "pub(crate) fn stream_of(origin: &str, channel: &str, key: &str) -> Option<&'static str> {\nmatch (origin, channel, key) {\n",
    );
    for (file, doc) in sources {
        let Some(relays) = doc.get("relays") else { continue };
        let origin = doc["origin"].as_str().ok_or_else(|| format!("{file}: missing origin"))?;
        for (channel, relay) in relays.as_object().ok_or_else(|| format!("{file}: invalid relays"))? {
            if let Some(aliases) = relay.get("aliases") {
                let map = aliases.as_object().ok_or_else(|| format!("{file}: relay {channel:?} aliases must be a map"))?;
                for (venue_key, stream_id) in map {
                    let stream_id = stream_id
                        .as_str()
                        .filter(|s| !s.is_empty())
                        .ok_or_else(|| format!("{file}: relay {channel:?} alias {venue_key:?} must be non-empty string"))?;
                    let _ = writeln!(
                        aliases_out,
                        "({}, {}, {}) => Some({}),",
                        lit(origin),
                        lit(channel),
                        lit(venue_key),
                        lit(stream_id),
                    );
                }
            }
            let unit = &relay["unit"];
            let _ = writeln!(out, "({}, {}) => {{", lit(origin), lit(channel));
            if let Some(delimiter) = unit.get("quote_after") {
                let delimiter = delimiter.as_str().filter(|s| !s.is_empty()).ok_or("empty quote delimiter")?;
                let series = unit["series"].as_object().ok_or("expected relay series units")?;
                for (symbol, stated) in series {
                    let _ = writeln!(out, "if series == {} {{ return {}; }}", lit(symbol), relay_dimension(stated)?);
                }
                let _ = writeln!(out, "let mut parts = series.split({});", lit(delimiter));
                out.push_str("let (base, quote) = (parts.next()?, parts.next()?);\n");
                out.push_str("if base.is_empty() || quote.is_empty() || parts.next().is_some() { return None; }\n");
                let denominations = unit["denominations"].as_object().ok_or("expected quote denominations")?;
                for (symbol, stated) in denominations {
                    let _ = writeln!(out, "if quote == {} {{ return {}; }}", lit(symbol), relay_dimension(stated)?);
                }
                out.push_str("Some(UnitSpec::of(Dimension::Asset { asset: crate::num::asset(quote) }, Denominator::One, exact::num::PosQ::one()))");
            } else if let Some(series) = unit.get("series").and_then(Value::as_object) {
                for (symbol, stated) in series {
                    let _ = writeln!(out, "if series == {} {{ return {}; }}", lit(symbol), relay_dimension(stated)?);
                }
                out.push_str("None");
            } else {
                out.push_str(&relay_dimension(unit)?);
            }
            out.push_str("},\n");
        }
    }
    out.push_str("_ => None, } }\n");
    aliases_out.push_str("_ => None, }\n}\n");
    out.push_str(&aliases_out);
    Ok(out)
}

fn generate(sources: &[(String, Value)]) -> Result<String, String> {
    let mut out = String::from(
        "// Written by build.rs from the records and messages rows/sources declares. Not edited.\n",
    );
    let mut messages: BTreeMap<String, String> = BTreeMap::new();
    // Each message that states books, by its reading for books alone.
    let mut book_messages: BTreeMap<String, String> = BTreeMap::new();
    // Each message that states a series' value.
    let mut tick_messages: BTreeSet<String> = BTreeSet::new();
    // Each message's frames that are whole texts and state nothing (a keepalive's reply).
    let mut literals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    // What each declared series is, by its publisher and measure.
    let mut meanings: BTreeMap<(String, String), String> = BTreeMap::new();
    for (file, doc) in sources {
        let within = |why: String| format!("{file}: {why}");
        let (Some(stated_records), stated_messages) = (doc.get("records"), doc.get("messages"))
        else {
            if doc.get("messages").is_some() {
                return Err(within("messages without records".into()));
            }
            continue;
        };
        let text = |key: &str| {
            doc.get(key)
                .and_then(Value::as_str)
                .filter(|text| !text.is_empty())
                .ok_or(within(format!("a declaration of records states no {key}")))
        };
        let (origin, venue) = (text("origin")?, text("venue")?);
        let mut records = BTreeMap::new();
        for (name, stated) in stated_records
            .as_object()
            .ok_or(within("records is not a map".into()))?
        {
            let record = record(venue, origin, name, stated)
                .map_err(|why| within(format!("record {name:?}: {why}")))?;
            if let (Some(tick), Declares::Event { constants, .. }) = (&record.tick, &record.declares) {
                let constant = |slot: &str| {
                    constants
                        .iter()
                        .find(|(stated, _, _)| stated == slot)
                        .map(|(_, code, _)| code.clone())
                };
                let (Some(publisher), Some(measure)) = (constant("publisher"), constant("measure")) else {
                    return Err(within(format!(
                        "record {name:?}: a tick names its publisher and its measure as constants, so each series it states has one meaning"
                    )));
                };
                let role = tick
                    .role
                    .iter()
                    .map(|(key, value)| format!("({}, {})", lit(key), lit(value)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let subject = match &tick.subject {
                    Some(registry) => format!("Some({})", lit(registry)),
                    None => "None".to_owned(),
                };
                let entry = format!(
                    "    SeriesMeaning {{ publisher: {}, measure: {}, role: &[{role}], unit: {}, subject: {subject} }},",
                    lit(&publisher),
                    lit(&measure),
                    tick_unit(tick)
                );
                if meanings.insert((publisher.clone(), measure.clone()), entry).is_some() {
                    return Err(within(format!(
                        "record {name:?}: {publisher}'s series {measure:?} is declared by two records"
                    )));
                }
            }
            write_record(&mut out, &record);
            if declares_book(&record) {
                write_book_twin(&mut out, &record);
            }
            records.insert(name.clone(), record);
        }
        let stated_messages = stated_messages
            .and_then(Value::as_object)
            .ok_or(within("records without messages".into()))?;
        let mut held = BTreeSet::new();
        for (name, stated) in stated_messages {
            let within = |why: String| within(format!("message {name:?}: {why}"));
            let function = format!("message_{}", ident(name));
            let mut body = String::new();
            let mut counter = 0;
            let mut book_body = String::new();
            let mut book_counter = 0;
            let mut books = false;
            let mut ticks = false;
            let map = stated.as_object().ok_or(within("not an object".into()))?;
            for key in map.keys() {
                if !matches!(key.as_str(), "provenance" | "places" | "dispatch" | "session" | "literals" | "batched") {
                    return Err(within(format!("unknown member {key:?}")));
                }
            }
            // A message whose frames share one socket and one envelope tells them apart by a
            // token of a text each frame states (a channel name), cut at its separator and
            // compared whole. A frame that states no such text is one of the session's own (a
            // reply, a heartbeat), which the declaration says states nothing.
            let dispatch = match map.get("dispatch") {
                None => None,
                Some(stated) => {
                    let stated = stated.as_object().ok_or(within("dispatch is not an object".into()))?;
                    for key in stated.keys() {
                        if !matches!(key.as_str(), "at" | "cut" | "token" | "absent") {
                            return Err(within(format!("dispatch states an unknown member {key:?}")));
                        }
                    }
                    let written = stated.get("at").and_then(Value::as_str).ok_or(within("dispatch states no path".into()))?;
                    let at = path(written)
                        .map_err(within)?;
                    let mut members = Vec::new();
                    for step in &at {
                        match step {
                            Step::Member(name) => members.push(lit(name)),
                            Step::Each | Step::Index(_) => {
                                return Err(within("a dispatch path is member names alone".into()))
                            }
                        }
                    }
                    let cut = stated
                        .get("cut")
                        .and_then(Value::as_str)
                        .filter(|cut| cut.chars().count() == 1)
                        .ok_or(within("dispatch cuts at one character".into()))?;
                    let token = stated
                        .get("token")
                        .and_then(Value::as_u64)
                        .ok_or(within("dispatch names the token by its position".into()))?;
                    // What a frame that states no such text is: one of the session's own, which
                    // states nothing, or no frame of the message at all (a venue's error, which
                    // names no channel), which is refused.
                    let refused = match stated.get("absent").and_then(Value::as_str) {
                        Some("states nothing") => false,
                        Some("refused") => true,
                        Some(_) | None => {
                            return Err(within(
                                "dispatch says what a frame without the text is: \"states nothing\" or \"refused\"".into(),
                            ))
                        }
                    };
                    let absent = format!("a {name} frame states no {written}");
                    Some((members.join(", "), cut.to_owned(), token, refused.then_some(absent)))
                }
            };
            provenance(map.get("provenance")).map_err(within)?;
            let mut stated_literals = Vec::new();
            if let Some(stated) = map.get("literals") {
                for text in stated.as_array().filter(|texts| !texts.is_empty()).ok_or(within("literals is a list of texts".into()))? {
                    stated_literals.push(text.as_str().ok_or(within("a literal is text".into()))?.to_owned());
                }
            }
            literals.insert(name.clone(), stated_literals);
            let places = map
                .get("places")
                .and_then(Value::as_array)
                .filter(|places| !places.is_empty())
                .ok_or(within("states no places".into()))?;
            // A message whose whole payload is one record, whatever it holds, has nothing to
            // look for: it is found wherever it is read, so it has that one place and no other.
            let mut whole = false;
            for stated in places {
                let stated = place(stated, false).map_err(within)?;
                if stated.on.is_empty() == dispatch.is_some() {
                    return Err(within("a message that tells its frames apart names the tokens of each place, and only it".into()));
                }
                let is_whole = stated.each.is_empty() && stated.on.is_empty();
                if is_whole && places.len() != 1 {
                    return Err(within("a record that is the whole payload is its message's only place".into()));
                }
                whole |= is_whole;
                write_place(&mut body, 1, &mut counter, &records, &stated, "root", !is_whole)
                    .map_err(within)?;
                books |= records.get(&stated.record).is_some_and(declares_book);
                write_book_place(&mut book_body, 1, &mut book_counter, &records, &stated, "root").map_err(within)?;
                let mut pending = vec![&stated];
                while let Some(next) = pending.pop() {
                    held.insert(next.record.clone());
                    ticks |= records.get(&next.record).is_some_and(|record| record.tick.is_some());
                    pending.extend(next.holds.iter());
                }
            }
            // A venue that sends several frames as one JSON array (Polymarket's books on
            // subscription) declares its message batched: a payload that is an array is each of
            // its elements read as a frame, and any other payload is one frame.
            let batched = match map.get("batched") {
                None => false,
                Some(Value::Bool(batched)) => *batched,
                Some(_) => return Err(within("batched is true or false".into())),
            };
            let one = if batched { format!("{function}_frame") } else { function.clone() };
            if batched {
                let _ = writeln!(out, "\n/// The `{name}` message: one frame, or a list of frames.");
                let _ = writeln!(
                    out,
                    "fn {function}(frame: Frame<'_>, root: Value<'_>, out: &mut Stated) -> Result<(), DecodeError> {{"
                );
                let _ = writeln!(out, "    if root.kind() == Kind::Array {{");
                let _ = writeln!(out, "        for element in root.elements() {{");
                let _ = writeln!(out, "            {one}(frame, element, out)?;");
                let _ = writeln!(out, "        }}");
                let _ = writeln!(out, "        return Ok(());");
                let _ = writeln!(out, "    }}");
                let _ = writeln!(out, "    {one}(frame, root, out)");
                let _ = writeln!(out, "}}");
            }
            let _ = writeln!(out, "\n/// The `{name}` message: each record it holds, where it holds it.");
            let _ = writeln!(
                out,
                "fn {one}(frame: Frame<'_>, root: Value<'_>, out: &mut Stated) -> Result<(), DecodeError> {{"
            );
            if !whole {
                let _ = writeln!(out, "    let mut found = false;");
            }
            // Frames that are the session's own (a subscription's acknowledgement), by a token
            // the declaration lists, state nothing.
            let session = match map.get("session") {
                None => None,
                Some(stated) => {
                    let at = path(stated.get("at").and_then(Value::as_str).ok_or(within("session states no path".into()))?)
                        .map_err(within)?;
                    let mut members = Vec::new();
                    for step in &at {
                        match step {
                            Step::Member(name) => members.push(lit(name)),
                            Step::Each | Step::Index(_) => {
                                return Err(within("a session path is member names alone".into()))
                            }
                        }
                    }
                    let tokens = stated
                        .get("in")
                        .and_then(Value::as_array)
                        .filter(|tokens| !tokens.is_empty())
                        .ok_or(within("session lists the tokens of the session's frames".into()))?
                        .iter()
                        .map(|token| token.as_str().map(lit).ok_or(within("a session token is text".into())))
                        .collect::<Result<Vec<_>, _>>()?;
                    Some((members.join(", "), tokens.join(" | ")))
                }
            };
            if let Some((members, tokens)) = &session {
                let _ = writeln!(out, "    if matches!(super::text_at(root, &[{members}]).as_deref(), Some({tokens})) {{");
                let _ = writeln!(out, "        return Ok(());");
                let _ = writeln!(out, "    }}");
            }
            if let Some((members, cut, token, refused)) = &dispatch {
                let _ = writeln!(
                    out,
                    "    let Some(dispatch) = dispatch_token(root, &[{members}], {}, {token}) else {{",
                    format!("{cut:?}").replace('"', "'")
                );
                match refused {
                    Some(why) => {
                        let _ = writeln!(out, "        return Err(DecodeError::new(frame.origin, frame.channel, {}));", lit(why));
                    }
                    None => {
                        let _ = writeln!(out, "        return Ok(());");
                    }
                }
                let _ = writeln!(out, "    }};");
            }
            out.push_str(&body);
            if whole {
                let _ = writeln!(out, "    Ok(())");
            } else {
                let _ = writeln!(out, "    if found {{");
                let _ = writeln!(out, "        Ok(())");
                let _ = writeln!(out, "    }} else {{");
                let _ = writeln!(
                    out,
                    "        Err(DecodeError::new(frame.origin, frame.channel, {}))",
                    lit(&format!("the payload holds none of the places a {name} message states its records at"))
                );
                let _ = writeln!(out, "    }}");
            }
            let _ = writeln!(out, "}}");
            if books {
                // The same message read for its books alone, frame by frame as above.
                let twin = format!("books_{function}");
                let twin_one = if batched { format!("{twin}_frame") } else { twin.clone() };
                if batched {
                    let _ = writeln!(out, "\n/// The `{name}` message's books: one frame, or a list of frames.");
                    let _ = writeln!(
                        out,
                        "fn {twin}(root: Value<'_>, st: &mut BookStatement, out: &mut BookFrame) -> Result<(), DecodeError> {{"
                    );
                    let _ = writeln!(out, "    if root.kind() == Kind::Array {{");
                    let _ = writeln!(out, "        for element in root.elements() {{");
                    let _ = writeln!(out, "            {twin_one}(element, st, out)?;");
                    let _ = writeln!(out, "        }}");
                    let _ = writeln!(out, "        return Ok(());");
                    let _ = writeln!(out, "    }}");
                    let _ = writeln!(out, "    {twin_one}(root, st, out)");
                    let _ = writeln!(out, "}}");
                }
                let _ = writeln!(out, "\n/// The `{name}` message's books, where it holds them.");
                let _ = writeln!(
                    out,
                    "fn {twin_one}(root: Value<'_>, st: &mut BookStatement, out: &mut BookFrame) -> Result<(), DecodeError> {{"
                );
                if let Some((members, tokens)) = &session {
                    let _ = writeln!(out, "    if matches!(super::stated_at(root, &[{members}]).as_deref(), Some({tokens})) {{");
                    let _ = writeln!(out, "        return Ok(());");
                    let _ = writeln!(out, "    }}");
                }
                if let Some((members, cut, token, refused)) = &dispatch {
                    let _ = writeln!(
                        out,
                        "    let Some(dispatch) = super::dispatch_piece(root, &[{members}], {}, {token}) else {{",
                        format!("{cut:?}").replace('"', "'")
                    );
                    match refused {
                        Some(why) => {
                            let _ = writeln!(out, "        return Err(st.frame_refused({}));", lit(why));
                        }
                        None => {
                            let _ = writeln!(out, "        return Ok(());");
                        }
                    }
                    let _ = writeln!(out, "    }};");
                }
                out.push_str(&book_body);
                let _ = writeln!(out, "    Ok(())");
                let _ = writeln!(out, "}}");
                book_messages.insert(name.clone(), twin);
            }
            if ticks {
                tick_messages.insert(name.clone());
            }
            if messages.insert(name.clone(), function).is_some() {
                return Err(within("declared twice".into()));
            }
        }
        if let Some(unheld) = records.keys().find(|name| !held.contains(*name)) {
            return Err(within(format!("record {unheld:?} is held by no message")));
        }
    }
    let _ = writeln!(out, "\n/// A message some source declaration states the layout of, by its declared name.");
    let _ = writeln!(out, "#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]");
    let _ = writeln!(out, "pub enum Message {{");
    for name in messages.keys() {
        let _ = writeln!(out, "    /// `{name}`");
        let _ = writeln!(out, "    {},", variant(name));
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "\nimpl Message {{");
    let _ = writeln!(out, "    /// The message a declaration names, by its whole name.");
    let _ = writeln!(out, "    pub fn named(name: &str) -> Option<Self> {{");
    let _ = writeln!(out, "        match name {{");
    for name in messages.keys() {
        let _ = writeln!(out, "            {} => Some(Self::{}),", lit(name), variant(name));
    }
    let _ = writeln!(out, "            _ => None,");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "\n    /// Every message this build declares.");
    let _ = writeln!(out, "    pub const ALL: [Self; {}] = [", messages.len());
    for name in messages.keys() {
        let _ = writeln!(out, "        Self::{},", variant(name));
    }
    let _ = writeln!(out, "    ];");
    let _ = writeln!(out, "\n    pub fn name(self) -> &'static str {{");
    let _ = writeln!(out, "        match self {{");
    for name in messages.keys() {
        let _ = writeln!(out, "            Self::{} => {},", variant(name), lit(name));
    }
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "\n/// Whether a payload is, whole, one of the texts its message declares states nothing.");
    // A parameter no arm reads is named as unread, so a build with no declared literal has no
    // unused variable.
    let payload = if literals.values().any(|texts| !texts.is_empty()) { "payload" } else { "_payload" };
    let _ = writeln!(out, "pub(super) fn literal(message: Message, {payload}: &[u8]) -> bool {{");
    let _ = writeln!(out, "    match message {{");
    for name in messages.keys() {
        let Some(texts) = literals.get(name) else {
            return Err(format!("message {name:?} states no literals list"));
        };
        if texts.is_empty() {
            let _ = writeln!(out, "        Message::{} => false,", variant(name));
        } else {
            let alternatives = texts.iter().map(|text| format!("b{}", lit(text))).collect::<Vec<_>>().join(" | ");
            let _ = writeln!(out, "        Message::{} => matches!(payload, {alternatives}),", variant(name));
        }
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "\n/// Read one payload as the message it is declared to be.");
    let _ = writeln!(
        out,
        "pub(super) fn read(message: Message, frame: Frame<'_>, root: Value<'_>, out: &mut Stated) -> Result<(), DecodeError> {{"
    );
    let _ = writeln!(out, "    match message {{");
    for (name, function) in &messages {
        let _ = writeln!(out, "        Message::{} => {function}(frame, root, out),", variant(name));
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "\n/// Whether a message states any series' value.");
    let _ = writeln!(out, "pub(super) fn states_ticks(message: Message) -> bool {{");
    let _ = writeln!(out, "    match message {{");
    for name in messages.keys() {
        let _ = writeln!(out, "        Message::{} => {},", variant(name), tick_messages.contains(name));
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "\n/// Whether a message states any listing's book.");
    let _ = writeln!(out, "pub(super) fn states_books(message: Message) -> bool {{");
    let _ = writeln!(out, "    match message {{");
    for name in messages.keys() {
        let _ = writeln!(out, "        Message::{} => {},", variant(name), book_messages.contains_key(name));
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "\n/// Read one payload's books as the message it is declared to be; nothing where it states none.");
    // A build none of whose messages states books names no parameter it reads.
    let (root, st, frame) = if book_messages.is_empty() { ("_root", "_st", "_out") } else { ("root", "st", "out") };
    let _ = writeln!(
        out,
        "pub(super) fn read_books(message: Message, {root}: Value<'_>, {st}: &mut BookStatement, {frame}: &mut BookFrame) -> Result<(), DecodeError> {{"
    );
    let _ = writeln!(out, "    match message {{");
    for name in messages.keys() {
        match book_messages.get(name) {
            Some(twin) => {
                let _ = writeln!(out, "        Message::{} => {twin}(root, st, out),", variant(name));
            }
            None => {
                let _ = writeln!(out, "        Message::{} => Ok(()),", variant(name));
            }
        }
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "\n/// What every series a declared tick states is, by its publisher and measure: its role, its\n/// unit, and the registry its series' codes name things in."
    );
    let _ = writeln!(out, "pub(super) static SERIES_MEANINGS: &[SeriesMeaning] = &[");
    for entry in meanings.values() {
        let _ = writeln!(out, "{entry}");
    }
    let _ = writeln!(out, "];");
    Ok(out)
}

fn main() -> Result<(), String> {
    let var = |name: &str| std::env::var(name).map_err(|e| format!("{name}: {e}"));
    // Cargo can reuse this output in a different checkout sharing the target directory.
    // Watch paths relative to the package and resolve includes when rustc compiles the crate.
    let dir = PathBuf::from("../../rows/sources");
    // Switching back to a checkout with older mtimes would otherwise skip generation entirely.
    println!("cargo:rerun-if-env-changed=PWD");
    println!("cargo:rerun-if-changed={}", dir.display());
    println!("cargo:rerun-if-changed=build.rs");
    let mut paths = Vec::new();
    for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = entry.map_err(|e| e.to_string())?.path();
        if path.extension().is_some_and(|x| x == "json") {
            paths.push(path);
        }
    }
    paths.sort();
    let mut sources = Vec::new();
    for path in paths {
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let doc: Value =
            serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
        sources.push((path.display().to_string(), doc));
    }
    let written = generate(&sources)?;
    let out_dir = PathBuf::from(var("OUT_DIR")?);
    let out = out_dir.join("relay_units.rs");
    std::fs::write(&out, relay_units(&sources)?).map_err(|e| format!("{}: {e}", out.display()))?;
    let out = out_dir.join("messages.rs");
    std::fs::write(&out, written).map_err(|e| format!("{}: {e}", out.display()))?;
    // This build's declarations, in the binary, so that what the build states is the same wherever
    // it runs and its digest covers it.
    let mut embedded = String::from(
        "// Written by build.rs: rows/sources as this build read it. Not edited.\n\
         pub(crate) const SOURCES: &[(&str, &[u8])] = &[\n",
    );
    for (file, _) in &sources {
        let path = PathBuf::from(file);
        let name = path.file_name().and_then(|name| name.to_str()).ok_or(format!("{file}: no name"))?;
        let _ = writeln!(embedded,
            "    ({}, include_bytes!(concat!(env!(\"CARGO_MANIFEST_DIR\"), {}))),",
            lit(name), lit(&format!("/{file}")));
    }
    embedded.push_str("];\n");
    let out = out_dir.join("sources.rs");
    std::fs::write(&out, embedded).map_err(|e| format!("{}: {e}", out.display()))?;
    // The decoders of the binary schemas the declarations state, from the archived schemas.
    println!("cargo:rerun-if-changed=build_sbe.rs");
    let evidence = PathBuf::from("../../rows/evidence");
    let (decoders, schemas) = sbe::generate(&sources, &evidence)?;
    for schema in schemas {
        println!("cargo:rerun-if-changed={}", schema.display());
    }
    let out = out_dir.join("sbe.rs");
    std::fs::write(&out, decoders).map_err(|e| format!("{}: {e}", out.display()))
}
