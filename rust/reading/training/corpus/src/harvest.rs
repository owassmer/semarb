//! Public evidence read from a tape through the one door (`intake::Fold`), each item with the
//! receipt it became known at.
//!
//! Only frames recorded under no account are read. An account's frames are private, so none of
//! their events enter the corpus, whatever the events are. The fold is projected to nothing: every
//! frame is decoded exactly as a full fold decodes it, and no event is kept in its view, so a
//! harvest holds one item at a time and not the world. The items:
//!
//! - a declaration version: a listing's (`Event::ListingDeclared`) or a parent agreement's
//!   (`Event::AgreementTerms`) texts, fields, parents and legs;
//! - a determination (`Event::Determination`): the label, the payout per contract with its unit
//!   and basis, whether it is preliminary, and the underlying value the issuer states;
//! - a finalization (`Event::SettlementFinalized`);
//! - a served source version (`Event::SourceServed`), with its publication, effect and lineage;
//! - a measurement: a stream tick (`Event::StreamTick`) or an official release with its revision
//!   (`Event::OfficialRelease`).
//!
//! An item repeated unchanged (a page polled again) is one item.

use std::collections::{BTreeMap, HashMap};
use std::path::Path;

use exact::instant::UtcInstant;
use exact::name::Scoped;
use exact::num::{Int, Mag, Sign, Q};
use exact::schema::{FixBasis, Leg, Param, ParamValue};
use exact::unit::{Denominator, UnitSpec};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tape::record::Record as TapeRecord;
use tape::store::TapeReader;
use view::Event;

use crate::record::{DeclaredField, Dimension, Frame, Name, Receipt, Stated, Unit, Value};
use crate::{hex, tokens};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TextParam {
    pub parameter: Name,
    pub source: Name,
    pub text: String,
}

/// One leg of a combination: the instrument, the side, and how much of it to one unit.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LegRecord {
    pub instrument: Name,
    pub sign: String,
    pub ratio: String,
}

/// One version of one agreement's declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Declared {
    /// The listing, or the parent agreement whose terms these are.
    pub subject: Name,
    pub constituting_source: Option<Name>,
    pub received: Receipt,
    pub frame: Frame,
    pub texts: Vec<TextParam>,
    pub fields: Vec<DeclaredField>,
    /// The agreements it is declared under (its event, its series), sorted.
    pub parents: Vec<Name>,
    pub legs: Vec<LegRecord>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Determined {
    pub listing: Name,
    pub label: String,
    pub payout: String,
    pub unit: Unit,
    pub basis: Option<String>,
    pub preliminary: bool,
    pub stated_underlying: Option<Stated>,
    pub received: Receipt,
    pub frame: Frame,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Finalized {
    pub listing: Name,
    pub received: Receipt,
    pub frame: Frame,
}

/// One version of a governing source an issuer served.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Served {
    pub source: Name,
    pub digest: String,
    pub version_tag: Option<String>,
    /// Nanoseconds from the Unix epoch.
    pub published_at: Option<String>,
    pub effective_at: Option<String>,
    pub supersedes: Option<String>,
    pub content_type: Option<String>,
    pub body_len: Option<u64>,
    /// The fold verified the content-addressed blob on disk.
    pub body_stored: bool,
    /// The SHA-256 of the body the frame carried inline, kept in the spool's `blobs`.
    pub inline_body: Option<String>,
    pub received: Receipt,
    pub frame: Frame,
}

/// A measurement: a stream's tick, or an official release with its revision.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Measured {
    pub party: Name,
    pub quantity: Name,
    /// The stream's label, or the release's period.
    pub series: String,
    pub value: String,
    pub unit: Unit,
    /// None for a tick; 0 for a first print, 1 and up for revisions.
    pub revision: Option<u32>,
    pub published_at: Option<String>,
    pub valid_at: Option<String>,
    pub received: Receipt,
    pub frame: Frame,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "item", rename_all = "snake_case")]
pub enum Item {
    Declared(Declared),
    Determined(Determined),
    Finalized(Finalized),
    Served(Served),
    Measured(Measured),
}

impl Item {
    pub fn kind(&self) -> &'static str {
        match self {
            Item::Declared(_) => "declared",
            Item::Determined(_) => "determined",
            Item::Finalized(_) => "finalized",
            Item::Served(_) => "served",
            Item::Measured(_) => "measured",
        }
    }
}

/// What a harvest read, and what it left aside.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Summary {
    pub records: u64,
    pub through: Option<Receipt>,
    pub frames: u64,
    /// Frames recorded under an account, read by the fold and by nothing here.
    pub private_frames: u64,
    pub items: BTreeMap<&'static str, u64>,
    pub repeats: BTreeMap<&'static str, u64>,
    /// Frames the fold could not decode, by origin and channel.
    pub decode_errors: BTreeMap<(String, String), u64>,
    /// Items whose names are not UTF-8.
    pub unnamed: u64,
    /// Parameters and values left aside, by kind.
    pub uncompared: BTreeMap<&'static str, u64>,
}

impl Summary {
    pub fn report(&self) -> serde_json::Value {
        serde_json::json!({
            "tape_records": self.records,
            "through": self.through,
            "frames": self.frames,
            "private_frames": self.private_frames,
            "items": self.items,
            "repeats": self.repeats,
            "unnamed": self.unnamed,
            "uncompared": self.uncompared,
            "decode_errors": self.decode_errors.iter()
                .map(|((origin, channel), frames)| serde_json::json!({"origin": origin, "channel": channel, "frames": frames}))
                .collect::<Vec<_>>(),
        })
    }
}

fn name(id: &Scoped) -> Option<Name> {
    let registry = match String::from_utf8(id.registry().to_vec()) {
        Ok(s) => s,
        Err(_) => return None,
    };
    let code = match String::from_utf8(id.code().to_vec()) {
        Ok(s) => s,
        Err(_) => return None,
    };
    Some(Name { registry, code })
}

fn nanoseconds(ticks: &Int) -> Option<String> {
    match ticks {
        Int::Zero => Some("0".to_owned()),
        Int::Of { sign, mag } => match mag.as_mag() {
            Mag::Small { value } => Some(match sign {
                Sign::Pos => value.to_string(),
                Sign::Neg => format!("-{value}"),
            }),
            Mag::Wide { .. } => None,
        },
    }
}

fn instant(at: &UtcInstant) -> Option<String> {
    nanoseconds(at.ticks_ns())
}

fn dimension(d: &exact::unit::Dimension) -> Option<Dimension> {
    Some(match d {
        exact::unit::Dimension::Asset { asset } => Dimension::Asset { asset: name(asset.id())? },
        exact::unit::Dimension::Nanoseconds => Dimension::Nanoseconds,
        exact::unit::Dimension::Ratio => Dimension::Ratio,
        exact::unit::Dimension::Probability => Dimension::Probability,
        exact::unit::Dimension::Count => Dimension::Count,
    })
}

fn unit(u: &UnitSpec) -> Option<Unit> {
    Some(Unit {
        numerator: dimension(u.numerator())?,
        denominator: match u.denominator() {
            Denominator::One => None,
            Denominator::Of { dimension: d } => Some(dimension(d)?),
        },
        scale: tokens::ratio(&u.scale().to_q()),
    })
}

struct Read {
    texts: Vec<TextParam>,
    fields: Vec<DeclaredField>,
    parents: Vec<Name>,
}

/// Read the parameters of one declaration; none when a name is not UTF-8.
fn read_params(params: &[Param], summary: &mut Summary) -> Option<Read> {
    let mut read = Read { texts: Vec::new(), fields: Vec::new(), parents: Vec::new() };
    for p in params {
        let pname = name(p.quantity.id())?;
        let value = match &p.value {
            ParamValue::Inline { source, text } => {
                match String::from_utf8(text.bytes().to_vec()) {
                    Ok(text) => read.texts.push(TextParam { parameter: pname, source: name(source.id())?, text }),
                    Err(_) => *summary.uncompared.entry("text that is not UTF-8").or_default() += 1,
                }
                continue;
            }
            ParamValue::Agreement { agreement } => {
                let parent = name(agreement.id())?;
                read.parents.push(parent.clone());
                Value::Word { text: parent.code }
            }
            ParamValue::Scalar { value } => Value::Number { exact: tokens::ratio(value) },
            ParamValue::Quantity { quantity } => Value::Word { text: name(quantity.id())?.code },
            ParamValue::Asset { asset } => Value::Word { text: name(asset.id())?.code },
            ParamValue::Flag { value } => Value::Word { text: value.to_string() },
            ParamValue::Instant { value } => match instant(value) {
                Some(utc_ns) => Value::Instant { utc_ns },
                None => {
                    *summary.uncompared.entry("instant past 128 bits").or_default() += 1;
                    continue;
                }
            },
            ParamValue::Legs { .. } => {
                *summary.uncompared.entry("legs parameter").or_default() += 1;
                continue;
            }
            ParamValue::Source { .. } => {
                *summary.uncompared.entry("source parameter").or_default() += 1;
                continue;
            }
        };
        read.fields.push(DeclaredField { name: pname, value });
    }
    read.parents.sort();
    read.parents.dedup();
    Some(read)
}

/// One harvested item, with the inline body bytes a served source carried.
pub struct Harvested {
    pub item: Item,
    pub body: Option<Vec<u8>>,
}

/// A SHA-256 fed exact bytes, each part prefixed by its length.
struct Feed(Sha256);

impl Feed {
    fn new(tag: &str) -> Self {
        let mut feed = Feed(Sha256::new());
        feed.bytes(tag.as_bytes());
        feed
    }

    fn bytes(&mut self, b: &[u8]) {
        self.0.update(b.len().to_le_bytes());
        self.0.update(b);
    }

    fn text(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }

    fn scoped(&mut self, s: &Scoped) {
        self.bytes(s.registry());
        self.bytes(s.code());
    }

    fn mag(&mut self, m: &Mag) {
        self.0.update(m.limb_len().to_le_bytes());
        for i in 0..m.limb_len() {
            self.0.update(m.limb_at(i).to_le_bytes());
        }
    }

    fn sign(&mut self, sign: Sign) {
        self.text(match sign {
            Sign::Pos => "+",
            Sign::Neg => "-",
        });
    }

    fn q(&mut self, q: &Q) {
        match q {
            Q::Zero => self.bytes(b"0"),
            Q::Of { sign, size } => {
                self.sign(*sign);
                self.mag(size.numer().as_mag());
                self.mag(size.denom().as_mag());
            }
        }
    }

    fn instant(&mut self, at: &UtcInstant) {
        match at.ticks_ns() {
            Int::Zero => self.bytes(b"0"),
            Int::Of { sign, mag } => {
                self.sign(*sign);
                self.mag(mag.as_mag());
            }
        }
        self.mag(at.precision().step_ns().as_mag());
    }

    fn some_instant(&mut self, at: Option<&UtcInstant>) {
        match at {
            Some(at) => {
                self.bytes(b"some");
                self.instant(at);
            }
            None => self.bytes(b"none"),
        }
    }

    fn some_text(&mut self, text: Option<&str>) {
        match text {
            Some(text) => {
                self.bytes(b"some");
                self.bytes(text.as_bytes());
            }
            None => self.bytes(b"none"),
        }
    }

    fn leg(&mut self, leg: &Leg) {
        self.scoped(leg.instrument.id());
        self.sign(leg.sign);
        self.mag(leg.ratio.numer().as_mag());
        self.mag(leg.ratio.denom().as_mag());
    }

    fn params(&mut self, params: &[Param]) {
        for p in params {
            self.scoped(p.quantity.id());
            match &p.value {
                ParamValue::Scalar { value } => {
                    self.bytes(b"scalar");
                    self.q(value);
                }
                ParamValue::Instant { value } => {
                    self.bytes(b"instant");
                    self.instant(value);
                }
                ParamValue::Asset { asset } => {
                    self.bytes(b"asset");
                    self.scoped(asset.id());
                }
                ParamValue::Quantity { quantity } => {
                    self.bytes(b"quantity");
                    self.scoped(quantity.id());
                }
                ParamValue::Flag { value } => {
                    self.bytes(b"flag");
                    self.text(if *value { "1" } else { "0" });
                }
                ParamValue::Legs { items } => {
                    self.bytes(b"legs");
                    for leg in items {
                        self.leg(leg);
                    }
                }
                ParamValue::Agreement { agreement } => {
                    self.bytes(b"agreement");
                    self.scoped(agreement.id());
                }
                ParamValue::Source { source } => {
                    self.bytes(b"source");
                    self.scoped(source.id());
                }
                ParamValue::Inline { source, text } => {
                    self.bytes(b"inline");
                    self.scoped(source.id());
                    self.bytes(text.bytes());
                }
            }
        }
    }

    fn dimension(&mut self, d: &exact::unit::Dimension) {
        match d {
            exact::unit::Dimension::Asset { asset } => {
                self.text("asset");
                self.scoped(asset.id());
            }
            exact::unit::Dimension::Nanoseconds => self.text("nanoseconds"),
            exact::unit::Dimension::Ratio => self.text("ratio"),
            exact::unit::Dimension::Probability => self.text("probability"),
            exact::unit::Dimension::Count => self.text("count"),
        }
    }

    fn unit(&mut self, unit: &UnitSpec) {
        self.dimension(unit.numerator());
        match unit.denominator() {
            Denominator::One => self.text("per one"),
            Denominator::Of { dimension: d } => self.dimension(d),
        }
        self.mag(unit.scale().numer().as_mag());
        self.mag(unit.scale().denom().as_mag());
    }

    fn done(self) -> [u8; 32] {
        self.0.finalize().into()
    }
}

/// A public event's kind, the identity of its subject, and the digest of its exact content, for
/// repeats: an event repeating its subject's last content is no new item. None for the events
/// the corpus does not read.
fn event_key(event: &Event) -> Option<(&'static str, [u8; 32], [u8; 32])> {
    if let Event::ListingDeclared { listing, constituting_source, params, legs } = event {
        let mut subject = Feed::new("declared");
        subject.scoped(listing.id());
        let mut content = Feed::new("listing");
        content.scoped(constituting_source.id());
        content.params(params);
        for leg in legs {
            content.leg(leg);
        }
        Some(("declared", subject.done(), content.done()))
    } else if let Event::AgreementTerms { agreement, params } = event {
        let mut subject = Feed::new("declared");
        subject.scoped(agreement.id());
        let mut content = Feed::new("terms");
        content.params(params);
        Some(("declared", subject.done(), content.done()))
    } else if let Event::Determination { listing, value, unit, basis, label, preliminary, stated_underlying } = event {
        let mut subject = Feed::new("determined");
        subject.scoped(listing.id());
        let mut content = Feed::new("determination");
        content.q(value);
        content.unit(unit);
        content.text(match basis {
            Some(FixBasis::Nominal) => "nominal",
            Some(FixBasis::Fallback) => "fallback",
            Some(FixBasis::Review) => "review",
            None => "unstated",
        });
        content.text(label);
        content.text(if *preliminary { "preliminary" } else { "final" });
        match stated_underlying {
            Some(stated) => {
                content.bytes(b"stated");
                content.bytes(stated.text.as_bytes());
                match &stated.value {
                    Some(v) => content.q(v),
                    None => content.bytes(b"no value"),
                }
            }
            None => content.bytes(b"not stated"),
        }
        Some(("determined", subject.done(), content.done()))
    } else if let Event::SettlementFinalized { listing } = event {
        let mut subject = Feed::new("finalized");
        subject.scoped(listing.id());
        Some(("finalized", subject.done(), Feed::new("finalized").done()))
    } else if let Event::SourceServed {
        source,
        digest: version,
        version_tag,
        published_at,
        effective_at,
        supersedes,
        body_stored,
        ..
    } = event
    {
        let mut subject = Feed::new("served");
        subject.scoped(source.id());
        subject.bytes(version.bytes());
        let mut content = Feed::new("version");
        content.some_text(version_tag.as_deref());
        content.some_instant(published_at.as_ref());
        content.some_instant(effective_at.as_ref());
        match supersedes {
            Some(prior) => {
                content.bytes(b"supersedes");
                content.bytes(prior.bytes());
            }
            None => content.bytes(b"supersedes none"),
        }
        content.text(if *body_stored { "stored" } else { "not stored" });
        Some(("served", subject.done(), content.done()))
    } else if let Event::StreamTick { party, quantity, stream_label, value, unit, valid_at } = event {
        let mut subject = Feed::new("measured");
        subject.scoped(party.id());
        subject.scoped(quantity.id());
        subject.bytes(stream_label.as_bytes());
        subject.bytes(b"tick");
        subject.some_instant(valid_at.as_ref());
        let mut content = Feed::new("value");
        content.q(value);
        content.unit(unit);
        Some(("measured", subject.done(), content.done()))
    } else if let Event::OfficialRelease { party, quantity, period, value, unit, revision_seq, published_at, valid_at } =
        event
    {
        let mut subject = Feed::new("measured");
        subject.scoped(party.id());
        subject.scoped(quantity.id());
        subject.bytes(period.as_bytes());
        subject.bytes(&revision_seq.to_le_bytes());
        subject.some_instant(valid_at.as_ref());
        let mut content = Feed::new("value");
        content.q(value);
        content.unit(unit);
        content.some_instant(published_at.as_ref());
        Some(("measured", subject.done(), content.done()))
    } else {
        None
    }
}

/// One harvested item with the digests that decide repeats: its subject's identity and its exact
/// content. A merge of runs uses them to decide repeats across runs exactly as one pass would.
pub struct Keyed {
    pub subject: [u8; 32],
    pub content: [u8; 32],
    pub harvested: Harvested,
}

/// The records of one stretch of a tape: from the start, or from one run's `Began` record, up to
/// the next run's.
pub struct Stretch {
    pub began: Option<u64>,
    pub until: Option<u64>,
}

/// The seq of every run's `Began` record, in order, read without folding.
pub fn runs(tape_dir: &Path) -> Result<Vec<u64>, String> {
    let mut reader =
        TapeReader::open_with_rolling_limit(tape_dir, 0).map_err(|e| format!("open tape: {e}"))?;
    let mut out = Vec::new();
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if matches!(env.record, TapeRecord::Began { .. }) {
            out.push(env.seq.0);
        }
    }
    Ok(out)
}

/// Fold one stretch of the tape's permanent ledger and hand every public item new within the
/// stretch to `each`, keyed.
pub fn harvest_stretch(
    tape_dir: &Path,
    tape_id: &str,
    stretch: &Stretch,
    mut each: impl FnMut(Keyed) -> Result<(), String>,
) -> Result<Summary, String> {
    let mut reader = match stretch.began {
        Some(began) => TapeReader::open_at_run(tape_dir, tape::record::Seq(began)),
        None => TapeReader::open_with_rolling_limit(tape_dir, 0),
    }
    .map_err(|e| format!("open tape: {e}"))?;
    let mut fold = intake::Fold::with_blob_store(reader.blob_store());
    let mut summary = Summary::default();
    let mut last: HashMap<[u8; 32], [u8; 32]> = HashMap::new();
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if stretch.until.is_some_and(|until| env.seq.0 >= until) {
            break;
        }
        summary.records += 1;
        let received = Receipt { tape: tape_id.to_owned(), seq: env.seq.0, wall_ns: env.stamp.wall_ns };
        let framed = if let TapeRecord::Frame { origin, channel, account, .. } = &env.record {
            Some((Frame { origin: origin.clone(), channel: channel.clone() }, account.is_empty()))
        } else {
            None
        };
        let outcome = fold.take_projected(&env, |_| false);
        summary.through = Some(received.clone());
        let Some((frame, public)) = framed else { continue };
        summary.frames += 1;
        if outcome.decode_error.is_some() {
            *summary.decode_errors.entry((frame.origin.clone(), frame.channel.clone())).or_default() += 1;
        }
        if !public {
            summary.private_frames += 1;
            continue;
        }
        for event in &outcome.events {
            let Some((kind, subject, content)) = event_key(event) else { continue };
            if last.get(&subject) == Some(&content) {
                *summary.repeats.entry(kind).or_default() += 1;
                continue;
            }
            let Some(harvested) = read_event(event, &received, &frame, &mut summary) else { continue };
            last.insert(subject, content);
            *summary.items.entry(kind).or_default() += 1;
            each(Keyed { subject, content, harvested })?;
        }
    }
    Ok(summary)
}

/// Fold the whole tape in one pass and hand every new public item to `each`.
pub fn harvest(
    tape_dir: &Path,
    tape_id: &str,
    mut each: impl FnMut(Harvested) -> Result<(), String>,
) -> Result<Summary, String> {
    harvest_stretch(tape_dir, tape_id, &Stretch { began: None, until: None }, |keyed| each(keyed.harvested))
}

impl Summary {
    /// Add another stretch's accounting to this one.
    pub fn absorb(&mut self, other: Summary) {
        self.records += other.records;
        if other.through.as_ref().map(|r| r.seq) > self.through.as_ref().map(|r| r.seq) {
            self.through = other.through;
        }
        self.frames += other.frames;
        self.private_frames += other.private_frames;
        for (k, v) in other.items {
            *self.items.entry(k).or_default() += v;
        }
        for (k, v) in other.repeats {
            *self.repeats.entry(k).or_default() += v;
        }
        for (k, v) in other.decode_errors {
            *self.decode_errors.entry(k).or_default() += v;
        }
        self.unnamed += other.unnamed;
        for (k, v) in other.uncompared {
            *self.uncompared.entry(k).or_default() += v;
        }
    }
}

/// The item a public event is, if it is one the corpus reads.
fn read_event(event: &Event, received: &Receipt, frame: &Frame, summary: &mut Summary) -> Option<Harvested> {
    let item = if let Event::ListingDeclared { listing, constituting_source, params, legs } = event {
        let (Some(subject), Some(constituting), Some(read)) =
            (name(listing.id()), name(constituting_source.id()), read_params(params, summary))
        else {
            summary.unnamed += 1;
            return None;
        };
        let mut records = Vec::with_capacity(legs.len());
        for leg in legs {
            let Some(instrument) = name(leg.instrument.id()) else {
                summary.unnamed += 1;
                return None;
            };
            records.push(LegRecord {
                instrument,
                sign: match leg.sign {
                    Sign::Pos => "+".to_owned(),
                    Sign::Neg => "-".to_owned(),
                },
                ratio: tokens::ratio(&leg.ratio.to_q()),
            });
        }
        Item::Declared(Declared {
            subject,
            constituting_source: Some(constituting),
            received: received.clone(),
            frame: frame.clone(),
            texts: read.texts,
            fields: read.fields,
            parents: read.parents,
            legs: records,
        })
    } else if let Event::AgreementTerms { agreement, params } = event {
        let (Some(subject), Some(read)) = (name(agreement.id()), read_params(params, summary)) else {
            summary.unnamed += 1;
            return None;
        };
        Item::Declared(Declared {
            subject,
            constituting_source: None,
            received: received.clone(),
            frame: frame.clone(),
            texts: read.texts,
            fields: read.fields,
            parents: read.parents,
            legs: Vec::new(),
        })
    } else if let Event::Determination { listing, value, unit: u, basis, label, preliminary, stated_underlying } = event {
        let (Some(listing), Some(unit)) = (name(listing.id()), unit(u)) else {
            summary.unnamed += 1;
            return None;
        };
        Item::Determined(Determined {
            listing,
            label: label.clone(),
            payout: tokens::ratio(value),
            unit,
            basis: basis.map(|b| {
                match b {
                    FixBasis::Nominal => "nominal",
                    FixBasis::Fallback => "fallback",
                    FixBasis::Review => "review",
                }
                .to_owned()
            }),
            preliminary: *preliminary,
            stated_underlying: stated_underlying.as_ref().map(|s| Stated {
                text: s.text.clone(),
                exact: s.value.as_ref().map(tokens::ratio),
            }),
            received: received.clone(),
            frame: frame.clone(),
        })
    } else if let Event::SettlementFinalized { listing } = event {
        let Some(listing) = name(listing.id()) else {
            summary.unnamed += 1;
            return None;
        };
        Item::Finalized(Finalized { listing, received: received.clone(), frame: frame.clone() })
    } else if let Event::SourceServed {
        source,
        digest: version,
        version_tag,
        published_at,
        effective_at,
        supersedes,
        content_type,
        body,
        body_len,
        body_stored,
    } = event
    {
        let Some(source) = name(source.id()) else {
            summary.unnamed += 1;
            return None;
        };
        let inline_body = body.as_ref().map(|b| hex(&Sha256::digest(b)));
        return Some(Harvested {
            item: Item::Served(Served {
                source,
                digest: hex(version.bytes()),
                version_tag: version_tag.clone(),
                published_at: published_at.as_ref().and_then(instant),
                effective_at: effective_at.as_ref().and_then(instant),
                supersedes: supersedes.as_ref().map(|s| hex(s.bytes())),
                content_type: content_type.clone(),
                body_len: *body_len,
                body_stored: *body_stored,
                inline_body,
                received: received.clone(),
                frame: frame.clone(),
            }),
            body: body.clone(),
        });
    } else if let Event::StreamTick { party, quantity, stream_label, value, unit: u, valid_at } = event {
        let (Some(party), Some(quantity), Some(unit)) = (name(party.id()), name(quantity.id()), unit(u)) else {
            summary.unnamed += 1;
            return None;
        };
        Item::Measured(Measured {
            party,
            quantity,
            series: stream_label.clone(),
            value: tokens::ratio(value),
            unit,
            revision: None,
            published_at: None,
            valid_at: valid_at.as_ref().and_then(instant),
            received: received.clone(),
            frame: frame.clone(),
        })
    } else if let Event::OfficialRelease { party, quantity, period, value, unit: u, revision_seq, published_at, valid_at } =
        event
    {
        let (Some(party), Some(quantity), Some(unit)) = (name(party.id()), name(quantity.id()), unit(u)) else {
            summary.unnamed += 1;
            return None;
        };
        Item::Measured(Measured {
            party,
            quantity,
            series: period.clone(),
            value: tokens::ratio(value),
            unit,
            revision: Some(*revision_seq),
            published_at: published_at.as_ref().and_then(instant),
            valid_at: valid_at.as_ref().and_then(instant),
            received: received.clone(),
            frame: frame.clone(),
        })
    } else {
        return None;
    };
    Some(Harvested { item, body: None })
}
