//! Public evidence read from a tape through the one door (`intake::Fold`), each item with the
//! receipt it became known at.
//!
//! Only public frames are read: a frame its venue sends alike to everyone who asks, as the run's
//! own source declarations state it (`Codecs::broadcast`, asked through the fold's bindings for
//! the run). A frame we sent is never public. No other frame's events enter the corpus, whatever
//! the events are, so a settlement an account's portfolio reports is never a public determination,
//! and a public catalog page fetched on an authenticated session is read like any other. The fold is projected to nothing: every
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
//! An item repeating its subject's last content (a page polled again) is one item; `keys` decides
//! it, the same way wherever items are read.
//!
//! A receipt carries the tape's cut clock (`Receipt::cut_ns`): the greatest stamp on the tape
//! through the receipt's `seq`, so it never decreases along the tape.

use std::collections::{BTreeMap, HashMap};
use std::path::Path;

use exact::instant::UtcInstant;
use exact::name::Scoped;
use exact::num::{Int, Mag, PosMag, Q, Sign};
use exact::schema::{FixBasis, Param, ParamValue};
use exact::unit::{Denominator, UnitSpec};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tape::record::{Direction, Record as TapeRecord};
use tape::store::TapeReader;
use view::Event;

use crate::record::{DeclaredField, Dimension, Frame, Name, Receipt, Stated, Unit, Value};
use crate::{digest, hex, Sha};

/// A natural number in decimal.
pub fn decimal(m: &Mag) -> String {
    let wide = match m {
        Mag::Small { value } => return value.to_string(),
        Mag::Wide { .. } => m,
    };
    // classified(wire_fact): ten to the nineteenth, the greatest power of ten in 64 bits
    let base = PosMag::from_u64(10_000_000_000_000_000_000).expect("ten to the nineteenth is not zero");
    let mut chunks: Vec<u64> = Vec::new();
    let mut rest = wide.clone();
    while !rest.is_zero() {
        let step = rest.div_rem(&base);
        chunks.push(match step.rem {
            Mag::Small { value } => value,
            Mag::Wide { .. } => unreachable!("a remainder below ten to the nineteenth is one word"),
        });
        rest = step.quot;
    }
    let mut out = String::new();
    for (i, chunk) in chunks.iter().rev().enumerate() {
        if i == 0 {
            out.push_str(&chunk.to_string());
        } else {
            // classified(wire_fact): a chunk below ten to the nineteenth is nineteen decimal digits
            out.push_str(&format!("{chunk:019}"));
        }
    }
    out
}

/// An exact rational as `n` or `n/d`, in lowest terms.
pub fn ratio(q: &Q) -> String {
    match q {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let numer = decimal(size.numer().as_mag());
            if size.denom().is_one() {
                format!("{prefix}{numer}")
            } else {
                format!("{prefix}{numer}/{}", decimal(size.denom().as_mag()))
            }
        }
    }
}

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

/// The kinds of item, as each is tagged in a spool.
pub const ITEM_KINDS: &[&str] = &["declared", "determined", "finalized", "served", "measured"];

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

    /// The receipt the item became known at.
    pub fn received(&self) -> &Receipt {
        match self {
            Item::Declared(d) => &d.received,
            Item::Determined(e) => &e.received,
            Item::Finalized(f) => &f.received,
            Item::Served(s) => &s.received,
            Item::Measured(m) => &m.received,
        }
    }

    pub fn received_mut(&mut self) -> &mut Receipt {
        match self {
            Item::Declared(d) => &mut d.received,
            Item::Determined(e) => &mut e.received,
            Item::Finalized(f) => &mut f.received,
            Item::Served(s) => &mut s.received,
            Item::Measured(m) => &mut m.received,
        }
    }
}

/// What a harvest read, and what it left aside. The counts of names and parameters left aside are
/// per public event decoded, repeats included.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Summary {
    pub records: u64,
    /// The first record read and the last.
    pub from: Option<Receipt>,
    pub through: Option<Receipt>,
    /// The greatest stamp read: the cut clock at `through`.
    pub clock: u64,
    pub frames: u64,
    /// Frames the run's declarations do not state public, and frames we sent: read by the fold
    /// and by nothing here.
    pub private_frames: u64,
    pub items: BTreeMap<&'static str, u64>,
    pub repeats: BTreeMap<&'static str, u64>,
    /// Frames the fold could not decode, by origin and channel.
    pub decode_errors: BTreeMap<(String, String), u64>,
    /// Frames the run's declarations do not bind (a run whose recorder binds no reader binds none),
    /// by origin and channel, with what the declarations answered the first of them: neither
    /// public nor private is stated, so none is read.
    pub undeclared: BTreeMap<(String, String), (u64, String)>,
    /// Items whose names are not UTF-8.
    pub unnamed: u64,
    /// Parameters and values left aside, by kind.
    pub uncompared: BTreeMap<&'static str, u64>,
}

impl Summary {
    pub fn report(&self) -> serde_json::Value {
        serde_json::json!({
            "tape_records": self.records,
            "from": self.from,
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
            "undeclared": self.undeclared.iter()
                .map(|((origin, channel), (frames, why))| serde_json::json!({"origin": origin, "channel": channel, "frames": frames, "answer": why}))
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
        scale: ratio(&u.scale().to_q()),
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
            ParamValue::Scalar { value } => Value::Number { exact: ratio(value) },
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

/// An item's subject and the digest of its content: what decides that an item repeats its
/// subject's last content, wherever it was read (a run, a merge of runs, a merge of spools). The
/// receipt and the frame are not content.
pub fn keys(item: &Item) -> Result<(Sha, Sha), String> {
    let subject = match item {
        Item::Declared(d) => {
            digest(&["declared", &d.subject.registry, &d.subject.code, &d.frame.origin, &d.frame.grammar])
        }
        Item::Determined(e) => digest(&["determined", &e.listing.registry, &e.listing.code]),
        Item::Finalized(f) => digest(&["finalized", &f.listing.registry, &f.listing.code]),
        Item::Served(s) => digest(&["served", &s.source.registry, &s.source.code, &s.digest]),
        Item::Measured(m) => {
            let revision = match m.revision {
                Some(r) => r.to_string(),
                None => "tick".to_owned(),
            };
            let valid_at = match &m.valid_at {
                Some(at) => at.as_str(),
                None => "unstated",
            };
            digest(&[
                "measured",
                &m.party.registry,
                &m.party.code,
                &m.quantity.registry,
                &m.quantity.code,
                &m.series,
                &revision,
                valid_at,
            ])
        }
    };
    let mut value = serde_json::to_value(item).map_err(|e| e.to_string())?;
    let table = value.as_object_mut().ok_or("an item serializes as a table")?;
    if table.remove("received").is_none() || table.remove("frame").is_none() {
        return Err(format!("a {} item without its receipt or its frame", item.kind()));
    }
    let bytes = serde_json::to_vec(&value).map_err(|e| e.to_string())?;
    Ok((subject, Sha256::digest(&bytes).into()))
}

/// One harvested item with the digests that decide repeats: its subject's identity and its exact
/// content. A merge of runs uses them to decide repeats across runs exactly as one pass would.
pub struct Keyed {
    pub subject: Sha,
    pub content: Sha,
    pub harvested: Harvested,
}

/// The records of one stretch of a tape: from the start, or from one run's `Began` record, up to
/// the next run's.
pub struct Stretch {
    pub began: Option<u64>,
    pub until: Option<u64>,
}

/// How many rolling records a copy of a tape is read for: none where the copy holds its permanent
/// ledger alone (the rolling market records it leaves out are gaps the reader expects), and every
/// one where it holds rolling segments, as a tape written before the permanent ledger existed holds
/// all its records there.
pub fn rolling(tape_dir: &Path) -> Result<Option<u64>, String> {
    let segments = tape::store::list_segments(tape_dir).map_err(|e| format!("{}: {e}", tape_dir.display()))?;
    if segments.is_empty() {
        Ok(Some(0))
    } else {
        Ok(None)
    }
}

/// Open a copy of a tape, at a run's `Began` record or at its start, for the rolling records the
/// copy holds (`rolling`).
fn open(tape_dir: &Path, began: Option<u64>) -> Result<TapeReader, String> {
    let opened = match (began, rolling(tape_dir)?) {
        (Some(b), Some(limit)) => TapeReader::open_at_run_with_rolling_limit(tape_dir, tape::record::Seq(b), limit),
        (Some(b), None) => TapeReader::open_at_run(tape_dir, tape::record::Seq(b)),
        (None, Some(limit)) => TapeReader::open_with_rolling_limit(tape_dir, limit),
        (None, None) => TapeReader::open(tape_dir),
    };
    opened.map_err(|e| format!("open tape: {e}"))
}

/// What the run's declarations state of a frame.
enum Visibility {
    /// Public, read by the reader the named channel grammar binds.
    Public(String),
    /// Private, or a frame we sent.
    Private,
    /// Bound by no declaration of the run, with what the declarations answered.
    Undeclared(String),
}

/// The seq of every run's `Began` record, in order, read without folding.
pub fn runs(tape_dir: &Path) -> Result<Vec<u64>, String> {
    let mut reader = open(tape_dir, None)?;
    let mut out = Vec::new();
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if matches!(env.record, TapeRecord::Began { .. }) {
            out.push(env.seq.0);
        }
    }
    Ok(out)
}

/// One fold over a tape: what it has read, the receipt clock, and each subject's last content.
struct Harvester {
    tape_id: String,
    fold: intake::Fold,
    summary: Summary,
    last: HashMap<Sha, Sha>,
    clock: u64,
}

impl Harvester {
    fn open(reader: &TapeReader, tape_id: &str) -> Harvester {
        Harvester {
            tape_id: tape_id.to_owned(),
            fold: intake::Fold::with_blob_store(reader.blob_store()),
            summary: Summary::default(),
            last: HashMap::new(),
            clock: 0,
        }
    }

    /// Fold one record and hand every public item it makes, new to its subject, to `each`.
    fn read(&mut self, env: &tape::record::Envelope, each: &mut impl FnMut(Keyed) -> Result<(), String>) -> Result<(), String> {
        let summary = &mut self.summary;
        summary.records += 1;
        self.clock = self.clock.max(env.stamp.wall_ns);
        let received = Receipt { cut_ns: self.clock, tape: self.tape_id.clone(), seq: env.seq.0, wall_ns: env.stamp.wall_ns };
        summary.clock = self.clock;
        if summary.from.is_none() {
            summary.from = Some(received.clone());
        }
        let framed = if let TapeRecord::Frame { origin, channel, direction, kind, payload, .. } = &env.record {
            let codecs = self.fold.codecs();
            let visibility = if *direction == Direction::In {
                match codecs.binding(origin, channel) {
                    Err(e) => Visibility::Undeclared(e.to_string()),
                    Ok((grammar, _)) => match codecs.broadcast(origin, channel, *kind, payload) {
                        Ok(true) => Visibility::Public(grammar.to_owned()),
                        Ok(false) => Visibility::Private,
                        Err(e) => Visibility::Undeclared(e.to_string()),
                    },
                }
            } else {
                Visibility::Private
            };
            Some((origin.clone(), channel.clone(), visibility))
        } else {
            None
        };
        let outcome = self.fold.take_projected(env, |_| false);
        summary.through = Some(received.clone());
        let Some((origin, channel, visibility)) = framed else { return Ok(()) };
        summary.frames += 1;
        if outcome.decode_error.is_some() {
            *summary.decode_errors.entry((origin.clone(), channel.clone())).or_default() += 1;
        }
        let grammar = match visibility {
            Visibility::Public(grammar) => grammar,
            Visibility::Private => {
                summary.private_frames += 1;
                return Ok(());
            }
            Visibility::Undeclared(why) => {
                summary.undeclared.entry((origin, channel)).or_insert((0, why)).0 += 1;
                return Ok(());
            }
        };
        let frame = Frame { origin, channel, grammar };
        for event in &outcome.events {
            let Some(harvested) = read_event(event, &received, &frame, summary) else { continue };
            let (subject, content) = keys(&harvested.item)?;
            let kind = harvested.item.kind();
            if self.last.get(&subject) == Some(&content) {
                *summary.repeats.entry(kind).or_default() += 1;
                continue;
            }
            self.last.insert(subject, content);
            *summary.items.entry(kind).or_default() += 1;
            each(Keyed { subject, content, harvested })?;
        }
        Ok(())
    }
}

/// Fold one stretch of the tape's permanent ledger, reading governing bodies from the
/// content-addressed store at `blob_dir`, and hand every public item new within the stretch to
/// `each`, keyed.
pub fn harvest_stretch(
    tape_dir: &Path,
    blob_dir: &Path,
    tape_id: &str,
    stretch: &Stretch,
    mut each: impl FnMut(Keyed) -> Result<(), String>,
) -> Result<Summary, String> {
    let mut reader = open(tape_dir, stretch.began)?;
    reader.set_blob_dir(blob_dir.to_path_buf());
    let mut harvester = Harvester::open(&reader, tape_id);
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if stretch.until.is_some_and(|until| env.seq.0 >= until) {
            break;
        }
        harvester.read(&env, &mut each)?;
    }
    Ok(harvester.summary)
}

/// Fold a tape as it is written: every record once, from its first, handing each new public item
/// to `each`; each time the reader has read every record written so far, `caught_up` is told
/// what was read, and says whether to read on (it may wait for more first).
pub fn harvest_follow(
    tape_dir: &Path,
    blob_dir: &Path,
    tape_id: &str,
    mut each: impl FnMut(Keyed) -> Result<(), String>,
    mut caught_up: impl FnMut(&Summary) -> Result<bool, String>,
) -> Result<Summary, String> {
    let mut reader = open(tape_dir, None)?;
    reader.set_blob_dir(blob_dir.to_path_buf());
    let mut harvester = Harvester::open(&reader, tape_id);
    loop {
        match reader.read_next().map_err(|e| format!("read tape: {e}"))? {
            Some(env) => harvester.read(&env, &mut each)?,
            None => {
                if !caught_up(&harvester.summary)? {
                    return Ok(harvester.summary);
                }
            }
        }
    }
}

/// Fold the whole tape in one pass and hand every new public item to `each`.
pub fn harvest(
    tape_dir: &Path,
    blob_dir: &Path,
    tape_id: &str,
    mut each: impl FnMut(Harvested) -> Result<(), String>,
) -> Result<Summary, String> {
    harvest_stretch(tape_dir, blob_dir, tape_id, &Stretch { began: None, until: None }, |keyed| each(keyed.harvested))
}

impl Summary {
    /// Add another stretch's accounting to this one.
    pub fn absorb(&mut self, other: Summary) {
        self.records += other.records;
        if self.from.is_none() {
            self.from = other.from;
        }
        if other.through.as_ref().map(|r| r.seq) > self.through.as_ref().map(|r| r.seq) {
            self.through = other.through;
        }
        self.clock = self.clock.max(other.clock);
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
        for (k, (frames, why)) in other.undeclared {
            self.undeclared.entry(k).or_insert((0, why)).0 += frames;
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
                ratio: ratio(&leg.ratio.to_q()),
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
            payout: ratio(value),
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
                exact: s.value.as_ref().map(ratio),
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
            value: ratio(value),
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
            value: ratio(value),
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
