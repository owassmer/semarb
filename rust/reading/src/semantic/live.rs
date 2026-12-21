//! System One on the tape: the fold the decider calls once per receipt (`ACCEPTANCE.md` D2–D4).
//! It reads every listing from what its venue declares and the governing texts its declaration
//! carries, compiles each construction's payout program from the determinations the tape
//! records, and states all of it in the [`CredalEGraph`] as clause deltas. The graph at a cut is
//! a function of the tape up to that cut, so replay rebuilds it exactly.
//!
//! - A listing's **family** is its issuer (the source constituting it) and the categorical terms
//!   it declares (each parameter whose value is a named quantity or a flag, by name and value).
//!   A number becomes a coordinate when distinct declared values move with the same written
//!   place. Each listing takes only the coordinates it writes. An outcome name that varies
//!   independently at fixed numbers supplies a word coordinate alongside them.
//!   The family and those coordinate names identify the listing's construction.
//! - A construction's **programs** are the version space its determinations leave
//!   ([`VersionSpace`]). Each determination is a trial: its history is the value the venue states
//!   the determination rests on, each declared number the construction's texts write, and their
//!   differences; its award is what one contract paid. A construction no determination has
//!   reached has no program, and a listing of it is counted as such, never read as another's.
//!   Every listing of one construction pays by the same one of its programs.
//! - A listing's **governing text** is its declared texts in parameter order, as one layer named
//!   by its digest; its **observation** is that layer. Listings of one construction declared under
//!   the same agreements are siblings in form: each of their declared texts is a member of that
//!   text's family ([`crate::semantic::family`]), aligned to its siblings', with every value the
//!   listing declares as its fields. A slot of a text restates a strike where the declared fields
//!   its fills move with are some, all of them numbers a program of the construction reads, and
//!   every sibling writes digits there, however it writes them ("$38,600 or above" of a strike of
//!   38599.99); every other slot names what its listings observe. Siblings whose texts write the
//!   same bytes at every slot that names their observation read one observation by their texts:
//!   certified. Listings under one agreement of a kind under which, for their issuer, every pair
//!   both determined stated one value, read one observation by that history: credal, with its
//!   counts. One pair stating two values refutes the kind, and its unifications are withdrawn.
//! - A listing is **read** at tick zero, before anything about it settles: as the program its
//!   declared terms compile where they compile one (certified); otherwise as its construction's
//!   programs where its construction's determinations have left any; otherwise as every program
//!   its issuer already pays by that reads only what its texts write. Where two or more programs
//!   remain, the reader ([`Weigh`]) weighs them from the listing's governing text: its declared
//!   texts and every page of each governing document it names that the view holds. A tick-zero
//!   reading among its issuer's programs is credal, counted on the listings of that issuer it
//!   was made for that have since settled: a settlement none of its programs pays is a
//!   disagreement.
//! - Every settlement teaches ([`Lesson`]): a determination that narrows or revises its
//!   construction's programs is a choice among them over the listing's texts, and every
//!   determination is a choice among the programs its issuer pays by, read over the listing's
//!   texts, those paying what was paid against those that would have paid otherwise.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ops::Range;
use std::sync::Arc;

use exact::amount::ScalarExpr as E;
use exact::num::{Cmp, Int, Mag, PosMag, PosQ, Q, Sign};
use exact::schema::ParamValue;
use exact::unit::{Denominator, Dimension};
use sha2::{Digest, Sha256};
use super::depends::Depends;
use view::{Event, Listing, PayoutFix, SourceResolution, View};

use crate::align::tokens;
use crate::corpus::Document;
use crate::formula::synthesis::{Narrowing, Source, Trial, VersionSpace};
use crate::formula::{
    Awards, Bindings, Clock, Flow, FlowKey, Graph, Program, Programs, Requirement, ValueExpr,
};
use crate::archive::Prior;
use crate::outcome::{Compiler, CurrentListing, Settlement};
use crate::quantity::quantity;
use crate::safetensors::hex;
use crate::semantic::claim_table::{ClaimId, ClaimTable, StringInterner};
use crate::semantic::cross_venue::{
    CrossVenueIndex, CrossVenueLink, CrossVenueLinkKind, CrossVenueStats, OracleBasisTracker,
    PublisherSeries,
};
use crate::semantic::determination::{port_name, ports, program_edges, Port, READING_TASK, TASK};
use crate::semantic::egraph::{
    exact_credal_weights, Allowed, ClaimKey, ClauseId, CoordSpan, CredalAlternative, CredalEGraph,
    HyperEdge, HyperEdgeKind, LoweredJointRelation, NormativeOutcome, Stratum, WallAuthority,
};
use crate::semantic::execution::{derive_supervision, CandidateInterpretation, ObservedHistory};
use crate::semantic::family::{Families, FamilyDelta, Member, TemplateChange, ALIGNMENT_CELLS};
use crate::semantic::graph::{ByteSpan, GraphChoice, TypedEdge};
use crate::semantic::native::{
    DocumentEvidence, DocumentProposals, DocumentSpan, Index, Proposals,
};
use crate::semantic::observed::{Observed, ObservedCensus};
use crate::source_text::{PassageText, SourceText};

/// An agreement a listing is declared under, by registry and code.
type Parent = (String, String);
/// Parent-evidence kind key: `(issuer pool, parent registry, parent ancestor+source scope)`.
/// Scoping by each parent's own proper ancestors and cited governing sources ensures that
/// disagreements in one multi-metric series or product family refute ONLY that scoped kind
/// instead of poisoning unrelated series across the entire exchange.
type ParentKind = (Arc<str>, String, String);
/// Specific scoped parent container `(issuer pool, parent, parent ancestor+source scope)` for
/// sibling settlement counts (`stated_under`) and canonical parent-unification anchors (`anchors`).
type ScopedParent = (Arc<str>, Parent, String);
// The same symbolic field can be inherited by thousands of otherwise
// different declarations. Scope fields own the shared strings. All uses
// still compare both strings, including on a hash collision.
type Symbol = Arc<(String, String)>;
type Terms = Arc<[Symbol]>;
type Postings = HashMap<Symbol, BTreeSet<usize>>;

fn symbol(fields: &Postings, pair: (String, String)) -> Symbol {
    match fields.get_key_value(&pair) {
        Some((field, _)) => Arc::clone(field),
        None => Arc::new(pair),
    }
}
type Scalars = Arc<Vec<(String, Q)>>;
type FieldIds = Arc<BTreeMap<usize, usize>>;

/// Inherited scalar parameters commonly recur in exactly the same order.
/// Keep one comparison witness. Even equal scalar names with distinct
/// values must retain their relative order, so check every occurrence.
struct ScalarRun {
    ordered: Vec<(String, Q)>,
    sorted: Scalars,
    ids: FieldIds,
}

impl ScalarRun {
    fn matches(&self, listing: &Listing) -> bool {
        let mut expected = self.ordered.iter();
        for param in &listing.params {
            let name = param.quantity.id().code();
            match &param.value {
                ParamValue::Scalar { value } => {
                    let Some((field, prior)) = expected.next() else { return false };
                    if name != field.as_bytes() || value != prior {
                        return false;
                    }
                }
                ParamValue::Source { .. } | ParamValue::Instant { .. }
                | ParamValue::Asset { .. } | ParamValue::Legs { .. } => {
                    if self.sorted.binary_search_by(|(key, _)| key.as_bytes().cmp(name)).is_ok() {
                        return false;
                    }
                }
                ParamValue::Flag { .. } | ParamValue::Quantity { .. }
                | ParamValue::Inline { .. } | ParamValue::Agreement { .. } => {}
            }
        }
        expected.next().is_none()
    }
}
/// Only the bucket selector is cached. Equality covers the complete pool
/// and every ordered term, even for two distinct families in one bucket.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FamilyKey(Arc<str>, Terms, u64);

impl Hash for FamilyKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
        self.2.hash(state);
    }
}

type Ancestors = Arc<[view::Key]>;

/// One name for a construction across its issuer, family and trial indices.
/// Compare the complete text even when different families supply the same name.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Label(Arc<String>);

impl std::borrow::Borrow<str> for Label {
    fn borrow(&self) -> &str {
        self.0.as_str()
    }
}

/// One declared text of the listings of one form: the digest of their construction and
/// agreements, the text's parameter, and which of a listing's texts of that parameter it is.
type TextFamily = ([u8; 32], String, usize);
/// Per text family of a listing, the spans of its fills at the slots that do not name the
/// observation (none where its text is held unaligned).
type Signature = BTreeMap<TextFamily, Option<Vec<Range<usize>>>>;

fn exclusions<'a>(signature: &'a Signature, key: &TextFamily) -> Option<&'a [Range<usize>]> {
    match signature.get(key) {
        Some(entry) => entry.as_deref(),
        None => Some(&[]),
    }
}

struct Verbatim {
    key: Arc<str>,
    signature: Signature,
    reused: bool,
}

#[derive(Default)]
struct PendingRestatement {
    touched: BTreeSet<ClauseId>,
    anchors: BTreeSet<ClauseId>,
    purge: BTreeSet<ClaimId>,
}

struct SignedText {
    signature: Signature,
    dirty: bool,
}

/// The spans of a listing's fills in one text family at the slots that do not name the
/// observation: what its verbatim key keeps out of that text. None where the text is held
/// unaligned, or the family states no slot that names it.
fn kept_spans(fills: Option<&[Range<usize>]>, observing: Option<&Vec<bool>>) -> Option<Vec<Range<usize>>> {
    match (fills, observing) {
        (Some(fills), Some(observing)) => Some(
            fills
                .iter()
                .zip(observing)
                .filter(|(_, names)| !**names)
                .map(|(fill, _)| fill.clone())
                .collect(),
        ),
        (None, Some(_) | None) | (Some(_), None) => None,
    }
}

/// The kinds of declared value, in the order a family holds them.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Number,
    Instant,
    Named,
    Leg,
}

/// A value a listing declares, as a family pairs it with a slot of one of its texts: compared
/// exactly, and ordered only so a family can hold it.
#[derive(Clone, PartialEq, Eq)]
enum Declared {
    Number(Q),
    /// An instant: its clock by registry and code, its nanoseconds, and its step.
    Instant {
        clock: (Vec<u8>, Vec<u8>),
        ticks_ns: Int,
        step_ns: PosMag,
    },
    /// Something declared by its name, as an asset or a document is: registry and code.
    Named(Vec<u8>, Vec<u8>),
    /// One leg of a combination: its instrument by registry and code, whether it is held long,
    /// and its ratio.
    Leg {
        instrument: (Vec<u8>, Vec<u8>),
        long: bool,
        ratio: PosQ,
    },
}

/// A name's registry and code, as bytes.
fn name_bytes(id: &exact::name::Scoped) -> (Vec<u8>, Vec<u8>) {
    (id.registry().to_vec(), id.code().to_vec())
}

fn ordered(c: Cmp) -> Ordering {
    match c {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

impl Declared {
    fn kind(&self) -> Kind {
        match self {
            Declared::Number(_) => Kind::Number,
            Declared::Instant { .. } => Kind::Instant,
            Declared::Named(..) => Kind::Named,
            Declared::Leg { .. } => Kind::Leg,
        }
    }
}

impl Ord for Declared {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Declared::Number(a), Declared::Number(b)) => ordered(a.compare(b)),
            (
                Declared::Instant {
                    clock: c1,
                    ticks_ns: t1,
                    step_ns: s1,
                },
                Declared::Instant {
                    clock: c2,
                    ticks_ns: t2,
                    step_ns: s2,
                },
            ) => c1
                .cmp(c2)
                .then_with(|| ordered(t1.compare(t2)))
                .then_with(|| ordered(s1.compare(s2))),
            (Declared::Named(r1, c1), Declared::Named(r2, c2)) => r1.cmp(r2).then_with(|| c1.cmp(c2)),
            (
                Declared::Leg {
                    instrument: i1,
                    long: l1,
                    ratio: q1,
                },
                Declared::Leg {
                    instrument: i2,
                    long: l2,
                    ratio: q2,
                },
            ) => i1
                .cmp(i2)
                .then_with(|| l1.cmp(l2))
                .then_with(|| ordered(q1.compare(q2))),
            (
                Declared::Number(_) | Declared::Instant { .. } | Declared::Named(..) | Declared::Leg { .. },
                Declared::Number(_) | Declared::Instant { .. } | Declared::Named(..) | Declared::Leg { .. },
            ) => self.kind().cmp(&other.kind()),
        }
    }
}

impl PartialOrd for Declared {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// What a listing's declaration says that the fold reads.
#[derive(Clone, PartialEq, Eq)]
struct Read {
    claim: ClaimId,
    pool: Arc<str>,
    /// The categorical terms it declares: (parameter, value), sorted.
    terms: Terms,
    terms_hash: u64,
    /// The agreements it is declared under, sorted.
    parents: Vec<Parent>,
    /// Per-parent ancestor+source scope parallel to `parents`, isolating unrelated series/product
    /// lines within one issuer pool without closed venue enumerations.
    parent_scopes: Vec<String>,
    // Receiving an agreement may discharge the last obligation without
    // changing any field used by the text reader.
    references_closed: bool,
    /// Its governing text: its declared texts in parameter order, as one layer.
    text: String,
    /// Its declared texts, each under its parameter's name, in parameter order.
    texts: Vec<(String, Arc<str>)>,
    /// The layer's name: the digest of its text, taken once.
    layer: String,
    /// Every number it declares, by parameter.
    scalars: Scalars,
    /// Every numeral its governing text writes, and where.
    numerals: Vec<(Q, Range<usize>)>,
    /// The governing documents it names, by registry and code.
    sources: Vec<(String, String)>,
    dependencies: Vec<(String, String)>,
    /// The legs it declares it is a combination of, in the venue's order: each leg's listing,
    /// and whether the combination takes its paying side.
    legs: Vec<(ClaimId, bool)>,
    /// Every value it declares that is no categorical term, agreement or text, by its parameter's
    /// name, each as the id the fold holds it under ([`intern`]): what a slot of one of its texts
    /// may write.
    fields: FieldIds,
    scalar_fields: Option<FieldIds>,
    /// What the declaration says some of its parameters are, by role: `outcome` names the
    /// parameter whose text is the name of the outcome the listing pays on. (A `grouping`,
    /// which a listing may state several of, sets the parameter it names beside the agreements
    /// the listing is declared under.)
    roles: BTreeMap<String, String>,
    /// Where each declared text's own words stand in the layer.
    text_spans: Vec<(String, Range<usize>)>,
}

/// The registry a role's value is named in: the declared parameter it says the role of.
const DECLARED_PARAMETER: &str = "declared parameter";

/// What a listing writes at one of its coordinates: a declared number, or the declared name of
/// the outcome it pays on.
#[derive(Clone, PartialEq, Eq)]
enum Coordinate {
    Number(Q),
    Word(Arc<str>),
}

/// A program can compare a name for equality or do arithmetic with a number.
/// Spans that coincide must continue to coincide in every use of the cached binding.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    Number(usize),
    Word(usize),
}

/// One exact ordered candidate sequence per issuer and slot-alias layout.
/// Pool changes discard the cache. Outstanding settlement predictions and
/// graph edges retain their own immutable snapshots. A reader that weighs
/// the claim can depend on its text and never consumes the uniform weights.
#[derive(Default)]
struct Candidates {
    programs: Arc<[Program]>,
    uniform: std::sync::OnceLock<Arc<[CredalAlternative]>>,
}

type Applicable = BTreeMap<Arc<str>, BTreeMap<Vec<Slot>, Arc<Candidates>>>;

/// A coordinate the governing text writes: the parameter, its value, and the span that writes
/// it (a number's first numeral, an outcome's own text).
type Written = (String, Coordinate, Range<usize>);

/// Coordinate kinds in slot order. The port names a listing supplies depend on
/// these kinds alone, independent of values, aliases and issuer labels.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
struct PortLayout(Vec<bool>);

impl PortLayout {
    fn of(written: &[Written]) -> Self {
        Self(written.iter().map(|(_, value, _)| matches!(value, Coordinate::Number(_))).collect())
    }

    fn offered(&self) -> BTreeMap<String, Port> {
        let mut offered = ports(self.0.len());
        offered.retain(|_, port| match *port {
            Port::Stated => true,
            Port::Slot(k) | Port::LessSlot(k) => self.0[k],
            Port::IsSlot(k) => !self.0[k],
        });
        offered
    }
}

impl Read {
    fn layer(&self) -> String {
        self.layer.clone()
    }

    fn family(&self) -> FamilyKey {
        FamilyKey(self.pool.clone(), self.terms.clone(), self.terms_hash)
    }

    /// A numeric place is local to one declared text. Pair a field only with exact occurrences
    /// of its value. Keep every occurrence so a coincident day before a strike cannot hide it.
    fn matches<'a, 'b>(
        &'a self, scalars: &'b [(&'a str, &'a Q)],
    ) -> impl Iterator<Item = (Place, &'a Q, &'a Range<usize>)> + 'b
    where
        'a: 'b,
    {
        self.text_spans.iter().flat_map(move |(text, body)| {
            let first = self.numerals.partition_point(|(_, span)| span.start < body.start);
            self.numerals[first..]
                .iter()
                .take_while(move |(_, span)| span.end <= body.end)
                .enumerate()
                .flat_map(move |(index, (number, span))| {
                    scalars.iter().copied()
                        .filter(move |(_, value)| *value == number)
                        .map(move |(field, value)| ((field.to_owned(), text.clone(), index), value, span))
                })
        })
    }

    fn numbers(&self, places: &BTreeSet<Place>) -> Vec<(Place, &Q, &Range<usize>)> {
        if places.is_empty() {
            return Vec::new();
        }
        let names: BTreeSet<_> = places.iter().map(|place| place.0.as_str()).collect();
        let scalars: Vec<_> = self.scalars.iter()
            .filter(|(field, _)| names.contains(field.as_str()))
            .map(|(field, q)| (field.as_str(), q))
            .collect();
        let mut numbers = BTreeMap::new();
        for (place, value, span) in self.matches(&scalars) {
            if places.contains(&place) {
                numbers.entry(place.0.clone()).or_insert((place, value, span));
            }
        }
        numbers.into_values().collect()
    }

    /// The parameter its declaration names as the outcome's name, where that parameter is one of
    /// its texts: the name, its words, and where they stand in the layer.
    fn outcome(&self) -> Option<(&str, &Arc<str>, Range<usize>)> {
        let name = self.roles.get("outcome")?;
        let (_, words) = self.texts.iter().find(|(n, _)| n == name)?;
        let (_, span) = self.text_spans.iter().find(|(n, _)| n == name)?;
        Some((name.as_str(), words, span.clone()))
    }

    fn construction(&self, written: &[Written]) -> String {
        let terms: Vec<String> = self.terms.iter().map(|pair| format!("{}={}", pair.0, pair.1)).collect();
        let names: Vec<&str> = written.iter().map(|(k, _, _)| k.as_str()).collect();
        let terms = terms.join(", ");
        let names = names.join(", ");
        let mut label = String::with_capacity(self.pool.len() + terms.len() + names.len() + " |  | writes ".len());
        label.push_str(&self.pool);
        label.push_str(" | ");
        label.push_str(&terms);
        label.push_str(" | writes ");
        label.push_str(&names);
        label
    }

    /// The listing's coordinates: its observation, and the span writing each number.
    fn coords(&self, written: &[Written]) -> Result<Vec<CoordSpan>, String> {
        let layer = self.layer();
        let mut out = vec![CoordSpan::new(
            layer.clone(),
            ByteSpan::new(0, self.text.len())?,
        )?];
        for (_, _, span) in written {
            out.push(CoordSpan::new(
                layer.clone(),
                ByteSpan::new(span.start, span.end)?,
            )?);
        }
        Ok(out)
    }

    fn clause(&self) -> Result<ClauseId, String> {
        ClauseId::new(self.layer(), ByteSpan::new(0, self.text.len())?)
    }

    fn parent_entries(&self) -> impl Iterator<Item = (&Parent, &str)> {
        self.parents
            .iter()
            .zip(self.parent_scopes.iter().map(String::as_str))
    }

    fn scope_of(&self, parent: &Parent) -> Option<&str> {
        self.parents
            .iter()
            .position(|p| p == parent)
            .and_then(|idx| self.parent_scopes.get(idx).map(String::as_str))
    }
}

fn compute_parent_scope(
    view: &View,
    parent: &Parent,
    sources: &[(String, String)],
) -> String {
    let agreement = exact::name::Agreement::of(exact::name::Scoped::of(
        parent.0.as_bytes(),
        parent.1.as_bytes(),
    ));
    let mut parts: Vec<String> = Vec::new();
    for ancestor in view.agreement_lineage(&agreement).into_iter().skip(1) {
        if let Ok((reg, code)) = scoped(ancestor.id()) {
            parts.push(format!("a:{reg}={code}"));
        }
    }
    for (reg, code) in sources {
        parts.push(format!("s:{reg}={code}"));
    }
    parts.sort_unstable();
    parts.dedup();
    parts.join("|")
}

/// The digest of a listing's form: its construction and the agreements it is declared under.
fn form_of(prefix: &Sha256, read: &Read) -> [u8; 32] {
    let parents: Vec<String> = read.parents.iter().map(|(r, c)| format!("{r} {c}")).collect();
    prefix.clone().chain_update(parents.join("\u{1}").as_bytes()).finalize().into()
}

/// Each of a listing's declared texts, with the family of its form it is a member of.
fn families_of(form: [u8; 32], read: &Read) -> Vec<(TextFamily, Arc<str>)> {
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    let mut out = Vec::with_capacity(read.texts.len());
    for (name, text) in &read.texts {
        let k = seen.entry(name.as_str()).or_insert(0);
        out.push(((form, name.clone(), *k), text.clone()));
        *k += 1;
    }
    out
}

/// Why a listing is not read.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Unread {
    /// A name or a text that is not UTF-8.
    NotUtf8,
    /// The declaration carries no governing text.
    NoText,
}

/// Why a determination is not a trial.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Untried {
    Preliminary,
    Disputed,
    /// A combination whose payout its venue declares as a function of its legs: read exactly by
    /// that function, so its determination is no trial of a program over its text.
    Combination,
    /// The payout is not stated in an asset per contract.
    Unit,
    /// The venue states no value the determination rests on.
    Unstated,
    /// The value it states is a word, not a number, and its listing writes no outcome's name to
    /// compare it with.
    Word,
}

fn utf8(bytes: &[u8]) -> Result<String, Unread> {
    match String::from_utf8(bytes.to_vec()) {
        Ok(s) => Ok(s),
        Err(_) => Err(Unread::NotUtf8),
    }
}

fn scoped(id: &exact::name::Scoped) -> Result<(String, String), Unread> {
    Ok((utf8(id.registry())?, utf8(id.code())?))
}

/// The ids a declared parameter's name and its value are held under: the same name or value, the
/// same id, whichever listing declares it. A family keys its pairings by name id and compares
/// value ids only for equality, so each name and each value is held once however many listings
/// declare it and however many slots it pairs with.
fn intern(
    names: &mut BTreeMap<String, usize>,
    values: &mut BTreeMap<Vec<Declared>, usize>,
    name: String,
    value: Vec<Declared>,
) -> (usize, usize) {
    let next = names.len();
    let name = *names.entry(name).or_insert(next);
    let next = values.len();
    (name, *values.entry(value).or_insert(next))
}

/// A family's name: the digest of its issuer pool and the categorical terms its listings share
/// ([`Read::family`]), each length-prefixed.
fn family_digest(pool: &str, terms: &[Symbol]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(pool.len().to_le_bytes());
    hasher.update(pool.as_bytes());
    for term in terms {
        hasher.update(term.0.len().to_le_bytes());
        hasher.update(term.0.as_bytes());
        hasher.update(term.1.len().to_le_bytes());
        hasher.update(term.1.as_bytes());
    }
    hasher.finalize().into()
}

/// The family of the listing `agreement` names, as the fold reads it from what `view` holds now:
/// its name ([`family_digest`]) and its issuer pool. Read by the fold's own reading of a
/// declaration, so a holder of a publication names the family exactly as the fold that will
/// restate it does. None where the fold reads no claim of it.
pub fn family_of(view: &View, agreement: &exact::name::Agreement) -> Option<([u8; 32], String)> {
    let (current, _) = crate::outcome::CurrentListing::resolve(view, agreement)?;
    let mut scope = ScopeIndex::default();
    let mut last = None;
    let mut claims = ClaimTable::default();
    let mut strings = StringInterner::default();
    let mut env = ReadEnv {
        symbols: &mut scope,
        last: &mut last,
        claims: &mut claims,
        strings: &mut strings,
    };
    match read(view, current.listing(), &mut env, &mut |_, _| (0, 0)) {
        Ok(read) => Some((family_digest(&read.pool, &read.terms), read.pool.as_ref().to_owned())),
        Err(_) => None,
    }
}

struct ReadEnv<'a> {
    symbols: &'a mut ScopeIndex,
    last: &'a mut Option<ScalarRun>,
    claims: &'a mut ClaimTable,
    strings: &'a mut StringInterner,
}

/// Read a listing's declaration, its declared parameters and values held under their ids by
/// `intern`.
fn read(
    view: &View,
    listing: &Listing,
    env: &mut ReadEnv<'_>,
    intern: &mut dyn FnMut(String, Vec<Declared>) -> (usize, usize),
) -> Result<Read, Unread> {
    let (registry, code) = scoped(listing.agreement.id())?;
    let claim_key = ClaimKey { registry, code };
    let claim = env.claims.intern(&claim_key);
    env.symbols.record(claim, &claim_key.code, listing);
    let mut ordered = env.symbols.ordered.iter().rev();
    let (source_registry, source_code) = scoped(listing.constituting_source.id())?;
    let mut terms = Vec::new();
    let mut parents = Vec::new();
    let mut texts = Vec::new();
    let mut scalars = Vec::new();
    let mut sources = Vec::new();
    let mut fields: BTreeMap<String, Vec<Declared>> = BTreeMap::new();
    let mut roles = BTreeMap::new();
    let mut groupings = BTreeSet::new();
    let mut named = Vec::new();
    let prior = env.last.as_ref().filter(|run| run.matches(listing));
    for p in &listing.params {
        if prior.is_some() && matches!(p.value, ParamValue::Scalar { .. }) {
            continue;
        }
        let name = || utf8(p.quantity.id().code());
        match &p.value {
            ParamValue::Quantity { quantity } => {
                ordered.next().expect("symbolic quantity");
                let name = name()?;
                let (r, c) = scoped(quantity.id())?;
                match (r == DECLARED_PARAMETER, name.as_str()) {
                    (true, "grouping") => {
                        groupings.insert(c);
                    }
                    (true, _) => {
                        roles.insert(name, c);
                    }
                    (false, _) => named.push((name, r, c)),
                }
            }
            ParamValue::Flag { .. } => {
                let field = ordered.next().expect("symbolic flag");
                // Scope matching uses lossy UTF-8. A reading must still
                // refuse a malformed source name instead of accepting it.
                if field.0.as_bytes() != p.quantity.id().code() {
                    return Err(Unread::NotUtf8);
                }
                terms.push(Arc::clone(field));
            }
            ParamValue::Agreement { agreement } => {
                name()?;
                parents.push(scoped(agreement.id())?);
            }
            ParamValue::Inline { text, .. } => texts.push((name()?, utf8(text.bytes())?)),
            ParamValue::Scalar { value } => {
                let name = name()?;
                fields
                    .entry(name.clone())
                    .or_default()
                    .push(Declared::Number(value.clone()));
                scalars.push((name, value.clone()));
            }
            ParamValue::Source { source } => {
                let (r, c) = name_bytes(source.id());
                fields.entry(name()?).or_default().push(Declared::Named(r, c));
                sources.push(scoped(source.id())?);
            }
            ParamValue::Instant { value } => fields.entry(name()?).or_default().push(Declared::Instant {
                clock: name_bytes(value.clock().id()),
                ticks_ns: value.ticks_ns().clone(),
                step_ns: value.precision().step_ns().clone(),
            }),
            ParamValue::Asset { asset } => {
                let (r, c) = name_bytes(asset.id());
                fields.entry(name()?).or_default().push(Declared::Named(r, c));
            }
            ParamValue::Legs { items } => {
                let held = fields.entry(name()?).or_default();
                for leg in items {
                    held.push(Declared::Leg {
                        instrument: name_bytes(leg.instrument.id()),
                        long: match leg.sign {
                            Sign::Pos => true,
                            Sign::Neg => false,
                        },
                        ratio: leg.ratio.clone(),
                    });
                }
            }
        }
    }
    // A parameter its declaration says groups listings (a publisher's grouping: neither a term of
    // the contract nor its terms' source) stands beside the agreements it is declared under; every
    // other names a categorical term.
    for (name, r, c) in named {
        if groupings.contains(&name) {
            parents.push((r, c));
        } else {
            terms.push(Arc::new((name, format!("{r} {c}"))));
        }
    }
    let mut dependencies = sources.clone();
    // A cited schedule or payout rule can change independently of the listing's
    // own URLs. Index its source even when its publication has yet to arrive.
    for term in view.contract_field_terms(listing) {
        for citation in term.contract_citations() {
            dependencies.push(scoped(citation.version.source.id())?);
        }
    }
    dependencies.sort();
    dependencies.dedup();
    sources.sort();
    sources.dedup();
    let mut legs = Vec::with_capacity(listing.legs.len());
    for leg in &listing.legs {
        let (leg_registry, leg_code) = scoped(leg.instrument.id())?;
        let leg_id = env.claims.intern(&ClaimKey {
            registry: leg_registry,
            code: leg_code,
        });
        legs.push((leg_id, leg.sign == Sign::Pos));
    }
    terms.sort();
    terms.dedup();
    let mut selector = DefaultHasher::new();
    terms.hash(&mut selector);
    parents.sort();
    parents.dedup();
    let parent_scopes: Vec<String> = parents
        .iter()
        .map(|parent| compute_parent_scope(view, parent, &sources))
        .collect();
    texts.sort();
    texts.dedup();
    if texts.is_empty() {
        return Err(Unread::NoText);
    }
    // One layer: each text under its parameter's name, in parameter order.
    let mut text = String::new();
    let mut text_spans = Vec::with_capacity(texts.len());
    for (name, body) in &texts {
        text.push_str(name);
        text.push('\n');
        text_spans.push((name.clone(), text.len()..text.len() + body.len()));
        text.push_str(body);
        text.push('\n');
    }
    // The numerals the layer writes, in order.
    let mut numerals: Vec<(Q, Range<usize>)> = Vec::new();
    for t in tokens(&text) {
        if !t.numeric {
            continue;
        }
        if let Some(q) = text.get(t.span.clone()).and_then(quantity) {
            numerals.push((q, t.span));
        }
    }
    let mut local = BTreeMap::new();
    let (scalars, scalar_fields) = if let Some(run) = prior {
        local.extend(fields.into_iter().map(|(name, value)| intern(name, value)));
        (Arc::clone(&run.sorted), Some(Arc::clone(&run.ids)))
    } else {
        let mut ids = BTreeMap::new();
        let mut mixed = false;
        for (name, values) in fields {
            let number = |v: &Declared| matches!(v, Declared::Number(_));
            let all = !values.is_empty() && values.iter().all(number);
            mixed |= !all && values.iter().any(number);
            let (field, value) = intern(name, values);
            if all {
                ids.insert(field, value);
            } else {
                local.insert(field, value);
            }
        }
        let ordered = (!mixed && !ids.is_empty()).then(|| scalars.clone());
        scalars.sort_by(|a, b| a.0.cmp(&b.0));
        let sorted = Arc::new(scalars);
        let ids = (!ids.is_empty()).then(|| Arc::new(ids));
        if let (Some(ordered), Some(ids)) = (ordered, &ids) {
            *env.last = Some(ScalarRun { ordered, sorted: Arc::clone(&sorted), ids: Arc::clone(ids) });
        }
        (sorted, ids)
    };
    let pool = env.strings.intern(&format!("{source_registry} {source_code}"));
    Ok(Read {
        claim,
        pool,
        terms: terms.into(),
        terms_hash: selector.finish(),
        parents,
        parent_scopes,
        references_closed: listing.obligations.is_empty(),
        layer: digest(text.as_bytes()),
        text,
        texts: texts
            .into_iter()
            .map(|(name, body)| (name, Arc::from(body)))
            .collect(),
        scalars,
        numerals,
        sources,
        dependencies,
        legs,
        fields: Arc::new(local),
        scalar_fields,
        roles,
        text_spans,
    })
}

/// The parameter a venue states a combination's allowed leg misses under.
const ALLOWED_LEG_MISSES: &str = "allowed_leg_misses";

/// What a combination pays as a function of its legs, where each leg pays a share of one: the
/// product over its legs of the leg's payout where it takes the paying side and one less it
/// where it takes the other, or, where the venue allows `misses` legs to miss, one when at most
/// that many legs miss. The program reads `leg{i}`, the payout of leg `i`. Every one of 101,299
/// settled Kalshi combinations with all legs settled paid by this law (14 December 2026), the
/// 491 with a fractionally settled leg included.
fn combination_program(legs: &[(ClaimId, bool)], misses: &Q, key: FlowKey, evidence: Vec<PassageText>) -> Result<Graph, String> {
    let c = |q: Q| E::Const { value: q };
    let hit = |i: usize, yes: bool| -> ValueExpr {
        let leg = E::Input {
            name: format!("leg{i}"),
        };
        if yes {
            leg
        } else {
            E::Add {
                a: Box::new(c(Q::one())),
                b: Box::new(E::Neg { a: Box::new(leg) }),
            }
        }
    };
    let mut hits = legs.iter().enumerate().map(|(i, (_, yes))| hit(i, *yes));
    let first = hits.next().ok_or("a combination of no leg")?;
    let amount = if misses.is_zero() {
        hits.fold(first, |acc, h| E::Mul {
            a: Box::new(acc),
            b: Box::new(h),
        })
    } else {
        let total = hits.fold(first, |acc, h| E::Add {
            a: Box::new(acc),
            b: Box::new(h),
        });
        let count = u64::try_from(legs.len()).map_err(|_| "a leg count")?;
        let needed = Q::from_u64(count).sub(misses);
        E::IfLe {
            a: Box::new(c(needed)),
            b: Box::new(total),
            when_le: Box::new(c(Q::one())),
            otherwise: Box::new(c(Q::zero())),
        }
    };
    Ok(Graph {
        requirements: vec![Requirement {
            obligation: key.obligation.clone(),
            when: c(Q::one()),
            evidence: evidence.clone(),
        }],
        flows: vec![Flow {
            key,
            when: c(Q::one()),
            amount,
            evidence,
        }],
    })
}

/// The output port a determination's payout fills: one contract's settlement, in its asset.
fn payout_key(asset: &exact::name::Asset) -> Result<FlowKey, Unread> {
    let (r, c) = scoped(asset.id())?;
    Ok(FlowKey {
        obligation: "settlement".into(),
        asset: (r.into_bytes(), c.into_bytes()),
        observation: Clock::Event("determination".into()),
        due: Clock::Event("payment".into()),
    })
}

/// A determination as a trial of its listing's construction, with the value it rests on.
fn trial(written: &[Written], fix: &PayoutFix) -> Result<Result<(Trial, String), Untried>, String> {
    if fix.disputed {
        return Ok(Err(Untried::Disputed));
    }
    if fix.preliminary {
        return Ok(Err(Untried::Preliminary));
    }
    let asset = match (fix.unit.numerator(), fix.unit.denominator()) {
        (
            Dimension::Asset { asset },
            Denominator::Of {
                dimension: Dimension::Count,
            },
        ) => asset,
        (
            Dimension::Asset { .. }
            | Dimension::Nanoseconds
            | Dimension::Ratio
            | Dimension::Probability
            | Dimension::Count,
            Denominator::One | Denominator::Of { .. },
        ) => return Ok(Err(Untried::Unit)),
    };
    let Some(stated) = &fix.stated_underlying else {
        return Ok(Err(Untried::Unstated));
    };
    let words = written.iter().any(|(_, c, _)| matches!(c, Coordinate::Word(_)));
    if stated.value.is_none() && !words {
        return Ok(Err(Untried::Word));
    }
    // What the trial observed: the stated value where it is a number, each number the listing
    // writes and the stated value less it, and for the outcome's name it writes, whether the
    // stated word is that name, byte for byte.
    let mut history = Bindings::new();
    if let Some(value) = &stated.value {
        history.insert(port_name(Port::Stated), value.clone());
    }
    for (k, (_, coordinate, _)) in written.iter().enumerate() {
        match coordinate {
            Coordinate::Number(number) => {
                history.insert(port_name(Port::Slot(k)), number.clone());
                if let Some(value) = &stated.value {
                    history.insert(port_name(Port::LessSlot(k)), value.sub(number));
                }
            }
            Coordinate::Word(word) => {
                let same = if stated.text.as_str() == &**word {
                    Q::one()
                } else {
                    Q::zero()
                };
                history.insert(port_name(Port::IsSlot(k)), same);
            }
        }
    }
    let key = match payout_key(asset) {
        Ok(k) => k,
        Err(_) => return Ok(Err(Untried::Unit)),
    };
    let awards: Awards = BTreeMap::from([(key, fix.unit.quantity(&fix.value))]);
    Ok(Ok((Trial { history, awards }, stated.text.clone())))
}

/// The literals a construction's programs may use: its first determined listing's governing text,
/// every declared number it writes taken out (those are coordinates of each trial), and every
/// numeral some other listing of the construction does not also write.
fn source_of(
    read: &Read,
    written: &[Written],
    literals: Option<&BTreeSet<Vec<u8>>>,
) -> Result<Source, String> {
    let document = Document::field(
        b"listing governing text",
        read.layer().as_bytes(),
        Arc::from(read.text.as_bytes()),
    )
    .map_err(|e| format!("{e:?}"))?;
    let text = SourceText::read(&document).map_err(|e| format!("{e:?}"))?;
    let mut varying: Vec<PassageText> = Vec::new();
    for (_, _, span) in written {
        varying.push(text.cite(1, span.clone()).map_err(|e| format!("{e:?}"))?);
    }
    for (_, span) in &read.numerals {
        if literals.is_some_and(|shared| !shared.contains(&read.text.as_bytes()[span.clone()])) {
            varying.push(text.cite(1, span.clone()).map_err(|e| format!("{e:?}"))?);
        }
    }
    Source::read_outside(&[&text], &varying)
}

/// The program a listing's declared terms compile, where they compile one over the value it pays
/// on: one contract's award as the declared measured shape pays it at each value, cited to the
/// term's passages, with the term as its authority. An award the venue may substitute within its
/// limits, or that a rescheduling past its last date replaces, is not a function of that value
/// alone, so it compiles no program here.
fn declared_program(settlement: &Settlement) -> Result<Result<(Graph, WallAuthority), String>, String> {
    let Some(m) = settlement.measurement() else {
        return Ok(Err("its terms declare no measured award".into()));
    };
    if m.determination.is_some() || m.delayed.is_some() {
        return Ok(Err("the venue may substitute or reschedule its award".into()));
    }
    let evidence = settlement.passages();
    if evidence.is_empty() {
        return Ok(Err("its terms cite no passage".into()));
    }
    let key = match payout_key(&settlement.asset) {
        Ok(k) => k,
        Err(_) => return Ok(Err("its payout asset is not named in UTF-8".into())),
    };
    let x = || E::Input {
        name: port_name(Port::Stated),
    };
    let c = |q: &Q| E::Const { value: q.clone() };
    // One contract's award is the sum of its legs': each the declared shape at its own knot.
    let leg_amount = |n: &exact::payout::measured::Measured| -> ValueExpr {
        let knot = &n.piece.start_knot;
        let from_knot = || E::Add {
            a: Box::new(x()),
            b: Box::new(c(&knot.neg())),
        };
        let left: ValueExpr = E::Add {
            a: Box::new(c(&n.left_limit)),
            b: Box::new(E::Mul {
                a: Box::new(c(&n.left_slope)),
                b: Box::new(from_knot()),
            }),
        };
        let right: ValueExpr = E::Add {
            a: Box::new(c(&n.piece.right_limit)),
            b: Box::new(E::Mul {
                a: Box::new(c(&n.piece.slope)),
                b: Box::new(from_knot()),
            }),
        };
        // At most the knot: at it, or to its left; above it, to its right.
        E::IfLe {
            a: Box::new(x()),
            b: Box::new(c(knot)),
            when_le: Box::new(E::IfLe {
                a: Box::new(c(knot)),
                b: Box::new(x()),
                when_le: Box::new(c(&n.piece.at_knot)),
                otherwise: Box::new(left),
            }),
            otherwise: Box::new(right),
        }
    };
    let amount: ValueExpr = m.further.iter().fold(leg_amount(&m.normal), |sum, leg| E::Add {
        a: Box::new(sum),
        b: Box::new(leg_amount(leg)),
    });
    let program = Graph {
        requirements: vec![Requirement {
            obligation: key.obligation.clone(),
            when: E::Const { value: Q::one() },
            evidence: evidence.clone(),
        }],
        flows: vec![Flow {
            key,
            when: E::Const { value: Q::one() },
            amount,
            evidence,
        }],
    };
    Ok(Ok((
        program,
        WallAuthority::VenueEnforced {
            source: format!("{} {}", settlement.origin, settlement.term_id),
        },
    )))
}

/// A missing observation and a replayed disagreement both prevent
/// certification, but only the latter is an observed counterexample.
enum ValidationFailure {
    MissingInput(String),
    DifferentAward,
}

/// One construction as its determinations met it.
struct Construction {
    /// Incremental SHA-256 state after the construction and its delimiter.
    /// Complete the form for each distinct parent sequence without rehashing the terms.
    form_prefix: Sha256,
    /// The issuer whose programs it adds to.
    pool: Arc<str>,
    space: Option<VersionSpace>,
    unexplained: Option<String>,
    members: BTreeSet<ClaimId>,
    /// Names alone need not distinguish word slots from numeric ones.
    offers: BTreeMap<PortLayout, usize>,
    /// The numerals every listing of it writes, by their bytes: the only literals its programs
    /// may use. A number that differs from one listing to the next (a date, a strike) is never a
    /// literal.
    literals: Option<BTreeSet<Vec<u8>>>,
    /// Earliest determined listing `(record, claim)` supplying the canonical `Source` document
    /// when `literals` narrows, matching cold `read_view` reconstruction identically.
    source_owner: Option<(Record, ClaimId)>,
    /// Number of ended/settled listings purged out of `members` whose learned statistics survive
    /// in this construction (preventing deletion when all currently open contracts expire).
    settled_members: usize,
    /// No declared program of this construction is certified while a trial
    /// fails to reproduce its settlement (D4).
    failures: BTreeMap<ClaimId, ValidationFailure>,
    /// How many of its family's coordinates its text writes, and which of them any of its
    /// programs reads: its strikes, kept as its programs change.
    slots: usize,
    strikes: BTreeSet<usize>,
    /// The names of the coordinates its text writes, in the order its programs number them.
    coordinates: Vec<String>,
}

/// The numbers any of these programs reads, among `slots`: the payout's parameters. Programs a
/// construction's determinations leave can read different ones (a bucket whose cap is always one
/// above its floor is paid by a program of either), so each counts.
fn strikes_of(programs: &[Program], slots: usize) -> BTreeSet<usize> {
    let table = ports(slots);
    let mut strikes = BTreeSet::new();
    for g in programs {
        for name in g.ports() {
            match table.get(name) {
                Some(Port::Slot(k) | Port::LessSlot(k) | Port::IsSlot(k)) => {
                    strikes.insert(*k);
                }
                Some(Port::Stated) | None => {}
            }
        }
    }
    strikes
}

impl Construction {
    fn programs(&self) -> &[Program] {
        match (&self.space, &self.unexplained) {
            (Some(space), None) => space.graphs(),
            (Some(_) | None, Some(_)) | (None, None) => &[],
        }
    }

    fn total_trials(&self) -> usize {
        match &self.space {
            Some(space) => space.trials(),
            None => 0,
        }
    }
}

/// One listing as the fold holds it.
struct Listed {
    read: Read,
    /// The coordinates of its family's constructions ([`Family::written`]) its text writes.
    written: Vec<Written>,
    construction: Arc<String>,
    /// The digest of its form, its construction and the agreements it is declared under: each of
    /// its texts is a member of that text's family among the listings of its form.
    form: [u8; 32],
    /// Its determination: the record it came in, its trial, and the stated value's text.
    determined: Option<(Mag, Trial, String)>,
    binding: Binding,
}

/// What a listing's declaration binds from its venue terms and governing documents.
/// A changed governing edition can replace these without moving the listing's
/// text coordinates, settlement history or observation group.
struct Binding {
    /// A named observation can be authoritative even when the exchange
    /// retains discretion over the eventual cash award.
    fixing: Option<Box<crate::semantic::observed::ReadFixing>>,
    /// When the compiled settlement terms declare `UnderlyingDomain::NonNegative`, the
    /// venue-enforced authority citation (`"{origin} {term_id}"`) emitted as a certified unary
    /// `SemanticWall` (`x0 >= 0`) on the listing's observation coordinate.
    non_negative_domain: Option<String>,
    /// The program its declared terms compile, with the term as its authority.
    declared: Option<(Program, WallAuthority)>,
    /// Every page of each governing document it names that the view holds: layer and text.
    governing: Vec<(String, Arc<str>)>,
    documents: Proposals,
    /// The latest record its declaration and governing documents were stated at.
    evidence: Mag,
    /// What it pays as a function of the legs it declares, where it declares any and its terms
    /// compile its payout asset.
    combination: Option<Program>,
}

/// Canonical pre-rounding evaluation span of a fixing, derived purely from its declarative
/// `view::terms::Fixing` operators (`trailing_mean`, `running_max`, `running_min`) so
/// cross-horizon ordering `SemanticWall`s (`x0 >= x1`) emit with zero venue enumerations.
#[derive(Clone, PartialEq, Eq)]
enum FixingSpan {
    Point {
        at_ns: exact::num::Int,
    },
    Running {
        maximum: bool,
        eval_start_ns: exact::num::Int,
        eval_end_ns: exact::num::Int,
        start_closed: bool,
        end_closed: bool,
    },
}

fn parse_interval_closure(code: &[u8]) -> Option<(bool, bool)> {
    match code {
        b"start_closed_end_open" => Some((true, false)),
        b"start_open_end_closed" => Some((false, true)),
        b"closed" => Some((true, true)),
        b"open" => Some((false, false)),
        _ => None,
    }
}

fn extract_fixing_order_spec(fixing: &view::terms::Fixing) -> Option<(Vec<u8>, FixingSpan)> {
    use exact::num::Mag;
    use view::encoding::Encoded as _;

    // classified(wire_fact): nanoseconds per second (SI UTC scale)
    const NS_PER_SEC: u64 = 1_000_000_000;
    // classified(wire_fact): running extremum fixing consists of base trailing_mean + running_max/min
    const RUNNING_OP_COUNT: usize = 2;

    let Ok((raw_ops, _)) = view::terms::FixingRounding::split_fixing(fixing) else {
        return None;
    };
    let base_op = raw_ops.first()?;
    if base_op.op != (b"operator".to_vec(), b"trailing_mean".to_vec()) {
        return None;
    }
    let end_key = (b"parameter".to_vec(), b"end".to_vec());
    let seconds_key = (b"parameter".to_vec(), b"seconds".to_vec());
    let seconds_ns: Option<Mag> = match base_op.params.get(&seconds_key) {
        Some(ParamValue::Scalar { value }) => {
            if value.is_negative() || value.is_zero() {
                return None;
            }
            let Q::Of { size, .. } = value else {
                return None;
            };
            if !size.denom().as_mag().is_one() {
                return None;
            }
            Some(size.numer().as_mag().mul(&Mag::from_u64(NS_PER_SEC)))
        }
        Some(_) | None => None,
    };

    // Canonical base statistic identity: series + all trailing_mean parameters EXCEPT `end`
    // (preserving `seconds`, `interval`, `trim_lower`, `trim_upper`, and any future parameter).
    let mut base_key = b"semarb/system-one/fixing-base/1".to_vec();
    fixing.series.encode(&mut base_key);
    let base_params: Vec<_> = base_op
        .params
        .iter()
        .filter(|(k, _)| **k != end_key)
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    base_params.encode(&mut base_key);

    if raw_ops.len() == 1 {
        let Some(ParamValue::Instant { value: at }) = base_op.params.get(&end_key) else {
            return None;
        };
        return Some((
            base_key,
            FixingSpan::Point {
                at_ns: at.ticks_ns().clone(),
            },
        ));
    }
    if raw_ops.len() != RUNNING_OP_COUNT {
        return None;
    }
    let ext_op = &raw_ops[1];
    let maximum = if ext_op.op == (b"operator".to_vec(), b"running_max".to_vec()) {
        true
    } else if ext_op.op == (b"operator".to_vec(), b"running_min".to_vec()) {
        false
    } else {
        return None;
    };
    let start_key = (b"parameter".to_vec(), b"start".to_vec());
    let interval_key = (b"parameter".to_vec(), b"interval".to_vec());
    let windows_key = (b"parameter".to_vec(), b"windows".to_vec());
    let Some(ParamValue::Instant { value: start }) = ext_op.params.get(&start_key) else {
        return None;
    };
    let Some(ParamValue::Instant { value: end }) = ext_op.params.get(&end_key) else {
        return None;
    };
    let Some(ParamValue::Quantity { quantity: closure_q }) = ext_op.params.get(&interval_key) else {
        return None;
    };
    let (start_closed, end_closed) = parse_interval_closure(closure_q.id().code())?;
    let mut eval_start_ns = start.ticks_ns().clone();
    if let Some(ParamValue::Quantity { quantity: win_q }) = ext_op.params.get(&windows_key) {
        if win_q.id().code() == b"inside" {
            let offset = seconds_ns?;
            eval_start_ns = eval_start_ns.plus(&offset);
        } else {
            return None;
        }
    }
    Some((
        base_key,
        FixingSpan::Running {
            maximum,
            eval_start_ns,
            eval_end_ns: end.ticks_ns().clone(),
            start_closed,
            end_closed,
        },
    ))
}

fn int_cmp(a: &exact::num::Int, b: &exact::num::Int) -> std::cmp::Ordering {
    match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}

#[derive(Clone, Copy)]
struct SpanBounds<'a> {
    start: &'a exact::num::Int,
    end: &'a exact::num::Int,
    start_closed: bool,
    end_closed: bool,
}

fn span_nonempty(b: SpanBounds<'_>) -> bool {
    match int_cmp(b.start, b.end) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Equal => b.start_closed && b.end_closed,
        std::cmp::Ordering::Greater => false,
    }
}

fn point_in_span(at: &exact::num::Int, b: SpanBounds<'_>) -> bool {
    let lo_ok = match int_cmp(at, b.start) {
        std::cmp::Ordering::Greater => true,
        std::cmp::Ordering::Equal => b.start_closed,
        std::cmp::Ordering::Less => false,
    };
    let hi_ok = match int_cmp(at, b.end) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Equal => b.end_closed,
        std::cmp::Ordering::Greater => false,
    };
    lo_ok && hi_ok
}

fn span_subset(inner: SpanBounds<'_>, outer: SpanBounds<'_>) -> bool {
    if !span_nonempty(inner) {
        return false;
    }
    let lo_ok = match int_cmp(inner.start, outer.start) {
        std::cmp::Ordering::Greater => true,
        std::cmp::Ordering::Equal => outer.start_closed || !inner.start_closed,
        std::cmp::Ordering::Less => false,
    };
    let hi_ok = match int_cmp(inner.end, outer.end) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Equal => outer.end_closed || !inner.end_closed,
        std::cmp::Ordering::Greater => false,
    };
    lo_ok && hi_ok
}

fn spans_share_whole_second(a: SpanBounds<'_>, b: SpanBounds<'_>) -> bool {
    use exact::num::Mag;
    // classified(wire_fact): 1 second in nanoseconds guarantees a whole-second evaluation instant inside any open intersection
    const ONE_SEC_NS: u64 = 1_000_000_000;
    let (lo, lo_c) = match int_cmp(a.start, b.start) {
        std::cmp::Ordering::Greater => (a.start, a.start_closed),
        std::cmp::Ordering::Less => (b.start, b.start_closed),
        std::cmp::Ordering::Equal => (a.start, a.start_closed && b.start_closed),
    };
    let (hi, hi_c) = match int_cmp(a.end, b.end) {
        std::cmp::Ordering::Less => (a.end, a.end_closed),
        std::cmp::Ordering::Greater => (b.end, b.end_closed),
        std::cmp::Ordering::Equal => (a.end, a.end_closed && b.end_closed),
    };
    match int_cmp(lo, hi) {
        std::cmp::Ordering::Greater => false,
        std::cmp::Ordering::Equal => lo_c && hi_c,
        std::cmp::Ordering::Less => {
            let lo_plus_sec = lo.plus(&Mag::from_u64(ONE_SEC_NS));
            int_cmp(&lo_plus_sec, hi) != std::cmp::Ordering::Greater
        }
    }
}

/// Whether `hi >= lo` holds mathematically across every trajectory of the shared base statistic.
fn fixing_span_dominates(hi: &FixingSpan, lo: &FixingSpan) -> bool {
    if hi == lo {
        return false;
    }
    let bounds = |start, end, start_closed, end_closed| SpanBounds {
        start,
        end,
        start_closed,
        end_closed,
    };
    match (hi, lo) {
        (
            FixingSpan::Running {
                maximum: true,
                eval_start_ns,
                eval_end_ns,
                start_closed,
                end_closed,
            },
            FixingSpan::Point { at_ns },
        ) => point_in_span(at_ns, bounds(eval_start_ns, eval_end_ns, *start_closed, *end_closed)),
        (
            FixingSpan::Point { at_ns },
            FixingSpan::Running {
                maximum: false,
                eval_start_ns,
                eval_end_ns,
                start_closed,
                end_closed,
            },
        ) => point_in_span(at_ns, bounds(eval_start_ns, eval_end_ns, *start_closed, *end_closed)),
        (
            FixingSpan::Running {
                maximum: true,
                eval_start_ns: hs,
                eval_end_ns: he,
                start_closed: hsc,
                end_closed: hec,
            },
            FixingSpan::Running {
                maximum: true,
                eval_start_ns: ls,
                eval_end_ns: le,
                start_closed: lsc,
                end_closed: lec,
            },
        ) => span_subset(bounds(ls, le, *lsc, *lec), bounds(hs, he, *hsc, *hec)),
        (
            FixingSpan::Running {
                maximum: false,
                eval_start_ns: hs,
                eval_end_ns: he,
                start_closed: hsc,
                end_closed: hec,
            },
            FixingSpan::Running {
                maximum: false,
                eval_start_ns: ls,
                eval_end_ns: le,
                start_closed: lsc,
                end_closed: lec,
            },
        ) => span_subset(bounds(hs, he, *hsc, *hec), bounds(ls, le, *lsc, *lec)),
        (
            FixingSpan::Running {
                maximum: true,
                eval_start_ns: hs,
                eval_end_ns: he,
                start_closed: hsc,
                end_closed: hec,
            },
            FixingSpan::Running {
                maximum: false,
                eval_start_ns: ls,
                eval_end_ns: le,
                start_closed: lsc,
                end_closed: lec,
            },
        ) => spans_share_whole_second(bounds(hs, he, *hsc, *hec), bounds(ls, le, *lsc, *lec)),
        (FixingSpan::Point { .. }, FixingSpan::Point { .. })
        | (FixingSpan::Point { .. }, FixingSpan::Running { maximum: true, .. })
        | (FixingSpan::Running { maximum: false, .. }, FixingSpan::Point { .. })
        | (
            FixingSpan::Running { maximum: false, .. },
            FixingSpan::Running { maximum: true, .. },
        ) => false,
    }
}

fn non_negative_wall_predicate() -> ValueExpr {
    ValueExpr::IfLe {
        a: Box::new(ValueExpr::Const { value: Q::zero() }),
        b: Box::new(ValueExpr::Input { name: "x0".into() }),
        when_le: Box::new(ValueExpr::Const { value: Q::one() }),
        otherwise: Box::new(ValueExpr::Const { value: Q::zero() }),
    }
}

fn ge_wall_predicate() -> ValueExpr {
    ValueExpr::IfLe {
        a: Box::new(ValueExpr::Input { name: "x1".into() }),
        b: Box::new(ValueExpr::Input { name: "x0".into() }),
        when_le: Box::new(ValueExpr::Const { value: Q::one() }),
        otherwise: Box::new(ValueExpr::Const { value: Q::zero() }),
    }
}

/// Binary `SemanticWall` predicate enforcing the empirical cross-oracle basis band
/// `x1 + min_diff <= x0 <= x1 + max_diff` (`1` iff both bounds hold, `0` otherwise).
fn basis_band_wall_predicate(min_diff: &Q, max_diff: &Q) -> ValueExpr {
    let low = ValueExpr::Add {
        a: Box::new(ValueExpr::Input { name: "x1".into() }),
        b: Box::new(ValueExpr::Const { value: min_diff.clone() }),
    };
    let high = ValueExpr::Add {
        a: Box::new(ValueExpr::Input { name: "x1".into() }),
        b: Box::new(ValueExpr::Const { value: max_diff.clone() }),
    };
    let upper_ok = ValueExpr::IfLe {
        a: Box::new(ValueExpr::Input { name: "x0".into() }),
        b: Box::new(high),
        when_le: Box::new(ValueExpr::Const { value: Q::one() }),
        otherwise: Box::new(ValueExpr::Const { value: Q::zero() }),
    };
    ValueExpr::IfLe {
        a: Box::new(low),
        b: Box::new(ValueExpr::Input { name: "x0".into() }),
        when_le: Box::new(upper_ok),
        otherwise: Box::new(ValueExpr::Const { value: Q::zero() }),
    }
}

const CROSS_VENUE_KIND: &str = "zero-decode cross-venue semantic settlement equivalence";
const PUBLISHER_REGISTRY: &[u8] = b"publisher";

fn oracle_basis_kind(left: &PublisherSeries, right: &PublisherSeries) -> String {
    let (a, b) = if left <= right { (left, right) } else { (right, left) };
    format!(
        "empirical cross-oracle basis {}:{} vs {}:{}",
        String::from_utf8_lossy(&a.0),
        a.1,
        String::from_utf8_lossy(&b.0),
        b.1,
    )
}

/// Extract `(series, utc_second_ms, value)` from any publisher `Event::StreamTick` with a valid
/// timestamp, bucketing sub-second ticks onto their UTC whole second so distinct live oracle feeds
/// (1 Hz benchmarks, sub-second exchange/DEX ticks) align cleanly without silent drops.
fn extract_stream_tick_second(event: &Event) -> Option<(PublisherSeries, i64, Q)> {
    // classified(wire_fact): nanoseconds per second (SI UTC scale)
    const NS_PER_SEC: i128 = 1_000_000_000;
    // classified(wire_fact): milliseconds per second (SI UTC scale)
    const MS_PER_SEC: i64 = 1_000;
    let Event::StreamTick {
        party,
        quantity,
        value,
        valid_at: Some(at),
        ..
    } = event
    else {
        return None;
    };
    if party.id().registry() != PUBLISHER_REGISTRY
        || party.id().code() != quantity.id().registry()
    {
        return None;
    }
    let ns = super::observed::int_i128(at.ticks_ns())?;
    let Ok(sec) = i64::try_from(ns.div_euclid(NS_PER_SEC)) else {
        return None;
    };
    let second_ms = sec.checked_mul(MS_PER_SEC)?;
    let Ok(id) = std::str::from_utf8(quantity.id().code()) else {
        return None;
    };
    Some(((party.id().code().to_vec(), id.to_owned()), second_ms, value.clone()))
}

/// Extract `(publisher_series, settlement_instant_ns)` for any single-step point fixing
/// (`trailing_mean(end=T)`, `first_open_session_mid(observationsTimestamp=T)`, `point(at=T)`, etc.)
/// purely by `ParamValue::Instant` value type — zero hardcoded parameter names (`ACCEPTANCE.md` Meta-Law #2).
fn extract_fixing_point(fixing: &view::terms::Fixing) -> Option<(PublisherSeries, i128)> {
    let raw_ops = match view::terms::FixingRounding::split_fixing(fixing) {
        Ok((ops, _)) => ops,
        Err(_) => fixing.operators.clone(),
    };
    if raw_ops.len() != 1 {
        return None;
    }
    let op = raw_ops.first()?;
    let mut end_ns: Option<i128> = None;
    for val in op.params.values() {
        if let ParamValue::Instant { value } = val {
            if let Some(ns) = super::observed::int_i128(value.ticks_ns()) {
                end_ns = Some(match end_ns {
                    Some(prev) if prev >= ns => prev,
                    Some(_) | None => ns,
                });
            }
        }
    }
    Some((
        (fixing.series.publisher.1.clone(), fixing.series.id.clone()),
        end_ns?,
    ))
}

fn cross_venue_allowed_rows(kind: CrossVenueLinkKind) -> Allowed {
    let yes = NormativeOutcome::Cash(Q::one());
    let no = NormativeOutcome::Cash(Q::zero());
    let void = NormativeOutcome::Void;
    let rows = match kind {
        CrossVenueLinkKind::SameYes => vec![
            vec![yes.clone(), yes],
            vec![no.clone(), no],
            vec![void.clone(), void],
        ],
        CrossVenueLinkKind::Opposite => vec![
            vec![yes.clone(), no.clone()],
            vec![no, yes],
            vec![void.clone(), void],
        ],
        CrossVenueLinkKind::LeftImpliesRight => vec![
            vec![yes.clone(), yes.clone()],
            vec![no.clone(), yes],
            vec![no.clone(), no],
            vec![void.clone(), void],
        ],
        CrossVenueLinkKind::RightImpliesLeft => vec![
            vec![yes.clone(), yes.clone()],
            vec![yes, no.clone()],
            vec![no.clone(), no],
            vec![void.clone(), void],
        ],
    };
    Allowed::Rows(rows)
}

impl Listed {
    /// The text families its declared texts are members of.
    fn families(&self) -> Vec<TextFamily> {
        // A combination read by its legs' function reads no observation of its own texts, so it
        // is filed in no text family.
        if self.binding.combination.is_some() {
            return Vec::new();
        }
        families_of(self.form, &self.read)
            .into_iter()
            .map(|(key, _)| key)
            .collect()
    }

    /// The text layers it is read over, by name and length: its declared texts, then its
    /// governing pages.
    fn layers(&self) -> Vec<(String, usize)> {
        let mut out = vec![(self.read.layer(), self.read.text.len())];
        for (layer, text) in &self.binding.governing {
            out.push((layer.clone(), text.len()));
        }
        out
    }

    /// Its text layers by name, for a reader.
    fn bodies(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        out.insert(self.read.layer(), self.read.text.clone());
        for (layer, text) in &self.binding.governing {
            out.insert(layer.clone(), text.to_string());
        }
        out
    }

    /// Zero-copy shared view of the listing's text and governing PDF pages for off-`"one-view"`
    /// async neural weighing (O(1) `Arc` clones instead of duplicating multi-page PDF strings).
    fn shared_bodies(&self) -> BTreeMap<String, Arc<str>> {
        let mut out = BTreeMap::new();
        out.insert(self.read.layer(), Arc::from(self.read.text.as_str()));
        for (layer, text) in &self.binding.governing {
            out.insert(layer.clone(), Arc::clone(text));
        }
        out
    }

    /// Each number its texts write, in order, as the span that writes it.
    fn slots(&self) -> Result<Vec<(String, ByteSpan)>, String> {
        let layer = self.read.layer();
        self.written
            .iter()
            .map(|(_, _, span)| Ok((layer.clone(), ByteSpan::new(span.start, span.end)?)))
            .collect()
    }

    fn offered(&self) -> BTreeMap<String, Port> {
        PortLayout::of(&self.written).offered()
    }

    /// The whole-page edge contains the entire bound program. Equality of readings therefore
    /// depends only on which slot references alias one another. Renaming the distinct spans
    /// preserves equality. Cache only the programs, never another listing's spans or scores.
    fn applicable(
        &self,
        pools: &BTreeMap<Arc<str>, Vec<(Program, usize)>>,
        cache: &mut Applicable,
    ) -> Result<Arc<Candidates>, String> {
        let Some(pool) = pools.get(&self.read.pool) else {
            return Ok(Arc::default());
        };
        let mut seen = BTreeMap::new();
        let aliases = self.written.iter().map(|(_, coordinate, span)| {
            let next = seen.len();
            let id = *seen.entry((span.start, span.end)).or_insert(next);
            match coordinate {
                Coordinate::Number(_) => Slot::Number(id),
                Coordinate::Word(_) => Slot::Word(id),
            }
        }).collect::<Vec<_>>();
        let by_slots = cache.entry(self.read.pool.clone()).or_default();
        if let Some(programs) = by_slots.get(&aliases) {
            return Ok(programs.clone());
        }
        let offered = self.offered();
        let leaves = crate::semantic::determination::leaves_over(&self.slots()?);
        let mut targets = BTreeSet::new();
        let mut programs = Vec::new();
        for (program, _) in pool {
            if !program.ports().iter().all(|port| offered.contains_key(*port)) {
                continue;
            }
            let target = crate::semantic::determination::program_target(program, &leaves)?;
            if targets.insert(target) {
                programs.push(program.clone());
            }
        }
        let candidates = Arc::new(Candidates {
            programs: programs.into(),
            uniform: std::sync::OnceLock::new(),
        });
        by_slots.insert(aliases, Arc::clone(&candidates));
        Ok(candidates)
    }

    /// A program's edges over its texts, where the program reads only what its texts write.
    fn edges(&self, program: &Graph) -> Result<Vec<TypedEdge>, String> {
        let layers = self.layers();
        let named: Vec<(&str, usize)> = layers.iter().map(|(l, n)| (l.as_str(), *n)).collect();
        program_edges(program, &named, &self.slots()?)
    }
}

fn parent_kind(pool: &str, parent: &str, scope: &str) -> String {
    if scope.is_empty() {
        format!("listings of {pool} under one {parent} read one observation")
    } else {
        format!("listings of {pool} ({scope}) under one {parent} read one observation")
    }
}

fn construction_kind(name: &str) -> String {
    format!("programs induced from the settled determinations of {name}")
}

fn tick_zero_kind(pool: &str) -> String {
    format!("tick-zero reading among the programs of {pool}")
}

/// Whether a program pays what a trial's determination paid.
fn pays(program: &Graph, trial: &Trial) -> bool {
    match program.evaluate(&trial.history) {
        Ok(awards) => awards == trial.awards,
        Err(_) => false,
    }
}

/// What weighs a listing's candidate readings: a versioned reader over its governing text.
pub trait Weigh {
    /// The reader's version, stated by every reading it weighs.
    fn version(&self) -> String;
    /// The reader's probability of each alternative, each a set of edges over `bodies` (text
    /// layers by name), in the alternatives' order.
    fn weigh(
        &self,
        bodies: &BTreeMap<String, String>,
        alternatives: &[Vec<TypedEdge>],
    ) -> Result<Vec<f32>, String>;
}

/// What one settlement teaches the reader: a choice among readings of a listing's governing
/// text, the record its texts were last declared at (`evidence`), the record of the
/// determination that settled which readings hold (`record`), every text layer the choice
/// reads, and the construction the listing is read under (`construction`): the sentence form
/// whose lessons a reader that has never seen it is scored on.
#[derive(Clone)]
pub struct Lesson {
    pub evidence: Mag,
    pub record: Mag,
    pub choice: GraphChoice,
    /// The programs the choice is between, in its order, each named by its digest: alternative
    /// `i` is program `i` read over the listing's texts, pared to what distinguishes it
    /// ([`Lesson::rendered`]).
    pub programs: Vec<Program>,
    /// The listing's pages the programs are read over, each with its length in bytes.
    pub layers: Vec<(String, usize)>,
    /// The span each of the listing's slots is written in.
    pub slots: Vec<(String, ByteSpan)>,
    pub bodies: BTreeMap<String, String>,
    pub construction: String,
}

impl Lesson {
    /// The choice among `programs`, each read over `layers` and `slots`, with the edges every
    /// alternative shares taken away: what a lesson's `choice` is, and what a set reads it back
    /// as from the programs it holds once.
    pub fn rendered(
        id: String,
        task: String,
        programs: &[Program],
        compatible: Vec<bool>,
        layers: &[(String, usize)],
        slots: &[(String, ByteSpan)],
    ) -> Result<GraphChoice, String> {
        let named: Vec<(&str, usize)> = layers.iter().map(|(l, n)| (l.as_str(), *n)).collect();
        let mut alternatives = Vec::with_capacity(programs.len());
        for p in programs {
            alternatives.push(program_edges(p, &named, slots)?);
        }
        GraphChoice {
            id,
            task,
            alternatives,
            compatible,
        }
        .distinguishing()
    }
}

/// What a lesson is read over beside its choice: its programs in the choice's order, the
/// listing's pages and slots they are read over, its text layers and its construction.
struct Taught {
    programs: Vec<Program>,
    layers: Vec<(String, usize)>,
    slots: Vec<(String, ByteSpan)>,
    bodies: BTreeMap<String, String>,
    construction: String,
}

/// The counts carried on a decision. Construction contributions move once
/// per changed construction in each transition, regardless of its member count.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct DecisionCensus {
    /// Exclusive receipt cut from which this fold booted (`0` for cut-0 folds).
    pub origin_cut: u64,
    /// Whether ended/closed/settled listings are evicted from the live hypergraph after their
    /// sufficient statistics are absorbed.
    pub evict_ended: bool,
    pub listings: usize,
    pub unread: BTreeMap<String, usize>,
    pub determinations: usize,
    pub trials: usize,
    pub untried: BTreeMap<String, usize>,
    pub constructions: usize,
    pub explained_constructions: usize,
    pub unexplained_constructions: BTreeMap<String, usize>,
    pub readings: usize,
    pub without_program: usize,
    pub unexplained: usize,
    pub refuted_kinds: usize,
    /// The cut after the last tick that moved the search.
    pub tick_frontier: u64,
}

fn reason_count(counts: &mut BTreeMap<String, usize>, reason: String, add: bool) {
    if add {
        *counts.entry(reason).or_default() += 1;
    } else {
        let count = counts.get_mut(&reason).expect("previously counted reason");
        *count -= 1;
        if *count == 0 {
            counts.remove(&reason);
        }
    }
}

fn set_reason<T: std::fmt::Debug + Eq>(
    reasons: &mut BTreeMap<ClaimId, T>,
    counts: &mut BTreeMap<String, usize>,
    claim: ClaimId,
    next: Option<T>,
) {
    if reasons.get(&claim) == next.as_ref() {
        return;
    }
    if let Some(old) = reasons.remove(&claim) {
        reason_count(counts, format!("{old:?}"), false);
    }
    if let Some(why) = next {
        reason_count(counts, format!("{why:?}"), true);
        reasons.insert(claim, why);
    }
}

impl DecisionCensus {
    fn account(&mut self, c: &Construction, add: bool) {
        super::publication::adjust(&mut self.trials, c.total_trials(), add);
        match (&c.space, &c.unexplained) {
            (Some(_), None) => super::publication::adjust(&mut self.explained_constructions, 1, add),
            (Some(_) | None, Some(why)) => {
                reason_count(&mut self.unexplained_constructions, why.clone(), add);
                super::publication::adjust(&mut self.unexplained, c.members.len(), add);
            }
            (None, None) => super::publication::adjust(&mut self.without_program, c.members.len(), add),
        }
    }
}

/// What the fold has read, by why: nothing is dropped silently.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LiveCensus {
    pub listings: usize,
    pub unread: BTreeMap<String, usize>,
    pub determinations: usize,
    pub trials: usize,
    pub untried: BTreeMap<String, usize>,
    pub revised_determinations: usize,
    pub constructions: usize,
    pub explained_constructions: usize,
    pub unexplained_constructions: BTreeMap<String, usize>,
    /// Listings read: as their declared program, or as their construction's induced programs.
    pub readings: usize,
    /// Listings read as the program their declared terms compile (certified).
    pub declared_readings: usize,
    /// Listings whose declared program a recorded settlement contradicted.
    pub contradicted: usize,
    /// Listings whose declared terms compile no program or lack a required trial input, by why.
    pub undeclared: BTreeMap<String, usize>,
    /// Listings read at tick zero among the programs their issuer pays by.
    pub tick_zero_readings: usize,
    /// Listings whose construction no determination has reached and none of whose issuer's
    /// programs reads their texts.
    pub without_candidates: usize,
    /// Readings between two or more programs the reader weighed.
    pub weighed_readings: usize,
    /// Readings between two or more programs with no reader to weigh them: each program at
    /// one equal weight.
    pub unweighed_readings: usize,
    /// Pages of governing documents the listings read beside their declared texts.
    pub governing_pages: usize,
    /// Governing documents the view holds whose bytes yield no text, by why.
    pub unreadable_governing: BTreeMap<String, usize>,
    /// For each issuer, the settled listings once read at tick zero among its programs, and
    /// how many settled on an award none of those programs pays.
    pub tick_zero_settled: BTreeMap<String, (u64, u64)>,
    /// Lessons taught, by task.
    pub lessons: BTreeMap<String, usize>,
    /// Listings that declare legs, and those of them stated as a function of their legs.
    pub combinations: usize,
    pub combination_factors: usize,
    /// Listings whose construction no determination has reached yet.
    pub without_program: usize,
    /// Listings whose construction's determinations no program of the search language explains.
    pub unexplained: usize,
    /// Kinds of agreement (per issuer) refuted by a settled pair stating two values.
    pub refuted_kinds: usize,
    /// The search for each listing's fixing: the series tracked and what its groups' trials left.
    pub observed: ObservedCensus,
    /// Declared texts held unaligned to their family, past the alignment bound: each names its
    /// listing's observation alone.
    pub unaligned_texts: usize,
}

struct ScopeGroup {
    context: Terms,
    members: BTreeSet<ClaimId>,
}

impl ScopeGroup {
    /// The canonical context is sorted by name with exactly one value per
    /// name after all overrides. Only the predicate's own terms are inputs.
    fn projected(&self, scope: &view::TermScope) -> BTreeMap<String, String> {
        scope.when.iter().filter_map(|condition| {
            let Ok(slot) = self.context.binary_search_by(|field| field.0.cmp(&condition.term)) else { return None };
            Some(self.context[slot].as_ref().clone())
        }).collect()
    }
}

struct ScopeMembership {
    code: String,
    group: usize,
}

/// One index per agreement registry. All members with exactly the same
/// symbolic scope share its reverse postings. Keep the actual listing_code
/// value separately because a symbolic parameter can override the default.
#[derive(Default)]
struct ScopeIndex {
    fields: Postings,
    // In reverse declaration order, before overrides. A shared inherited
    // suffix can survive any revision to the native prefix.
    ordered: Vec<Symbol>,
    codes: BTreeMap<String, BTreeSet<ClaimId>>,
    memberships: BTreeMap<ClaimId, ScopeMembership>,
    identifiers: HashMap<Terms, usize>,
    groups: BTreeMap<usize, ScopeGroup>,
    next: usize,
}

impl ScopeIndex {
    fn record(&mut self, claim: ClaimId, default_code: &str, listing: &Listing) {
        let mut count = 0;
        for (name, value) in view::terms::symbolic_fields(listing).rev() {
            let i = count;
            count += 1;
            if self.ordered.get(i).is_some_and(|prior| prior.0 == name && prior.1 == value) {
                continue;
            }
            let pair = symbol(&self.fields, (name.into_owned(), value.into_owned()));
            if let Some(slot) = self.ordered.get_mut(i) {
                *slot = pair;
            } else {
                self.ordered.push(pair);
            }
        }
        self.ordered.truncate(count);
        // Stable sort of reversed occurrences puts the last assignment
        // first. Dedup keeps that assignment, even for listing_code.
        let mut context = self.ordered.clone();
        context.sort_by(|a, b| a.0.cmp(&b.0));
        context.dedup_by(|a, b| a.0 == b.0);
        let code = match context.binary_search_by(|field| field.0.as_str().cmp("listing_code")) {
            Ok(slot) => context.remove(slot).1.clone(),
            Err(_) => default_code.to_owned(),
        };
        let context: Terms = context.into();
        if let Some(previous) = self.memberships.get(&claim) {
            if previous.code == code && self.groups[&previous.group].context == context {
                return;
            }
            if let Some(group) = self.groups.get_mut(&previous.group) {
                group.members.remove(&claim);
                if group.members.is_empty() {
                    self.identifiers.remove(&group.context);
                    for field in group.context.iter() {
                        if let Some(ids) = self.fields.get_mut(field) {
                            ids.remove(&previous.group);
                            if ids.is_empty() {
                                self.fields.remove(field);
                            }
                        }
                    }
                    self.groups.remove(&previous.group);
                }
            }
            if let Some(members) = self.codes.get_mut(&previous.code) {
                members.remove(&claim);
                if members.is_empty() {
                    self.codes.remove(&previous.code);
                }
            }
        }
        let id = *self.identifiers.entry(context).or_insert_with_key(|context| {
            let id = self.next;
            self.next += 1;
            for field in context.iter() {
                self.fields.entry(Arc::clone(field)).or_default().insert(id);
            }
            self.groups.insert(id, ScopeGroup {
                context: Arc::clone(context),
                members: BTreeSet::new(),
            });
            id
        });
        self.groups.get_mut(&id).expect("indexed scope").members.insert(claim);
        self.codes.entry(code.clone()).or_default().insert(claim);
        self.memberships.insert(claim, ScopeMembership { code, group: id });
    }

    fn remove(&mut self, claim: ClaimId) {
        let Some(previous) = self.memberships.remove(&claim) else {
            return;
        };
        if let Some(group) = self.groups.get_mut(&previous.group) {
            group.members.remove(&claim);
            if group.members.is_empty() {
                self.identifiers.remove(&group.context);
                for field in group.context.iter() {
                    if let Some(ids) = self.fields.get_mut(field) {
                        ids.remove(&previous.group);
                        if ids.is_empty() {
                            self.fields.remove(field);
                        }
                    }
                }
                self.groups.remove(&previous.group);
            }
        }
        if let Some(members) = self.codes.get_mut(&previous.code) {
            members.remove(&claim);
            if members.is_empty() {
                self.codes.remove(&previous.code);
            }
        }
    }

    fn matching(&self, scope: &view::TermScope, affected: &mut BTreeSet<ClaimId>) {
        if let Some(code) = scope.when.iter().find(|c| c.term == "listing_code") {
            for value in &code.values {
                for &claim in self.codes.get(value).into_iter().flatten() {
                    let member = &self.memberships[&claim];
                    let mut context = self.groups[&member.group].projected(scope);
                    context.insert(code.term.clone(), member.code.clone());
                    if view::terms::scope_specificity(scope, None, &context).is_some() {
                        affected.insert(claim);
                    }
                }
            }
            return;
        }
        let smallest = scope.when.iter().min_by_key(|condition| {
            condition.values.iter().filter_map(|value| {
                self.fields.get(&(condition.term.clone(), value.clone())).map(BTreeSet::len)
            }).sum::<usize>()
        });
        let Some(condition) = smallest else {
            if scope.role.is_none() {
                affected.extend(self.memberships.keys().copied());
            }
            return;
        };
        for value in &condition.values {
            let field = (condition.term.clone(), value.clone());
            for id in self.fields.get(&field).into_iter().flatten() {
                let group = &self.groups[id];
                if view::terms::scope_specificity(scope, None, &group.projected(scope)).is_some() {
                    affected.extend(group.members.iter().copied());
                }
            }
        }
    }
}

/// Receipt-clock boundaries of contract specifications and product schedules.
/// A clock correction can cross the same boundary in either direction.
#[derive(Default)]
pub struct TermClock {
    at: Option<u64>,
    boundaries: BTreeMap<u64, BTreeSet<(String, String)>>,
    scopes: BTreeMap<(String, String), (view::TermScope, Vec<u64>)>,
}

impl TermClock {
    /// Restore the receipt clock and its forward and reverse crossings from
    /// the same effective term records used by the authoritative reader.
    pub fn at(view: &View) -> Self {
        let mut clock = Self {
            at: view.last_stamp().map(|stamp| stamp.wall_ns),
            ..Self::default()
        };
        for term in view.venue_terms().values() {
            clock.declare(term);
        }
        clock
    }

    pub fn crosses(&self, now: u64) -> bool {
        self.crossed(now).next().is_some()
    }

    fn crossed(&self, now: u64) -> impl Iterator<Item = &(String, String)> {
        use std::ops::Bound::{Excluded, Included};
        let before = match self.at {
            Some(at) => at,
            None => now,
        };
        self.boundaries.range((Excluded(before.min(now)), Included(before.max(now))))
            .flat_map(|(_, ids)| ids)
    }

    fn advance(&mut self, now: u64) -> Vec<(String, view::TermScope)> {
        let scopes = self.crossed(now).filter_map(|id| {
            self.scopes.get(id).map(|(scope, _)| (id.0.clone(), scope.clone()))
        }).collect();
        self.at = Some(now);
        scopes
    }

    fn declare(&mut self, term: &view::VenueTermRecord) -> Vec<(String, view::TermScope)> {
        let id = (term.origin.clone(), term.id.clone());
        let mut affected = Vec::new();
        if let Some((old, times)) = self.scopes.remove(&id) {
            for time in times {
                if let Some(ids) = self.boundaries.get_mut(&time) {
                    ids.remove(&id);
                    if ids.is_empty() {
                        self.boundaries.remove(&time);
                    }
                }
            }
            affected.push((term.origin.clone(), old));
        }
        if matches!(term.rule, view::terms::VenueTermRule::ContractSpec(_) | view::terms::VenueTermRule::TradingClose { .. }) {
            let mut times = Vec::new();
            for instant in term.effective_from.iter().chain(&term.effective_until) {
                // A boundary outside the range of tape stamps can never be crossed.
                let Some(ns) = super::observed::int_i128(instant.ticks_ns()) else { continue };
                let Ok(time) = u64::try_from(ns) else { continue };
                self.boundaries.entry(time).or_default().insert(id.clone());
                times.push(time);
            }
            affected.push((term.origin.clone(), term.scope.clone()));
            self.scopes.insert(id, (term.scope.clone(), times));
        }
        affected
    }

    /// Track boundaries on the fast receipt cursor, even when the semantic
    /// reader still has earlier declarations to consume.
    pub fn receipt(&mut self, now: u64, events: &[Event]) -> bool {
        let changed = self.crosses(now);
        self.at = Some(now);
        for event in events {
            if let Event::VenueTermDeclared(term) = event {
                self.declare(term);
            }
        }
        changed
    }

    /// Track boundaries on the fast receipt cursor and return whether a boundary was crossed
    /// together with every affected `(origin, TermScope)` (both crossed boundaries and any
    /// declared/superseded `ContractSpec` or `TradingClose` terms).
    pub fn receipt_scopes(&mut self, now: u64, events: &[Event]) -> (bool, Vec<(String, view::TermScope)>) {
        let mut scopes = self.advance(now);
        let crossed = !scopes.is_empty();
        for event in events {
            if let Event::VenueTermDeclared(term) = event {
                scopes.extend(self.declare(term));
            }
        }
        (crossed, scopes)
    }
}

/// The publication consumed by the current readers of one source. A failed blob
/// read needs another attempt even if the publisher serves the same edition.
struct Readers {
    resolution: SourceResolution,
    retry: bool,
    claims: BTreeSet<ClaimId>,
}

type ParentValueCounts = (u64, BTreeMap<String, u64>);
type FixingAnchor = (Arc<str>, Arc<WallAuthority>);
type FixingCache = HashMap<ClaimId, Option<FixingAnchor>>;

/// System One's fold: the hypergraph of every listing's reading, kept current per receipt.
/// Queued off-`"one-view"` multi-program weighing job `(cache_key, shared_bodies, alternatives)`.
pub type PendingLiveWeigh = (String, BTreeMap<String, Arc<str>>, Vec<Vec<TypedEdge>>);

/// Queued off-`"one-view"` unseen governing document `(digest, [(1-based page, layer_hex, text)])`,
/// reusing already-extracted `Arc<str>` pages so `"one-view-s1-reader"` never re-runs `pdf_extract`
/// and yields round-robin after every single page.
pub type PendingLiveDoc = ([u8; 32], Vec<(usize, String, Arc<str>)>);

pub struct SystemOne {
    /// Exclusive receipt cut from which this fold booted via [`Self::boot_from_view`] (`0` for cut-0 folds).
    origin_cut: u64,
    /// When true, ended/closed/settled listings absorb their sufficient statistics (trials,
    /// fixing observations, sibling counts, family witnesses) and retract their live clauses
    /// from `CredalEGraph` and `LoweredJointRelation`.
    evict_ended: bool,
    /// Claims whose listings have ended (`Event::ends` / `View::is_ended`) and whose live
    /// clauses are retracted when `evict_ended` is enabled.
    ended: BTreeSet<ClaimId>,
    /// Claims whose ended listings have been fully purged from per-listing maps (`listings`,
    /// `aligned`, `scope_index`, `observed`, etc.) after absorbing their sufficient statistics.
    purged: BTreeSet<ClaimId>,
    pub(super) receipts: usize,
    /// The cut after the last transition whose tick moved the search: what follows it, up to
    /// any other change, publishes the same.
    tick_frontier: u64,
    pub(super) declarations: super::egraph::Work,
    pub(super) construction_search: super::egraph::Work,
    pub(super) text_keys: super::egraph::Work,
    version: String,
    claims: ClaimTable,
    strings: StringInterner,
    graph: CredalEGraph,
    term_clock: TermClock,
    scope_index: BTreeMap<String, ScopeIndex>,
    listings: BTreeMap<ClaimId, Listed>,
    unread: BTreeMap<ClaimId, Unread>,
    // Inheritance follows even shadowed links. These extra edges invalidate
    // terms without making the ancestor a sibling grouping for inference.
    hidden: BTreeMap<ClaimId, Ancestors>,
    cohorts: BTreeMap<Ancestors, BTreeSet<ClaimId>>,
    inheritors: BTreeMap<view::Key, BTreeSet<Ancestors>>,
    constructions: BTreeMap<Label, Construction>,
    decision: DecisionCensus,
    recount: BTreeSet<Label>,
    authority_counts: BTreeMap<String, (u64, u64)>,
    /// The listings whose governing text is each clause.
    by_clause: BTreeMap<ClauseId, BTreeSet<ClaimId>>,
    combinations_by_leg: BTreeMap<ClaimId, BTreeSet<ClaimId>>,
    /// Every declared text, filed in its family: one text of the listings of one form.
    aligned: Families<TextFamily, ClaimId, usize, usize>,
    /// Without a strike, all slots name the observation. If all pairs
    /// are provably alignable, every member therefore retains every byte.
    whole_text: BTreeMap<TextFamily, BTreeSet<ClaimId>>,
    /// Every parameter name a listing has declared a value under, by the id its families key
    /// pairings by ([`intern`]).
    names: BTreeMap<String, usize>,
    /// Every value a listing has declared, by the id its families pair ([`intern`]).
    values: BTreeMap<Vec<Declared>, usize>,
    scalar_run: Option<ScalarRun>,
    /// For each text family, which of its slots name what its listings observe.
    observing: BTreeMap<TextFamily, Vec<bool>>,
    /// The listings under each agreement.
    under: BTreeMap<Parent, BTreeSet<ClaimId>>,
    /// The first listing read of each verbatim observation and under each (issuer, agreement).
    verbatim: BTreeMap<Arc<str>, ClaimId>,
    /// The first listing read on each fixing.
    fixed_on: BTreeMap<Arc<str>, ClaimId>,
    fixing_of: BTreeMap<ClaimId, Arc<str>>,
    /// Pre-rounding base statistic key and evaluation span for each indexed fixing key, enabling
    /// O(1) cross-horizon `SemanticWall` (`x0 >= x1`) lookup across all venues.
    fixing_spans: BTreeMap<Arc<str>, (Vec<u8>, FixingSpan)>,
    /// Distinct fixing keys sharing one pre-rounding base statistic `(series, trailing_mean params)`.
    fixing_by_base: BTreeMap<Vec<u8>, BTreeSet<Arc<str>>>,
    /// The authority each listing's fixing last carried when its edges were stated: a change
    /// (such as a borrowed-window family gaining a separating settlement and promoting from
    /// `Inferred` to `Compiled`) detaches the anchor so every peer listing on that fixing restates
    /// its `CoordinateUnify` edge immediately.
    fixing_basis: BTreeMap<ClaimId, Arc<WallAuthority>>,
    /// Claims whose fixing or fixing authority may have changed since `restate` last inspected them.
    fixing_dirty: HashSet<ClaimId>,
    /// The verbatim observation each listing was last read with: a change to one of its families
    /// restates it only where it moves that.
    verbatim_of: BTreeMap<ClaimId, Arc<str>>,
    /// What each of those observations was computed from beyond the listing's fixed texts
    /// ([`SystemOne::verbatim_signature`]): a realignment that leaves it as it was moves nothing.
    verbatim_signed: BTreeMap<ClaimId, SignedText>,
    anchors: BTreeMap<ScopedParent, ClaimId>,
    /// For each issuer, parent registry, and ancestor+source scope: settled sibling pairs under
    /// one parent, and how many stated two values.
    counts: BTreeMap<ParentKind, (u64, u64)>,
    changed_trials: BTreeSet<String>,
    // A learned fixing is stated beside the graph. Its authority can
    // change even when a lone claim has no unification edge to update.
    changed_terms: BTreeSet<ClaimId>,
    changed_parents: BTreeSet<ParentKind>,
    changed_pools: BTreeSet<Arc<str>>,
    /// Under each `(issuer, parent, scope)`: how many of its listings are settled, and how many
    /// stated each value.
    stated_under: BTreeMap<ScopedParent, ParentValueCounts>,
    /// The listings of each `(issuer, parent registry, scope)`, so a kind refuted or newly
    /// supported restates its unifications.
    kinds: BTreeMap<ParentKind, BTreeSet<ClaimId>>,
    untried: BTreeMap<ClaimId, Untried>,
    /// Each family's active pairings and independent outcome names.
    families: HashMap<FamilyKey, Family>,
    /// The declared path's compiler: each listing's terms as the desk compiles them.
    compiler: Compiler,
    /// Why a listing's declared terms compile it no program.
    undeclared: BTreeMap<ClaimId, Arc<str>>,
    /// The reader that weighs readings between two or more programs, where there is one.
    reader: Option<Box<dyn Weigh + Send>>,
    /// The reader's weights, by the layers read and the alternatives weighed.
    weighed: BTreeMap<String, Vec<Q>>,
    /// The constructions of each issuer.
    pools: BTreeMap<Arc<str>, BTreeSet<Label>>,
    /// Every distinct program each issuer pays by, with how many of its constructions hold it:
    /// kept as constructions' programs change, never recounted from them.
    pool_programs: BTreeMap<Arc<str>, Vec<(Program, usize)>>,
    /// Issuers whose ordered alternatives may have changed in this receipt.
    /// The pre-receipt order matters when two programs bind to one target.
    prior_pools: BTreeMap<Arc<str>, Vec<Program>>,
    /// Distinct readable issuer programs for each slot alias pattern, in pool order.
    applicable: Applicable,
    /// Every program the fold holds, each in one allocation however many readings, pools,
    /// constructions and listings name it.
    programs: Programs,
    /// The pages of each governing document version the view holds, by digest: each page's
    /// layer name and text.
    pages: BTreeMap<[u8; 32], Vec<(String, Arc<str>)>>,
    pub(super) documents: Index,
    /// Failures are scoped to one digest and retried on its next publication.
    unreadable_governing: BTreeMap<[u8; 32], String>,
    /// The tape's blob read, for the governing bodies the view retains by digest.
    bodies: Option<crate::corpus::Bodies>,
    /// The listings that name each governing document.
    naming: BTreeMap<(String, String), Readers>,
    /// The programs each listing was read as at tick zero, among its issuer's, before anything
    /// settled it.
    at_tick_zero: BTreeMap<ClaimId, Arc<[Program]>>,
    /// For each issuer: settled listings once read at tick zero, and how many settled on an
    /// award none of the programs they were read as pays.
    tick_zero: BTreeMap<Arc<str>, (u64, u64)>,
    /// How each listing is read now: at tick zero among its issuer's programs, and whether a
    /// reader weighed it.
    reading_kind: BTreeMap<ClaimId, (bool, Option<bool>)>,
    /// Listings read at tick zero none of whose issuer's programs reads their texts.
    without_candidates: BTreeSet<ClaimId>,
    /// Lessons not yet taken, kept only for a consumer that takes them (`keeping`), how many
    /// each task has taught, and the determinations taught.
    lessons: Vec<(view::Key, Lesson)>,
    keeping: bool,
    taught: BTreeMap<String, usize>,
    taught_records: BTreeSet<(ClaimId, Record)>,
    /// While a transition's events fold together: the clauses to restate once at its end.
    deferred: Option<PendingRestatement>,
    /// While a transition's events fold together: the constructions whose `VersionSpace` received
    /// in-place retractions or literal/source updates and need one `sync()` pass at batch end.
    dirty_spaces: Option<BTreeSet<String>>,
    /// The published series the tape carries, and the fixing each listing's recorded values
    /// reproduce.
    pub(super) observed: Observed,
    /// Open-universe cross-venue candidate discovery index and empirical settlement-pair calibrator.
    cross_venue: CrossVenueIndex,
    /// Pure data-driven live cross-oracle empirical basis tracker.
    oracle_basis: OracleBasisTracker,
    /// Active claims referencing each governing document digest (for instant async live-read rebinding).
    doc_dependents: BTreeMap<[u8; 32], BTreeSet<ClaimId>>,
    /// Active claims referencing each inline governing text digest.
    inline_dependents: BTreeMap<[u8; 32], BTreeSet<ClaimId>>,
    /// Active claims awaiting each asynchronous multi-program weighing key.
    weigh_dependents: BTreeMap<String, BTreeSet<ClaimId>>,
    /// Document digests already queued for live zero-decode reading (prevents redundant blob reads).
    queued_live_docs: BTreeSet<[u8; 32]>,
    /// Inline text digests already queued for live zero-decode classification.
    queued_live_inlines: BTreeSet<[u8; 32]>,
    /// Program-weighing keys already queued for async GLiNER2.5 scoring.
    queued_live_weighs: BTreeSet<String>,
    /// Unseen governing documents awaiting async zero-decode GLiNER2.5 extraction off `"one-view"`.
    pending_live_docs: Vec<PendingLiveDoc>,
    /// Unseen inline texts awaiting async zero-decode canonical partition classification.
    pending_live_inlines: Vec<([u8; 32], String)>,
    /// Competing multi-program readings awaiting async off-`"one-view"` GLiNER2.5 weighing.
    pending_live_weighs: Vec<PendingLiveWeigh>,
    /// Last `(text_sha256, settled_flag)` enqueued per claim to prevent duplicate DeBERTa passes
    /// when unrelated listing parameters update.
    indexed_cross_venue_text: BTreeMap<ClaimId, ([u8; 32], bool)>,
    /// Active and settled listings `(claim, text, settled)` queued for dense-embedding cross-venue
    /// discovery on `"one-view-s1-reader"`.
    pending_cross_venue_listings: Vec<(ClaimKey, String, bool)>,
    /// Ended listings removed from the dense-embedding bank on `"one-view-s1-reader"`.
    pending_cross_venue_removals: Vec<ClaimKey>,
    /// Reader version string when async off-`"one-view"` weighing is active.
    live_weigh_version: Option<String>,
    /// Active point-fixed claims indexed by `(publisher_series, settlement_instant_ns)` for O(1)
    /// cross-oracle basis `SemanticWall` emission.
    fixed_by_series_instant: BTreeMap<(PublisherSeries, i128), BTreeSet<ClaimId>>,
    /// Reverse lookup `claim -> (publisher_series, settlement_instant_ns)` for clean eviction/updates.
    claim_series_instant: BTreeMap<ClaimId, (PublisherSeries, i128)>,
    /// Empirical authority kind names whose `(pairs, disagreements)` changed since last publication.
    changed_authority_kinds: BTreeSet<String>,
}

/// Declared field, text parameter and numeral position within that text.
type Place = (String, String, usize);
type Numbers = Vec<(Place, Declared)>;

/// Count a pair in or out. Empty entries disappear on withdrawal, including the last witness
/// for a coordinate. The key of an exact numeral pair is just its value: both sides are equal.
fn count<K: Ord>(counts: &mut BTreeMap<K, usize>, key: K, add: bool) {
    if add {
        *counts.entry(key).or_default() += 1;
    } else {
        let n = counts.get_mut(&key).expect("a departing member contributed its pair");
        *n -= 1;
        if *n == 0 {
            counts.remove(&key);
        }
    }
}

/// A field value witnesses a place only if every declaration of that value writes
/// it there. This excludes coincidences such as an exchange index equal to a date.
/// Other values still witness the place even if this value has a counterexample.
#[derive(Default)]
struct Occurrences {
    declarations: usize,
    written: BTreeMap<Place, usize>,
}

impl Occurrences {
    fn witnesses(&self) -> impl Iterator<Item = &Place> {
        self.written.iter().filter_map(|(place, n)| (*n == self.declarations).then_some(place))
    }
}

#[derive(Default)]
struct Family {
    terms: Terms,
    /// Only the public family census requests a contiguous owned string slice.
    census_terms: std::sync::OnceLock<Vec<(String, String)>>,
    /// The last declaration's exact ordered vector, including duplicates.
    /// Siblings frequently inherit thousands of identical coordinates.
    scalars: Option<Scalars>,
    /// The label includes every categorical term, potentially thousands.
    /// Within this exact family only the ordered coordinate names vary.
    labels: BTreeMap<Vec<String>, Arc<String>>,
    members: BTreeSet<ClaimId>,
    // A single distinct value cannot witness two pairs. When a second appears,
    // build the full witness counts once, including earlier counterexamples.
    // The first vector itself is the witness until a distinct vector arrives.
    first: Option<BTreeMap<String, Q>>,
    varying: BTreeSet<String>,
    pairs: BTreeMap<(String, Declared), Occurrences>,
    support: BTreeMap<Place, usize>,
    places: BTreeSet<Place>,
    /// At each tuple of written numbers, the outcome names stated there.
    outcomes: BTreeMap<(String, Numbers), BTreeMap<Arc<str>, usize>>,
    /// Independent variation applies where the same places write the numbers. A field
    /// name alone can be shared by a price ladder and a team's winning margin.
    words: BTreeMap<(String, Vec<Place>), usize>,
}

impl Family {
    fn written(&self, read: &Read) -> Vec<Written> {
        let numbers = read.numbers(&self.places);
        let mut written: Vec<Written> = numbers.iter()
            .map(|(place, q, span)| (place.0.clone(), Coordinate::Number((*q).clone()), (*span).clone()))
            .collect();
        if let Some((name, word, span)) = read.outcome() {
            let layout = numbers.into_iter().map(|(place, _, _)| place).collect();
            if self.words.contains_key(&(name.to_owned(), layout)) {
                written.push((name.to_owned(), Coordinate::Word(word.clone()), span));
            }
        }
        written
    }

    fn outcome(&mut self, read: &Read, add: bool) {
        let Some((name, word, _)) = read.outcome() else { return };
        let numbers: Numbers = read.numbers(&self.places).into_iter()
            .map(|(place, q, _)| (place, Declared::Number(q.clone())))
            .collect();
        let key = (name.to_owned(), numbers);
        let words = self.outcomes.entry(key.clone()).or_default();
        let varied = words.len() > 1;
        count(words, word.clone(), add);
        if varied != (words.len() > 1) {
            let layout = key.1.iter().map(|(field, _)| field.clone()).collect();
            count(&mut self.words, (name.to_owned(), layout), add);
        }
        if words.is_empty() {
            self.outcomes.remove(&key);
        }
    }

    /// A place needs two distinct pairs. If the numeric layout moves, regroup words once
    /// against the new tuples, using the declarations held even for retired siblings.
    fn tally(&mut self, read: &Read, add: bool, listings: &BTreeMap<ClaimId, Listed>) -> bool {
        let before: Vec<_> = self.words.keys().cloned().collect();
        let mut activate = BTreeSet::new();
        if add && !self.scalars.as_ref().is_some_and(|last| Arc::ptr_eq(last, &read.scalars)) {
            if let Some(last) = self.scalars.replace(Arc::clone(&read.scalars)) {
                let first = self.first.get_or_insert_with(|| last.iter().cloned().collect());
                for (name, value) in read.scalars.iter() {
                    if self.varying.contains(name) {
                        continue;
                    }
                    if let Some(prior) = first.get(name) {
                        if prior != value {
                            activate.insert(name.clone());
                        }
                    } else {
                        first.insert(name.clone(), value.clone());
                    }
                }
            } else {
                // Stable name order puts all repeats together. Every unequal
                // run already activates its field on the first declaration.
                for pair in read.scalars.windows(2) {
                    if pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1 {
                        activate.insert(pair[0].0.clone());
                    }
                }
            }
        }
        let mut affected = BTreeSet::new();
        if !activate.is_empty() {
            for claim in &self.members {
                Self::witness(&listings[claim].read, true, &activate, &mut self.pairs, &mut self.support, &mut affected);
            }
            self.varying.extend(activate);
        }
        Self::witness(read, add, &self.varying, &mut self.pairs, &mut self.support, &mut affected);
        let mut moved = false;
        for place in affected {
            if self.support.get(&place).is_some_and(|n| *n > 1) {
                moved |= self.places.insert(place);
            } else {
                moved |= self.places.remove(&place);
            }
        }
        if moved {
            self.outcomes.clear();
            self.words.clear();
            for claim in self.members.clone() {
                self.outcome(&listings[&claim].read, true);
            }
        }
        if add || !moved {
            self.outcome(read, add);
        }
        moved || self.words.keys().ne(before.iter())
    }

    fn witness(
        read: &Read, add: bool, fields: &BTreeSet<String>,
        pairs_by_value: &mut BTreeMap<(String, Declared), Occurrences>,
        support: &mut BTreeMap<Place, usize>, affected: &mut BTreeSet<Place>,
    ) {
        if fields.is_empty() {
            return;
        }
        let mut matches = BTreeMap::<_, BTreeSet<Place>>::new();
        let mut scalars = Vec::new();
        for (name, value) in read.scalars.iter() {
            if fields.contains(name) {
                matches.entry((name.clone(), Declared::Number(value.clone()))).or_default();
                scalars.push((name.as_str(), value));
            }
        }
        for (place, value, _) in read.matches(&scalars) {
            matches.entry((place.0.clone(), Declared::Number(value.clone()))).or_default().insert(place);
        }
        for (key, places) in matches {
            let pairs = pairs_by_value.entry(key.clone()).or_default();
            for place in pairs.witnesses() {
                affected.insert(place.clone());
                count(support, place.clone(), false);
            }
            if add {
                pairs.declarations += 1;
            } else {
                pairs.declarations -= 1;
            }
            for place in places {
                count(&mut pairs.written, place, add);
            }
            for place in pairs.witnesses() {
                affected.insert(place.clone());
                count(support, place.clone(), true);
            }
            if pairs.declarations == 0 {
                pairs_by_value.remove(&key);
            }
        }
    }
}

impl SystemOne {
    /// A fold whose statements name `version`: the compiler and reader that state them.
    pub fn new(version: &str) -> Result<Self, String> {
        if version.is_empty() {
            return Err("System One stated by no version".into());
        }
        Ok(Self {
            version: version.to_owned(),
            claims: ClaimTable::default(),
            strings: StringInterner::default(),
            origin_cut: 0,
            evict_ended: false,
            ended: BTreeSet::new(),
            purged: BTreeSet::new(),
            receipts: 0,
            tick_frontier: 0,
            declarations: Default::default(),
            construction_search: Default::default(),
            text_keys: Default::default(),
            term_clock: TermClock::default(),
            scope_index: BTreeMap::new(),
            graph: CredalEGraph::default(),
            listings: BTreeMap::new(),
            unread: BTreeMap::new(),
            hidden: BTreeMap::new(),
            cohorts: BTreeMap::new(),
            inheritors: BTreeMap::new(),
            constructions: BTreeMap::new(),
            decision: DecisionCensus::default(),
            recount: BTreeSet::new(),
            authority_counts: BTreeMap::new(),
            by_clause: BTreeMap::new(),
            combinations_by_leg: BTreeMap::new(),
            aligned: Families::new(ALIGNMENT_CELLS),
            whole_text: BTreeMap::new(),
            values: BTreeMap::new(),
            scalar_run: None,
            names: BTreeMap::new(),
            observing: BTreeMap::new(),
            under: BTreeMap::new(),
            verbatim: BTreeMap::new(),
            fixed_on: BTreeMap::new(),
            fixing_of: BTreeMap::new(),
            fixing_spans: BTreeMap::new(),
            fixing_by_base: BTreeMap::new(),
            fixing_basis: BTreeMap::new(),
            fixing_dirty: HashSet::new(),
            verbatim_of: BTreeMap::new(),
            verbatim_signed: BTreeMap::new(),
            anchors: BTreeMap::new(),
            counts: BTreeMap::new(),
            changed_trials: BTreeSet::new(),
            changed_terms: BTreeSet::new(),
            changed_parents: BTreeSet::new(),
            changed_pools: BTreeSet::new(),
            stated_under: BTreeMap::new(),
            kinds: BTreeMap::new(),
            untried: BTreeMap::new(),
            families: HashMap::new(),
            compiler: Compiler::default(),
            undeclared: BTreeMap::new(),
            reader: None,
            weighed: BTreeMap::new(),
            pools: BTreeMap::new(),
            pool_programs: BTreeMap::new(),
            prior_pools: BTreeMap::new(),
            applicable: BTreeMap::new(),
            programs: Programs::default(),
            pages: BTreeMap::new(),
            documents: Index::default(),
            unreadable_governing: BTreeMap::new(),
            bodies: None,
            naming: BTreeMap::new(),
            at_tick_zero: BTreeMap::new(),
            tick_zero: BTreeMap::new(),
            reading_kind: BTreeMap::new(),
            without_candidates: BTreeSet::new(),
            lessons: Vec::new(),
            keeping: false,
            taught: BTreeMap::new(),
            taught_records: BTreeSet::new(),
            deferred: None,
            dirty_spaces: None,
            observed: Observed::default(),
            cross_venue: CrossVenueIndex::default(),
            oracle_basis: OracleBasisTracker::default(),
            doc_dependents: BTreeMap::new(),
            inline_dependents: BTreeMap::new(),
            weigh_dependents: BTreeMap::new(),
            queued_live_docs: BTreeSet::new(),
            queued_live_inlines: BTreeSet::new(),
            queued_live_weighs: BTreeSet::new(),
            pending_live_docs: Vec::new(),
            pending_live_inlines: Vec::new(),
            pending_live_weighs: Vec::new(),
            indexed_cross_venue_text: BTreeMap::new(),
            pending_cross_venue_listings: Vec::new(),
            pending_cross_venue_removals: Vec::new(),
            live_weigh_version: None,
            fixed_by_series_instant: BTreeMap::new(),
            claim_series_instant: BTreeMap::new(),
            changed_authority_kinds: BTreeSet::new(),
        })
    }

    /// The same fold, with `reader` weighing every reading between two or more programs.
    pub fn with_reader(mut self, reader: Box<dyn Weigh + Send>) -> Self {
        self.reader = Some(reader);
        self.weighed.clear();
        self
    }

    /// Enable asynchronous off-`"one-view"` zero-decode reading for unseen governing documents,
    /// inline texts, multi-program weighing, and dense-embedding cross-venue discovery
    /// (`ACCEPTANCE.md` B3/D2–D4).
    pub fn enable_live_reading(&mut self, reader_version: String) {
        self.documents.enable_live_reading();
        self.live_weigh_version = Some(reader_version);
    }

    /// Drain unseen governing documents queued for asynchronous zero-decode GLiNER2.5 extraction.
    pub fn take_pending_live_docs(&mut self) -> Vec<PendingLiveDoc> {
        std::mem::take(&mut self.pending_live_docs)
    }

    /// Drain unseen inline governing texts queued for asynchronous canonical partition scoring.
    pub fn take_pending_live_inlines(&mut self) -> Vec<([u8; 32], String)> {
        std::mem::take(&mut self.pending_live_inlines)
    }

    /// Drain competing multi-program weighing jobs queued for async off-`"one-view"` scoring.
    pub fn take_pending_live_weighs(&mut self) -> Vec<PendingLiveWeigh> {
        std::mem::take(&mut self.pending_live_weighs)
    }

    /// Drain active and settled listings queued for dense-embedding cross-venue discovery.
    pub fn take_pending_cross_venue_listings(&mut self) -> Vec<(ClaimKey, String, bool)> {
        std::mem::take(&mut self.pending_cross_venue_listings)
    }

    /// Drain ended listings to evict from the background dense-embedding bank.
    pub fn take_pending_cross_venue_removals(&mut self) -> Vec<ClaimKey> {
        std::mem::take(&mut self.pending_cross_venue_removals)
    }

    /// Install asynchronously computed GLiNER2.5 program weights and restate dependent claims.
    pub fn install_live_weigh(&mut self, key: String, probs: &[f32]) -> Result<bool, String> {
        let weights = exact_credal_weights(probs)?;
        if self.weighed.get(&key) == Some(&weights) {
            return Ok(false);
        }
        self.weighed.insert(key.clone(), weights);
        let mut touched = BTreeSet::new();
        for &cid in self.weigh_dependents.get(&key).into_iter().flatten() {
            if !(self.evict_ended && self.ended.contains(&cid)) {
                if let Some(listed) = self.listings.get(&cid) {
                    touched.insert(listed.read.clause()?);
                }
            }
        }
        if !touched.is_empty() {
            self.restate(&touched)?;
        }
        Ok(true)
    }

    /// Install a live-read governing document's verified [`DocumentProposals`] and immediately
    /// re-bind every active dependent listing in `O(|dependents|)`.
    pub fn install_live_document(
        &mut self,
        view: &View,
        proposals: Arc<DocumentProposals>,
    ) -> Result<bool, String> {
        let key = proposals.digest;
        if !self.documents.install_live_document(proposals) {
            return Ok(false);
        }
        let dependents: Vec<ClaimId> = self
            .doc_dependents
            .get(&key)
            .into_iter()
            .flatten()
            .copied()
            .filter(|cid| !(self.evict_ended && self.ended.contains(cid)))
            .collect();
        if dependents.is_empty() {
            return Ok(true);
        }
        self.batch(|one| {
            let mut resolver = view.listing_resolver();
            for cid in dependents {
                if let Some(agreement) = one.agreement_of(view, cid) {
                    one.declared(&mut resolver, &agreement, true)?;
                }
            }
            Ok(())
        })?;
        Ok(true)
    }

    /// Install a live-read inline text's canonical partition [`DocumentProposals`] and re-bind
    /// its active dependent listings in `O(|dependents|)`.
    pub fn install_live_inline(
        &mut self,
        view: &View,
        proposals: Arc<DocumentProposals>,
    ) -> Result<bool, String> {
        let key = proposals.digest;
        if !self.documents.install_live_inline(proposals) {
            return Ok(false);
        }
        let dependents: Vec<ClaimId> = self
            .inline_dependents
            .get(&key)
            .into_iter()
            .flatten()
            .copied()
            .filter(|cid| !(self.evict_ended && self.ended.contains(cid)))
            .collect();
        if dependents.is_empty() {
            return Ok(true);
        }
        self.batch(|one| {
            let mut resolver = view.listing_resolver();
            for cid in dependents {
                if let Some(agreement) = one.agreement_of(view, cid) {
                    one.declared(&mut resolver, &agreement, true)?;
                }
            }
            Ok(())
        })?;
        Ok(true)
    }

    /// Install a verified cross-venue semantic settlement link strictly inside calibrated credal
    /// `K`, updating empirical `(resolved_pairs, disagreements)` immediately if both endpoints have
    /// already settled and restating active endpoints (plus all active linked claims when the first
    /// settled pair activates `CROSS_VENUE_KIND`).
    pub fn install_cross_venue_link(
        &mut self,
        left: ClaimKey,
        right: ClaimKey,
        kind: CrossVenueLinkKind,
        reader_version: String,
    ) -> Result<bool, String> {
        let before_pairs = self.cross_venue.resolved_pairs;
        let before_dis = self.cross_venue.disagreements;
        if !self
            .cross_venue
            .install_link(left.clone(), right.clone(), kind, reader_version)
        {
            return Ok(false);
        }
        let after_pairs = self.cross_venue.resolved_pairs;
        let after_dis = self.cross_venue.disagreements;
        let mut touched = BTreeSet::new();
        if (after_pairs, after_dis) != (before_pairs, before_dis) {
            self.authority_counts
                .insert(CROSS_VENUE_KIND.to_owned(), (after_pairs, after_dis));
            self.changed_authority_kinds
                .insert(CROSS_VENUE_KIND.to_owned());
            if before_pairs == 0 && after_pairs > 0 {
                for linked in self.cross_venue.linked_claims() {
                    if let Some(cid) = self.claims.get(&linked) {
                        if !(self.evict_ended && self.ended.contains(&cid)) {
                            if let Some(listed) = self.listings.get(&cid) {
                                touched.insert(listed.read.clause()?);
                            }
                        }
                    }
                }
            }
        }
        for key in [&left, &right] {
            if let Some(cid) = self.claims.get(key) {
                if !(self.evict_ended && self.ended.contains(&cid)) {
                    if let Some(listed) = self.listings.get(&cid) {
                        touched.insert(listed.read.clause()?);
                    }
                }
            }
        }
        if !touched.is_empty() {
            self.restate(&touched)?;
        }
        Ok(true)
    }

    /// Live cross-venue index and cross-oracle basis telemetry snapshot.
    pub fn cross_venue_stats(&self) -> CrossVenueStats {
        CrossVenueStats {
            indexed_listings: self.cross_venue.indexed_count(),
            links: self.cross_venue.link_count(),
            resolved_pairs: self.cross_venue.resolved_pairs,
            disagreements: self.cross_venue.disagreements,
            oracle_bands: self.oracle_basis.active_band_count(),
        }
    }

    /// A fold of a recording whose recorder kept no copy of the documents its settlement terms
    /// cite: each listing's terms compile with their witnesses from `prior`, the pinned archive
    /// of the issuers' documents possessed before the recording ([`Compiler::historical`]).
    /// Without it such a recording compiles no declared program and no combination's function,
    /// so it states no certified factor.
    pub fn with_prior(mut self, prior: Arc<Prior>) -> Self {
        self.compiler = Compiler::historical(prior).with_bodies(self.bodies.clone());
        self
    }

    /// A fold of a tape whose governing bodies the view retains by digest, their bytes in the
    /// tape's blob store: `bodies` reads them there. Without it every such body is refused by
    /// name, and its document reads as unreadable.
    pub fn with_bodies(mut self, bodies: crate::corpus::Bodies) -> Self {
        self.compiler = std::mem::take(&mut self.compiler).with_bodies(Some(Arc::clone(&bodies)));
        self.bodies = Some(bodies);
        self
    }

    /// Each construction and how many listings it has: what the listings' declarations group
    /// them into.
    pub fn constructions(&self) -> impl Iterator<Item = (&str, usize)> {
        self.constructions
            .iter()
            .map(|(name, c)| (name.0.as_str(), c.members.len()))
    }

    /// What the fold holds, by structure: how many entries each holds and their bytes, programs
    /// counted as the catalog's wire writes them and texts by their length. For finding where a
    /// walk's memory goes, not for any decision.
    pub fn footprint(&self) -> BTreeMap<&'static str, (usize, usize)> {
        use view::encoding::Encoded as _;
        let bytes = |g: &Program| {
            let mut out = Vec::new();
            g.graph().encode(&mut out);
            out.len()
        };
        let mut out = BTreeMap::new();
        // Each structure's programs: how many it names, and the bytes of the allocations they
        // hold, each counted once however many name it.
        let mut held = BTreeMap::<usize, usize>::new();
        let mut entry = |name: &'static str, programs: &mut dyn Iterator<Item = &Program>| {
            let mut named = 0usize;
            let mut own = BTreeMap::<usize, usize>::new();
            for p in programs {
                named += 1;
                own.entry(p.allocation()).or_insert_with(|| bytes(p));
            }
            held.extend(own.iter().map(|(a, b)| (*a, *b)));
            out.insert(name, (named, own.values().sum()));
        };
        entry("tick-zero programs kept per listing", &mut self.at_tick_zero.values().flat_map(|c| c.iter()));
        entry("pool programs", &mut self.pool_programs.values().flatten().map(|(g, _)| g));
        entry("reading alternatives in the graph", &mut self.graph.reading_programs());
        entry(
            "construction programs",
            &mut self.constructions.values().flat_map(|c| c.programs().iter()),
        );
        out.insert("programs held, each once", (held.len(), held.values().sum()));
        out.insert(
            "listing texts",
            (
                self.listings.len(),
                self.listings.values().map(|l| l.read.text.len()).sum(),
            ),
        );
        out.insert(
            "construction trials",
            (self.constructions.values().map(Construction::total_trials).sum(), 0),
        );
        out.insert("graph clauses and hyperedges", self.graph.size());
        out.insert("families", (self.families.len(), 0));
        out.insert("weighed readings", (self.weighed.len(), self.weighed.values().map(Vec::len).sum()));
        out
    }

    /// Keep every lesson taught from now on, for a consumer that takes them
    /// ([`Self::take_lessons`]). A fold no consumer takes lessons from counts each one and keeps
    /// none: a lesson holds every page its listing reads, by value, and a walk of a venue's
    /// settled history teaches one for each market it settles.
    pub fn keep_lessons(&mut self) {
        self.keeping = true;
    }

    /// Every lesson taught since the last take (or since [`Self::keep_lessons`]), in the order
    /// the settlements came.
    pub fn take_lessons(&mut self) -> Vec<Lesson> {
        self.take_scoped_lessons()
            .into_iter()
            .map(|(_, lesson)| lesson)
            .collect()
    }

    /// Drain the same queue with the precise claim whose determination
    /// taught each lesson. A receipt may have settled many claims.
    pub fn take_scoped_lessons(&mut self) -> Vec<(view::Key, Lesson)> {
        std::mem::take(&mut self.lessons)
    }

    pub fn document_pin(&self) -> Option<[u8; 32]> {
        self.documents.pin
    }

    pub fn document_evidence(&self, claim: &ClaimKey) -> impl Iterator<Item = &DocumentEvidence> {
        self.claims
            .get(claim)
            .and_then(|id| self.listings.get(&id))
            .into_iter()
            .flat_map(|listed| &listed.binding.documents)
            .flat_map(|doc| &doc.links)
    }

    pub fn document_spans(&self, claim: &ClaimKey) -> impl Iterator<Item = &DocumentSpan> {
        self.claims
            .get(claim)
            .and_then(|id| self.listings.get(&id))
            .into_iter()
            .flat_map(|listed| &listed.binding.documents)
            .flat_map(|doc| &doc.spans)
    }

    pub fn graph(&self) -> &CredalEGraph {
        &self.graph
    }

    /// The hypergraph lowered into the exact-core seam.
    pub fn lowered(&self) -> Result<LoweredJointRelation, String> {
        let mut lowered = self.graph.lower_joint_relation_with(&|claim| self.observation_term(claim))?;
        self.state_current(&mut lowered);
        Ok(lowered)
    }

    /// A catalog query carries every connected reading, including the underlying
    /// claims of combinations. The catalog handles a full snapshot separately.
    pub fn factor_scope(&self, claims: &[exact::name::Agreement]) -> Result<BTreeSet<ClauseId>, String> {
        let mut scope = BTreeSet::new();
        let mut pending: Vec<ClaimId> = Vec::new();
        for claim in claims {
            let (registry, code) = scoped(claim.id()).map_err(|e| format!("claim identity: {e:?}"))?;
            let key = ClaimKey { registry, code };
            let Some(id) = self.claims.get(&key) else {
                return Err(format!("no reading for {key:?} at this cut: None"));
            };
            if !self.listings.contains_key(&id) {
                return Err(format!("no reading for {key:?} at this cut: {:?}", self.unread.get(&id)));
            }
            pending.push(id);
        }
        let mut expanded = BTreeSet::new();
        while !pending.is_empty() {
            for id in pending.drain(..) {
                if let Some(listed) = self.listings.get(&id) {
                    scope.insert(listed.read.clause()?);
                }
            }
            self.graph.connected(&mut scope);
            for clause in &scope {
                if expanded.insert(clause.clone()) {
                    for &id in self.by_clause.get(clause).into_iter().flatten() {
                        pending.extend(self.combinations_by_leg.get(&id).into_iter().flatten().copied());
                        if let Some(listed) = self.listings.get(&id) {
                            pending.extend(listed.read.legs.iter().map(|&(leg, _)| leg));
                        }
                    }
                }
            }
        }
        Ok(scope)
    }

    /// State on a lowering what the fold keeps beside the graph: each tick-zero kind's counts as
    /// they stand (they move with every settlement of a listing read under the kind, and each
    /// reading carries the counts it was last stated with), and each claim's fixing. A relation
    /// kept up to date by [`Self::take_changed`] has these current on what each take restated;
    /// this states them on all of it.
    pub fn state_current(&self, lowered: &mut LoweredJointRelation) {
        if lowered.claims.is_empty() && lowered.factors.is_empty() && lowered.credal_factors.is_empty() {
            return;
        }
        let current = |authority: &mut WallAuthority| {
            if let WallAuthority::Inferred {
                kind,
                pairs,
                disagreements,
                ..
            } = authority
            {
                if let Some(counts) = self.authority_counts.get(kind) {
                    *pairs = counts.0;
                    *disagreements = counts.1;
                }
            }
        };
        for claim in &mut lowered.claims {
            if let Some(basis) = &mut claim.basis {
                current(basis);
            }
        }
        for factor in lowered.factors.iter_mut().chain(lowered.credal_factors.iter_mut()) {
            for authority in &mut factor.authorities {
                current(authority);
            }
        }
        for claim in &mut lowered.claims {
            claim.observation_term = self.observation_term(&claim.claim);
            claim.depends = self.depends_of(&claim.claim);
        }
    }

    /// Governing ancestors and external sources that `claim`'s reading binds (for `SemanticGuard`).
    fn depends_of(&self, claim: &ClaimKey) -> Depends {
        let Some(id) = self.claims.get(claim) else {
            return Depends::default();
        };
        let Some(listed) = self.listings.get(&id) else {
            return Depends::default();
        };
        let read = &listed.read;
        let mut ancestors: Vec<view::Key> = read
            .parents
            .iter()
            .map(|(registry, code)| (registry.as_bytes().to_vec(), code.as_bytes().to_vec()))
            .collect();
        ancestors.extend(
            self.hidden
                .get(&id)
                .into_iter()
                .flat_map(|hidden| hidden.iter().cloned()),
        );
        ancestors.sort();
        ancestors.dedup();
        Depends {
            ancestors,
            sources: read.dependencies.clone(),
        }
    }

    /// Record every change of the lowered relation from now on, for a consumer that takes them
    /// from its first transition; otherwise they are recorded from the first take.
    pub fn track_changes(&mut self) {
        let _ = self.graph.take_changed();
        self.graph.track_changes();
        self.changed_trials.clear();
        self.changed_terms.clear();
        self.changed_parents.clear();
        self.changed_pools.clear();
    }

    /// A changed count leaves the feasible rows intact. The indexed
    /// publication can update those authorities without re-solving rows.
    pub(super) fn take_publication(
        &mut self,
        previous: &super::publication::Delta,
    ) -> Result<super::publication::Patch, String> {
        let mut scope = self.graph.take_changed();
        for claim_id in std::mem::take(&mut self.changed_terms) {
            let claim = self.claims.key(claim_id);
            let key = (claim.registry.as_bytes().to_vec(), claim.code.as_bytes().to_vec());
            let term = self.observation_term_id(claim_id);
            for row in previous.readings(&key) {
                if !scope.contains(&row.clause) && row.observation_term != term {
                    scope.insert(row.clause.clone());
                }
            }
        }
        self.graph.connected(&mut scope);
        let replacement = match self.lower_changed(&scope) {
            Ok(rows) => rows,
            Err(error) => {
                self.graph.restore_changed(scope);
                return Err(error);
            }
        };
        let mut counts = BTreeMap::new();
        for construction in std::mem::take(&mut self.changed_trials) {
            let kind = construction_kind(&construction);
            if let Some(value) = self.authority_counts.get(&kind) {
                counts.insert(kind, *value);
            }
        }
        for pool in std::mem::take(&mut self.changed_pools) {
            if let Some(value) = self.tick_zero.get(&pool) {
                counts.insert(tick_zero_kind(&pool), *value);
            }
        }
        for kind in std::mem::take(&mut self.changed_parents) {
            if let Some(value) = self.counts.get(&kind) {
                counts.insert(parent_kind(&kind.0, &kind.1, &kind.2), *value);
            }
        }
        for kind in std::mem::take(&mut self.changed_authority_kinds) {
            if let Some(value) = self.authority_counts.get(&kind) {
                counts.insert(kind, *value);
            }
        }
        Ok(super::publication::Patch { scope, replacement, counts })
    }

    /// What changed in the lowered relation since the last take: the clauses whose lowering may
    /// differ, and their lowering now. [`LoweredJointRelation::replace`] brings a relation
    /// [`Self::lowered`] gave up to date with it, so a consumer pays for what a transition
    /// changed and not for every claim. A tick-zero kind's counts are stated as they stand at
    /// the take, on the claims and factors it restates.
    pub fn take_changed(&mut self) -> Result<(BTreeSet<ClauseId>, LoweredJointRelation), String> {
        let mut scope = BTreeSet::new();
        for claim in std::mem::take(&mut self.changed_terms) {
            if let Some(listed) = self.listings.get(&claim) {
                scope.insert(listed.read.clause()?);
            }
        }
        for name in std::mem::take(&mut self.changed_trials) {
            if let Some(c) = self.constructions.get(name.as_str()) {
                for member in &c.members {
                    if self.evict_ended && self.ended.contains(member) {
                        continue;
                    }
                    if let Some(listed) = self.listings.get(member) {
                        scope.insert(listed.read.clause()?);
                    }
                }
            }
        }
        for pool in &self.changed_pools {
            scope.extend(self.tick_zero_clauses(pool)?);
        }
        for kind in &self.changed_parents {
            for member in self.kinds.get(kind).into_iter().flatten() {
                if self.evict_ended && self.ended.contains(member) {
                    continue;
                }
                if let Some(listed) = self.listings.get(member) {
                    scope.insert(listed.read.clause()?);
                }
            }
        }
        self.changed_parents.clear();
        self.changed_pools.clear();
        scope.extend(self.graph.take_changed());
        self.graph.connected(&mut scope);
        match self.lower_changed(&scope) {
            Ok(changed) => Ok((scope, changed)),
            Err(reason) => {
                self.graph.restore_changed(scope);
                Err(reason)
            }
        }
    }

    pub fn expand_scope(&self, scope: &mut BTreeSet<ClauseId>) {
        self.graph.connected(scope);
    }

    /// The lowering of `scope`'s clauses as they stand now, with what the fold keeps beside the
    /// graph stated on it: what a catalog sends a client for the clauses changed since its cut
    /// ([`crate::semantic::wire::ChangeLog::since`]).
    pub fn lower_changed(&self, scope: &BTreeSet<ClauseId>) -> Result<LoweredJointRelation, String> {
        if scope.is_empty() {
            return Ok(LoweredJointRelation::default());
        }
        let mut changed = self.graph.lower_changed_with(scope, &|claim| self.observation_term(claim))?;
        self.state_current(&mut changed);
        Ok(changed)
    }

    /// The lowering of what changed since the last take, for a consumer that labels factors
    /// before their claims settle: where every listing of the changed clauses has settled (a
    /// venue's settled history serves a listing and its determination in one frame), no factor
    /// of theirs can be such a label, and nothing is lowered. It is no part of a kept
    /// relation: [`Self::take_changed`] gives that.
    pub fn take_changed_before_settlement(&mut self) -> Result<LoweredJointRelation, String> {
        let scope = self.graph.take_changed();
        let open = scope.iter().any(|clause| {
            self.by_clause
                .get(clause)
                .into_iter()
                .flatten()
                .any(|claim| {
                    // Settled: a determination folded, as a trial or counted as untried.
                    self.listings.get(claim).is_some_and(|l| l.determined.is_none())
                        && !self.untried.contains_key(claim)
                })
        });
        let lowered = if open { scope } else { BTreeSet::new() };
        let mut changed = self.graph.lower_changed_with(&lowered, &|claim| self.observation_term(claim))?;
        self.state_current(&mut changed);
        Ok(changed)
    }

    /// Publishers' values recorded before this tape, held before its first receipt as its own
    /// ticks are held: a determination is then tried against every window they complete.
    /// Carried evidence comes first or not at all.
    pub fn carry(&mut self, carried: &crate::semantic::observed::Carried) -> Result<(), String> {
        if !self.listings.is_empty() {
            return Err("carried ticks come before the tape's first listing".into());
        }
        self.observed.carry(carried)
    }

    /// Fold a reader edition's raw-reply witness before the tape's first receipt: `declarations`
    /// supplies the build's venue declarations, `decode` decodes each raw venue reply under them,
    /// and this fold keeps the observation search alone. Witnessed markets are never listed or
    /// published, and the tape's view never holds them.
    pub fn witness_with(
        &mut self,
        witness: &crate::semantic::witness::Witness,
        declarations: &[Event],
        decode: &mut super::witness::FrameDecoder<'_>,
    ) -> Result<(), String> {
        if !self.listings.is_empty() {
            return Err("a witness comes before the tape's first listing".into());
        }
        let mut read = SystemOne::new(&self.version)?;
        let saved_work = self.documents.work;
        let saved_windows = self.documents.windows;
        std::mem::swap(&mut read.documents, &mut self.documents);
        let fold = (|| -> Result<(), String> {
            read.carry(&witness.carried)?;
            let mut view = view::Folded::default();
            let decl_stamp = match witness.frames.first() {
                Some(first) => first.stamp,
                None => view::Stamp { wall_ns: 0, monotonic_ns: 0 },
            };
            if !declarations.is_empty() {
                let cut = view.cut_u64();
                for event in declarations {
                    view.apply(cut, decl_stamp, event);
                }
                read.apply_transition(&view, declarations)?;
            }
            let mut all_events = Vec::new();
            for (i, frame) in witness.frames.iter().enumerate() {
                let seq = u64::try_from(i).map_err(|_| "witness frame count overflow")? + 1;
                let events = decode(&frame.origin, &frame.channel, seq, &frame.payload)?;
                let cut = view.cut_u64();
                for event in &events {
                    view.apply(cut, frame.stamp, event);
                }
                all_events.extend(events);
            }
            if !all_events.is_empty() {
                read.apply_transition(&view, &all_events)?;
            }
            Ok(())
        })();
        std::mem::swap(&mut read.documents, &mut self.documents);
        self.documents.work = saved_work;
        self.documents.windows = saved_windows;
        fold?;
        self.claims = std::mem::take(&mut read.claims);
        self.observed = std::mem::take(&mut read.observed);
        Ok(())
    }

    /// The key of the pre-rounding underlying statistic a listing pays on, the same for every
    /// listing on one series, window and instant whatever venue lists it or how it rounds, and
    /// what establishes that fixing. None where the fold reads no fixing for it or nothing yet
    /// establishes the one it reads.
    fn fixing_anchor(&mut self, claim: ClaimId) -> Option<(Arc<str>, Arc<WallAuthority>)> {
        use view::encoding::Encoded as _;
        let read = self.observation_term_id(claim)?;
        let basis = Arc::new(read.basis?);
        let raw_ops = match view::terms::FixingRounding::split_fixing(&read.fixing) {
            Ok((ops, _)) => ops,
            Err(_) => read.fixing.operators.clone(),
        };
        let mut bytes = b"semarb/system-one/fixing/2".to_vec();
        read.fixing.series.encode(&mut bytes);
        let operators: Vec<_> = raw_ops.iter().map(|o| (o.op.clone(), o.params.clone())).collect();
        operators.encode(&mut bytes);
        let key = self.strings.intern(&hex(&Sha256::digest(&bytes).into()));
        Some((key, basis))
    }

    fn observation_term_id(&self, claim: ClaimId) -> Option<crate::semantic::observed::ReadFixing> {
        self.listings.get(&claim).and_then(|listed| listed.binding.fixing.as_deref()).cloned()
            .or_else(|| self.observed.term(claim, &self.version))
    }

    /// The fixing a listing pays on, where the fold reads one, whether or not it is read as a
    /// program: what [`Self::lowered`] states on its claim.
    pub fn observation_term(&self, claim: &ClaimKey) -> Option<crate::semantic::observed::ReadFixing> {
        let id = self.claims.get(claim)?;
        self.observation_term_id(id)
    }

    /// Every listed claim's verbatim inline governing text layer and its exact SHA-256 digest
    /// (matching [`crate::semantic::native::Index::verify_inline`]).
    pub fn inline_texts_by_claim(&self) -> BTreeMap<ClaimKey, ([u8; 32], String)> {
        let mut out = BTreeMap::new();
        for (&claim_id, listed) in &self.listings {
            let key: [u8; 32] = Sha256::digest(listed.read.text.as_bytes()).into();
            out.insert(self.claims.key(claim_id).clone(), (key, listed.read.text.clone()));
        }
        out
    }

    /// Every observation group whose own trials uniquely identified its fixing (`Compiled`).
    pub fn identified_fixings(&self) -> Vec<crate::semantic::observed::IdentifiedGroup> {
        self.observed.identified_groups()
    }

    /// The uniquely identified observation group of `claim`, when its own trials identified it.
    pub fn claim_identified(
        &self,
        claim: &ClaimKey,
    ) -> Option<crate::semantic::observed::IdentifiedGroup> {
        let id = self.claims.get(claim)?;
        self.observed.claim_identified(id)
    }

    /// Diagnostic breakdown of every observation group in `Observed`.
    pub fn diagnose_observation_groups(
        &self,
    ) -> Vec<(String, &'static str, u64, u64, Vec<String>)> {
        self.observed.diagnose_groups()
    }

    /// True when `view`'s latest wall timestamp crosses an active declared term boundary.
    pub(crate) fn term_clock_crosses(&self, view: &View) -> bool {
        view.last_stamp()
            .is_some_and(|stamp| self.term_clock.crosses(stamp.wall_ns))
    }

    /// Fold every event of one transition, already applied to `view`, and restate each clause
    /// they touch once, at the end. A venue serves an hour's ladder and its determinations in
    /// one frame; restating every listing of it after each event costs the square of its size.
    pub fn apply_transition<'a>(
        &mut self,
        view: &View,
        events: impl IntoIterator<Item = &'a Event>,
    ) -> Result<(), String> {
        self.receipts += 1;
        self.batch(|one| one.fold_receipt(view, events))
    }

    /// Publish once after the receipt's declarations and determinations are
    /// complete. Cold attachment uses this boundary for each recorded cut too.
    fn batch(&mut self, fold: impl FnOnce(&mut Self) -> Result<(), String>) -> Result<(), String> {
        if self.deferred.is_some() {
            return Err("a transition folded inside another".into());
        }
        self.deferred = Some(PendingRestatement::default());
        self.dirty_spaces = Some(BTreeSet::new());
        let outcome = fold(self);
        let PendingRestatement { mut touched, mut anchors, purge } =
            self.deferred.take().ok_or("a transition's clauses")?;
        let dirty_spaces = self.dirty_spaces.take().ok_or("a transition's constructions")?;
        outcome?;
        // No clause deltas have been applied yet. Walk the union of all
        // displaced anchors once against the same pre-receipt graph.
        self.graph.connected(&mut anchors);
        touched.extend(anchors);
        for construction in dirty_spaces {
            touched.extend(self.sync_space(&construction)?);
        }
        for (pool, before) in std::mem::take(&mut self.prior_pools) {
            self.changed_readings(&pool, &before, &mut touched)?;
        }
        if !purge.is_empty() {
            // Defer purging ended claims until all construction rebuilds for this batch have
            // finished, then collect their displaced clauses into the single `restate` below.
            for claim in purge {
                self.purge_ended_claim_into(claim, &mut touched)?;
            }
        }
        self.restate(&touched)
    }

    /// Every event in a receipt sees the same final view. Resolve overlapping
    /// document and term changes together before consuming dependent events.
    fn fold_receipt<'a>(
        &mut self,
        view: &View,
        events: impl IntoIterator<Item = &'a Event>,
    ) -> Result<(), String> {
        let mut affected = BTreeSet::new();
        // A child may be named by multiple changed ancestors and by its own
        // declaration. All resolve against the same final receipt view.
        let mut resolved = BTreeSet::new();
        let mut resolver = view.listing_resolver();
        let mut scopes = match view.last_stamp() {
            Some(stamp) => self.term_clock.advance(stamp.wall_ns),
            None => Vec::new(),
        };
        for event in events {
            if let Event::VenueTermDeclared(term) = event {
                scopes.extend(self.term_clock.declare(term));
            } else if let Event::SourceServed { source, digest, .. } = event {
                let retry = self.unreadable_governing.remove(digest.bytes()).is_some();
                self.source_changed(view, source, retry, &mut affected);
            } else if let Event::SourceUnavailable { source, .. } = event {
                self.source_changed(view, source, false, &mut affected);
            } else {
                if !scopes.is_empty() || !affected.is_empty() {
                    self.refresh_readers(&mut resolver, &scopes, &mut affected)?;
                    scopes.clear();
                }
                self.apply_event(&mut resolver, event, &mut resolved)?;
            }
        }
        self.refresh_readers(&mut resolver, &scopes, &mut affected)
    }

    fn source_changed(
        &mut self,
        view: &View,
        source: &exact::name::Source,
        retry: bool,
        affected: &mut BTreeSet<ClaimId>,
    ) {
        let Ok(key) = scoped(source.id()) else { return };
        let Some(readers) = self.naming.get_mut(&key) else { return };
        let resolution = view.source_resolution(source);
        if readers.resolution == resolution && !retry && !readers.retry {
            return;
        }
        readers.resolution = resolution;
        readers.retry = false;
        affected.extend(readers.claims.iter().copied());
    }

    fn refresh_readers(
        &mut self,
        resolver: &mut view::ListingResolver<'_>,
        scopes: &[(String, view::TermScope)],
        affected: &mut BTreeSet<ClaimId>,
    ) -> Result<(), String> {
        let view = resolver.view();
        if !scopes.is_empty() {
            self.match_scopes(scopes, affected);
        }
        let mut pending: Vec<ClaimId> = std::mem::take(affected).into_iter().collect();
        if pending.len() > 1 {
            pending.sort_by(|&a, &b| self.claims.key(a).cmp(self.claims.key(b)));
        }
        for claim in pending {
            if let Some(agreement) = self.agreement_of(view, claim) {
                self.declared(resolver, &agreement, true)?;
            }
        }
        Ok(())
    }

    fn match_scopes(
        &self,
        scopes: &[(String, view::TermScope)],
        affected: &mut BTreeSet<ClaimId>,
    ) {
        for (registry, index) in &self.scope_index {
            for (origin, scope) in scopes {
                if Listing::registry_belongs_to(registry.as_bytes(), origin) {
                    index.matching(scope, affected);
                }
            }
        }
    }

    /// Fold one receipt's event, already applied to `view`.
    pub fn apply(&mut self, view: &View, event: &Event) -> Result<(), String> {
        self.apply_transition(view, [event])
    }

    fn apply_event(
        &mut self,
        resolver: &mut view::ListingResolver<'_>,
        event: &Event,
        resolved: &mut BTreeSet<ClaimId>,
    ) -> Result<(), String> {
        let view = resolver.view();
        if let Event::StreamTick { .. } = event {
            if self.observed.tick(event) {
                self.tick_frontier = view.cut_u64();
            }
            if let Some((series, second_ms, value)) = extract_stream_tick_second(event) {
                let updated = self.oracle_basis.observe_tick(series, second_ms, value);
                for (left_s, right_s) in updated {
                    if let Some((samples, _, _)) = self.oracle_basis.basis_band(&left_s, &right_s) {
                        let kind = oracle_basis_kind(&left_s, &right_s);
                        self.authority_counts.insert(kind.clone(), (samples, 0));
                        self.changed_authority_kinds.insert(kind);
                    }
                    let mut affected_clauses = BTreeSet::new();
                    for ((s, _), claims) in &self.fixed_by_series_instant {
                        if s == &left_s || s == &right_s {
                            for &cid in claims {
                                if self.evict_ended && self.ended.contains(&cid) {
                                    continue;
                                }
                                if let Some(l) = self.listings.get(&cid) {
                                    affected_clauses.insert(l.read.clause()?);
                                }
                            }
                        }
                    }
                    if !affected_clauses.is_empty() {
                        if let Some(pending) = &mut self.deferred {
                            pending.touched.extend(affected_clauses);
                        } else {
                            self.restate(&affected_clauses)?;
                        }
                    }
                }
            }
            return Ok(());
        }
        if let Event::ListingDeclared { listing: target, .. }
            | Event::AgreementTerms { agreement: target, .. } = event
        {
            if let Some(cut) = view.cut_u64().checked_sub(1) {
                if !view.declaration_changed_at(event, cut) {
                    self.declarations.visited += 1;
                    self.declarations.unchanged += 1;
                    self.declarations.reused += 1;
                    return Ok(());
                }
            }
            let key = name_bytes(target.id());
            let mut affected: BTreeSet<ClaimId> = BTreeSet::new();
            if let Ok(parent) = scoped(target.id()) {
                if let Some(children) = self.under.get(&parent) {
                    affected.extend(children.iter().copied());
                }
            }
            if let Some(groups) = self.inheritors.get(&key) {
                for group in groups {
                    affected.extend(self.cohorts[group].iter().copied());
                }
            }
            if matches!(event, Event::ListingDeclared { .. }) || view.holds_listing(target) {
                let (registry, code) = scoped(target.id())
                    .map_err(|why| format!("a listing whose name is not UTF-8: {why:?}"))?;
                let id = self.claims.intern(&ClaimKey { registry, code });
                if resolved.insert(id) {
                    self.declared(resolver, target, false)?;
                }
            }
            let mut ordered: Vec<ClaimId> = affected.into_iter().collect();
            if ordered.len() > 1 {
                ordered.sort_by(|&a, &b| self.claims.key(a).cmp(self.claims.key(b)));
            }
            for claim_id in ordered {
                let claim_key = self.claims.key(claim_id);
                if claim_key.registry.as_bytes() == key.0 && claim_key.code.as_bytes() == key.1 {
                    continue;
                }
                if let Some(agreement) = self.agreement_of(view, claim_id) {
                    if resolved.insert(claim_id) {
                        self.declared(resolver, &agreement, false)?;
                    }
                }
            }
            return Ok(());
        }
        if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } = event {
            let finalized = matches!(event, Event::SettlementFinalized { .. });
            self.determined(view, listing)?;
            if self.evict_ended && event.ends().is_some() {
                self.mark_ended_agreement(view, listing, finalized)?;
            }
            return Ok(());
        }
        if self.evict_ended {
            if let Some(target) = event.ends() {
                let terminal = matches!(
                    event,
                    Event::LifecycleSignal {
                        kind: view::LifecycleKind::Finalized,
                        ..
                    }
                );
                self.mark_ended_agreement(view, target, terminal)?;
            }
        }
        Ok(())
    }

    /// The text pages of every governing document a listing names whose bytes the view holds,
    /// each a layer named by its text's digest. A document whose bytes yield no text is counted
    /// by why.
    fn governing_pages(&mut self, view: &View, read: &Read, proposals: &mut Proposals) -> Result<Vec<(String, Arc<str>)>, String> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for (registry, code) in &read.sources {
            let source = exact::name::Source::of(exact::name::Scoped::of(
                registry.as_bytes(),
                code.as_bytes(),
            ));
            let version = match view.source_resolution(&source) {
                SourceResolution::Active {
                    version,
                    has_body: true,
                    ..
                } => version,
                SourceResolution::Active { .. }
                | SourceResolution::NormativeConflict { .. }
                | SourceResolution::Unavailable { .. }
                | SourceResolution::Unacquired => continue,
            };
            let Ok(bytes) = <[u8; 32]>::try_from(version.digest.bytes()) else {
                continue;
            };
            let key = bytes;
            self.doc_dependents.entry(key).or_default().insert(read.claim);
            if self.unreadable_governing.contains_key(&key) {
                continue;
            }
            if !self.pages.contains_key(&key) {
                let Some(retained) = view.retained_governing_document(&version) else {
                    continue;
                };
                let load = crate::corpus::blob_read(&self.bodies);
                let document = Document::from_retained(retained, load);
                let read = match &document {
                    Ok(document) => SourceText::read(document).map_err(|why| format!("{why}")),
                    Err(why) => Err(why.clone()),
                };
                let pages = match read {
                    Ok(text) => {
                        self.documents.verify(key, &text)?;
                        (1..=text.page_count())
                        .filter_map(|n| text.page(n))
                        .filter(|page| !page.trim().is_empty())
                        .map(|page| (digest(page.as_bytes()), Arc::from(page)))
                        .collect()
                    }
                    Err(why) => {
                        self.unreadable_governing.insert(key, why);
                        continue;
                    }
                };
                self.pages.insert(key, pages);
            }
            if self.documents.live_enabled
                && !self.documents.has_shard(&key)
                && self.queued_live_docs.insert(key)
            {
                if let Some(pages) = self.pages.get(&key) {
                    if !pages.is_empty() {
                        let shared_pages: Vec<(usize, String, Arc<str>)> = pages
                            .iter()
                            .enumerate()
                            .map(|(idx, (layer, text))| (idx + 1, layer.clone(), Arc::clone(text)))
                            .collect();
                        self.pending_live_docs.push((key, shared_pages));
                    }
                }
            }
            if let Some(rows) = self.documents.bound.get(&key) {
                if !rows.spans.is_empty() && !proposals.iter().any(|p| Arc::ptr_eq(p, rows)) {
                    proposals.push(rows.clone());
                }
            }
            for page in self.pages.get(&key).into_iter().flatten() {
                if seen.insert(page.0.clone()) {
                    out.push(page.clone());
                }
            }
        }
        // Keep the original page. Add each distinct, positively attached
        // verbatim clause as a program context and a reproducible lesson layer.
        for row in proposals.iter().flat_map(|rows| &rows.links) {
            if seen.insert(row.citation.clone()) {
                out.push((row.citation.clone(), row.text.clone()));
            }
        }
        Ok(out)
    }

    /// Keep intermediate programs and their order available to each settlement's
    /// teaching step. Compare the alternatives of other claims only at publication.
    fn pool_shift(&mut self, pool: &Arc<str>, before: &[Program], after: &[Program]) {
        let held = self.pool_programs.entry(Arc::clone(pool)).or_default();
        if before.is_empty() && after.is_empty() {
            return;
        }
        self.prior_pools.entry(Arc::clone(pool))
            .or_insert_with(|| held.iter().map(|(g, _)| g.clone()).collect());
        let mut changed = false;
        for g in before {
            if let Some(i) = held.iter().position(|(h, _)| h == g) {
                if held[i].1 > 1 {
                    held[i].1 -= 1;
                } else {
                    held.remove(i);
                    changed = true;
                }
            }
        }
        for g in after {
            match held.iter().position(|(h, _)| h == g) {
                Some(i) => held[i].1 += 1,
                None => {
                    held.push((g.clone(), 1));
                    changed = true;
                }
            }
        }
        if changed {
            self.applicable.remove(pool);
        }
    }

    /// Compare the ordered issuer programs separately for each actual set of
    /// offered ports. If that sequence stands, alias elimination gives the
    /// same readings. A member change already restates its own clause.
    fn changed_readings(
        &self,
        pool: &Arc<str>,
        before: &[Program],
        touched: &mut BTreeSet<ClauseId>,
    ) -> Result<(), String> {
        let after = self.pool_programs.get(pool).ok_or("a shifted issuer has no pool")?;
        if before.iter().eq(after.iter().map(|(g, _)| g)) {
            return Ok(());
        }
        let old: Vec<_> = before.iter().map(|g| (g, g.ports())).collect();
        let new: Vec<_> = after.iter().map(|(g, _)| (g, g.ports())).collect();
        for name in self.pools.get(pool).into_iter().flatten() {
            let Some(c) = self.constructions.get(name) else {
                continue;
            };
            if !c.programs().is_empty() || c.unexplained.is_some() {
                continue;
            }
            let declared_valid = c.failures.is_empty();
            let mut changed = BTreeSet::new();
            for layout in c.offers.keys() {
                let offered = layout.offered();
                let fits = |(_, need): &&(&Program, BTreeSet<&str>)| {
                    need.iter().all(|port| offered.contains_key(*port))
                };
                if old.iter().filter(fits).ne(new.iter().filter(fits)) {
                    changed.insert(layout);
                }
            }
            if changed.is_empty() {
                continue;
            }
            for m in &c.members {
                if self.evict_ended && self.ended.contains(m) {
                    continue;
                }
                if let Some(l) = self.listings.get(m) {
                    if l.binding.combination.is_some()
                        || (declared_valid && l.binding.declared.is_some())
                    {
                        continue;
                    }
                    if changed.len() == c.offers.len() || changed.contains(&PortLayout::of(&l.written)) {
                        touched.insert(l.read.clause()?);
                    }
                }
            }
        }
        Ok(())
    }

    /// The clauses of every listing of an issuer read at tick zero: those of its constructions
    /// no determination has given a program, to restate when its programs or its counts change.
    fn tick_zero_clauses(&self, pool: &Arc<str>) -> Result<BTreeSet<ClauseId>, String> {
        let mut out = BTreeSet::new();
        for name in self.pools.get(pool).into_iter().flatten() {
            let Some(c) = self.constructions.get(name) else {
                continue;
            };
            if !c.programs().is_empty() || c.unexplained.is_some() {
                continue;
            }
            let declared_valid = c.failures.is_empty();
            for m in &c.members {
                if self.evict_ended && self.ended.contains(m) {
                    continue;
                }
                if let Some(l) = self.listings.get(m) {
                    if l.binding.combination.is_some()
                        || (declared_valid && l.binding.declared.is_some())
                    {
                        continue;
                    }
                    out.insert(l.read.clause()?);
                }
            }
        }
        Ok(out)
    }

    /// The weight of each alternative a listing is read as: one for one alternative, else the
    /// reader's, else each one equal where no reader weighs. With the version stating them, and
    /// whether a reader weighed them.
    fn weights(
        &mut self,
        claim: ClaimId,
        programs: &[Program],
    ) -> Result<(Vec<Q>, String, Option<bool>), String> {
        let n = programs.len();
        if n == 1 {
            return Ok((vec![Q::one()], self.version.clone(), None));
        }
        match &self.reader {
            Some(reader) => {
                let version = reader.version();
                let listed = &self.listings[&claim];
                let bodies = listed.bodies();
                let alternatives = programs.iter().map(|g| listed.edges(g)).collect::<Result<Vec<_>, _>>()?;
                let layers: Vec<&String> = bodies.keys().collect();
                let key = digest(format!("{version}\u{0}{layers:?}\u{0}{alternatives:?}").as_bytes());
                if let Some(w) = self.weighed.get(&key) {
                    return Ok((w.clone(), version, Some(true)));
                }
                let probs = reader.weigh(&bodies, &alternatives)?;
                let w = exact_credal_weights(&probs)?;
                self.weighed.insert(key, w.clone());
                Ok((w, version, Some(true)))
            }
            None => {
                if let Some(version) = self.live_weigh_version.clone() {
                    let listed = &self.listings[&claim];
                    let bodies = listed.shared_bodies();
                    let alternatives = programs
                        .iter()
                        .map(|g| listed.edges(g))
                        .collect::<Result<Vec<_>, _>>()?;
                    let layers: Vec<&String> = bodies.keys().collect();
                    let key =
                        digest(format!("{version}\u{0}{layers:?}\u{0}{alternatives:?}").as_bytes());
                    self.weigh_dependents
                        .entry(key.clone())
                        .or_default()
                        .insert(claim);
                    if let Some(w) = self.weighed.get(&key) {
                        return Ok((w.clone(), version, Some(true)));
                    }
                    if self.queued_live_weighs.insert(key.clone()) {
                        self.pending_live_weighs.push((key, bodies, alternatives));
                    }
                }
                let count = u64::try_from(n).map_err(|_| "an alternative count")?;
                let each = Q::from_u64_ratio(
                    Sign::Pos,
                    1,
                    PosMag::from_u64(count).ok_or("no alternative")?,
                );
                Ok((vec![each; n], self.version.clone(), Some(false)))
            }
        }
    }

    pub fn origin_cut(&self) -> u64 {
        self.origin_cut
    }

    pub fn evict_ended(&self) -> bool {
        self.evict_ended
    }

    pub fn evicted_ended_count(&self) -> usize {
        self.ended.len()
    }

    /// Configure whether ended/closed/settled listings retract their live hypergraph clauses
    /// after absorbing their sufficient statistics. Must be set on a fresh fold before listings
    /// are folded so live and replay folds remain identical.
    pub fn set_evict_ended(&mut self, evict: bool) -> Result<(), String> {
        if self.evict_ended == evict {
            return Ok(());
        }
        if self.origin_cut != 0 || self.receipts != 0 || !self.listings.is_empty() {
            return Err("set_evict_ended requires a fresh fold before listings are folded".into());
        }
        self.evict_ended = evict;
        self.decision.evict_ended = evict;
        Ok(())
    }

    /// Number of listings currently held in `Observed` (for live purge telemetry and controls).
    pub fn observed_listing_count(&self) -> usize {
        self.observed.listing_count()
    }

    /// Maximum number of distinct retained `Trial` payloads across all constructions.
    pub fn max_retained_construction_trials(&self) -> usize {
        self.constructions
            .values()
            .map(|c| match &c.space {
                Some(space) => space.distinct_trials(),
                None => 0,
            })
            .fold(0, usize::max)
    }

    fn mark_ended_agreement(
        &mut self,
        view: &View,
        agreement: &exact::name::Agreement,
        force_purge: bool,
    ) -> Result<(), String> {
        let (registry, code) = scoped(agreement.id())
            .map_err(|why| format!("a listing whose name is not UTF-8: {why:?}"))?;
        let claim = self.claims.intern(&ClaimKey { registry, code });
        if self.purged.contains(&claim) {
            return Ok(());
        }
        let already_determined = self
            .listings
            .get(&claim)
            .is_some_and(|listed| listed.determined.is_some());
        if force_purge
            || already_determined
            || view.is_retired(agreement)
            || view.payout_fix(agreement).is_some()
        {
            return self.purge_ended_claim(claim);
        }
        self.mark_ended_id(claim)
    }

    /// Fully purge an ended/settled listing from every per-listing map (`listings`, `scope_index`,
    /// `aligned`, `whole_text`, `by_clause`, `under`, `kinds`, `combinations_by_leg`, `naming`,
    /// `hidden`/`cohorts`/`inheritors`, `families.members`, `constructions.members`, `observed`,
    /// and per-claim auxiliary maps) AFTER its sufficient statistics (`constructions.space`,
    /// `absorbed_trials`, `Observed.groups`, `counts`, `stated_under`, `tick_zero`) have been
    /// absorbed — keeping steady-state RAM strictly `O(|live contracts|)`.
    fn purge_ended_claim(&mut self, claim: ClaimId) -> Result<(), String> {
        if !self.evict_ended || self.purged.contains(&claim) {
            return Ok(());
        }
        self.ended.insert(claim);
        if let Some(later) = &mut self.deferred {
            later.purge.insert(claim);
            return Ok(());
        }
        let mut touched = BTreeSet::new();
        self.purge_ended_claim_into(claim, &mut touched)?;
        if !touched.is_empty() {
            self.restate(&touched)?;
        }
        Ok(())
    }

    fn purge_ended_claim_into(
        &mut self,
        claim: ClaimId,
        touched: &mut BTreeSet<ClauseId>,
    ) -> Result<(), String> {
        if !self.evict_ended || !self.purged.insert(claim) {
            return Ok(());
        }
        self.ended.insert(claim);
        let registry = self.claims.key(claim).registry.clone();
        if let Some(index) = self.scope_index.get_mut(&registry) {
            index.remove(claim);
        }
        self.inherit_membership(claim, Vec::new());
        set_reason(&mut self.unread, &mut self.decision.unread, claim, None);
        self.undeclared.remove(&claim);
        set_reason(&mut self.untried, &mut self.decision.untried, claim, None);
        self.verbatim_signed.remove(&claim);
        self.at_tick_zero.remove(&claim);
        self.reading_kind.remove(&claim);
        self.without_candidates.remove(&claim);
        self.fixing_dirty.remove(&claim);
        self.changed_terms.remove(&claim);
        self.observed.purge_ended(claim);
        let purged_key = self.claims.key(claim).clone();
        self.cross_venue.remove_listing(&purged_key);
        self.indexed_cross_venue_text.remove(&claim);
        if self.documents.live_enabled {
            self.pending_cross_venue_removals.push(purged_key);
        }
        if let Some(si) = self.claim_series_instant.remove(&claim) {
            if let Some(set) = self.fixed_by_series_instant.get_mut(&si) {
                set.remove(&claim);
                if set.is_empty() {
                    self.fixed_by_series_instant.remove(&si);
                }
            }
        }

        let Some(previous) = self.listings.remove(&claim) else {
            self.detach_anchor(claim);
            return Ok(());
        };
        for source in &previous.read.dependencies {
            if let Some(readers) = self.naming.get_mut(source) {
                readers.claims.remove(&claim);
                if readers.claims.is_empty() {
                    self.naming.remove(source);
                }
            }
        }
        let clause = previous.read.clause()?;
        touched.insert(clause.clone());
        if self.detach_anchor(claim) {
            let mut incident = BTreeSet::from([clause.clone()]);
            self.graph.connected(&mut incident);
            touched.extend(incident);
        }
        if let Some(set) = self.by_clause.get_mut(&clause) {
            set.remove(&claim);
            if set.is_empty() {
                self.by_clause.remove(&clause);
            }
        }
        for (p, scope) in previous.read.parent_entries() {
            let anchor = (Arc::clone(&previous.read.pool), p.clone(), scope.to_owned());
            if self.anchors.get(&anchor) == Some(&claim) {
                self.anchors.remove(&anchor);
                for other in self.under.get(p).into_iter().flatten() {
                    if self.ended.contains(other) {
                        continue;
                    }
                    if let Some(sibling) = self.listings.get(other) {
                        if sibling.read.pool == previous.read.pool
                            && sibling.read.scope_of(p) == Some(scope)
                        {
                            touched.insert(sibling.read.clause()?);
                        }
                    }
                }
            }
            if let Some(set) = self.under.get_mut(p) {
                set.remove(&claim);
                if set.is_empty() {
                    self.under.remove(p);
                }
            }
            let kind_key = (Arc::clone(&previous.read.pool), p.0.clone(), scope.to_owned());
            if let Some(set) = self.kinds.get_mut(&kind_key) {
                set.remove(&claim);
                if set.is_empty() {
                    self.kinds.remove(&kind_key);
                }
            }
        }
        for &(leg, _) in &previous.read.legs {
            if let Some(combinations) = self.combinations_by_leg.get_mut(&leg) {
                combinations.remove(&claim);
                if combinations.is_empty() {
                    self.combinations_by_leg.remove(&leg);
                }
            }
        }
        if let Some(family) = self.families.get_mut(&previous.read.family()) {
            family.members.remove(&claim);
        }
        self.changing(&previous.construction);
        if let Some(c) = self.constructions.get_mut(previous.construction.as_str()) {
            if c.members.remove(&claim) {
                c.settled_members += 1;
            }
            if let (Some((_, trial, _)), Some(space)) = (&previous.determined, &mut c.space) {
                space.absorb_confirming(trial);
            }
        }
        for key in previous.families() {
            if let Some(ids) = self.whole_text.get_mut(&key) {
                ids.remove(&claim);
                if ids.is_empty() {
                    self.whole_text.remove(&key);
                }
                continue;
            }
            // classified(measured_machine): retain 1 ended exemplar only when a live text family has <= 2 members
            const MIN_ALIGNMENT_EXEMPLARS: usize = 2;
            let should_remove = match self.aligned.family(&key) {
                Some(fam) => {
                    // Keep at most 1 ended exemplar only when removing it would leave a lone
                    // live sibling with `< 2` texts to distinguish fixed vs varying slots.
                    fam.members() > MIN_ALIGNMENT_EXEMPLARS
                        || fam
                            .member_ids()
                            .all(|&m| m == claim || self.ended.contains(&m))
                }
                None => false,
            };
            if should_remove {
                let delta = self.aligned.remove(&key, &claim)?;
                touched.extend(self.realigned(&key, &delta)?);
                if self.aligned.family(&key).is_none() {
                    self.observing.remove(&key);
                }
            }
        }
        Ok(())
    }

    fn mark_ended_id(&mut self, claim: ClaimId) -> Result<(), String> {
        if !self.evict_ended || self.purged.contains(&claim) || !self.ended.insert(claim) {
            return Ok(());
        }
        self.verbatim_signed.remove(&claim);
        self.at_tick_zero.remove(&claim);
        self.reading_kind.remove(&claim);
        self.without_candidates.remove(&claim);
        self.fixing_dirty.remove(&claim);
        let Some(listed) = self.listings.get_mut(&claim) else {
            return Ok(());
        };
        listed.binding.governing.clear();
        listed.binding.governing.shrink_to_fit();
        listed.binding.documents.clear();
        listed.binding.documents.shrink_to_fit();
        let clause = listed.read.clause()?;
        let pool = Arc::clone(&listed.read.pool);
        let parents: Vec<(Parent, String)> = listed
            .read
            .parent_entries()
            .map(|(p, scope)| (p.clone(), scope.to_owned()))
            .collect();
        let mut touched = BTreeSet::from([clause.clone()]);
        if self.detach_anchor(claim) {
            if let Some(later) = &mut self.deferred {
                later.anchors.insert(clause);
            } else {
                let mut incident = BTreeSet::from([clause]);
                self.graph.connected(&mut incident);
                touched.extend(incident);
            }
        }
        for (p, scope) in &parents {
            let anchor = (Arc::clone(&pool), p.clone(), scope.clone());
            if self.anchors.get(&anchor) == Some(&claim) {
                self.anchors.remove(&anchor);
                for other in self.under.get(p).into_iter().flatten() {
                    if self.ended.contains(other) {
                        continue;
                    }
                    if let Some(sibling) = self.listings.get(other) {
                        if sibling.read.pool == pool
                            && sibling.read.scope_of(p) == Some(scope.as_str())
                        {
                            touched.insert(sibling.read.clause()?);
                        }
                    }
                }
            }
        }
        self.restate(&touched)
    }

    /// Boot System One from a complete catalog-plane `View` checkpoint at exclusive cut
    /// `origin_cut` (`origin_cut > 0`, `view.cut_u64() == origin_cut`), preserving any witness
    /// fixing families already loaded at cut 0 and folding every listing and determination in
    /// bounded chunks so live and replay produce byte-identical state without a single-batch
    /// peak RAM spike.
    pub fn boot_from_view(&mut self, view: &View, origin_cut: u64) -> Result<(), String> {
        // classified(measured_machine): bound peak touched/deltas working set during checkpoint boot
        const BOOT_BATCH_CHUNK: usize = 4_096;

        if origin_cut == 0 {
            return Err("boot_from_view requires nonzero origin_cut".into());
        }
        if self.origin_cut != 0 || self.receipts != 0 || !self.listings.is_empty() {
            return Err("boot_from_view requires a fresh post-witness fold".into());
        }
        if view.cut_u64() != origin_cut {
            return Err(format!(
                "boot_from_view cut mismatch: view is at {}, expected origin_cut {origin_cut}",
                view.cut_u64()
            ));
        }
        self.origin_cut = origin_cut;
        for term in view.all_structural_venue_terms() {
            self.term_clock.declare(term);
        }
        self.term_clock.at = view.last_stamp().map(|stamp| stamp.wall_ns);
        let mut listings: Vec<(Mag, exact::name::Agreement)> = Vec::new();
        for (agreement, first) in view.listing_first_records() {
            let Some(first) = first else {
                return Err("a listing the view holds by no record".into());
            };
            if self.evict_ended && view.is_ended(&agreement) {
                if let Ok((registry, code)) = scoped(agreement.id()) {
                    let claim = self.claims.intern(&ClaimKey { registry, code });
                    self.ended.insert(claim);
                }
            }
            listings.push((first, agreement));
        }
        listings.sort_by(|a, b| {
            by_mag(&a.0, &b.0)
                .then_with(|| a.1.id().registry().cmp(b.1.id().registry()))
                .then_with(|| a.1.id().code().cmp(b.1.id().code()))
        });
        for chunk in listings.chunks(BOOT_BATCH_CHUNK) {
            self.batch(|one| {
                let mut resolver = view.listing_resolver();
                for (_, agreement) in chunk {
                    one.declared(&mut resolver, agreement, false)?;
                }
                if one.evict_ended {
                    for (_, agreement) in chunk {
                        if view.is_ended(agreement) {
                            if view.payout_fix(agreement).is_some() {
                                one.determined(view, agreement)?;
                            }
                            if let Ok((registry, code)) = scoped(agreement.id()) {
                                let claim = one.claims.intern(&ClaimKey { registry, code });
                                one.purge_ended_claim(claim)?;
                            }
                        }
                    }
                }
                Ok(())
            })?;
        }
        drop(listings);
        let mut fixes: Vec<(Mag, exact::name::Agreement)> = view
            .payout_fixes()
            .values()
            .filter_map(|fix| {
                if self.evict_ended {
                    if let Ok((registry, code)) = scoped(fix.listing.id()) {
                        if self
                            .claims
                            .get(&ClaimKey { registry, code })
                            .is_some_and(|id| self.purged.contains(&id))
                        {
                            return None;
                        }
                    }
                }
                Some((fix.record.clone(), fix.listing.clone()))
            })
            .collect();
        fixes.sort_by(|a, b| {
            by_mag(&a.0, &b.0)
                .then_with(|| a.1.id().registry().cmp(b.1.id().registry()))
                .then_with(|| a.1.id().code().cmp(b.1.id().code()))
        });
        for chunk in fixes.chunks(BOOT_BATCH_CHUNK) {
            self.batch(|one| {
                for (_, agreement) in chunk {
                    one.determined(view, agreement)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    /// Fold a whole view: every listing and every determination in the order of the records that
    /// established them, through the same steps a receipt takes.
    pub fn read_view(&mut self, view: &View) -> Result<(), String> {
        for term in view.all_structural_venue_terms() {
            self.term_clock.declare(term);
        }
        self.term_clock.at = view.last_stamp().map(|stamp| stamp.wall_ns);
        let mut order: Vec<(Mag, u8, exact::name::Agreement)> = Vec::new();
        for (agreement, first) in view.listing_first_records() {
            // View preserves the native declaration first and appends
            // inherited support. An older parent cannot establish a child
            // before it was listed, even if every sibling cites that parent.
            let Some(first) = first else {
                return Err("a listing the view holds by no record".into());
            };
            if self.evict_ended && view.is_ended(&agreement) {
                if let Ok((registry, code)) = scoped(agreement.id()) {
                    let claim = self.claims.intern(&ClaimKey { registry, code });
                    self.ended.insert(claim);
                }
            }
            order.push((first, 0, agreement));
        }
        for fix in view.payout_fixes().values() {
            order.push((fix.record.clone(), 1, fix.listing.clone()));
        }
        order.sort_by(|a, b| {
            by_mag(&a.0, &b.0)
                .then(a.1.cmp(&b.1))
                .then_with(|| a.2.id().registry().cmp(b.2.id().registry()))
                .then_with(|| a.2.id().code().cmp(b.2.id().code()))
        });
        for receipt in order.chunk_by(|a, b| a.0 == b.0) {
            self.batch(|one| {
                let mut resolver = view.listing_resolver();
                for (_, kind, agreement) in receipt {
                    if *kind == 0 {
                        one.declared(&mut resolver, agreement, false)?;
                    } else {
                        one.determined(view, agreement)?;
                    }
                }
                Ok(())
            })?;
        }
        if self.evict_ended {
            let ended_ids: Vec<ClaimId> = self.ended.iter().copied().collect();
            self.batch(|one| {
                for claim in ended_ids {
                    one.purge_ended_claim(claim)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    /// The agreement a claim names, where the view holds its listing: asked of the view without
    /// resolving the listing, whose lineage a walk's restatements make long.
    fn agreement_of(&self, view: &View, claim: ClaimId) -> Option<exact::name::Agreement> {
        let key = self.claims.key(claim);
        let agreement = exact::name::Agreement::of(exact::name::Scoped::of(
            key.registry.as_bytes(),
            key.code.as_bytes(),
        ));
        view.holds_listing(&agreement).then_some(agreement)
    }

    fn inherit_membership(&mut self, claim: ClaimId, hidden: Vec<view::Key>) {
        if let Some(old) = self.hidden.get(&claim) {
            if old.as_ref() == hidden {
                return;
            }
            let members = self.cohorts.get_mut(old).expect("the listing's inherited terms");
            members.remove(&claim);
            if members.is_empty() {
                self.cohorts.remove(old);
                for parent in old.iter() {
                    if let Some(groups) = self.inheritors.get_mut(parent) {
                        groups.remove(old);
                        if groups.is_empty() {
                            self.inheritors.remove(parent);
                        }
                    }
                }
            }
            self.hidden.remove(&claim);
        }
        if hidden.is_empty() {
            return;
        }
        let group = match self.cohorts.get_key_value(hidden.as_slice()) {
            Some((key, _)) => Arc::clone(key),
            None => {
                let key: Ancestors = hidden.into();
                for parent in key.iter() {
                    self.inheritors.entry(parent.clone()).or_default().insert(Arc::clone(&key));
                }
                key
            }
        };
        self.cohorts.entry(Arc::clone(&group)).or_default().insert(claim);
        self.hidden.insert(claim, group);
    }

    /// Update the pairings on declaration, amendment and withdrawal. Restate siblings when
    /// the supported places or independent words change.
    fn declared(
        &mut self,
        resolver: &mut view::ListingResolver<'_>,
        agreement: &exact::name::Agreement,
        publication_changed: bool,
    ) -> Result<(), String> {
        let view = resolver.view();
        let claim_key = match scoped(agreement.id()) {
            Ok((registry, code)) => ClaimKey { registry, code },
            Err(why) => {
                return Err(format!("a listing whose name is not UTF-8: {why:?}"));
            }
        };
        let claim = self.claims.intern(&claim_key);
        if self.evict_ended && self.purged.contains(&claim) {
            return Ok(());
        }
        if self.evict_ended && view.is_ended(agreement) {
            self.ended.insert(claim);
        }
        self.declarations.visited += 1;
        // The listing as the view holds it, made once: read here, and restated with it below.
        let (held, lineage) = match CurrentListing::from_batch(resolver, agreement) {
            Some((listing, lineage)) => (Some(listing), lineage),
            None => (None, Vec::new()),
        };
        let mut fresh = match held.as_ref().map(CurrentListing::listing) {
            Some(listing) => {
                let index = self.scope_index.entry(claim_key.registry.clone()).or_default();
                let mut read_env = ReadEnv {
                    symbols: index,
                    last: &mut self.scalar_run,
                    claims: &mut self.claims,
                    strings: &mut self.strings,
                };
                match read(view, listing, &mut read_env, &mut |name, value| {
                    intern(&mut self.names, &mut self.values, name, value)
                }) {
                    Ok(r) => Some(r),
                    Err(why) => {
                        set_reason(&mut self.unread, &mut self.decision.unread, claim, Some(why));
                        None
                    }
                }
            }
            None => {
                // Retired: it ended, and the view keeps its key and nothing it declared
                // (`View::is_retired`). An event stating it again, a crawl of settled events
                // declaring it, changes nothing the view holds, and nothing the fold read of it:
                // its read, its trials and its determination stand as they were.
                if view.is_retired(agreement) {
                    if self.evict_ended {
                        self.purge_ended_claim(claim)?;
                    }
                    return Ok(());
                }
                None
            }
        };
        self.declarations.recomputed += 1;
        let mut hidden = Vec::new();
        for ancestor in lineage.into_iter().skip(1) {
            if fresh.as_ref().is_some_and(|read| read.parents.iter().any(|(registry, code)| {
                registry.as_bytes() == ancestor.0 && code.as_bytes() == ancestor.1
            })) {
                continue;
            }
            hidden.push(ancestor);
        }
        // View visits each ancestor once. Index a repeated inherited set once for
        // the whole cohort, retaining the exact ancestry of every member.
        hidden.sort_unstable();
        self.inherit_membership(claim, hidden);
        if let Some(previous) = self.listings.get(&claim) {
            if Some(&previous.read) == fresh.as_ref() {
                self.declarations.unchanged += 1;
                if publication_changed {
                    let same = fresh.map(|read| (read, previous.written.clone()));
                    return self.restate_listing(view, agreement, claim, same, held);
                }
                return Ok(());
            }
        }
        self.declarations.invalidated += usize::from(self.listings.contains_key(&claim));
        // The family learns what this listing declares, in place of what it declared before.
        let mut moved: Vec<FamilyKey> = Vec::new();
        if let Some(previous) = self.listings.get(&claim) {
            let key = previous.read.family();
            if let Some(family) = self.families.get_mut(&key) {
                family.members.remove(&claim);
                if family.tally(&previous.read, false, &self.listings) {
                    moved.push(key);
                }
            }
        }
        if let Some(read) = &mut fresh {
            let key = read.family();
            let family = self.families.entry(key.clone()).or_insert_with(|| Family {
                terms: Arc::clone(&read.terms),
                ..Family::default()
            });
            read.terms = Arc::clone(&family.terms);
            if let Some(same) = family.scalars.as_ref().filter(|prior| **prior == read.scalars) {
                read.scalars = Arc::clone(same);
            }
            if family.tally(read, true, &self.listings) && !moved.contains(&key) {
                moved.push(key);
            }
            family.members.insert(claim);
        }
        let mut newly_set: BTreeSet<ClaimId> = BTreeSet::new();
        for key in &moved {
            if let Some(family) = self.families.get(key) {
                newly_set.extend(family.members.iter().filter(|&&m| m != claim).copied());
            }
        }
        let mut newly: Vec<ClaimId> = newly_set.into_iter().collect();
        if newly.len() > 1 {
            newly.sort_by(|&a, &b| self.claims.key(a).cmp(self.claims.key(b)));
        }
        let fresh = match fresh {
            Some(read) => {
                let written = self.families[&read.family()].written(&read);
                Some((read, written))
            }
            None => None,
        };
        // An identical read already returned above.
        if fresh.is_some() || self.listings.contains_key(&claim) {
            self.restate_listing(view, agreement, claim, fresh, held)?;
        }
        // Every other listing of a family whose constructions name other coordinates now: its
        // written numbers again, from what it was read with. Nothing it declares is counted
        // again, so no layout moves and nothing recurses; a listing the view states otherwise
        // now is read again by its own declaration.
        for member in newly {
            self.rewritten(view, member)?;
        }
        Ok(())
    }

    /// A listing whose family's constructions name other coordinates now: its written numbers
    /// under the layout as it stands, restated where they changed.
    fn rewritten(&mut self, view: &View, claim: ClaimId) -> Result<(), String> {
        let Some(listed) = self.listings.get(&claim) else {
            return Ok(());
        };
        let written = self.families[&listed.read.family()].written(&listed.read);
        if written == listed.written {
            return Ok(());
        }
        let read = listed.read.clone();
        let Some(agreement) = self.agreement_of(view, claim) else {
            return Ok(());
        };
        self.restate_listing(view, &agreement, claim, Some((read, written)), None)
    }

    fn bind(&mut self, current: &CurrentListing<'_>, read: &Read) -> Result<Binding, String> {
        let view = current.view();
        let listing = current.listing();
        let claim = read.claim;
        let mut documents = Vec::new();
        let mut governing = self.governing_pages(view, read, &mut documents)?;
        if let Some(inline) = self.documents.verify_inline(&read.text)? {
            if !documents.iter().any(|p| Arc::ptr_eq(p, &inline)) {
                documents.push(inline);
            }
        } else if !read.text.trim().is_empty() {
            let inline_key: [u8; 32] = Sha256::digest(read.text.as_bytes()).into();
            self.inline_dependents.entry(inline_key).or_default().insert(claim);
            if self.documents.live_enabled
                && !self.documents.has_inline(&inline_key)
                && self.queued_live_inlines.insert(inline_key)
            {
                self.pending_live_inlines.push((inline_key, read.text.clone()));
            }
        }
        if self.evict_ended && self.ended.contains(&claim) && self.reader.is_none() && !self.keeping {
            governing.clear();
            governing.shrink_to_fit();
        }
        if self.documents.pin.is_some() {
            let previous = self.listings.get(&claim).map(|l| &l.binding.documents);
            let work = &mut self.documents.work;
            work.visited += 1;
            if previous == Some(&documents) {
                work.reused += 1;
                work.unchanged += 1;
            } else {
                work.invalidated += usize::from(previous.is_some());
                work.recomputed += 1;
            }
        }
        let mut evidence = listing.records.iter().max_by(|a, b| by_mag(a, b))
            .ok_or("a listing the view holds by no record")?.clone();
        let settlement = current.compile(&mut self.compiler, &mut |version| {
            if let Ok(key) = scoped(version.source.id()) {
                if let Some(readers) = self.naming.get_mut(&key) {
                    readers.retry = true;
                }
            }
        }).map_err(|why| format!("its terms do not compile: {why}"));
        if let Ok(law) = &settlement {
            for record in &law.records {
                if by_mag(&evidence, record) == Ordering::Less {
                    evidence = record.clone();
                }
            }
        }
        let compiled = match &settlement {
            Ok(settled) => declared_program(settled)?,
            Err(why) => Err(why.clone()),
        };
        let combination = match (&settlement, read.legs.is_empty()) {
            (Ok(settled), false) => {
                let misses = match read.scalars.iter().find(|(name, _)| name == ALLOWED_LEG_MISSES) {
                    Some((_, m)) => m.clone(),
                    None => Q::zero(),
                };
                match payout_key(&settled.asset) {
                    Ok(key) if !settled.witnesses.is_empty() => Some(combination_program(
                        &read.legs,
                        &misses,
                        key,
                        settled.passages(),
                    )?),
                    Ok(_) | Err(_) => None,
                }
            }
            (Ok(_), true) | (Err(_), true | false) => None,
        };
        let declared = match compiled {
            Ok((program, authority)) => {
                self.undeclared.remove(&claim);
                Some((self.programs.intern(program), authority))
            }
            Err(why) => {
                let shared_why = self.strings.intern(&why);
                self.undeclared.insert(claim, shared_why);
                None
            }
        };
        let combination = combination.map(|g| self.programs.intern(g));
        let fixing = match &settlement {
            Ok(law) => law.measurement().and_then(|award| {
                let view::terms::PaysOn::Observation(fixing) = &award.pays_on else {
                    return None;
                };
                Some(Box::new(crate::semantic::observed::ReadFixing {
                    fixing: fixing.clone(),
                    basis: Some(WallAuthority::VenueEnforced {
                        source: format!("{} {}", law.origin, law.term_id),
                    }),
                }))
            }),
            Err(_) => None,
        };
        let non_negative_domain = match &settlement {
            Ok(law) => law.measurement().and_then(|award| {
                matches!(award.domain, exact::certificate::UnderlyingDomain::NonNegative)
                    .then(|| format!("{} {}", law.origin, law.term_id))
            }),
            Err(_) => None,
        };
        Ok(Binding {
            declared,
            fixing,
            non_negative_domain,
            combination,
            governing,
            documents,
            evidence,
        })
    }

    fn rebind(&mut self, claim: ClaimId, binding: Binding) -> Result<(), String> {
        let (clause, changed, fixing_changed, unchanged_rest) = {
            let listed = self
                .listings
                .get_mut(&claim)
                .ok_or("missing publication reader")?;
            let previous = std::mem::replace(&mut listed.binding, binding);
            let changed = previous.declared != listed.binding.declared
                || previous.non_negative_domain != listed.binding.non_negative_domain;
            let fixing_changed = previous.fixing != listed.binding.fixing;
            let unchanged_rest = previous.combination == listed.binding.combination
                && (self.reader.is_none() || previous.governing == listed.binding.governing);
            (listed.read.clause()?, changed, fixing_changed, unchanged_rest)
        };
        let mut touched = BTreeSet::from([clause.clone()]);
        // A source can change the named observation while leaving every
        // payout program intact. Detach any stale fixing anchor and restate so
        // `fixed_on` and cross-venue `CoordinateUnify` / `SemanticWall` edges stay exact.
        if fixing_changed {
            if self.detach_fixing_anchor(claim) {
                let mut incident = BTreeSet::from([clause.clone()]);
                self.graph.connected(&mut incident);
                touched.extend(incident);
            }
            self.fixing_dirty.insert(claim);
            self.graph.restore_changed(BTreeSet::from([clause]));
        }
        if !changed && !fixing_changed && unchanged_rest {
            return Ok(());
        }
        if changed && self.listings.get(&claim).is_some_and(|l| l.determined.is_some()) {
            self.validate_declaration(claim, &mut touched)?;
        }
        self.restate(&touched)
    }

    /// Replace what the fold holds of one listing with `fresh` (or withdraw it), and restate it.
    /// `held` is the listing as the view holds it where the caller already made it; otherwise it is
    /// made here, once.
    fn restate_listing(
        &mut self,
        view: &View,
        agreement: &exact::name::Agreement,
        claim: ClaimId,
        fresh: Option<(Read, Vec<Written>)>,
        held: Option<CurrentListing<'_>>,
    ) -> Result<(), String> {
        let before = self.listings.get(&claim).map(|listed| &listed.read.dependencies);
        let after = fresh.as_ref().map(|(read, _)| &read.dependencies);
        if before != after {
            for source in before.into_iter().flatten() {
                if let Some(readers) = self.naming.get_mut(source) {
                    readers.claims.remove(&claim);
                    if readers.claims.is_empty() {
                        self.naming.remove(source);
                    }
                }
            }
            for key in after.into_iter().flatten() {
                let readers = self.naming.entry(key.clone()).or_insert_with(|| {
                    let source = exact::name::Source::of(exact::name::Scoped::of(
                        key.0.as_bytes(), key.1.as_bytes(),
                    ));
                    Readers {
                        resolution: view.source_resolution(&source),
                        retry: false,
                        claims: BTreeSet::new(),
                    }
                });
                readers.claims.insert(claim);
            }
        }
        let fresh = match fresh {
            Some((read, written)) => {
                let listing = held.or_else(|| CurrentListing::resolve(view, agreement).map(|(l, _)| l))
                    .ok_or("a listing read that the view does not hold")?;
                let binding = self.bind(&listing, &read)?;
                if self.listings.get(&claim).is_some_and(|old| {
                    old.read == read
                        && old.written == written
                        && old.binding.documents == binding.documents
                        && old.binding.combination.is_some() == binding.combination.is_some()
                        && old.binding.non_negative_domain == binding.non_negative_domain
                }) {
                    return self.rebind(claim, binding);
                }
                Some((read, written, listing, binding))
            }
            None => {
                self.undeclared.remove(&claim);
                None
            }
        };
        let mut touched: BTreeSet<ClauseId> = BTreeSet::new();
        let mut dirty: BTreeSet<String> = BTreeSet::new();
        self.fixing_dirty.insert(claim);
        if let Some(previous) = self.listings.remove(&claim) {
            // A new edition can add or withdraw a duration while leaving
            // this claim in the same series group with the same settlement.
            if fresh.as_ref().is_some_and(|(_,_,_,b)| b.documents != previous.binding.documents) {
                self.observed.retract(claim);
            }
            if let Some((_, _, stated)) = &previous.determined {
                self.pair_evidence(&previous.read, stated, false, &mut touched)?;
            }
            if self.detach_anchor(claim) {
                if let Some(later) = &mut self.deferred {
                    later.anchors.insert(previous.read.clause()?);
                } else {
                    let mut incident = BTreeSet::from([previous.read.clause()?]);
                    self.graph.connected(&mut incident);
                    touched.extend(incident);
                }
            }
            self.verbatim_signed.remove(&claim);
            let clause = previous.read.clause()?;
            if let Some(set) = self.by_clause.get_mut(&clause) {
                set.remove(&claim);
            }
            touched.insert(clause);
            for key in previous.families() {
                if let Some(ids) = self.whole_text.get_mut(&key) {
                    if !ids.remove(&claim) {
                        return Err("a declaration missing from its text family".into());
                    }
                    if ids.is_empty() {
                        self.whole_text.remove(&key);
                    }
                    continue;
                }
                let delta = self.aligned.remove(&key, &claim)?;
                touched.extend(self.realigned(&key, &delta)?);
            }
            for (p, scope) in previous.read.parent_entries() {
                let anchor = (Arc::clone(&previous.read.pool), p.clone(), scope.to_owned());
                if self.anchors.get(&anchor) == Some(&claim) {
                    self.anchors.remove(&anchor);
                    for other in self.under.get(p).into_iter().flatten() {
                        if self.evict_ended && self.ended.contains(other) {
                            continue;
                        }
                        if let Some(sibling) = self.listings.get(other) {
                            if sibling.read.pool == previous.read.pool
                                && sibling.read.scope_of(p) == Some(scope)
                            {
                                touched.insert(sibling.read.clause()?);
                            }
                        }
                    }
                }
                if let Some(set) = self.under.get_mut(p) {
                    set.remove(&claim);
                }
                if let Some(set) = self.kinds.get_mut(&(Arc::clone(&previous.read.pool), p.0.clone(), scope.to_owned())) {
                    set.remove(&claim);
                }
            }
            for &(leg, _) in &previous.read.legs {
                if let Some(combinations) = self.combinations_by_leg.get_mut(&leg) {
                    combinations.remove(&claim);
                    if combinations.is_empty() {
                        self.combinations_by_leg.remove(&leg);
                    }
                }
            }
            self.changing(&previous.construction);
            if let Some(c) = self.constructions.get_mut(previous.construction.as_str()) {
                c.members.remove(&claim);
                count(&mut c.offers, PortLayout::of(&previous.written), false);
                if c.failures.remove(&claim).is_some() {
                    for m in &c.members {
                        if self.evict_ended && self.ended.contains(m) {
                            continue;
                        }
                        if let Some(l) = self.listings.get(m) {
                            touched.insert(l.read.clause()?);
                        }
                    }
                }
                let owner_removed = c
                    .source_owner
                    .as_ref()
                    .is_some_and(|(_, owner)| *owner == claim);
                if owner_removed {
                    c.source_owner = None;
                }
                let retracted = match (&previous.determined, &mut c.space) {
                    (Some((_, old_trial, _)), Some(space)) => space.retract_deferred(old_trial),
                    (None, Some(_)) | (Some(_), None) | (None, None) => false,
                };
                if c.members.is_empty() && c.settled_members == 0 {
                    let gone: Vec<Program> = c.programs().to_vec();
                    self.constructions.remove(previous.construction.as_str());
                    if let Some(set) = self.pools.get_mut(&previous.read.pool) {
                        set.remove(previous.construction.as_str());
                    }
                    self.pool_shift(&previous.read.pool, &gone, &[]);
                } else if retracted || (owner_removed && c.space.is_some()) {
                    dirty.insert(previous.construction.as_ref().clone());
                }
            }
        }
        if fresh.is_none() {
            self.observed.withdrawn(claim);
            self.reading_kind.remove(&claim);
            self.without_candidates.remove(&claim);
            self.at_tick_zero.remove(&claim);
        }
        if let Some((read, written, listing, binding)) = fresh {
            set_reason(&mut self.unread, &mut self.decision.unread, claim, None);
            let family = read.family();
            let coordinates: Vec<_> = written.iter().map(|(name, _, _)| name.clone()).collect();
            let construction = self.families.get_mut(&family).ok_or("a listing's missing family")?
                .labels.entry(coordinates).or_insert_with(|| Arc::new(read.construction(&written))).clone();
            // Only operands from a currently retained, cited edition enter
            // the search. They propose series names and whole window lengths.
            // Exact publisher samples, trial matches and disagreement counts
            // still determine whether a fixing can be used. Declared terms
            // retain their own authority.
            self.documents.windows += self.observed.listed_with_documents(
                claim, &read.pool, &construction, &read.text, &read.numerals,
                listing.listing(), &binding.documents,
            );
            let clause = read.clause()?;
            self.by_clause.entry(clause.clone()).or_default().insert(claim);
            for &(leg, _) in &read.legs {
                self.combinations_by_leg.entry(leg).or_default().insert(claim);
            }
            touched.insert(clause);
            for (p, scope) in read.parent_entries() {
                self.under.entry(p.clone()).or_default().insert(claim);
                self.kinds
                    .entry((Arc::clone(&read.pool), p.0.clone(), scope.to_owned()))
                    .or_default()
                    .insert(claim);
            }
            self.changing(&construction);
            let pool = self.pools.entry(Arc::clone(&read.pool)).or_default();
            if !pool.contains(construction.as_str()) {
                pool.insert(Label(Arc::clone(&construction)));
            }
            if !self.constructions.contains_key(construction.as_str()) {
                self.constructions.insert(Label(Arc::clone(&construction)), Construction {
                    form_prefix: Sha256::new().chain_update(construction.as_bytes()).chain_update([0]),
                    pool: Arc::clone(&read.pool),
                    space: None,
                    unexplained: None,
                    members: BTreeSet::new(),
                    settled_members: 0,
                    offers: BTreeMap::new(),
                    literals: None,
                    source_owner: None,
                    failures: BTreeMap::new(),
                    slots: written.len(),
                    strikes: BTreeSet::new(),
                    coordinates: written.iter().map(|(name, _, _)| name.clone()).collect(),
                });
            }
            let numerals: BTreeSet<Vec<u8>> = read
                .numerals
                .iter()
                .map(|(_, span)| read.text.as_bytes()[span.clone()].to_vec())
                .collect();
            let c = self
                .constructions
                .get_mut(construction.as_str())
                .ok_or("a construction just made")?;
            c.members.insert(claim);
            count(&mut c.offers, PortLayout::of(&written), true);
            let shared_literals = match &c.literals {
                Some(prev) => prev.intersection(&numerals).cloned().collect(),
                None => numerals,
            };
            if c.literals.as_ref() != Some(&shared_literals) {
                c.literals = Some(shared_literals);
                if c.space.is_some() {
                    dirty.insert(construction.as_ref().clone());
                }
            }
            let form = form_of(&c.form_prefix, &read);
            let no_strike = c.strikes.is_empty();
            // A combination read by its legs' function names no observation in its own texts.
            let texts = if binding.combination.is_some() { Vec::new() } else { families_of(form, &read) };
            let fields = read.fields.clone();
            let scalar_fields = read.scalar_fields.clone();
            if binding.combination.is_none() && !read.text.trim().is_empty() {
                let claim_key = self.claims.key(claim).clone();
                let settled = view.payout_fix(agreement).is_some() || self.ended.contains(&claim);
                if !settled {
                    self.cross_venue.track_listing(claim_key.clone());
                }
                if self.documents.live_enabled {
                    let text_hash: [u8; 32] = Sha256::digest(read.text.as_bytes()).into();
                    let stamp = (text_hash, settled);
                    if self.indexed_cross_venue_text.get(&claim) != Some(&stamp) {
                        self.indexed_cross_venue_text.insert(claim, stamp);
                        self.pending_cross_venue_listings
                            .push((claim_key, read.text.clone(), settled));
                    }
                }
            }
            self.listings.insert(
                claim,
                Listed {
                    read,
                    written,
                    construction,
                    form,
                    determined: None,
                    binding,
                },
            );
            // One key for every family it is filed in.
            for (key, text) in texts {
                // The alignment table excludes the common head and tail.
                // Even without excluding anything, two texts of fewer than
                // sqrt(cells) tokens always fit. Bytes bound token count.
                let bound = ALIGNMENT_CELLS.isqrt();
                if no_strike && self.aligned.family(&key).is_none()
                    && (text.len() < bound || tokens(&text).len() < bound)
                {
                    self.whole_text.entry(key).or_default().insert(claim);
                    continue;
                }
                self.align_whole(&key)?;
                let delta = self.aligned.add_shared(
                    key.clone(),
                    Member {
                        id: claim,
                        text,
                        fields: fields.clone(),
                    },
                    scalar_fields.clone(),
                )?;
                touched.extend(self.realigned(&key, &delta)?);
            }
            // A determination already folded for it is tried again under what it now declares.
            if view.payout_fix(agreement).is_some() {
                set_reason(&mut self.untried, &mut self.decision.untried, claim, None);
                return self.determined_then(view, agreement, touched, dirty);
            }
        }
        self.sync_all_spaces(dirty, &mut touched)?;
        self.restate(&touched)
    }

    fn determined(&mut self, view: &View, agreement: &exact::name::Agreement) -> Result<(), String> {
        let claim_key = match scoped(agreement.id()) {
            Ok((registry, code)) => ClaimKey { registry, code },
            Err(why) => return Err(format!("a listing whose name is not UTF-8: {why:?}")),
        };
        let existing = self.claims.get(&claim_key);
        if self.evict_ended && existing.is_some_and(|id| self.purged.contains(&id)) {
            return Ok(());
        }
        if !existing.is_some_and(|id| self.listings.contains_key(&id)) {
            // Declared before this fold began, or never: read what the view holds now.
            if view.holds_listing(agreement) && !existing.is_some_and(|id| self.unread.contains_key(&id)) {
                return self.declared(&mut view.listing_resolver(), agreement, false);
            }
            return Ok(());
        }
        self.determined_then(view, agreement, BTreeSet::new(), BTreeSet::new())
    }

    // A declared program must reproduce the actual award. Only a transition
    // into or out of complete validation changes the authority of its siblings.
    fn validate_declaration(
        &mut self,
        claim: ClaimId,
        touched: &mut BTreeSet<ClauseId>,
    ) -> Result<(), String> {
        let listed = &self.listings[&claim];
        let (_, trial, _) = listed.determined.as_ref().ok_or("missing settlement trial")?;
        let failure = if let Some((program, _)) = &listed.binding.declared {
            // A venue may publish a word outcome and later serve terms
            // requiring a measured value. The word still tests word programs.
            // Never manufacture the missing number from the realized payout.
            if let Some(missing) = program.ports().into_iter().find(|port| !trial.history.contains_key(*port)) {
                program.check_shape()?;
                Some(ValidationFailure::MissingInput(missing.to_owned()))
            } else if program.evaluate(&trial.history)? != trial.awards {
                Some(ValidationFailure::DifferentAward)
            } else {
                None
            }
        } else {
            None
        };
        let c = self.constructions.get_mut(listed.construction.as_str()).ok_or("a listing's construction not held")?;
        let certified = c.failures.is_empty();
        if let Some(failure) = failure {
            c.failures.insert(claim, failure);
        } else {
            c.failures.remove(&claim);
        }
        if certified != c.failures.is_empty() {
            for member in &c.members {
                if self.evict_ended && self.ended.contains(member) {
                    continue;
                }
                if let Some(l) = self.listings.get(member) {
                    touched.insert(l.read.clause()?);
                }
            }
        }
        Ok(())
    }

    /// Fold a listing's determination into its construction and its agreements' counts, then
    /// restate every clause that changed.
    fn determined_then(
        &mut self,
        view: &View,
        agreement: &exact::name::Agreement,
        mut touched: BTreeSet<ClauseId>,
        mut dirty: BTreeSet<String>,
    ) -> Result<(), String> {
        let claim_key = match scoped(agreement.id()) {
            Ok((registry, code)) => ClaimKey { registry, code },
            Err(why) => return Err(format!("a listing whose name is not UTF-8: {why:?}")),
        };
        let claim = self.claims.intern(&claim_key);
        let Some(fix) = view.payout_fix(agreement) else {
            self.sync_all_spaces(dirty, &mut touched)?;
            return self.restate(&touched);
        };
        let listed = self.listings.get(&claim).ok_or("a determined listing not read")?;
        if listed.binding.combination.is_some() {
            // Read exactly by its legs' function: its determination tries no program over its
            // text and teaches no reading of it. Counted, by why.
            set_reason(&mut self.untried, &mut self.decision.untried, claim, Some(Untried::Combination));
            if let Some(l) = self.listings.get(&claim) {
                touched.insert(l.read.clause()?);
            }
            self.sync_all_spaces(dirty, &mut touched)?;
            return self.restate(&touched);
        }
        let made = trial(&listed.written, fix)?;
        let construction = Arc::clone(&listed.construction);
        let read = listed.read.clone();
        let written = listed.written.clone();
        let previous = listed.determined.clone();
        let (new_trial, stated) = match made {
            Ok(t) => t,
            Err(why) => {
                set_reason(&mut self.untried, &mut self.decision.untried, claim, Some(why));
                if let Some((_, old_trial, stated)) = previous {
                    self.pair_evidence(&read, &stated, false, &mut touched)?;
                    self.observed.retract(claim);
                    touched.insert(read.clause()?);
                    if let Some(l) = self.listings.get_mut(&claim) {
                        l.determined = None;
                    }
                    self.changing(&construction);
                    if let Some(c) = self.constructions.get_mut(construction.as_str()) {
                        c.failures.remove(&claim);
                        if let Some(space) = &mut c.space {
                            if space.retract_deferred(&old_trial) {
                                dirty.insert(construction.as_ref().clone());
                            }
                        }
                    }
                }
                self.sync_all_spaces(dirty, &mut touched)?;
                return self.restate(&touched);
            }
        };
        set_reason(&mut self.untried, &mut self.decision.untried, claim, None);
        if let Some((_, old, old_stated)) = &previous {
            if *old == new_trial && *old_stated == stated {
                self.sync_all_spaces(dirty, &mut touched)?;
                return self.restate(&touched);
            }
        }
        if let Some((_, _, old_stated)) = &previous {
            self.pair_evidence(&read, old_stated, false, &mut touched)?;
            self.observed.retract(claim);
        }
        if let Some(l) = self.listings.get_mut(&claim) {
            l.determined = Some((fix.record.clone(), new_trial.clone(), stated.clone()));
        }
        // Its determination is a trial of every observation term of its group: the value the
        // venue states, and the decimal places it writes it with.
        if let Some(value) = fix.stated_underlying.as_ref().and_then(|s| s.value.as_ref()) {
            let places = match stated.rsplit_once('.') {
                Some((_, fraction)) => fraction.len(),
                None => 0,
            };
            if let Ok(places) = u32::try_from(places) {
                if self.observed.determined(claim, value, places) {
                    // Its group reads another fixing, or its first: every listing of its
                    // construction is stated again, with the observation that fixing names.
                    if let Some(c) = self.constructions.get(construction.as_str()) {
                        for &member in &c.members {
                            if self.evict_ended && self.ended.contains(&member) {
                                continue;
                            }
                            if let Some(l) = self.listings.get(&member) {
                                touched.insert(l.read.clause()?);
                                self.fixing_dirty.insert(member);
                            }
                        }
                    }
                }
            }
        }
        self.changing(&construction);
        self.validate_declaration(claim, &mut touched)?;
        let c = self
            .constructions
            .get_mut(construction.as_str())
            .ok_or("a listing's construction not held")?;
        let rec = Record(fix.record.clone());
        let takes_source = match &c.source_owner {
            None => true,
            Some((owner_rec, owner_claim)) => {
                owner_rec
                    .cmp(&rec)
                    .then_with(|| self.claims.key(*owner_claim).cmp(&claim_key))
                    == Ordering::Greater
            }
        };
        if takes_source {
            c.source_owner = Some((rec, claim));
        }
        let mut narrowed: Option<(Vec<Program>, Vec<bool>)> = None;
        if previous.is_some() || dirty.contains(construction.as_str()) {
            if let Some((_, old_trial, _)) = &previous {
                if let Some(space) = &mut c.space {
                    space.retract_deferred(old_trial);
                }
            }
            match &mut c.space {
                Some(space) => space.observe_deferred(new_trial.clone())?,
                None => {
                    let keys: Vec<FlowKey> = new_trial.awards.keys().cloned().collect();
                    match source_of(&read, &written, c.literals.as_ref()) {
                        Ok(source) => {
                            let mut space = VersionSpace::new(source, keys)?;
                            space.observe_deferred(new_trial.clone())?;
                            c.space = Some(space);
                        }
                        Err(why) => c.unexplained = Some(format!("source: {why}")),
                    }
                }
            }
            dirty.insert(construction.as_ref().clone());
        } else {
            let before: Vec<Program> = c.programs().to_vec();
            let narrowing = match &mut c.space {
                Some(space) => {
                    if c.unexplained.is_none() {
                        Some(space.observe(new_trial.clone())?)
                    } else {
                        space.observe_deferred(new_trial.clone())?;
                        None
                    }
                }
                None => {
                    let keys: Vec<FlowKey> = new_trial.awards.keys().cloned().collect();
                    match source_of(&read, &written, c.literals.as_ref()) {
                        Ok(source) => {
                            let mut space = VersionSpace::new(source, keys)?;
                            let first = space.observe(new_trial.clone())?;
                            c.space = Some(space);
                            Some(first)
                        }
                        Err(why) => {
                            c.unexplained = Some(format!("source: {why}"));
                            None
                        }
                    }
                }
            };
            match narrowing {
                Some(Narrowing::Unexplained(why)) => c.unexplained = Some(why),
                Some(Narrowing::Narrowed { before, admitted }) => narrowed = Some((before, admitted)),
                Some(Narrowing::Revised { before }) => {
                    let mut alternatives = before;
                    let mut admitted = vec![false; alternatives.len()];
                    for g in c.programs() {
                        alternatives.push(g.clone());
                        admitted.push(true);
                    }
                    narrowed = Some((alternatives, admitted));
                }
                Some(Narrowing::Seeded | Narrowing::Confirmed) | None => {}
            }
            if let Some(space) = &mut c.space {
                space.share(&mut self.programs);
            }
            if c.programs() != before.as_slice() {
                c.strikes = strikes_of(c.programs(), c.slots);
                let pool = c.pool.clone();
                let mut families = BTreeSet::new();
                for member in c.members.clone() {
                    if let Some(l) = self.listings.get(&member) {
                        if !(self.evict_ended && self.ended.contains(&member)) {
                            touched.insert(l.read.clause()?);
                        }
                        families.extend(l.families());
                    }
                }
                for key in families {
                    touched.extend(self.reobserve(&key)?);
                }
                let now: Vec<Program> = match self.constructions.get(construction.as_str()) {
                    Some(c) => c.programs().to_vec(),
                    None => Vec::new(),
                };
                self.pool_shift(&pool, &before, &now);
            }
        }
        // What the settlement teaches, once per determination: within its construction, the
        // programs it left against the ones it refuted; and among its issuer's programs, which
        // ones its texts mean. A listing read at tick zero is counted against what it settled on.
        // Under `evict_ended` with no lesson consumer or weighing reader, skip retaining hundreds
        // of thousands of dead `(claim, record)` tuples in `taught_records`.
        let should_teach = if self.evict_ended && !self.keeping && self.reader.is_none() {
            true
        } else {
            self.taught_records
                .insert((claim, Record(fix.record.clone())))
        };
        if should_teach {
            if let Some((alternatives, admitted)) = narrowed {
                self.teach_narrowing(claim, &fix.record, &new_trial, alternatives, &admitted)?;
            }
            self.teach_reading(claim, &fix.record, &new_trial)?;
            if let Some(read_as) = self.at_tick_zero.remove(&claim) {
                let paid = read_as.iter().any(|g| pays(g, &new_trial));
                let entry = self.tick_zero.entry(Arc::clone(&read.pool)).or_insert((0, 0));
                self.changed_pools.insert(Arc::clone(&read.pool));
                let first = entry.0 == 0;
                entry.0 += 1;
                if !paid {
                    entry.1 += 1;
                }
                self.authority_counts.insert(tick_zero_kind(&read.pool), *entry);
                // The kind's first settled listing gives its readings a measure: they are
                // restated with it. Later counts are stated at lowering ([`Self::lowered`]).
                if first {
                    touched.extend(self.tick_zero_clauses(&read.pool)?);
                }
            }
        }
        self.sync_all_spaces(dirty, &mut touched)?;
        self.pair_evidence(&read, &stated, true, &mut touched)?;
        let paid_positive = new_trial.awards.values().any(Q::is_positive);
        if self.documents.live_enabled && !read.text.trim().is_empty() {
            let text_hash: [u8; 32] = Sha256::digest(read.text.as_bytes()).into();
            let stamp = (text_hash, true);
            if self.indexed_cross_venue_text.get(&claim) != Some(&stamp) {
                self.indexed_cross_venue_text.insert(claim, stamp);
                self.pending_cross_venue_listings
                    .push((claim_key.clone(), read.text.clone(), true));
            }
        }
        if self.cross_venue.observe_settlement(&claim_key, paid_positive) {
            let counts = (self.cross_venue.resolved_pairs, self.cross_venue.disagreements);
            self.authority_counts.insert(CROSS_VENUE_KIND.to_owned(), counts);
            self.changed_authority_kinds.insert(CROSS_VENUE_KIND.to_owned());
            if counts.0 == 1 {
                for linked in self.cross_venue.linked_claims() {
                    if let Some(cid) = self.claims.get(&linked) {
                        if !(self.evict_ended && self.ended.contains(&cid)) {
                            if let Some(l) = self.listings.get(&cid) {
                                touched.insert(l.read.clause()?);
                            }
                        }
                    }
                }
            }
        }
        touched.insert(read.clause()?);
        self.restate(&touched)?;
        if self.evict_ended && self.ended.contains(&claim) {
            self.purge_ended_claim(claim)?;
        }
        Ok(())
    }

    /// Each settled sibling contributes exactly one comparison. Remove the old
    /// comparisons before changing a reading, a parent, or a determination.
    fn pair_evidence(
        &mut self,
        read: &Read,
        stated: &str,
        add: bool,
        touched: &mut BTreeSet<ClauseId>,
    ) -> Result<(), String> {
        for (parent, scope) in read.parent_entries() {
            let kind = (read.pool.clone(), parent.0.clone(), scope.to_owned());
            let key = (read.pool.clone(), parent.clone(), scope.to_owned());
            let (total, values) = self.stated_under.entry(key.clone()).or_default();
            let same = values.entry(stated.to_owned()).or_default();
            let counts = self.counts.entry(kind.clone()).or_default();
            let supported = |(pairs, disagreements)| pairs > 0 && disagreements == 0;
            let before = *counts;
            if add {
                counts.0 += *total;
                counts.1 += *total - *same;
                *total += 1;
                *same += 1;
            } else {
                *total = total.checked_sub(1).ok_or("missing settled sibling")?;
                *same = same.checked_sub(1).ok_or("missing sibling value")?;
                counts.0 = counts.0.checked_sub(*total).ok_or("missing settlement pairs")?;
                counts.1 = counts.1.checked_sub(*total - *same).ok_or("missing conflicting pairs")?;
                if *same == 0 {
                    values.remove(stated);
                }
                if *total == 0 {
                    self.stated_under.remove(&key);
                }
            }
            if before != *counts {
                if (before.1 > 0) != (counts.1 > 0) {
                    super::publication::adjust(&mut self.decision.refuted_kinds, 1, counts.1 > 0);
                }
                self.authority_counts.insert(parent_kind(&kind.0, &kind.1, &kind.2), *counts);
                self.changed_parents.insert(kind.clone());
            }
            if supported(before) != supported(*counts) {
                for member in self.kinds.get(&kind).into_iter().flatten() {
                    if self.evict_ended && self.ended.contains(member) {
                        continue;
                    }
                    if let Some(listed) = self.listings.get(member) {
                        touched.insert(listed.read.clause()?);
                    }
                }
            }
        }
        Ok(())
    }

    /// Reconcile each dirty construction's `VersionSpace` in place: now, or once at the end of
    /// the transition being folded, with zero `Construction.trials` replay and zero member lookups.
    fn sync_all_spaces(
        &mut self,
        dirty: BTreeSet<String>,
        touched: &mut BTreeSet<ClauseId>,
    ) -> Result<(), String> {
        match &mut self.dirty_spaces {
            Some(later) => later.extend(dirty),
            None => {
                for c in dirty {
                    touched.extend(self.sync_space(&c)?);
                }
            }
        }
        Ok(())
    }

    /// Reconcile one construction's `VersionSpace` in place after retractions, revisions, or
    /// literal/source updates, and return the clauses of its live listings to restate.
    fn sync_space(&mut self, construction: &str) -> Result<BTreeSet<ClauseId>, String> {
        let mut touched = BTreeSet::new();
        let Some((label, _)) = self.constructions.get_key_value(construction) else {
            return Ok(touched);
        };
        let label = Arc::clone(&label.0);
        self.changing(&label);
        let canonical_source = {
            let c = self.constructions.get(construction).expect("held construction");
            let listed = c
                .source_owner
                .as_ref()
                .and_then(|(_, cid)| self.listings.get(cid))
                .or_else(|| {
                    c.members
                        .iter()
                        .filter_map(|&m| {
                            let l = self.listings.get(&m)?;
                            let (rec, _, _) = l.determined.as_ref()?;
                            Some((rec, m, l))
                        })
                        .min_by(|(ra, ca, _), (rb, cb, _)| {
                            by_mag(ra, rb)
                                .then_with(|| self.claims.key(*ca).cmp(self.claims.key(*cb)))
                        })
                        .map(|(_, _, l)| l)
                })
                .or_else(|| {
                    c.members
                        .iter()
                        .filter_map(|&m| self.listings.get(&m).map(|l| (m, l)))
                        .min_by(|(a, _), (b, _)| self.claims.key(*a).cmp(self.claims.key(*b)))
                        .map(|(_, l)| l)
                });
            listed.map(|l| source_of(&l.read, &l.written, c.literals.as_ref()))
        };
        let c = self.constructions.get_mut(construction).expect("held construction");
        self.construction_search.visited += 1;
        self.construction_search.recomputed += 1;
        let before: Vec<Program> = c.programs().to_vec();
        if let Some(space) = &mut c.space {
            let mut source_error = None;
            if let Some(res) = canonical_source {
                match res {
                    Ok(new_source) => {
                        space.set_source_deferred(new_source);
                    }
                    Err(why) => {
                        source_error = Some(format!("source: {why}"));
                    }
                }
            }
            if let Some(why) = source_error {
                c.unexplained = Some(why);
            } else {
                space.sync()?;
                if space.trials() == 0 {
                    c.space = None;
                    c.unexplained = None;
                } else {
                    c.unexplained = space.unexplained().map(str::to_owned);
                    space.share(&mut self.programs);
                }
            }
        }
        c.strikes = strikes_of(c.programs(), c.slots);
        let pool = c.pool.clone();
        let mut families = BTreeSet::new();
        for member in &c.members {
            if let Some(l) = self.listings.get(member) {
                if !(self.evict_ended && self.ended.contains(member)) {
                    touched.insert(l.read.clause()?);
                }
                families.extend(l.families());
            }
        }
        for key in families {
            touched.extend(self.reobserve(&key)?);
        }
        let now: Vec<Program> = match self.constructions.get(construction) {
            Some(c) => c.programs().to_vec(),
            None => Vec::new(),
        };
        if before == now {
            self.construction_search.unchanged += 1;
        } else {
            self.construction_search.invalidated += usize::from(!before.is_empty());
        }
        self.pool_shift(&pool, &before, &now);
        Ok(touched)
    }

    /// The lesson of a determination that narrowed or revised its construction's programs:
    /// those the space held, over the listing's texts, the ones paying what was paid against the
    /// ones that would have paid otherwise. Programs reading alike over its texts are one.
    fn teach_narrowing(
        &mut self,
        claim: ClaimId,
        record: &Mag,
        trial: &Trial,
        alternatives: Vec<Program>,
        admitted: &[bool],
    ) -> Result<(), String> {
        let Some(listed) = self.listings.get(&claim) else {
            return Ok(());
        };
        if alternatives.len() != admitted.len() {
            return Err("a narrowing whose programs and verdicts differ in number".into());
        }
        if !self.keeping {
            if !listed.layers().iter().any(|(_, len)| *len > 0) {
                return Err("a case whose texts are all empty".into());
            }
            let leaves = crate::semantic::determination::leaves_over(&listed.slots()?);
            let mut seen = BTreeSet::new();
            let mut distinct = 0usize;
            let mut compatible = 0usize;
            for g in alternatives {
                let target = crate::semantic::determination::program_target(&g, &leaves)?;
                if !seen.insert(target) {
                    continue;
                }
                distinct += 1;
                if pays(&g, trial) {
                    compatible += 1;
                }
            }
            // classified(wire_fact): a choice is between two alternatives at least
            if distinct < 2 {
                return Ok(());
            }
            if compatible == 0 {
                return Err(format!(
                    "all {distinct} candidate interpretations refuted by observed outcomes"
                ));
            }
            if compatible < distinct {
                *self.taught.entry(TASK.into()).or_default() += 1;
            }
            return Ok(());
        }
        let mut candidates: Vec<CandidateInterpretation> = Vec::new();
        for g in alternatives {
            let edges = listed.edges(&g)?;
            if candidates.iter().any(|c| c.edges == edges) {
                continue;
            }
            candidates.push(CandidateInterpretation { edges, program: g });
        }
        // classified(wire_fact): a choice is between two alternatives at least
        if candidates.len() < 2 {
            return Ok(());
        }
        let claim_key = self.claims.key(claim);
        let supervision = derive_supervision(
            format!("{TASK}:{} {}", claim_key.registry, claim_key.code),
            TASK.into(),
            &candidates,
            &[ObservedHistory {
                facts: trial.history.clone(),
                expected: trial.awards.clone(),
            }],
            &[],
            &Bindings::new(),
        )?;
        if let Some(choice) = supervision.choice {
            if !self.keeping {
                *self.taught.entry(choice.task).or_default() += 1;
                return Ok(());
            }
            let taught = Taught {
                programs: candidates.into_iter().map(|c| c.program).collect(),
                layers: listed.layers(),
                slots: listed.slots()?,
                bodies: listed.bodies(),
                construction: listed.construction.as_ref().clone(),
            };
            let evidence = listed.binding.evidence.clone();
            self.teach(claim, evidence, record, choice, taught);
        }
        Ok(())
    }

    /// The reading lesson of a determination: every program its issuer pays by that reads only
    /// what the listing's texts write, over them, the ones paying what was paid against the ones
    /// that would have paid otherwise. Where they all pay alike, or none does, it teaches
    /// nothing.
    fn teach_reading(
        &mut self,
        claim: ClaimId,
        record: &Mag,
        trial: &Trial,
    ) -> Result<(), String> {
        let Some(listed) = self.listings.get(&claim) else {
            return Ok(());
        };
        let candidates = listed.applicable(&self.pool_programs, &mut self.applicable)?;
        let programs = &candidates.programs;
        let compatible: Vec<bool> = programs.iter().map(|g| pays(g, trial)).collect();
        // classified(wire_fact): a choice is between two alternatives at least
        if programs.len() < 2 || !compatible.contains(&true) || !compatible.contains(&false) {
            return Ok(());
        }
        if !self.keeping {
            if !listed.layers().iter().any(|(_, len)| *len > 0) {
                return Err("a case whose texts are all empty".into());
            }
            *self.taught.entry(READING_TASK.into()).or_default() += 1;
            return Ok(());
        }
        let claim_key = self.claims.key(claim);
        let choice = GraphChoice {
            id: format!("{READING_TASK}:{} {}", claim_key.registry, claim_key.code),
            task: READING_TASK.into(),
            alternatives: programs.iter().map(|g| listed.edges(g)).collect::<Result<_, _>>()?,
            compatible,
        }
        .distinguishing()?;
        if !self.keeping {
            *self.taught.entry(choice.task).or_default() += 1;
            return Ok(());
        }
        let taught = Taught {
            programs: programs.to_vec(),
            layers: listed.layers(),
            slots: listed.slots()?,
            bodies: listed.bodies(),
            construction: listed.construction.as_ref().clone(),
        };
        let evidence = listed.binding.evidence.clone();
        self.teach(claim, evidence, record, choice, taught);
        Ok(())
    }

    fn teach(
        &mut self,
        claim: ClaimId,
        evidence: Mag,
        record: &Mag,
        choice: GraphChoice,
        taught: Taught,
    ) {
        *self.taught.entry(choice.task.clone()).or_default() += 1;
        if !self.keeping {
            return;
        }
        let Taught {
            programs,
            layers,
            slots,
            bodies,
            construction,
        } = taught;
        let claim_key = self.claims.key(claim);
        let key = (
            claim_key.registry.as_bytes().to_vec(),
            claim_key.code.as_bytes().to_vec(),
        );
        self.lessons.push((key, Lesson {
            evidence,
            record: record.clone(),
            choice,
            programs,
            layers,
            slots,
            bodies,
            construction,
        }));
    }

    /// The names of the declared numbers some program of `construction` reads: its strikes.
    fn strike_names(&self, construction: &str) -> BTreeSet<String> {
        let Some(c) = self.constructions.get(construction) else {
            return BTreeSet::new();
        };
        c.strikes
            .iter()
            .filter_map(|k| c.coordinates.get(*k).cloned())
            .collect()
    }

    /// Which slots of the text family under `key` name what its listings observe. A slot restates
    /// a strike where the declared fields its fills move with are some, every one of them a strike
    /// of the family's construction, and every sibling aligned to it writes digits there: it names
    /// nothing the strike does not. Every other slot names what is observed (a date, a time, a
    /// place, a name), and so does every slot of a construction no program reads yet.
    fn observing_of(&self, key: &TextFamily) -> Vec<bool> {
        let Some(family) = self.aligned.family(key) else {
            return Vec::new();
        };
        // The strikes of its construction, by the ids their names are held under.
        let strikes: BTreeSet<usize> = match family.ids().find_map(|c| self.listings.get(c)) {
            Some(l) => self
                .strike_names(&l.construction)
                .iter()
                .filter_map(|name| self.names.get(name).copied())
                .collect(),
            None => BTreeSet::new(),
        };
        // A strike slot must have only strike fields and a numeric token
        // in every aligned fill, including those added before it was a strike.
        family.choices().iter().zip(family.nonnumeric())
            .map(|(fields, missing)| {
                *missing != 0 || fields.is_empty() || fields.keys().any(|f| !strikes.contains(f))
            })
            .collect()
    }

    /// The clauses of those of `members` whose verbatim observation the text family under `key`
    /// may have moved: whose spans kept from that family are not the ones they were last read with.
    /// Only that family changed, so only its part of each signature is compared, and the family and
    /// which of its slots name the observation are looked up once.
    fn rekeyed(&mut self, key: &TextFamily, members: &[ClaimId]) -> Result<BTreeSet<ClauseId>, String> {
        let family = self.aligned.family(key);
        let observing = self.observing.get(key);
        let mut touched = BTreeSet::new();
        for &m in members {
            let Some(listed) = self.listings.get(&m) else {
                continue;
            };
            let now = kept_spans(family.and_then(|f| f.fills(&m)), observing);
            if let Some(signed) = self.verbatim_signed.get_mut(&m) {
                if exclusions(&signed.signature, key) == now.as_deref() {
                    continue;
                }
                // A later change in this receipt can restore this text. Check
                // the complete signature once at publication before rehashing.
                signed.dirty = true;
            }
            touched.insert(listed.read.clause()?);
        }
        Ok(touched)
    }

    /// What a change to the text family under `key` restates: of every listing of it where its
    /// template, or which of its slots name the observation, changed (otherwise of the listings
    /// whose fills changed), those whose verbatim observation the change moved.
    fn realigned(
        &mut self,
        key: &TextFamily,
        delta: &FamilyDelta<ClaimId, usize>,
    ) -> Result<BTreeSet<ClauseId>, String> {
        let reshaped = match &delta.template {
            TemplateChange::Same => false,
            TemplateChange::Now(_) | TemplateChange::Gone => true,
        };
        let observing = self.observing_of(key);
        let members: Vec<ClaimId> = match self.aligned.family(key) {
            Some(family) if reshaped || self.observing.get(key) != Some(&observing) => {
                family.ids().copied().collect()
            }
            Some(_) | None => delta.fills.keys().copied().collect(),
        };
        if self.aligned.family(key).is_some() {
            self.observing.insert(key.clone(), observing);
        } else {
            self.observing.remove(key);
        }
        self.rekeyed(key, &members)
    }

    /// A first strike or a text outside the pairwise size proof makes
    /// actual fills relevant. The original texts and field ids still live
    /// on each declaration. Only the final alignment is published.
    fn align_whole(&mut self, key: &TextFamily) -> Result<(), String> {
        let Some(members) = self.whole_text.remove(key) else { return Ok(()) };
        for id in members {
            let listed = self.listings.get(&id).ok_or("a text without its listing")?;
            let (_, text) = listed.read.texts.iter().filter(|(name, _)| name == &key.1)
                .nth(key.2).ok_or("a declaration without its indexed text")?;
            self.aligned.add_shared(
                key.clone(),
                Member { id, text: Arc::clone(text), fields: listed.read.fields.clone() },
                listed.read.scalar_fields.clone(),
            )?;
        }
        Ok(())
    }

    /// The strikes of a family's construction changed: where that changes which of its slots name
    /// the observation, every listing of it to restate.
    fn reobserve(&mut self, key: &TextFamily) -> Result<BTreeSet<ClauseId>, String> {
        if let Some(ids) = self.whole_text.get(key) {
            let first = ids.first().and_then(|id| self.listings.get(id))
                .ok_or("a text family without a declaration")?;
            if self.constructions[first.construction.as_str()].strikes.is_empty() {
                return Ok(BTreeSet::new());
            }
            self.align_whole(key)?;
        }
        let Some(family) = self.aligned.family(key) else {
            self.observing.remove(key);
            return Ok(BTreeSet::new());
        };
        let observing = self.observing_of(key);
        if self.observing.get(key) == Some(&observing) {
            return Ok(BTreeSet::new());
        }
        let members: Vec<ClaimId> = family.ids().copied().collect();
        self.observing.insert(key.clone(), observing);
        self.rekeyed(key, &members)
    }

    /// A listing replacement drops its old key and signature before any
    /// new edges are stated. While that identity stands, its texts and form
    /// are fixed. Only the exact ordered spans excluded from each text can
    /// affect the hash. None (unaligned) differs from an empty exclusion.
    fn verbatim(&self, claim: ClaimId, listed: &Listed) -> Verbatim {
        let texts = families_of(listed.form, &listed.read);
        let mut signature = Signature::new();
        for (family, _) in &texts {
            if self.whole_text.get(family).is_some_and(|ids| ids.contains(&claim)) {
                continue;
            }
            let kept = kept_spans(
                self.aligned.family(family).and_then(|f| f.fills(&claim)),
                self.observing.get(family),
            );
            if !kept.as_ref().is_some_and(Vec::is_empty) {
                signature.insert(family.clone(), kept);
            }
        }
        if let Some(key) = self.verbatim_of.get(&claim) {
            if self.verbatim_signed.get(&claim).is_some_and(|old| old.signature == signature) {
                return Verbatim { key: Arc::clone(key), signature, reused: true };
            }
        }
        let mut key = Sha256::new();
        key.update(listed.form);
        for (family, text) in texts {
            key.update(family.1.len().to_le_bytes());
            key.update(family.1.as_bytes());
            key.update(family.2.to_le_bytes());
            match exclusions(&signature, &family) {
                Some(fills) => {
                    let bytes = text.as_bytes();
                    let mut at = 0;
                    for fill in fills {
                        let kept = &bytes[at..fill.start];
                        key.update(kept.len().to_le_bytes());
                        key.update(kept);
                        at = fill.end;
                    }
                    let rest = &bytes[at..];
                    key.update(rest.len().to_le_bytes());
                    key.update(rest);
                }
                None => {
                    let claim_key = self.claims.key(claim);
                    key.update(claim_key.registry.len().to_le_bytes());
                    key.update(claim_key.registry.as_bytes());
                    key.update(claim_key.code.len().to_le_bytes());
                    key.update(claim_key.code.as_bytes());
                }
            }
        }
        let d: [u8; 32] = key.finalize().into();
        Verbatim { key: Arc::from(hex(&d)), signature, reused: false }
    }

    /// Detach a claim's fixing anchor state (preserving verbatim text anchoring).
    fn detach_fixing_anchor(&mut self, claim: ClaimId) -> bool {
        self.fixing_basis.remove(&claim);
        if let Some(key) = self.fixing_of.remove(&claim) {
            if self.fixed_on.get(&key) == Some(&claim) {
                self.fixed_on.remove(&key);
                if let Some((base_key, _)) = self.fixing_spans.remove(&key) {
                    if let Some(peers) = self.fixing_by_base.get_mut(&base_key) {
                        peers.remove(&key);
                        if peers.is_empty() {
                            self.fixing_by_base.remove(&base_key);
                        }
                    }
                }
                return true;
            }
        }
        false
    }

    /// An anchor leaving its class invalidates every edge to the old span.
    fn detach_anchor(&mut self, claim: ClaimId) -> bool {
        let mut removed = false;
        if let Some(key) = self.verbatim_of.remove(&claim) {
            if self.verbatim.get(&key) == Some(&claim) {
                self.verbatim.remove(&key);
                removed = true;
            }
        }
        removed | self.detach_fixing_anchor(claim)
    }

    /// Re-deduplicate shared `Arc<str>` allocations after restoring from a Meaning root.
    pub(super) fn reintern_strings(&mut self) {
        for listed in self.listings.values_mut() {
            self.strings.intern_shared(&mut listed.read.pool);
        }
        for c in self.constructions.values_mut() {
            self.strings.intern_shared(&mut c.pool);
        }
        for key in self.fixing_of.values_mut() {
            self.strings.intern_shared(key);
        }
        for key in self.verbatim_of.values_mut() {
            self.strings.intern_shared(key);
        }
        for why in self.undeclared.values_mut() {
            self.strings.intern_shared(why);
        }
        self.observed.reintern_strings(&mut self.strings);
    }

    /// State again every listing of each clause: its reading, the numbers its text writes, and
    /// its unifications.
    fn restate(&mut self, clauses: &BTreeSet<ClauseId>) -> Result<(), String> {
        if let Some(later) = &mut self.deferred {
            later.touched.extend(clauses.iter().cloned());
            return Ok(());
        }
        // Groups whose trials moved out are searched again once, here; the listings of any whose
        // fixing changed are stated again with the rest.
        let mut settled = clauses.clone();
        for claim in self.observed.settle() {
            if self.evict_ended && self.ended.contains(&claim) {
                continue;
            }
            self.fixing_dirty.insert(claim);
            if let Some(l) = self.listings.get(&claim) {
                settled.insert(l.read.clause()?);
                if self.graph.tracking && l.binding.fixing.is_none() {
                    self.changed_terms.insert(claim);
                }
            }
        }
        // Re-index changed keys before emitting any edges. Otherwise the
        // first sibling can still see yesterday's anchor during a revision.
        let mut moved = Vec::new();
        // Keep the exact result across anchor removal. Detaching anchors
        // does not change the alignment, text, or construction of a claim.
        let mut checked = BTreeMap::new();
        let mut fixing_cache: FixingCache = HashMap::new();
        for clause in &settled {
            let clause_members: Vec<ClaimId> = self
                .by_clause
                .get(clause)
                .into_iter()
                .flatten()
                .copied()
                .collect();
            for claim in clause_members {
                if self.evict_ended && self.ended.contains(&claim) {
                    self.fixing_dirty.remove(&claim);
                    continue;
                }
                let Some(listed) = self.listings.get(&claim) else { continue };
                let changed = self.verbatim_signed.get(&claim).is_some_and(|s| s.dirty)
                    && self.verbatim_of.get(&claim).is_some_and(|old| {
                        let now = self.verbatim(claim, listed);
                        let changed = *old != now.key;
                        checked.insert(claim, now);
                        changed
                    });
                let fixing_moved = if self.fixing_dirty.remove(&claim) {
                    let fixing = self.fixing_anchor(claim);
                    let moved = self.fixing_of.get(&claim) != fixing.as_ref().map(|(key, _)| key)
                        || self.fixing_basis.get(&claim) != fixing.as_ref().map(|(_, basis)| basis);
                    fixing_cache.insert(claim, fixing);
                    moved
                } else {
                    false
                };
                if changed || fixing_moved {
                    moved.push((claim, clause.clone()));
                }
            }
        }
        let mut incident = BTreeSet::new();
        for (claim, clause) in moved {
            let old_base = self
                .fixing_of
                .get(&claim)
                .and_then(|k| self.fixing_spans.get(k))
                .map(|(b, _)| b.clone());
            if self.detach_anchor(claim) {
                incident.insert(clause);
            }
            if let Some(base_key) = old_base {
                for peer_key in self.fixing_by_base.get(&base_key).into_iter().flatten() {
                    if let Some(&peer_anchor) = self.fixed_on.get(peer_key) {
                        if let Some(l) = self.listings.get(&peer_anchor) {
                            incident.insert(l.read.clause()?);
                        }
                    }
                }
            }
        }
        self.graph.connected(&mut incident);
        settled.extend(incident);
        let clauses = &settled;
        // Every clause's edges, then one delta: the graph walks each component they touch once.
        let mut deltas: Vec<(ClauseId, Vec<HyperEdge>)> = Vec::with_capacity(clauses.len());
        let mut delta_pos: HashMap<ClauseId, usize> = HashMap::with_capacity(clauses.len());
        let mut peer_restates: BTreeSet<ClauseId> = BTreeSet::new();
        for clause in clauses {
            let mut members: Vec<ClaimId> = self
                .by_clause
                .get(clause)
                .into_iter()
                .flatten()
                .copied()
                .collect();
            if members.len() > 1 {
                members.sort_by(|&a, &b| self.claims.key(a).cmp(self.claims.key(b)));
            }
            let mut edges: Vec<HyperEdge> = Vec::new();
            let mut seen_written: HashSet<CoordSpan> = HashSet::new();
            for claim in members {
                self.edges_of(
                    claim,
                    &mut edges,
                    &mut seen_written,
                    &mut fixing_cache,
                    checked.remove(&claim),
                    &mut peer_restates,
                )?;
            }
            delta_pos.insert(clause.clone(), deltas.len());
            deltas.push((clause.clone(), edges));
        }
        // Any existing dominating fixing anchor whose newly-registered subordinate peer arrived
        // in this pass restates once now so cross-horizon `SemanticWall`s are identical regardless
        // of same-batch or cross-batch arrival order (`ACCEPTANCE.md` D1).
        if !peer_restates.is_empty() {
            let mut ignored = BTreeSet::new();
            for clause in peer_restates {
                let mut members: Vec<ClaimId> = self
                    .by_clause
                    .get(&clause)
                    .into_iter()
                    .flatten()
                    .copied()
                    .collect();
                if members.len() > 1 {
                    members.sort_by(|&a, &b| self.claims.key(a).cmp(self.claims.key(b)));
                }
                let mut edges: Vec<HyperEdge> = Vec::new();
                let mut seen_written: HashSet<CoordSpan> = HashSet::new();
                for claim in members {
                    self.edges_of(
                        claim,
                        &mut edges,
                        &mut seen_written,
                        &mut fixing_cache,
                        None,
                        &mut ignored,
                    )?;
                }
                if let Some(&pos) = delta_pos.get(&clause) {
                    deltas[pos].1 = edges;
                } else {
                    delta_pos.insert(clause.clone(), deltas.len());
                    deltas.push((clause, edges));
                }
            }
        }
        self.graph.apply_clause_deltas(deltas)?;
        // A confirmation changes the weight of a construction even when it
        // leaves every candidate program intact. Publish the count separately.
        for Label(name) in std::mem::take(&mut self.recount) {
            let kind = construction_kind(&name);
            if let Some(c) = self.constructions.get(name.as_str()) {
                self.decision.account(c, true);
                let trials = u64::try_from(c.total_trials()).map_err(|_| "a trial count")?;
                if trials > 0 {
                    let current = (trials, 0);
                    if self.authority_counts.insert(kind, current) != Some(current) {
                        self.changed_trials.insert(name.as_ref().clone());
                    }
                    continue;
                }
            }
            // Losing the final trial rebuilds the construction's programs.
            self.authority_counts.remove(&kind);
        }
        Ok(())
    }

    fn edges_of(
        &mut self,
        claim: ClaimId,
        edges: &mut Vec<HyperEdge>,
        seen_written: &mut HashSet<CoordSpan>,
        fixing_cache: &mut FixingCache,
        checked: Option<Verbatim>,
        peer_restates: &mut BTreeSet<ClauseId>,
    ) -> Result<(), String> {
        self.reading_kind.remove(&claim);
        self.without_candidates.remove(&claim);
        if self.evict_ended && self.ended.contains(&claim) {
            self.at_tick_zero.remove(&claim);
            return Ok(());
        }
        let Some(listed) = self.listings.get(&claim) else {
            return Ok(());
        };
        let claim_key = Arc::clone(self.claims.arc(claim));
        // A combination: what it pays is a function of the legs it declares, by the venue's own
        // declaration. That function is its whole reading: it is read as no program over its
        // texts, at tick zero or after.
        if let Some(program) = &listed.binding.combination {
            let mut leg_ids: Vec<ClaimId> = listed.read.legs.iter().map(|&(leg, _)| leg).collect();
            leg_ids.push(claim);
            let distinct: BTreeSet<ClaimId> = leg_ids.iter().copied().collect();
            if distinct.len() == leg_ids.len() {
                let claims: Vec<ClaimKey> = leg_ids
                    .iter()
                    .map(|&id| self.claims.key(id).clone())
                    .collect();
                edges.push(HyperEdge {
                    id: format!("combination {} {}", claim_key.registry, claim_key.code),
                    stratum: Stratum::CorpusDeclaration,
                    kind: HyperEdgeKind::ResolutionFactor {
                        claims,
                        allowed: Allowed::Function {
                            program: program.clone(),
                        },
                        authority: WallAuthority::VenueEnforced {
                            source: format!("{} declared legs", listed.read.pool),
                        },
                    },
                });
                return Ok(());
            }
        }
        let construction = self.constructions.get(listed.construction.as_str());
        let validated = construction.is_some_and(|c| c.failures.is_empty());
        // Its declared program where every trial of declared terms in the construction
        // replays exactly: certified, its own, shared with no other listing. Otherwise its
        // construction's programs induced from settlements: credal, one choice for all of them.
        // Otherwise, at tick zero, every program its issuer pays by that reads only what its
        // texts write: credal, one choice for its construction, counted on its issuer's settled
        // tick-zero readings.
        let mut uniform = None;
        let (programs, shared, basis, tick_zero): (
            Arc<[Program]>,
            Option<String>,
            Option<WallAuthority>,
            bool,
        ) = match (&listed.binding.declared, validated) {
            (Some((program, authority)), true) => {
                (Arc::from([program.clone()]), None, Some(authority.clone()), false)
            }
            (Some(_), false) | (None, true | false) => match construction {
                Some(c) if !c.programs().is_empty() => (
                    Arc::from(c.programs()),
                    Some(listed.construction.as_ref().clone()),
                    Some(WallAuthority::Inferred {
                        reader_version: self.version.clone(),
                        kind: construction_kind(&listed.construction),
                        pairs: u64::try_from(c.total_trials()).map_err(|_| "a trial count")?,
                        disagreements: 0,
                    }),
                    false,
                ),
                // Its construction's own determinations refute every program of the search
                // language, its issuer's included: it is read as none of them.
                Some(c) if c.unexplained.is_some() => return Ok(()),
                Some(_) | None => {
                    let reader_version = match &self.reader {
                        Some(r) => r.version(),
                        None => match &self.live_weigh_version {
                            Some(v) => v.clone(),
                            None => self.version.clone(),
                        },
                    };
                    let basis = match self.tick_zero.get(&listed.read.pool) {
                        Some(&(pairs, disagreements)) if pairs > 0 => {
                            Some(WallAuthority::Inferred {
                                reader_version,
                                kind: tick_zero_kind(&listed.read.pool),
                                pairs,
                                disagreements,
                            })
                        }
                        Some(_) | None => None,
                    };
                    let candidates = listed.applicable(&self.pool_programs, &mut self.applicable)?;
                    let programs = Arc::clone(&candidates.programs);
                    if self.reader.is_none() && self.live_weigh_version.is_none() {
                        uniform = Some(candidates);
                    }
                    (
                        programs,
                        Some(listed.construction.as_ref().clone()),
                        basis,
                        true,
                    )
                }
            },
        };
        if basis.as_ref().is_some_and(|b| b.validate().is_err()) {
            return Ok(());
        }
        // Declared and induced programs must bind even when no reader weighs them.
        if !tick_zero {
            let offered = listed.offered();
            for program in programs.iter() {
                if let Some(missing) = program.ports().iter().find(|port| !offered.contains_key(**port)) {
                    return Err(format!("{} {} lacks program input {missing}", claim_key.registry, claim_key.code));
                }
            }
        }
        if programs.is_empty() {
            if tick_zero {
                self.without_candidates.insert(claim);
            }
            return Ok(());
        }
        let coords = listed.read.coords(&listed.written)?;
        let undetermined = listed.determined.is_none();
        let citation = (!listed.binding.documents.is_empty()).then(|| {
            let mut h = Sha256::new();
            for doc in &listed.binding.documents {
                if let Some(span) = doc.spans.first() {
                    h.update(span.model);
                    h.update(span.document);
                } else if let Some(cls) = doc.classifications.first() {
                    h.update(cls.model);
                    h.update(cls.document);
                }
            }
            hex(&h.finalize().into())
        });
        let (alternatives, weighed) = if let Some(held) = uniform.as_ref().and_then(|c| c.uniform.get()) {
            (Arc::clone(held), (programs.len() > 1).then_some(false))
        } else {
            let (weights, weigher, weighed) = self.weights(claim, &programs)?;
            let alternatives: Arc<[CredalAlternative]> = programs.iter().cloned()
                .zip(weights)
                .enumerate()
                .map(|(i, (program, weight))| CredalAlternative {
                    label: format!("{weigher} reading {i}"),
                    weight,
                    program,
                })
                .collect();
            if let Some(candidates) = uniform {
                candidates.uniform.get_or_init(|| Arc::clone(&alternatives));
            }
            (alternatives, weighed)
        };
        self.reading_kind.insert(claim, (tick_zero, weighed));
        if tick_zero && undetermined {
            self.at_tick_zero.insert(claim, programs.clone());
        }
        let id = |what: &str| format!("{what} {} {}", claim_key.registry, claim_key.code);
        edges.push(HyperEdge {
            id: match citation {
                Some(hash) => format!("{} native {hash}", id("reading")),
                None => id("reading"),
            },
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                claim: (*claim_key).clone(),
                construction: shared,
                basis,
                coords: coords.clone(),
                alternatives,
            },
        });
        let Some(listed) = self.listings.get(&claim) else {
            return Ok(());
        };
        for (k, (_, coordinate, _)) in listed.written.iter().enumerate() {
            let span = coords.get(k + 1).ok_or("a written coordinate with no span")?;
            if !seen_written.insert(span.clone()) {
                continue;
            }
            let edge_id = format!("writes {} {} {}", span.layer, span.bytes.start, span.bytes.end);
            let kind = match coordinate {
                Coordinate::Number(value) => HyperEdgeKind::FactualObservation {
                    coord: span.clone(),
                    value: value.clone(),
                },
                Coordinate::Word(word) => HyperEdgeKind::FactualWord {
                    coord: span.clone(),
                    word: Arc::clone(word),
                },
            };
            edges.push(HyperEdge {
                id: edge_id,
                stratum: Stratum::FactualRecord,
                kind,
            });
        }
        let observation = coords.first().ok_or("a listing with no observation")?.clone();
        if let Some(source) = &listed.binding.non_negative_domain {
            edges.push(HyperEdge {
                id: id("domain non_negative"),
                stratum: Stratum::DefinitionalEquality,
                kind: HyperEdgeKind::SemanticWall {
                    coords: vec![observation.clone()],
                    predicate: non_negative_wall_predicate(),
                    authority: WallAuthority::VenueEnforced {
                        source: source.clone(),
                    },
                },
            });
        }
        // By its texts: the first listing read with the same verbatim observation.
        // Every text/template/observing edit goes through rekeyed. A
        // determination or a program change alone leaves these bytes intact.
        self.text_keys.visited += 1;
        let current = self.verbatim_of.get(&claim).filter(|_| {
            self.verbatim_signed.get(&claim).is_some_and(|s| !s.dirty)
        });
        let key = if let Some(key) = current {
            self.text_keys.reused += 1;
            self.text_keys.unchanged += 1;
            Arc::clone(key)
        } else {
            let Verbatim { key, signature, reused } = match checked {
                Some(now) => now,
                None => self.verbatim(claim, listed),
            };
            let key = self.strings.intern(&key);
            self.text_keys.recomputed += usize::from(!reused);
            self.text_keys.reused += usize::from(reused);
            self.text_keys.invalidated += usize::from(!reused && self.verbatim_signed.contains_key(&claim));
            self.text_keys.unchanged += usize::from(reused || self.verbatim_of.get(&claim) == Some(&key));
            self.verbatim_of.insert(claim, Arc::clone(&key));
            self.verbatim_signed.insert(claim, SignedText { signature, dirty: false });
            key
        };
        let anchor = *self.verbatim.entry(key).or_insert(claim);
        if anchor != claim {
            if let Some(a) = self.listings.get(&anchor) {
                let left = a.read.coords(&a.written)?.first().ok_or("an anchor with no observation")?.clone();
                if left != observation {
                    let listed = self.listings.get(&claim).ok_or("a listing just read")?;
                    edges.push(HyperEdge {
                        id: id("verbatim observation"),
                        stratum: Stratum::DefinitionalEquality,
                        kind: HyperEdgeKind::CoordinateUnify {
                            left,
                            right: observation.clone(),
                            authority: WallAuthority::Compiled {
                                compiler: self.version.clone(),
                                evidence: vec![a.read.layer(), listed.read.layer()],
                            },
                        },
                    });
                }
            }
        }
        // By its fixing: the first listing, of any venue, paying on the same fixing. Two listings
        // on one series, window, rounding and instant pay on one number, whatever their venues or
        // constructions. Where both fixings are certified (a venue's terms, or terms compiled from
        // the listing's own words), the join is certified; where either is induced from recorded
        // values, it is credal, counted on the trials that term was held to.
        let claim_fixing = match fixing_cache.get(&claim) {
            Some(cached) => cached.clone(),
            None if self.fixing_dirty.remove(&claim) => {
                let computed = self.fixing_anchor(claim);
                fixing_cache.insert(claim, computed.clone());
                computed
            }
            None => self
                .fixing_of
                .get(&claim)
                .and_then(|key| self.fixing_basis.get(&claim).map(|basis| (Arc::clone(key), Arc::clone(basis)))),
        };
        if let Some((fixing, basis)) = claim_fixing {
            self.fixing_of.insert(claim, Arc::clone(&fixing));
            self.fixing_basis.insert(claim, Arc::clone(&basis));
            let newly_anchored = !self.fixed_on.contains_key(&fixing);
            let anchor = *self.fixed_on.entry(Arc::clone(&fixing)).or_insert(claim);
            if anchor == claim {
                if newly_anchored && !self.fixing_spans.contains_key(&fixing) {
                    if let Some(read) = self.observation_term_id(claim) {
                        if let Some((base_key, span)) = extract_fixing_order_spec(&read.fixing) {
                            let dominating_anchors: Vec<ClaimId> = self
                                .fixing_by_base
                                .get(&base_key)
                                .into_iter()
                                .flatten()
                                .filter_map(|peer_key| {
                                    let (_, peer_span) = self.fixing_spans.get(peer_key)?;
                                    if !fixing_span_dominates(peer_span, &span) {
                                        return None;
                                    }
                                    let &peer_anchor = self.fixed_on.get(peer_key)?;
                                    (peer_anchor != claim
                                        && !(self.evict_ended && self.ended.contains(&peer_anchor)))
                                        .then_some(peer_anchor)
                                })
                                .collect();
                            for peer_anchor in dominating_anchors {
                                if let Some(l) = self.listings.get(&peer_anchor) {
                                    peer_restates.insert(l.read.clause()?);
                                }
                            }
                            self.fixing_by_base
                                .entry(base_key.clone())
                                .or_default()
                                .insert(Arc::clone(&fixing));
                            self.fixing_spans.insert(Arc::clone(&fixing), (base_key, span));
                        }
                    }
                }
                // Canonical fixing anchor: emit O(1) cross-horizon ordering `SemanticWall`s
                // (`x0 >= x1`) against every dominated fixing sharing the identical pre-rounding
                // base statistic (`series`, `seconds`, `interval`, `trim`).
                let my_order = self.fixing_spans.get(&fixing).cloned();
                if let Some((base_key, my_span)) = my_order {
                    let peers: Vec<(Arc<str>, ClaimId)> = self
                        .fixing_by_base
                        .get(&base_key)
                        .into_iter()
                        .flatten()
                        .filter(|other_key| *other_key != &fixing)
                        .filter_map(|other_key| {
                            let (_, other_span) = self.fixing_spans.get(other_key)?;
                            if !fixing_span_dominates(&my_span, other_span) {
                                return None;
                            }
                            let &other_anchor = self.fixed_on.get(other_key)?;
                            if other_anchor == claim
                                || (self.evict_ended && self.ended.contains(&other_anchor))
                            {
                                return None;
                            }
                            Some((Arc::clone(other_key), other_anchor))
                        })
                        .collect();
                    for (other_fixing, other_anchor) in peers {
                        let other_basis = match fixing_cache.get(&other_anchor) {
                            Some(cached) => cached.as_ref().map(|(_, b)| Arc::clone(b)),
                            None => match self.fixing_basis.get(&other_anchor) {
                                Some(b) => Some(Arc::clone(b)),
                                None => {
                                    let computed = self.fixing_anchor(other_anchor);
                                    let b = computed.as_ref().map(|(_, b)| Arc::clone(b));
                                    fixing_cache.insert(other_anchor, computed);
                                    b
                                }
                            },
                        };
                        if let (Some(other_listed), Some(other_basis)) =
                            (self.listings.get(&other_anchor), other_basis)
                        {
                            let other_obs = other_listed
                                .read
                                .coords(&other_listed.written)?
                                .first()
                                .ok_or("a dominated fixing anchor with no observation")?
                                .clone();
                            let listed = self.listings.get(&claim).ok_or("a listing just read")?;
                            let wall_auth = if basis.certified() && other_basis.certified() {
                                Some((
                                    Stratum::DefinitionalEquality,
                                    WallAuthority::Compiled {
                                        compiler: format!("{} fixing order", self.version),
                                        evidence: vec![
                                            fixing.as_ref().to_owned(),
                                            other_fixing.as_ref().to_owned(),
                                            basis_source(&basis),
                                            basis_source(&other_basis),
                                        ],
                                    },
                                ))
                            } else {
                                let pairs = [basis.as_ref(), other_basis.as_ref()]
                                    .iter()
                                    .filter_map(|b| match b {
                                        WallAuthority::Inferred { pairs, .. } => Some(*pairs),
                                        WallAuthority::VenueEnforced { .. }
                                        | WallAuthority::Compiled { .. } => None,
                                    })
                                    .min();
                                pairs.filter(|n| *n > 0).map(|pairs| {
                                    (
                                        Stratum::NormativeConsequence,
                                        WallAuthority::Inferred {
                                            reader_version: self.version.clone(),
                                            kind: format!(
                                                "fixing order among observations of {}",
                                                listed.read.pool
                                            ),
                                            pairs,
                                            disagreements: 0,
                                        },
                                    )
                                })
                            };
                            if let (true, Some((stratum, authority))) =
                                (observation != other_obs, wall_auth)
                            {
                                edges.push(HyperEdge {
                                    id: format!(
                                        "fixing order {} >= {} of {} {}",
                                        fixing, other_fixing, claim_key.registry, claim_key.code
                                    ),
                                    stratum,
                                    kind: HyperEdgeKind::SemanticWall {
                                        coords: vec![observation.clone(), other_obs],
                                        predicate: ge_wall_predicate(),
                                        authority,
                                    },
                                });
                            }
                        }
                    }
                }
            }
            if anchor != claim {
                let anchored = match fixing_cache.get(&anchor) {
                    Some(cached) => cached.as_ref().map(|(_, b)| Arc::clone(b)),
                    None => match self.fixing_basis.get(&anchor) {
                        Some(basis) => Some(Arc::clone(basis)),
                        None => {
                            let computed = self.fixing_anchor(anchor);
                            let basis = computed.as_ref().map(|(_, b)| Arc::clone(b));
                            fixing_cache.insert(anchor, computed);
                            basis
                        }
                    },
                };
                if let (Some(a), Some(anchored)) = (self.listings.get(&anchor), anchored) {
                    let left = a.read.coords(&a.written)?.first().ok_or("an anchor with no observation")?.clone();
                    let listed = self.listings.get(&claim).ok_or("a listing just read")?;
                    let authority = if anchored.certified() && basis.certified() {
                        Some((Stratum::DefinitionalEquality, WallAuthority::Compiled {
                            compiler: format!("{} one fixing", self.version),
                            evidence: vec![fixing.as_ref().to_owned(), basis_source(&anchored), basis_source(&basis)],
                        }))
                    } else {
                        let pairs = [anchored.as_ref(), basis.as_ref()].iter().filter_map(|b| match b {
                            WallAuthority::Inferred { pairs, .. } => Some(*pairs),
                            WallAuthority::VenueEnforced { .. } | WallAuthority::Compiled { .. } => None,
                        }).min();
                        pairs.filter(|n| *n > 0).map(|pairs| (Stratum::NormativeConsequence, WallAuthority::Inferred {
                            reader_version: self.version.clone(),
                            kind: format!(
                                "listings of {} whose recorded values reproduce one fixing read one observation",
                                listed.read.pool
                            ),
                            pairs,
                            disagreements: 0,
                        }))
                    };
                    if let (true, Some((stratum, authority))) = (left != observation, authority) {
                        edges.push(HyperEdge {
                            id: id("observation on one fixing"),
                            stratum,
                            kind: HyperEdgeKind::CoordinateUnify { left, right: observation.clone(), authority },
                        });
                    }
                }
            }
            // Cross-oracle empirical basis wall in calibrated credal K (`ACCEPTANCE.md` D4/C2):
            // couples distinct publishers (e.g. CF Benchmarks vs. Chainlink) settling on the same
            // UTC instant using the live empirical basis band `[min_diff, max_diff]`.
            if let Some(read_fixing) = self.observation_term_id(claim) {
                if let Some((series, end_ns)) = extract_fixing_point(&read_fixing.fixing) {
                    let si_key = (series.clone(), end_ns);
                    let prev_si = self.claim_series_instant.insert(claim, si_key.clone());
                    if let Some(old) = prev_si {
                        if old != si_key {
                            if let Some(set) = self.fixed_by_series_instant.get_mut(&old) {
                                set.remove(&claim);
                                if set.is_empty() {
                                    self.fixed_by_series_instant.remove(&old);
                                }
                            }
                        }
                    }
                    self.fixed_by_series_instant
                        .entry(si_key)
                        .or_default()
                        .insert(claim);
                    for (peer_series, samples, min_diff, max_diff) in
                        self.oracle_basis.coupled_peers(&series)
                    {
                        let peer_ids: Vec<ClaimId> = self
                            .fixed_by_series_instant
                            .get(&(peer_series.clone(), end_ns))
                            .into_iter()
                            .flatten()
                            .copied()
                            .collect();
                        for peer_id in peer_ids {
                            if peer_id == claim
                                || (self.evict_ended && self.ended.contains(&peer_id))
                            {
                                continue;
                            }
                            let peer_key = self.claims.key(peer_id).clone();
                            let Some(peer_listed) = self.listings.get(&peer_id) else {
                                continue;
                            };
                            if *claim_key >= peer_key {
                                // Order-invariant emission (`ACCEPTANCE.md` D1): the lexicographically
                                // smaller claim anchors the basis wall; restate it when its peer
                                // arrives later.
                                peer_restates.insert(peer_listed.read.clause()?);
                                continue;
                            }
                            let Some(peer_obs) =
                                peer_listed.read.coords(&peer_listed.written)?.into_iter().next()
                            else {
                                continue;
                            };
                            if peer_obs == observation {
                                continue;
                            }
                            let kind = oracle_basis_kind(&series, &peer_series);
                            self.authority_counts.entry(kind.clone()).or_insert((samples, 0));
                            edges.push(HyperEdge {
                                id: format!(
                                    "oracle basis {} {} vs {} {}",
                                    claim_key.registry,
                                    claim_key.code,
                                    peer_key.registry,
                                    peer_key.code
                                ),
                                stratum: Stratum::NormativeConsequence,
                                kind: HyperEdgeKind::SemanticWall {
                                    coords: vec![observation.clone(), peer_obs],
                                    predicate: basis_band_wall_predicate(&min_diff, &max_diff),
                                    authority: WallAuthority::Inferred {
                                        reader_version: self.version.clone(),
                                        kind,
                                        pairs: samples,
                                        disagreements: 0,
                                    },
                                },
                            });
                        }
                    }
                }
            }
        }
        // Cross-venue zero-decode semantic settlement coupling in calibrated credal K (`ACCEPTANCE.md` D3/D4).
        // Gate edge emission strictly on `resolved_pairs > 0` (`WallAuthority::validate` refuses
        // unmeasured inferred walls with `pairs == 0`); verified links remain registered in
        // `CrossVenueIndex` so the first settled cross-venue pair activates them immediately.
        if self.cross_venue.resolved_pairs > 0 {
            let cv_links: Vec<CrossVenueLink> = self
                .cross_venue
                .anchored_links(&claim_key)
                .into_iter()
                .cloned()
                .collect();
            for link in cv_links {
                let Some(peer_id) = self.claims.get(&link.right) else {
                    continue;
                };
                if !self.listings.contains_key(&peer_id)
                    || (self.evict_ended && self.ended.contains(&peer_id))
                {
                    continue;
                }
                edges.push(HyperEdge {
                    id: format!(
                        "cross-venue {} {} <-> {} {}",
                        link.left.registry, link.left.code, link.right.registry, link.right.code
                    ),
                    stratum: Stratum::NormativeConsequence,
                    kind: HyperEdgeKind::ResolutionFactor {
                        claims: vec![link.left, link.right],
                        allowed: cross_venue_allowed_rows(link.kind),
                        authority: WallAuthority::Inferred {
                            reader_version: link.reader_version,
                            kind: CROSS_VENUE_KIND.to_owned(),
                            pairs: self.cross_venue.resolved_pairs,
                            disagreements: self.cross_venue.disagreements,
                        },
                    },
                });
            }
        }
        // Choose the anchor from the whole receipt, before counting any
        // unifications. Within one cut, declaration order carries no evidence.
        // Keep that witness until withdrawn so later pages need no rewrites.
        let listed = self.listings.get(&claim).ok_or("a listing just read")?;
        for (p, scope) in listed.read.parent_entries() {
            let Some(&(pairs, disagreements)) = self.counts.get(&(Arc::clone(&listed.read.pool), p.0.clone(), scope.to_owned())) else {
                continue;
            };
            if pairs == 0 || disagreements > 0 {
                continue;
            }
            let anchor = match self.anchors.entry((Arc::clone(&listed.read.pool), p.clone(), scope.to_owned())) {
                std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    // A declared leg function has no text observation. Its
                    // membership still carries inheritance and withdrawals,
                    // but cannot witness what its siblings observe.
                    // Choose the lexicographically smallest ClaimKey so declaration arrival order
                    // never biases anchor selection (`ACCEPTANCE.md` D1).
                    let Some(&first) = self
                        .under
                        .get(p)
                        .into_iter()
                        .flatten()
                        .filter(|member| {
                            !(self.evict_ended && self.ended.contains(*member))
                                && self.listings.get(*member).is_some_and(|l| {
                                    l.read.pool == listed.read.pool
                                        && l.binding.combination.is_none()
                                        && l.read.scope_of(p) == Some(scope)
                                })
                        })
                        .min_by(|&&a, &&b| self.claims.key(a).cmp(self.claims.key(b)))
                    else {
                        if listed.binding.combination.is_some() {
                            continue;
                        }
                        return Err("a parent agreement without its indexed member".into());
                    };
                    *entry.insert(first)
                }
            };
            if anchor == claim {
                continue;
            }
            let Some(a) = self.listings.get(&anchor) else {
                continue;
            };
            let left = a.read.coords(&a.written)?.first().ok_or("an anchor with no observation")?.clone();
            if left == observation {
                continue;
            }
            edges.push(HyperEdge {
                id: format!("observation under {} {} of {} {}", p.0, p.1, claim_key.registry, claim_key.code),
                stratum: Stratum::NormativeConsequence,
                kind: HyperEdgeKind::CoordinateUnify {
                    left,
                    right: observation.clone(),
                    authority: WallAuthority::Inferred {
                        reader_version: self.version.clone(),
                        kind: parent_kind(&listed.read.pool, &p.0, scope),
                        pairs,
                        disagreements,
                    },
                },
            });
        }
        Ok(())
    }

    fn changing(&mut self, name: &Arc<String>) {
        if self.recount.insert(Label(Arc::clone(name))) {
            if let Some(c) = self.constructions.get(name.as_str()) {
                self.decision.account(c, false);
            }
        }
    }

    /// Read the aggregate maintained by each completed transition.
    pub fn decision_census(&mut self) -> &DecisionCensus {
        self.decision.origin_cut = self.origin_cut;
        self.decision.evict_ended = self.evict_ended;
        self.decision.listings = self.listings.len();
        self.decision.constructions = self.constructions.len();
        self.decision.readings = self.reading_kind.len();
        self.decision.determinations = self.decision.trials + self.untried.len();
        self.decision.tick_frontier = self.tick_frontier;
        &self.decision
    }

    /// What the fold has read, by why.
    pub fn census(&self) -> LiveCensus {
        let mut c = LiveCensus {
            listings: self.listings.len(),
            ..LiveCensus::default()
        };
        for why in self.unread.values() {
            *c.unread.entry(format!("{why:?}")).or_default() += 1;
        }
        for why in self.untried.values() {
            *c.untried.entry(format!("{why:?}")).or_default() += 1;
        }
        c.determinations = self.untried.len();
        for l in self.listings.values() {
            let k = self.constructions.get(l.construction.as_str());
            if l.binding.declared.is_some() && k.is_some_and(|k| k.failures.is_empty()) {
                c.declared_readings += 1;
            }
            c.governing_pages += l.binding.governing.len();
            if !l.read.legs.is_empty() {
                c.combinations += 1;
            }
            if l.binding.combination.is_some() {
                c.combination_factors += 1;
            }
        }
        c.readings = self.reading_kind.len();
        for (tick_zero, weighed) in self.reading_kind.values() {
            if *tick_zero {
                c.tick_zero_readings += 1;
            }
            match weighed {
                Some(true) => c.weighed_readings += 1,
                Some(false) => c.unweighed_readings += 1,
                None => {}
            }
        }
        c.without_candidates = self.without_candidates.len();
        for why in self.unreadable_governing.values() {
            *c.unreadable_governing.entry(why.clone()).or_default() += 1;
        }
        c.tick_zero_settled = self
            .tick_zero
            .iter()
            .map(|(pool, score)| (pool.as_ref().to_owned(), *score))
            .collect();
        c.lessons = self.taught.clone();
        for k in self.constructions.values() {
            c.constructions += 1;
            c.trials += k.total_trials();
            c.determinations += k.total_trials();
            for failure in k.failures.values() {
                match failure {
                    ValidationFailure::DifferentAward => c.contradicted += 1,
                    ValidationFailure::MissingInput(port) => {
                        *c.undeclared.entry(format!("settlement did not state input {port}")).or_default() += 1;
                    }
                }
            }
            match (&k.space, &k.unexplained) {
                (Some(_), None) => {
                    c.explained_constructions += 1;
                }
                (Some(_) | None, Some(why)) => {
                    *c.unexplained_constructions.entry(why.clone()).or_default() += 1;
                    c.unexplained += k.members.len();
                }
                (None, None) => c.without_program += k.members.len(),
            }
        }
        c.refuted_kinds = self.counts.values().filter(|(_, d)| *d > 0).count();
        c.unaligned_texts = self
            .observing
            .keys()
            .filter_map(|k| self.aligned.family(k))
            .map(|f| f.unaligned())
            .sum();
        for why in self.undeclared.values() {
            *c.undeclared.entry(why.as_ref().to_owned()).or_default() += 1;
        }
        c.observed = self.observed.census();
        c
    }

    /// Each listing the fold holds, where the construction census ([`Self::census`]) counts it:
    /// the construction it is read under, how that construction stands, and whether its
    /// determination is held there as a trial. The census's totals listing by listing, so two
    /// folds of one tape compare by identity: which determinations each explains, not only how
    /// many.
    pub fn placements(&self) -> Result<Vec<Placement<'_>>, String> {
        let mut out = Vec::with_capacity(self.listings.len());
        for (&claim_id, listed) in &self.listings {
            let claim = self.claims.key(claim_id);
            let Some(construction) = self.constructions.get(listed.construction.as_str()) else {
                return Err(format!(
                    "{}:{} is read under {}, which the fold does not hold",
                    claim.registry, claim.code, listed.construction
                ));
            };
            let standing = match (&construction.space, &construction.unexplained) {
                (Some(_), None) => Standing::Explained,
                (Some(_) | None, Some(why)) => Standing::Unexplained(why.as_str()),
                (None, None) => Standing::WithoutProgram,
            };
            out.push(Placement {
                claim,
                construction: listed.construction.as_str(),
                standing,
                determined: listed.determined.is_some(),
            });
        }
        out.sort_by(|a, b| a.claim.cmp(b.claim));
        Ok(out)
    }

    /// Each family's coordinates: how many of the listings it holds declare each, and how many
    /// of those write the value they declare as a numeral of their governing text. A coordinate
    /// some of its declaring listings write and others do not is where a family's constructions
    /// can part.
    pub fn family_coordinates(&self) -> Vec<FamilyCoordinates<'_>> {
        let mut out = Vec::with_capacity(self.families.len());
        for (FamilyKey(pool, terms, _), family) in &self.families {
            let held: Vec<&Listed> = family
                .members
                .iter()
                .filter_map(|member| self.listings.get(member))
                .collect();
            let mut fields = BTreeMap::new();
            for listed in &held {
                let mut seen = BTreeSet::new();
                for (name, value) in listed.read.scalars.iter() {
                    if !seen.insert(name) {
                        continue;
                    }
                    let (first, varies, declaring, writing) =
                        fields.entry(name.as_str()).or_insert((value, false, 0, 0));
                    *varies |= *first != value;
                    *declaring += 1;
                    if listed.read.numerals.iter().any(|(q, _)| q == value) {
                        *writing += 1;
                    }
                }
            }
            let coordinates = fields.into_iter()
                .filter(|(_, (_, varies, _, _))| *varies)
                .map(|(name, (_, _, declaring, writing))| (name, declaring, writing))
                .collect();
            out.push(FamilyCoordinates {
                pool: pool.as_ref(),
                terms: family.census_terms.get_or_init(|| terms.iter().map(|pair| pair.as_ref().clone()).collect()),
                listings: held.len(),
                members: family.members.len(),
                coordinates,
            });
        }
        out.sort_by(|a, b| a.pool.cmp(b.pool).then_with(|| a.terms.cmp(b.terms)));
        out
    }
}

/// One listing where the construction census counts it ([`SystemOne::placements`]).
pub struct Placement<'a> {
    pub claim: &'a ClaimKey,
    /// The construction it is read under, by name.
    pub construction: &'a str,
    pub standing: Standing<'a>,
    /// Whether its determination is held as a trial of its construction.
    pub determined: bool,
}

/// How a construction stands: programs its determinations leave with nothing against them, the
/// reason its determinations leave none, or no determination yet.
pub enum Standing<'a> {
    Explained,
    Unexplained(&'a str),
    WithoutProgram,
}

/// One family's coordinates as its listings declare and write them
/// ([`SystemOne::family_coordinates`]).
pub struct FamilyCoordinates<'a> {
    pub pool: &'a str,
    pub terms: &'a [(String, String)],
    /// Its listings the fold holds.
    pub listings: usize,
    /// Its members, held or not: a member the fold no longer holds counts here only.
    pub members: usize,
    /// Each coordinate: its name, how many of its held listings declare it, and how many of
    /// those write the value they declare as a numeral of their governing text.
    pub coordinates: Vec<(&'a str, usize, usize)>,
}

/// The SHA-256 of these bytes, as lowercase hex.
fn digest(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    hex(&d)
}

/// A record's place on the tape, ordered as the tape orders it.
#[derive(Clone, PartialEq, Eq)]
struct Record(Mag);

impl Ord for Record {
    fn cmp(&self, other: &Self) -> Ordering {
        by_mag(&self.0, &other.0)
    }
}

impl PartialOrd for Record {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn by_mag(a: &Mag, b: &Mag) -> Ordering {
    match a.compare(b) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}


/// What a certified basis names as its source, for a join's evidence.
fn basis_source(basis: &WallAuthority) -> String {
    match basis {
        WallAuthority::VenueEnforced { source } => source.clone(),
        WallAuthority::Compiled { compiler, evidence } => format!("{compiler}: {}", evidence.join("; ")),
        WallAuthority::Inferred { kind, .. } => kind.clone(),
    }
}

#[path = "root/live.rs"]
mod root;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_family_hashes_still_require_the_same_terms() {
        let first = FamilyKey(Arc::from("pool"), Arc::from([Arc::new(("a".to_owned(), "true".to_owned()))]), 0);
        let other = FamilyKey(Arc::from("pool"), Arc::from([Arc::new(("a".to_owned(), "false".to_owned()))]), 0);
        let families = HashMap::from([(first.clone(), 1), (other.clone(), 2)]);
        assert_eq!(families[&first], 1);
        assert_eq!(families[&other], 2);
    }

    #[test]
    fn repeated_scalar_fields_preserve_duplicates_and_mixed_names() {
        let recorded = include_bytes!("../../tests/fixtures/kalshi_kxhighny_markets_reply.json");
        let events = codec::declared_frame("kalshi", "rest/markets", "", 1, recorded).unwrap();
        let mut view = view::Folded::default();
        let mut listing = events.iter().find_map(|event| {
            let Event::ListingDeclared { listing, .. } = event else { return None };
            view.apply(0, view::Stamp { monotonic_ns: 0, wall_ns: 1_797_134_400_000_000_000 }, event);
            view.listing(listing).filter(|row| row.params.iter().any(|p| matches!(p.value, ParamValue::Scalar { .. })))
        }).expect("recorded bucket");
        let mut names = BTreeMap::new();
        let mut values = BTreeMap::new();
        let mut ids = |n, v| intern(&mut names, &mut values, n, v);
        let mut symbols = ScopeIndex::default();
        let mut last = None;
        let mut claims = ClaimTable::default();
        let mut strings = StringInterner::default();
        let mut env = ReadEnv { symbols: &mut symbols, last: &mut last, claims: &mut claims, strings: &mut strings };
        let original = read(&view, &listing, &mut env, &mut ids).unwrap();
        let repeated = read(&view, &listing, &mut env, &mut ids).unwrap();
        assert!(Arc::ptr_eq(&original.scalars, &repeated.scalars));
        assert!(Arc::ptr_eq(original.scalar_fields.as_ref().unwrap(), repeated.scalar_fields.as_ref().unwrap()));
        let mut scalar = listing.params.iter().find(|p| matches!(p.value, ParamValue::Scalar { .. })).unwrap().clone();
        let mut instant = listing.params.iter().find(|p| matches!(p.value, ParamValue::Instant { .. })).unwrap().clone();
        instant.quantity = scalar.quantity.clone();
        scalar.value = ParamValue::Scalar { value: Q::one() };
        listing.params.push(scalar);
        let duplicate = read(&view, &listing, &mut env, &mut ids).unwrap();
        assert!(duplicate != original);
        let distinct = duplicate.scalars.windows(2).find(|w| w[0].0 == w[1].0 && w[0].1 != w[1].1)
            .expect("two distinct values of the same recorded field");
        let mut family = Family::default();
        family.tally(&duplicate, true, &BTreeMap::new());
        assert!(family.first.is_none());
        assert!(family.varying.contains(&distinct[0].0));
        family.tally(&original, true, &BTreeMap::new());
        assert!(family.first.is_some());
        assert!(family.varying.contains(&distinct[0].0));
        let mut fresh_last = None;
        let mut fresh_env = ReadEnv { symbols: env.symbols, last: &mut fresh_last, claims: env.claims, strings: env.strings };
        assert!(duplicate == read(&view, &listing, &mut fresh_env, &mut ids).unwrap());
        listing.params.push(instant);
        let mixed = read(&view, &listing, &mut env, &mut ids).unwrap();
        assert!(mixed != duplicate);
        let mut fresh_last2 = None;
        let mut fresh_env2 = ReadEnv { symbols: env.symbols, last: &mut fresh_last2, claims: env.claims, strings: env.strings };
        assert!(mixed == read(&view, &listing, &mut fresh_env2, &mut ids).unwrap());
        listing.params.pop();
        assert!(duplicate == read(&view, &listing, &mut env, &mut ids).unwrap());
    }

    #[test]
    fn whole_text_activates_the_same_fills_when_settlements_identify_strikes() -> Result<(), String> {
        let mut view = view::Folded::default();
        let mut one = SystemOne::new("strikes")?;
        let mut eager = SystemOne::new("strikes")?;
        let mut apply = |events: &[Event], one: &mut SystemOne, eager: &mut SystemOne| {
            let seq = view.cut_u64();
            for event in events {
                view.apply(seq, view::Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, event);
            }
            one.apply_transition(&view, events)?;
            eager.apply_transition(&view, events)
        };
        let dir = codec::terms::locate_sources_dir().unwrap();
        for f in codec::provenance::load_scoped_bundle(&dir, |_| false).unwrap().frames {
            apply(&codec::declared_frame(&f.origin, &f.channel, "", 1, &f.payload).unwrap(), &mut one, &mut eager)?;
        }
        let events = codec::declared_frame("kalshi", "rest/markets", "", 1, include_bytes!(
            "../../tests/fixtures/kalshi_kxhighny_markets_reply.json"
        )).unwrap();
        let (listings, rest): (Vec<_>, _) = events.into_iter()
            .partition(|event| matches!(event, Event::ListingDeclared { .. }));
        apply(&listings, &mut one, &mut eager)?;
        let before = one.whole_text.len();
        assert!(before > 0);
        let mut changed = BTreeSet::new();
        while let Some(key) = eager.whole_text.keys().next().cloned() {
            eager.align_whole(&key)?;
            changed.extend(eager.reobserve(&key)?);
        }
        eager.restate(&changed)?;
        let same = |one: &SystemOne, eager: &SystemOne| -> Result<(), String> {
            assert_eq!(one.graph().canonical_digest()?, eager.graph().canonical_digest()?);
            for (&claim, listed) in &one.listings {
                let eager_claim = eager.claims.get(one.claims.key(claim)).expect("same claim in eager");
                assert_eq!(one.verbatim(claim, listed).key, eager.verbatim(eager_claim, &eager.listings[&eager_claim]).key);
            }
            Ok(())
        };
        same(&one, &eager)?;
        apply(&rest, &mut one, &mut eager)?;
        assert!(one.whole_text.len() < before);
        assert!(one.observing.values().flatten().any(|v| !v));
        same(&one, &eager)
    }

    #[test]
    fn a_leg_function_cannot_supply_a_siblings_observation() -> Result<(), String> {
        let mut view = view::Folded::default();
        let mut one = SystemOne::new("observation witness")?;
        let mut apply = |events: &[Event]| {
            let seq = view.cut_u64();
            for event in events {
                view.apply(seq, view::Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, event);
            }
            one.apply_transition(&view, events)
        };
        let dir = codec::terms::locate_sources_dir().unwrap();
        for f in codec::provenance::load_scoped_bundle(&dir, |_| false).unwrap().frames {
            apply(&codec::declared_frame(&f.origin, &f.channel, "", 1, &f.payload).unwrap())?;
        }
        apply(&codec::declared_frame("kalshi", "rest/markets", "", 1, include_bytes!(
            "../../tests/fixtures/kalshi_kxhighny_markets_reply.json"
        )).unwrap())?;
        // Put a single-asset observation and an earlier-sorting leg function
        // under one event, as in a partially declared multivariate event.
        let mut reply: serde_json::Value = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_combinations_reply.json"
        )).unwrap();
        let markets = reply["markets"].as_array_mut().unwrap();
        let combo = markets.iter().find(|m| m["ticker"] == "KXMVECROSSCATEGORY-S2026PWKTSURIODPCQDLB-KUZIYSRPD").unwrap();
        let event = combo["event_ticker"].as_str().unwrap().to_owned();
        let sibling = markets.iter_mut().find(|m| m["ticker"] == "KXNEAR15M-26DEC140215-15").unwrap();
        sibling["event_ticker"] = event.clone().into();
        let code = sibling["ticker"].as_str().unwrap().to_owned();
        apply(&codec::declared_frame("kalshi", "rest/markets", "", 1, &serde_json::to_vec(&reply).unwrap()).unwrap())?;
        let anchor_id = *one.anchors.iter().find(|((_, parent, _), _)| parent.1 == event).ok_or("event observation")?.1;
        assert_eq!(one.claims.key(anchor_id).code, code);
        assert_eq!(one.census().combination_factors, 2);
        Ok(())
    }

    #[test]
    fn shared_scope_tracks_listing_code_overrides_and_splits() -> Result<(), String> {
        use exact::name::{Quantity, Scoped};
        use exact::schema::Param;
        let recorded = include_bytes!("../../tests/fixtures/kalshi_kxhighny_markets_reply.json");
        let events = codec::declared_frame("kalshi", "rest/markets", "", 1, recorded)
            .expect("recorded markets");
        let mut claims = ClaimTable::default();
        let mut rows = Vec::new();
        let mut view = view::Folded::default();
        for event in &events {
            let Event::ListingDeclared { listing, .. } = event else { continue };
            view.apply(0, view::Stamp { monotonic_ns: 0, wall_ns: 1_797_134_400_000_000_000 }, event);
            let (registry, code) = scoped(listing.id()).map_err(|_| "listing")?;
            let key = ClaimKey { registry, code };
            let id = claims.intern(&key);
            rows.push((id, key, view.listing(listing).ok_or("held")?));
        }
        assert_eq!(rows.len(), 120);
        let mut index = ScopeIndex::default();
        let condition = |term: &str, value: &str| view::TermCondition {
            term: term.to_owned(), values: vec![value.to_owned()],
        };
        let flag = condition("can_close_early", "true");
        let code = condition("listing_code", &rows[0].1.code);
        let alias = condition("listing_code", "false");
        let cases = [vec![], vec![flag.clone()], vec![code.clone()], vec![alias.clone()],
            vec![code.clone(), alias.clone()], vec![alias, flag.clone()], vec![flag, code]];
        let prior = rows[0].2.params.clone();
        for override_code in [false, true, false] {
            rows[0].2.params.clone_from(&prior);
            if override_code {
                for name in ["listing_code", "can_close_early"] {
                    rows[0].2.params.push(Param {
                        quantity: Quantity::of(Scoped::of(b"term", name.as_bytes())),
                        value: ParamValue::Flag { value: false },
                    });
                }
            }
            for (id, key, listing) in &rows {
                index.record(*id, &key.code, listing);
            }
            assert!(index.groups.len() < rows.len());
            let mut names = BTreeMap::new();
            let mut values = BTreeMap::new();
            let mut interned = |n, v| intern(&mut names, &mut values, n, v);
            let mut strings = StringInterner::default();
            let mut last_a = None;
            let mut env_a = ReadEnv { symbols: &mut index, last: &mut last_a, claims: &mut claims, strings: &mut strings };
            let shared = read(&view, &rows[0].2, &mut env_a, &mut interned).unwrap();
            let mut separate_index = ScopeIndex::default();
            let mut last_b = None;
            let mut env_b = ReadEnv { symbols: &mut separate_index, last: &mut last_b, claims: &mut claims, strings: &mut strings };
            let separate = read(&view, &rows[0].2, &mut env_b, &mut interned).unwrap();
            assert!(shared == separate);
            assert_eq!(shared.construction(&[]), separate.construction(&[]));
            for group in index.groups.values() {
                for field in group.context.iter() {
                    let (key, _) = index.fields.get_key_value(field).expect("symbol in reverse index");
                    assert!(Arc::ptr_eq(key, field));
                }
            }
            for when in &cases {
                let scope = view::TermScope { role: None, when: when.clone() };
                let mut found = BTreeSet::new();
                index.matching(&scope, &mut found);
                let exact: BTreeSet<ClaimId> = rows.iter().filter_map(|(id, key, listing)| {
                    let terms = view::terms::build_term_context(&key.code, Some(listing), &[]);
                    view::terms::scope_specificity(&scope, None, &terms).map(|_| *id)
                }).collect();
                assert!(found == exact);
            }
        }
        // Distinct malformed byte names map to one lossy scope name.
        // A declaration still cannot read the source as UTF-8. The final
        // assignment, then an explicit extra tag, override in that order.
        let (id, key, listing) = &mut rows[0];
        listing.params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"symbol_\xfe")),
            value: ParamValue::Flag { value: true },
        });
        listing.params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"symbol_\xff")),
            value: ParamValue::Quantity { quantity: Quantity::of(Scoped::of(b"symbol", b"value_\xff")) },
        });
        let mut names = BTreeMap::new();
        let mut values = BTreeMap::new();
        let mut strings = StringInterner::default();
        let mut last_c = None;
        let mut env_c = ReadEnv { symbols: &mut index, last: &mut last_c, claims: &mut claims, strings: &mut strings };
        let result = read(&view, listing, &mut env_c, &mut |n, v| intern(&mut names, &mut values, n, v));
        assert!(matches!(result, Err(Unread::NotUtf8)));
        let name = "symbol_\u{fffd}";
        let scope = view::TermScope { role: None, when: vec![condition(name, "value_\u{fffd}")] };
        let mut found = BTreeSet::new();
        index.matching(&scope, &mut found);
        assert_eq!(found.len(), 1);
        assert!(found.contains(id));
        let tags = [(name.to_owned(), "explicit".to_owned())];
        assert_eq!(view::terms::build_term_context(&key.code, Some(listing), &tags)[name], "explicit");
        Ok(())
    }

    #[test]
    fn issuer_program_changes_reach_only_members_offering_the_required_ports() -> Result<(), String> {
        let recorded = include_bytes!("../../tests/fixtures/kalshi_kxhighny_markets_reply.json");
        let events = codec::declared_frame("kalshi", "rest/markets", "", 1, recorded)
            .expect("recorded markets");
        let fold = |events: &[Event]| -> Result<SystemOne, String> {
            let mut view = view::Folded::default();
            let mut one = SystemOne::new("mixed ports")?;
            let mut apply = |events: &[Event]| -> Result<(), String> {
                let seq = view.cut_u64();
                let stamp = view::Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 };
                for event in events {
                    view.apply(seq, stamp, event);
                }
                one.apply_transition(&view, events)
            };
            let dir = codec::terms::locate_sources_dir().expect("declarations");
            for f in codec::provenance::load_scoped_bundle(&dir, |_| false).expect("sources").frames {
                apply(&codec::declared_frame(&f.origin, &f.channel, "", 1, &f.payload).expect("declaration"))?;
            }
            apply(events)?;
            Ok(one)
        };
        // Perturb only coordinate kind in two of a day's four buckets.
        // A construction key records the names and cannot distinguish the
        // inline outcome from a number that bears the same field name.
        let mut rows = Vec::new();
        for code in ["KXHIGHNY-26DEC01-B44.5", "KXHIGHNY-26DEC01-B46.5",
                     "KXHIGHNY-26DEC01-B48.5", "KXHIGHNY-26DEC01-B50.5"] {
            rows.push(events.iter().find(|event| {
                matches!(event, Event::ListingDeclared { listing, .. } if listing.id().code() == code.as_bytes())
            }).ok_or("recorded bucket")?.clone());
        }
        let mut one = fold(&rows)?;
        let family = one.constructions.values_mut().find(|c| c.members.len() == 4)
            .ok_or("one four-member construction")?;
        assert_eq!(family.coordinates, ["cap strike", "floor strike"]);
        let pool = Arc::clone(&family.pool);
        for key in family.members.iter().take(2) {
            let l = one.listings.get_mut(key).ok_or("bucket")?;
            let (_, word, span) = l.read.outcome().ok_or("recorded subtitle")?;
            count(&mut family.offers, PortLayout::of(&l.written), false);
            l.written[0].1 = Coordinate::Word(Arc::clone(word));
            l.written[0].2 = span;
            count(&mut family.offers, PortLayout::of(&l.written), true);
        }
        assert_eq!(family.offers.len(), 2);
        let learned = fold(&events)?;
        let offered = PortLayout(vec![true, true]).offered();
        let numeric = learned.pool_programs[&pool].iter().map(|(g, _)| g).find(|g| {
            let need = g.ports();
            need.iter().all(|port| offered.contains_key(*port))
                && (need.contains("slot0") || need.contains("underlying-slot0"))
        }).ok_or("numeric bucket program")?.clone();
        let expected: BTreeSet<_> = one.listings.values()
            .filter(|l| l.offered().contains_key("slot0"))
            .map(|l| l.read.clause()).collect::<Result<_, _>>()?;
        assert_eq!(expected.len(), 2);
        let mut changed = BTreeSet::new();
        one.pool_programs.remove(&pool);
        one.applicable.remove(&pool);
        one.pool_shift(&pool, &[], std::slice::from_ref(&numeric));
        one.changed_readings(&pool, &[], &mut changed)?;
        assert!(changed == expected);
        let mut readings = Vec::new();
        let mut predictions = Vec::new();
        let keys: Vec<ClaimId> = one.listings.keys().copied().collect();
        for &key in &keys {
            one.listings.get_mut(&key).expect("bucket").binding.declared = None;
            let mut edges = Vec::new();
            let mut seen_written = HashSet::new();
            let mut fixing_cache = HashMap::new();
            one.edges_of(key, &mut edges, &mut seen_written, &mut fixing_cache, None, &mut BTreeSet::new())?;
            for edge in edges {
                if let HyperEdgeKind::NormativeReading { alternatives, .. } = edge.kind {
                    assert_eq!(alternatives.len(), 1);
                    assert!(alternatives[0].program == numeric && alternatives[0].weight == Q::one());
                    readings.push(alternatives);
                    predictions.push(Arc::clone(&one.at_tick_zero[&key]));
                }
            }
        }
        assert_eq!(readings.len(), 2);
        assert!(Arc::ptr_eq(&readings[0], &readings[1]));
        assert!(Arc::ptr_eq(&predictions[0], &predictions[1]));
        changed.clear();
        one.pool_shift(&pool, std::slice::from_ref(&numeric), &[]);
        for &key in &keys {
            let mut edges = Vec::new();
            let mut seen_written = HashSet::new();
            let mut fixing_cache = HashMap::new();
            one.edges_of(key, &mut edges, &mut seen_written, &mut fixing_cache, None, &mut BTreeSet::new())?;
            assert!(edges.iter().all(|edge| !matches!(edge.kind, HyperEdgeKind::NormativeReading { .. })));
        }
        assert!(readings[0][0].program == numeric && predictions[0][0] == numeric);
        one.changed_readings(&pool, &[numeric], &mut changed)?;
        assert!(changed == expected);
        Ok(())
    }

    #[test]
    fn interned_claim_ids_preserve_order_invariant_lowering_and_anchor_selection() -> Result<(), String> {
        use view::encoding::Encoded as _;
        let recorded = include_bytes!("../../tests/fixtures/kalshi_kxhighny_markets_reply.json");
        let events = codec::declared_frame("kalshi", "rest/markets", "", 1, recorded)
            .expect("recorded markets");
        let (mut listings, determinations): (Vec<_>, Vec<_>) = events
            .into_iter()
            .partition(|event| matches!(event, Event::ListingDeclared { .. }));
        let run = |listing_order: &[Event]| -> Result<SystemOne, String> {
            let mut view = view::Folded::default();
            let mut one = SystemOne::new("order-invariant-intern")?;
            let mut apply = |batch: &[Event]| -> Result<(), String> {
                let seq = view.cut_u64();
                let stamp = view::Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 };
                for event in batch {
                    view.apply(seq, stamp, event);
                }
                one.apply_transition(&view, batch)
            };
            let dir = codec::terms::locate_sources_dir().expect("declarations");
            for f in codec::provenance::load_scoped_bundle(&dir, |_| false).expect("sources").frames {
                apply(&codec::declared_frame(&f.origin, &f.channel, "", 1, &f.payload).expect("declaration"))?;
            }
            apply(listing_order)?;
            apply(&determinations)?;
            Ok(one)
        };
        let mut forward = run(&listings)?;
        listings.reverse();
        let mut reversed = run(&listings)?;

        // Arrival order assigns distinct internal ClaimIds, yet lowered relation, census, and
        // placement order remain 100% identical.
        let sample_key = forward.placements()?.first().ok_or("at least one placement")?.claim.clone();
        assert_ne!(
            forward.claims.get(&sample_key),
            reversed.claims.get(&sample_key),
            "reversed arrival assigns distinct ClaimId"
        );
        let mut fwd_bytes = Vec::new();
        forward.lowered()?.encode(&mut fwd_bytes);
        let mut rev_bytes = Vec::new();
        reversed.lowered()?.encode(&mut rev_bytes);
        assert!(fwd_bytes == rev_bytes, "lowered relation must be invariant under ClaimId arrival order");
        assert!(*forward.decision_census() == *reversed.decision_census());
        let fwd_places: Vec<_> = forward.placements()?.into_iter().map(|p| (p.claim.clone(), p.construction.to_owned(), p.determined)).collect();
        let rev_places: Vec<_> = reversed.placements()?.into_iter().map(|p| (p.claim.clone(), p.construction.to_owned(), p.determined)).collect();
        assert!(fwd_places == rev_places);
        Ok(())
    }

    #[test]
    fn rebind_fixing_anchor_restates_and_unifies_cross_venue_peers() -> Result<(), String> {
        use crate::semantic::observed::ReadFixing;
        use exact::name::{Agreement, Quantity, Scoped, Source};
        use exact::schema::{Param, ParamValue};
        use view::terms::{Fixing, PublishedSeries};

        let mut folded = view::Folded::default();
        let mut one = SystemOne::new("rebind-fixing-test")?;
        let mut apply = |events: &[Event]| -> Result<(), String> {
            let seq = folded.cut_u64();
            let stamp = view::Stamp {
                monotonic_ns: seq,
                wall_ns: 1_797_134_400_000_000_000 + seq,
            };
            for ev in events {
                folded.apply(seq, stamp, ev);
            }
            one.apply_transition(&folded.view, events)
        };
        let dir = codec::terms::locate_sources_dir().expect("rows/sources");
        for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
            .expect("declarations")
            .frames
        {
            apply(&codec::declared_frame(&f.origin, &f.channel, "", 1, &f.payload).expect("frame"))?;
        }

        // Declare two distinct-venue binary threshold claims on BTC strike 100000 with distinct
        // verbatim text so they can unify ONLY through their shared fixing anchor.
        let src_a = Source::of(Scoped::of(b"venue-a", b"catalog"));
        let src_b = Source::of(Scoped::of(b"venue-b", b"catalog"));
        let claim_a_ag = Agreement::of(Scoped::of(b"venue-a", b"BTC-A-100K"));
        let claim_b_ag = Agreement::of(Scoped::of(b"venue-b", b"BTC-B-100K"));
        let make_listing = |ag: &Agreement, src: &Source, text: &[u8]| Event::ListingDeclared {
            listing: ag.clone(),
            constituting_source: src.clone(),
            params: vec![
                Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"rules_primary")),
                    value: ParamValue::Inline {
                        source: src.clone(),
                        text: exact::text::Text::from_bytes(text),
                    },
                },
                Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"floor strike")),
                    value: ParamValue::Scalar {
                        value: Q::from_u64(100_000),
                    },
                },
            ],
            legs: Vec::new(),
        };
        apply(&[
            make_listing(&claim_a_ag, &src_a, b"Venue A: BTC index at least 100000"),
            make_listing(&claim_b_ag, &src_b, b"Venue B: Bitcoin benchmark >= 100000"),
        ])?;

        let id_a = one
            .claims
            .get(&ClaimKey {
                registry: "venue-a".into(),
                code: "BTC-A-100K".into(),
            })
            .ok_or("claim a interned")?;
        let id_b = one
            .claims
            .get(&ClaimKey {
                registry: "venue-b".into(),
                code: "BTC-B-100K".into(),
            })
            .ok_or("claim b interned")?;

        let evidence_doc = Document::inline(&ParamValue::Inline {
            source: src_a.clone(),
            text: exact::text::Text::from_bytes(b"Venue A: BTC index at least 100000"),
        })
        .ok_or("inline doc")?;
        let evidence = vec![PassageText::Verbatim(
            evidence_doc.passage(0..10).map_err(|e| format!("{e:?}"))?,
        )];
        let cond = E::IfLe {
            a: Box::new(E::Const {
                value: Q::from_u64(100_000),
            }),
            b: Box::new(E::Input {
                name: "underlying".into(),
            }),
            when_le: Box::new(E::Const { value: Q::one() }),
            otherwise: Box::new(E::Const { value: Q::zero() }),
        };
        let shared_prog = Program::new(Graph {
            requirements: vec![Requirement {
                obligation: "yes".into(),
                when: cond.clone(),
                evidence: evidence.clone(),
            }],
            flows: vec![Flow {
                key: FlowKey {
                    obligation: "yes".into(),
                    asset: (b"asset".to_vec(), b"USD".to_vec()),
                    observation: Clock::Event("determination".into()),
                    due: Clock::Event("settlement".into()),
                },
                when: cond,
                amount: E::Const { value: Q::one() },
                evidence,
            }],
        });
        let auth = WallAuthority::VenueEnforced {
            source: "test-terms".into(),
        };
        let apply_binding =
            |one: &mut SystemOne,
             cid: ClaimId,
             declared: Option<(Program, WallAuthority)>,
             fixing: Option<Box<ReadFixing>>|
             -> Result<(), String> {
                let (governing, documents, evidence, combination) = {
                    let b = &mut one.listings.get_mut(&cid).ok_or("listed")?.binding;
                    (
                        b.governing.clone(),
                        std::mem::take(&mut b.documents),
                        b.evidence.clone(),
                        b.combination.clone(),
                    )
                };
                one.rebind(
                    cid,
                    Binding {
                        fixing,
                        non_negative_domain: Some("test-terms".into()),
                        declared,
                        governing,
                        documents,
                        evidence,
                        combination,
                    },
                )
            };

        for cid in [id_a, id_b] {
            apply_binding(
                &mut one,
                cid,
                Some((shared_prog.clone(), auth.clone())),
                None,
            )?;
        }

        // Before fixing binds, distinct-venue claims have ZERO joint factor coupling.
        assert!(
            !one.lowered()?
                .factors
                .iter()
                .any(|f| f.claims.len() >= 2),
            "unfixed distinct-venue claims must not couple prematurely"
        );

        // Now bind both claims via `rebind` (changing ONLY `binding.fixing`, identical `declared`!)
        // to the exact same CF Benchmarks BRTI fixing.
        let shared_fixing = Box::new(ReadFixing {
            fixing: Fixing {
                series: PublishedSeries {
                    publisher: (b"party".to_vec(), b"cfbenchmarks".to_vec()),
                    id: "BRTI".into(),
                },
                operators: Vec::new(),
            },
            basis: Some(auth.clone()),
        });
        apply_binding(
            &mut one,
            id_a,
            Some((shared_prog.clone(), auth.clone())),
            Some(shared_fixing.clone()),
        )?;
        apply_binding(
            &mut one,
            id_b,
            Some((shared_prog.clone(), auth.clone())),
            Some(shared_fixing),
        )?;

        // `rebind` must immediately restate, register `fixed_on`, and emit the certified
        // cross-venue joint factor unifying both claims on the shared fixing!
        let lowered = one.lowered()?;
        let coupled = lowered.factors.iter().any(|f| {
            let codes: BTreeSet<&str> = f.claims.iter().map(|c| c.code.as_str()).collect();
            codes.contains("BTC-A-100K") && codes.contains("BTC-B-100K")
        });
        assert!(
            coupled,
            "rebind with updated binding.fixing must immediately emit cross-venue joint factor"
        );

        // Adversarial/detachment control: clearing `id_a`'s fixing via `rebind` must detach the
        // old fixing anchor cleanly and dissolve the cross-venue factor.
        apply_binding(
            &mut one,
            id_a,
            Some((shared_prog, auth)),
            None,
        )?;
        let after_clear = one.lowered()?;
        let still_coupled = after_clear.factors.iter().any(|f| {
            let codes: BTreeSet<&str> = f.claims.iter().map(|c| c.code.as_str()).collect();
            codes.contains("BTC-A-100K") && codes.contains("BTC-B-100K")
        });
        assert!(
            !still_coupled,
            "clearing binding.fixing via rebind must detach old fixing anchor cleanly"
        );
        Ok(())
    }
}

