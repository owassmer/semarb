//! What a corpus shard holds, record by record. `SCHEMA.md` states the shard whole.
//!
//! - A **body** is the exact UTF-8 bytes of one page's text layer, once per SHA-256.
//! - A **statement** is one source's statement of one subject at one receipt: its texts (each a
//!   page whose layer is a body), its fields, its parents and its legs. A subject's statements by
//!   one source are its versions.
//! - A **template** is the text a family of sibling texts shares (one parameter of the statements
//!   one source makes under one declared parent), with a slot wherever they differ.
//! - A **site** is where one text fills the slots of one template: byte ranges on its page.
//! - A **choice** is a question the evidence narrows: which declared field a template's slot
//!   writes, with its full candidates, the compatible subset, and each candidate's support.
//! - A **case** is a public determination joined to one source's statement of its listing in
//!   force when it was determined.
//! - A **revision** is what changed between two versions of one source's statements of a subject.
//! - A **document** is a served version of a governing source, read into its page layers.
//!
//! Every record that may train carries `usable_from`: the receipt of the latest evidence it uses
//! and of the observation that selected it. What no evidence speaks to has no record.

use serde::{Deserialize, Serialize};

use crate::harvest::LegRecord;

// classified(wire_fact): the shard schema these records serialize, stated in SCHEMA.md
/// The shard schema these records follow.
pub const SCHEMA: u32 = 5;

/// A receipt on a tape: the frame's place on its tape (`seq`), the recorder's stamp (`wall_ns`),
/// and the tape's cut clock (`cut_ns`), the greatest stamp on the tape through `seq`. A recorder
/// stamps a frame when it receives it and sequences it afterwards, so stamps and `seq` can
/// disagree; the cut clock never decreases along a tape, so the receipts before a cut instant are
/// a prefix of every tape. Receipts are ordered by `cut_ns`, then `tape`, then `seq`, which is
/// each tape's own order.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Receipt {
    pub cut_ns: u64,
    pub tape: String,
    pub seq: u64,
    pub wall_ns: u64,
}

/// A tape a shard reads, by the first and the last receipt read on it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TapeSpan {
    pub tape: String,
    pub from: Receipt,
    pub through: Receipt,
}

/// A named thing in a registry: an agreement, a source, a quantity.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Name {
    pub registry: String,
    pub code: String,
}

/// One version of a source: the scoped source, and the SHA-256 of the version's exact bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceVersion {
    pub source: Name,
    pub sha256: String,
}

/// One page of a text: its number from 1, the SHA-256 of its text layer (the key of its body in
/// `bodies.jsonl`), and the layer's length in bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Page {
    pub number: u32,
    pub layer: String,
    pub bytes: u64,
    /// The workbook cell the layer is, as `{sheet}!{coordinate}`, where the layer is a cell.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cell: Option<String>,
}

/// The exact bytes of one page layer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Body {
    pub sha256: String,
    pub bytes: u64,
    pub text: String,
}

/// A declared value, exactly.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Value {
    /// An exact rational, `n` or `n/d`.
    Number { exact: String },
    /// Nanoseconds from the Unix epoch on the UTC scale.
    Instant { utc_ns: String },
    Word { text: String },
}

impl Value {
    /// The value, canonically: the exact rational, the nanoseconds, or the word.
    pub fn key(&self) -> &str {
        match self {
            Value::Number { exact } => exact,
            Value::Instant { utc_ns } => utc_ns,
            Value::Word { text } => text,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Generator {
    pub name: String,
    /// SHA-256 of the generator binary that produced the record.
    pub binary_sha256: String,
}

/// The families a record's evidence belongs to, for partitions that keep them apart.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Families {
    /// The constituting sources: who wrote the evidence.
    pub sources: Vec<Name>,
    /// The agreements the subject is declared under.
    pub parents: Vec<Name>,
    /// The construction the evidence instantiates: its template's lineage.
    pub construction: Option<String>,
}

/// One field a declaration states, exactly.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclaredField {
    pub name: Name,
    pub value: Value,
}

/// One text a statement carries: the parameter it fills, the source version it is, how its bytes
/// became its page, and that one page.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatedText {
    /// The text's id: its subject, the source stating it, its parameter, its source version.
    pub id: String,
    pub parameter: Name,
    pub version: SourceVersion,
    pub extraction: String,
    pub page: Page,
}

/// One source's statement of one subject at one receipt.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Statement {
    pub id: String,
    /// The listing, or the parent agreement whose terms these are.
    pub subject: Name,
    pub stated_by: StatedBy,
    pub constituting_source: Option<Name>,
    /// The agreements the subject is declared under (its event, its series), sorted.
    pub parents: Vec<Name>,
    pub legs: Vec<LegRecord>,
    pub texts: Vec<StatedText>,
    pub fields: Vec<DeclaredField>,
    /// The same source's previous statement of the subject, which this one restates.
    pub previous: Option<String>,
    pub received: Receipt,
    pub usable_from: Receipt,
}

/// A family of sibling texts: one parameter of the statements one source makes under one declared
/// parent, or under none.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FamilyKey {
    pub stated_by: StatedBy,
    pub parameter: Name,
    pub parent: Option<Name>,
}

/// The text a family's members share, with a slot wherever they differ.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Template {
    pub id: String,
    pub family: FamilyKey,
    /// The template's pieces in order: its literal text, and `{k}` for slot `k`; a literal brace
    /// is doubled.
    pub skeleton: String,
    pub slots: u32,
    /// The template this one generalizes: a member differed where it had literal text.
    pub generalizes: Option<String>,
    /// The first template of its line of generalizations, which names the construction.
    pub lineage: String,
    /// The texts whose alignment founded it, in the order they were received.
    pub founders: Vec<String>,
    pub usable_from: Receipt,
    pub families: Families,
}

/// One slot filled in one text: a byte range on the text's page, half-open.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fill {
    pub slot: u32,
    pub start: u64,
    pub end: u64,
}

/// Where one text fills each slot of one template.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Site {
    pub id: String,
    pub text: String,
    pub statement: String,
    pub template: String,
    /// The text's page layer the ranges address.
    pub layer: String,
    pub fills: Vec<Fill>,
    pub usable_from: Receipt,
}

/// One written value that met two declared values.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WrittenConflict {
    pub written: String,
    pub values: (String, String),
}

/// One declared value written two ways.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValueConflict {
    pub value: String,
    pub written: (String, String),
}

/// A candidate field's evidence across the slot's distinct observations: the distinct pairs of
/// the slot's written value and the field's declared value, in the members that declare it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Support {
    pub observations: u64,
    pub distinct_written: u64,
    pub distinct_values: u64,
    /// Observations whose written value met a second declared value, and the first of them.
    pub written_conflicts: u64,
    pub first_written_conflict: Option<WrittenConflict>,
    /// Observations whose declared value met a second written value, and the first of them.
    pub value_conflicts: u64,
    pub first_value_conflict: Option<ValueConflict>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Alternative {
    pub id: String,
    /// The field the slot writes; none for "the slot writes no declared field's value".
    pub states: Option<Name>,
    pub support: Option<Support>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Choice {
    /// The shared choice's identity (template and slot), the same in every version.
    pub id: String,
    pub version: u64,
    pub question: String,
    pub template: String,
    pub slot: u32,
    /// Why exactly one candidate holds.
    pub partition: String,
    /// How the compatible subset is decided.
    pub criterion: String,
    pub candidates: Vec<Alternative>,
    /// Ids of the candidates the evidence leaves compatible, always fewer than the candidates.
    pub compatible: Vec<String>,
    pub observations: u64,
    pub usable_from: Receipt,
    pub families: Families,
}

/// A dimension a unit is stated in.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "dimension", rename_all = "snake_case")]
pub enum Dimension {
    Asset { asset: Name },
    Nanoseconds,
    Ratio,
    Probability,
    Count,
}

/// The unit a value is stated in: a numerator, a denominator where there is one, and the scale
/// (a wire value `v` is the quantity `v · scale`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unit {
    pub numerator: Dimension,
    pub denominator: Option<Dimension>,
    pub scale: String,
}

/// The value an issuer states its determination rests on: its text, and its exact value where it
/// is a decimal.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stated {
    pub text: String,
    pub exact: Option<String>,
}

/// The frame a public item was decoded from: its origin, its channel, and the channel grammar of
/// the run's declaration that bound its reader.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Frame {
    pub origin: String,
    pub channel: String,
    pub grammar: String,
}

impl Frame {
    /// Who states what the frame says: its origin and the declared grammar that read it.
    pub fn stated_by(&self) -> StatedBy {
        StatedBy { origin: self.origin.clone(), grammar: self.grammar.clone() }
    }
}

/// One source's statement: the origin that fetched it and the declared channel grammar that bound
/// its reader. A subject's versions are kept per `stated_by`, never across sources.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct StatedBy {
    pub origin: String,
    pub grammar: String,
}

/// What an issuer determined a listing pays.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Outcome {
    pub label: String,
    /// The payout per contract, exact, in `unit`.
    pub payout: String,
    pub unit: Unit,
    /// nominal, fallback or review, where the issuer states it.
    pub basis: Option<String>,
    pub preliminary: bool,
    pub stated_underlying: Option<Stated>,
    pub received: Receipt,
    pub frame: Frame,
}

/// A worked example the world published: one source's statement of a listing in force when its
/// issuer determined it, and what the issuer determined it pays.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Case {
    pub id: String,
    /// The determination this case is one source's statement in force for: every case of one
    /// determination names it, so it is scored once.
    pub determination: String,
    pub listing: Name,
    /// The source whose statement of the listing was in force.
    pub stated_by: StatedBy,
    /// That statement (in `statements.jsonl`), its receipt, and its texts' ids.
    pub statement: String,
    pub declared: Receipt,
    pub texts: Vec<String>,
    pub outcome: Outcome,
    /// The earlier case of this listing by this source that this one revises (a preliminary made
    /// final, a corrected determination).
    pub supersedes: Option<String>,
    pub usable_from: Receipt,
    pub families: Families,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TextChange {
    pub parameter: Name,
    pub before: Option<String>,
    pub after: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FieldChange {
    pub name: Name,
    pub before: Option<Value>,
    pub after: Option<Value>,
}

/// A declaration's amendment: what changed from one version of a source's statements of a subject
/// to the next.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Revision {
    pub id: String,
    pub subject: Name,
    /// The source that restated the subject; both versions are its statements.
    pub stated_by: StatedBy,
    /// The two statements, and their receipts.
    pub before_statement: String,
    pub after_statement: String,
    pub before: Receipt,
    pub after: Receipt,
    pub texts: Vec<TextChange>,
    pub fields: Vec<FieldChange>,
    pub usable_from: Receipt,
    pub families: Families,
}

/// One served version of a governing source, read into its text layers, with its lineage.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Document {
    pub id: String,
    pub version: SourceVersion,
    /// How the version's bytes became its text layers.
    pub extraction: String,
    pub pages: Vec<Page>,
    pub content_type: Option<String>,
    pub version_tag: Option<String>,
    /// Nanoseconds from the Unix epoch, as the issuer states them.
    pub published_at: Option<String>,
    pub effective_at: Option<String>,
    /// The SHA-256 of the version this one supersedes.
    pub supersedes: Option<String>,
    pub received: Receipt,
    pub usable_from: Receipt,
}
