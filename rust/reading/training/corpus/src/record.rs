//! What a corpus shard holds, record by record. `SCHEMA.md` states the shard whole.
//!
//! - A **body** is the exact UTF-8 bytes of one page's text layer, once per SHA-256.
//! - A **text** is one subject's reference to one version of one source, page by page.
//! - An **occurrence** is a span of one text, addressed whole. Its id derives from its address,
//!   so two subjects that reference one body share no occurrence.
//! - A **proposition** is an observed fact: `rendered_value_equals` (an occurrence's written value
//!   equals a declared field's value under a stated rendering; an equality, never an attachment)
//!   or `fills_slot` (an occurrence's place in a template).
//! - A **choice** is a question the evidence narrows: its full candidates, the compatible subset,
//!   and each candidate's support, deviations and refuting pairs.
//! - A **template** is a typed skeleton seen in two or more distinct observations.
//!
//! Every record that may train carries `usable_from`: the receipt of the latest evidence it uses
//! and of the observation that selected it. What no evidence speaks to has no record.

use serde::{Deserialize, Serialize};

/// The shard schema these records follow.
// classified(wire_fact): the shard schema these records serialize, stated in SCHEMA.md
pub const SCHEMA: u32 = 4;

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
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SourceVersion {
    pub source: Name,
    pub sha256: String,
}

/// One page of a text: its number from 1, the SHA-256 of its text layer (the key of its body in
/// `bodies.jsonl`), and the layer's length in bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Page {
    pub number: u32,
    pub layer: String,
    pub bytes: u64,
    /// The workbook cell the layer is, as `{sheet}!{coordinate}`, where the layer is a cell.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cell: Option<String>,
}

/// The agreement a text is declared for (a listing, or a parent agreement such as an event), and
/// the parameter it fills.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Subject {
    pub agreement: Name,
    pub parameter: Name,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Text {
    pub id: String,
    pub version: SourceVersion,
    /// How the version's bytes became the text layer.
    pub extraction: String,
    pub pages: Vec<Page>,
    pub subject: Subject,
    /// The source whose statements of the subject carry this text.
    pub stated_by: StatedBy,
    /// The source that constitutes the listing (its issuer's rulebook); none for a parent
    /// agreement's terms.
    pub constituting_source: Option<Name>,
    /// The agreements the subject is declared under (its event, its series).
    pub parents: Vec<Name>,
    pub received: Receipt,
    /// The receipt of the first declaration that carried this text: it is usable from there.
    pub usable_from: Receipt,
}

/// The exact bytes of one page layer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Body {
    pub sha256: String,
    pub bytes: u64,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Occurrence {
    pub id: String,
    pub text: String,
    pub version: SourceVersion,
    pub extraction: String,
    pub page: u32,
    pub layer: String,
    pub start: u64,
    pub end: u64,
    pub quote: String,
    /// A workbook cell's address on the page, where the layer is a workbook's.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cell: Option<String>,
    /// The earliest receipt from which any record about this occurrence is usable.
    pub usable_from: Receipt,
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

/// How an occurrence renders a value: the form it is written in, the pattern of the writing, and
/// the relation that holds between the written value and the declared one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Rendering {
    pub form: String,
    pub written: String,
    pub relation: String,
}

/// What establishes a proposition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "channel", rename_all = "snake_case")]
pub enum Evidence {
    /// The issuer's own structured declaration of a field, in the same receipt as the text.
    StructuredField { subject: Name, field: Name, value: String, received: Receipt },
    /// The text's typed skeleton is the template's.
    TypedSkeleton { template: String },
}

/// What the evidence establishes of a proposition. Nothing is negated; questions the evidence
/// narrows are choices.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Affirmed,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Generator {
    pub name: String,
    /// SHA-256 of the generator binary that produced the record.
    pub binary_sha256: String,
}

/// The families a record's evidence belongs to, for partitions that keep them apart.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Families {
    /// The constituting sources: who wrote the evidence.
    pub sources: Vec<Name>,
    /// The agreements the subject is declared under; empty on template-level records.
    pub parents: Vec<Name>,
    /// The template whose construction the evidence instantiates.
    pub construction: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "claim", rename_all = "snake_case")]
pub enum Claim {
    /// The occurrence's written value equals the field's declared value under `rendering`.
    RenderedValueEquals { occurrence: String, field: Name, value: Value, rendering: Rendering },
    /// The occurrence fills slot `slot` of the template.
    FillsSlot { occurrence: String, template: String, slot: u32 },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Proposition {
    pub id: String,
    #[serde(flatten)]
    pub claim: Claim,
    pub status: Status,
    pub evidence: Vec<Evidence>,
    /// The source whose statement the evidence is.
    pub stated_by: StatedBy,
    pub usable_from: Receipt,
    /// Propositions with one observation key are one piece of evidence (one body, one value),
    /// whatever number of subjects reference the body.
    pub observation: String,
    pub generator: Generator,
    pub families: Families,
}

/// How many observations a relation held in.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Relation {
    pub relation: String,
    pub observations: u64,
}

/// An observation in which no rendering relation held between the slot and the field.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Deviation {
    pub occurrence: String,
    pub written: String,
    pub value: String,
}

/// A candidate field's evidence across the template's observations.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Support {
    /// Distinct pairs of a body and the field's value.
    pub observations: u64,
    pub renders: Vec<Relation>,
    /// The relations that held in every observation.
    pub consistent_relations: Vec<String>,
    pub distinct_values: u64,
    /// Written value and declared value determine each other across every observation.
    pub one_to_one: bool,
    /// The first ten deviations, and how many there are.
    pub deviations: Vec<Deviation>,
    pub deviation_count: u64,
    /// The first ten pairs of occurrences whose written-to-declared or declared-to-written
    /// mapping conflicts, and how many observations conflict.
    pub refuting_pairs: Vec<(String, String)>,
    pub refuting_pair_count: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Alternative {
    pub id: String,
    /// The field the slot writes; none for "the slot writes no declared field's value".
    pub states: Option<Name>,
    pub support: Option<Support>,
}

/// One value written in more than one way across the slot's observations.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PrecisionChange {
    pub value: String,
    pub written: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Choice {
    /// The shared choice's identity (template and slot), the same in every version.
    pub id: String,
    pub version: u64,
    pub question: String,
    pub template: String,
    pub slot: u32,
    pub form: String,
    /// Why exactly one candidate holds.
    pub partition: String,
    /// How the compatible subset is decided.
    pub criterion: String,
    pub candidates: Vec<Alternative>,
    /// Ids of the candidates the evidence leaves compatible, always fewer than the candidates.
    pub compatible: Vec<String>,
    pub observations: u64,
    pub precision_changes: Vec<PrecisionChange>,
    pub precision_change_count: u64,
    pub usable_from: Receipt,
    pub generator: Generator,
    pub families: Families,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Count {
    pub written: String,
    pub observations: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TemplateSlot {
    pub slot: u32,
    /// number, date or time.
    pub form: String,
    /// How the slot's fillers are written, by pattern, over distinct observations.
    pub written: Vec<Count>,
}

/// A template: the invariant text of a construction, with its typed slots.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Template {
    pub id: String,
    pub parameter: Name,
    /// Literal tokens and `{k:form}` slots, in order.
    pub skeleton: String,
    pub slots: Vec<TemplateSlot>,
    /// Distinct observations, subject references, and distinct parent sets, as of
    /// `counted_through`; these counts are not training inputs.
    pub observations: u64,
    pub texts: u64,
    pub parents: u64,
    pub first_received: Receipt,
    /// The receipt of the second distinct observation.
    pub usable_from: Receipt,
    pub counted_through: Receipt,
    pub generator: Generator,
    pub families: Families,
}

/// One field a declaration states, exactly.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclaredField {
    pub name: Name,
    pub value: Value,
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

/// A worked example the world published: a listing's declaration in force, and what its issuer
/// determined it pays.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Case {
    pub id: String,
    /// The determination this case is one source's statement in force for: every case of one
    /// determination names it, so it is scored once.
    pub determination: String,
    pub listing: Name,
    /// The source whose statement of the listing was in force.
    pub stated_by: StatedBy,
    pub constituting_source: Option<Name>,
    /// The agreements the listing is declared under: the issuer's construction.
    pub parents: Vec<Name>,
    /// The receipt of the declaration version in force at the determination.
    pub declared: Receipt,
    /// That version's texts, by id in `texts.jsonl`, and its fields.
    pub texts: Vec<String>,
    pub fields: Vec<DeclaredField>,
    pub outcome: Outcome,
    /// The earlier case of this listing that this one revises (a preliminary made final, a
    /// corrected determination).
    pub supersedes: Option<String>,
    pub usable_from: Receipt,
    pub generator: Generator,
    pub families: Families,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TextChange {
    pub parameter: Name,
    pub before: Option<String>,
    pub after: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FieldChange {
    pub name: Name,
    pub before: Option<Value>,
    pub after: Option<Value>,
}

/// A declaration's amendment: what changed from one version to the next.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Revision {
    pub id: String,
    pub subject: Name,
    /// The source that restated the subject; both versions are its statements.
    pub stated_by: StatedBy,
    pub before: Receipt,
    pub after: Receipt,
    pub texts: Vec<TextChange>,
    pub fields: Vec<FieldChange>,
    pub usable_from: Receipt,
    pub generator: Generator,
    pub families: Families,
}

/// One served version of a governing source, read into its text layers, with its lineage.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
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
