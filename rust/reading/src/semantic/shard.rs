//! Verified, causal, multi-tape, family-partitioned reader for System One Schema-4 corpus shards.
//!
//! Every shard is held mechanically to its `manifest.json` before any record is consumed:
//! schema version (`4`, failing closed on older schemas), `SCHEMA.md` digest, per-tape
//! receipt spans (`tapes: [{tape, from, through}]`), and every JSONL file's exact SHA-256,
//! line count, and byte count (streamed, never loaded whole into RAM for hashing).
//!
//! Multi-tape causality:
//! - Every receipt carries `{ tape, seq, wall_ns, cut_ns }`, where `cut_ns` is the monotonic
//!   running maximum of `wall_ns` along that tape through `seq`.
//! - The loader rejects `cut_ns == 0`, rejects `cut_ns < wall_ns`, verifies every receipt's
//!   `tape` and `seq` lie inside `manifest.tapes[tape]`, and fails closed if `cut_ns` ever
//!   decreases as `seq` increases within any tape.
//! - At an exclusive cut `cut_ns`, only records with `usable_from.cut_ns < cut_ns` enter
//!   the view — guaranteed to be an exact `seq`-prefix of every constituent tape.
//! - Statement-derived records (`texts`, `cases`, `revisions`) carry `stated_by: { origin,
//!   grammar }` so declaration versions and amendments are compared strictly within one
//!   `(subject, stated_by)` lineage, never across distinct feeds.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::ops::{Bound, Range};
use std::path::Path;

use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::safetensors::hex;
use crate::semantic::determination::{
    lessons, ConstructionPrograms, DeterminationCensus, Governing,
};
use crate::semantic::egraph::ClauseId;
use crate::semantic::graph::ByteSpan;
use crate::semantic::index::HierarchicalIndex;
use crate::semantic::graph::GraphChoice;
use crate::semantic::intervention::{extract_amendment_choice, AmendmentEvidence};

/// Supported corpus shard schema version (Schema 4: multi-tape `cut_ns` + `stated_by` keying).
// classified(wire_fact): Schema 4 multi-tape corpus format agreed with rust/reading/training/corpus
pub const SCHEMA_VERSION: u64 = 4;

/// Core required JSONL channels of a Schema-4 shard. Any additional channel recorded in
/// `manifest.files` (such as `documents`) is verified dynamically by exact SHA-256, line
/// count, and byte count without requiring a closed channel list.
pub const CORE_SHARD_KINDS: [&str; 8] = [
    "bodies",
    "texts",
    "occurrences",
    "propositions",
    "templates",
    "choices",
    "cases",
    "revisions",
];

/// A scoped identifier (`registry`, `code`) carried as open-vocabulary data.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Name {
    pub registry: String,
    pub code: String,
}

impl Name {
    /// Open-vocabulary natural descriptor fed to the contextual encoder.
    /// Never maps to a fixed class index.
    pub fn descriptor(&self) -> String {
        format!("{}: {}", self.registry, self.code)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.registry, self.code)
    }
}

/// Identity of the declared stating source (`origin`, declared channel `grammar`) that
/// produced a statement (`rows/sources`). Declaration versions and amendments are keyed
/// strictly by `(subject, stated_by)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StatedBy {
    pub origin: String,
    pub grammar: String,
}

/// Tape receipt coordinate. `wall_ns` is the raw receipt stamp; `cut_ns` is the monotonic
/// running maximum of `wall_ns` along `tape` through `seq`. Usable at exclusive cuts `> cut_ns`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Receipt {
    pub tape: String,
    pub seq: u64,
    pub wall_ns: u64,
    pub cut_ns: u64,
}

/// Covered `[from, through]` receipt interval of one constituent tape in a multi-tape shard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TapeSpan {
    pub tape: String,
    pub from: Receipt,
    pub through: Receipt,
}

/// Source identity and SHA-256 digest of a document version.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceVersionRecord {
    pub source: Name,
    pub sha256: String,
}

/// Family membership used to enforce issuer- and construction-disjoint evaluation splits.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Families {
    pub sources: Vec<Name>,
    pub parents: Vec<Name>,
    pub construction: Option<String>,
}

/// Verified file receipt recorded in `manifest.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileReceipt {
    pub path: String,
    pub sha256: String,
    pub lines: u64,
    pub bytes: u64,
}

/// Verified manifest of a multi-tape Schema-4 shard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedManifest {
    pub schema: u64,
    pub tapes: BTreeMap<String, TapeSpan>,
    pub schema_doc_sha256: String,
    pub files: BTreeMap<String, FileReceipt>,
}

impl VerifiedManifest {
    /// True iff `cut_ns` lies inside the union of covered `[from.cut_ns, through.cut_ns]`
    /// intervals across the shard's constituent tapes.
    pub fn covers_cut(&self, cut_ns: u64) -> bool {
        self.tapes
            .values()
            .any(|t| cut_ns >= t.from.cut_ns && cut_ns <= t.through.cut_ns)
    }

    /// Exclusive cut immediately after the latest receipt across all constituent tapes,
    /// for full-shard evaluation without claiming a false contiguous manifest span.
    pub fn full_exclusive_cut(&self) -> Result<u64, String> {
        let max_cut = self
            .tapes
            .values()
            .map(|t| t.through.cut_ns)
            .max()
            .ok_or("manifest has no tapes")?;
        max_cut
            .checked_add(1)
            .ok_or_else(|| "manifest cut_ns overflow".into())
    }
}

/// Exact UTF-8 bytes of one content-addressed text layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyRecord {
    pub sha256: String,
    pub bytes: u64,
    pub text: String,
}

/// One extracted page/layer entry on a `TextRecord`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextPageRecord {
    pub number: u32,
    pub layer: String,
    pub bytes: u64,
    pub cell: Option<String>,
}

/// One edition of one declared text parameter under `(subject, stated_by)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextRecord {
    pub id: String,
    pub subject_agreement: Name,
    pub subject_parameter: Name,
    pub stated_by: StatedBy,
    /// The issuer source the subject is constituted under, where stated.
    pub constituting_source: Option<Name>,
    /// The agreements the subject is declared under: the issuer's construction (its event,
    /// its series).
    pub parents: Vec<Name>,
    pub extraction: String,
    pub pages: Vec<TextPageRecord>,
    pub usable_from: Receipt,
}

/// A contextual span addressed to its immutable text layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OccurrenceRecord {
    pub id: String,
    pub text: String,
    pub version: SourceVersionRecord,
    pub extraction: String,
    pub page: u32,
    pub layer: String,
    pub start: usize,
    pub end: usize,
    pub quote: String,
    pub cell: Option<String>,
    pub usable_from: Receipt,
}

/// One candidate alternative inside a canonical slot-to-field choice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlternativeRecord {
    pub id: String,
    /// `Some(name)` for a declared field, `None` for undeclared / abstention (`none`).
    pub states: Option<Name>,
}

/// A versioned canonical partition choice over a template slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChoiceRecord {
    pub id: String,
    pub version: u64,
    pub question: String,
    pub template: String,
    pub slot: u32,
    pub form: String,
    pub partition: String,
    pub criterion: String,
    pub candidates: Vec<AlternativeRecord>,
    pub compatible: Vec<String>,
    pub observations: u64,
    pub usable_from: Receipt,
    pub families: Families,
}

/// An addressed span in a verified body layer for one distinct observation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContextualOccurrence {
    pub occurrence_id: String,
    pub layer: String,
    pub bytes: Range<usize>,
    pub quote: String,
    pub observation: String,
    pub usable_cut_ns: u64,
    pub usable_seq: u64,
}

/// One deduplicated, non-vacuous slot-to-field canonical partition choice ready for training
/// or prospective evaluation at an exclusive `cut_ns`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotChoiceExample {
    pub choice_id: String,
    pub version: u64,
    pub question: String,
    pub template: String,
    pub slot: u32,
    pub form: String,
    pub families: Families,
    /// Distinct observations (deduplicated by `observation` key) filling `(template, slot)`.
    pub occurrences: Vec<ContextualOccurrence>,
    /// Exhaustive candidate partition (`Some(field)` or `None` for undeclared/abstention).
    pub candidates: Vec<Option<Name>>,
    /// Strict non-empty compatible mask aligned with `candidates`.
    pub compatible: Vec<bool>,
    pub usable_cut_ns: u64,
}

/// An established structural role equivalence or within-template role contrast pair,
/// derived strictly from observed `fills_slot` evidence (never from unannotated spans).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoleContrastExample {
    pub template: String,
    pub families: Families,
    pub anchor: ContextualOccurrence,
    /// Distinct observation filling the same `(template, slot)` as `anchor`.
    pub same_role: ContextualOccurrence,
    /// Distinct observation(s) in the same template filling strictly different slots.
    pub different_roles: Vec<ContextualOccurrence>,
}

/// Family-disjoint filter preventing source-family or construction-family leakage across
/// training and held-out evaluation populations.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FamilyPartition {
    /// If non-empty, only records whose `families.sources` intersects this set pass.
    pub include_sources: BTreeSet<Name>,
    /// Any record whose `families.sources` intersects this set is excluded.
    pub exclude_sources: BTreeSet<Name>,
    /// If non-empty, only records whose `families.construction` is in this set pass.
    pub include_constructions: BTreeSet<String>,
    /// Any record whose `families.construction` is in this set is excluded.
    pub exclude_constructions: BTreeSet<String>,
}

impl FamilyPartition {
    /// Returns true iff `families` satisfies every inclusion and exclusion constraint.
    /// Exclusion always wins over inclusion so held-out issuer families can never leak
    /// even when a contract cites multiple constituting sources.
    pub fn admits(&self, families: &Families) -> bool {
        if families
            .sources
            .iter()
            .any(|source| self.exclude_sources.contains(source))
        {
            return false;
        }
        if let Some(construction) = &families.construction {
            if self.exclude_constructions.contains(construction) {
                return false;
            }
        }
        if !self.include_sources.is_empty()
            && !families
                .sources
                .iter()
                .any(|source| self.include_sources.contains(source))
        {
            return false;
        }
        if !self.include_constructions.is_empty() {
            match &families.construction {
                Some(construction) if self.include_constructions.contains(construction) => {}
                Some(_) | None => return false,
            }
        }
        true
    }
}

/// An issuer's worked example: one source's declaration in force and its public determination.
/// Multiple sources stating one listing produce separate cases sharing the same `determination`
/// id so each determination is scored once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseRecord {
    pub id: String,
    pub determination: String,
    pub listing: Name,
    pub stated_by: StatedBy,
    /// The receipt of the declaration version in force at the determination.
    pub declared: Receipt,
    pub texts: Vec<String>,
    pub declared_fields: Vec<Name>,
    pub label: String,
    /// The payout per contract, exact, in `unit_asset` units of `unit_scale`.
    pub payout: String,
    /// The asset the payout is stated in, where the unit's numerator is an asset.
    pub unit_asset: Option<Name>,
    /// A wire payout `v` is the quantity `v · unit_scale`.
    pub unit_scale: String,
    pub basis: Option<String>,
    pub preliminary: bool,
    pub stated_underlying_text: Option<String>,
    pub stated_underlying_exact: Option<String>,
    pub supersedes: Option<String>,
    pub usable_from: Receipt,
    pub families: Families,
}

/// One text parameter added, amended, or withdrawn in a same-source declaration revision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextChangeRecord {
    pub parameter: Name,
    pub before: Option<String>,
    pub after: Option<String>,
}

/// A same-source declaration amendment recording changed texts and fields between two versions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevisionRecord {
    pub id: String,
    pub subject: Name,
    pub stated_by: StatedBy,
    pub before: Receipt,
    pub after: Receipt,
    pub text_changes: Vec<TextChangeRecord>,
    pub changed_field_names: Vec<Name>,
    pub usable_from: Receipt,
    pub families: Families,
}

/// One served version of a governing source (a rulebook, a contract's terms), read into its
/// page layers: the latest version of its source usable before the view's cut.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentRecord {
    pub id: String,
    pub source: Name,
    pub sha256: String,
    pub pages: Vec<TextPageRecord>,
    pub usable_from: Receipt,
}

/// The usable time a view holds. Every record usable before `cut_ns` is context; a supervision
/// target (a slot choice, a role contrast, an amendment, a determination's lesson) enters only
/// when it became usable at or after `targets_from_ns`. A prospective evaluation reads the
/// world through its cut and is scored only on what became known after training's cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    pub targets_from_ns: u64,
    pub cut_ns: u64,
}

impl Window {
    /// Every target usable before `cut_ns`.
    pub fn before(cut_ns: u64) -> Self {
        Self {
            targets_from_ns: 0,
            cut_ns,
        }
    }

    /// The targets usable in `[targets_from_ns, cut_ns)`, read against everything before `cut_ns`.
    pub fn between(targets_from_ns: u64, cut_ns: u64) -> Result<Self, String> {
        if targets_from_ns > cut_ns {
            return Err(format!(
                "target window starts ({targets_from_ns}) after its cut ({cut_ns})"
            ));
        }
        Ok(Self {
            targets_from_ns,
            cut_ns,
        })
    }

    pub fn holds_target(&self, usable_cut_ns: u64) -> bool {
        usable_cut_ns >= self.targets_from_ns && usable_cut_ns < self.cut_ns
    }
}

/// One occurrence that fills a slot of a template: where it is (its layer and bytes), what it
/// writes, and when the observation that placed it became usable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotSite {
    pub template: String,
    pub slot: u32,
    pub layer: String,
    pub bytes: Range<usize>,
    pub quote: String,
    pub usable_cut_ns: u64,
}

/// Causal, verified, family-filtered view of a multi-tape Schema-4 shard at exclusive `cut_ns`.
#[derive(Clone, Debug)]
pub struct CausalShard {
    pub manifest: VerifiedManifest,
    pub cut_ns: u64,
    pub window: Window,
    pub bodies: BTreeMap<String, BodyRecord>,
    pub texts: BTreeMap<String, TextRecord>,
    /// Every template slot filled in each layer, by layer.
    pub slot_sites: BTreeMap<String, Vec<SlotSite>>,
    /// The governing documents in force at the cut, by source.
    pub documents: BTreeMap<Name, DocumentRecord>,
    /// Every page of those documents, indexed for routing (`semantic::index`).
    pub governing: HierarchicalIndex,
    pub slot_choices: Vec<SlotChoiceExample>,
    pub role_contrasts: Vec<RoleContrastExample>,
    /// Latest non-superseded public determination cases usable before `cut_ns`.
    pub cases: Vec<CaseRecord>,
    /// Same-reader declaration amendments usable before `cut_ns`.
    pub revisions: Vec<RevisionRecord>,
    /// Non-vacuous causal amendment `GraphChoice`s derived from `revisions` + `texts`.
    pub amendment_choices: Vec<GraphChoice>,
    /// Determinations as lessons: what each determination did to the version space of the
    /// payout programs its construction's texts admit (`semantic::determination`).
    pub determination_choices: Vec<GraphChoice>,
    pub determination_census: DeterminationCensus,
    /// Every construction's payout programs: what its determinations compile its texts to.
    pub determination_programs: Vec<ConstructionPrograms>,
    pub total_choices_seen: usize,
    pub deduplicated_choices: usize,
    pub filtered_out_by_family: usize,
    pub choices_without_occurrences: usize,
}

/// Per-tape monotonic clock auditor ensuring every receipt belongs to a declared tape span
/// and `cut_ns` never decreases as `seq` increases within any tape.
struct TapeClockAudit<'a> {
    tapes: &'a BTreeMap<String, TapeSpan>,
    seen: BTreeMap<String, BTreeMap<u64, u64>>,
}

impl<'a> TapeClockAudit<'a> {
    fn new(tapes: &'a BTreeMap<String, TapeSpan>) -> Self {
        Self {
            tapes,
            seen: BTreeMap::new(),
        }
    }

    fn verify(&mut self, r: &Receipt) -> Result<(), String> {
        let span = self
            .tapes
            .get(&r.tape)
            .ok_or_else(|| format!("receipt references undeclared tape `{}`", r.tape))?;
        if r.seq < span.from.seq || r.seq > span.through.seq {
            return Err(format!(
                "receipt seq {} outside tape `{}` span [{}..={}]",
                r.seq, r.tape, span.from.seq, span.through.seq
            ));
        }
        if r.cut_ns < span.from.cut_ns || r.cut_ns > span.through.cut_ns {
            return Err(format!(
                "receipt cut_ns {} outside tape `{}` span [{}..={}]",
                r.cut_ns, r.tape, span.from.cut_ns, span.through.cut_ns
            ));
        }
        let tape_map = self.seen.entry(r.tape.clone()).or_default();
        if let Some(&existing) = tape_map.get(&r.seq) {
            if existing != r.cut_ns {
                return Err(format!(
                    "conflicting cut_ns ({existing} vs {}) for ({}, seq={})",
                    r.cut_ns, r.tape, r.seq
                ));
            }
            return Ok(());
        }
        if let Some((&prev_seq, &prev_cut)) = tape_map.range(..r.seq).next_back() {
            if prev_cut > r.cut_ns {
                return Err(format!(
                    "non-monotonic cut_ns on tape `{}`: seq {prev_seq} has {prev_cut} > seq {} has {}",
                    r.tape, r.seq, r.cut_ns
                ));
            }
        }
        if let Some((&next_seq, &next_cut)) = tape_map
            .range((Bound::Excluded(r.seq), Bound::Unbounded))
            .next()
        {
            if r.cut_ns > next_cut {
                return Err(format!(
                    "non-monotonic cut_ns on tape `{}`: seq {} has {} > seq {next_seq} has {next_cut}",
                    r.tape, r.seq, r.cut_ns
                ));
            }
        }
        tape_map.insert(r.seq, r.cut_ns);
        Ok(())
    }
}

fn req<'a>(v: &'a Value, key: &str) -> Result<&'a Value, String> {
    v.get(key)
        .ok_or_else(|| format!("missing required field `{key}`"))
}

fn req_str<'a>(v: &'a Value, key: &str) -> Result<&'a str, String> {
    req(v, key)?
        .as_str()
        .ok_or_else(|| format!("field `{key}` is not a string"))
}

fn req_u64(v: &Value, key: &str) -> Result<u64, String> {
    req(v, key)?
        .as_u64()
        .ok_or_else(|| format!("field `{key}` is not an unsigned integer"))
}

fn req_u32(v: &Value, key: &str) -> Result<u32, String> {
    u32::try_from(req_u64(v, key)?).map_err(|_| format!("field `{key}` overflows u32"))
}

fn req_usize(v: &Value, key: &str) -> Result<usize, String> {
    usize::try_from(req_u64(v, key)?).map_err(|_| format!("field `{key}` overflows usize"))
}

fn parse_name(v: &Value) -> Result<Name, String> {
    let registry = req_str(v, "registry")?;
    let code = req_str(v, "code")?;
    if registry.is_empty() || code.is_empty() {
        return Err("empty registry or code in Name".into());
    }
    Ok(Name {
        registry: registry.to_owned(),
        code: code.to_owned(),
    })
}

fn parse_stated_by(v: &Value) -> Result<StatedBy, String> {
    let origin = req_str(v, "origin")?;
    let grammar = req_str(v, "grammar")?;
    if origin.is_empty() || grammar.is_empty() {
        return Err("empty origin or grammar in StatedBy".into());
    }
    Ok(StatedBy {
        origin: origin.to_owned(),
        grammar: grammar.to_owned(),
    })
}

pub(crate) fn parse_receipt(v: &Value) -> Result<Receipt, String> {
    let tape = req_str(v, "tape")?;
    if tape.is_empty() {
        return Err("empty tape identity in Receipt".into());
    }
    let seq = req_u64(v, "seq")?;
    let wall_ns = req_u64(v, "wall_ns")?;
    let cut_ns = req_u64(v, "cut_ns")?;
    if cut_ns == 0 {
        return Err("receipt cut_ns must be strictly positive".into());
    }
    if cut_ns < wall_ns {
        return Err(format!(
            "receipt cut_ns ({cut_ns}) precedes raw wall_ns ({wall_ns})"
        ));
    }
    Ok(Receipt {
        tape: tape.to_owned(),
        seq,
        wall_ns,
        cut_ns,
    })
}

fn parse_families(v: &Value) -> Result<Families, String> {
    let sources_arr = req(v, "sources")?
        .as_array()
        .ok_or("families.sources is not an array")?;
    let mut sources = Vec::with_capacity(sources_arr.len());
    for item in sources_arr {
        sources.push(parse_name(item)?);
    }
    let parents_arr = req(v, "parents")?
        .as_array()
        .ok_or("families.parents is not an array")?;
    let mut parents = Vec::with_capacity(parents_arr.len());
    for item in parents_arr {
        parents.push(parse_name(item)?);
    }
    let construction = match req(v, "construction")? {
        Value::Null => None,
        Value::String(s) => Some(s.clone()),
        Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_) => {
            return Err("families.construction must be string or null".into());
        }
    };
    Ok(Families {
        sources,
        parents,
        construction,
    })
}

fn stream_hash_and_counts(path: &Path) -> Result<(String, u64, u64), String> {
    let mut file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    // classified(measured_machine): 1 MiB sequential I/O hash buffer
    let mut buf = vec![0u8; 1 << 20];
    let mut lines: u64 = 0;
    let mut bytes: u64 = 0;
    loop {
        let n = file
            .read(&mut buf)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        let chunk = &buf[..n];
        hasher.update(chunk);
        let chunk_lines = u64::try_from(chunk.iter().filter(|b| **b == b'\n').count())
            .map_err(|_| "line count overflow")?;
        let chunk_bytes = u64::try_from(n).map_err(|_| "byte count overflow")?;
        lines = lines
            .checked_add(chunk_lines)
            .ok_or("line count overflow")?;
        bytes = bytes
            .checked_add(chunk_bytes)
            .ok_or("byte count overflow")?;
    }
    let digest: [u8; 32] = hasher.finalize().into();
    Ok((hex(&digest), lines, bytes))
}

fn read_jsonl(
    path: &Path,
    expected_tag: &str,
    mut on_record: impl FnMut(&Value) -> Result<(), String>,
) -> Result<u64, String> {
    let file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut line_no: u64 = 0;
    for raw in BufReader::new(file).lines() {
        let line = raw.map_err(|e| format!("{}: {e}", path.display()))?;
        line_no = line_no.checked_add(1).ok_or("line number overflow")?;
        let v: Value = serde_json::from_str(&line)
            .map_err(|e| format!("{}:{line_no}: {e}", path.display()))?;
        let tag =
            req_str(&v, "record").map_err(|e| format!("{}:{line_no}: {e}", path.display()))?;
        if tag != expected_tag {
            return Err(format!(
                "{}:{line_no}: expected record tag `{expected_tag}`, found `{tag}`",
                path.display()
            ));
        }
        on_record(&v).map_err(|e| format!("{}:{line_no}: {e}", path.display()))?;
    }
    Ok(line_no)
}

impl VerifiedManifest {
    /// Verify `manifest.json`, `SCHEMA.md`, `tapes: [{tape, from, through}]`, and every
    /// declared `.jsonl` channel by streaming SHA-256, line count, and byte count.
    /// Any corruption, older schema, or clock violation fails closed.
    pub fn open_and_verify(dir: &Path) -> Result<Self, String> {
        let manifest_path = dir.join("manifest.json");
        let manifest_file =
            File::open(&manifest_path).map_err(|e| format!("{}: {e}", manifest_path.display()))?;
        let manifest: Value = serde_json::from_reader(BufReader::new(manifest_file))
            .map_err(|e| format!("{}: {e}", manifest_path.display()))?;
        let schema = req_u64(&manifest, "schema")?;
        if schema != SCHEMA_VERSION {
            return Err(format!(
                "unsupported corpus shard schema {schema} (expected {SCHEMA_VERSION})"
            ));
        }
        let tapes_arr = req(&manifest, "tapes")?
            .as_array()
            .ok_or("manifest.tapes is not an array")?;
        if tapes_arr.is_empty() {
            return Err("manifest.tapes must be non-empty".into());
        }
        let mut tapes = BTreeMap::new();
        for entry in tapes_arr {
            let tape = req_str(entry, "tape")?.to_owned();
            if tape.is_empty() {
                return Err("empty tape name in manifest.tapes".into());
            }
            let from = parse_receipt(req(entry, "from")?)?;
            let through = parse_receipt(req(entry, "through")?)?;
            if from.tape != tape || through.tape != tape {
                return Err(format!(
                    "manifest tape span `{tape}` receipt tape mismatch"
                ));
            }
            if from.seq > through.seq || from.cut_ns > through.cut_ns {
                return Err(format!("inverted manifest tape span for `{tape}`"));
            }
            if tapes
                .insert(
                    tape.clone(),
                    TapeSpan {
                        tape,
                        from,
                        through,
                    },
                )
                .is_some()
            {
                return Err("duplicate tape entry in manifest.tapes".into());
            }
        }
        let schema_doc = req(&manifest, "schema_doc")?;
        let schema_doc_rel = req_str(schema_doc, "path")?;
        let schema_doc_expected = req_str(schema_doc, "sha256")?;
        if Path::new(schema_doc_rel).file_name() != Some(Path::new(schema_doc_rel).as_os_str()) {
            return Err("schema_doc path must be a plain filename".into());
        }
        let (schema_doc_actual, _, _) = stream_hash_and_counts(&dir.join(schema_doc_rel))?;
        if schema_doc_actual != schema_doc_expected {
            return Err(format!(
                "SCHEMA.md digest mismatch: expected {schema_doc_expected}, got {schema_doc_actual}"
            ));
        }
        let files_obj = req(&manifest, "files")?
            .as_object()
            .ok_or("manifest.files is not an object")?;
        for kind in CORE_SHARD_KINDS {
            if !files_obj.contains_key(kind) {
                return Err(format!("manifest.files missing required `{kind}`"));
            }
        }
        let mut files = BTreeMap::new();
        for (kind, entry) in files_obj {
            let rel = req_str(entry, "path")?;
            if Path::new(rel).file_name() != Some(Path::new(rel).as_os_str()) {
                return Err(format!(
                    "manifest file `{kind}` path must be a plain filename"
                ));
            }
            let expected_sha = req_str(entry, "sha256")?;
            let expected_lines = req_u64(entry, "lines")?;
            let expected_bytes = req_u64(entry, "bytes")?;
            let (actual_sha, actual_lines, actual_bytes) = stream_hash_and_counts(&dir.join(rel))?;
            if actual_sha != expected_sha
                || actual_lines != expected_lines
                || actual_bytes != expected_bytes
            {
                return Err(format!(
                    "shard file `{rel}` failed integrity check: expected ({expected_sha}, {expected_lines} lines, {expected_bytes} bytes), got ({actual_sha}, {actual_lines} lines, {actual_bytes} bytes)"
                ));
            }
            files.insert(
                kind.clone(),
                FileReceipt {
                    path: rel.to_owned(),
                    sha256: actual_sha,
                    lines: actual_lines,
                    bytes: actual_bytes,
                },
            );
        }
        Ok(Self {
            schema,
            tapes,
            schema_doc_sha256: schema_doc_actual,
            files,
        })
    }
}

impl CausalShard {
    /// Verify the shard on disk and load a strictly causal (`usable_from.cut_ns < cut_ns`),
    /// family-filtered, observation-deduplicated training/evaluation view.
    pub fn load(dir: &Path, window: Window, filter: &FamilyPartition) -> Result<Self, String> {
        let manifest = VerifiedManifest::open_and_verify(dir)?;
        Self::load_with_manifest(dir, manifest, window, filter)
    }

    /// Load using a pre-verified manifest (for loading multiple cuts/splits from one verified shard).
    pub fn load_with_manifest(
        dir: &Path,
        manifest: VerifiedManifest,
        window: Window,
        filter: &FamilyPartition,
    ) -> Result<Self, String> {
        let cut_ns = window.cut_ns;
        if cut_ns == 0 {
            return Err("exclusive cut_ns must be strictly positive".into());
        }
        let mut clock = TapeClockAudit::new(&manifest.tapes);

        // 1. Load and hash-verify all content-addressed bodies.
        let mut all_bodies = BTreeMap::<String, BodyRecord>::new();
        read_jsonl(&dir.join(&manifest.files["bodies"].path), "body", |v| {
            let sha256 = req_str(v, "sha256")?.to_owned();
            let bytes = req_u64(v, "bytes")?;
            let text = req_str(v, "text")?.to_owned();
            let len = u64::try_from(text.len()).map_err(|_| "body length overflow")?;
            if len != bytes {
                return Err(format!("body {sha256} byte length mismatch"));
            }
            let actual: [u8; 32] = Sha256::digest(text.as_bytes()).into();
            if hex(&actual) != sha256 {
                return Err(format!("body {sha256} content hash mismatch"));
            }
            if all_bodies
                .insert(
                    sha256.clone(),
                    BodyRecord {
                        sha256,
                        bytes,
                        text,
                    },
                )
                .is_some()
            {
                return Err("duplicate body sha256 in bodies.jsonl".into());
            }
            Ok(())
        })?;

        // 2. Load texts usable before `cut_ns` (resolving text_id -> verified body layers).
        let mut texts = BTreeMap::<String, TextRecord>::new();
        read_jsonl(&dir.join(&manifest.files["texts"].path), "text", |v| {
            let usable_from = parse_receipt(req(v, "usable_from")?)?;
            clock.verify(&usable_from)?;
            if usable_from.cut_ns >= cut_ns {
                return Ok(());
            }
            let id = req_str(v, "id")?.to_owned();
            let subject = req(v, "subject")?;
            let subject_agreement = parse_name(req(subject, "agreement")?)?;
            let subject_parameter = parse_name(req(subject, "parameter")?)?;
            let stated_by = parse_stated_by(req(v, "stated_by")?)?;
            let constituting_source = match req(v, "constituting_source")? {
                Value::Null => None,
                other @ Value::Object(_) => Some(parse_name(other)?),
                Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => {
                    return Err("text.constituting_source must be object or null".into());
                }
            };
            let mut parents = Vec::new();
            for item in req(v, "parents")?
                .as_array()
                .ok_or("text.parents is not an array")?
            {
                parents.push(parse_name(item)?);
            }
            let extraction = req_str(v, "extraction")?.to_owned();
            let pages_arr = req(v, "pages")?
                .as_array()
                .ok_or("text.pages is not an array")?;
            let mut pages = Vec::with_capacity(pages_arr.len());
            for item in pages_arr {
                let number = req_u32(item, "number")?;
                if number == 0 {
                    return Err("text page number must be 1-based".into());
                }
                let layer = req_str(item, "layer")?.to_owned();
                let bytes = req_u64(item, "bytes")?;
                let body = all_bodies.get(&layer).ok_or_else(|| {
                    format!("text {id} page {number} references unknown body layer {layer}")
                })?;
                if body.bytes != bytes {
                    return Err(format!(
                        "text {id} page {number} byte count mismatch against body {layer}"
                    ));
                }
                let cell = match item.get("cell") {
                    None | Some(Value::Null) => None,
                    Some(Value::String(s)) => Some(s.clone()),
                    Some(
                        Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_),
                    ) => return Err("text.page.cell must be string or null".into()),
                };
                pages.push(TextPageRecord {
                    number,
                    layer,
                    bytes,
                    cell,
                });
            }
            if texts
                .insert(
                    id.clone(),
                    TextRecord {
                        id,
                        subject_agreement,
                        subject_parameter,
                        stated_by,
                        constituting_source,
                        parents,
                        extraction,
                        pages,
                        usable_from,
                    },
                )
                .is_some()
            {
                return Err("duplicate text id".into());
            }
            Ok(())
        })?;

        // 2b. The governing documents in force: the latest version of each source usable before
        //     `cut_ns`, each page a verified body layer.
        let mut documents = BTreeMap::<Name, DocumentRecord>::new();
        if let Some(file) = manifest.files.get("documents") {
            read_jsonl(&dir.join(&file.path), "document", |v| {
                let usable_from = parse_receipt(req(v, "usable_from")?)?;
                clock.verify(&usable_from)?;
                if usable_from.cut_ns >= cut_ns {
                    return Ok(());
                }
                let id = req_str(v, "id")?.to_owned();
                let version = req(v, "version")?;
                let source = parse_name(req(version, "source")?)?;
                let sha256 = req_str(version, "sha256")?.to_owned();
                let mut pages = Vec::new();
                for item in req(v, "pages")?
                    .as_array()
                    .ok_or("document.pages is not an array")?
                {
                    let number = req_u32(item, "number")?;
                    let layer = req_str(item, "layer")?.to_owned();
                    let bytes = req_u64(item, "bytes")?;
                    let body = all_bodies.get(&layer).ok_or_else(|| {
                        format!("document {id} page {number} references unknown body {layer}")
                    })?;
                    if body.bytes != bytes {
                        return Err(format!("document {id} page {number} byte count mismatch"));
                    }
                    let cell = match item.get("cell") {
                        None | Some(Value::Null) => None,
                        Some(Value::String(c)) => Some(c.clone()),
                        Some(
                            Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_),
                        ) => return Err("document.page.cell must be string or null".into()),
                    };
                    pages.push(TextPageRecord {
                        number,
                        layer,
                        bytes,
                        cell,
                    });
                }
                let record = DocumentRecord {
                    id,
                    source: source.clone(),
                    sha256,
                    pages,
                    usable_from,
                };
                match documents.get(&source) {
                    Some(prev)
                        if (
                            prev.usable_from.cut_ns,
                            &prev.usable_from.tape,
                            prev.usable_from.seq,
                        ) >= (
                            record.usable_from.cut_ns,
                            &record.usable_from.tape,
                            record.usable_from.seq,
                        ) => {}
                    Some(_) | None => {
                        documents.insert(source, record);
                    }
                }
                Ok(())
            })?;
        }
        // classified(measured_machine): eight children per node, the factor tests/semantic_index.rs measures on the archived governing PDFs
        let mut governing = HierarchicalIndex::new(8)?;
        for d in documents.values() {
            let mut pages = Vec::with_capacity(d.pages.len());
            for page in &d.pages {
                let body = all_bodies
                    .get(&page.layer)
                    .ok_or("a document page with no body")?;
                if body.text.is_empty() {
                    continue;
                }
                pages.push((
                    ClauseId::new(page.layer.clone(), ByteSpan::new(0, body.text.len())?)?,
                    page.number,
                    body.text.as_str(),
                ));
            }
            governing.index_pages(&d.sha256, &pages)?;
        }

        // 3. Load occurrences usable before `cut_ns` and verify every byte range against its body.
        let mut occurrences = BTreeMap::<String, OccurrenceRecord>::new();
        read_jsonl(
            &dir.join(&manifest.files["occurrences"].path),
            "occurrence",
            |v| {
                let usable_from = parse_receipt(req(v, "usable_from")?)?;
                clock.verify(&usable_from)?;
                if usable_from.cut_ns >= cut_ns {
                    return Ok(());
                }
                let id = req_str(v, "id")?.to_owned();
                let text = req_str(v, "text")?.to_owned();
                let ver = req(v, "version")?;
                let version = SourceVersionRecord {
                    source: parse_name(req(ver, "source")?)?,
                    sha256: req_str(ver, "sha256")?.to_owned(),
                };
                let extraction = req_str(v, "extraction")?.to_owned();
                let page = req_u32(v, "page")?;
                if page == 0 {
                    return Err("occurrence page must be 1-based".into());
                }
                let layer = req_str(v, "layer")?.to_owned();
                let start = req_usize(v, "start")?;
                let end = req_usize(v, "end")?;
                let quote = req_str(v, "quote")?.to_owned();
                if start >= end {
                    return Err("occurrence range must be non-empty".into());
                }
                let body = all_bodies.get(&layer).ok_or_else(|| {
                    format!("occurrence {id} references unknown body layer {layer}")
                })?;
                if body.text.get(start..end) != Some(quote.as_str()) {
                    return Err(format!(
                        "occurrence {id} quote does not match body[{start}..{end}]"
                    ));
                }
                let cell = match v.get("cell") {
                    None | Some(Value::Null) => None,
                    Some(Value::String(s)) => Some(s.clone()),
                    Some(
                        Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_),
                    ) => return Err("occurrence.cell must be string or null".into()),
                };
                if occurrences
                    .insert(
                        id.clone(),
                        OccurrenceRecord {
                            id,
                            text,
                            version,
                            extraction,
                            page,
                            layer,
                            start,
                            end,
                            quote,
                            cell,
                            usable_from,
                        },
                    )
                    .is_some()
                {
                    return Err("duplicate occurrence id".into());
                }
                Ok(())
            },
        )?;

        // 4. Load latest causal version of every shared Choice before `cut_ns`.
        let mut latest_choices = BTreeMap::<String, ChoiceRecord>::new();
        let mut total_choices_seen: usize = 0;
        read_jsonl(&dir.join(&manifest.files["choices"].path), "choice", |v| {
            let usable_from = parse_receipt(req(v, "usable_from")?)?;
            clock.verify(&usable_from)?;
            if usable_from.cut_ns >= cut_ns {
                return Ok(());
            }
            total_choices_seen = total_choices_seen
                .checked_add(1)
                .ok_or("choice count overflow")?;
            let id = req_str(v, "id")?.to_owned();
            let version = req_u64(v, "version")?;
            if version == 0 {
                return Err("choice version must start at 1".into());
            }
            let question = req_str(v, "question")?.to_owned();
            let template = req_str(v, "template")?.to_owned();
            let slot = req_u32(v, "slot")?;
            let form = req_str(v, "form")?.to_owned();
            let partition = req_str(v, "partition")?.to_owned();
            let criterion = req_str(v, "criterion")?.to_owned();
            let cand_arr = req(v, "candidates")?
                .as_array()
                .ok_or("choice.candidates is not an array")?;
            let mut candidates = Vec::with_capacity(cand_arr.len());
            let mut seen_cand_ids = BTreeSet::new();
            for item in cand_arr {
                let cid = req_str(item, "id")?.to_owned();
                if !seen_cand_ids.insert(cid.clone()) {
                    return Err(format!("duplicate candidate id `{cid}` in choice `{id}`"));
                }
                let states = match req(item, "states")? {
                    Value::Null => None,
                    other @ Value::Object(_) => Some(parse_name(other)?),
                    Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => {
                        return Err("candidate.states must be object or null".into());
                    }
                };
                candidates.push(AlternativeRecord { id: cid, states });
            }
            let comp_arr = req(v, "compatible")?
                .as_array()
                .ok_or("choice.compatible is not an array")?;
            let mut compatible = Vec::with_capacity(comp_arr.len());
            let mut seen_comp = BTreeSet::new();
            for item in comp_arr {
                let cid = item
                    .as_str()
                    .ok_or("choice.compatible element is not a string")?
                    .to_owned();
                if !seen_cand_ids.contains(&cid) {
                    return Err(format!(
                        "compatible id `{cid}` absent from candidates in choice `{id}`"
                    ));
                }
                if !seen_comp.insert(cid.clone()) {
                    return Err(format!("duplicate compatible id `{cid}` in choice `{id}`"));
                }
                compatible.push(cid);
            }
            if compatible.is_empty() || compatible.len() >= candidates.len() {
                return Err(format!(
                    "choice `{id}` v{version} must have non-empty strict subset compatible ({} of {})",
                    compatible.len(),
                    candidates.len()
                ));
            }
            let observations = req_u64(v, "observations")?;
            let families = parse_families(req(v, "families")?)?;
            let record = ChoiceRecord {
                id: id.clone(),
                version,
                question,
                template,
                slot,
                form,
                partition,
                criterion,
                candidates,
                compatible,
                observations,
                usable_from,
                families,
            };
            match latest_choices.get(&id) {
                Some(prev) if prev.version == version => {
                    return Err(format!("duplicate choice version {version} for `{id}`"));
                }
                Some(prev) if prev.version > version => {}
                Some(_) | None => {
                    latest_choices.insert(id, record);
                }
            }
            Ok(())
        })?;

        let deduplicated_choices = latest_choices.len();

        // 5. Collect deduplicated `fills_slot` observations and causal per-(subject, reader)
        //    declared field inventory usable before `cut_ns`.
        type SlotObsMap = BTreeMap<(String, u32), BTreeMap<String, ContextualOccurrence>>;
        let mut slot_obs: SlotObsMap = BTreeMap::new();
        let mut slot_sites = BTreeMap::<String, Vec<SlotSite>>::new();
        let mut template_families: BTreeMap<String, Families> = BTreeMap::new();
        let mut declared_fields: BTreeMap<(Name, StatedBy), BTreeMap<Name, u64>> = BTreeMap::new();
        let record_declared_field =
            |map: &mut BTreeMap<(Name, StatedBy), BTreeMap<Name, u64>>,
             subject: Name,
             stated_by: StatedBy,
             field: Name,
             seen_cut_ns: u64| {
                let entry = map
                    .entry((subject, stated_by))
                    .or_default()
                    .entry(field)
                    .or_insert(seen_cut_ns);
                if seen_cut_ns < *entry {
                    *entry = seen_cut_ns;
                }
            };
        read_jsonl(
            &dir.join(&manifest.files["propositions"].path),
            "proposition",
            |v| {
                let usable_from = parse_receipt(req(v, "usable_from")?)?;
                clock.verify(&usable_from)?;
                if usable_from.cut_ns >= cut_ns {
                    return Ok(());
                }
                let claim = req_str(v, "claim")?;
                let stated_by = parse_stated_by(req(v, "stated_by")?)?;
                if claim == "rendered_value_equals" {
                    let field = parse_name(req(v, "field")?)?;
                    if let Some(ev_arr) = v.get("evidence").and_then(Value::as_array) {
                        for ev in ev_arr {
                            if ev.get("channel").and_then(Value::as_str) == Some("structured_field")
                            {
                                if let Some(subj_val) = ev.get("subject") {
                                    let subject = parse_name(subj_val)?;
                                    record_declared_field(
                                        &mut declared_fields,
                                        subject,
                                        stated_by.clone(),
                                        field.clone(),
                                        usable_from.cut_ns,
                                    );
                                }
                            }
                        }
                    }
                    return Ok(());
                }
                if claim != "fills_slot" {
                    return Ok(());
                }
                let status = req_str(v, "status")?;
                if status != "affirmed" {
                    return Err(format!("unexpected proposition status `{status}`"));
                }
                let occ_id = req_str(v, "occurrence")?;
                let template = req_str(v, "template")?.to_owned();
                let slot = req_u32(v, "slot")?;
                let observation = req_str(v, "observation")?.to_owned();
                let families = parse_families(req(v, "families")?)?;
                let occ = occurrences.get(occ_id).ok_or_else(|| {
                    format!("fills_slot references unknown or post-cut occurrence `{occ_id}`")
                })?;
                if occ.usable_from.cut_ns > usable_from.cut_ns
                    || (occ.usable_from.tape == usable_from.tape
                        && occ.usable_from.seq > usable_from.seq)
                {
                    return Err(format!(
                        "fills_slot usable_from ({}, seq={}, cut_ns={}) precedes occurrence ({}, seq={}, cut_ns={})",
                        usable_from.tape,
                        usable_from.seq,
                        usable_from.cut_ns,
                        occ.usable_from.tape,
                        occ.usable_from.seq,
                        occ.usable_from.cut_ns
                    ));
                }
                // Where a slot is filled is a fact about the layer, whatever family the
                // observation that placed it belongs to: a case of an admitted family reads it.
                slot_sites
                    .entry(occ.layer.clone())
                    .or_default()
                    .push(SlotSite {
                        template: template.clone(),
                        slot,
                        layer: occ.layer.clone(),
                        bytes: occ.start..occ.end,
                        quote: occ.quote.clone(),
                        usable_cut_ns: usable_from.cut_ns,
                    });
                if !filter.admits(&families) {
                    return Ok(());
                }
                template_families
                    .entry(template.clone())
                    .or_insert(families);
                let candidate = ContextualOccurrence {
                    occurrence_id: occ.id.clone(),
                    layer: occ.layer.clone(),
                    bytes: occ.start..occ.end,
                    quote: occ.quote.clone(),
                    observation: observation.clone(),
                    usable_cut_ns: usable_from.cut_ns,
                    usable_seq: usable_from.seq,
                };
                let by_obs = slot_obs.entry((template, slot)).or_default();
                match by_obs.get(&observation) {
                    Some(prev)
                        if (prev.usable_cut_ns, prev.usable_seq)
                            <= (candidate.usable_cut_ns, candidate.usable_seq) => {}
                    Some(_) | None => {
                        by_obs.insert(observation, candidate);
                    }
                }
                Ok(())
            },
        )?;

        // 6. Assemble family-filtered SlotChoiceExamples and track retained bodies.
        let mut used_layers = BTreeSet::<String>::new();
        let mut slot_choices = Vec::new();
        let mut filtered_out_by_family: usize = 0;
        let mut choices_without_occurrences: usize = 0;

        for (_, choice) in latest_choices {
            if !window.holds_target(choice.usable_from.cut_ns) {
                continue;
            }
            if !filter.admits(&choice.families) {
                filtered_out_by_family = filtered_out_by_family
                    .checked_add(1)
                    .ok_or("filtered count overflow")?;
                continue;
            }
            let mut occs: Vec<ContextualOccurrence> =
                match slot_obs.get(&(choice.template.clone(), choice.slot)) {
                    Some(map) => map.values().cloned().collect(),
                    None => Vec::new(),
                };
            occs.sort_by(|a, b| {
                a.usable_cut_ns
                    .cmp(&b.usable_cut_ns)
                    .then_with(|| a.usable_seq.cmp(&b.usable_seq))
                    .then_with(|| a.observation.cmp(&b.observation))
            });
            if occs.is_empty() {
                choices_without_occurrences = choices_without_occurrences
                    .checked_add(1)
                    .ok_or("empty-occurrence count overflow")?;
                continue;
            }
            for o in &occs {
                used_layers.insert(o.layer.clone());
            }
            let comp_set: BTreeSet<&str> = choice.compatible.iter().map(String::as_str).collect();
            let mut candidates = Vec::with_capacity(choice.candidates.len());
            let mut compatible = Vec::with_capacity(choice.candidates.len());
            for alt in &choice.candidates {
                candidates.push(alt.states.clone());
                compatible.push(comp_set.contains(alt.id.as_str()));
            }
            slot_choices.push(SlotChoiceExample {
                choice_id: choice.id,
                version: choice.version,
                question: choice.question,
                template: choice.template,
                slot: choice.slot,
                form: choice.form,
                families: choice.families,
                occurrences: occs,
                candidates,
                compatible,
                usable_cut_ns: choice.usable_from.cut_ns,
            });
        }

        // 7. Build established within-template structural role contrast pairs.
        let mut by_template = BTreeMap::<String, BTreeMap<u32, Vec<ContextualOccurrence>>>::new();
        for ((template, slot), map) in &slot_obs {
            let mut list: Vec<ContextualOccurrence> = map.values().cloned().collect();
            list.sort_by(|a, b| {
                a.usable_cut_ns
                    .cmp(&b.usable_cut_ns)
                    .then_with(|| a.usable_seq.cmp(&b.usable_seq))
                    .then_with(|| a.observation.cmp(&b.observation))
            });
            by_template
                .entry(template.clone())
                .or_default()
                .insert(*slot, list);
        }

        let mut role_contrasts = Vec::new();
        for (template, slots) in &by_template {
            // classified(wire_fact): within-template role contrast requires at least two distinct slots
            if slots.len() < 2 {
                continue;
            }
            let families = match template_families.get(template) {
                Some(f) => f.clone(),
                None => continue,
            };
            for (&slot, occs) in slots {
                // classified(wire_fact): same-role equivalence pair requires at least two observations
                if occs.len() < 2 {
                    continue;
                }
                let anchor = occs[0].clone();
                let same_role = occs[1].clone();
                let mut different_roles = Vec::new();
                for (&other_slot, other_occs) in slots {
                    if other_slot == slot {
                        continue;
                    }
                    if let Some(first) = other_occs.first() {
                        different_roles.push(first.clone());
                    }
                }
                if different_roles.is_empty() {
                    continue;
                }
                let usable = different_roles
                    .iter()
                    .chain([&anchor, &same_role])
                    .map(|o| o.usable_cut_ns)
                    .max()
                    .ok_or("a role contrast without occurrences")?;
                if !window.holds_target(usable) {
                    continue;
                }
                used_layers.insert(anchor.layer.clone());
                used_layers.insert(same_role.layer.clone());
                for d in &different_roles {
                    used_layers.insert(d.layer.clone());
                }
                role_contrasts.push(RoleContrastExample {
                    template: template.clone(),
                    families: families.clone(),
                    anchor,
                    same_role,
                    different_roles,
                });
            }
        }

        // 8. Load causal determination cases (`cases.jsonl`), keeping only non-superseded
        //    latest editions usable before `cut_ns` and matching `filter`.
        let mut raw_cases = Vec::<CaseRecord>::new();
        let mut superseded_case_ids = BTreeSet::<String>::new();
        read_jsonl(&dir.join(&manifest.files["cases"].path), "case", |v| {
            let usable_from = parse_receipt(req(v, "usable_from")?)?;
            clock.verify(&usable_from)?;
            if usable_from.cut_ns >= cut_ns {
                return Ok(());
            }
            let families = parse_families(req(v, "families")?)?;
            if !filter.admits(&families) {
                return Ok(());
            }
            let id = req_str(v, "id")?.to_owned();
            let determination = req_str(v, "determination")?.to_owned();
            if determination.is_empty() {
                return Err("empty case determination id".into());
            }
            let listing = parse_name(req(v, "listing")?)?;
            let stated_by = parse_stated_by(req(v, "stated_by")?)?;
            let texts_arr = req(v, "texts")?
                .as_array()
                .ok_or("case.texts is not an array")?;
            let mut case_texts = Vec::with_capacity(texts_arr.len());
            for item in texts_arr {
                case_texts.push(
                    item.as_str()
                        .ok_or("case.texts entry is not a string")?
                        .to_owned(),
                );
            }
            let declared_receipt = parse_receipt(req(v, "declared")?)?;
            clock.verify(&declared_receipt)?;
            let fields_arr = req(v, "fields")?
                .as_array()
                .ok_or("case.fields is not an array")?;
            let mut case_fields = Vec::with_capacity(fields_arr.len());
            for item in fields_arr {
                let fname = parse_name(req(item, "name")?)?;
                record_declared_field(
                    &mut declared_fields,
                    listing.clone(),
                    stated_by.clone(),
                    fname.clone(),
                    declared_receipt.cut_ns,
                );
                case_fields.push(fname);
            }
            let outcome = req(v, "outcome")?;
            let label = req_str(outcome, "label")?.to_owned();
            let payout = req_str(outcome, "payout")?.to_owned();
            let unit = req(outcome, "unit")?;
            let numerator = req(unit, "numerator")?;
            let unit_asset = match req_str(numerator, "dimension")? {
                "asset" => Some(parse_name(req(numerator, "asset")?)?),
                "nanoseconds" | "ratio" | "probability" | "count" => None,
                other => return Err(format!("unknown unit dimension `{other}`")),
            };
            let unit_scale = req_str(unit, "scale")?.to_owned();
            let basis = match req(outcome, "basis")? {
                Value::Null => None,
                Value::String(s) => Some(s.clone()),
                Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_) => {
                    return Err("outcome.basis must be string or null".into());
                }
            };
            let preliminary = req(outcome, "preliminary")?
                .as_bool()
                .ok_or("outcome.preliminary is not a bool")?;
            let (stated_underlying_text, stated_underlying_exact) =
                match req(outcome, "stated_underlying")? {
                    Value::Null => (None, None),
                    obj @ Value::Object(_) => {
                        let t = req_str(obj, "text")?.to_owned();
                        let ex = match req(obj, "exact")? {
                            Value::Null => None,
                            Value::String(s) => Some(s.clone()),
                            Value::Bool(_)
                            | Value::Number(_)
                            | Value::Array(_)
                            | Value::Object(_) => {
                                return Err("stated_underlying.exact must be string or null".into());
                            }
                        };
                        (Some(t), ex)
                    }
                    Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_) => {
                        return Err("outcome.stated_underlying must be object or null".into());
                    }
                };
            let supersedes = match req(v, "supersedes")? {
                Value::Null => None,
                Value::String(s) => {
                    superseded_case_ids.insert(s.clone());
                    Some(s.clone())
                }
                Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_) => {
                    return Err("case.supersedes must be string or null".into());
                }
            };
            raw_cases.push(CaseRecord {
                id,
                determination,
                listing,
                stated_by,
                declared: declared_receipt,
                texts: case_texts,
                declared_fields: case_fields,
                label,
                payout,
                unit_asset,
                unit_scale,
                basis,
                preliminary,
                stated_underlying_text,
                stated_underlying_exact,
                supersedes,
                usable_from,
                families,
            });
            Ok(())
        })?;
        let cases: Vec<CaseRecord> = raw_cases
            .into_iter()
            .filter(|c| !superseded_case_ids.contains(&c.id))
            .collect();
        for c in &cases {
            for tid in &c.texts {
                if let Some(t) = texts.get(tid) {
                    if t.stated_by != c.stated_by {
                        return Err(format!(
                            "case `{}` references cross-source text `{tid}`",
                            c.id
                        ));
                    }
                    for p in &t.pages {
                        used_layers.insert(p.layer.clone());
                    }
                }
            }
        }

        // 9. Load causal same-reader declaration amendments (`revisions.jsonl`).
        let mut revisions = Vec::<RevisionRecord>::new();
        read_jsonl(
            &dir.join(&manifest.files["revisions"].path),
            "revision",
            |v| {
                let usable_from = parse_receipt(req(v, "usable_from")?)?;
                clock.verify(&usable_from)?;
                if usable_from.cut_ns >= cut_ns {
                    return Ok(());
                }
                let families = parse_families(req(v, "families")?)?;
                if !filter.admits(&families) {
                    return Ok(());
                }
                let id = req_str(v, "id")?.to_owned();
                let subject = parse_name(req(v, "subject")?)?;
                let stated_by = parse_stated_by(req(v, "stated_by")?)?;
                let before = parse_receipt(req(v, "before")?)?;
                let after = parse_receipt(req(v, "after")?)?;
                clock.verify(&before)?;
                clock.verify(&after)?;
                if before.cut_ns > after.cut_ns
                    || (before.tape == after.tape && before.seq >= after.seq)
                {
                    return Err(format!("inverted revision `{id}` before/after receipts"));
                }
                let text_arr = req(v, "texts")?
                    .as_array()
                    .ok_or("revision.texts is not an array")?;
                let mut text_changes = Vec::with_capacity(text_arr.len());
                for item in text_arr {
                    let parameter = parse_name(req(item, "parameter")?)?;
                    let opt_str = |key: &str| -> Result<Option<String>, String> {
                        match req(item, key)? {
                            Value::Null => Ok(None),
                            Value::String(s) => Ok(Some(s.clone())),
                            Value::Bool(_)
                            | Value::Number(_)
                            | Value::Array(_)
                            | Value::Object(_) => Err(format!(
                                "revision text change `{key}` must be string or null"
                            )),
                        }
                    };
                    text_changes.push(TextChangeRecord {
                        parameter,
                        before: opt_str("before")?,
                        after: opt_str("after")?,
                    });
                }
                let field_arr = req(v, "fields")?
                    .as_array()
                    .ok_or("revision.fields is not an array")?;
                let mut changed_field_names = Vec::with_capacity(field_arr.len());
                for item in field_arr {
                    let fname = parse_name(req(item, "name")?)?;
                    record_declared_field(
                        &mut declared_fields,
                        subject.clone(),
                        stated_by.clone(),
                        fname.clone(),
                        after.cut_ns,
                    );
                    changed_field_names.push(fname);
                }
                revisions.push(RevisionRecord {
                    id,
                    subject,
                    stated_by,
                    before,
                    after,
                    text_changes,
                    changed_field_names,
                    usable_from,
                    families,
                });
                Ok(())
            },
        )?;

        // 10. Derive causal non-vacuous amendment `GraphChoice`s from same-source revisions
        //     whose before/after text editions resolve cleanly in `texts` + `all_bodies`.
        //     Only fields already declared by `(subject, stated_by)` on or before `rev.after.cut_ns`
        //     enter the candidate partition (zero intra-shard future-field leakage).
        let mut amendment_choices = Vec::new();
        for rev in &revisions {
            if !window.holds_target(rev.usable_from.cut_ns) {
                continue;
            }
            let subject_fields: Vec<Name> = match declared_fields
                .get(&(rev.subject.clone(), rev.stated_by.clone()))
            {
                Some(map) => map
                    .iter()
                    .filter(|(_, &first_cut_ns)| first_cut_ns <= rev.after.cut_ns)
                    .map(|(name, _)| name.clone())
                    .collect(),
                None => Vec::new(),
            };
            for (tc_idx, tc) in rev.text_changes.iter().enumerate() {
                let (Some(before_id), Some(after_id)) = (&tc.before, &tc.after) else {
                    continue;
                };
                let (Some(before_rec), Some(after_rec)) =
                    (texts.get(before_id), texts.get(after_id))
                else {
                    continue;
                };
                if before_rec.stated_by != rev.stated_by || after_rec.stated_by != rev.stated_by {
                    return Err(format!(
                        "revision `{}` references cross-source text edition",
                        rev.id
                    ));
                }
                for b_page in &before_rec.pages {
                    let Some(a_page) = after_rec
                        .pages
                        .iter()
                        .find(|p| p.number == b_page.number && p.cell == b_page.cell)
                    else {
                        continue;
                    };
                    if b_page.layer == a_page.layer {
                        continue;
                    }
                    let (Some(b_body), Some(a_body)) =
                        (all_bodies.get(&b_page.layer), all_bodies.get(&a_page.layer))
                    else {
                        continue;
                    };
                    let ev = AmendmentEvidence {
                        id: format!("{}:{tc_idx}:p{}", rev.id, b_page.number),
                        stated_by: rev.stated_by.clone(),
                        before_layer: b_page.layer.clone(),
                        before_text: b_body.text.clone(),
                        after_layer: a_page.layer.clone(),
                        after_text: a_body.text.clone(),
                        declared_fields: subject_fields.clone(),
                        changed_fields: rev.changed_field_names.clone(),
                    };
                    if let Some(choice) = extract_amendment_choice(&ev)? {
                        used_layers.insert(b_page.layer.clone());
                        used_layers.insert(a_page.layer.clone());
                        amendment_choices.push(choice);
                    }
                }
            }
        }

        for sites in slot_sites.values_mut() {
            sites.sort_by(|a, b| {
                (a.bytes.start, a.bytes.end, &a.template, a.slot, a.usable_cut_ns).cmp(&(
                    b.bytes.start,
                    b.bytes.end,
                    &b.template,
                    b.slot,
                    b.usable_cut_ns,
                ))
            });
            // One site per place: the earliest observation that placed it.
            sites.dedup_by(|later, earlier| {
                later.bytes == earlier.bytes
                    && later.template == earlier.template
                    && later.slot == earlier.slot
            });
        }

        // 11. Determinations as lessons over the version spaces of each construction.
        let taught = lessons(
            &cases,
            &texts,
            &all_bodies,
            &slot_sites,
            &Governing {
                documents: &documents,
                index: &governing,
            },
            window,
        )?;
        for layer in &taught.layers {
            used_layers.insert(layer.clone());
        }

        let bodies = all_bodies
            .into_iter()
            .filter(|(k, _)| used_layers.contains(k))
            .collect();

        Ok(Self {
            manifest,
            cut_ns,
            window,
            bodies,
            texts,
            slot_sites,
            documents,
            governing,
            slot_choices,
            role_contrasts,
            cases,
            revisions,
            amendment_choices,
            determination_choices: taught.choices,
            determination_census: taught.census,
            determination_programs: taught.constructions,
            total_choices_seen,
            deduplicated_choices,
            filtered_out_by_family,
            choices_without_occurrences,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::io::Write;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn sha(bytes: &[u8]) -> String {
        let d: [u8; 32] = Sha256::digest(bytes).into();
        hex(&d)
    }

    fn temp_dir(label: &str) -> std::path::PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "semarb-shard4-{label}-{}-{nanos}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).expect("create temp shard dir");
        dir
    }

    fn write_file_receipt(dir: &Path, name: &str, lines: &[Value]) -> Value {
        let path = dir.join(name);
        let mut f = File::create(&path).expect("create jsonl");
        let mut raw = Vec::new();
        for v in lines {
            let mut s = serde_json::to_vec(v).expect("serialize");
            s.push(b'\n');
            f.write_all(&s).expect("write");
            raw.extend_from_slice(&s);
        }
        json!({
            "path": name,
            "lines": lines.len(),
            "bytes": raw.len(),
            "sha256": sha(&raw),
        })
    }

    fn build_fixture_shard(dir: &Path) {
        let schema_doc = b"# System One corpus shard, schema 4\n";
        std::fs::write(dir.join("SCHEMA.md"), schema_doc).expect("write SCHEMA.md");

        let body1 = "If BTC is at or above $90000 on Dec 15, 2026, then Yes.";
        let body2 = "If BTC is at or above $95000 on Dec 22, 2026, then Yes.";
        let h1 = sha(body1.as_bytes());
        let h2 = sha(body2.as_bytes());

        let bodies = vec![
            json!({"record": "body", "sha256": h1, "bytes": body1.len(), "text": body1}),
            json!({"record": "body", "sha256": h2, "bytes": body2.len(), "text": body2}),
        ];

        // Multi-tape receipts: tape-1 covers cut_ns 1000..=2000; tape-2 covers 2500..=5000.
        let rec = |tape: &str, seq: u64, wall_ns: u64, cut_ns: u64| {
            json!({"tape": tape, "seq": seq, "wall_ns": wall_ns, "cut_ns": cut_ns})
        };
        let stated_k = json!({
            "origin": "kalshi",
            "grammar": "rest/markets"
        });
        let source_a = json!({"registry": "issuer", "code": "rulebook-a"});
        let fam_a = json!({"sources": [source_a], "parents": [], "construction": "tmpl-1"});
        let listing_k = json!({"registry": "kalshi", "code": "KXBTC-1"});

        let texts = vec![
            json!({
                "record": "text",
                "id": "t1",
                "version": {"source": {"registry": "field", "code": "rules"}, "sha256": h1},
                "extraction": "inline-utf8",
                "pages": [{"number": 1, "layer": h1, "bytes": body1.len()}],
                "subject": {"agreement": listing_k, "parameter": {"registry": "field", "code": "rules"}},
                "constituting_source": source_a,
                "parents": [],
                "stated_by": stated_k,
                "received": rec("tape-1", 10, 1000, 1000),
                "usable_from": rec("tape-1", 10, 1000, 1000),
            }),
            json!({
                "record": "text",
                "id": "t2",
                "version": {"source": {"registry": "field", "code": "rules"}, "sha256": h2},
                "extraction": "inline-utf8",
                "pages": [{"number": 1, "layer": h2, "bytes": body2.len()}],
                "subject": {"agreement": listing_k, "parameter": {"registry": "field", "code": "rules"}},
                "constituting_source": source_a,
                "parents": [],
                "stated_by": stated_k,
                "received": rec("tape-1", 20, 1980, 2000),
                "usable_from": rec("tape-1", 20, 1980, 2000),
            }),
        ];

        let o1_num_start = body1.bytes().position(|b| b == b'9').expect("9");
        let o1_num_end = o1_num_start + 5;
        let o2_num_start = body2.bytes().position(|b| b == b'9').expect("9");
        let o2_num_end = o2_num_start + 5;
        let o1_date_start = o1_num_end + 4;
        let o1_date_end = o1_date_start + "Dec 15, 2026".len();
        let o2_date_start = o2_num_end + 4;
        let o2_date_end = o2_date_start + "Dec 22, 2026".len();

        let occ = |id: &str, layer: &str, s: usize, e: usize, q: &str, r: Value| {
            json!({
                "record": "occurrence",
                "id": id,
                "text": "t1",
                "version": {"source": {"registry": "field", "code": "rules"}, "sha256": layer},
                "extraction": "inline-utf8",
                "page": 1,
                "layer": layer,
                "start": s,
                "end": e,
                "quote": q,
                "usable_from": r,
            })
        };

        // Note seq 20 has raw wall_ns=1980 < cut_ns=2000 (simulating capture thread stamp skew).
        let occurrences = vec![
            occ("occ-1-num", &h1, o1_num_start, o1_num_end, "90000", rec("tape-1", 10, 1000, 1000)),
            occ("occ-2-num", &h2, o2_num_start, o2_num_end, "95000", rec("tape-1", 20, 1980, 2000)),
            occ("occ-1-date", &h1, o1_date_start, o1_date_end, "Dec 15, 2026", rec("tape-1", 10, 1000, 1000)),
            occ("occ-2-date", &h2, o2_date_start, o2_date_end, "Dec 22, 2026", rec("tape-1", 20, 1980, 2000)),
            occ("occ-1-num-dup", &h1, o1_num_start, o1_num_end, "90000", rec("tape-2", 5, 2500, 2500)),
        ];

        let fills = |id: &str, occ_id: &str, slot: u32, obs: &str, r: Value| {
            json!({
                "record": "proposition",
                "id": id,
                "claim": "fills_slot",
                "occurrence": occ_id,
                "template": "tmpl-1",
                "slot": slot,
                "stated_by": stated_k,
                "status": "affirmed",
                "evidence": [{"channel": "typed_skeleton", "template": "tmpl-1"}],
                "usable_from": r,
                "observation": obs,
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            })
        };

        let propositions = vec![
            fills("p1", "occ-1-num", 0, "obs-1", rec("tape-1", 20, 1980, 2000)),
            fills("p2", "occ-2-num", 0, "obs-2", rec("tape-1", 20, 1980, 2000)),
            fills("p3", "occ-1-num-dup", 0, "obs-1", rec("tape-2", 5, 2500, 2500)),
            fills("p4", "occ-1-date", 1, "obs-1-d", rec("tape-1", 20, 1980, 2000)),
            fills("p5", "occ-2-date", 1, "obs-2-d", rec("tape-1", 20, 1980, 2000)),
            // Structured field evidence establishing an unchanged declared field (`cap_strike`) on listing_k.
            json!({
                "record": "proposition",
                "id": "p-cap",
                "claim": "rendered_value_equals",
                "occurrence": "occ-1-num",
                "field": {"registry": "term", "code": "cap_strike"},
                "value": {"kind": "number", "exact": "100000"},
                "rendering": {"form": "number", "written": "100000", "relation": "equals"},
                "stated_by": stated_k,
                "status": "affirmed",
                "evidence": [{"channel": "structured_field", "subject": listing_k, "field": {"registry": "term", "code": "cap_strike"}, "value": "100000", "received": rec("tape-1", 10, 1000, 1000)}],
                "usable_from": rec("tape-1", 10, 1000, 1000),
                "observation": "obs-cap",
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
        ];

        let cands_v1 = json!([
            {"id": "c-floor", "states": {"registry": "term", "code": "floor_strike"}, "support": null},
            {"id": "c-cap", "states": {"registry": "term", "code": "cap_strike"}, "support": null},
            {"id": "c-none", "states": null, "support": null}
        ]);

        // Choice v1 on tape-1 (cut_ns=2000); v2 on tape-2 (cut_ns=4000).
        let choices = vec![
            json!({
                "record": "choice",
                "id": "choice-slot-0",
                "version": 1,
                "question": "which declared field does slot 0 write?",
                "template": "tmpl-1",
                "slot": 0,
                "form": "number",
                "partition": "declared comparable fields plus none",
                "criterion": "consistent relation or one-to-one",
                "candidates": cands_v1,
                "compatible": ["c-floor", "c-none"],
                "observations": 2,
                "precision_changes": [],
                "precision_change_count": 0,
                "usable_from": rec("tape-1", 20, 1980, 2000),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
            json!({
                "record": "choice",
                "id": "choice-slot-0",
                "version": 2,
                "question": "which declared field does slot 0 write?",
                "template": "tmpl-1",
                "slot": 0,
                "form": "number",
                "partition": "declared comparable fields plus none",
                "criterion": "consistent relation or one-to-one",
                "candidates": cands_v1,
                "compatible": ["c-floor"],
                "observations": 3,
                "precision_changes": [],
                "precision_change_count": 0,
                "usable_from": rec("tape-2", 15, 4000, 4000),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
        ];

        // Cross-tape case: declared on tape-1, preliminary on tape-2 (cut_ns=2500), final on tape-2 (cut_ns=4500).
        let cases = vec![
            json!({
                "record": "case",
                "id": "case-prelim",
                "determination": "det-prelim",
                "listing": listing_k,
                "stated_by": stated_k,
                "constituting_source": source_a,
                "parents": [],
                "declared": rec("tape-1", 10, 1000, 1000),
                "texts": ["t1"],
                "fields": [
                    {"name": {"registry": "term", "code": "floor_strike"}, "value": {"kind": "number", "exact": "90000"}},
                    {"name": {"registry": "term", "code": "cap_strike"}, "value": {"kind": "number", "exact": "100000"}}
                ],
                "outcome": {
                    "label": "yes",
                    "payout": "1",
                    "unit": {"numerator": {"dimension": "asset", "asset": {"registry": "currency", "code": "USD"}}, "denominator": {"dimension": "count"}, "scale": "1"},
                    "basis": "nominal",
                    "preliminary": true,
                    "stated_underlying": {"text": "91000", "exact": "91000"},
                    "received": rec("tape-2", 5, 2500, 2500),
                    "frame": {"origin": "kalshi", "channel": "rest/markets"}
                },
                "supersedes": null,
                "usable_from": rec("tape-2", 5, 2500, 2500),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
            json!({
                "record": "case",
                "id": "case-final",
                "determination": "det-final",
                "listing": listing_k,
                "stated_by": stated_k,
                "constituting_source": source_a,
                "parents": [],
                "declared": rec("tape-1", 10, 1000, 1000),
                "texts": ["t1"],
                "fields": [
                    {"name": {"registry": "term", "code": "floor_strike"}, "value": {"kind": "number", "exact": "90000"}},
                    {"name": {"registry": "term", "code": "cap_strike"}, "value": {"kind": "number", "exact": "100000"}}
                ],
                "outcome": {
                    "label": "yes",
                    "payout": "1",
                    "unit": {"numerator": {"dimension": "asset", "asset": {"registry": "currency", "code": "USD"}}, "denominator": {"dimension": "count"}, "scale": "1"},
                    "basis": "nominal",
                    "preliminary": false,
                    "stated_underlying": {"text": "91000", "exact": "91000"},
                    "received": rec("tape-2", 20, 4500, 4500),
                    "frame": {"origin": "kalshi", "channel": "rest/markets"}
                },
                "supersedes": "case-prelim",
                "usable_from": rec("tape-2", 20, 4500, 4500),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
        ];

        // Same-reader revision amending t1 -> t2 while only `floor_strike` changed (`cap_strike` unchanged).
        let revisions = vec![json!({
            "record": "revision",
            "id": "rev-1",
            "subject": listing_k,
            "stated_by": stated_k,
            "before": rec("tape-1", 10, 1000, 1000),
            "after": rec("tape-1", 20, 1980, 2000),
            "texts": [{"parameter": {"registry": "field", "code": "rules"}, "before": "t1", "after": "t2"}],
            "fields": [{"name": {"registry": "term", "code": "floor_strike"}, "before": {"kind": "number", "exact": "90000"}, "after": {"kind": "number", "exact": "95000"}}],
            "usable_from": rec("tape-1", 20, 1980, 2000),
            "generator": {"name": "corpus", "binary_sha256": "00"},
            "families": fam_a,
        })];

        let manifest = json!({
            "schema": 4,
            "tapes": [
                {
                    "tape": "tape-1",
                    "from": rec("tape-1", 10, 1000, 1000),
                    "through": rec("tape-1", 20, 1980, 2000)
                },
                {
                    "tape": "tape-2",
                    "from": rec("tape-2", 5, 2500, 2500),
                    "through": rec("tape-2", 25, 5000, 5000)
                }
            ],
            "schema_doc": {"path": "SCHEMA.md", "sha256": sha(schema_doc)},
            "files": {
                "bodies": write_file_receipt(dir, "bodies.jsonl", &bodies),
                "texts": write_file_receipt(dir, "texts.jsonl", &texts),
                "documents": write_file_receipt(dir, "documents.jsonl", &[]),
                "occurrences": write_file_receipt(dir, "occurrences.jsonl", &occurrences),
                "propositions": write_file_receipt(dir, "propositions.jsonl", &propositions),
                "templates": write_file_receipt(dir, "templates.jsonl", &[]),
                "choices": write_file_receipt(dir, "choices.jsonl", &choices),
                "cases": write_file_receipt(dir, "cases.jsonl", &cases),
                "revisions": write_file_receipt(dir, "revisions.jsonl", &revisions),
            },
        });
        std::fs::write(
            dir.join("manifest.json"),
            serde_json::to_vec_pretty(&manifest).expect("manifest"),
        )
        .expect("write manifest");
    }

    #[test]
    fn multi_tape_cut_ns_revisions_and_adversarial_clock_controls() {
        let dir = temp_dir("causal");
        build_fixture_shard(&dir);

        // At cut_ns 3000: tape-1 whole + tape-2 seq 5 (preliminary case) visible;
        // v2 (cut_ns=4000) and final case (cut_ns=4500) are strictly excluded.
        let shard3000 = CausalShard::load(&dir, Window::before(3000), &FamilyPartition::default()).unwrap();
        assert!(shard3000.manifest.covers_cut(1500));
        assert!(!shard3000.manifest.covers_cut(2200)); // gap between tapes is NOT covered
        assert_eq!(shard3000.slot_choices.len(), 1);
        assert_eq!(shard3000.slot_choices[0].version, 1);
        assert_eq!(shard3000.slot_choices[0].compatible, vec![true, false, true]);
        assert_eq!(shard3000.slot_choices[0].occurrences.len(), 2);
        assert_eq!(shard3000.role_contrasts.len(), 2);
        assert_eq!(shard3000.cases.len(), 1);
        assert!(shard3000.cases[0].preliminary);
        assert_eq!(shard3000.revisions.len(), 1);
        // Same-reader revision automatically produces a non-vacuous causal GraphChoice!
        assert_eq!(shard3000.amendment_choices.len(), 1);
        assert_eq!(shard3000.amendment_choices[0].alternatives.len(), 3);
        assert_eq!(shard3000.amendment_choices[0].compatible, vec![false, true, true]);

        // At full exclusive cut (5001): v2 supersedes v1 and final case supersedes preliminary.
        let full_cut = shard3000.manifest.full_exclusive_cut().unwrap();
        assert_eq!(full_cut, 5001);
        let shard_full =
            CausalShard::load(&dir, Window::before(full_cut), &FamilyPartition::default()).unwrap();
        assert_eq!(shard_full.slot_choices[0].version, 2);
        assert_eq!(shard_full.slot_choices[0].compatible, vec![true, false, false]);
        assert_eq!(shard_full.cases.len(), 1);
        assert_eq!(shard_full.cases[0].id, "case-final");
        assert!(!shard_full.cases[0].preliminary);

        // Family exclusion blocks the held-out source family across choices, contrasts, and amendments.
        let mut holdout = FamilyPartition::default();
        holdout.exclude_sources.insert(Name {
            registry: "issuer".into(),
            code: "rulebook-a".into(),
        });
        let held = CausalShard::load(&dir, Window::before(full_cut), &holdout).unwrap();
        assert!(held.slot_choices.is_empty());
        assert!(held.role_contrasts.is_empty());
        assert!(held.amendment_choices.is_empty());
        assert_eq!(held.filtered_out_by_family, 1);

        // Adversarial control 1: non-monotonic cut_ns on one tape fails closed.
        let mut audit = TapeClockAudit::new(&shard3000.manifest.tapes);
        audit
            .verify(&Receipt {
                tape: "tape-1".into(),
                seq: 12,
                wall_ns: 1500,
                cut_ns: 1600,
            })
            .unwrap();
        assert!(audit
            .verify(&Receipt {
                tape: "tape-1".into(),
                seq: 15,
                wall_ns: 1400,
                cut_ns: 1500,
            })
            .is_err());

        // Adversarial control 2: cut_ns == 0 or cut_ns < wall_ns fails closed.
        assert!(parse_receipt(&json!({"tape": "tape-1", "seq": 10, "wall_ns": 0, "cut_ns": 0})).is_err());
        assert!(parse_receipt(&json!({"tape": "tape-1", "seq": 10, "wall_ns": 2000, "cut_ns": 1999})).is_err());

        // Adversarial control 3: mutating one byte of bodies.jsonl fails closed.
        let mut tampered = std::fs::read(dir.join("bodies.jsonl")).unwrap();
        tampered[0] ^= 0x01;
        std::fs::write(dir.join("bodies.jsonl"), tampered).unwrap();
        assert!(CausalShard::load(&dir, Window::before(full_cut), &FamilyPartition::default()).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
