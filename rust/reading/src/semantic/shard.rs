//! Verified, causal, family-partitioned reader for System One Schema-2 corpus shards.
//!
//! Every shard is held mechanically to its `manifest.json` before any record is consumed:
//! schema version, `SCHEMA.md` digest, and every JSONL file's exact SHA-256, line count,
//! and byte count (streamed, never loaded whole into RAM for hashing).
//!
//! At an exclusive cut `cut_seq`, only records with `usable_from.seq < cut_seq` enter the
//! view. For every shared choice `id`, only the latest version before `cut_seq` is kept,
//! ensuring each choice is scored once. Repeated subject references to identical
//! `(body, value)` observations are deduplicated by `observation` key so volume does not
//! distort gradient weight. Unannotated spans are never converted into negative labels.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::ops::Range;
use std::path::Path;

use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::safetensors::hex;

/// Supported corpus shard schema version (Schema 3: includes `cases.jsonl` and `revisions.jsonl`).
// classified(wire_fact): Schema 3 corpus format in rust/reading/training/corpus/SCHEMA.md
pub const SCHEMA_VERSION: u64 = 3;

/// Core required JSONL channels of a Schema-3 shard. Any additional channel recorded in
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

/// Tape receipt coordinate. Known at `seq`, usable at exclusive cuts `> seq`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Receipt {
    pub tape: String,
    pub seq: u64,
    pub wall_ns: u64,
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

/// Verified manifest of a Schema-2 shard.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedManifest {
    pub schema: u64,
    pub tape: String,
    pub through: Receipt,
    pub schema_doc_sha256: String,
    pub files: BTreeMap<String, FileReceipt>,
}

/// Exact UTF-8 bytes of one content-addressed text layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyRecord {
    pub sha256: String,
    pub bytes: u64,
    pub text: String,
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
    pub usable_seq: u64,
}

/// One deduplicated, non-vacuous slot-to-field canonical partition choice ready for training
/// or prospective evaluation at an exclusive cut.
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
    pub usable_seq: u64,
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

/// An issuer's worked example: the declaration in force and its public determination.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseRecord {
    pub id: String,
    pub listing: Name,
    pub texts: Vec<String>,
    pub label: String,
    pub payout: String,
    pub basis: Option<String>,
    pub preliminary: bool,
    pub stated_underlying_text: Option<String>,
    pub stated_underlying_exact: Option<String>,
    pub supersedes: Option<String>,
    pub usable_from: Receipt,
    pub families: Families,
}

/// One text parameter added, amended, or withdrawn in a declaration revision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextChangeRecord {
    pub parameter: Name,
    pub before: Option<String>,
    pub after: Option<String>,
}

/// A declaration amendment recording changed texts and fields between two versions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevisionRecord {
    pub id: String,
    pub subject: Name,
    pub before: Receipt,
    pub after: Receipt,
    pub text_changes: Vec<TextChangeRecord>,
    pub changed_field_names: Vec<Name>,
    pub usable_from: Receipt,
    pub families: Families,
}

/// Causal, verified, family-filtered view of a Schema-3 shard at exclusive cut `cut_seq`.
#[derive(Clone, Debug)]
pub struct CausalShard {
    pub manifest: VerifiedManifest,
    pub cut_seq: u64,
    pub bodies: BTreeMap<String, BodyRecord>,
    pub slot_choices: Vec<SlotChoiceExample>,
    pub role_contrasts: Vec<RoleContrastExample>,
    /// Latest non-superseded public determination cases usable before `cut_seq`.
    pub cases: Vec<CaseRecord>,
    /// Declaration amendments usable before `cut_seq`.
    pub revisions: Vec<RevisionRecord>,
    pub total_choices_seen: usize,
    pub deduplicated_choices: usize,
    pub filtered_out_by_family: usize,
    pub choices_without_occurrences: usize,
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

fn parse_receipt(v: &Value) -> Result<Receipt, String> {
    let tape = req_str(v, "tape")?;
    if tape.is_empty() {
        return Err("empty tape identity in Receipt".into());
    }
    Ok(Receipt {
        tape: tape.to_owned(),
        seq: req_u64(v, "seq")?,
        wall_ns: req_u64(v, "wall_ns")?,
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
    /// Verify `manifest.json`, `SCHEMA.md`, and all six `.jsonl` files by streaming SHA-256,
    /// line count, and byte count. Any corruption or drift fails closed.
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
        let tape = req_str(&manifest, "tape")?.to_owned();
        if tape.is_empty() {
            return Err("empty tape identity in manifest".into());
        }
        let through = parse_receipt(req(&manifest, "through")?)?;
        if through.tape != tape {
            return Err("manifest through.tape does not match manifest tape".into());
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
            tape,
            through,
            schema_doc_sha256: schema_doc_actual,
            files,
        })
    }
}

impl CausalShard {
    /// Verify the shard on disk and load a strictly causal (`usable_from.seq < cut_seq`),
    /// family-filtered, observation-deduplicated training/evaluation view.
    ///
    /// Pass `max_observations_per_choice` to bound memory/compute deterministically in
    /// canonical order (selecting the earliest causal distinct observations for each slot).
    pub fn load(
        dir: &Path,
        cut_seq: u64,
        filter: &FamilyPartition,
        max_observations_per_choice: Option<usize>,
    ) -> Result<Self, String> {
        let manifest = VerifiedManifest::open_and_verify(dir)?;
        Self::load_with_manifest(dir, manifest, cut_seq, filter, max_observations_per_choice)
    }

    /// Load using a pre-verified manifest (for loading multiple cuts/splits from one verified shard).
    pub fn load_with_manifest(
        dir: &Path,
        manifest: VerifiedManifest,
        cut_seq: u64,
        filter: &FamilyPartition,
        max_observations_per_choice: Option<usize>,
    ) -> Result<Self, String> {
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

        // 2. Load occurrences usable before `cut_seq` and verify every byte range against its body.
        let mut occurrences = BTreeMap::<String, OccurrenceRecord>::new();
        read_jsonl(
            &dir.join(&manifest.files["occurrences"].path),
            "occurrence",
            |v| {
                let usable_from = parse_receipt(req(v, "usable_from")?)?;
                if usable_from.tape != manifest.tape {
                    return Err("occurrence receipt belongs to a different tape".into());
                }
                if usable_from.seq >= cut_seq {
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

        // 3. Load latest causal version of every shared Choice before `cut_seq`.
        let mut latest_choices = BTreeMap::<String, ChoiceRecord>::new();
        let mut total_choices_seen: usize = 0;
        read_jsonl(&dir.join(&manifest.files["choices"].path), "choice", |v| {
            let usable_from = parse_receipt(req(v, "usable_from")?)?;
            if usable_from.tape != manifest.tape {
                return Err("choice receipt belongs to a different tape".into());
            }
            if usable_from.seq >= cut_seq {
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

        // 4. Collect deduplicated `fills_slot` observations usable before `cut_seq`.
        // Key: (template, slot) -> BTreeMap<observation_key, ContextualOccurrence>
        type SlotObsMap = BTreeMap<(String, u32), BTreeMap<String, ContextualOccurrence>>;
        let mut slot_obs: SlotObsMap = BTreeMap::new();
        let mut template_families: BTreeMap<String, Families> = BTreeMap::new();
        read_jsonl(
            &dir.join(&manifest.files["propositions"].path),
            "proposition",
            |v| {
                let usable_from = parse_receipt(req(v, "usable_from")?)?;
                if usable_from.tape != manifest.tape {
                    return Err("proposition receipt belongs to a different tape".into());
                }
                if usable_from.seq >= cut_seq {
                    return Ok(());
                }
                let claim = req_str(v, "claim")?;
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
                if occ.usable_from.seq > usable_from.seq {
                    return Err(format!(
                        "fills_slot usable_from {} precedes occurrence usable_from {}",
                        usable_from.seq, occ.usable_from.seq
                    ));
                }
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
                    usable_seq: usable_from.seq,
                };
                let by_obs = slot_obs.entry((template, slot)).or_default();
                match by_obs.get(&observation) {
                    Some(prev) if prev.usable_seq <= candidate.usable_seq => {}
                    Some(_) | None => {
                        by_obs.insert(observation, candidate);
                    }
                }
                Ok(())
            },
        )?;

        // 5. Assemble family-filtered SlotChoiceExamples and track retained bodies.
        let mut used_layers = BTreeSet::<String>::new();
        let mut slot_choices = Vec::new();
        let mut filtered_out_by_family: usize = 0;
        let mut choices_without_occurrences: usize = 0;

        for (_, choice) in latest_choices {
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
                a.usable_seq
                    .cmp(&b.usable_seq)
                    .then_with(|| a.observation.cmp(&b.observation))
            });
            if let Some(cap) = max_observations_per_choice {
                occs.truncate(cap);
            }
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
                usable_seq: choice.usable_from.seq,
            });
        }

        // 6. Build established within-template structural role contrast pairs:
        //    anchor and same_role fill the same (template, slot) across two distinct observations;
        //    different_roles come from strictly different slots of the SAME template.
        let mut by_template = BTreeMap::<String, BTreeMap<u32, Vec<ContextualOccurrence>>>::new();
        for ((template, slot), map) in &slot_obs {
            let mut list: Vec<ContextualOccurrence> = map.values().cloned().collect();
            list.sort_by(|a, b| {
                a.usable_seq
                    .cmp(&b.usable_seq)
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

        // 7. Load causal determination cases (`cases.jsonl`), keeping only non-superseded
        //    latest editions usable before `cut_seq` and matching `filter`.
        let mut raw_cases = Vec::<CaseRecord>::new();
        let mut superseded_case_ids = BTreeSet::<String>::new();
        read_jsonl(&dir.join(&manifest.files["cases"].path), "case", |v| {
            let usable_from = parse_receipt(req(v, "usable_from")?)?;
            if usable_from.tape != manifest.tape {
                return Err("case receipt belongs to a different tape".into());
            }
            if usable_from.seq >= cut_seq {
                return Ok(());
            }
            let families = parse_families(req(v, "families")?)?;
            if !filter.admits(&families) {
                return Ok(());
            }
            let id = req_str(v, "id")?.to_owned();
            let listing = parse_name(req(v, "listing")?)?;
            let texts_arr = req(v, "texts")?
                .as_array()
                .ok_or("case.texts is not an array")?;
            let mut texts = Vec::with_capacity(texts_arr.len());
            for item in texts_arr {
                texts.push(
                    item.as_str()
                        .ok_or("case.texts entry is not a string")?
                        .to_owned(),
                );
            }
            let outcome = req(v, "outcome")?;
            let label = req_str(outcome, "label")?.to_owned();
            let payout = req_str(outcome, "payout")?.to_owned();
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
                listing,
                texts,
                label,
                payout,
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

        // 8. Load causal declaration amendments (`revisions.jsonl`).
        let mut revisions = Vec::<RevisionRecord>::new();
        read_jsonl(
            &dir.join(&manifest.files["revisions"].path),
            "revision",
            |v| {
                let usable_from = parse_receipt(req(v, "usable_from")?)?;
                if usable_from.tape != manifest.tape {
                    return Err("revision receipt belongs to a different tape".into());
                }
                if usable_from.seq >= cut_seq {
                    return Ok(());
                }
                let families = parse_families(req(v, "families")?)?;
                if !filter.admits(&families) {
                    return Ok(());
                }
                let id = req_str(v, "id")?.to_owned();
                let subject = parse_name(req(v, "subject")?)?;
                let before = parse_receipt(req(v, "before")?)?;
                let after = parse_receipt(req(v, "after")?)?;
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
                    changed_field_names.push(parse_name(req(item, "name")?)?);
                }
                revisions.push(RevisionRecord {
                    id,
                    subject,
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

        let bodies = all_bodies
            .into_iter()
            .filter(|(k, _)| used_layers.contains(k))
            .collect();

        Ok(Self {
            manifest,
            cut_seq,
            bodies,
            slot_choices,
            role_contrasts,
            cases,
            revisions,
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
            "semarb-shard-{label}-{}-{nanos}",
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
        let schema_doc = b"# System One corpus shard, schema 3\n";
        std::fs::write(dir.join("SCHEMA.md"), schema_doc).expect("write SCHEMA.md");

        let body1 = "If BTC is at or above $90000 on Dec 15, 2026, then Yes.";
        let body2 = "If BTC is at or above $95000 on Dec 22, 2026, then Yes.";
        let h1 = sha(body1.as_bytes());
        let h2 = sha(body2.as_bytes());

        let bodies = vec![
            json!({"record": "body", "sha256": h1, "bytes": body1.len(), "text": body1}),
            json!({"record": "body", "sha256": h2, "bytes": body2.len(), "text": body2}),
        ];

        let rec = |seq: u64| json!({"tape": "tape-1", "seq": seq, "wall_ns": 1_797_100_000_000_000_000u64 + seq});
        let source_a = json!({"registry": "issuer", "code": "rulebook-a"});
        let fam_a = json!({"sources": [source_a], "parents": [], "construction": "tmpl-1"});

        let o1_num_start = body1.bytes().position(|b| b == b'9').expect("9");
        let o1_num_end = o1_num_start + 5;
        let o2_num_start = body2.bytes().position(|b| b == b'9').expect("9");
        let o2_num_end = o2_num_start + 5;
        let o1_date_start = o1_num_end + 4;
        let o1_date_end = o1_date_start + "Dec 15, 2026".len();
        let o2_date_start = o2_num_end + 4;
        let o2_date_end = o2_date_start + "Dec 22, 2026".len();

        let occ = |id: &str, layer: &str, s: usize, e: usize, q: &str, seq: u64| {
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
                "usable_from": rec(seq),
            })
        };

        let occurrences = vec![
            occ("occ-1-num", &h1, o1_num_start, o1_num_end, "90000", 10),
            occ("occ-2-num", &h2, o2_num_start, o2_num_end, "95000", 20),
            occ(
                "occ-1-date",
                &h1,
                o1_date_start,
                o1_date_end,
                "Dec 15, 2026",
                10,
            ),
            occ(
                "occ-2-date",
                &h2,
                o2_date_start,
                o2_date_end,
                "Dec 22, 2026",
                20,
            ),
            // Duplicate subject referencing the same observation key at a later seq
            occ("occ-1-num-dup", &h1, o1_num_start, o1_num_end, "90000", 25),
        ];

        let fills = |id: &str, occ_id: &str, slot: u32, obs: &str, seq: u64| {
            json!({
                "record": "proposition",
                "id": id,
                "claim": "fills_slot",
                "occurrence": occ_id,
                "template": "tmpl-1",
                "slot": slot,
                "status": "affirmed",
                "evidence": [{"channel": "typed_skeleton", "template": "tmpl-1"}],
                "usable_from": rec(seq),
                "observation": obs,
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            })
        };

        let propositions = vec![
            fills("p1", "occ-1-num", 0, "obs-1", 20),
            fills("p2", "occ-2-num", 0, "obs-2", 20),
            // Duplicate observation key should be deduplicated to one entry.
            fills("p3", "occ-1-num-dup", 0, "obs-1", 25),
            fills("p4", "occ-1-date", 1, "obs-1-d", 20),
            fills("p5", "occ-2-date", 1, "obs-2-d", 20),
        ];

        let cands_v1 = json!([
            {"id": "c-floor", "states": {"registry": "term", "code": "floor_strike"}, "support": null},
            {"id": "c-cap", "states": {"registry": "term", "code": "cap_strike"}, "support": null},
            {"id": "c-none", "states": null, "support": null}
        ]);

        // Choice v1 at seq 20 leaves floor + none compatible; v2 at seq 40 narrows further (future at cut 30).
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
                "usable_from": rec(20),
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
                "usable_from": rec(40),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
        ];

        let cases = vec![
            json!({
                "record": "case",
                "id": "case-prelim",
                "listing": {"registry": "kalshi", "code": "KXBTC-1"},
                "constituting_source": source_a,
                "parents": [],
                "declared": rec(10),
                "texts": ["t1"],
                "fields": [],
                "outcome": {
                    "label": "yes",
                    "payout": "1",
                    "unit": {"numerator": {"dimension": "asset", "asset": {"registry": "currency", "code": "USD"}}, "denominator": {"dimension": "count"}, "scale": "1"},
                    "basis": "nominal",
                    "preliminary": true,
                    "stated_underlying": {"text": "91000", "exact": "91000"},
                    "received": rec(25),
                    "frame": {"origin": "kalshi", "channel": "rest/markets"}
                },
                "supersedes": null,
                "usable_from": rec(25),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
            json!({
                "record": "case",
                "id": "case-final",
                "listing": {"registry": "kalshi", "code": "KXBTC-1"},
                "constituting_source": source_a,
                "parents": [],
                "declared": rec(10),
                "texts": ["t1"],
                "fields": [],
                "outcome": {
                    "label": "yes",
                    "payout": "1",
                    "unit": {"numerator": {"dimension": "asset", "asset": {"registry": "currency", "code": "USD"}}, "denominator": {"dimension": "count"}, "scale": "1"},
                    "basis": "nominal",
                    "preliminary": false,
                    "stated_underlying": {"text": "91000", "exact": "91000"},
                    "received": rec(45),
                    "frame": {"origin": "kalshi", "channel": "rest/markets"}
                },
                "supersedes": "case-prelim",
                "usable_from": rec(45),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam_a,
            }),
        ];
        let revisions = vec![json!({
            "record": "revision",
            "id": "rev-1",
            "subject": {"registry": "kalshi", "code": "KXBTC-1"},
            "before": rec(10),
            "after": rec(20),
            "texts": [{"parameter": {"registry": "field", "code": "rules"}, "before": "t1", "after": "t2"}],
            "fields": [{"name": {"registry": "term", "code": "floor_strike"}, "before": {"kind": "number", "exact": "90000"}, "after": {"kind": "number", "exact": "95000"}}],
            "usable_from": rec(20),
            "generator": {"name": "corpus", "binary_sha256": "00"},
            "families": fam_a,
        })];

        let manifest = json!({
            "schema": 3,
            "tape": "tape-1",
            "through": rec(50),
            "schema_doc": {"path": "SCHEMA.md", "sha256": sha(schema_doc)},
            "files": {
                "bodies": write_file_receipt(dir, "bodies.jsonl", &bodies),
                "texts": write_file_receipt(dir, "texts.jsonl", &[]),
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
    fn causal_cuts_deduplicate_versions_and_observations_and_enforce_families() {
        let dir = temp_dir("causal");
        build_fixture_shard(&dir);

        // At cut 30: only v1 (seq 20) is visible; v2 (seq 40) is strictly excluded.
        // Only preliminary case (seq 25) is visible before finalization at seq 45.
        let shard30 = CausalShard::load(&dir, 30, &FamilyPartition::default(), None).unwrap();
        assert_eq!(shard30.slot_choices.len(), 1);
        let c30 = &shard30.slot_choices[0];
        assert_eq!(c30.version, 1);
        assert_eq!(c30.compatible, vec![true, false, true]);
        assert_eq!(c30.occurrences.len(), 2);
        assert_eq!(shard30.role_contrasts.len(), 2);
        assert_eq!(shard30.cases.len(), 1);
        assert!(shard30.cases[0].preliminary);
        assert_eq!(shard30.revisions.len(), 1);

        // At cut 50: v2 supersedes v1 and final case supersedes preliminary case.
        let shard50 = CausalShard::load(&dir, 50, &FamilyPartition::default(), None).unwrap();
        assert_eq!(shard50.slot_choices.len(), 1);
        assert_eq!(shard50.slot_choices[0].version, 2);
        assert_eq!(shard50.slot_choices[0].compatible, vec![true, false, false]);
        assert_eq!(shard50.cases.len(), 1);
        assert_eq!(shard50.cases[0].id, "case-final");
        assert!(!shard50.cases[0].preliminary);

        // Family exclusion blocks the held-out source family completely.
        let mut holdout = FamilyPartition::default();
        holdout.exclude_sources.insert(Name {
            registry: "issuer".into(),
            code: "rulebook-a".into(),
        });
        let held = CausalShard::load(&dir, 50, &holdout, None).unwrap();
        assert!(held.slot_choices.is_empty());
        assert!(held.role_contrasts.is_empty());
        assert_eq!(held.filtered_out_by_family, 1);

        // Adversarial integrity control: mutating one byte of bodies.jsonl fails closed.
        let mut tampered = std::fs::read(dir.join("bodies.jsonl")).unwrap();
        tampered[0] ^= 0x01;
        std::fs::write(dir.join("bodies.jsonl"), tampered).unwrap();
        assert!(CausalShard::load(&dir, 50, &FamilyPartition::default(), None).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
