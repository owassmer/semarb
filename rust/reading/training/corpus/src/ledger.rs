//! One bucket of a build: every item about the subjects of one part of the listing–parent graph,
//! read in receipt order across every tape, and every record they make.
//!
//! - Statements: each declaration version is one source's statement of its subject, with its
//!   texts (each body written once) and fields. Statements of one subject by two sources are never
//!   compared; each new statement by the same source is a revision naming what changed.
//! - Outcomes: every public determination is a worked example, joined to each source's statement
//!   of its listing in force when the issuer determined it; every case of one determination names
//!   it, so it is scored once. A later determination of the same listing (a correction, or a
//!   preliminary made final with new values) supersedes the same source's earlier case, and a
//!   finalization that states no new values makes each preliminary case final in a new case. A
//!   determination of a listing no public statement preceded has no case; it is counted.
//! - Documents: every served source version, read into its page layers (`documents`).
//! - Alignment: each new text joins the family of each parent its statement names (`family`); a
//!   statement naming no parent has no declared siblings.
//!
//! An item repeating its subject's last content, from whichever tape, is a repeat, decided by the
//! keys its spool line carries.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};

use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::family::{self, Alignment, Member};
use crate::harvest::{Declared, Determined, Finalized, Item};
use crate::record::{
    Body, Case, Document, Families, FamilyKey, FieldChange, Name, Outcome, Page, Receipt, Revision, SourceVersion,
    StatedBy, StatedText, Statement, TextChange, Value,
};
use crate::{count, digest, documents, hex, id, statement_key, subject_key, Sha, Tagged, KINDS};

/// How a statement's inline text became its page: its exact UTF-8 bytes, one layer.
pub const INLINE: &str = "inline-utf8";

/// One part file of one bucket.
pub struct Part {
    path: PathBuf,
    writer: BufWriter<File>,
}

impl Part {
    fn create(path: PathBuf) -> Result<Part, String> {
        let file = File::create_new(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Part { writer: BufWriter::new(file), path })
    }

    /// Write one record as one line, tagged by `record`.
    pub fn put<T: Serialize>(&mut self, tag: &str, record: &T) -> Result<(), String> {
        let mut line = serde_json::to_vec(&Tagged { record: tag, body: record }).map_err(|e| e.to_string())?;
        line.push(b'\n');
        self.writer.write_all(&line).map_err(|e| format!("{}: {e}", self.path.display()))
    }

    fn close(mut self) -> Result<(), String> {
        self.writer.flush().map_err(|e| format!("{}: {e}", self.path.display()))
    }
}

/// A bucket's part files, one per kind: `<parts>/<kind>/<bucket>.jsonl`.
pub struct Parts {
    pub bodies: Part,
    pub statements: Part,
    pub documents: Part,
    pub templates: Part,
    pub sites: Part,
    pub choices: Part,
    pub cases: Part,
    pub revisions: Part,
}

/// The path of one bucket's part of one kind.
pub fn part_path(parts: &Path, kind: &str, bucket: usize) -> PathBuf {
    parts.join(kind).join(format!("{bucket:06}.jsonl"))
}

impl Parts {
    fn create(parts: &Path, bucket: usize) -> Result<Parts, String> {
        let at = |kind: &str| Part::create(part_path(parts, kind, bucket));
        Ok(Parts {
            bodies: at("bodies")?,
            statements: at("statements")?,
            documents: at("documents")?,
            templates: at("templates")?,
            sites: at("sites")?,
            choices: at("choices")?,
            cases: at("cases")?,
            revisions: at("revisions")?,
        })
    }

    fn close(self) -> Result<(), String> {
        for part in [
            self.bodies,
            self.statements,
            self.documents,
            self.templates,
            self.sites,
            self.choices,
            self.cases,
            self.revisions,
        ] {
            part.close()?;
        }
        Ok(())
    }
}

/// Make the directory of each kind's parts.
pub fn prepare(parts: &Path) -> Result<(), String> {
    for kind in KINDS {
        let dir = parts.join(kind);
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    Ok(())
}

#[derive(Debug, Default, Serialize)]
pub struct Outcomes {
    pub determinations: u64,
    /// Determinations with a statement of their listing in force, each of which has a case per
    /// source.
    pub determinations_with_cases: u64,
    pub cases: u64,
    pub preliminary_cases: u64,
    pub finalized_cases: u64,
    /// Finalizations of listings with no preliminary case to make final.
    pub finalizations_without_a_preliminary_case: u64,
    /// Determinations of listings no public statement preceded.
    pub undeclared: u64,
    pub with_stated_underlying: u64,
    /// Cases with at least one text in the statement in force.
    pub with_text: u64,
    /// Cases superseding a case with another label or payout.
    pub corrections: u64,
    pub labels: BTreeMap<String, u64>,
    pub by_source: BTreeMap<String, u64>,
    pub revisions: u64,
    pub revisions_changing_text: u64,
    pub changed_fields: BTreeMap<String, u64>,
}

impl Outcomes {
    fn absorb(&mut self, other: &Outcomes) {
        self.determinations += other.determinations;
        self.determinations_with_cases += other.determinations_with_cases;
        self.cases += other.cases;
        self.preliminary_cases += other.preliminary_cases;
        self.finalized_cases += other.finalized_cases;
        self.finalizations_without_a_preliminary_case += other.finalizations_without_a_preliminary_case;
        self.undeclared += other.undeclared;
        self.with_stated_underlying += other.with_stated_underlying;
        self.with_text += other.with_text;
        self.corrections += other.corrections;
        self.revisions += other.revisions;
        self.revisions_changing_text += other.revisions_changing_text;
        for (k, v) in &other.labels {
            *self.labels.entry(k.clone()).or_default() += v;
        }
        for (k, v) in &other.by_source {
            *self.by_source.entry(k.clone()).or_default() += v;
        }
        for (k, v) in &other.changed_fields {
            *self.changed_fields.entry(k.clone()).or_default() += v;
        }
    }
}

/// What a bucket read and made.
#[derive(Debug, Default, Serialize)]
pub struct Stats {
    /// Items read, by kind.
    pub read: BTreeMap<&'static str, u64>,
    /// Items repeating their subject's last content, read from another tape.
    pub repeats_across_tapes: BTreeMap<&'static str, u64>,
    pub statements: u64,
    pub texts: u64,
    pub outcomes: Outcomes,
    pub documents: documents::Stats,
    pub alignment: family::Stats,
}

impl Stats {
    pub fn absorb(&mut self, other: &Stats) {
        for (k, v) in &other.read {
            *self.read.entry(k).or_default() += v;
        }
        for (k, v) in &other.repeats_across_tapes {
            *self.repeats_across_tapes.entry(k).or_default() += v;
        }
        self.statements += other.statements;
        self.texts += other.texts;
        self.outcomes.absorb(&other.outcomes);
        self.documents.absorb(&other.documents);
        self.alignment.absorb(&other.alignment);
    }
}

struct Version {
    id: String,
    received: Receipt,
    texts: BTreeMap<Name, String>,
    fields: BTreeMap<Name, Value>,
}

struct InForce {
    statement: String,
    received: Receipt,
    texts: Vec<String>,
    parents: Vec<Name>,
    constituting_source: Option<Name>,
}

struct LastCase {
    id: String,
    outcome: Outcome,
}

/// One bucket's state while it reads.
struct Ledger<'a> {
    spool_blobs: &'a [PathBuf],
    blob_root: &'a Path,
    last: HashMap<Sha, Sha>,
    bodies: HashSet<String>,
    documents: HashSet<String>,
    aligned: HashSet<Sha>,
    versions: HashMap<Sha, Version>,
    in_force: HashMap<Sha, BTreeMap<StatedBy, InForce>>,
    cases: HashMap<Sha, BTreeMap<StatedBy, LastCase>>,
    alignment: Alignment,
    stats: Stats,
}

/// The sink a served version's document and bodies are written to: once each in the bucket.
struct Written<'a> {
    bodies: &'a mut HashSet<String>,
    documents: &'a mut HashSet<String>,
    parts: &'a mut Parts,
}

impl documents::Sink for Written<'_> {
    fn body(&mut self, layer: &str, text: &str) -> Result<(), String> {
        if self.bodies.insert(layer.to_owned()) {
            self.parts.bodies.put("body", &Body { sha256: layer.to_owned(), bytes: count(text.len()), text: text.to_owned() })?;
        }
        Ok(())
    }

    fn document(&mut self, document: &Document) -> Result<(), String> {
        if self.documents.insert(document.id.clone()) {
            self.parts.documents.put("document", document)?;
        }
        Ok(())
    }
}

fn families(constituting_source: &Option<Name>, parents: &[Name]) -> Families {
    Families { sources: constituting_source.iter().cloned().collect(), parents: parents.to_vec(), construction: None }
}

/// What changed between two versions of one table, key by key.
fn changes<V: Clone + PartialEq>(before: &BTreeMap<Name, V>, after: &BTreeMap<Name, V>) -> Vec<(Name, Option<V>, Option<V>)> {
    let mut out = Vec::new();
    for (key, old) in before {
        match after.get(key) {
            Some(new) => {
                if new != old {
                    out.push((key.clone(), Some(old.clone()), Some(new.clone())));
                }
            }
            None => out.push((key.clone(), Some(old.clone()), None)),
        }
    }
    for (key, new) in after {
        if !before.contains_key(key) {
            out.push((key.clone(), None, Some(new.clone())));
        }
    }
    out
}

impl Ledger<'_> {
    fn item(&mut self, item: Item, keys: (Sha, Sha), lane: usize, parts: &mut Parts) -> Result<(), String> {
        let kind = item.kind();
        let (subject, content) = keys;
        if self.last.get(&subject) == Some(&content) {
            *self.stats.repeats_across_tapes.entry(kind).or_default() += 1;
            return Ok(());
        }
        self.last.insert(subject, content);
        *self.stats.read.entry(kind).or_default() += 1;
        match item {
            Item::Declared(d) => self.declared(&d, parts),
            Item::Determined(e) => self.determined(&e, parts),
            Item::Finalized(f) => self.finalized(&f, parts),
            Item::Served(s) => {
                let spool_blobs = self.spool_blobs.get(lane).ok_or("an item of no spool")?.join("blobs");
                let mut sink = Written { bodies: &mut self.bodies, documents: &mut self.documents, parts };
                documents::read(&s, &spool_blobs, self.blob_root, &mut sink, &mut self.stats.documents)
            }
            Item::Measured(_) => Ok(()),
        }
    }

    /// A declaration version: its statement, its bodies, its revision, the statement in force,
    /// and its new texts' families.
    fn declared(&mut self, d: &Declared, parts: &mut Parts) -> Result<(), String> {
        let stated_by = d.frame.stated_by();
        let key = statement_key(&d.subject, &stated_by);
        let statement_id = id(&[
            "statement",
            &d.subject.registry,
            &d.subject.code,
            &stated_by.origin,
            &stated_by.grammar,
            &d.received.tape,
            &d.received.seq.to_string(),
        ]);
        let mut texts = Vec::with_capacity(d.texts.len());
        for t in &d.texts {
            let sha = hex(&Sha256::digest(t.text.as_bytes()));
            let text_id = id(&[
                "text",
                &d.subject.registry,
                &d.subject.code,
                &stated_by.origin,
                &stated_by.grammar,
                &t.parameter.registry,
                &t.parameter.code,
                &t.source.registry,
                &t.source.code,
                &sha,
            ]);
            if self.bodies.insert(sha.clone()) {
                parts.bodies.put("body", &Body { sha256: sha.clone(), bytes: count(t.text.len()), text: t.text.clone() })?;
            }
            texts.push(StatedText {
                id: text_id,
                parameter: t.parameter.clone(),
                version: SourceVersion { source: t.source.clone(), sha256: sha.clone() },
                extraction: INLINE.to_owned(),
                page: Page { number: 1, layer: sha, bytes: count(t.text.len()), cell: None },
            });
        }
        let previous = self.versions.get(&key).map(|v| v.id.clone());
        parts.statements.put(
            "statement",
            &Statement {
                id: statement_id.clone(),
                subject: d.subject.clone(),
                stated_by: stated_by.clone(),
                constituting_source: d.constituting_source.clone(),
                parents: d.parents.clone(),
                legs: d.legs.clone(),
                texts: texts.clone(),
                fields: d.fields.clone(),
                previous,
                received: d.received.clone(),
                usable_from: d.received.clone(),
            },
        )?;
        self.stats.statements += 1;
        self.stats.texts += count(texts.len());
        self.revise(d, &statement_id, &texts, key, parts)?;
        let text_ids: Vec<String> = texts.iter().map(|t| t.id.clone()).collect();
        self.in_force.entry(subject_key(&d.subject)).or_default().insert(
            stated_by.clone(),
            InForce {
                statement: statement_id.clone(),
                received: d.received.clone(),
                texts: text_ids,
                parents: d.parents.clone(),
                constituting_source: d.constituting_source.clone(),
            },
        );
        self.align(d, &statement_id, &texts, parts)
    }

    /// Write the revision a statement makes of the same source's previous one, and keep it as the
    /// source's last version.
    fn revise(&mut self, d: &Declared, statement_id: &str, texts: &[StatedText], key: Sha, parts: &mut Parts) -> Result<(), String> {
        let stated_by = d.frame.stated_by();
        let by_parameter: BTreeMap<Name, String> = texts.iter().map(|t| (t.parameter.clone(), t.id.clone())).collect();
        let fields: BTreeMap<Name, Value> = d.fields.iter().map(|f| (f.name.clone(), f.value.clone())).collect();
        if let Some(before) = self.versions.get(&key) {
            let text_changes: Vec<TextChange> = changes(&before.texts, &by_parameter)
                .into_iter()
                .map(|(parameter, before, after)| TextChange { parameter, before, after })
                .collect();
            let field_changes: Vec<FieldChange> =
                changes(&before.fields, &fields).into_iter().map(|(name, before, after)| FieldChange { name, before, after }).collect();
            if !text_changes.is_empty() || !field_changes.is_empty() {
                let outcomes = &mut self.stats.outcomes;
                outcomes.revisions += 1;
                if !text_changes.is_empty() {
                    outcomes.revisions_changing_text += 1;
                }
                for change in &field_changes {
                    *outcomes.changed_fields.entry(change.name.code.clone()).or_default() += 1;
                }
                parts.revisions.put(
                    "revision",
                    &Revision {
                        id: id(&["revision", &before.id, statement_id]),
                        subject: d.subject.clone(),
                        stated_by,
                        before_statement: before.id.clone(),
                        after_statement: statement_id.to_owned(),
                        before: before.received.clone(),
                        after: d.received.clone(),
                        texts: text_changes,
                        fields: field_changes,
                        usable_from: d.received.clone(),
                        families: families(&d.constituting_source, &d.parents),
                    },
                )?;
            }
        }
        self.versions.insert(
            key,
            Version { id: statement_id.to_owned(), received: d.received.clone(), texts: by_parameter, fields },
        );
        Ok(())
    }

    /// Each text not aligned before joins the family of each parent the statement names; a
    /// statement that names no parent has no declared siblings, and its texts join no family.
    fn align(&mut self, d: &Declared, statement_id: &str, texts: &[StatedText], parts: &mut Parts) -> Result<(), String> {
        let stated_by = d.frame.stated_by();
        if d.parents.is_empty() {
            return Ok(());
        }
        for (t, text) in texts.iter().zip(&d.texts) {
            if !self.aligned.insert(digest(&["aligned", &t.id])) {
                continue;
            }
            for parent in &d.parents {
                let key = FamilyKey { stated_by: stated_by.clone(), parameter: t.parameter.clone(), parent: parent.clone() };
                let member = Member::new(
                    t.id.clone(),
                    statement_id.to_owned(),
                    t.page.layer.clone(),
                    text.text.clone(),
                    d.received.clone(),
                    d.fields.clone(),
                    d.constituting_source.clone(),
                );
                self.alignment.add(&key, member, parts)?;
            }
        }
        Ok(())
    }

    /// The sources whose statements of a listing are in force.
    fn sources(&self, listing: &Name) -> Vec<StatedBy> {
        match self.in_force.get(&subject_key(listing)) {
            Some(statements) => statements.keys().cloned().collect(),
            None => Vec::new(),
        }
    }

    /// Write the case of one source's statement in force for one determination.
    fn write_case(&mut self, listing: &Name, by: &StatedBy, determination: &str, outcome: &Outcome, parts: &mut Parts) -> Result<(), String> {
        let key = subject_key(listing);
        let Some(force) = self.in_force.get(&key).and_then(|statements| statements.get(by)) else {
            return Err(format!("no statement of {} {} by {} {} in force", listing.registry, listing.code, by.origin, by.grammar));
        };
        let previous = self.cases.get(&key).and_then(|last| last.get(by));
        let stats = &mut self.stats.outcomes;
        if previous.is_some_and(|p| p.outcome.label != outcome.label || p.outcome.payout != outcome.payout) {
            stats.corrections += 1;
        }
        let source = match &force.constituting_source {
            Some(s) => format!("{} {}", s.registry, s.code),
            None => "terms".to_owned(),
        };
        *stats.by_source.entry(source).or_default() += 1;
        *stats.labels.entry(outcome.label.clone()).or_default() += 1;
        stats.cases += 1;
        if outcome.preliminary {
            stats.preliminary_cases += 1;
        }
        if outcome.stated_underlying.is_some() {
            stats.with_stated_underlying += 1;
        }
        if !force.texts.is_empty() {
            stats.with_text += 1;
        }
        let case_id = id(&["case", determination, &by.origin, &by.grammar]);
        parts.cases.put(
            "case",
            &Case {
                id: case_id.clone(),
                determination: determination.to_owned(),
                listing: listing.clone(),
                stated_by: by.clone(),
                statement: force.statement.clone(),
                declared: force.received.clone(),
                texts: force.texts.clone(),
                outcome: outcome.clone(),
                supersedes: previous.map(|p| p.id.clone()),
                usable_from: outcome.received.clone(),
                families: families(&force.constituting_source, &force.parents),
            },
        )?;
        self.cases.entry(key).or_default().insert(by.clone(), LastCase { id: case_id, outcome: outcome.clone() });
        Ok(())
    }

    fn determined(&mut self, e: &Determined, parts: &mut Parts) -> Result<(), String> {
        self.stats.outcomes.determinations += 1;
        let outcome = Outcome {
            label: e.label.clone(),
            payout: e.payout.clone(),
            unit: e.unit.clone(),
            basis: e.basis.clone(),
            preliminary: e.preliminary,
            stated_underlying: e.stated_underlying.clone(),
            received: e.received.clone(),
            frame: e.frame.clone(),
        };
        let determination = id(&[
            "determination",
            &e.listing.registry,
            &e.listing.code,
            &e.received.tape,
            &e.received.seq.to_string(),
            &e.label,
            &e.payout,
            if e.preliminary { "preliminary" } else { "final" },
        ]);
        let sources = self.sources(&e.listing);
        if sources.is_empty() {
            self.stats.outcomes.undeclared += 1;
            return Ok(());
        }
        self.stats.outcomes.determinations_with_cases += 1;
        for by in &sources {
            self.write_case(&e.listing, by, &determination, &outcome, parts)?;
        }
        Ok(())
    }

    fn finalized(&mut self, f: &Finalized, parts: &mut Parts) -> Result<(), String> {
        let determination = id(&[
            "determination",
            &f.listing.registry,
            &f.listing.code,
            &f.received.tape,
            &f.received.seq.to_string(),
            "finalized",
        ]);
        let mut made_final = false;
        for by in &self.sources(&f.listing) {
            let preliminary = match self.cases.get(&subject_key(&f.listing)).and_then(|last| last.get(by)) {
                Some(last) if last.outcome.preliminary => Some(last.outcome.clone()),
                Some(_) | None => None,
            };
            let Some(mut outcome) = preliminary else { continue };
            outcome.preliminary = false;
            outcome.received = f.received.clone();
            outcome.frame = f.frame.clone();
            self.stats.outcomes.finalized_cases += 1;
            self.write_case(&f.listing, by, &determination, &outcome, parts)?;
            made_final = true;
        }
        if !made_final {
            self.stats.outcomes.finalizations_without_a_preliminary_case += 1;
        }
        Ok(())
    }
}

/// One routed file of one spool: its items in that tape's order.
struct Lane {
    path: PathBuf,
    reader: BufReader<File>,
    head: Option<(Item, Sha, Sha)>,
    last: Option<Receipt>,
}

impl Lane {
    fn advance(&mut self) -> Result<(), String> {
        self.head = None;
        let mut line = String::new();
        if self.reader.read_line(&mut line).map_err(|e| format!("{}: {e}", self.path.display()))? == 0 {
            return Ok(());
        }
        let (item, subject, content) = crate::spool::parse_line(&line).map_err(|e| format!("{}: {e}", self.path.display()))?;
        let at = item.received().clone();
        if self.last.as_ref().is_some_and(|previous| previous.tape != at.tape || previous.seq > at.seq || previous.cut_ns > at.cut_ns) {
            return Err(format!("{}: an item out of its tape's order", self.path.display()));
        }
        self.last = Some(at);
        self.head = Some((item, subject, content));
        Ok(())
    }
}

/// Read one bucket: the files routed to it, one per spool (`inputs`, by spool, where the spool
/// routed anything here), as one stream in receipt order; write its parts and say what it read.
pub fn run(bucket: usize, inputs: &[Option<PathBuf>], spool_dirs: &[PathBuf], blob_root: &Path, parts_dir: &Path) -> Result<Stats, String> {
    let mut lanes: Vec<(usize, Lane)> = Vec::new();
    for (lane, input) in inputs.iter().enumerate() {
        let Some(path) = input else { continue };
        let file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut reader = Lane { path: path.clone(), reader: BufReader::new(file), head: None, last: None };
        reader.advance()?;
        lanes.push((lane, reader));
    }
    let mut parts = Parts::create(parts_dir, bucket)?;
    let mut ledger = Ledger {
        spool_blobs: spool_dirs,
        blob_root,
        last: HashMap::new(),
        bodies: HashSet::new(),
        documents: HashSet::new(),
        aligned: HashSet::new(),
        versions: HashMap::new(),
        in_force: HashMap::new(),
        cases: HashMap::new(),
        alignment: Alignment::default(),
        stats: Stats::default(),
    };
    loop {
        let mut next: Option<usize> = None;
        for (i, (_, lane)) in lanes.iter().enumerate() {
            let Some((head, _, _)) = &lane.head else { continue };
            let earlier = match next.and_then(|j| lanes.get(j)).and_then(|(_, l)| l.head.as_ref()) {
                Some((best, _, _)) => head.received() < best.received(),
                None => true,
            };
            if earlier {
                next = Some(i);
            }
        }
        let Some(i) = next else { break };
        let Some((lane, reader)) = lanes.get_mut(i) else { return Err("a lane chosen that is not".to_owned()) };
        let Some((item, subject, content)) = reader.head.take() else { return Err("a lane chosen with no item".to_owned()) };
        reader.advance()?;
        let lane = *lane;
        ledger.item(item, (subject, content), lane, &mut parts)?;
    }
    ledger.alignment.finish();
    ledger.stats.alignment = std::mem::take(&mut ledger.alignment.stats);
    parts.close()?;
    for path in inputs.iter().flatten() {
        std::fs::remove_file(path).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(ledger.stats)
}
