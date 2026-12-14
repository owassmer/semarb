//! Issuer alignment: each text an issuer declares, read against the structured fields the same
//! declaration states.
//!
//! Every text is read for its typed values (`values`). Each value is an occurrence, and an
//! occurrence whose written value equals a declared field's value under a stated relation gets a
//! `rendered_value_equals` proposition. That is an observed equality, never an attachment: a fee
//! and a strike may both print 0.50.
//!
//! A text's template is its typed skeleton: the parameter it fills, its literal tokens, and the
//! form of each value it writes, read from the text alone. An observation is a body with the
//! numbers and instants declared beside it; one body under many subjects is one observation. A
//! template with two distinct observations gets, for each of its occurrences, a `fills_slot`
//! proposition, and for each slot a choice: which declared field's value does the slot write?
//! Its candidates are every field of a comparable kind declared on its observations, and none. A
//! field stays compatible while one rendering relation holds in every observation, or while
//! written value and declared value determine each other across the observations. Either is
//! evidence, neither is proof, and none is never ruled out.
//!
//! Nothing is usable before it could have been known. A build reads the tape twice: the first
//! pass (`Census`) finds each template's second distinct observation, and the second writes the
//! records. A record written because its template has two observations is usable from that
//! receipt at the earliest; a choice version from the receipt of the observation that produced it.

use std::collections::btree_map;
use std::collections::hash_map::{self, HashMap};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

use serde::Serialize;
use sha2::{Digest as _, Sha256};

use crate::civil::{self, Zone};
use crate::harvest::Declared;
use crate::record::{
    self, Alternative, Choice, Claim, Count, DeclaredField, Deviation, Evidence, Families, Generator, Name,
    Occurrence, PrecisionChange, Proposition, Receipt, Relation, Rendering, SourceVersion, Status, Support,
    TemplateSlot, Value,
};
use crate::tokens::{self, Token};
use crate::values::{self, Form, Run, Written};
use crate::{count, digest, hex, id, subject_key, Shard};

/// How an inline text's version bytes become its text layer: they are the layer, UTF-8, one page.
pub const INLINE: &str = "inline-utf8";

// classified(objective_output): a support lists its first ten deviations and refuting pairs beside their exact counts (SCHEMA.md, Choices)
const KEEP: usize = 10;
const QUESTION: &str = "Which declared field's value does this slot of the template write?";
const PARTITION: &str = "A slot writes the value of at most one declared field of its subject, so exactly one candidate holds; none means the slot writes no declared field's value.";
const CRITERION: &str = "A field stays compatible while one rendering relation holds between the slot's written value and the field's declared value in every observation, or while written value and declared value determine each other across the observations. Either is evidence and neither is proof; none is never ruled out.";

/// The relations under which a written value renders a declared one: `equals` for numbers;
/// `date_in:Z` where the instant's civil date in zone Z is the date written, to the precision
/// written; `time_in:Z` where its time of day in Z is the time written. A date is read in each zone
/// the text names and in UTC; a time in the zone written beside it, or else in those.
pub fn relations(written: &Written, value: &Value, zones: &[&'static Zone]) -> Vec<String> {
    match (written, value) {
        (Written::Number { value: w }, Value::Number { exact }) => {
            if tokens::ratio(w) == *exact {
                vec!["equals".to_owned()]
            } else {
                Vec::new()
            }
        }
        (Written::Date { year, month, day }, Value::Instant { utc_ns }) => {
            let Ok(t) = utc_ns.parse::<i128>() else { return Vec::new() };
            zones
            .iter()
            .filter_map(|z| {
                let c = civil::civil(t, z);
                let held = year.is_none_or(|y| i128::from(y) == c.year)
                    && i128::from(*month) == c.month
                    && day.is_none_or(|d| i128::from(d) == c.day);
                if held {
                    Some(format!("date_in:{}", z.name))
                } else {
                    None
                }
            })
            .collect()
        }
        (Written::Time { of_day_ns, zone }, Value::Instant { utc_ns }) => {
            let Ok(t) = utc_ns.parse::<i128>() else { return Vec::new() };
            let beside: [&'static Zone; 1];
            let read_in: &[&'static Zone] = match zone {
                Some(z) => {
                    beside = [*z];
                    &beside
                }
                None => zones,
            };
            read_in
                .iter()
                .filter_map(|z| {
                    if civil::civil(t, z).of_day_ns == *of_day_ns {
                        Some(format!("time_in:{}", z.name))
                    } else {
                        None
                    }
                })
                .collect()
        }
        (Written::Number { .. }, Value::Instant { .. } | Value::Word { .. })
        | (Written::Date { .. } | Written::Time { .. }, Value::Number { .. } | Value::Word { .. }) => Vec::new(),
    }
}

fn comparable(form: Form, value: &Value) -> bool {
    match (form, value) {
        (Form::Number, Value::Number { .. }) | (Form::Date | Form::Time, Value::Instant { .. }) => true,
        (Form::Number, Value::Instant { .. } | Value::Word { .. })
        | (Form::Date | Form::Time, Value::Number { .. } | Value::Word { .. }) => false,
    }
}

/// The declared numbers and instants, canonically: what makes one body declared beside other
/// values another observation.
fn fields_key(fields: &[DeclaredField]) -> String {
    let mut parts: Vec<String> = Vec::new();
    for f in fields {
        let kind = match &f.value {
            Value::Number { .. } => "number",
            Value::Instant { .. } => "instant",
            Value::Word { .. } => continue,
        };
        parts.push(format!("{}\u{1f}{}\u{1f}{kind}\u{1f}{}", f.name.registry, f.name.code, f.value.key()));
    }
    parts.sort();
    let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
    id(&refs)
}

fn names_digest(names: &[Name]) -> [u8; 32] {
    let parts: Vec<&str> = names.iter().flat_map(|n| [n.registry.as_str(), n.code.as_str()]).collect();
    digest(&parts)
}

/// The later of two receipts, in receipt order.
fn later(a: &Receipt, b: &Receipt) -> Receipt {
    if b > a {
        b.clone()
    } else {
        a.clone()
    }
}

/// A text's typed skeleton, as a key (`{form}` for each value) and as shown (`{k:form}`).
fn skeleton(text: &str, toks: &[Token], runs: &[Run]) -> (String, String) {
    let mut key = String::new();
    let mut shown = String::new();
    let mut r = 0;
    let mut i = 0;
    while i < toks.len() {
        if !key.is_empty() {
            key.push(' ');
            shown.push(' ');
        }
        if let Some(run) = runs.get(r) {
            if run.first == i {
                let form = run.form.name();
                key.push('{');
                key.push_str(form);
                key.push('}');
                shown.push_str(&format!("{{{r}:{form}}}"));
                i = run.after;
                r += 1;
                continue;
            }
        }
        let t = &toks[i];
        key.push_str(&text[t.start..t.end]);
        shown.push_str(&text[t.start..t.end]);
        i += 1;
    }
    (key, shown)
}

/// What one text reads as: its values, its template and its observation.
pub struct Reading {
    pub toks: Vec<Token>,
    pub runs: Vec<Run>,
    pub sha: String,
    pub template: String,
    pub template_key: [u8; 32],
    pub skeleton: String,
    pub observation: [u8; 32],
}

/// Read a text; none when it writes no value.
pub fn read(parameter: &Name, text: &str, fields_key: &str) -> Option<Reading> {
    let toks = tokens::tokens(text);
    let runs = values::runs(text, &toks);
    if runs.is_empty() {
        return None;
    }
    let sha = hex(&Sha256::digest(text.as_bytes()));
    let (key, shown) = skeleton(text, &toks, &runs);
    let template_key = digest(&["template", &parameter.registry, &parameter.code, &key]);
    let observation = digest(&["observation", &sha, fields_key]);
    Some(Reading { toks, runs, sha, template: hex(&template_key), template_key, skeleton: shown, observation })
}

struct Tally {
    first: [u8; 32],
    became: Option<Receipt>,
}

/// The first pass: for each template, its first observation and the receipt of its second.
#[derive(Default)]
pub struct Census {
    templates: HashMap<[u8; 32], Tally>,
}

impl Census {
    /// Count a declaration's texts into their templates; the keys of those templates.
    pub fn add(&mut self, d: &Declared) -> Vec<[u8; 32]> {
        let fields = fields_key(&d.fields);
        let mut keys = Vec::with_capacity(d.texts.len());
        for t in &d.texts {
            let Some(r) = read(&t.parameter, &t.text, &fields) else { continue };
            keys.push(r.template_key);
            match self.templates.entry(r.template_key) {
                hash_map::Entry::Vacant(v) => {
                    v.insert(Tally { first: r.observation, became: None });
                }
                hash_map::Entry::Occupied(mut o) => {
                    let tally = o.get_mut();
                    if tally.became.is_none() && tally.first != r.observation {
                        tally.became = Some(d.received.clone());
                    }
                }
            }
        }
        keys
    }

    fn became(&self, key: &[u8; 32]) -> Option<&Receipt> {
        self.templates.get(key).and_then(|t| t.became.as_ref())
    }

    /// Templates, and templates with two or more distinct observations.
    fn counts(&self) -> (u64, u64) {
        let multi = self.templates.values().filter(|t| t.became.is_some()).count();
        (count(self.templates.len()), count(multi))
    }
}

struct Filler {
    written: Written,
    key: String,
    quote: String,
    pattern: String,
    occurrence: String,
}

struct Observation {
    body: String,
    fields: Rc<Vec<DeclaredField>>,
    zones: Vec<&'static Zone>,
    fillers: Vec<Filler>,
}

/// One candidate field's evidence across a slot's observations.
struct Candidate {
    seen: HashSet<[u8; 32]>,
    observations: u64,
    renders: BTreeMap<String, u64>,
    consistent: Option<BTreeSet<String>>,
    deviations: Vec<Deviation>,
    deviation_count: u64,
    forward: HashMap<String, (String, String)>,
    backward: HashMap<String, (String, String)>,
    one_to_one: bool,
    refuting: Vec<(String, String)>,
    refuting_count: u64,
}

impl Candidate {
    fn new() -> Self {
        Candidate {
            seen: HashSet::new(),
            observations: 0,
            renders: BTreeMap::new(),
            consistent: None,
            deviations: Vec::new(),
            deviation_count: 0,
            forward: HashMap::new(),
            backward: HashMap::new(),
            one_to_one: true,
            refuting: Vec::new(),
            refuting_count: 0,
        }
    }

    fn compatible(&self) -> bool {
        self.one_to_one || self.consistent.as_ref().is_some_and(|c| !c.is_empty())
    }

    fn observe(&mut self, filler: &Filler, value: &str, held: Vec<String>) {
        self.observations += 1;
        for relation in &held {
            *self.renders.entry(relation.clone()).or_default() += 1;
        }
        if held.is_empty() {
            self.deviation_count += 1;
            if self.deviations.len() < KEEP {
                self.deviations.push(Deviation {
                    occurrence: filler.occurrence.clone(),
                    written: filler.key.clone(),
                    value: value.to_owned(),
                });
            }
        }
        let held: BTreeSet<String> = held.into_iter().collect();
        self.consistent = Some(match self.consistent.take() {
            Some(before) => before.intersection(&held).cloned().collect(),
            None => held,
        });
        let mut refuted_by: Option<String> = None;
        match self.forward.entry(filler.key.clone()) {
            hash_map::Entry::Occupied(seen) => {
                if seen.get().0 != value {
                    refuted_by = Some(seen.get().1.clone());
                }
            }
            hash_map::Entry::Vacant(slot) => {
                slot.insert((value.to_owned(), filler.occurrence.clone()));
            }
        }
        match self.backward.entry(value.to_owned()) {
            hash_map::Entry::Occupied(seen) => {
                if seen.get().0 != filler.key && refuted_by.is_none() {
                    refuted_by = Some(seen.get().1.clone());
                }
            }
            hash_map::Entry::Vacant(slot) => {
                slot.insert((filler.key.clone(), filler.occurrence.clone()));
            }
        }
        if let Some(other) = refuted_by {
            self.one_to_one = false;
            self.refuting_count += 1;
            if self.refuting.len() < KEEP {
                self.refuting.push((other, filler.occurrence.clone()));
            }
        }
    }

    fn support(&self) -> Support {
        Support {
            observations: self.observations,
            renders: self
                .renders
                .iter()
                .map(|(relation, n)| Relation { relation: relation.clone(), observations: *n })
                .collect(),
            consistent_relations: match &self.consistent {
                Some(c) => c.iter().cloned().collect(),
                None => Vec::new(),
            },
            distinct_values: count(self.backward.len()),
            one_to_one: self.one_to_one,
            deviations: self.deviations.clone(),
            deviation_count: self.deviation_count,
            refuting_pairs: self.refuting.clone(),
            refuting_pair_count: self.refuting_count,
        }
    }
}

/// The candidates of a slot's choice, and those still compatible, by field.
#[derive(PartialEq, Eq)]
struct Narrowing {
    candidates: Vec<Name>,
    compatible: Vec<Name>,
}

struct Slot {
    form: Form,
    observations: u64,
    written: BTreeMap<String, u64>,
    writings: BTreeMap<String, BTreeSet<String>>,
    candidates: BTreeMap<Name, Candidate>,
    was: Option<Narrowing>,
    version: u64,
    stale: bool,
    last: Option<Receipt>,
}

impl Slot {
    fn new(form: Form) -> Self {
        Slot {
            form,
            observations: 0,
            written: BTreeMap::new(),
            writings: BTreeMap::new(),
            candidates: BTreeMap::new(),
            was: None,
            version: 0,
            stale: false,
            last: None,
        }
    }

    fn observe(&mut self, filler: &Filler, obs: &Observation) {
        self.observations += 1;
        *self.written.entry(filler.pattern.clone()).or_default() += 1;
        let writings = self.writings.entry(filler.key.clone()).or_default();
        if writings.len() < KEEP {
            writings.insert(filler.quote.clone());
        }
        for field in obs.fields.iter() {
            if !comparable(self.form, &field.value) {
                continue;
            }
            let value = field.value.key().to_owned();
            let candidate = self.candidates.entry(field.name.clone()).or_insert_with(Candidate::new);
            if !candidate.seen.insert(digest(&[&obs.body, &value])) {
                continue;
            }
            let held = relations(&filler.written, &field.value, &obs.zones);
            candidate.observe(filler, &value, held);
        }
    }

    fn narrowing(&self) -> Narrowing {
        Narrowing {
            candidates: self.candidates.keys().cloned().collect(),
            compatible: self
                .candidates
                .iter()
                .filter(|(_, c)| c.compatible())
                .map(|(field, _)| field.clone())
                .collect(),
        }
    }

    fn choice(&mut self, template: &str, slot: u32, at: &Receipt, generator: &Generator, families: &Families) -> Choice {
        self.version += 1;
        let choice = id(&["choice", template, &slot.to_string()]);
        let mut candidates = Vec::with_capacity(self.candidates.len() + 1);
        let mut compatible = Vec::new();
        for (field, candidate) in &self.candidates {
            let alternative = id(&["alternative", &choice, &field.registry, &field.code]);
            if candidate.compatible() {
                compatible.push(alternative.clone());
            }
            candidates.push(Alternative {
                id: alternative,
                states: Some(field.clone()),
                support: Some(candidate.support()),
            });
        }
        let none = id(&["alternative", &choice, "none"]);
        compatible.push(none.clone());
        candidates.push(Alternative { id: none, states: None, support: None });
        let changed: Vec<(&String, &BTreeSet<String>)> =
            // classified(objective_output): a value written two or more ways is a precision change (SCHEMA.md, Choices)
            self.writings.iter().filter(|(_, written)| written.len() >= 2).collect();
        Choice {
            id: choice,
            version: self.version,
            question: QUESTION.to_owned(),
            template: template.to_owned(),
            slot,
            form: self.form.name().to_owned(),
            partition: PARTITION.to_owned(),
            criterion: CRITERION.to_owned(),
            candidates,
            compatible,
            observations: self.observations,
            precision_changes: changed
                .iter()
                .take(KEEP)
                .map(|(value, written)| PrecisionChange {
                    value: (*value).clone(),
                    written: written.iter().cloned().collect(),
                })
                .collect(),
            precision_change_count: count(changed.len()),
            usable_from: at.clone(),
            generator: generator.clone(),
            families: families.clone(),
        }
    }
}

/// A template with two or more distinct observations, as the second pass builds it.
struct Construction {
    id: String,
    parameter: Name,
    skeleton: String,
    slots: Vec<Slot>,
    observations: HashSet<[u8; 32]>,
    texts: u64,
    parent_sets: HashSet<[u8; 32]>,
    sources: BTreeSet<Name>,
    first: Receipt,
    became: Receipt,
    last: Receipt,
}

impl Construction {
    fn new(id: String, parameter: Name, skeleton: String, forms: &[Form], first: Receipt, became: Receipt) -> Self {
        Construction {
            id,
            parameter,
            skeleton,
            slots: forms.iter().map(|f| Slot::new(*f)).collect(),
            observations: HashSet::new(),
            texts: 0,
            parent_sets: HashSet::new(),
            sources: BTreeSet::new(),
            last: first.clone(),
            first,
            became,
        }
    }
}

/// What a build found, and what it left aside.
#[derive(Debug, Default, Serialize)]
pub struct Stats {
    pub texts: u64,
    pub texts_with_values: u64,
    /// Texts whose values render no declared field and whose template has one observation.
    pub texts_unreferenced: u64,
    pub occurrences: u64,
    pub by_form: BTreeMap<&'static str, u64>,
    pub rendered: u64,
    pub by_relation: BTreeMap<String, u64>,
    pub occurrences_rendering_a_field: u64,
    pub occurrences_rendering_two_or_more_fields: u64,
    pub fills: u64,
    pub templates: u64,
    pub single_observation_templates: u64,
    pub texts_in_templates: u64,
    pub slots: u64,
    pub choices: u64,
    pub slots_without_gradient: u64,
    pub choice_versions: u64,
    /// Choices by how many fields the evidence leaves compatible beside none, at the end.
    pub choices_by_compatible_fields: BTreeMap<u64, u64>,
    pub by_source: BTreeMap<String, SourceStats>,
}

#[derive(Debug, Default, Serialize)]
pub struct SourceStats {
    pub texts: u64,
    pub texts_with_values: u64,
    pub rendered: u64,
}

struct Seen<'a> {
    template: String,
    parameter: &'a Name,
    skeleton: String,
    forms: Vec<Form>,
    observation: [u8; 32],
    declared: &'a Declared,
    became: Receipt,
    held: Observation,
}

/// Feed one new observation to a construction's slots, writing a choice version wherever it
/// narrows a choice to a strict subset of its candidates.
fn feed(
    c: &mut Construction,
    obs: &Observation,
    at: &Receipt,
    generator: &Generator,
    shard: &mut Shard,
    stats: &mut Stats,
) -> Result<(), String> {
    if obs.fillers.len() != c.slots.len() {
        return Err(format!("template {}: an observation fills {} of {} slots", c.id, obs.fillers.len(), c.slots.len()));
    }
    let families = Families {
        sources: c.sources.iter().cloned().collect(),
        parents: Vec::new(),
        construction: Some(c.id.clone()),
    };
    for (k, (slot, filler)) in c.slots.iter_mut().zip(&obs.fillers).enumerate() {
        slot.observe(filler, obs);
        slot.last = Some(at.clone());
        let now = slot.narrowing();
        let gradient = now.compatible.len() < now.candidates.len();
        let changed = slot.was.as_ref() != Some(&now);
        if changed {
            slot.was = Some(now);
        }
        if changed && gradient {
            if *at < c.became {
                return Err(format!(
                    "template {}: a choice would be usable at {}:{} before the second observation at {}:{}",
                    c.id, at.tape, at.seq, c.became.tape, c.became.seq
                ));
            }
            let index = u32::try_from(k).map_err(|_| "a slot index past 32 bits")?;
            shard.choices.put("choice", &slot.choice(&c.id, index, at, generator, &families))?;
            stats.choice_versions += 1;
            slot.stale = false;
        } else {
            slot.stale = true;
        }
    }
    Ok(())
}

/// The second pass: writes every record.
pub struct Miner {
    generator: Generator,
    census: Census,
    constructions: BTreeMap<String, Construction>,
    /// Each text under each set of declared values, read once, by subject: dropped when the
    /// subject retires.
    read: HashMap<[u8; 32], HashSet<[u8; 32]>>,
    stats: Stats,
}

impl Miner {
    pub fn new(generator: Generator, census: Census) -> Self {
        Miner { generator, census, constructions: BTreeMap::new(), read: HashMap::new(), stats: Stats::default() }
    }

    /// Read a declaration version whose texts the build declared under these ids, in order.
    pub fn add(&mut self, d: &Declared, text_ids: &[String], shard: &mut Shard) -> Result<(), String> {
        let scope = subject_key(&d.subject);
        let fields = fields_key(&d.fields);
        let declared_fields = Rc::new(d.fields.clone());
        let sources: Vec<Name> = d.constituting_source.iter().cloned().collect();
        let label = match &d.constituting_source {
            Some(s) => format!("{} {}", s.registry, s.code),
            None => format!("{} terms", d.subject.registry),
        };
        for (t, text_id) in d.texts.iter().zip(text_ids) {
            if !self.read.entry(scope).or_default().insert(digest(&[text_id, &fields])) {
                continue;
            }
            self.stats.texts += 1;
            self.stats.by_source.entry(label.clone()).or_default().texts += 1;
            let Some(reading) = read(&t.parameter, &t.text, &fields) else { continue };
            self.stats.texts_with_values += 1;
            self.stats.by_source.entry(label.clone()).or_default().texts_with_values += 1;
            let became = self.census.became(&reading.template_key).cloned();
            let selected = match &became {
                Some(b) => later(&d.received, b),
                None => d.received.clone(),
            };
            let zones = values::zones_in(&t.text, &reading.toks);
            let held: Vec<Vec<(usize, String)>> = reading
                .runs
                .iter()
                .map(|run| {
                    let mut out = Vec::new();
                    for (f, field) in d.fields.iter().enumerate() {
                        for relation in relations(&run.written, &field.value, &zones) {
                            out.push((f, relation));
                        }
                    }
                    out
                })
                .collect();
            let renders_any = held.iter().any(|h| !h.is_empty());
            if became.is_none() && !renders_any {
                self.stats.texts_unreferenced += 1;
                continue;
            }
            let version = SourceVersion { source: t.source.clone(), sha256: reading.sha.clone() };
            let families = Families {
                sources: sources.clone(),
                parents: d.parents.clone(),
                construction: Some(reading.template.clone()),
            };
            let mut fillers: Vec<Filler> = Vec::new();
            let mut rendered: u64 = 0;
            for (k, (run, renders)) in reading.runs.iter().zip(&held).enumerate() {
                if became.is_none() && renders.is_empty() {
                    continue;
                }
                let slot = u32::try_from(k).map_err(|_| "a slot index past 32 bits")?;
                let (start, end) = (count(run.start), count(run.end));
                let (start_text, end_text) = (start.to_string(), end.to_string());
                let occurrence = id(&["occurrence", text_id, "1", &start_text, &end_text]);
                let quote = t.text[run.start..run.end].to_owned();
                shard.occurrence(
                    &Occurrence {
                        id: occurrence.clone(),
                        text: text_id.clone(),
                        version: version.clone(),
                        extraction: INLINE.to_owned(),
                        page: 1,
                        layer: reading.sha.clone(),
                        start,
                        end,
                        quote: quote.clone(),
                        cell: None,
                        usable_from: if renders.is_empty() { selected.clone() } else { d.received.clone() },
                    },
                    &scope,
                )?;
                self.stats.occurrences += 1;
                *self.stats.by_form.entry(run.form.name()).or_default() += 1;
                let mut rendering_fields: BTreeSet<usize> = BTreeSet::new();
                for (f, relation) in renders {
                    let field = &d.fields[*f];
                    rendering_fields.insert(*f);
                    let value = field.value.key().to_owned();
                    *self.stats.by_relation.entry(relation.clone()).or_default() += 1;
                    shard.proposition(
                        &Proposition {
                            id: id(&[
                                "rendered_value_equals",
                                &occurrence,
                                &field.name.registry,
                                &field.name.code,
                                &value,
                                relation,
                            ]),
                            claim: Claim::RenderedValueEquals {
                                occurrence: occurrence.clone(),
                                field: field.name.clone(),
                                value: field.value.clone(),
                                rendering: Rendering {
                                    form: run.form.name().to_owned(),
                                    written: run.pattern.clone(),
                                    relation: relation.clone(),
                                },
                            },
                            status: Status::Affirmed,
                            evidence: vec![Evidence::StructuredField {
                                subject: d.subject.clone(),
                                field: field.name.clone(),
                                value: value.clone(),
                                received: d.received.clone(),
                            }],
                            stated_by: d.frame.stated_by(),
                            usable_from: d.received.clone(),
                            observation: id(&[
                                "rendered_value_equals",
                                &reading.sha,
                                &start_text,
                                &end_text,
                                &field.name.registry,
                                &field.name.code,
                                &value,
                                relation,
                            ]),
                            generator: self.generator.clone(),
                            families: families.clone(),
                        },
                        &scope,
                    )?;
                    rendered += 1;
                }
                if !rendering_fields.is_empty() {
                    self.stats.occurrences_rendering_a_field += 1;
                }
                // classified(objective_output): the statistic counts occurrences that render two or more fields
                if rendering_fields.len() >= 2 {
                    self.stats.occurrences_rendering_two_or_more_fields += 1;
                }
                if became.is_some() {
                    let slot_text = slot.to_string();
                    shard.proposition(
                        &Proposition {
                            id: id(&["fills_slot", &occurrence, &reading.template, &slot_text]),
                            claim: Claim::FillsSlot {
                                occurrence: occurrence.clone(),
                                template: reading.template.clone(),
                                slot,
                            },
                            status: Status::Affirmed,
                            evidence: vec![Evidence::TypedSkeleton { template: reading.template.clone() }],
                            stated_by: d.frame.stated_by(),
                            usable_from: selected.clone(),
                            observation: id(&["fills_slot", &reading.sha, &start_text, &end_text, &reading.template, &slot_text]),
                            generator: self.generator.clone(),
                            families: families.clone(),
                        },
                        &scope,
                    )?;
                    self.stats.fills += 1;
                    fillers.push(Filler {
                        key: run.written.key(),
                        written: run.written.clone(),
                        quote,
                        pattern: run.pattern.clone(),
                        occurrence,
                    });
                }
            }
            self.stats.rendered += rendered;
            self.stats.by_source.entry(label.clone()).or_default().rendered += rendered;
            if let Some(became) = became {
                let seen = Seen {
                    forms: reading.runs.iter().map(|r| r.form).collect(),
                    template: reading.template,
                    parameter: &t.parameter,
                    skeleton: reading.skeleton,
                    observation: reading.observation,
                    declared: d,
                    became,
                    held: Observation { body: reading.sha, fields: Rc::clone(&declared_fields), zones, fillers },
                };
                self.observe(seen, shard)?;
            }
        }
        Ok(())
    }

    fn observe(&mut self, seen: Seen<'_>, shard: &mut Shard) -> Result<(), String> {
        let d = seen.declared;
        let construction = match self.constructions.entry(seen.template) {
            btree_map::Entry::Occupied(o) => o.into_mut(),
            btree_map::Entry::Vacant(v) => {
                let id = v.key().clone();
                v.insert(Construction::new(id, seen.parameter.clone(), seen.skeleton, &seen.forms, d.received.clone(), seen.became))
            }
        };
        construction.texts += 1;
        construction.last = d.received.clone();
        construction.parent_sets.insert(names_digest(&d.parents));
        if let Some(s) = &d.constituting_source {
            construction.sources.insert(s.clone());
        }
        if construction.observations.insert(seen.observation) {
            feed(construction, &seen.held, &d.received, &self.generator, shard, &mut self.stats)?;
        }
        Ok(())
    }

    /// Write a construction's last choice versions where evidence arrived after the latest, and
    /// its template, as of its last observation.
    fn close(&mut self, c: &mut Construction, shard: &mut Shard) -> Result<(), String> {
        self.stats.texts_in_templates += c.texts;
        self.stats.slots += count(c.slots.len());
        let families = Families {
            sources: c.sources.iter().cloned().collect(),
            parents: Vec::new(),
            construction: Some(c.id.clone()),
        };
        let mut slots = Vec::with_capacity(c.slots.len());
        for (k, slot) in c.slots.iter_mut().enumerate() {
            let index = u32::try_from(k).map_err(|_| "a slot index past 32 bits")?;
            if slot.version > 0 && slot.stale {
                if let Some(at) = slot.last.clone() {
                    shard.choices.put("choice", &slot.choice(&c.id, index, &at, &self.generator, &families))?;
                    self.stats.choice_versions += 1;
                }
            }
            if slot.version > 0 {
                self.stats.choices += 1;
                if let Some(narrowing) = &slot.was {
                    *self
                        .stats
                        .choices_by_compatible_fields
                        .entry(count(narrowing.compatible.len()))
                        .or_default() += 1;
                }
            } else {
                self.stats.slots_without_gradient += 1;
            }
            slots.push(TemplateSlot {
                slot: index,
                form: slot.form.name().to_owned(),
                written: slot
                    .written
                    .iter()
                    .map(|(written, n)| Count { written: written.clone(), observations: *n })
                    .collect(),
            });
        }
        shard.templates.put(
            "template",
            &record::Template {
                id: c.id.clone(),
                parameter: c.parameter.clone(),
                skeleton: c.skeleton.clone(),
                slots,
                observations: count(c.observations.len()),
                texts: c.texts,
                parents: count(c.parent_sets.len()),
                first_received: c.first.clone(),
                usable_from: c.became.clone(),
                counted_through: c.last.clone(),
                generator: self.generator.clone(),
                families,
            },
        )?;
        Ok(())
    }

    /// Close the construction of a template no later item observes, and forget what was read of a
    /// subject no later item states.
    pub fn retire(&mut self, key: &[u8; 32], shard: &mut Shard) -> Result<(), String> {
        if let Some(mut c) = self.constructions.remove(&hex(key)) {
            self.close(&mut c, shard)?;
        }
        self.read.remove(key);
        Ok(())
    }

    /// Close every construction still open, and return what the build found.
    pub fn finish(mut self, shard: &mut Shard) -> Result<Stats, String> {
        let (templates, multi) = self.census.counts();
        self.stats.templates = multi;
        self.stats.single_observation_templates = templates - multi;
        for mut c in std::mem::take(&mut self.constructions).into_values() {
            self.close(&mut c, shard)?;
        }
        Ok(self.stats)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::harvest::TextParam;
    use std::path::{Path, PathBuf};

    type Records = BTreeMap<&'static str, Vec<serde_json::Value>>;

    fn name(registry: &str, code: &str) -> Name {
        Name { registry: registry.to_owned(), code: code.to_owned() }
    }

    fn number(written: &str) -> Value {
        Value::Number { exact: tokens::ratio(&tokens::numeral(written).expect("numeral")) }
    }

    fn instant(year: i128, month: i128, day: i128, hour: i128) -> Value {
        Value::Instant {
            utc_ns: (civil::days_from_civil(year, month, day) * civil::DAY_NS + hour * civil::HOUR_NS).to_string(),
        }
    }

    fn field(code: &str, value: Value) -> DeclaredField {
        DeclaredField { name: name("term", code), value }
    }

    fn listing(ticker: &str, text: &str, fields: Vec<DeclaredField>, seq: u64) -> Declared {
        Declared {
            subject: name("kalshi market", ticker),
            constituting_source: Some(name("kalshi", "rulebook")),
            received: Receipt { cut_ns: seq, tape: "t".to_owned(), seq, wall_ns: seq },
            frame: crate::record::Frame {
                origin: "kalshi".to_owned(),
                channel: "rest/markets".to_owned(),
                grammar: "rest/markets".to_owned(),
            },
            texts: vec![TextParam {
                parameter: name("term", "rules_primary"),
                source: name("kalshi rules_primary", ticker),
                text: text.to_owned(),
            }],
            fields,
            parents: vec![name("kalshi event", "E")],
            legs: Vec::new(),
        }
    }

    /// A strike ladder's rung: the strike written as `written` and declared as `floor`, a cap one
    /// rung up, a constant tick, and the close at 22:00 UTC on 2026-12-09.
    fn rung(written: &str, floor: &str, cap: &str, seq: u64) -> Declared {
        listing(
            &format!("A-{floor}"),
            &format!("If BRTI is above \u{24}{written} at 5 PM EST on Dec 9, 2026, then the market resolves to Yes."),
            vec![
                field("floor_strike", number(floor)),
                field("cap_strike", number(cap)),
                field("tick", number("1")),
                field("close_time", instant(2026, 12, 9, 22)),
            ],
            seq,
        )
    }

    fn lines(path: &Path) -> Vec<serde_json::Value> {
        std::fs::read_to_string(path)
            .expect("read")
            .lines()
            .map(|l| serde_json::from_str(l).expect("json"))
            .collect()
    }

    /// Mine these declarations through both passes, seal the shard, and check it whole.
    fn mine(tag: &str, declared: &[Declared]) -> (PathBuf, Records) {
        let dir = std::env::temp_dir().join(format!("corpus-align-{}-{tag}", std::process::id()));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).expect("clear");
        }
        std::fs::create_dir_all(&dir).expect("dir");
        let mut census = Census::default();
        for d in declared {
            census.add(d);
        }
        let mut shard = Shard::create(&dir).expect("shard");
        let mut miner = Miner::new(Generator { name: "test".to_owned(), binary_sha256: "00".to_owned() }, census);
        for d in declared {
            let ids = crate::declare_texts(d, &mut shard).expect("texts");
            miner.add(d, &ids, &mut shard).expect("add");
        }
        let stats = miner.finish(&mut shard).expect("finish");
        let files = shard.close().expect("close");
        let first = declared.first().expect("one declaration or more");
        let last = declared.last().expect("one declaration or more");
        let span = serde_json::json!({"tape": "t", "from": first.received, "through": last.received});
        crate::seal(&dir, files, serde_json::json!({ "tapes": [span], "alignment": stats })).expect("seal");
        crate::check::check(&dir).expect("the shard holds what it claims");
        let records = crate::KINDS.iter().map(|kind| (*kind, lines(&dir.join(format!("{kind}.jsonl"))))).collect();
        (dir, records)
    }

    fn claims<'a>(records: &'a Records, claim: &str) -> Vec<&'a serde_json::Value> {
        records["propositions"].iter().filter(|p| p["claim"] == claim).collect()
    }

    fn compatible_names(choice: &serde_json::Value) -> Vec<String> {
        let ids: BTreeSet<&str> =
            choice["compatible"].as_array().expect("compatible").iter().map(|v| v.as_str().expect("id")).collect();
        let mut names: Vec<String> = choice["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .filter(|c| ids.contains(c["id"].as_str().expect("id")))
            .map(|c| match c["states"]["code"].as_str() {
                Some(code) => code.to_owned(),
                None => "none".to_owned(),
            })
            .collect();
        names.sort();
        names
    }

    fn support<'a>(choice: &'a serde_json::Value, code: &str) -> &'a serde_json::Value {
        let candidate = choice["candidates"]
            .as_array()
            .expect("candidates")
            .iter()
            .find(|c| c["states"]["code"] == code)
            .expect("candidate");
        &candidate["support"]
    }

    #[test]
    fn a_strike_slot_narrows_to_the_fields_that_render_or_determine_it() {
        let (dir, m) = mine(
            "ladder",
            &[rung("629.99", "629.99", "639.99", 1), rung("639.99", "639.99", "649.99", 2), rung("649.99", "649.99", "659.99", 3)],
        );
        let rendered = claims(&m, "rendered_value_equals");
        let floor: Vec<_> = rendered.iter().filter(|p| p["field"]["code"] == "floor_strike").collect();
        assert_eq!(floor.len(), 3);
        assert!(floor
            .iter()
            .all(|p| p["rendering"]["relation"] == "equals" && p["usable_from"] == p["evidence"][0]["received"]));
        let close: BTreeSet<&str> = rendered
            .iter()
            .filter(|p| p["field"]["code"] == "close_time")
            .map(|p| p["rendering"]["relation"].as_str().expect("relation"))
            .collect();
        assert_eq!(close, BTreeSet::from(["date_in:EST", "date_in:UTC", "time_in:EST"]));
        let templates = &m["templates"];
        assert_eq!(templates.len(), 1);
        assert_eq!(
            templates[0]["skeleton"],
            "If BRTI is above \u{24} {0:number} at {1:time} on {2:date} , then the market resolves to Yes ."
        );
        assert_eq!(templates[0]["observations"], 3);
        assert_eq!(templates[0]["usable_from"]["seq"], 2);
        let versions: Vec<&serde_json::Value> = m["choices"].iter().filter(|c| c["slot"] == 0).collect();
        let seqs: Vec<u64> = versions.iter().map(|c| c["usable_from"]["seq"].as_u64().expect("seq")).collect();
        assert_eq!(seqs, [2, 3], "narrowed at the second observation, then written again at the last");
        let last = versions.last().expect("a version");
        assert_eq!(compatible_names(last), ["cap_strike", "floor_strike", "none"]);
        let tick = support(last, "tick");
        assert_eq!(tick["deviation_count"], 3);
        assert_eq!(tick["one_to_one"], false);
        assert!(tick["refuting_pair_count"].as_u64() >= Some(1));
        assert_eq!(support(last, "floor_strike")["consistent_relations"], serde_json::json!(["equals"]));
        assert_eq!(support(last, "cap_strike")["one_to_one"], true);
        assert!(m["choices"].iter().all(|c| c["slot"] == 0), "the time and the date have one candidate, which renders");
        std::fs::remove_dir_all(dir).expect("clean");
    }

    #[test]
    fn a_fee_and_a_strike_printing_one_value_are_two_equalities_and_no_choice() {
        let (dir, m) = mine(
            "fee",
            &[listing(
                "B",
                "Pays if the index is above 0.50 at expiry.",
                vec![field("fee", number("0.5")), field("strike", number("0.50"))],
                1,
            )],
        );
        let rendered = claims(&m, "rendered_value_equals");
        assert_eq!(rendered.len(), 2);
        assert_eq!(rendered[0]["occurrence"], rendered[1]["occurrence"]);
        let fields: BTreeSet<&str> = rendered.iter().map(|p| p["field"]["code"].as_str().expect("code")).collect();
        assert_eq!(fields, BTreeSet::from(["fee", "strike"]));
        assert!(m["choices"].is_empty() && m["templates"].is_empty() && claims(&m, "fills_slot").is_empty());
        std::fs::remove_dir_all(dir).expect("clean");
    }

    #[test]
    fn a_repeated_clause_is_one_observation_under_two_subjects() {
        let text = "Pays if the index is above 7 at expiry.";
        let (dir, m) = mine(
            "repeat",
            &[
                listing("C1", text, vec![field("strike", number("7"))], 1),
                listing("C2", text, vec![field("strike", number("7"))], 2),
            ],
        );
        assert_eq!(m["bodies"].len(), 1);
        assert_eq!(m["texts"].len(), 2);
        assert!(m["templates"].is_empty(), "two subjects of one clause are one observation");
        let rendered = claims(&m, "rendered_value_equals");
        assert_eq!(rendered.len(), 2);
        assert_ne!(rendered[0]["occurrence"], rendered[1]["occurrence"]);
        assert_eq!(rendered[0]["observation"], rendered[1]["observation"]);
        std::fs::remove_dir_all(dir).expect("clean");
    }

    #[test]
    fn a_deviation_is_kept_and_nothing_is_usable_before_the_second_observation() {
        let (dir, m) = mine(
            "deviation",
            &[rung("629.99", "629.99", "639.99", 1), rung("639.99", "639.99", "649.99", 2), rung("649.00", "649.99", "659.99", 3)],
        );
        let last = m["choices"].iter().rev().find(|c| c["slot"] == 0).expect("a version");
        let floor = support(last, "floor_strike");
        assert_eq!(floor["deviation_count"], 1);
        assert_eq!(floor["deviations"][0]["written"], "649");
        assert_eq!(floor["deviations"][0]["value"], "64999/100");
        assert_eq!(floor["one_to_one"], true);
        assert_eq!(compatible_names(last), ["cap_strike", "floor_strike", "none"]);
        let mut fills: Vec<u64> =
            claims(&m, "fills_slot").iter().map(|p| p["usable_from"]["seq"].as_u64().expect("seq")).collect();
        fills.sort_unstable();
        assert_eq!(fills, [2, 2, 2, 2, 2, 2, 3, 3, 3]);
        std::fs::remove_dir_all(dir).expect("clean");
    }

    #[test]
    fn check_refuses_a_shard_whose_quote_is_not_its_bytes() {
        let (dir, _) = mine("tamper", &[rung("629.99", "629.99", "639.99", 1), rung("639.99", "639.99", "649.99", 2)]);
        let path = dir.join("occurrences.jsonl");
        let held = std::fs::read_to_string(&path).expect("read");
        let tampered = held.replacen("\"quote\":\"629.99\"", "\"quote\":\"629.98\"", 1);
        assert_ne!(held, tampered);
        std::fs::write(&path, tampered).expect("write");
        assert!(crate::check::check(&dir).is_err());
        std::fs::remove_dir_all(dir).expect("clean");
    }
}
