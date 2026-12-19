//! Learn conditional payment programs from addressed sources and independent
//! executions, without requiring a successful parse or a gold expression.
//! The enclosing agreement supplies the output ports
//! (obligation, asset and clocks); examples do not establish legal scope.
use super::{
    expression::{apply, constant},
    Awards, Bindings, Flow, FlowKey, Graph, Program, Programs, Requirement, Statement, ValueExpr,
};
use crate::{
    align::tokens,
    quantity::quantity,
    source_text::{PassageText, SourceText},
};
use exact::num::{Cmp, PosMag, Sign, Q};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
};
mod completion;
pub use completion::{Completion, Inquiry};
mod search;

#[derive(Clone, PartialEq, Eq)]
struct Num(Q);
impl Ord for Num {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.0.compare(&other.0) {
            Cmp::Less => Ordering::Less,
            Cmp::Equal => Ordering::Equal,
            Cmp::Greater => Ordering::Greater,
        }
    }
}
impl PartialOrd for Num {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Equal-valued literals share a numerical search cell only. Keep all
/// occurrence addresses; a successful fit does not establish coreference.
#[derive(Clone, PartialEq, Eq)]
struct Field {
    value: Q,
    unit: &'static str,
    sites: Vec<PassageText>,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Source {
    fields: Vec<Field>,
    evidence: Vec<PassageText>,
    identity: Vec<Vec<u8>>,
}
impl Source {
    pub fn read(layers: &[&SourceText<'_>]) -> Result<Self, String> {
        Self::read_outside(layers, &[])
    }
    /// Read the literals of these layers except those written inside `varying`: passages
    /// whose values differ from one agreement of a construction to the next. Such a value is
    /// a coordinate of the history each trial supplies, never a literal of the program.
    pub fn read_outside(
        layers: &[&SourceText<'_>],
        varying: &[PassageText],
    ) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        let mut evidence = vec![];
        let mut identities = BTreeSet::new();
        let mut docs = layers.to_vec();
        docs.sort_by_key(|d| d.original().version().digest.bytes());
        for source in docs {
            if !identities.insert(source.original().version().digest.bytes().to_vec()) {
                continue;
            }
            for page in 1..=source.page_count() {
                let raw = source.page(page).ok_or("unaddressed layer")?;
                if raw.is_empty() {
                    continue;
                }
                evidence.push(source.cite(page, 0..raw.len()).map_err(|e| e.to_string())?);
                let mut offset = 0;
                for line in raw.split_inclusive('\n') {
                    let ts = tokens(line);
                    let word = |i: usize| ts.get(i).map(|t| &line[t.span.clone()]);
                    for (i, t) in ts.iter().enumerate().filter(|(_, t)| t.numeric) {
                        let Some(mut value) = quantity(&line[t.span.clone()]) else {
                            continue;
                        };
                        let mut range = t.span.clone();
                        let unit = if word(i + 1) == Some("%") {
                            value = value.over(
                                Sign::Pos,
                                &exact::num::PosQ::whole(
                                    PosMag::from_u64(100).expect("positive scale"),
                                ),
                            );
                            range.end = ts[i + 1].span.end;
                            "%"
                        } else if i > 0 && word(i - 1) == Some("$") {
                            range.start = ts[i - 1].span.start;
                            "$"
                        } else {
                            ""
                        };
                        let site = source
                            .cite(page, offset + range.start..offset + range.end)
                            .map_err(|e| e.to_string())?;
                        if varying.iter().any(|v| overlaps(v, &site)) {
                            continue;
                        }
                        let f = fields.entry((unit, Num(value.clone()))).or_insert(Field {
                            value,
                            unit,
                            sites: vec![],
                        });
                        f.sites.push(site);
                    }
                    offset += line.len();
                }
            }
        }
        if evidence.is_empty() {
            return Err("no cited source".into());
        }
        Ok(Self {
            fields: fields.into_values().collect(),
            evidence,
            identity: identities.into_iter().collect(),
        })
    }
    pub fn layer_digests(&self) -> &[Vec<u8>] {
        &self.identity
    }
    pub fn field_count(&self) -> usize {
        self.fields.len()
    }
}

/// Two passages of one layer of one version that share a byte.
fn overlaps(a: &PassageText, b: &PassageText) -> bool {
    let meet = |x: &std::ops::Range<usize>, y: &std::ops::Range<usize>| {
        x.start < y.end && y.start < x.end
    };
    match (a, b) {
        (PassageText::Verbatim(x), PassageText::Verbatim(y)) => {
            x.version == y.version
                && x.span.start().compare(y.span.stop()) == Cmp::Less
                && y.span.start().compare(x.span.stop()) == Cmp::Less
        }
        (
            PassageText::Pdf {
                original: x,
                page: p,
                bytes: r,
                ..
            },
            PassageText::Pdf {
                original: y,
                page: q,
                bytes: s,
                ..
            },
        )
        | (
            PassageText::Cell {
                original: x,
                page: p,
                bytes: r,
                ..
            },
            PassageText::Cell {
                original: y,
                page: q,
                bytes: s,
                ..
            },
        ) => x.version == y.version && p == q && meet(r, s),
        (PassageText::Verbatim(_), PassageText::Pdf { .. } | PassageText::Cell { .. })
        | (PassageText::Pdf { .. }, PassageText::Verbatim(_) | PassageText::Cell { .. })
        | (PassageText::Cell { .. }, PassageText::Verbatim(_) | PassageText::Pdf { .. }) => false,
    }
}

/// No column of an award panel is a marginal vote. Absent means that
/// obligation is inactive; an active zero is a separate label.
#[derive(Clone, PartialEq, Eq)]
pub struct Trial {
    pub history: Bindings,
    pub awards: Awards,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Term(String, Vec<Term>);
impl Term {
    fn atom(name: &str) -> Self {
        Self(name.into(), vec![])
    }
    fn literal(i: usize) -> Self {
        Self::atom(&format!("arg:{i}"))
    }
    fn input(name: &str) -> Self {
        Self::atom(&format!("input:{name}"))
    }
    fn unary(op: &str, a: &Self) -> Self {
        Self(op.into(), vec![a.clone()])
    }
    fn binary(op: &str, a: &Self, b: &Self) -> Self {
        Self(op.into(), vec![a.clone(), b.clone()])
    }
    fn nodes(&self) -> usize {
        1 + self.1.iter().map(Self::nodes).sum::<usize>()
    }
    fn emit(
        &self,
        source: &Source,
        code: &mut Vec<String>,
        args: &mut Vec<Statement>,
        evidence: &mut Vec<PassageText>,
    ) -> Result<(), String> {
        for child in &self.1 {
            child.emit(source, code, args, evidence)?;
        }
        if let Some(("arg", raw)) = self.0.split_once(':') {
            let i = raw.parse::<usize>().map_err(|_| "invalid operand")?;
            let field = source.fields.get(i).ok_or("foreign operand")?;
            code.push(format!("arg:{}", args.len()));
            args.push(Statement::Value(constant(field.value.clone())));
            for site in &field.sites {
                if !evidence.contains(site) {
                    evidence.push(site.clone());
                }
            }
        } else {
            code.push(self.0.clone());
        }
        Ok(())
    }
}

fn lower(source: &Source, terms: &[Term], keys: &[FlowKey]) -> Result<Graph, String> {
    if keys.len() != terms.len() {
        return Err("misaligned output inventory".into());
    }
    let mut g = Graph {
        requirements: vec![],
        flows: vec![],
    };
    for (key, term) in keys.iter().zip(terms) {
        let mut args = vec![];
        let mut code = vec![];
        let mut evidence = vec![];
        term.emit(source, &mut code, &mut args, &mut evidence)?;
        let Statement::Award { when, amount } = apply(&code, &args)? else {
            return Err("non-award result".into());
        };
        if evidence.is_empty() {
            evidence.clone_from(&source.evidence)
        }
        g.requirements.push(Requirement {
            obligation: key.obligation.clone(),
            when: when.clone(),
            evidence: source.evidence.clone(),
        });
        g.flows.push(Flow {
            key: key.clone(),
            when,
            amount,
            evidence,
        });
    }
    g.check_shape()?;
    Ok(g)
}

/// The teacher's minimum-cost version space. A unique description under a
/// search language is not a proof of uniqueness under the contract.
pub struct Solutions {
    pub graphs: Vec<Graph>,
}

/// Observations are local to their source versions. They constrain that
/// source's explanations, never a vocabulary for other agreements.
#[derive(Default)]
pub struct Training {
    lessons: BTreeMap<Vec<Vec<u8>>, Lesson>,
}
struct Lesson {
    keys: Vec<FlowKey>,
    trials: Vec<Trial>,
}
impl Training {
    pub fn induce(&mut self, source: Source, trials: &[Trial]) -> Result<Solutions, String> {
        let keys = trials
            .iter()
            .flat_map(|t| t.awards.keys().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        self.add(source, &keys, trials)
    }
    pub fn add(
        &mut self,
        source: Source,
        keys: &[FlowKey],
        trials: &[Trial],
    ) -> Result<Solutions, String> {
        if self.lessons.contains_key(&source.identity) {
            return Err("repeat source: merge or revoke its trials first".into());
        }
        let result = Solutions::synthesize(&source, keys, trials);
        self.lessons.insert(
            source.identity,
            Lesson {
                keys: keys.to_vec(),
                trials: trials.to_vec(),
            },
        );
        result
    }
    /// Contradicted lessons stay contradicted until their evidence is withdrawn.
    pub fn refine(&mut self, source: &Source, trial: Trial) -> Result<Solutions, String> {
        let lesson = self
            .lessons
            .get_mut(&source.identity)
            .ok_or("unknown source")?;
        if !lesson.trials.contains(&trial) {
            for k in trial.awards.keys() {
                if !lesson.keys.contains(k) {
                    lesson.keys.push(k.clone());
                }
            }
            lesson.trials.push(trial);
        }
        Solutions::synthesize(source, &lesson.keys, &lesson.trials)
    }
    pub fn revoke(&mut self, source: &Source) -> bool {
        self.lessons.remove(&source.identity).is_some()
    }
}
impl Solutions {
    pub fn synthesize(source: &Source, keys: &[FlowKey], trials: &[Trial]) -> Result<Self, String> {
        if trials.is_empty()
            || keys.is_empty()
            || trials
                .iter()
                .any(|t| t.awards.keys().any(|k| !keys.contains(k)))
        {
            return Err("missing or foreign execution labels".into());
        }
        let mut keys = keys.to_vec();
        keys.sort();
        let mut unique_keys = BTreeSet::new();
        if keys.iter().any(|k| !unique_keys.insert(k)) {
            return Err("duplicate output port".into());
        }
        if trials.iter().enumerate().any(|(i, t)| {
            trials[..i]
                .iter()
                .any(|u| u.history == t.history && u.awards != t.awards)
        }) {
            return Err("conflicting execution labels".into());
        }
        let graphs = search::solve(source, &keys, trials)?
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|v| lower(source, &v, &keys))
            .collect::<Result<Vec<_>, _>>()?;
        for g in &graphs {
            for t in trials {
                if g.evaluate(&t.history)? != t.awards {
                    return Err("synthesis failed exact joint replay".into());
                }
            }
        }
        Ok(Self { graphs })
    }
    pub fn challenge(
        &self,
        support: &[ValueExpr],
        fixed: &Bindings,
        utility: impl Fn(&Awards, &Awards) -> Q,
    ) -> Result<Option<Challenge>, String> {
        challenge(&self.graphs, support, fixed, utility)
    }
}

/// What one trial did to a version space.
pub enum Narrowing {
    /// The first trial: the space it alone admits.
    Seeded,
    /// Every program of the space pays what this trial paid.
    Confirmed,
    /// Some programs of the space pay otherwise and leave it. `before` is the space this trial
    /// met, and `admitted` says which of its programs pay what the trial paid; the survivors are
    /// exactly the minimum-cost space over every trial so far.
    Narrowed {
        before: Vec<Program>,
        admitted: Vec<bool>,
    },
    /// No program of the space pays what this trial paid. `before` is the space it met; the
    /// space now is synthesised again from the trials that refuted earlier spaces, and every
    /// program in it pays what every trial so far paid.
    Revised { before: Vec<Program> },
    /// No program of the search language pays what every trial so far paid: why. The space
    /// takes no further trial.
    Unexplained(String),
}

/// Counterexample-guided synthesis over a stream of trials (CEGIS): after each trial, the
/// minimum-cost version space over every trial seen so far.
///
/// A trial is first checked against the programs of the current space. The survivors of a
/// trial that refutes some of them are the minimum-cost space over all trials seen (they had the
/// least cost over the earlier trials, so nothing cheaper explains the larger set, and every
/// least-cost program that pays what the new trial paid was already in the space). Only a trial
/// that refutes every program sends the search back to work, and then only over the working set
/// of trials that refuted a space; a program it returns that another seen trial refutes adds that
/// trial to the working set, until every program returned pays what every seen trial paid.
pub struct VersionSpace {
    source: Source,
    keys: Vec<FlowKey>,
    working: Vec<Trial>,
    /// Distinct `(history, awards)` trials seen, with exact signed multiplicity counts
    /// (`CONSTITUTION.md` §III.4) so confirming duplicates share one `Trial` allocation and
    /// retractions/revisions update in place with zero rebuilds and zero arbitrary trial caps.
    seen: BTreeMap<Vec<u8>, (Trial, usize)>,
    /// Distinct awards observed per history key with exact multiplicity counts, enabling exact
    /// in-place contradiction recovery when a conflicting determination is retracted.
    paid: BTreeMap<Vec<u8>, Vec<(Awards, usize)>>,
    /// Keys (`trial_key`) of defining trials (seeded, narrowed, revised, or refuted a candidate in
    /// `resynthesize`) that must stay in `seen` so future `sync()` reproduces identical programs.
    defining: BTreeSet<Vec<u8>>,
    total_trials: usize,
    dirty: bool,
    graphs: Vec<Program>,
    unexplained: Option<String>,
}

fn push_q_bytes(out: &mut Vec<u8>, value: &Q) {
    let count = |n: usize| u64::try_from(n).expect("a length fits 64 bits").to_le_bytes();
    match value {
        Q::Zero => out.push(0),
        Q::Of { sign, size } => {
            out.push(match sign {
                Sign::Pos => 1,
                // classified(wire_fact): the third of a sign's three tags
                Sign::Neg => 2,
            });
            for mag in [size.numer().as_mag(), size.denom().as_mag()] {
                out.extend(count(mag.limb_len()));
                for i in 0..mag.limb_len() {
                    out.extend(mag.limb_at(i).to_le_bytes());
                }
            }
        }
    }
}

/// A history as bytes that are equal exactly where the histories are: each name with its length,
/// then its value's sign and the limbs of its numerator and denominator, each with their count.
fn history_key(history: &Bindings) -> Vec<u8> {
    let mut out = Vec::new();
    let count = |n: usize| u64::try_from(n).expect("a length fits 64 bits").to_le_bytes();
    for (name, value) in history {
        out.extend(count(name.len()));
        out.extend(name.as_bytes());
        push_q_bytes(&mut out, value);
    }
    out
}

fn trial_key(trial: &Trial) -> Vec<u8> {
    let mut out = Vec::new();
    view::encoding::Encoded::encode(trial, &mut out);
    out
}

impl VersionSpace {
    pub fn new(source: Source, keys: Vec<FlowKey>) -> Result<Self, String> {
        if keys.is_empty() {
            return Err("a version space needs at least one output port".into());
        }
        Ok(Self {
            source,
            keys,
            working: vec![],
            seen: BTreeMap::new(),
            paid: BTreeMap::new(),
            defining: BTreeSet::new(),
            total_trials: 0,
            dirty: false,
            graphs: vec![],
            unexplained: None,
        })
    }
    pub fn source(&self) -> &Source {
        &self.source
    }
    pub fn graphs(&self) -> &[Program] {
        &self.graphs
    }
    /// Hold each of its programs in the allocation `programs` holds under its digest.
    pub fn share(&mut self, programs: &mut Programs) {
        for g in &mut self.graphs {
            *g = programs.share(g);
        }
    }
    /// Total determinations absorbed (counting multiplicities identically to full replay).
    pub fn trials(&self) -> usize {
        self.total_trials
    }
    /// Number of distinct `(history, awards)` payloads retained in memory.
    pub fn distinct_trials(&self) -> usize {
        self.seen.len()
    }
    pub fn working(&self) -> usize {
        self.working.len()
    }
    pub fn unexplained(&self) -> Option<&str> {
        self.unexplained.as_deref()
    }
    fn admits(&self, g: &Graph, t: &Trial) -> Result<bool, String> {
        // A missing input refutes this candidate as a total explanation. The
        // trial then constrains the axes of every subsequent synthesis.
        if !g.ports().iter().all(|port| t.history.contains_key(*port)) {
            return Ok(false);
        }
        Ok(g.evaluate(&t.history)? == t.awards)
    }
    /// The minimum-cost space over every seen trial, synthesised from the working set.
    fn resynthesize(&mut self) -> Result<Result<Vec<Graph>, String>, String> {
        loop {
            let found = match Solutions::synthesize(&self.source, &self.keys, &self.working) {
                Ok(s) => s.graphs,
                Err(why) => return Ok(Err(why)),
            };
            let mut consistent = Vec::with_capacity(found.len());
            let mut refuting: Option<Trial> = None;
            let mut active_defining: BTreeSet<Vec<u8>> =
                self.working.iter().map(trial_key).collect();
            for g in found {
                let mut holds = true;
                for (tkey, (t, _)) in &self.seen {
                    if !self.admits(&g, t)? {
                        holds = false;
                        active_defining.insert(tkey.clone());
                        if refuting.is_none() && !self.working.contains(t) {
                            refuting = Some(t.clone());
                        }
                        break;
                    }
                }
                if holds {
                    consistent.push(g);
                }
            }
            if !consistent.is_empty() {
                self.defining = active_defining;
                return Ok(Ok(consistent));
            }
            match refuting {
                Some(t) => {
                    self.defining.insert(trial_key(&t));
                    self.working.push(t);
                }
                None => {
                    return Ok(Err(
                        "the working set's programs are refuted by trials already in it".into(),
                    ))
                }
            }
        }
    }

    fn record_multiplicity(&mut self, trial: &Trial) -> (Vec<u8>, bool) {
        let hkey = history_key(&trial.history);
        let tkey = trial_key(trial);
        self.total_trials += 1;
        match self.seen.get_mut(&tkey) {
            Some((_, count)) => *count += 1,
            None => {
                self.seen.insert(tkey, (trial.clone(), 1));
            }
        }
        let entries = self.paid.entry(hkey.clone()).or_default();
        if let Some((_, count)) = entries.iter_mut().find(|(a, _)| a == &trial.awards) {
            *count += 1;
        } else {
            entries.push((trial.awards.clone(), 1));
        }
        let conflict = entries.len() > 1;
        (hkey, conflict)
    }

    /// Record a trial when the space has deferred edits pending (`sync` will resynthesize once).
    pub fn observe_deferred(&mut self, trial: Trial) -> Result<(), String> {
        if trial.awards.keys().any(|k| !self.keys.contains(k)) {
            return Err("foreign execution label".into());
        }
        self.record_multiplicity(&trial);
        self.dirty = true;
        Ok(())
    }

    /// Retract one occurrence of `trial` in place without resynthesizing yet; call [`Self::sync`]
    /// at the batch boundary.
    pub fn retract_deferred(&mut self, trial: &Trial) -> bool {
        let tkey = trial_key(trial);
        let removed_distinct = match self.seen.get_mut(&tkey) {
            Some((_, count)) if *count > 1 => {
                *count -= 1;
                false
            }
            Some(_) => {
                self.seen.remove(&tkey);
                true
            }
            None => return false,
        };
        if self.total_trials > 0 {
            self.total_trials -= 1;
        }
        let hkey = history_key(&trial.history);
        if let Some(entries) = self.paid.get_mut(&hkey) {
            if let Some(pos) = entries.iter().position(|(a, _)| a == &trial.awards) {
                if entries[pos].1 > 1 {
                    entries[pos].1 -= 1;
                } else {
                    entries.remove(pos);
                }
            }
            if entries.is_empty() {
                self.paid.remove(&hkey);
            }
        }
        if removed_distinct {
            self.defining.remove(&tkey);
            self.working.retain(|w| w != trial);
        }
        self.dirty = true;
        true
    }

    /// Under `evict_ended`, drop a purely confirming `Trial` payload once its ended listing is
    /// purged: keeps every defining, working, or conflicting trial in `seen` and preserves exact
    /// `total_trials` so future `sync()` reproduces identical programs while bounding memory.
    pub fn absorb_confirming(&mut self, trial: &Trial) -> bool {
        if self.dirty || self.unexplained.is_some() || self.graphs.is_empty() {
            return false;
        }
        let tkey = trial_key(trial);
        if self.defining.contains(&tkey) || self.working.contains(trial) {
            return false;
        }
        let hkey = history_key(&trial.history);
        if self.paid.get(&hkey).is_some_and(|entries| entries.len() > 1) {
            return false;
        }
        let removed = match self.seen.get_mut(&tkey) {
            Some((_, count)) if *count > 1 => {
                *count -= 1;
                false
            }
            Some(_) => {
                self.seen.remove(&tkey);
                true
            }
            None => return false,
        };
        if let Some(entries) = self.paid.get_mut(&hkey) {
            if let Some(pos) = entries.iter().position(|(a, _)| a == &trial.awards) {
                if entries[pos].1 > 1 {
                    entries[pos].1 -= 1;
                } else {
                    entries.remove(pos);
                }
            }
            if entries.is_empty() {
                self.paid.remove(&hkey);
            }
        }
        removed
    }

    /// Update the version space's literal/document [`Source`] in place; call [`Self::sync`] to
    /// re-evaluate existing trials against the new source without needing `Construction.trials`.
    pub fn set_source_deferred(&mut self, source: Source) -> bool {
        if self.source == source {
            return false;
        }
        self.source = source;
        self.dirty = true;
        true
    }

    /// Reconcile any deferred retractions, observations, or source updates in one in-place pass.
    /// Returns `true` if `graphs` or `unexplained` changed.
    pub fn sync(&mut self) -> Result<bool, String> {
        if !self.dirty {
            return Ok(false);
        }
        self.dirty = false;
        let before_graphs = self.graphs.clone();
        let before_unexplained = self.unexplained.clone();
        if self.total_trials == 0 {
            self.working.clear();
            self.graphs.clear();
            self.unexplained = None;
            return Ok(self.graphs != before_graphs || self.unexplained != before_unexplained);
        }
        if self.paid.values().any(|entries| entries.len() > 1) {
            self.graphs.clear();
            self.unexplained = Some("two trials with one history paid differently".to_owned());
            return Ok(self.graphs != before_graphs || self.unexplained != before_unexplained);
        }
        self.unexplained = None;
        self.working.retain(|t| self.seen.contains_key(&trial_key(t)));
        if self.working.is_empty() {
            if let Some((first, _)) = self.seen.values().next() {
                self.working.push(first.clone());
            }
        }
        match self.resynthesize()? {
            Ok(graphs) => {
                self.graphs = graphs.into_iter().map(Program::new).collect();
            }
            Err(why) => {
                self.graphs.clear();
                self.unexplained = Some(why);
            }
        }
        Ok(self.graphs != before_graphs || self.unexplained != before_unexplained)
    }

    /// Retract one occurrence of `trial` in place and immediately resynchronize.
    pub fn retract(&mut self, trial: &Trial) -> Result<bool, String> {
        if !self.retract_deferred(trial) {
            return Ok(false);
        }
        self.sync()
    }

    /// Replace the source in place and immediately resynchronize against all held trials.
    pub fn resource(&mut self, source: Source) -> Result<bool, String> {
        if !self.set_source_deferred(source) {
            return Ok(false);
        }
        self.sync()
    }

    pub fn observe(&mut self, trial: Trial) -> Result<Narrowing, String> {
        if trial.awards.keys().any(|k| !self.keys.contains(k)) {
            return Err("foreign execution label".into());
        }
        if self.dirty {
            let _ = self.sync()?;
        }
        let was_empty = self.total_trials == 0;
        let (_, conflict) = self.record_multiplicity(&trial);
        if let Some(why) = &self.unexplained {
            return Ok(Narrowing::Unexplained(why.clone()));
        }
        if conflict {
            let why = "two trials with one history paid differently".to_owned();
            self.graphs.clear();
            self.unexplained = Some(why.clone());
            return Ok(Narrowing::Unexplained(why));
        }
        if was_empty {
            self.defining.insert(trial_key(&trial));
            self.working.push(trial);
            return Ok(match self.resynthesize()? {
                Ok(graphs) => {
                    self.graphs = graphs.into_iter().map(Program::new).collect();
                    Narrowing::Seeded
                }
                Err(why) => {
                    self.unexplained = Some(why.clone());
                    Narrowing::Unexplained(why)
                }
            });
        }
        let mut admitted = Vec::with_capacity(self.graphs.len());
        for g in &self.graphs {
            admitted.push(self.admits(g, &trial)?);
        }
        if admitted.iter().all(|&a| a) {
            return Ok(Narrowing::Confirmed);
        }
        let before = self.graphs.clone();
        if admitted.iter().any(|&a| a) {
            self.defining.insert(trial_key(&trial));
            self.graphs = before
                .iter()
                .zip(&admitted)
                .filter(|(_, &a)| a)
                .map(|(g, _)| g.clone())
                .collect();
            return Ok(Narrowing::Narrowed { before, admitted });
        }
        self.defining.insert(trial_key(&trial));
        self.working.push(trial);
        Ok(match self.resynthesize()? {
            Ok(graphs) => {
                self.graphs = graphs.into_iter().map(Program::new).collect();
                Narrowing::Revised { before }
            }
            Err(why) => {
                self.graphs.clear();
                self.unexplained = Some(why.clone());
                Narrowing::Unexplained(why)
            }
        })
    }
}

/// An inquiry, not a training target. The caller values each difference
/// on the very same history.
pub struct Challenge {
    pub history: Bindings,
    pub effects: Vec<Awards>,
    pub value: Q,
    /// Distinct observable vectors, not a count of syntactic derivations.
    pub separated: usize,
}
pub fn challenge(
    graphs: &[Graph],
    support: &[ValueExpr],
    fixed: &Bindings,
    utility: impl Fn(&Awards, &Awards) -> Q,
) -> Result<Option<Challenge>, String> {
    rank_questions(graphs, support, fixed, |_, effects| {
        let mut unique: Vec<&Awards> = Vec::new();
        let mut value = Q::zero();
        for a in effects {
            if unique.contains(&a) {
                continue;
            }
            for &b in &unique {
                value = value.max(&utility(a, b)).max(&utility(b, a));
            }
            unique.push(a);
        }
        Ok(value)
    })
}
/// Rank feasible distinguishing histories by the consuming caller's value
/// of the whole experiment (including acquisition and delayed execution),
/// not by a product of independent semantic probabilities. Each alternative
/// remains in caller order for correspondence with its external joint law.
/// This compares the witnesses generated; it is not a supremum over prices.
pub fn rank_questions(
    graphs: &[Graph],
    support: &[ValueExpr],
    fixed: &Bindings,
    mut score: impl FnMut(&Bindings, &[Awards]) -> Result<Q, String>,
) -> Result<Option<Challenge>, String> {
    if graphs.is_empty() {
        return Err("empty query population".into());
    }
    if !support.is_empty() && super::separate::witness(support, fixed)?.is_none() {
        return Err("infeasible question domain".into());
    }
    let mut best: Option<Challenge> = None;
    let mut consider = |mut history: Bindings| -> Result<(), String> {
        for x in graphs {
            x.fill(&mut history)
        }
        let effects = graphs
            .iter()
            .map(|g| g.evaluate(&history))
            .collect::<Result<Vec<_>, _>>()?;
        let mut groups = vec![];
        for a in &effects {
            if !groups.contains(&a) {
                groups.push(a)
            }
        }
        // classified(wire_fact): a distinguishing history requires at least two distinct outcomes
        if groups.len() < 2 {
            return Ok(());
        }
        let separated = groups.len();
        let value = score(&history, &effects)?;
        if best.as_ref().is_none_or(|old| {
            value.compare(&old.value) == Cmp::Greater
                || value == old.value && separated > old.separated
        }) {
            best = Some(Challenge {
                history,
                effects,
                value,
                separated,
            })
        }
        Ok(())
    };
    // One common refinement of all affine breakpoints including singleton
    // ties. Do not solve the same inequalities once per pair of parses.
    let mut probes = support
        .iter()
        .cloned()
        .map(Statement::Predicate)
        .collect::<Vec<_>>();
    for g in graphs {
        for f in &g.flows {
            probes.push(Statement::Award {
                when: f.when.clone(),
                amount: f.amount.clone(),
            });
        }
        for r in &g.requirements {
            probes.push(Statement::Predicate(r.when.clone()));
        }
    }
    let ports = probes
        .iter()
        .flat_map(Statement::inputs)
        .filter(|k| !fixed.contains_key(*k))
        .collect::<BTreeSet<_>>();
    if ports.len() == 1 {
        let port = *ports.first().expect("one port");
        for cell in super::cells::distinguish(&probes, port, fixed)? {
            if cell.outcomes[..support.len()]
                .iter()
                .all(|v| v.as_ref() == Some(&Q::one()))
            {
                let mut h = fixed.clone();
                h.insert(port.to_owned(), cell.input);
                consider(h)?;
            }
        }
    } else {
        for (i, g) in graphs.iter().enumerate() {
            for h in &graphs[..i] {
                if let Some(w) = g.separate(h, support, fixed)? {
                    consider(w.history)?;
                }
            }
        }
    }
    Ok(best)
}

#[path = "root/synthesis.rs"]
mod root;

#[cfg(test)]
mod in_place_tests {
    use super::*;
    use crate::corpus::Document;
    use crate::source_text::SourceText;
    use exact::name::{Scoped, Source as NameSource};
    use exact::schema::SourceVersion;
    use view::source::sha256_digest;

    fn make_source(name: &str, text: &str) -> Source {
        let bytes = text.as_bytes().to_vec();
        let version = SourceVersion {
            source: NameSource::of(Scoped::of(b"test source", name.as_bytes())),
            digest: sha256_digest(&bytes),
        };
        let doc = Document::of(version, bytes.into()).expect("document");
        let st = SourceText::read(&doc).expect("source text");
        Source::read(&[&st]).expect("read source")
    }

    #[test]
    fn in_place_version_space_deduplicates_multiplicities_retracts_conflicts_and_resources() {
        let key = FlowKey {
            obligation: "winner".to_owned(),
            asset: (b"asset".to_vec(), b"USD".to_vec()),
            observation: super::super::Clock::Event("obs".to_owned()),
            due: super::super::Clock::Event("settle".to_owned()),
        };
        let src_wide = make_source("rules-v1", "Pay $1 if value >= 100 else $0.");
        let mut space = VersionSpace::new(src_wide, vec![key.clone()]).expect("space");

        let mk_trial = |x: u64, pay: u64| Trial {
            history: BTreeMap::from([("x".to_owned(), Q::from_u64(x))]),
            awards: BTreeMap::from([(key.clone(), Q::from_u64(pay))]),
        };

        let t_win = mk_trial(150, 1);
        let t_lose = mk_trial(50, 0);
        assert!(matches!(space.observe(t_win.clone()).unwrap(), Narrowing::Seeded));
        assert!(space.unexplained().is_none());
        assert!(!space.graphs().is_empty());
        let _ = space.observe(t_lose.clone()).unwrap();
        assert!(space.unexplained().is_none());
        assert!(!space.graphs().is_empty());

        // 50 repeated confirming trials share 2 distinct payloads (zero unbounded growth, zero 4-trial cap).
        for _ in 0..50 {
            assert!(matches!(space.observe(t_win.clone()).unwrap(), Narrowing::Confirmed));
        }
        assert_eq!(space.trials(), 52);
        assert_eq!(space.distinct_trials(), 2);

        // Adversarial: observing a contradictory award for the same history marks Unexplained.
        let t_bad = mk_trial(150, 0);
        assert!(matches!(space.observe(t_bad.clone()).unwrap(), Narrowing::Unexplained(_)));
        assert!(space.unexplained().is_some());
        assert!(space.graphs().is_empty());

        // In-place retraction of the conflicting trial restores consistency cleanly without rebuild().
        assert!(space.retract(&t_bad).unwrap());
        assert!(space.unexplained().is_none());
        assert!(!space.graphs().is_empty());
        assert_eq!(space.trials(), 52);

        // In-place resource() narrows literals without dropping absorbed trial multiplicities.
        let src_narrow = make_source("rules-v2", "Pay $1 when threshold 100 is met.");
        let _ = space.resource(src_narrow).unwrap();
        assert_eq!(space.trials(), 52);
        assert!(space.unexplained().is_none());
        assert!(!space.graphs().is_empty());
    }

    #[test]
    fn synthesis_search_quotients_constant_gauge_without_cartesian_blowup() {
        // Dense governing rulebook with 25 overlapping rational/dollar/percent constants across 3
        // output ports: before quotienting Ground by value, (|activations| x |amounts|)^3 exploded
        // into millions of algebraically identical constant-gauge terms (210 s / 32 GB OOM).
        let text = "Schedule 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 \
                    Payouts $0 $1 $2 $3 $4 $5 $6 $7 $8 $9 $10 50% 100% 200% threshold 100.";
        let src = make_source("dense-rules", text);
        let mk_key = |name: &str| FlowKey {
            obligation: name.to_owned(),
            asset: (b"asset".to_vec(), b"USD".to_vec()),
            observation: super::super::Clock::Event("obs".to_owned()),
            due: super::super::Clock::Event("settle".to_owned()),
        };
        let keys = vec![mk_key("leg-a"), mk_key("leg-b"), mk_key("leg-c")];
        let trials = vec![
            Trial {
                history: BTreeMap::from([("x".to_owned(), Q::from_u64(150))]),
                awards: BTreeMap::from([
                    (keys[0].clone(), Q::from_u64(10)),
                    (keys[1].clone(), Q::from_u64(5)),
                    (keys[2].clone(), Q::from_u64(2)),
                ]),
            },
            Trial {
                history: BTreeMap::from([("x".to_owned(), Q::from_u64(50))]),
                awards: BTreeMap::from([
                    (keys[0].clone(), Q::zero()),
                    (keys[1].clone(), Q::zero()),
                    (keys[2].clone(), Q::zero()),
                ]),
            },
        ];
        let started = std::time::Instant::now();
        let sol = Solutions::synthesize(&src, &keys, &trials).expect("synthesize");
        let elapsed_ms = started.elapsed().as_millis();
        assert!(!sol.graphs.is_empty());
        assert!(
            sol.graphs.len() <= 64,
            "constant gauge must stay quotiented, got {} graphs",
            sol.graphs.len()
        );
        assert!(
            elapsed_ms < 2000,
            "dense constant-gauge synthesis must finish quickly, took {elapsed_ms} ms"
        );
        for g in &sol.graphs {
            for t in &trials {
                assert!(g.evaluate(&t.history).expect("eval") == t.awards);
            }
        }
    }
}


