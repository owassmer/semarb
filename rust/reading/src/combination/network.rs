//! A sharing index for the public incidence relation, not a second ledger.
//! Retained claims, even the discarded members of a rank slice, depend on their
//! original markets and amendments. An exercise of discretion on a child is a
//! single event across all of its uses. No scenario cross-product is allocated.
use super::circuit::Field;
use super::selection::{Collection, Declaration, Leg};
use super::terms::{Parameters, Program};
use super::timeline::{Cut, History, Mandate, Revision, RevisionWindow};
use crate::corpus::{Closure, Corpus, Rulebook};
use crate::source_text::SourceText;
use exact::name::{Agreement, Scoped};
use exact::schema::SourceVersion;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use view::{Key, View};

/// Source-linked input prefix for the exact consumer. Claim IDs are scoped
/// by registry, not by spelling. A fact or an award belongs to the parent.
pub enum Binding<'a> {
    Determined(&'a Leg),
    Selected(&'a Leg),
    /// Holder-specific cost basis belongs to settlement accounting only.
    Consideration {
        parent: &'a Key,
        term: usize,
    },
    External {
        parent: &'a Key,
        term: usize,
        name: &'a str,
    },
}

/// One factored slice. A competing mandate is an alternative to this
/// image, not an additional requirement in it. No cartesian expansion.
pub struct Support<'a> {
    pub governing: Vec<&'a Revision<Mandate>>,
    pub constituents: BTreeMap<&'a Key, Vec<&'a Revision>>,
    pub window: RevisionWindow,
}

pub struct Instance {
    declaration: Declaration,
    program: Arc<Program>,
    versions: Vec<SourceVersion>,
}
impl Instance {
    pub fn declaration(&self) -> &Declaration {
        &self.declaration
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn versions(&self) -> &[SourceVersion] {
        &self.versions
    }
    pub fn inputs(&self) -> impl Iterator<Item = Binding<'_>> {
        let d = &self.declaration;
        self.program
            .circuit
            .inputs()
            .iter()
            .map(|port| match port.field {
                Field::Determined(i) => Binding::Determined(&d.legs[i]),
                Field::Selected(i) => Binding::Selected(&d.legs[i]),
                Field::Amount(term)
                    if self.program.facts[&term] == "holder-consideration-ex-fees" =>
                {
                    Binding::Consideration {
                        parent: &d.parent,
                        term,
                    }
                }
                Field::Fact(term) | Field::Amount(term) => Binding::External {
                    parent: &d.parent,
                    term,
                    name: &self.program.facts[&term],
                },
            })
    }
    /// Keep both equality cases at an independently established expiration
    /// boundary. No subjective score selects one. No bound is manufactured if
    /// the source never specified the before/after rule.
    pub fn correction_windows(&self, expiration_ns: u64) -> Result<[RevisionWindow; 2], String> {
        self.program
            .correction_cut
            .as_ref()
            .ok_or("correction boundary not established")?;
        Ok([
            RevisionWindow::Before(expiration_ns),
            RevisionWindow::Through(expiration_ns),
        ])
    }
    /// One revision factor per underlying market. Opposite selections and
    /// repeated references read the *same* version, not separate draws. Status
    /// is preserved; a review or void is never a synthetic zero.
    fn observations<'h>(
        &self,
        history: &'h History,
        cut: Cut,
        window: RevisionWindow,
    ) -> Result<BTreeMap<&Key, Vec<&'h Revision>>, String> {
        let mut evidence = BTreeMap::new();
        for leg in &self.declaration.legs {
            if let std::collections::btree_map::Entry::Vacant(e) = evidence.entry(&leg.market) {
                e.insert(history.at(&leg.market, cut, window)?);
            }
        }
        Ok(evidence)
    }
    /// Resolve the governing version at the requested legal time, independently
    /// of the constituent fixing dates. Competing versions stay separate; the
    /// caller must send every alternative through its own bound image.
    pub fn governing<'h>(
        &self,
        mandates: &'h History<Mandate>,
        issued_on: super::authority::Day,
        cut: Cut,
    ) -> Result<Vec<&'h Revision<Mandate>>, String> {
        if self.program.excludes_issue_on(issued_on)? {
            return Err("issue predates terms".into());
        }
        let rows = mandates.at(&self.declaration.parent, cut, RevisionWindow::Continuing)?;
        let root = &self.program.root;
        if !rows
            .iter()
            .any(|r| matches!(&r.status,Mandate::Governs(v) if v==root))
        {
            return Err("program not in force at this cut".into());
        }
        Ok(rows)
    }
    /// Join the governing lineage and every oriented use at one exclusive
    /// evidence cut. For a cited freeze the supplied expiration date must
    /// be bound; both tie conventions use a *single shared* boundary. For
    /// other criteria the caller supplies the window evidenced externally.
    pub fn support_at<'a>(
        &'a self,
        mandates: &'a History<Mandate>,
        history: &'a History,
        issued_on: super::authority::Day,
        cut: Cut,
        rule: CorrectionBasis,
    ) -> Result<Vec<Support<'a>>, String> {
        let governing = self.governing(mandates, issued_on, cut)?;
        let windows = match (&self.program.correction_cut, rule) {
            (Some(_), CorrectionBasis::Expiration(ns)) => self.correction_windows(ns)?.to_vec(),
            (None, CorrectionBasis::Governing(window)) => vec![window],
            (None, CorrectionBasis::Expiration(_)) | (Some(_), CorrectionBasis::Governing(_)) => {
                return Err("correction basis disagrees with criterion".into())
            }
        };
        windows
            .into_iter()
            .map(|window| {
                Ok(Support {
                    governing: governing.clone(),
                    constituents: self.observations(history, cut, window)?,
                    window,
                })
            })
            .collect()
    }
    /// Resolve inherited governing terms on the same public view. No account
    /// history or private cash fields enter the dependency graph.
    pub fn from_view(
        view: &View,
        corpus: &Corpus,
        issue: Declaration,
        program: Arc<Program>,
        collection: Option<&Collection>,
    ) -> Result<Self, String> {
        let names = std::iter::once(&issue.parent).chain(issue.legs.iter().map(|l| &l.market));
        let mut books = Vec::new();
        for (registry, code) in names {
            let market = Agreement::of(Scoped::of(registry, code));
            let book = Rulebook::listing(view, &market).ok_or("missing public declaration")?;
            if !book.listing.obligations.is_empty() {
                return Err("component acquisition incomplete".into());
            }
            books.push(book);
        }
        let closure = corpus
            .close_listings(view, &books)
            .map_err(|e| e.to_string())?;
        Self::bind(issue, program, collection, &closure)
    }
    /// Bind a shared code image to a particular declaration and its cited
    /// immutable scope. Validate every passage before installing any edge.
    pub fn bind(
        issue: Declaration,
        program: Arc<Program>,
        collection: Option<&Collection>,
        scope: &Closure<'_>,
    ) -> Result<Self, String> {
        issue.validate()?;
        if program.parameters
            != (Parameters {
                arity: issue.legs.len(),
                misses: issue.misses,
            })
        {
            return Err("wrong program specialization".into());
        }
        if !scope.owed.is_empty() || !scope.unread.is_empty() || !scope.disputed.is_empty() {
            return Err("governing closure incomplete or disputed".into());
        }
        match (collection, &issue.collection) {
            (Some(c), Some(_)) => {
                c.bind(&issue)?;
                scope.document(&c.source).map_err(|e| e.to_string())?;
            }
            (None, None) => {}
            _ => return Err("collection authority mismatch".into()),
        }
        scope.document(&program.root).map_err(|e| e.to_string())?;
        let mut sources = BTreeMap::new();
        let mut layers = BTreeMap::new();
        for d in &scope.documents {
            let name = view::scoped_key(d.version().source.id());
            if sources
                .insert(name.clone(), d.version().clone())
                .is_some_and(|v| v != *d.version())
            {
                return Err("competing document versions".into());
            }
            layers.insert(name, SourceText::read(d).map_err(|e| e.to_string())?);
        }
        if sources.is_empty() {
            return Err("empty governing scope".into());
        }
        for site in program
            .provenance
            .iter()
            .map(|(s, _)| s)
            .chain(&program.evidence)
            .chain(program.dates.iter().flat_map(|e| [&e.site, &e.date]))
            .chain(
                program
                    .branches
                    .iter()
                    .flat_map(|c| std::iter::once(&c.site).chain(c.timing.iter().map(|t| &t.site))),
            )
        {
            let key = view::scoped_key(site.original().version.source.id());
            let source = layers.get(&key).ok_or("foreign provision")?;
            if source
                .text_at(site)
                .map_err(|e| e.to_string())?
                .trim()
                .is_empty()
            {
                return Err("empty provision".into());
            }
        }
        for port in program.circuit.inputs() {
            match port.field {
                Field::Determined(i) | Field::Selected(i) => {
                    issue.legs.get(i).ok_or("foreign leg binding")?;
                }
                Field::Fact(i) | Field::Amount(i) => {
                    program.facts.get(&i).ok_or("unknown public fact")?;
                }
            }
        }
        let name = view::scoped_key(issue.source.source.id());
        if sources
            .insert(name, issue.source.clone())
            .is_some_and(|v| v != issue.source)
        {
            return Err("declaration differs from cited revision".into());
        }
        Ok(Self {
            declaration: issue,
            program,
            versions: sources.into_values().collect(),
        })
    }
}

#[derive(Clone, Copy)]
pub enum CorrectionBasis {
    Expiration(u64),
    Governing(RevisionWindow),
}

#[derive(Default)]
pub struct Network {
    instances: BTreeMap<Key, Instance>,
    used_by: BTreeMap<Key, BTreeSet<Key>>,
    reads: BTreeMap<Key, BTreeSet<Key>>,
}

fn detach(index: &mut BTreeMap<Key, BTreeSet<Key>>, name: &Key, user: &Key) {
    if let Some(entries) = index.get_mut(name) {
        entries.remove(user);
        if entries.is_empty() {
            index.remove(name);
        }
    }
}

impl Network {
    pub fn get(&self, key: &Key) -> Option<&Instance> {
        self.instances.get(key)
    }
    fn closure(&self, roots: impl IntoIterator<Item = Key>) -> BTreeSet<Key> {
        let mut seen = BTreeSet::new();
        let mut stack: Vec<_> = roots.into_iter().collect();
        while let Some(x) = stack.pop() {
            if seen.insert(x.clone()) {
                if let Some(usages) = self.used_by.get(&x) {
                    stack.extend(usages.iter().cloned());
                }
            }
        }
        seen
    }
    pub fn changed(&self, child: &Key) -> BTreeSet<Key> {
        self.closure(self.used_by.get(child).into_iter().flatten().cloned())
    }
    pub fn changed_source(&self, source: &Key) -> BTreeSet<Key> {
        self.closure(self.reads.get(source).into_iter().flatten().cloned())
    }
    pub fn install(&mut self, instance: Instance) -> Result<BTreeSet<Key>, String> {
        let key = instance.declaration.parent.clone();
        let affected = self.closure([key.clone()]);
        if instance
            .declaration
            .legs
            .iter()
            .any(|leg| affected.contains(&leg.market))
        {
            return Err("circular settlement dependency".into());
        }
        if self.instances.contains_key(&key) {
            return Err("withdraw superseded evidence before replacing a bound claim".into());
        }
        for leg in &instance.declaration.legs {
            self.used_by
                .entry(leg.market.clone())
                .or_default()
                .insert(key.clone());
        }
        for v in &instance.versions {
            self.reads
                .entry(view::scoped_key(v.source.id()))
                .or_default()
                .insert(key.clone());
        }
        self.instances.insert(key, instance);
        Ok(affected)
    }
    fn unlink(&mut self, key: &Key) {
        if let Some(old) = self.instances.remove(key) {
            for leg in old.declaration.legs {
                detach(&mut self.used_by, &leg.market, key);
            }
            for v in old.versions {
                detach(&mut self.reads, &view::scoped_key(v.source.id()), key);
            }
        }
    }
    /// Withdrawing a governing version removes all its transitive uses. None
    /// can silently become a fresh, unconstrained leaf in a parent program.
    pub fn withdraw(&mut self, version: &SourceVersion) -> BTreeSet<Key> {
        let id = view::scoped_key(version.source.id());
        let direct = self
            .reads
            .get(&id)
            .into_iter()
            .flatten()
            .filter(|key| self.instances[*key].versions.contains(version));
        let affected = self.closure(direct.cloned());
        for k in &affected {
            self.unlink(k);
        }
        affected
    }
}
