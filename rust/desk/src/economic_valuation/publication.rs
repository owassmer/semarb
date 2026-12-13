//! Cold public projection from the same retained receipts as the advancing
//! subscriber. Nothing here sees a private account or an eventual label.
use super::{Corpus, Index};
use exact::{
    name::{Agreement, Scoped},
    num::{Mag, Q},
};
use intake::forecast::SourceVersion;
use reading::formula::{
    cells,
    image::{self, VersionSpace},
    Bindings, Statement,
};
use reading::{
    corpus::Rulebook,
    governing::{self, Input},
};
use std::{
    cell::{OnceCell, RefCell},
    collections::BTreeMap,
    sync::Arc,
};
use view::{
    release::{Observation, Series},
    scoped_key, Key, View,
};

#[derive(Clone, PartialEq, Eq)]
pub struct Publication {
    pub seq: u64,
    pub sha256: [u8; 32],
    pub ordinary: Vec<Vec<Q>>,
    pub sources: Vec<SourceVersion>,
}
fn receipt(v: &exact::schema::SourceVersion, seq: u64) -> Result<SourceVersion, String> {
    let (registry, code) = scoped_key(v.source.id());
    Ok(SourceVersion {
        registry,
        code,
        seq,
        sha256: v
            .digest
            .bytes()
            .try_into()
            .map_err(|_| "invalid document digest")?,
    })
}
#[derive(Default)]
struct Reports {
    rows: BTreeMap<Series, Vec<Arc<Observation>>>,
    revisions: Index,
}
impl Reports {
    fn read(view: &View) -> Result<Self, String> {
        let mut reports = Self::default();
        for line in view.source_lineages().values() {
            for rev in &line.revisions {
                let Some(body) = &rev.body else { continue };
                if rev.version.source.id().registry() != b"url" {
                    continue;
                }
                let mut event = body.clone().into_event();
                if let view::Event::SourceServed {
                    published_at,
                    supersedes,
                    ..
                } = &mut event
                {
                    published_at.clone_from(&rev.published_at);
                    supersedes.clone_from(&rev.supersedes);
                }
                let release =
                    intake::fold::decode_publication(&event, rev.observed_cut, rev.observed_at)?;
                if let Some(b) = release.bulletin {
                    reports.revisions.observe(&b);
                }
                for row in release.observations {
                    let row = Arc::new(row);
                    for s in row.series_keys() {
                        reports.rows.entry(s.clone()).or_default().push(row.clone());
                    }
                }
            }
        }
        if reports.revisions.faults().next().is_some() {
            return Err("unresolved publication correspondence".into());
        }
        Ok(reports)
    }
}
/// Native order is exactly caller order (including repeated uses). Absence
/// of an entitlement does not establish a zero. A contested source, multiple
/// clocks, or a remaining economic alternative precludes a point projection.
pub fn publication(view: &View, claims: &[Key]) -> Result<Option<Publication>, String> {
    Publications::new(view).project(claims)
}

/// Cited joint native payouts, before observing a fixing. No publication
/// clock or authority to eliminate exceptional outcomes is implicit here.
#[derive(Clone, PartialEq, Eq)]
pub struct Ordinary {
    pub rows: Vec<Vec<Q>>,
    pub sources: Vec<SourceVersion>,
}

fn canonical_sources(sources: &mut Vec<SourceVersion>, cut: u64) -> Result<(), String> {
    sources.sort_by(|a, b| {
        (a.seq, &a.registry, &a.code, a.sha256).cmp(&(b.seq, &b.registry, &b.code, b.sha256))
    });
    sources.dedup();
    if sources.is_empty() || sources.iter().any(|x| x.seq >= cut) {
        return Err("empty or future authority".into());
    }
    Ok(())
}

type Declared = Result<Option<Arc<Declaration>>, String>;
struct Declaration {
    sources: Vec<SourceVersion>,
    meaning: governing::Meaning,
}
type Cached = Result<Option<Arc<Projection>>, String>;
/// One immutable evidence prefix. The view borrow prevents stale reuse;
/// repeated claims, mirrored uses and overlapping portfolios do not re-read
/// the same receipts or recompile the same clause. No process-global cache.
pub struct Publications<'a> {
    view: &'a View,
    reports: OnceCell<Result<Reports, String>>,
    claims: RefCell<BTreeMap<Key, Cached>>,
    declarations: RefCell<BTreeMap<Key, Declared>>,
    corpus: RefCell<Corpus>,
}
struct Projection {
    sources: Vec<SourceVersion>,
    observations: Vec<SourceVersion>,
    declaration: Arc<Declaration>,
    facts: Bindings,
}
impl<'a> Publications<'a> {
    pub fn new(view: &'a View) -> Self {
        Self {
            view,
            reports: OnceCell::new(),
            claims: RefCell::new(BTreeMap::new()),
            declarations: RefCell::new(BTreeMap::new()),
            corpus: RefCell::new(Corpus::default()),
        }
    }
    fn declaration(&self, key: &Key) -> Declared {
        self.declarations
            .borrow_mut()
            .entry(key.clone())
            .or_insert_with(|| self.compile(key))
            .clone()
    }
    fn compile(&self, key: &Key) -> Declared {
        let view = self.view;
        if view.payout_fixes().contains_key(key) {
            return Ok(None);
        }
        let a = Agreement::of(Scoped::of(&key.0, &key.1));
        let Some(book) = Rulebook::listing(view, &a) else {
            return Ok(None);
        };
        let mut corpus = self.corpus.borrow_mut();
        let mut documents = vec![];
        let closure = book.close(&corpus);
        for source in closure.served {
            if closure
                .documents
                .iter()
                .any(|d| d.version() == &source.version)
            {
                continue;
            }
            if let Some(d) = view.retained_governing_document(&source.version) {
                documents.push(
                    reading::corpus::Document::of(source.version, Arc::from(d.bytes()))
                        .map_err(|e| e.to_string())?,
                );
            }
        }
        for d in documents {
            corpus.receive(d);
        }
        let scope = book.close(&corpus);
        if !scope.owed.is_empty() || !scope.disputed.is_empty() {
            return Ok(None);
        }
        let Ok(m) = governing::declaration(&book, &scope) else {
            return Ok(None);
        };
        let mut sources = vec![];
        for doc in &scope.documents {
            let v = doc.version();
            let hash = v.digest.bytes().try_into().map_err(|_| "source digest")?;
            let seq = book
                .listing
                .records
                .iter()
                .filter_map(|m| match m {
                    Mag::Small { value }
                        if view.has_inline_source_receipt(&v.source, &hash, *value) =>
                    {
                        Some(*value)
                    }
                    Mag::Small { .. } | Mag::Wide { .. } => None,
                })
                .chain(
                    scope
                        .served
                        .iter()
                        .filter(|s| s.version == *v)
                        .filter_map(|s| match &s.record {
                            Mag::Small { value } => Some(*value),
                            Mag::Wide { .. } => None,
                        }),
                )
                .min()
                .ok_or("source without receipt")?;
            sources.push(receipt(v, seq)?);
        }
        Ok(Some(Arc::new(Declaration {
            sources,
            meaning: m,
        })))
    }
    fn read(&self, key: &Key) -> Cached {
        let view = self.view;
        let Some(declaration) = self.declaration(key)? else {
            return Ok(None);
        };
        let m = &declaration.meaning;
        let Some(series) = m.basis.series.as_ref() else {
            return Ok(None);
        };
        let mut sources = declaration.sources.clone();
        let mut scale = Bindings::new();
        if m.basis
            .inputs
            .values()
            .any(|k| matches!(k, Input::UnitAmount))
        {
            let Some(full) = self.scale(key, &mut sources)? else {
                return Ok(None);
            };
            for (port, role) in &m.basis.inputs {
                if *role == Input::UnitAmount {
                    scale.insert(port.clone(), full.clone());
                }
            }
        }
        let reports = self
            .reports
            .get_or_init(|| Reports::read(view))
            .as_ref()
            .map_err(Clone::clone)?;
        let mut observations = vec![];
        let Some(rows) = reports.rows.get(series) else {
            return Ok(None);
        };
        let mut prior = None;
        for o in rows {
            let v = &o.value.version;
            let Some(line) = view.source_lineage(&v.source) else {
                return Err("missing source lineage".into());
            };
            if line.has_conflict()
                || line.unavailable.is_some()
                || line.active().is_none_or(|r| &r.version != v)
                || o.official != Some(true)
                || !reports
                    .revisions
                    .challenges(o, m.basis.latest_expiration.as_ref())
                    .is_empty()
            {
                return Ok(None);
            }
            if let Some(t) = &m.basis.latest_expiration {
                if o.published_at
                    .as_ref()
                    .is_some_and(|p| !p.ends_at_or_before(t))
                {
                    return Ok(None);
                }
            }
            let mut facts = m.basis.report(o)?;
            facts.extend(scale.clone());
            if prior.as_ref().is_some_and(|f| f != &facts) {
                return Ok(None);
            }
            prior = Some(facts);
            observations.push(receipt(v, o.seq)?);
        }
        Ok(Some(Arc::new(Projection {
            sources,
            observations,
            declaration,
            facts: prior.ok_or("no observation")?,
        })))
    }
    fn scale(&self, key: &Key, sources: &mut Vec<SourceVersion>) -> Result<Option<Q>, String> {
        let v = self.view;
        let listing = v
            .listing(&Agreement::of(Scoped::of(&key.0, &key.1)))
            .ok_or("claim not declared")?;
        let Some((term, spec)) = crate::economic::shadow::public_spec(v, &listing)? else {
            return Ok(None);
        };
        if !spec.is_binary || spec.short_unbounded || !listing.obligations.is_empty() {
            return Ok(None);
        }
        let (_, full) = crate::economic::shadow::public_payout(v, &listing)?;
        for c in &term.provenance {
            let r = v.term_publication(c).ok_or("missing class reference")?;
            sources.push(receipt(&r.version, r.observed_cut)?);
        }
        Ok(Some(full))
    }
    /// Read the whole ordered roster before conditioning. A binary answer
    /// has both monetary consequences only under its cited class rule. A
    /// bare implication, a book direction, or a matched price cannot supply
    /// the other side. Neither missing grade nor discretionary review is No.
    pub fn ordinary(&self, claims: &[Key]) -> Result<Option<Ordinary>, String> {
        if claims.is_empty() {
            return Err("empty ordinary roster".into());
        }
        let mut sources = vec![];
        let mut fixed = Bindings::new();
        let mut programs = vec![];
        for key in claims {
            let Some(d) = self.declaration(key)? else {
                return Ok(None);
            };
            if d.meaning.basis.answer.is_none() {
                return Ok(None);
            }
            let Some(full) = self.scale(key, &mut sources)? else {
                return Ok(None);
            };
            for (name, role) in &d.meaning.basis.inputs {
                match role {
                    Input::Measurement | Input::Participant { .. } => (),
                    Input::UnitAmount => {
                        if fixed
                            .insert(name.clone(), full.clone())
                            .is_some_and(|q| q != full)
                        {
                            return Err("inconsistent shared unit".into());
                        }
                    }
                    Input::Coded
                    | Input::Qualifier { .. }
                    | Input::Boundary { .. }
                    | Input::Structured => return Ok(None),
                }
            }
            sources.extend_from_slice(&d.sources);
            programs.push((d, full));
        }
        canonical_sources(&mut sources, self.view.cut_u64())?;
        let mut guards = vec![];
        let mut ports = std::collections::BTreeSet::new();
        for (d, full) in &programs {
            let graph = &d.meaning.graph;
            let ([flow], [requirement]) = (graph.flows.as_slice(), graph.requirements.as_slice())
            else {
                return Ok(None);
            };
            if flow.when != requirement.when
                || Statement::Value(flow.amount.clone())
                    .evaluate(&fixed)?
                    .as_ref()
                    != Some(full)
            {
                return Err("answer has a different monetary basis".into());
            }
            ports.extend(
                graph
                    .ports()
                    .into_iter()
                    .filter(|p| !fixed.contains_key(*p)),
            );
            guards.push(Statement::Predicate(flow.when.clone()));
        }
        let mut rows = vec![];
        let mut emit = |active: Vec<bool>| {
            let row = active
                .into_iter()
                .zip(&programs)
                .map(|(on, (_, q))| if on { q.clone() } else { Q::zero() })
                .collect::<Vec<_>>();
            if !rows.contains(&row) {
                rows.push(row);
            }
        };
        if ports.len() == 1 {
            // Sweep exact affine cells including singleton equalities. The
            // first and last unbounded cells are just as real as the rest.
            let port = *ports.first().expect("one port");
            for w in cells::distinguish(&guards, port, &fixed)? {
                let mut active = vec![];
                for q in w.outcomes {
                    let bit = q.ok_or("no predicate")?;
                    if !bit.is_zero() && bit != Q::one() {
                        return Err("nonboolean predicate".into());
                    }
                    active.push(!bit.is_zero());
                }
                emit(active);
            }
        } else {
            let family = programs
                .iter()
                .map(|(d, _)| &d.meaning.graph)
                .collect::<Vec<_>>();
            image::regions(&family, &[], &fixed, |r| {
                if r.variation.is_some() {
                    return Err("variable amount within a native grade".into());
                }
                emit(r.sample.awards.iter().map(|a| !a.is_empty()).collect());
                Ok(())
            })?;
        }
        if rows.is_empty() {
            return Err("ordinary image is empty".into());
        }
        Ok(Some(Ordinary { rows, sources }))
    }
    pub fn project(&self, claims: &[Key]) -> Result<Option<Publication>, String> {
        if claims.is_empty() {
            return Err("empty projection".into());
        }
        let view = self.view;
        let mut effects = Vec::with_capacity(claims.len());
        let mut observed = Bindings::new();
        let mut observations = vec![];
        let mut sources = vec![];
        for k in claims {
            let Some(effect) = self
                .claims
                .borrow_mut()
                .entry(k.clone())
                .or_insert_with(|| self.read(k))
                .clone()?
            else {
                return Ok(None);
            };
            for (name, q) in &effect.facts {
                if observed
                    .insert(name.clone(), q.clone())
                    .is_some_and(|old| old != *q)
                {
                    return Err("conflicting public bindings of one coordinate".into());
                }
            }
            observations.extend_from_slice(&effect.observations);
            sources.extend_from_slice(&effect.sources);
            effects.push(effect);
        }
        let programs = effects
            .iter()
            .map(|p| (&p.declaration.meaning.basis, &p.declaration.meaning.graph))
            .collect::<Vec<_>>();
        let mut ordinary = Vec::new();
        let mut complete = true;
        governing::Basis::joint(&programs, &observed, &VersionSpace::default(), |region| {
            if region.variation.is_some() || region.sample.awards.iter().any(|a| a.len() != 1) {
                complete = false;
                return Ok(());
            }
            let row: Vec<Q> = region
                .sample
                .awards
                .into_iter()
                .map(|a| a.into_values().next().expect("one award"))
                .collect();
            if !ordinary.contains(&row) {
                ordinary.push(row);
            }
            Ok(())
        })?;
        if !complete || ordinary.is_empty() {
            return Ok(None);
        }
        let anchor = observations
            .iter()
            .max_by_key(|x| (x.seq, &x.registry, &x.code, x.sha256))
            .ok_or("missing trigger")?
            .clone();
        sources.extend(observations);
        canonical_sources(&mut sources, view.cut_u64())?;
        Ok(Some(Publication {
            seq: anchor.seq,
            sha256: anchor.sha256,
            ordinary,
            sources,
        }))
    }
}
