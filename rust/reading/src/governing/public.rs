//! Public-only delta consumer. One owner per physical tape prefix. Callers
//! pass actual declaration changes and the affected source keys returned by
//! Corpus::{file,receive,withdraw}, including targets of new push edges.
use super::{complete, declaration, inferred, versions, Basis, Conditional, Meaning, Reading};
use crate::{
    corpus::{Closure, Corpus, Reference, Rulebook},
    formula::{Awards, Bindings, Graph},
};
use crate::{
    factor::Axis,
    formula::{cells::distinguish, Flow, Statement},
};
use exact::{amount::ScalarExpr, num::Q};
use exact::{
    name::{Agreement, Scoped},
    schema::ParamValue,
};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Key, ObligationKind, View};

#[derive(Default)]
pub struct Delta {
    pub updated: Vec<Key>,
    pub retired: Vec<Key>,
    pub faults: BTreeMap<Key, String>,
    /// For exploration only. Failures remain faults; these partial effects
    /// never enter the filed graph or survive as a previous valuation.
    pub conditional: BTreeMap<Key, Conditional>,
    pub bases: BTreeMap<Key, Basis>,
}
#[derive(Clone, Default, PartialEq, Eq)]
struct Dependencies {
    sources: BTreeSet<Key>,
    parents: BTreeSet<Key>,
    references: Vec<Reference>,
}
impl Dependencies {
    fn read(book: &Rulebook<'_>, scope: &Closure<'_>) -> Self {
        let mut sources: BTreeSet<_> = scope
            .documents
            .iter()
            .map(|d| scoped_key(d.version().source.id()))
            .collect();
        sources.extend(
            scope
                .disputed
                .iter()
                .chain(&scope.owed)
                .map(|s| scoped_key(s.id())),
        );
        sources.insert(scoped_key(book.listing.constituting_source.id()));
        // Index the citation even while the source is absent. Its arrival
        // can establish a field that prevented the previous reading.
        sources.extend(book.contract_citations().map(|citation| {
            (
                b"governing-document".to_vec(),
                citation.doc_key.as_bytes().to_vec(),
            )
        }));
        let mut parents = BTreeSet::new();
        for p in &book.listing.params {
            if let ParamValue::Agreement { agreement } = &p.value {
                parents.insert(scoped_key(agreement.id()));
            }
        }
        for ob in &book.listing.obligations {
            if let ObligationKind::ParentAgreementMissing { agreement } = ob {
                parents.insert(scoped_key(agreement.id()));
            }
        }
        Self {
            sources,
            parents,
            references: scope.references.iter().copied().cloned().collect(),
        }
    }
}

type Incidence = BTreeMap<Key, BTreeSet<Key>>;
/// No order, account, private inventory or funding input. Failed reads keep
/// reverse dependency links for acquisition, never a synthetic world.
#[derive(Clone, Default)]
pub struct Public {
    cut: Option<u64>,
    claims: BTreeMap<Key, Reading>,
    dependencies: BTreeMap<Key, Dependencies>,
    by_source: Incidence,
    by_parent: Incidence,
    by_port: BTreeMap<String, BTreeSet<Key>>,
}
fn detach<K: Ord + std::borrow::Borrow<Q>, Q: Ord + ?Sized>(
    index: &mut BTreeMap<K, BTreeSet<Key>>,
    from: &Q,
    to: &Key,
) {
    if let Some(keys) = index.get_mut(from) {
        keys.remove(to);
        if keys.is_empty() {
            index.remove(from);
        }
    }
}
/// Borrowed executable index of constant awards on a common scalar. A
/// refresh cannot leave an old ladder alive in the same consumer. Its guard
/// cells are derived from the exact expression, not the listing metadata.
pub struct Ladder<'a> {
    axis: Axis,
    claims: Vec<(&'a Key, &'a Flow)>,
}
impl<'a> Ladder<'a> {
    pub fn cuts(&self) -> &[Q] {
        self.axis.cuts()
    }
    pub fn claims(&self) -> &[(&'a Key, &'a Flow)] {
        &self.claims
    }
    pub fn changes(&self, from: &Q, to: &Q, mut emit: impl FnMut(&'a Key, Option<&'a Flow>)) {
        self.axis.changes(from, to, |i, active| {
            let (key, flow) = self.claims[i];
            emit(key, active.then_some(flow));
        });
    }
}
impl Public {
    pub fn ladder(&self, port: &str) -> Result<Ladder<'_>, String> {
        let mut rows = vec![];
        let mut claims = vec![];
        for key in self.affected(port) {
            let g = &self.claims[key].graph;
            let [f] = g.flows.as_slice() else {
                return Err("joint schedule requires simultaneous projection".into());
            };
            if !matches!(f.amount, ScalarExpr::Const { .. })
                || g.requirements.len() != 1
                || g.requirements[0].when != f.when
            {
                return Err("nonconstant or conditional amount basis".into());
            }
            let rows_at = distinguish(
                &[Statement::Award {
                    when: f.when.clone(),
                    amount: f.amount.clone(),
                }],
                port,
                &Bindings::new(),
            )?;
            let [a, b, tie, c, d] = rows_at.as_slice() else {
                return Err("not a single strike".into());
            };
            let on = |r: &crate::formula::cells::Witness| r.outcomes[0].is_some();
            if !tie.boundary || on(a) != on(b) || on(c) != on(d) {
                return Err("inconsistent order profile".into());
            }
            rows.push((tie.input.clone(), [on(a), on(tie), on(c)]));
            claims.push((key, f));
        }
        Ok(Ladder {
            axis: Axis::new(rows)?,
            claims,
        })
    }
    pub fn cut(&self) -> Option<u64> {
        self.cut
    }
    pub fn get(&self, key: &Key) -> Option<&Reading> {
        self.claims.get(key)
    }
    pub fn affected(&self, port: &str) -> impl Iterator<Item = &Key> {
        self.by_port.get(port).into_iter().flatten()
    }
    fn unlink(&mut self, k: &Key) {
        if let Some(old) = self.dependencies.remove(k) {
            for source in old.sources {
                detach(&mut self.by_source, &source, k);
            }
            for parent in old.parents {
                detach(&mut self.by_parent, &parent, k);
            }
        }
    }
    fn retire(&mut self, k: &Key, delta: &mut Delta) {
        if let Some(old) = self.claims.remove(k) {
            for port in old.graph.ports() {
                detach(&mut self.by_port, port, k);
            }
            delta.retired.push(k.clone());
        }
    }
    /// Recompile precisely the changed/public incidence, including an
    /// amendment to a previously inactive clause. The cut is exclusive and
    /// monotone within one tape. A repeated cut with the same evidence is
    /// idempotent; a later cut alone is not a new reading.
    pub fn refresh(
        &mut self,
        view: &View,
        corpus: &Corpus,
        changed: &[Agreement],
        sources: &[Key],
    ) -> Result<Delta, String> {
        self.advance(view, corpus, changed, sources, declaration)
    }
    /// An alternate public compiler (e.g. a dated program) shares the same
    /// cut and incidence. Recompute with the same compiler; a compiler
    /// revision invalidates every claim that used that version. A caller
    /// must not pass private holdings, fee tiers or execution outcomes.
    pub fn refresh_with(
        &mut self,
        view: &View,
        corpus: &Corpus,
        changed: &[Agreement],
        sources: &[Key],
        mut compile: impl FnMut(&Rulebook<'_>, &Closure<'_>) -> Result<Graph, String>,
    ) -> Result<Delta, String> {
        self.advance(view, corpus, changed, sources, |b, s| {
            compile(b, s).map(|graph| Meaning {
                graph,
                basis: Basis::default(),
            })
        })
    }
    fn advance(
        &mut self,
        view: &View,
        corpus: &Corpus,
        changed: &[Agreement],
        sources: &[Key],
        mut compile: impl FnMut(&Rulebook<'_>, &Closure<'_>) -> Result<Meaning, String>,
    ) -> Result<Delta, String> {
        if self.cut.is_some_and(|old| view.cut_u64() < old) {
            return Err("public evidence cut regressed".into());
        }
        let mut work: BTreeSet<_> = changed.iter().map(|a| scoped_key(a.id())).collect();
        for s in sources {
            work.extend(self.by_source.get(s).into_iter().flatten().cloned());
        }
        let mut stack: Vec<_> = work.iter().cloned().collect();
        while let Some(k) = stack.pop() {
            for child in self.by_parent.get(&k).into_iter().flatten() {
                if work.insert(child.clone()) {
                    stack.push(child.clone());
                }
            }
        }
        let mut delta = Delta::default();
        for k in work {
            let id = Agreement::of(Scoped::of(&k.0, &k.1));
            let Some(book) = Rulebook::listing(view, &id) else {
                self.unlink(&k);
                self.retire(&k, &mut delta);
                if !self.by_parent.contains_key(&k) {
                    delta.faults.insert(k, "undeclared public claim".into());
                }
                continue;
            };
            let scope = book.close(corpus);
            self.install(k, &book, &scope, compile(&book, &scope), &mut delta);
        }
        self.cut = Some(view.cut_u64());
        Ok(delta)
    }
    /// Bootstrap during an existing public declaration traversal. There is
    /// no second catalog walk. As with refresh, a caller must finish the
    /// entire prefix before publishing the index.
    pub fn observe(&mut self, book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Delta, String> {
        let exact::num::Mag::Small { value: cut } = book.cut else {
            return Err("invalid evidence cut".into());
        };
        if self.cut.is_some_and(|old| cut < old) {
            return Err("public evidence cut regressed".into());
        }
        let mut delta = Delta::default();
        let k = scoped_key(book.listing.agreement.id());
        self.install(k, book, scope, declaration(book, scope), &mut delta);
        self.cut = Some(cut);
        Ok(delta)
    }
    fn install(
        &mut self,
        k: Key,
        book: &Rulebook<'_>,
        scope: &Closure<'_>,
        meaning: Result<Meaning, String>,
        delta: &mut Delta,
    ) {
        let deps = Dependencies::read(book, scope);
        let mut basis = Basis::default();
        let graph = meaning.map(|m| {
            basis = m.basis;
            m.graph
        });
        let reading = match (complete(book, scope), graph) {
            (Ok(()), Ok(g)) => inferred(book, scope, g),
            (Err(why), Ok(graph)) => match versions(book, scope) {
                Ok(sources) => {
                    delta.bases.insert(k.clone(), std::mem::take(&mut basis));
                    delta
                        .conditional
                        .insert(k.clone(), Conditional { graph, sources });
                    Err(why)
                }
                Err(detail) => Err(format!("{why}: {detail}")),
            },
            (Err(why), Err(detail)) => Err(format!("{why}: {detail}")),
            (Ok(()), Err(why)) => Err(why),
        };
        let same_dependencies = self.dependencies.get(&k) == Some(&deps);
        if !same_dependencies {
            self.unlink(&k);
            for source in &deps.sources {
                self.by_source
                    .entry(source.clone())
                    .or_default()
                    .insert(k.clone());
            }
            for parent in &deps.parents {
                self.by_parent
                    .entry(parent.clone())
                    .or_default()
                    .insert(k.clone());
            }
            self.dependencies.insert(k.clone(), deps);
        }
        match reading {
            Ok(new) => {
                if same_dependencies
                    && self.claims.get(&k).is_some_and(|old| {
                        old.records == new.records
                            && old.sources == new.sources
                            && old.graph == new.graph
                    })
                {
                    return;
                }
                if let Some(old) = self.claims.remove(&k) {
                    for p in old.graph.ports() {
                        detach(&mut self.by_port, p, &k);
                    }
                }
                for p in new.graph.ports() {
                    self.by_port
                        .entry(p.to_owned())
                        .or_default()
                        .insert(k.clone());
                }
                self.claims.insert(k.clone(), new);
                delta.bases.insert(k.clone(), basis);
                delta.updated.push(k);
            }
            Err(reason) => {
                self.retire(&k, delta);
                delta.faults.insert(k, reason);
            }
        }
    }
    /// The inputs name the changed measurements. Multi-input graphs require
    /// simultaneous bindings, never readings retained from some earlier cut.
    pub fn evaluate(&self, values: &Bindings) -> Result<BTreeMap<Key, Awards>, String> {
        self.project(values.keys().map(String::as_str), values)
    }
    pub fn project<'a>(
        &self,
        changed: impl IntoIterator<Item = &'a str>,
        world: &Bindings,
    ) -> Result<BTreeMap<Key, Awards>, String> {
        let mut keys = BTreeSet::new();
        for port in changed {
            if !world.contains_key(port) {
                return Err("changed port lacks a binding".into());
            }
            keys.extend(self.affected(port));
        }
        keys.into_iter()
            .map(|key| Ok((key.clone(), self.claims[key].graph.evaluate(world)?)))
            .collect()
    }
}
