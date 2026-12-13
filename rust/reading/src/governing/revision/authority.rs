//! An edition is the unit of publication, not a bag of independent edits.
//! Issuer order and receipt order are deliberately different relations.
use super::{Entry, Identity, Series};
use exact::{
    instant::UtcInstant,
    schema::{Passage, SourceVersion},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::scoped_key;

pub fn identity(version: &SourceVersion) -> Identity {
    (
        scoped_key(version.source.id()),
        version.digest.bytes().to_vec(),
    )
}

/// A withdrawal defeats the *act*, including its withdrawals. Superseding
/// a version instead leaves its history intact. Adoption quotes a particular
/// version even if the publishing party subsequently changes its mind.
#[derive(Clone, PartialEq, Eq)]
pub enum Relation {
    Supersedes,
    Withdraws,
    Adopts,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Link {
    pub target: Identity,
    pub relation: Relation,
    pub citation: Passage,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Edition {
    pub version: SourceVersion,
    pub issuer: String,
    pub stream: String,
    pub seq: u64,
    pub issued: UtcInstant,
    pub links: Vec<Link>,
    pub fields: BTreeMap<Series, Arc<Entry>>,
}
#[derive(Default)]
pub struct Lineage {
    versions: BTreeMap<Identity, Arc<Edition>>,
    incidence: BTreeMap<Series, BTreeSet<Identity>>,
    dependents: BTreeMap<Identity, BTreeSet<Identity>>,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Vintage {
    Initial,
    AsOf,
}
/// A contested field has several maximal editions. The evidence for an
/// adoption includes both the act of adoption and the adopted passage.
pub struct Assertion<'a> {
    pub edition: &'a Edition,
    pub value: &'a Arc<Entry>,
    pub path: Vec<&'a Link>,
}
impl Lineage {
    pub fn edition(&self, id: &Identity) -> Option<&Edition> {
        self.versions.get(id).map(AsRef::as_ref)
    }
    pub fn record(&mut self, edition: Edition) -> Result<BTreeSet<Series>, String> {
        let id = identity(&edition.version);
        if edition.issuer.is_empty()
            || edition.stream.is_empty()
            || edition.seq == u64::MAX
            || (edition.fields.is_empty() && edition.links.is_empty())
            || edition.fields.iter().any(|(s, r)| {
                &r.series != s
                    || r.office != edition.issuer
                    || r.issued != edition.issued
                    || r.seq != edition.seq
                    || r.site.version != edition.version
                    || r.evidence.iter().any(|p| p.version != edition.version)
            })
            || edition
                .links
                .iter()
                .any(|l| l.target == id || l.citation.version != edition.version)
        {
            return Err("unbound publication or foreign passage".into());
        }
        if let Some(old) = self.edition(&id) {
            return if old == &edition {
                Ok(BTreeSet::new())
            } else {
                Err("same immutable publication with inconsistent declarations".into())
            };
        }
        // References can arrive before their targets. Keep the incoming
        // edge and invalidate the entire connected incidence on either end.
        let mut affected: BTreeSet<_> = edition.fields.keys().cloned().collect();
        for k in &affected {
            self.incidence
                .entry(k.clone())
                .or_default()
                .insert(id.clone());
        }
        for link in &edition.links {
            self.dependents
                .entry(link.target.clone())
                .or_default()
                .insert(id.clone());
        }
        self.versions.insert(id.clone(), Arc::new(edition));
        let mut todo = vec![id];
        let mut visited = BTreeSet::new();
        while let Some(k) = todo.pop() {
            if !visited.insert(k.clone()) {
                continue;
            }
            todo.extend(self.dependents.get(&k).into_iter().flatten().cloned());
            if let Some(e) = self.edition(&k) {
                affected.extend(e.fields.keys().cloned());
                todo.extend(e.links.iter().map(|l| l.target.clone()));
            }
        }
        Ok(affected)
    }
    /// Resolve at an exclusive evidence cut. Never substitute an older
    /// assertion when the issuer has withdrawn the stream or a cited
    /// predecessor is missing. Simultaneous stamps remain incomparable.
    pub fn resolve(
        &self,
        s: &Series,
        cut: u64,
        until: Option<&UtcInstant>,
        vintage: Vintage,
    ) -> Result<Vec<Assertion<'_>>, String> {
        let mut todo: Vec<_> = self.incidence.get(s).into_iter().flatten().collect();
        let mut versions = BTreeMap::new();
        while let Some(id) = todo.pop() {
            if versions.contains_key(id) {
                continue;
            }
            let e = self.edition(id).ok_or("missing referenced edition")?;
            if e.seq >= cut || until.is_some_and(|t| t.strictly_before(&e.issued)) {
                continue;
            }
            for l in &e.links {
                let target = self
                    .edition(&l.target)
                    .ok_or("missing referenced publication")?;
                if target.seq >= cut || !target.issued.strictly_before(&e.issued) {
                    return Err(
                        "unestablished publication order or missing predecessor at cut".into(),
                    );
                }
                if l.relation != Relation::Adopts && target.issuer != e.issuer {
                    return Err("cannot revoke another authority".into());
                }
                todo.push(&l.target);
            }
            versions.insert(id, e);
            todo.extend(self.dependents.get(id).into_iter().flatten());
        }
        // Newest acts first. Strictly earlier edges make this a DAG;
        // this total order is only for traversal, never a tie breaker.
        let mut ordered = versions.into_iter().collect::<Vec<_>>();
        ordered.sort_by(|(_, x), (_, y)| compare(&y.issued, &x.issued));
        let mut withdrawn = BTreeSet::new();
        let mut replaced = BTreeSet::new();
        let mut current = vec![];
        for (id, e) in ordered {
            if vintage == Vintage::AsOf && withdrawn.contains(id) {
                continue;
            }
            for l in &e.links {
                match l.relation {
                    Relation::Withdraws => {
                        withdrawn.insert(&l.target);
                    }
                    Relation::Supersedes => {
                        replaced.insert(&l.target);
                    }
                    Relation::Adopts => (),
                }
            }
            if vintage == Vintage::AsOf && replaced.contains(id) {
                continue;
            }
            let mut paths = vec![(e, vec![])];
            while let Some((origin, path)) = paths.pop() {
                if let Some(value) = origin.fields.get(s) {
                    current.push(Assertion {
                        edition: e,
                        value,
                        path: path.clone(),
                    });
                }
                for l in &origin.links {
                    if l.relation == Relation::Adopts {
                        let mut next = path.clone();
                        next.push(l);
                        paths.push((self.edition(&l.target).expect("validated target"), next));
                    }
                }
            }
        }
        // Extremal interval frontier in each source stream, not across
        // publishers. A new release can change both extrema in one act.
        let mut frontier = BTreeMap::new();
        for a in &current {
            let e = a.edition;
            let t = &e.issued;
            let p = frontier.entry((&e.issuer, &e.stream)).or_insert(t);
            if match vintage {
                Vintage::Initial => !p.ends_at_or_before(t),
                Vintage::AsOf => !p.starts_at_or_after(t),
            } {
                *p = t;
            }
        }
        current.retain(|a| {
            let e = a.edition;
            let p = frontier[&(&e.issuer, &e.stream)];
            match vintage {
                Vintage::Initial => !p.strictly_before(&e.issued),
                Vintage::AsOf => !e.issued.strictly_before(p),
            }
        });
        Ok(current)
    }
}
pub(super) fn compare(a: &UtcInstant, b: &UtcInstant) -> std::cmp::Ordering {
    use exact::num::Cmp;
    match a.ticks_ns().compare(b.ticks_ns()) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}
