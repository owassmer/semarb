//! One inverse image for the connected component, then one forward image
//! in caller order. These are hypotheses about ordinary performance only.
//! Neither adverse settlement nor a keeper's release is ruled out by them.
use super::*;
use exact::{
    schema::FixBasis,
    unit::{Denominator, Dimension},
};
use reading::formula::{cells, image, Awards, Statement, ValueExpr};
use std::collections::BTreeSet;

pub struct Joint {
    pub image: Ordinary,
    /// Columns with an actual observation, not all columns it influences.
    pub observations: Vec<usize>,
    /// Each nominal final determination used by inverse inference. A
    /// single receipt may contain more than one conjunct, never more votes.
    pub determinations: BTreeMap<Key, u64>,
    pub excluded: BTreeMap<Key, String>,
}
struct Signed {
    declaration: Arc<Declaration>,
    full: Q,
    sources: Vec<SourceVersion>,
}
#[derive(Default)]
struct Panel {
    columns: Vec<Signed>,
    roles: BTreeMap<String, Input>,
    fixed: Bindings,
    support: Vec<ValueExpr>,
    sources: Vec<SourceVersion>,
}
impl Panel {
    fn bind(&mut self, name: &str, q: &Q) -> Result<(), String> {
        if self
            .fixed
            .insert(name.to_owned(), q.clone())
            .is_some_and(|old| old != *q)
        {
            return Err(format!("conflicting evidence for {name}"));
        }
        Ok(())
    }
    fn add(&mut self, column: Signed) -> Result<(), String> {
        let meaning = &column.declaration.meaning;
        for (name, role) in &meaning.basis.inputs {
            if let Some(old) = self.roles.insert(name.clone(), role.clone()) {
                if old != *role {
                    return Err("conflicting incidence roles".into());
                }
            } else if matches!(role, Input::Boundary { .. } | Input::Proposition | Input::Structured) {
                self.support
                    .push(image::binary(&ValueExpr::Input { name: name.clone() }));
            }
            if matches!(role, Input::UnitAmount) {
                self.bind(name, &column.full)?;
            }
        }
        let ([flow], [requirement]) = (
            meaning.graph.flows.as_slice(),
            meaning.graph.requirements.as_slice(),
        ) else {
            return Err("not one signed entitlement".into());
        };
        if flow.when != requirement.when
            || flow.key.obligation != requirement.obligation
            || Statement::Value(flow.amount.clone())
                .evaluate(&self.fixed)?
                .as_ref()
                != Some(&column.full)
        {
            return Err("answer has a different monetary basis".into());
        }
        self.sources.extend_from_slice(&column.sources);
        self.columns.push(column);
        Ok(())
    }
    fn ports(&self) -> BTreeSet<String> {
        self.roles
            .iter()
            .filter(|(_, r)| !matches!(r, Input::UnitAmount))
            .map(|(n, _)| n.clone())
            .collect()
    }
    fn image(mut self, learned: &VersionSpace, cut: u64) -> Result<Ordinary, String> {
        canonical_sources(&mut self.sources, cut)?;
        let graphs = self
            .columns
            .iter()
            .map(|c| &c.declaration.meaning.graph)
            .collect::<Vec<_>>();
        let mut rows = vec![];
        let mut emit = |bits: Vec<bool>| {
            let row = bits
                .into_iter()
                .zip(&self.columns)
                .map(|(on, c)| if on { c.full.clone() } else { Q::zero() })
                .collect::<Vec<_>>();
            if !rows.contains(&row) {
                rows.push(row)
            }
        };
        // Include the inverse constraints in the sweep: a settled sibling
        // may introduce a knot absent from every remaining claim.
        let mut tests = self.support.clone();
        tests.extend(learned.constraints());
        let n = tests.len();
        let mut predicates = tests
            .into_iter()
            .map(Statement::Predicate)
            .collect::<Vec<_>>();
        predicates.extend(
            graphs
                .iter()
                .map(|g| Statement::Predicate(g.flows[0].when.clone())),
        );
        let ports = predicates
            .iter()
            .flat_map(Statement::inputs)
            .filter(|p| !self.fixed.contains_key(*p))
            .collect::<BTreeSet<_>>();
        if ports.len() == 1 {
            for w in cells::distinguish(&predicates, ports.first().expect("one port"), &self.fixed)?
            {
                let bits = w
                    .outcomes
                    .into_iter()
                    .map(|v| match v {
                        Some(q) if q.is_zero() => Ok(false),
                        Some(q) if q == Q::one() => Ok(true),
                        _ => Err("nonboolean or absent predicate"),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if bits[..n].iter().all(|x| *x) {
                    emit(bits[n..].to_vec())
                }
            }
        } else {
            learned.predict(&graphs, &self.support, &self.fixed, |r| {
                if r.variation.is_some() {
                    return Err("variable amount within a native grade".into());
                }
                emit(r.sample.awards.iter().map(|a| !a.is_empty()).collect());
                Ok(())
            })?;
        }
        if rows.is_empty() {
            return Err("inconsistent joint public evidence".into());
        }
        Ok(Ordinary {
            rows,
            sources: self.sources,
        })
    }
}
struct Lesson {
    panel: Panel,
    awards: Awards,
    seq: u64,
}
#[derive(Default)]
pub(super) struct Lessons {
    by_port: BTreeMap<String, BTreeSet<Key>>,
    pub(super) failures: BTreeMap<Key, String>,
    trials: BTreeMap<Key, Result<Lesson, String>>,
}
impl Publications<'_> {
    fn signed(&self, key: &Key, d: Arc<Declaration>) -> Result<Option<Signed>, String> {
        let m = &d.meaning;
        if m.basis.answer.is_none()
            || m.basis
                .inputs
                .values()
                .any(|r| matches!(r, Input::Coded | Input::Qualifier { .. }))
        {
            return Ok(None);
        }
        let mut sources = d.sources.clone();
        let Some(full) = self.scale(key, &mut sources)? else {
            return Ok(None);
        };
        Ok(Some(Signed {
            declaration: d,
            full,
            sources,
        }))
    }
    fn panel(&self, claims: &[Key]) -> Result<Option<Panel>, String> {
        if claims.is_empty() {
            return Err("empty ordinary roster".into());
        }
        let mut panel = Panel::default();
        for key in claims {
            let Some(d) = self.declaration(key)? else {
                return Ok(None);
            };
            let Some(column) = self.signed(key, d)? else {
                return Ok(None);
            };
            panel.add(column)?;
        }
        Ok(Some(panel))
    }
    pub fn ordinary(&self, claims: &[Key]) -> Result<Option<Ordinary>, String> {
        self.panel(claims)?
            .map(|p| p.image(&VersionSpace::default(), self.view.cut_u64()))
            .transpose()
    }
    /// Materialize the current evidence cut, not an append-only label
    /// cache. A dispute or replacement removes the previous constraint.
    pub(super) fn lessons(&self) -> Lessons {
        let mut index = Lessons::default();
        for (key, fix) in self.view.payout_fixes() {
            let d = match self.compile(key) {
                Ok(Some(d)) if d.meaning.basis.answer.is_some() => d,
                result => {
                    let reason = match result {
                        Err(reason) => reason,
                        Ok(None) => "missing governing listing".into(),
                        Ok(Some(_)) => "outside signed proposition inverse".into(),
                    };
                    index.failures.insert(key.clone(), reason);
                    continue;
                }
            };
            for (name, role) in &d.meaning.basis.inputs {
                if !matches!(role, Input::UnitAmount) {
                    index
                        .by_port
                        .entry(name.clone())
                        .or_default()
                        .insert(key.clone());
                }
            }
            let read = || -> Result<Lesson, String> {
                if fix.disputed || fix.preliminary || !matches!(fix.basis, Some(FixBasis::Nominal))
                {
                    return Err("not a final uncontested nominal determination".into());
                }
                let Mag::Small { value: seq } = fix.record else {
                    return Err("invalid determination sequence".into());
                };
                let mut panel = Panel::default();
                let column = self.signed(key, d)?.ok_or("no class witness")?;
                let listing = self
                    .view
                    .listing(&fix.listing)
                    .ok_or("missing lesson declaration")?;
                if seq >= self.view.cut_u64()
                    || column.sources.iter().any(|s| s.seq >= seq)
                    || listing
                        .records
                        .iter()
                        .any(|s| !matches!(s,Mag::Small{value} if *value<seq))
                {
                    return Err("determination does not follow its governing evidence".into());
                }
                let amount = fix.unit.quantity(&fix.value);
                panel.add(column)?;
                let flow = &panel.columns[0].declaration.meaning.graph.flows[0];
                if !matches!(fix.unit.numerator(),Dimension::Asset{asset} if scoped_key(asset.id())==flow.key.asset)
                    || !matches!(
                        fix.unit.denominator(),
                        Denominator::Of {
                            dimension: Dimension::Count
                        }
                    )
                {
                    return Err("different settlement denomination".into());
                }
                let mut awards = Awards::new();
                if amount == panel.columns[0].full {
                    awards.insert(flow.key.clone(), amount);
                } else if !amount.is_zero() {
                    return Err("non-endpoint settlement of signed proposition".into());
                }
                Ok(Lesson { panel, awards, seq })
            };
            let result = read();
            if let Err(reason) = &result {
                index.failures.insert(key.clone(), reason.clone());
            }
            index.trials.insert(key.clone(), result);
        }
        index
    }
    pub fn joint(&self, claims: &[Key]) -> Result<Option<Joint>, String> {
        let Some(mut panel) = self.panel(claims)? else {
            return Ok(None);
        };
        let mut observations = vec![];
        for (i, key) in claims.iter().enumerate() {
            if let Some(p) = self.projection(key)? {
                for (name, q) in &p.facts {
                    panel.bind(name, q)?;
                }
                panel.sources.extend_from_slice(&p.observations);
                observations.push(i);
            }
        }
        let index = self.lessons.get_or_init(|| self.lessons());
        let mut pending = panel.ports();
        let mut visited = BTreeSet::new();
        let mut learned = VersionSpace::default();
        let mut determinations = BTreeMap::new();
        let mut excluded = BTreeMap::new();
        while let Some(port) = pending.pop_first() {
            for k in index.by_port.get(&port).into_iter().flatten() {
                if !visited.insert(k) {
                    continue;
                }
                let lesson = match &index.trials[k] {
                    Ok(l) => l,
                    Err(e) => {
                        excluded.insert(k.clone(), e.clone());
                        continue;
                    }
                };
                let l = &lesson.panel;
                let graph = &l.columns[0].declaration.meaning.graph;
                let receipt = serde_json::to_vec(&(lesson.seq, k)).map_err(|e| e.to_string())?;
                learned.observe(
                    receipt,
                    &[graph],
                    std::slice::from_ref(&lesson.awards),
                    &l.support,
                    &l.fixed,
                )?;
                panel.sources.extend_from_slice(&l.sources);
                determinations.insert(k.clone(), lesson.seq);
                pending.extend(l.ports());
            }
        }
        let image = panel.image(&learned, self.view.cut_u64())?;
        Ok(Some(Joint {
            image,
            observations,
            determinations,
            excluded,
        }))
    }
}
