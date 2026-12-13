//! Evidence of changes to a shared observation. This index never edits a
//! report from another publisher. It exposes joint rival interventions; the
//! exchange, not the weather service, determines the contract.
use super::{disagreement::Effects, Basis};
use crate::formula::{Awards, Bindings, Graph};
use exact::{instant::UtcInstant, num::Q, schema::Passage};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::{
    release::{Bulletin, Observation, Series},
    scoped_key, Key,
};
pub mod authority;
mod extract;
pub mod grade;

#[derive(Clone, PartialEq, Eq)]
pub enum Role {
    Daily,
    Table,
    Correction { before: Q },
}
#[derive(Clone, PartialEq, Eq)]
pub struct Entry {
    pub series: Series,
    pub office: String,
    pub role: Role,
    pub literal: String,
    pub value: Option<Q>,
    pub issued: UtcInstant,
    pub seq: u64,
    pub site: Passage,
    pub evidence: Vec<Passage>,
}
/// Same source version delivered twice is one piece of evidence. Separate
/// publishers of the same figure retain separate citations and add no votes.
pub type Identity = (Key, Vec<u8>);
#[derive(Default)]
pub struct Index {
    seen: BTreeSet<Identity>,
    lineage: authority::Lineage,
    rows: BTreeMap<Series, BTreeMap<Identity, Arc<Entry>>>,
    faults: BTreeMap<Identity, String>,
    receipts: u64,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Challenge {
    pub original: Q,
    pub replacement: Q,
    /// Together with the original, this exact coordinate identifies one
    /// intervention across all its dependent claims.
    pub series: Series,
    pub evidence: Vec<Arc<Entry>>,
    /// Each edition is one simultaneous assignment of *all* its fields.
    pub editions: BTreeSet<Identity>,
    /// First exclusive cut identifying the published pair, and independently
    /// the first one supporting it with an explicit retraction.
    pub notice_at: Option<u64>,
    pub available_at: u64,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Change {
    pub basis: Challenge,
    pub original: Vec<Awards>,
    pub revised: Vec<Awards>,
}
impl Change {
    pub fn material(&self) -> bool {
        self.original.iter().any(|a| !self.revised.contains(a))
            || self.revised.iter().any(|a| !self.original.contains(a))
    }
}
impl Index {
    pub fn lineage(&self) -> &authority::Lineage {
        &self.lineage
    }
    pub fn receipts(&self) -> u64 {
        self.receipts
    }
    pub fn faults(&self) -> impl Iterator<Item = (&Key, &[u8], &str)> {
        self.faults
            .iter()
            .map(|((k, d), s)| (k, d.as_slice(), s.as_str()))
    }
    pub fn series(&self) -> impl Iterator<Item = &Series> {
        self.rows.keys()
    }
    pub fn reports(&self, s: &Series) -> impl Iterator<Item = &Arc<Entry>> {
        self.rows.get(s).into_iter().flat_map(|m| m.values())
    }
    pub fn observe(&mut self, b: &Bulletin) -> BTreeSet<Series> {
        self.receipts += 1;
        let id = (
            scoped_key(b.version.source.id()),
            b.version.digest.bytes().to_vec(),
        );
        if !self.seen.insert(id.clone()) {
            return BTreeSet::new();
        }
        let mut entries = BTreeMap::new();
        let rows = match extract::extract(b) {
            Ok(v) => v,
            Err(e) => {
                self.faults.insert(id, e);
                return BTreeSet::new();
            }
        };
        for row in rows {
            if entries.insert(row.series.clone(), Arc::new(row)).is_some() {
                self.faults
                    .insert(id, "ambiguous bulletin coordinate".into());
                return BTreeSet::new();
            }
        }
        if entries.is_empty() {
            return BTreeSet::new();
        }
        let edition = authority::Edition {
            issuer: b.office.clone(),
            stream: b.product.clone(),
            version: b.version.clone(),
            seq: b.seq,
            issued: b.issued.clone(),
            links: vec![],
            fields: entries.clone(),
        };
        let keys = match self.lineage.record(edition) {
            Ok(k) => k,
            Err(reason) => {
                self.faults.insert(id, reason);
                return BTreeSet::new();
            }
        };
        for (series, row) in entries {
            self.rows.entry(series).or_default().insert(id.clone(), row);
        }
        keys
    }
    /// Evidence for a whole alternative, including the first cut that
    /// supported it. A later reversal retires the challenge, not the record.
    pub fn challenges(&self, o: &Observation, expires: Option<&UtcInstant>) -> Vec<Challenge> {
        let Some(value) = &o.numeric else {
            return vec![];
        };
        let mut out: Vec<Challenge> = vec![];
        for series in o.series_keys() {
            let frontier = self
                .lineage
                .resolve(series, u64::MAX, expires, authority::Vintage::AsOf)
                .expect("standalone publication stamps have no explicit predecessor");
            if frontier
                .iter()
                .all(|a| a.value.value.as_ref().is_none_or(|v| v == value))
            {
                continue;
            }
            let rows = self
                .reports(series)
                .filter(|e| expires.is_none_or(|t| e.issued.possibly_before_or_at(t)))
                .collect::<Vec<_>>();
            for a in frontier {
                let head = a.value;
                let Some(new) = &head.value else { continue };
                if new == value {
                    continue;
                }
                let mut history = rows
                    .iter()
                    .copied()
                    .filter(|e| {
                        let id = authority::identity(&e.site.version);
                        self.lineage.edition(&id).is_some_and(|d| {
                            d.issuer == a.edition.issuer && d.stream == a.edition.stream
                        })
                    })
                    .collect::<Vec<_>>();
                history.sort_by(|x, y| authority::compare(&x.issued, &y.issued));
                let explicit = matches!(head.role, Role::Correction { .. });
                // Follow explicit replacement chains even when no intermediate
                // value occurred in the designated source. Edges must be
                // strictly earlier in issue time and have the same publisher.
                let mut reachable: Vec<(&Arc<Entry>, u64)> = vec![];
                for &e in &history {
                    let ready = match &e.role {
                        Role::Daily | Role::Table if e.value.as_ref() == Some(value) => Some(e.seq),
                        Role::Correction { before } if before == value => Some(e.seq),
                        other @ (Role::Daily | Role::Table | Role::Correction { .. }) => reachable
                            .iter()
                            .filter(|(p, _)| {
                                let prev = if let Role::Correction { before } = other {
                                    before
                                } else {
                                    value
                                };
                                p.value.as_ref() == Some(prev)
                                    && p.issued.strictly_before(&e.issued)
                            })
                            .map(|(_, seq)| e.seq.max(*seq))
                            .min(),
                    };
                    if let Some(t) = ready {
                        reachable.push((e, t));
                    }
                }
                if !reachable.iter().any(|(e, _)| Arc::ptr_eq(e, head)) {
                    continue;
                }
                let first = reachable
                    .iter()
                    .filter(|(e, _)| e.value.as_ref() == Some(new))
                    .map(|(_, t)| *t)
                    .min()
                    .expect("reachable head");
                let available_at = first.max(o.seq) + 1;
                let idx = match out
                    .iter()
                    .position(|x| x.series == *series && x.replacement == *new)
                {
                    Some(i) => i,
                    None => {
                        out.push(Challenge {
                            series: series.clone(),
                            original: value.clone(),
                            replacement: new.clone(),
                            evidence: vec![],
                            editions: BTreeSet::new(),
                            notice_at: None,
                            available_at,
                        });
                        out.len() - 1
                    }
                };
                let challenge = &mut out[idx];
                challenge.available_at = challenge.available_at.min(available_at);
                if explicit {
                    challenge.notice_at = Some(match challenge.notice_at {
                        Some(n) => n.min(available_at),
                        None => available_at,
                    });
                }
                challenge
                    .editions
                    .insert(authority::identity(&a.edition.version));
                for (r, _) in reachable {
                    if !challenge.evidence.iter().any(|p| Arc::ptr_eq(p, r)) {
                        challenge.evidence.push(r.clone());
                    }
                }
            }
        }
        out
    }
}
impl Challenge {
    /// One intervention on the actual cited operand. The resulting two
    /// vectors remain separate; an inactive guard is not an award of zero.
    pub fn project(
        &self,
        basis: &Basis,
        g: &Graph,
        report: &Observation,
    ) -> Result<Change, String> {
        let mut h = basis.report(report)?;
        let port = basis.reported.as_ref().ok_or("missing reported operand")?;
        if !report.series_keys().any(|k| k == &self.series) || h.get(port) != Some(&self.original) {
            return Err("different report or value".into());
        }
        let eval = |h: &Bindings| -> Result<_, String> {
            Ok(match basis.project(g, h)? {
                Effects::Identified(x) => vec![x],
                Effects::Disputed(d) => vec![d.left, d.right],
            })
        };
        let original = eval(&h)?;
        h.insert(port.clone(), self.replacement.clone());
        let revised = eval(&h)?;
        Ok(Change {
            basis: self.clone(),
            original,
            revised,
        })
    }
}
