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
mod extract;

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
type Identity = (Key, Vec<u8>);
#[derive(Default)]
pub struct Index {
    seen: BTreeSet<Identity>,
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
            if entries.insert(row.series.clone(), row).is_some() {
                self.faults
                    .insert(id, "ambiguous bulletin coordinate".into());
                return BTreeSet::new();
            }
        }
        let mut keys = BTreeSet::new();
        for (series, row) in entries {
            keys.insert(series.clone());
            self.rows
                .entry(series)
                .or_default()
                .insert(id.clone(), Arc::new(row));
        }
        keys
    }
    /// A replacement needs either an explicit retraction or a changed
    /// same-field pair in publication order. No cross-station diff, no
    /// subtraction of late-arriving frames and no arbitrary choice on a tie.
    pub fn challenges(&self, o: &Observation, expires: Option<&UtcInstant>) -> Vec<Challenge> {
        let Some(value) = &o.numeric else {
            return vec![];
        };
        let mut out: Vec<Challenge> = vec![];
        for series in o.series_keys() {
            let rows = self
                .reports(series)
                .filter(|e| expires.is_none_or(|t| e.issued.possibly_before_or_at(t)))
                .collect::<Vec<_>>();
            for &later in &rows {
                let Some(new) = &later.value else { continue };
                if new == value {
                    continue;
                }
                let explicit = matches!(&later.role,Role::Correction{before} if before==value);
                let mut earlier = rows.iter().copied().filter(|p| {
                    p.office == later.office
                        && p.value.as_ref() == Some(value)
                        && p.issued.strictly_before(&later.issued)
                        && matches!(
                            (&p.role, &later.role),
                            (Role::Table, Role::Table) | (Role::Daily, Role::Daily)
                        )
                });
                let first = earlier.next();
                if !explicit && first.is_none() {
                    continue;
                }
                let available = if explicit {
                    later.seq
                } else {
                    let earliest = first
                        .into_iter()
                        .chain(earlier)
                        .map(|r| r.seq)
                        .min()
                        .expect("prior report");
                    earliest.max(later.seq)
                }
                .max(o.seq)
                    + 1;
                if let Some(x) = out
                    .iter_mut()
                    .find(|x| x.series == *series && x.replacement == *new)
                {
                    if explicit {
                        x.notice_at = Some(match x.notice_at {
                            Some(cut) => cut.min(available),
                            None => available,
                        });
                    }
                    x.available_at = x.available_at.min(available);
                    continue;
                }
                let evidence = rows
                    .iter()
                    .copied()
                    .filter(|p| {
                        p.office == later.office
                            && p.value.as_ref().is_some_and(|q| q == value || q == new)
                    })
                    .cloned()
                    .collect();
                out.push(Challenge {
                    series: series.clone(),
                    original: value.clone(),
                    replacement: new.clone(),
                    evidence,
                    notice_at: explicit.then_some(available),
                    available_at: available,
                });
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
