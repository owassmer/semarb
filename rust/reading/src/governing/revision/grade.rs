//! Prequential grading of revision challenges. Freeze at the prefix
//! immediately *before* the first determination in a dependent family,
//! including preliminary ones. Each arm is one joint hypothesis across the
//! family. Six settlements of one temperature do not make six trials.
use super::{Change, Identity, Series};
use crate::formula::Awards;
use exact::{
    num::Q,
    unit::{Denominator, Dimension},
};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Event, Key, View};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fit {
    Supports,
    Contradicts,
    Indeterminate,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grade {
    pub original: Fit,
    pub revised: Fit,
    pub labels: BTreeSet<Key>,
    pub affected: BTreeSet<Key>,
    pub disputed: BTreeSet<Key>,
}
#[derive(Clone, PartialEq, Eq)]
struct Label {
    value: Q,
    asset: Key,
    measurement: Option<Q>,
    disputed: bool,
}
#[derive(Clone)]
pub struct Panel {
    pub before: u64,
    pub editions: BTreeSet<Identity>,
    /// The first affected coordinate. The full assignment is in predictions().
    pub series: Series,
    pub original: Q,
    pub replacement: Q,
    /// Every graph revision in the panel was available before any outcome.
    predictions: BTreeMap<Key, Change>,
    labels: BTreeMap<Key, Label>,
    ambiguous: bool,
}
impl Panel {
    pub fn predictions(&self) -> &BTreeMap<Key, Change> {
        &self.predictions
    }
    fn fit(&self, revised: bool) -> Fit {
        let mut support = false;
        let mut incomplete = false;
        for (key, c) in &self.predictions {
            let Some(y) = self.labels.get(key) else {
                incomplete = true;
                continue;
            };
            let value = if revised {
                &c.basis.replacement
            } else {
                &c.basis.original
            };
            if y.measurement.as_ref().is_some_and(|x| x != value) {
                return Fit::Contradicts;
            }
            let awards = if revised { &c.revised } else { &c.original };
            let [claim] = awards.as_slice() else {
                incomplete = true;
                continue;
            };
            // Inactivity is not an award of zero and cannot vote in favor of
            // either interpretation. Contradictions use a cited active entitlement.
            if claim.is_empty() {
                // A positive amount not covered by any predicted entitlement
                // precludes support, without deriving NO from inactivity.
                incomplete |= !y.value.is_zero();
                continue;
            }
            match agrees(claim, y) {
                Fit::Contradicts => return Fit::Contradicts,
                Fit::Supports => support |= c.material(),
                Fit::Indeterminate => incomplete = true,
            }
        }
        if support && !incomplete {
            Fit::Supports
        } else {
            Fit::Indeterminate
        }
    }
    pub fn grade(&self) -> Grade {
        let disputed: BTreeSet<_> = self
            .labels
            .iter()
            .filter(|(_, y)| y.disputed)
            .map(|(k, _)| k.clone())
            .collect();
        let fit = |rev| {
            if disputed.is_empty() && !self.ambiguous {
                self.fit(rev)
            } else {
                Fit::Indeterminate
            }
        };
        Grade {
            original: fit(false),
            revised: fit(true),
            labels: self.labels.keys().cloned().collect(),
            affected: self
                .predictions
                .iter()
                .filter_map(|(k, c)| c.material().then_some(k.clone()))
                .collect(),
            disputed,
        }
    }
}
fn agrees(awards: &Awards, y: &Label) -> Fit {
    if awards.len() != 1 {
        return Fit::Indeterminate;
    }
    let (key, amount) = awards.first_key_value().expect("one award");
    if key.asset != y.asset {
        Fit::Indeterminate
    } else if *amount == y.value {
        Fit::Supports
    } else {
        Fit::Contradicts
    }
}

#[derive(Default)]
pub struct Feedback {
    closed: BTreeSet<Series>,
    by_edition: BTreeMap<Identity, BTreeSet<Key>>,
    observed: BTreeSet<Key>,
    panels: Vec<Panel>,
    incidence: BTreeMap<Key, Vec<usize>>,
    changed: BTreeSet<usize>,
}
impl Feedback {
    /// Maintain the reverse incidence at the same cut as the projections.
    pub fn replace(&mut self, key: &Key, old: &[Change], new: &[Change]) {
        for id in old.iter().flat_map(|c| &c.basis.editions) {
            if let Some(set) = self.by_edition.get_mut(id) {
                set.remove(key);
                if set.is_empty() {
                    self.by_edition.remove(id);
                }
            }
        }
        for id in new.iter().flat_map(|c| &c.basis.editions) {
            self.by_edition
                .entry(id.clone())
                .or_default()
                .insert(key.clone());
        }
    }
    pub fn panels(&self) -> &[Panel] {
        &self.panels
    }
    pub fn updates(&self) -> impl Iterator<Item = &Panel> {
        self.changed.iter().map(|&i| &self.panels[i])
    }
    /// Called once per physical receipt before installing any new reading.
    /// No label on that receipt may participate in generating the roster.
    pub fn advance<'a>(
        &mut self,
        view: &View,
        seq: u64,
        fixes: &BTreeSet<Key>,
        events: &[Event],
        groups: &BTreeMap<Series, BTreeSet<Key>>,
        state: impl Fn(&Key) -> Option<(&'a Series, &'a [Change])>,
    ) {
        self.changed.clear();
        for k in fixes {
            let Some((series, _)) = state(k) else {
                continue;
            };
            if self.closed.contains(series) {
                continue;
            }
            // An ICAO identifier and a CLI identifier on the same prior
            // issuer row name one trial, even if each has its own listing.
            // A newly arriving row must not coalesce two earlier trials.
            let mut names = BTreeSet::new();
            let mut keys = BTreeSet::new();
            let mut todo = vec![series.clone()];
            while let Some(s) = todo.pop() {
                if !names.insert(s.clone()) {
                    continue;
                }
                for row in view.observations(&s).iter().filter(|o| o.seq < seq) {
                    todo.extend(row.series_keys().cloned());
                }
                for key in groups.get(&s).into_iter().flatten() {
                    if !keys.insert(key.clone()) {
                        continue;
                    }
                    if let Some((_, changes)) = state(key) {
                        for id in changes.iter().flat_map(|c| &c.basis.editions) {
                            for sibling in self.by_edition.get(id).into_iter().flatten() {
                                if let Some((name, _)) = state(sibling) {
                                    todo.push(name.clone());
                                }
                            }
                        }
                    }
                }
            }
            let closed = !names.is_disjoint(&self.closed);
            self.closed.extend(names);
            if closed || !keys.is_disjoint(&self.observed) {
                continue;
            }
            let mut bundled = BTreeMap::new();
            for claim in &keys {
                let Some((_, changes)) = state(claim) else {
                    continue;
                };
                for c in changes {
                    let b = &c.basis;
                    if b.available_at > seq || b.notice_at.is_some_and(|t| t > seq) {
                        continue;
                    }
                    for edition in &b.editions {
                        let panel = bundled.entry(edition).or_insert_with(|| Panel {
                            ambiguous: false,
                            before: seq,
                            series: b.series.clone(),
                            original: b.original.clone(),
                            replacement: b.replacement.clone(),
                            editions: BTreeSet::from([edition.clone()]),
                            predictions: BTreeMap::new(),
                            labels: BTreeMap::new(),
                        });
                        if let Some(prior) = panel.predictions.insert(claim.clone(), c.clone()) {
                            if prior != *c {
                                panel.ambiguous = true;
                            }
                        }
                    }
                }
            }
            // Two bulletins challenging the identical vector are one trial.
            // Neither a second transmission nor a second publisher adds votes.
            let mut panels: Vec<Panel> = vec![];
            for p in bundled.into_values() {
                if let Some(old) = panels.iter_mut().find(|x| x.predictions == p.predictions) {
                    old.editions.extend(p.editions);
                    old.ambiguous |= p.ambiguous;
                } else {
                    panels.push(p);
                }
            }
            for p in panels {
                let id = self.panels.len();
                for member in p.predictions.keys() {
                    self.incidence.entry(member.clone()).or_default().push(id);
                }
                self.changed.insert(id);
                self.panels.push(p);
            }
        }
        for k in fixes {
            self.observed.insert(k.clone());
            let Some(rows) = self.incidence.get(k) else {
                continue;
            };
            let Some(f) = view.payout_fixes().get(k) else {
                continue;
            };
            if f.preliminary {
                continue;
            }
            let (
                Dimension::Asset { asset },
                Denominator::Of {
                    dimension: Dimension::Count,
                },
            ) = (f.unit.numerator(), f.unit.denominator())
            else {
                continue;
            };
            let y = Label {
                asset: scoped_key(asset.id()),
                value: f.unit.quantity(&f.value),
                measurement: f.stated_underlying.as_ref().and_then(|s| s.value.clone()),
                disputed: f.disputed,
            };
            for &id in rows {
                let panel = &mut self.panels[id];
                let mut label = y.clone();
                label.disputed |= panel.labels.get(k).is_some_and(|p| p.disputed);
                if panel.labels.get(k) != Some(&label) {
                    panel.labels.insert(k.clone(), label);
                    self.changed.insert(id);
                }
            }
        }
        // View tracks cash finality. Two statements can agree on paid cash
        // while disagreeing about its basis. Such a duplicate is not
        // corroboration and cannot leave the old learned preference live.
        if !fixes.is_empty() {
            for e in events {
                if let Event::Determination {
                    listing,
                    preliminary: false,
                    stated_underlying: Some(s),
                    ..
                } = e
                {
                    let k = scoped_key(listing.id());
                    for &id in self.incidence.get(&k).into_iter().flatten() {
                        if let Some(y) = self.panels[id].labels.get_mut(&k) {
                            if !y.disputed
                                && y.measurement
                                    .as_ref()
                                    .zip(s.value.as_ref())
                                    .is_some_and(|(a, b)| a != b)
                            {
                                y.disputed = true;
                                self.changed.insert(id);
                            }
                        }
                    }
                }
            }
        }
    }
}
