//! The latent state: per-subject filters, publisher quantity index, latest
//! report snapshots for counterfactual branching, and the exact $2^{-12}$ grid universe sum.

use std::collections::{BTreeMap, BTreeSet};

use exact::name::Quantity;
use exact::num::Mag;
use exact::schema::{Param, ParamValue};
use view::{Event, Stamp, View};

use crate::model::U;
use crate::subject::{quantity_key, Subject};

/// One subject's filter state.
pub struct SubjectState {
    pub(crate) subject: Subject,
    pub(crate) state: Vec<f32>,
    pub(crate) contribution: Vec<i16>,
    pub(crate) last_wall_ns: Option<Mag>,
    pub(crate) records: u64,
}

impl SubjectState {
    pub(crate) fn new(subject: Subject, initial: &[f32]) -> SubjectState {
        SubjectState {
            subject,
            state: initial.to_vec(),
            contribution: vec![0; U],
            last_wall_ns: None,
            records: 0,
        }
    }

    pub fn subject(&self) -> &Subject {
        &self.subject
    }

    pub fn state(&self) -> &[f32] {
        &self.state
    }

    pub fn contribution(&self) -> &[i16] {
        &self.contribution
    }

    pub fn records(&self) -> u64 {
        self.records
    }
}

/// A publisher's latest `Event::Report` retained for counterfactual `Branch` evaluation.
pub(crate) struct ReportSnapshot {
    pub(crate) event: Event,
    pub(crate) stamp: Stamp,
}

/// The desk's learned state across all subjects.
pub struct LatentState {
    pub(crate) encoder: Option<[u8; 32]>,
    // Allocated only on the offline training cursor, never on the live decision state.
    pub(crate) training: Option<BTreeMap<Vec<u8>, Vec<crate::encode::Encoded>>>,
    pub(crate) subjects: BTreeMap<Vec<u8>, SubjectState>,
    pub(crate) reporters: BTreeMap<Vec<u8>, BTreeSet<Vec<u8>>>,
    pub(crate) reports: BTreeMap<Vec<u8>, ReportSnapshot>,
    pub(crate) universe: Vec<i64>,
    /// Number of filters contributing to the universe mean, excluding interventions.
    pub(crate) world_len: usize,
    pub(crate) cut: Option<Mag>,
    pub(crate) now: Option<Mag>,
}

impl Default for LatentState {
    fn default() -> Self {
        LatentState::new()
    }
}

impl LatentState {
    pub fn new() -> LatentState {
        LatentState {
            encoder: None,
            training: None,
            subjects: BTreeMap::new(),
            reporters: BTreeMap::new(),
            reports: BTreeMap::new(),
            universe: vec![0; U],
            world_len: 0,
            cut: None,
            now: None,
        }
    }

    /// Record the exact public recurrent inputs while re-folding a training prefix.
    pub fn training_replay() -> LatentState {
        Self {
            training: Some(BTreeMap::new()),
            ..Self::new()
        }
    }

    /// Record a cut advance when a tape record produced no domain events.
    pub fn pass(&mut self, view: &View) {
        self.cut = Some(view.cut());
    }

    pub(crate) fn note_report(
        &mut self,
        quantity: &Quantity,
        subject_key: &[u8],
        event: &Event,
        stamp: Stamp,
    ) {
        self.reporters
            .entry(quantity_key(quantity))
            .or_default()
            .insert(subject_key.to_vec());
        self.reports.insert(
            subject_key.to_vec(),
            ReportSnapshot {
                event: event.clone(),
                stamp,
            },
        );
    }

    /// Resolve declared relationships against the current public subject bank.
    pub(crate) fn related(
        &self,
        terms: &[Param],
        source: Option<&exact::name::Source>,
        own: &Subject,
    ) -> Vec<Vec<u8>> {
        let mut out: BTreeSet<Vec<u8>> = BTreeSet::new();
        if let Some(source) = source {
            let key = Subject::Source(source.clone()).key();
            if self.subjects.contains_key(&key) {
                out.insert(key);
            }
        }
        for param in terms {
            if let ParamValue::Inline { source, .. } | ParamValue::Source { source } = &param.value
            {
                let key = Subject::Source(source.clone()).key();
                if self.subjects.contains_key(&key) {
                    out.insert(key);
                }
            }
            if let ParamValue::Agreement { agreement } = &param.value {
                let key = Subject::Agreement(agreement.clone()).key();
                if self.subjects.contains_key(&key) && key != own.key() {
                    out.insert(key);
                }
            }
            if let ParamValue::Quantity { quantity } = &param.value {
                if let Some(subjects) = self.reporters.get(&quantity_key(quantity)) {
                    out.extend(subjects.iter().cloned());
                }
            }
        }
        out.into_iter().collect()
    }

    pub fn subject(&self, subject: &Subject) -> Option<&SubjectState> {
        self.subjects.get(&subject.key())
    }

    pub fn subjects(&self) -> impl Iterator<Item = &SubjectState> {
        self.subjects.values()
    }

    pub fn len(&self) -> usize {
        self.subjects.len()
    }

    pub fn is_empty(&self) -> bool {
        self.subjects.is_empty()
    }

    /// Number of exogenous subjects visible to an unconditional forecast.
    pub fn world_len(&self) -> usize {
        self.world_len
    }

    pub fn universe(&self) -> &[i64] {
        &self.universe
    }

    pub fn cut(&self) -> Option<&Mag> {
        self.cut.as_ref()
    }

    pub fn now(&self) -> Option<&Mag> {
        self.now.as_ref()
    }

    pub fn heap_bytes(&self) -> usize {
        let subject_part = std::mem::size_of::<SubjectState>() + std::mem::size_of::<Vec<u8>>();
        let subjects: usize = self
            .subjects
            .iter()
            .map(|(key, s)| {
                subject_part
                    + key.capacity()
                    + s.subject.name_bytes()
                    + s.state.capacity() * std::mem::size_of::<f32>()
                    + s.contribution.capacity() * std::mem::size_of::<i16>()
            })
            .sum();
        let reporters: usize = self
            .reporters
            .iter()
            .map(|(k, members)| k.capacity() + members.iter().map(Vec::capacity).sum::<usize>())
            .sum();
        let reports: usize = self
            .reports
            .keys()
            .map(|k| k.capacity() + std::mem::size_of::<ReportSnapshot>())
            .sum();
        subjects + reporters + reports + self.universe.capacity() * std::mem::size_of::<i64>()
    }
}
