//! The state: one filter for each subject, the flows each subject was seen on, what each
//! agreement's terms state, who reports each quantity and what each last reported, and the
//! universe.
//!
//! What the state holds grows with the subjects and the flows, and not with the records: a
//! subject is its state, the stamp of its last record, its contribution to the universe and two
//! counts. The record of what happened is the tape, and the kernel keeps the record of
//! obligations; this keeps what the model needs to step and to read, and no more.
//!
//! What a read takes exactly is kept exactly, as the kernel stated it: each agreement's terms, by
//! the quantity each parameter is; for each quantity, the subjects that are it as a publisher
//! reports it; and each such subject's last report of a number, as the record that carried it,
//! which is what a branch moves. So a read of a listing that settles on an index meets its terms whole and
//! every publisher's report of that index, and no other subject, whatever the names are.
//!
//! The universe is the sum of every subject's contribution, each put on the grid, as integers.
//! Each subject's contribution is kept beside it, so a step takes the old one out and puts the
//! new one in, and the sum is exact under any order of steps.

use std::collections::{BTreeMap, BTreeSet};

use exact::evidence::{Flow, Stamp};
use exact::history::{Occurrence, ReportEntry, Reported, Written};
use exact::instant::UtcInstant;
use exact::name::{Party, Quantity, Scoped};
use exact::num::{Mag, Q};
use exact::opt::Opt;
use exact::schema::{Param, ParamValue};
use exact::view::{Force, View};

use crate::model::U;
use crate::step::Record;
use crate::subject::{put_bytes, quantity_key, Subject};

/// One subject's part of the state.
pub struct SubjectState {
    pub(crate) subject: Subject,
    pub(crate) state: Vec<f32>,
    pub(crate) contribution: Vec<i16>,
    pub(crate) last_wall_ns: Option<Mag>,
    pub(crate) records: u64,
    pub(crate) owed: u64,
}

impl SubjectState {
    pub(crate) fn new(subject: Subject, initial: &[f32]) -> SubjectState {
        SubjectState {
            subject,
            state: initial.to_vec(),
            contribution: vec![0; U],
            last_wall_ns: None,
            records: 0,
            owed: 0,
        }
    }

    pub fn subject(&self) -> &Subject {
        &self.subject
    }

    /// The subject's state: the filter's coordinates after its last record.
    pub fn state(&self) -> &[f32] {
        &self.state
    }

    /// Its contribution to the universe, in steps of the grid.
    pub fn contribution(&self) -> &[i16] {
        &self.contribution
    }

    /// How many of its records the state has taken.
    pub fn records(&self) -> u64 {
        self.records
    }

    /// How many records it has been owed: frames on a flow it was seen on that were not as
    /// described.
    pub fn owed(&self) -> u64 {
        self.owed
    }
}

/// A publisher's last report of a number, as the record that carried it.
pub(crate) struct Report {
    pub(crate) occurrence: Occurrence,
    pub(crate) valid: Opt<UtcInstant>,
    pub(crate) flow: Flow,
    pub(crate) stamp: Stamp,
    pub(crate) party: Party,
    pub(crate) force: Force,
}

impl Report {
    fn of(record: &Record) -> Report {
        Report {
            occurrence: record.occurrence.clone(),
            valid: record.valid.clone(),
            flow: record.flow.clone(),
            stamp: record.stamp.clone(),
            party: record.party.clone(),
            force: record.force,
        }
    }
}

/// The desk's learned state.
pub struct LatentState {
    pub(crate) subjects: BTreeMap<Vec<u8>, SubjectState>,
    pub(crate) flows: BTreeMap<Vec<u8>, BTreeSet<Vec<u8>>>,
    /// For each agreement, the parameters its terms state, by the quantity each parameter is.
    pub(crate) terms: BTreeMap<Vec<u8>, BTreeMap<Vec<u8>, Param>>,
    /// For each quantity, the subjects that are it as a publisher reports it.
    pub(crate) reporters: BTreeMap<Vec<u8>, BTreeSet<Vec<u8>>>,
    /// For each subject that is a quantity as a publisher reports it, its last report, where that
    /// was of a number.
    pub(crate) reports: BTreeMap<Vec<u8>, Report>,
    pub(crate) universe: Vec<i64>,
    pub(crate) cut: Option<Mag>,
    /// The stamp of the last statement of the world the state took: its now.
    pub(crate) now: Option<Mag>,
}

impl Default for LatentState {
    fn default() -> Self {
        LatentState::new()
    }
}

impl LatentState {
    /// The state before any record.
    pub fn new() -> LatentState {
        LatentState {
            subjects: BTreeMap::new(),
            flows: BTreeMap::new(),
            terms: BTreeMap::new(),
            reporters: BTreeMap::new(),
            reports: BTreeMap::new(),
            universe: vec![0; U],
            cut: None,
            now: None,
        }
    }

    /// A record that gave the state nothing (a part of a unit, the tape's custody records, a
    /// run's beginning or end): the state has read through the view's cut after it, and nothing
    /// else moves. A run's end and the next run's beginning reach each subject through its own
    /// next record, as the time since its previous one; the books a gap leaves stale are the
    /// kernel's, whose book law answers not fixed until a whole statement re-anchors each.
    pub fn pass(&mut self, view: &View) {
        self.cut = Some(view.next().clone());
    }

    /// The parameters a statement of an agreement's terms says, each now as it says. A parameter
    /// the statement does not say is as it was.
    pub(crate) fn state_params(&mut self, agreement: &[u8], params: &[Param]) {
        let empty = {
            let stated = self.terms.entry(agreement.to_vec()).or_default();
            for param in params {
                let value = match &param.value {
                    ParamValue::Inline { source, text: _ } => ParamValue::Source {
                        source: source.clone(),
                    },
                    value => value.clone(),
                };
                stated.insert(
                    quantity_key(&param.quantity),
                    Param {
                        quantity: param.quantity.clone(),
                        value,
                    },
                );
            }
            stated.is_empty()
        };
        if empty {
            self.terms.remove(agreement);
        }
    }

    /// An agreement's whole specification: its parameters are these and no others.
    pub(crate) fn specify(&mut self, agreement: &[u8], params: &[Param]) {
        self.terms.remove(agreement);
        self.state_params(agreement, params);
    }

    /// A publisher's report of a quantity: the subject is that quantity as the publisher
    /// reports it, and this record is its last report, kept where it is of a number.
    pub(crate) fn note_report(&mut self, quantity: &Quantity, subject: &[u8], record: &Record) {
        self.reporters
            .entry(quantity_key(quantity))
            .or_default()
            .insert(subject.to_vec());
        if reports_a_number(&record.occurrence.written) {
            self.reports.insert(subject.to_vec(), Report::of(record));
        } else {
            self.reports.remove(subject);
        }
    }

    /// The parameters an agreement's terms state, in the order of the bytes their quantities are
    /// kept under, which carries nothing.
    pub(crate) fn terms_of(&self, agreement: &[u8]) -> Vec<&Param> {
        match self.terms.get(agreement) {
            Some(stated) => stated.values().collect(),
            None => Vec::new(),
        }
    }

    /// The subjects a read of an agreement fuses: each publisher's report of each quantity a
    /// parameter of its terms holds, each once, in the order of their keys, which carries
    /// nothing.
    pub(crate) fn related(&self, agreement: &[u8]) -> Vec<Vec<u8>> {
        let mut out: BTreeSet<Vec<u8>> = BTreeSet::new();
        if let Some(stated) = self.terms.get(agreement) {
            for param in stated.values() {
                if let ParamValue::Quantity { quantity } = &param.value {
                    if let Some(subjects) = self.reporters.get(&quantity_key(quantity)) {
                        out.extend(subjects.iter().cloned());
                    }
                }
            }
        }
        out.into_iter().collect()
    }

    pub fn subject(&self, subject: &Subject) -> Option<&SubjectState> {
        self.subjects.get(&subject.key())
    }

    /// Every subject's part, in the order of the bytes they are kept under, which carries nothing.
    pub fn subjects(&self) -> impl Iterator<Item = &SubjectState> {
        self.subjects.values()
    }

    pub fn len(&self) -> usize {
        self.subjects.len()
    }

    pub fn is_empty(&self) -> bool {
        self.subjects.is_empty()
    }

    /// The universe: the sum of every subject's contribution, in steps of the grid.
    pub fn universe(&self) -> &[i64] {
        &self.universe
    }

    /// The cut the state has taken every record before: the view's, after the last step.
    pub fn cut(&self) -> Option<&Mag> {
        self.cut.as_ref()
    }

    /// The stamp of the last statement of the world the state took, in nanoseconds of its
    /// writer's wall clock.
    pub fn now(&self) -> Option<&Mag> {
        self.now.as_ref()
    }

    /// The bytes the state's contents hold on the heap: each subject's key, names, state and
    /// contribution; each flow's key and members; each agreement's terms, each parameter with its
    /// names and numbers; who reports each quantity; each last report, with the names, texts and
    /// number of its record; and the header of each. What a map's nodes leave unused is not
    /// counted, and neither is what a report's unit and key hold beyond their place in it.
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
                    + stamp_bytes(&s.last_wall_ns)
            })
            .sum();
        let flows: usize = self
            .flows
            .iter()
            .map(|(key, members)| key.capacity() + key_set_bytes(members))
            .sum();
        let terms: usize = self
            .terms
            .iter()
            .map(|(key, stated)| {
                key.capacity()
                    + stated
                        .iter()
                        .map(|(q, p)| {
                            q.capacity() + std::mem::size_of::<Vec<u8>>() + param_bytes(p)
                        })
                        .sum::<usize>()
            })
            .sum();
        let reporters: usize = self
            .reporters
            .iter()
            .map(|(key, members)| key.capacity() + key_set_bytes(members))
            .sum();
        let reports: usize = self
            .reports
            .iter()
            .map(|(key, report)| {
                key.capacity() + std::mem::size_of::<Vec<u8>>() + report_bytes(report)
            })
            .sum();
        subjects
            + flows
            + terms
            + reporters
            + reports
            + self.universe.capacity() * std::mem::size_of::<i64>()
    }
}

/// Whether an entry is a publisher's report of a number, which is what a branch moves.
fn reports_a_number(written: &Written) -> bool {
    match written {
        Written::Publisher {
            party: _,
            quantity: _,
            entry: ReportEntry {
                reported,
                revises: _,
            },
        } => matches!(reported, Reported::Number { .. }),
        Written::Power { .. }
        | Written::Venue { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => false,
    }
}

/// The bytes a flow is kept under: its kind, then its origin and channel.
pub(crate) fn flow_key(flow: &Flow) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    match flow {
        Flow::Received { origin, channel } => {
            out.push(0);
            put_bytes(&mut out, origin.bytes());
            put_bytes(&mut out, channel.bytes());
        }
        Flow::Sent { origin, channel } => {
            out.push(1);
            put_bytes(&mut out, origin.bytes());
            put_bytes(&mut out, channel.bytes());
        }
        Flow::Stated { channel } => {
            out.push(2);
            put_bytes(&mut out, channel.bytes());
        }
    }
    out
}

fn key_set_bytes(members: &BTreeSet<Vec<u8>>) -> usize {
    members
        .iter()
        .map(|m| m.capacity() + std::mem::size_of::<Vec<u8>>())
        .sum()
}

/// The bytes a natural number holds beyond its place: one limb is held in place, and more are
/// held on the heap.
fn mag_bytes(mag: &Mag) -> usize {
    let limbs = mag.limb_len();
    if limbs > 1 {
        limbs * std::mem::size_of::<u64>()
    } else {
        0
    }
}

/// The bytes a kept stamp holds beyond its place in the subject's part.
fn stamp_bytes(stamp: &Option<Mag>) -> usize {
    match stamp {
        None => 0,
        Some(mag) => mag_bytes(mag),
    }
}

fn q_bytes(q: &Q) -> usize {
    match q {
        Q::Zero => 0,
        Q::Of { sign: _, size } => {
            mag_bytes(size.numer().as_mag()) + mag_bytes(size.denom().as_mag())
        }
    }
}

fn scoped_bytes(scoped: &Scoped) -> usize {
    scoped.registry().len() + scoped.code().len()
}

/// A parameter, with the bytes of its names and numbers.
fn param_bytes(param: &Param) -> usize {
    let held = match &param.value {
        ParamValue::Scalar { value } => q_bytes(value),
        ParamValue::Instant { value } => scoped_bytes(value.clock().id()),
        ParamValue::Asset { asset } => scoped_bytes(asset.id()),
        ParamValue::Quantity { quantity } => scoped_bytes(quantity.id()),
        ParamValue::Flag { value: _ } => 0,
        ParamValue::Agreement { agreement } => scoped_bytes(agreement.id()),
        ParamValue::Source { source } => scoped_bytes(source.id()),
        ParamValue::Inline { source, text } => scoped_bytes(source.id()) + text.bytes().len(),
        ParamValue::Legs { items } => items
            .iter()
            .map(|leg| std::mem::size_of_val(leg) + scoped_bytes(leg.instrument.id()))
            .sum(),
    };
    std::mem::size_of::<Param>() + scoped_bytes(param.quantity.id()) + held
}

/// A last report, with the bytes of its names, its texts and its number.
fn report_bytes(report: &Report) -> usize {
    let flow = match &report.flow {
        Flow::Received { origin, channel } | Flow::Sent { origin, channel } => {
            origin.bytes().len() + channel.bytes().len()
        }
        Flow::Stated { channel } => channel.bytes().len(),
    };
    let written = match &report.occurrence.written {
        Written::Publisher {
            party,
            quantity,
            entry: ReportEntry {
                reported,
                revises: _,
            },
        } => {
            let number = match reported {
                Reported::Number { value, unit: _ } => q_bytes(value),
                Reported::Code { code } => scoped_bytes(code),
                Reported::Instant { at } => scoped_bytes(at.clock().id()),
            };
            scoped_bytes(party.id()) + scoped_bytes(quantity.id()) + number
        }
        Written::Power { .. }
        | Written::Venue { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => 0,
    };
    std::mem::size_of::<Report>()
        + scoped_bytes(report.party.id())
        + flow
        + written
        + mag_bytes(&report.stamp.wall_ns)
        + mag_bytes(&report.stamp.monotonic_ns)
}
