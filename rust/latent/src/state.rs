//! The state: one filter for each subject, the flows each subject was seen on, and the universe.
//!
//! What the state holds grows with the subjects and the flows, and not with the records: a
//! subject is its state, the stamp of its last record, its contribution to the universe and two
//! counts. The record of what happened is the tape, and the kernel keeps the record of
//! obligations; this keeps what the model needs to step and to read, and no more.
//!
//! The universe is the sum of every subject's contribution, each put on the grid, as integers.
//! Each subject's contribution is kept beside it, so a step takes the old one out and puts the
//! new one in, and the sum is exact under any order of steps.

use std::collections::{BTreeMap, BTreeSet};

use exact::evidence::Flow;
use exact::num::Mag;
use exact::view::View;

use crate::model::U;
use crate::subject::{put_bytes, Subject};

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

/// The desk's learned state.
pub struct LatentState {
    pub(crate) subjects: BTreeMap<Vec<u8>, SubjectState>,
    pub(crate) flows: BTreeMap<Vec<u8>, BTreeSet<Vec<u8>>>,
    pub(crate) universe: Vec<i64>,
    pub(crate) cut: Option<Mag>,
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
            universe: vec![0; U],
            cut: None,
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

    /// The bytes the state's contents hold on the heap: each subject's key, names, state and
    /// contribution, each flow's key and members, and the header of each. What a map's nodes
    /// leave unused is not counted.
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
            .map(|(key, members)| {
                key.capacity()
                    + members
                        .iter()
                        .map(|m| m.capacity() + std::mem::size_of::<Vec<u8>>())
                        .sum::<usize>()
            })
            .sum();
        subjects + flows + self.universe.capacity() * std::mem::size_of::<i64>()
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

/// The bytes a kept stamp holds beyond its place in the subject's part: a stamp of 2^64
/// nanoseconds or more holds its limbs on the heap.
fn stamp_bytes(stamp: &Option<Mag>) -> usize {
    match stamp {
        None => 0,
        Some(mag) => {
            let limbs = mag.limb_len();
            if limbs > 1 {
                limbs * std::mem::size_of::<u64>()
            } else {
                0
            }
        }
    }
}
