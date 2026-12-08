//! The step: what one record gave, taken into the state.
//!
//! The kernel's view hands back what each record gave (`exact::view::Gave`), once, and the step
//! takes it beside the view:
//!
//! - **A frame of the world** gave assertions, each a statement of one entry with its force. Each
//!   moves the subject its log is about. A record's assertions are taken in rounds: a round holds
//!   each subject once, and a subject's assertions go in successive rounds in the order the record
//!   gave them, so they keep their order and the subjects of a round are stepped together.
//! - **A frame not as described** owes a repair: nothing was read of it, so it is not "nothing
//!   happened". Every subject an assertion on its flow has moved may have missed a change, and
//!   each takes the owed record as an input of its own.
//! - **The desk's own acts**, as the fold judged each (the desk's instruction, and the
//!   custodian's tie, attempt and withhold of it), are counted, and move no subject: the model has
//!   no input for them yet. Of these, an attempt is the one whose bytes may have reached a venue,
//!   so it is the act the state will take first; what the act asks is the instruction's, which
//!   the view keeps under the identity the attempt names.
//!
//! A statement of an agreement's terms, or a publisher's report, also says what a read takes
//! exactly: the parameters of the terms, who reports each quantity, and each report as the record
//! that carried it. Those are kept as the kernel stated them, in record order.
//!
//! A step reads no clock: time is each record's stamp, so a replay gives what the live loop gave.
//! The state's now is the stamp of the last statement of the world it took.

use std::collections::BTreeMap;

use burn::prelude::*;
use burn::tensor::{Int, TensorData};

use exact::evidence::{Flow, Reading, Stamp};
use exact::history::{ExerciseEntry, Occurrence, PartiesEntry, VenueEntry, Written};
use exact::instant::UtcInstant;
use exact::name::Party;
use exact::num::Mag;
use exact::opt::Opt;
use exact::view::{Force, Gave, Held, View};

use crate::encode::{self, Around, Encoded, Envelope, MEMBER, SETS, WIDTH};
use crate::model::{read_back, read_back_ints, Latent, LatentError, D, GRID, S, U};
use crate::number::{index_of, since};
use crate::state::{flow_key, LatentState, SubjectState};
use crate::subject::Subject;

/// One statement of the world, as the step takes it: the entry, the instant it is valid at where
/// the message said one, the flow and stamp of the record that established it, the party who
/// spoke it, and its force.
#[derive(Clone, Copy)]
pub struct Record<'a> {
    pub occurrence: &'a Occurrence,
    pub valid: &'a Opt<UtcInstant>,
    pub flow: &'a Flow,
    pub stamp: &'a Stamp,
    pub party: &'a Party,
    pub force: Force,
}

impl<'a> Record<'a> {
    /// An assertion the view holds, with its force.
    pub fn of(held: &'a Held) -> Record<'a> {
        let stated = held.stated();
        Record {
            occurrence: stated.occurrence(),
            valid: stated.valid(),
            flow: stated.flow(),
            stamp: stated.stamp(),
            party: stated.party(),
            force: held.force(),
        }
    }
}

/// Which of the things a record can give it gave.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum What {
    World,
    Instructed,
    Tied,
    Attempted,
    Withheld,
    Holding,
    Owed,
}

/// What a step did.
pub struct Stepped {
    pub what: What,
    /// The subjects whose state moved, each once, in the order of their keys, which carries
    /// nothing.
    pub moved: Vec<Subject>,
    /// How many statements of the world the state took.
    pub taken: usize,
    /// How many subjects an owed record reached.
    pub widened: usize,
}

fn nothing(what: What) -> Stepped {
    Stepped {
        what,
        moved: Vec::new(),
        taken: 0,
        widened: 0,
    }
}

/// One row of a round: the subject it moves, the record as encoded, and what the subject keeps
/// of the record besides.
struct Row {
    key: Vec<u8>,
    subject: Subject,
    encoded: Encoded,
    wall: Option<Mag>,
    flow: Option<Vec<u8>>,
    owed: bool,
}

/// What the cell gives each row of a round: the next state of the row's subject, and its
/// contribution to the universe in steps of the grid, row by row.
pub(crate) struct Computed {
    pub(crate) next: Vec<f32>,
    pub(crate) contributions: Vec<i64>,
}

/// What a record says that a read takes exactly, kept under the key of the subject it moves: the
/// parameters an agreement's terms state, its whole specification where it begins, or a
/// publisher's report of a quantity.
fn note(state: &mut LatentState, record: &Record, key: &[u8]) {
    match &record.occurrence.written {
        Written::Publisher {
            party: _,
            quantity,
            entry: _,
        } => state.note_report(quantity, key, record),
        Written::Venue { listing: _, entry } => match entry {
            VenueEntry::ListingTerms {
                params,
                legs: _,
                trading_state: _,
            } => state.state_params(key, params),
            VenueEntry::BookSnapshot { .. }
            | VenueEntry::LevelNow { .. }
            | VenueEntry::LevelChange { .. }
            | VenueEntry::RowInserted { .. }
            | VenueEntry::RowUpdated { .. }
            | VenueEntry::RowDeleted { .. }
            | VenueEntry::Trade { .. }
            | VenueEntry::Fill { .. }
            | VenueEntry::InterestStep { .. }
            | VenueEntry::Refusal { .. }
            | VenueEntry::Attestation { .. } => {}
        },
        Written::Power {
            agreement: _,
            provision: _,
            entry,
        } => match entry {
            ExerciseEntry::Amend {
                updated_params,
                updated_legs: _,
            } => state.state_params(key, updated_params),
            ExerciseEntry::Fix { .. }
            | ExerciseEntry::Convert { .. }
            | ExerciseEntry::Halt { .. }
            | ExerciseEntry::Bust { .. }
            | ExerciseEntry::Liquidate { .. }
            | ExerciseEntry::Terminate { .. } => {}
        },
        Written::Parties {
            agreement: _,
            entry,
        } => match entry {
            PartiesEntry::Begun {
                spec,
                effective_at: _,
            } => state.specify(key, &spec.params),
            PartiesEntry::RoleAssigned { .. } | PartiesEntry::Ended { .. } => {}
        },
        Written::Rail { .. } | Written::Keeper { .. } | Written::Issuer { .. } => {}
    }
}

impl Latent {
    /// What one record gave, taken into the state. `view` is the view that took the record, and
    /// the state records its cut.
    pub fn step(
        &self,
        state: &mut LatentState,
        view: &View,
        gave: &Gave,
    ) -> Result<Stepped, LatentError> {
        let stepped = match gave {
            Gave::World { held } => {
                let records: Vec<Record> = held.iter().map(Record::of).collect();
                self.advance(state, &records)?
            }
            Gave::Instructed {
                instruction: _,
                judged: _,
            } => nothing(What::Instructed),
            Gave::Tied { tie: _, verdict: _ } => nothing(What::Tied),
            Gave::Attempted {
                attempt: _,
                used: _,
                asks: _,
            } => nothing(What::Attempted),
            Gave::Withheld {
                withhold: _,
                used: _,
            } => nothing(What::Withheld),
            Gave::Holding { holding: _ } => nothing(What::Holding),
            Gave::Owed { owed } => {
                self.widen(state, owed.flow(), owed.reading(), owed.place().len())?
            }
        };
        state.cut = Some(view.next().clone());
        Ok(stepped)
    }

    /// Statements of the world, each moving the subject its log is about.
    pub fn advance(
        &self,
        state: &mut LatentState,
        records: &[Record],
    ) -> Result<Stepped, LatentError> {
        let mut rounds: Vec<Vec<usize>> = Vec::new();
        let mut last_round: BTreeMap<Vec<u8>, usize> = BTreeMap::new();
        let mut subjects: Vec<(Subject, Vec<u8>)> = Vec::with_capacity(records.len());
        for (i, record) in records.iter().enumerate() {
            let subject = Subject::of(&record.occurrence.written);
            let key = subject.key();
            note(state, record, &key);
            let round = match last_round.get(&key) {
                Some(previous) => previous + 1,
                None => 0,
            };
            if round == rounds.len() {
                rounds.push(Vec::new());
            }
            rounds[round].push(i);
            last_round.insert(key.clone(), round);
            subjects.push((subject, key));
        }
        let mut moved: BTreeMap<Vec<u8>, Subject> = BTreeMap::new();
        for round in &rounds {
            let mut batch: Vec<Row> = Vec::with_capacity(round.len());
            for &i in round {
                let record = &records[i];
                let (subject, key) = &subjects[i];
                let previous = match state.subjects.get(key) {
                    Some(kept) => kept.last_wall_ns.as_ref(),
                    None => None,
                };
                let around = Around {
                    subject,
                    speaker: Some(record.party),
                };
                let envelope = Envelope {
                    force: Some(record.force),
                    flow: record.flow,
                    stamp: Some(record.stamp),
                    since: previous.map(|p| since(&record.stamp.wall_ns, p)),
                    valid: record.valid,
                    key: Some(&record.occurrence.key),
                };
                let encoded =
                    encode::entry(record.occurrence, &around, &envelope).map_err(|o| {
                        LatentError::Encoding {
                            kind: o.kind.index(),
                        }
                    })?;
                batch.push(Row {
                    key: key.clone(),
                    subject: subject.clone(),
                    encoded,
                    wall: Some(record.stamp.wall_ns.clone()),
                    flow: Some(flow_key(record.flow)),
                    owed: false,
                });
            }
            self.run(state, batch, &mut moved)?;
        }
        if let Some(last) = records.last() {
            state.now = Some(last.stamp.wall_ns.clone());
        }
        Ok(Stepped {
            what: What::World,
            moved: moved.into_values().collect(),
            taken: records.len(),
            widened: 0,
        })
    }

    /// A frame not as described on a flow: every subject seen on that flow takes it.
    pub fn widen(
        &self,
        state: &mut LatentState,
        flow: &Flow,
        reading: &Reading,
        depth: usize,
    ) -> Result<Stepped, LatentError> {
        let keys: Vec<Vec<u8>> = match state.flows.get(&flow_key(flow)) {
            Some(members) => members.iter().cloned().collect(),
            None => Vec::new(),
        };
        let unsaid: Opt<UtcInstant> = Opt::None;
        let mut batch: Vec<Row> = Vec::with_capacity(keys.len());
        for key in &keys {
            let kept = state
                .subjects
                .get(key)
                .ok_or(LatentError::Range("a flow's member that is no subject"))?;
            let around = Around {
                subject: &kept.subject,
                speaker: None,
            };
            let envelope = Envelope {
                force: None,
                flow,
                stamp: None,
                since: None,
                valid: &unsaid,
                key: None,
            };
            let encoded = encode::owed(&around, &envelope, reading, depth).map_err(|o| {
                LatentError::Encoding {
                    kind: o.kind.index(),
                }
            })?;
            batch.push(Row {
                key: key.clone(),
                subject: kept.subject.clone(),
                encoded,
                wall: None,
                flow: None,
                owed: true,
            });
        }
        let mut moved: BTreeMap<Vec<u8>, Subject> = BTreeMap::new();
        if !batch.is_empty() {
            self.run(state, batch, &mut moved)?;
        }
        Ok(Stepped {
            what: What::Owed,
            moved: moved.into_values().collect(),
            taken: 0,
            widened: keys.len(),
        })
    }

    /// Each row's record taken by the state the row gives, all together, and nothing kept: the
    /// next state of each row and its contribution on the grid. A lone row is stepped beside a
    /// padding row, whose result is not given, since a product of one row takes another path
    /// than a product of two.
    pub(crate) fn compute(&self, rows: &[(&Encoded, &[f32])]) -> Result<Computed, LatentError> {
        let n = rows.len();
        let padded = n.max(2);
        let device = &self.device;
        let mut kinds: Vec<i64> = Vec::with_capacity(padded);
        let mut coordinates: Vec<f32> = Vec::with_capacity(padded * WIDTH);
        let mut states: Vec<f32> = Vec::with_capacity(padded * D);
        let mut members: Vec<f32> = Vec::new();
        let mut member_sets: Vec<i64> = Vec::new();
        let mut owners: Vec<usize> = Vec::new();
        for (i, (encoded, prior)) in rows.iter().enumerate() {
            kinds.push(index_of(encoded.kind.index()));
            coordinates.extend_from_slice(&encoded.row);
            states.extend_from_slice(prior);
            for member in &encoded.members {
                members.extend_from_slice(&member.at);
                member_sets.push(index_of(member.set.index()));
                owners.push(i * SETS + member.set.index());
            }
        }
        let padding = padded - n;
        kinds.extend(std::iter::repeat_n(0, padding));
        coordinates.extend(std::iter::repeat_n(0.0, padding * WIDTH));
        for _ in 0..padding {
            states.extend_from_slice(&self.initial);
        }
        let sets = if owners.is_empty() {
            Tensor::<2>::zeros([padded, SETS * S], device)
        } else {
            let count = owners.len();
            let mut assignment = vec![0.0f32; padded * SETS * count];
            for (j, owner) in owners.iter().enumerate() {
                assignment[owner * count + j] = 1.0;
            }
            self.weights.sets(
                Tensor::from_data(TensorData::new(members, [count, MEMBER]), device),
                Tensor::<1, Int>::from_data(TensorData::new(member_sets, [count]), device),
                Tensor::from_data(TensorData::new(assignment, [padded * SETS, count]), device),
                padded,
            )
        };
        let kinds = Tensor::<1, Int>::from_data(TensorData::new(kinds, [padded]), device);
        let rows_in = Tensor::from_data(TensorData::new(coordinates, [padded, WIDTH]), device);
        let x = self.weights.encode(kinds, rows_in, sets);
        let h = Tensor::<2>::from_data(TensorData::new(states, [padded, D]), device);
        let next = self.weights.cell(h, x);
        let contributions = read_back_ints(
            self.weights
                .contribution(next.clone())
                .mul_scalar(GRID)
                .round()
                .int(),
        )?;
        let next = read_back(next)?;
        Ok(Computed {
            next,
            contributions,
        })
    }

    /// One round: each row's subject stepped together, and the universe moved by the difference
    /// of each subject's contributions.
    fn run(
        &self,
        state: &mut LatentState,
        batch: Vec<Row>,
        moved: &mut BTreeMap<Vec<u8>, Subject>,
    ) -> Result<(), LatentError> {
        let computed = {
            let rows: Vec<(&Encoded, &[f32])> = batch
                .iter()
                .map(|row| {
                    let prior: &[f32] = match state.subjects.get(&row.key) {
                        Some(kept) => &kept.state,
                        None => &self.initial,
                    };
                    (&row.encoded, prior)
                })
                .collect();
            self.compute(&rows)?
        };
        for (i, row) in batch.into_iter().enumerate() {
            let contribution = on_grid_row(&computed.contributions, i)?;
            let kept = state
                .subjects
                .entry(row.key.clone())
                .or_insert_with(|| SubjectState::new(row.subject.clone(), &self.initial));
            for (j, (new, old)) in contribution.iter().zip(&kept.contribution).enumerate() {
                state.universe[j] += i64::from(*new) - i64::from(*old);
            }
            kept.contribution = contribution;
            kept.state = computed.next[i * D..(i + 1) * D].to_vec();
            if row.owed {
                kept.owed += 1;
            } else {
                kept.records += 1;
            }
            if let Some(wall) = row.wall {
                kept.last_wall_ns = Some(wall);
            }
            if let Some(flow) = row.flow {
                state.flows.entry(flow).or_default().insert(row.key.clone());
            }
            moved.insert(row.key, row.subject);
        }
        Ok(())
    }
}

/// Row `i`'s contribution to the universe, each coordinate a whole number of steps of the grid
/// that an `i16` holds.
pub(crate) fn on_grid_row(contributions: &[i64], i: usize) -> Result<Vec<i16>, LatentError> {
    contributions[i * U..(i + 1) * U]
        .iter()
        .map(|v| i16::try_from(*v))
        .collect::<Result<Vec<i16>, _>>()
        .map_err(|_| LatentError::Range("a contribution on the grid"))
}
