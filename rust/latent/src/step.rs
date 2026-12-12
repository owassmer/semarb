//! Stepping the latent state on canonical [`view::Event`]s and owed frames.

use std::collections::BTreeMap;

use burn::prelude::*;
use burn::tensor::{Int, TensorData};
use exact::num::Mag;
use view::{Event, Stamp, View};

use crate::encode::{self, Encoded, MEMBER, SETS, WIDTH};
use crate::model::{read_back, read_back_ints, Latent, LatentError, D, GRID, S, U};
use crate::number::{index_of, since};
use crate::state::{LatentState, SubjectState};
use crate::subject::Subject;

/// What kind of step was applied.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum What {
    Events,
    Owed,
    Pass,
}

/// Summary of one latent step.
pub struct Stepped {
    pub what: What,
    pub moved: Vec<Subject>,
    pub taken: usize,
    pub widened: usize,
}

struct Row {
    key: Vec<u8>,
    subject: Subject,
    encoded: Encoded,
    wall: Option<Mag>,
    flow: Option<String>,
    owed: bool,
}

pub(crate) struct Computed {
    pub(crate) next: Vec<f32>,
    pub(crate) contributions: Vec<i64>,
}

impl Latent {
    /// Step the state on the domain events emitted by one tape record, beside `view`.
    pub fn step(
        &self,
        state: &mut LatentState,
        view: &View,
        stamp: Stamp,
        flow: Option<&str>,
        events: &[Event],
    ) -> Result<Stepped, LatentError> {
        if events.is_empty() {
            state.cut = Some(view.cut());
            return Ok(Stepped {
                what: What::Pass,
                moved: Vec::new(),
                taken: 0,
                widened: 0,
            });
        }
        let wall = Mag::from_u64(stamp.wall_ns);
        let mut items: Vec<(usize, Subject, Vec<u8>)> = Vec::with_capacity(events.len());
        let mut rounds: Vec<Vec<usize>> = Vec::new();
        let mut last_round: BTreeMap<Vec<u8>, usize> = BTreeMap::new();
        let mut pending_reports: Vec<(exact::name::Quantity, Vec<u8>, usize)> = Vec::new();

        for (ev_idx, ev) in events.iter().enumerate() {
            for subject in Subject::of_event(ev) {
                let key = subject.key();
                if let Event::StreamTick { quantity, .. } | Event::OfficialRelease { quantity, .. } =
                    ev
                {
                    pending_reports.push((quantity.clone(), key.clone(), ev_idx));
                }
                let round = match last_round.get(&key) {
                    Some(prev) => prev + 1,
                    None => 0,
                };
                if round == rounds.len() {
                    rounds.push(Vec::new());
                }
                let item_idx = items.len();
                items.push((ev_idx, subject, key.clone()));
                rounds[round].push(item_idx);
                last_round.insert(key, round);
            }
        }
        if items.is_empty() {
            // Private/non-predictive events with zero predictive subjects must NEVER mutate
            // `state.now`, `state.subjects`, or `state.universe` (strict causal isolation).
            state.cut = Some(view.cut());
            return Ok(Stepped {
                what: What::Pass,
                moved: Vec::new(),
                taken: 0,
                widened: 0,
            });
        }

        // Pre-validate every round's encoding BEFORE mutating any state so `step()` is atomic on
        // encoding overflow errors.
        let mut encoded_rounds: Vec<Vec<Row>> = Vec::with_capacity(rounds.len());
        let mut simulated_last_wall: BTreeMap<Vec<u8>, Mag> = BTreeMap::new();
        for round in &rounds {
            let mut batch: Vec<Row> = Vec::with_capacity(round.len());
            for &idx in round {
                let (ev_idx, subject, key) = &items[idx];
                let ev = &events[*ev_idx];
                let previous = simulated_last_wall.get(key).or_else(|| {
                    state
                        .subjects
                        .get(key)
                        .and_then(|kept| kept.last_wall_ns.as_ref())
                });
                let since_ns = previous.map(|p| since(&wall, p));
                let encoded = encode::event(ev, subject, stamp, since_ns.as_ref()).map_err(|o| {
                    LatentError::Encoding {
                        kind: o.kind.index(),
                    }
                })?;
                simulated_last_wall.insert(key.clone(), wall.clone());
                batch.push(Row {
                    key: key.clone(),
                    subject: subject.clone(),
                    encoded,
                    wall: Some(wall.clone()),
                    flow: flow.map(str::to_owned),
                    owed: false,
                });
            }
            encoded_rounds.push(batch);
        }

        let mut moved: BTreeMap<Vec<u8>, Subject> = BTreeMap::new();
        for batch in encoded_rounds {
            self.run(state, batch, &mut moved)?;
        }
        // Commit report snapshots strictly AFTER all rounds succeed (atomic step invariant).
        for (quantity, key, ev_idx) in pending_reports {
            state.note_report(&quantity, &key, &events[ev_idx], stamp);
        }
        state.now = Some(wall);
        state.cut = Some(view.cut());
        Ok(Stepped {
            what: What::Events,
            moved: moved.into_values().collect(),
            taken: events.len(),
            widened: 0,
        })
    }

    /// Widen uncertainty across every subject previously observed on `flow` after an unparseable
    /// or unexpected frame.
    pub fn step_owed(
        &self,
        state: &mut LatentState,
        view: &View,
        flow: &str,
    ) -> Result<Stepped, LatentError> {
        let keys: Vec<Vec<u8>> = match state.flows.get(flow) {
            Some(members) => members.iter().cloned().collect(),
            None => Vec::new(),
        };
        let mut batch: Vec<Row> = Vec::with_capacity(keys.len());
        for key in &keys {
            let kept = state
                .subjects
                .get(key)
                .ok_or(LatentError::Range("a flow member that is no subject"))?;
            let encoded = encode::owed(&kept.subject).map_err(|o| LatentError::Encoding {
                kind: o.kind.index(),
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
        state.cut = Some(view.cut());
        Ok(Stepped {
            what: What::Owed,
            moved: moved.into_values().collect(),
            taken: 0,
            widened: keys.len(),
        })
    }

    /// Evaluate a batch of `(encoded, prior_state)` pairs on Flex, padding lone rows to 2 rows so
    /// incremental and batched replay agree to the bit.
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

pub(crate) fn on_grid_row(contributions: &[i64], i: usize) -> Result<Vec<i16>, LatentError> {
    contributions[i * U..(i + 1) * U]
        .iter()
        .map(|v| i16::try_from(*v))
        .collect::<Result<Vec<i16>, _>>()
        .map_err(|_| LatentError::Range("a contribution on the grid"))
}
