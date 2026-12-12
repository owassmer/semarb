//! Stepping the latent state on canonical [`view::Event`]s.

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
    Pass,
}

/// Summary of one latent step.
pub struct Stepped {
    pub what: What,
    pub moved: Vec<Subject>,
    pub taken: usize,
}

struct Row {
    key: Vec<u8>,
    subject: Subject,
    encoded: Encoded,
    wall: Option<Mag>,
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
        _flow: Option<&str>,
        events: &[Event],
    ) -> Result<Stepped, LatentError> {
        if state
            .encoder
            .is_some_and(|digest| digest != self.encoder_digest)
        {
            return Err(LatentError::Range("state belongs to another encoder"));
        }
        if events.is_empty() {
            state.cut = Some(view.cut());
            return Ok(Stepped {
                what: What::Pass,
                moved: Vec::new(),
                taken: 0,
            });
        }
        let wall = Mag::from_u64(stamp.wall_ns);
        let mut items: Vec<(usize, Subject, Vec<u8>)> = Vec::with_capacity(events.len());
        let mut rounds: Vec<Vec<usize>> = Vec::new();
        let mut last_round: BTreeMap<Vec<u8>, usize> = BTreeMap::new();
        let mut pending_reports: Vec<(exact::name::Quantity, Vec<u8>, usize)> = Vec::new();

        let mut advances_world = false;
        for (ev_idx, ev) in events.iter().enumerate() {
            // A forecast is an output, not fresh evidence. Preserve the shape check before
            // any recurrent update without conditioning a new forecast on the previous one.
            if let Event::ForecastIssued { probabilities, .. } = ev {
                if probabilities.is_empty()
                    || probabilities.iter().any(exact::num::Q::is_negative)
                    || probabilities
                        .iter()
                        .fold(exact::num::Q::zero(), |sum, p| sum.add(p))
                        != exact::num::Q::one()
                {
                    return Err(LatentError::Range("invalid forecast distribution"));
                }
            }
            for subject in Subject::of_event(ev) {
                advances_world |= subject.is_world();
                let key = subject.key();
                if let Event::StreamTick { quantity, .. }
                | Event::OfficialRelease { quantity, .. } = ev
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
            state.pass(view);
            return Ok(Stepped {
                what: What::Pass,
                moved: Vec::new(),
                taken: 0,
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
                let encoded = encode::event(ev, subject, stamp, since_ns.as_ref(), view)
                    .map_err(|o| LatentError::Encoding {
                        kind: o.kind.index(),
                    })?
                    .ok_or(LatentError::Range(
                        "private event routed to a learned subject",
                    ))?;
                simulated_last_wall.insert(key.clone(), wall.clone());
                batch.push(Row {
                    key: key.clone(),
                    subject: subject.clone(),
                    encoded,
                    wall: Some(wall.clone()),
                });
            }
            encoded_rounds.push(batch);
        }

        let mut moved: BTreeMap<Vec<u8>, Subject> = BTreeMap::new();
        for batch in encoded_rounds {
            self.run(state, batch, &mut moved)?;
        }
        state.encoder = Some(self.encoder_digest);
        // Commit report snapshots strictly AFTER all rounds succeed (atomic step invariant).
        for (quantity, key, ev_idx) in pending_reports {
            state.note_report(&quantity, &key, &events[ev_idx], stamp);
        }
        // Private receipts must not move the time features of a public read. Tape parity
        // still advances on every record, including records with no predictive observations.
        if advances_world {
            state.now = Some(wall);
            state.public_stamp = Some(stamp);
        }
        let seq = view
            .cut_u64()
            .checked_sub(1)
            .ok_or(LatentError::Range("empty factor prefix"))?;
        for event in events {
            if matches!(
                event,
                Event::BookSnapshot { .. }
                    | Event::BookUpdates { .. }
                    | Event::TradePrint { .. }
                    | Event::LifecycleSignal { .. }
                    | Event::StreamTick { .. }
            ) {
                match state.market.observe(view, stamp, seq, event) {
                    Ok(()) => (),
                    Err(crate::factor::Error::InvalidTouch) => state.non_unit_touches += 1,
                    Err(e) => {
                        return Err(LatentError::InvalidEvidence(format!(
                            "factor receipt: {e:?}"
                        )))
                    }
                }
            }
            if let Event::OrderState { .. } = event {
                match state.working.observe(seq, event) {
                    Ok(()) => (),
                    Err(crate::factor::Error::Dimension | crate::factor::Error::Numerical) => {
                        state.working.censored += 1
                    }
                    Err(e) => {
                        return Err(LatentError::InvalidEvidence(format!(
                            "order receipt: {e:?}"
                        )))
                    }
                }
            }
        }
        state.cut = Some(view.cut());
        Ok(Stepped {
            what: if moved.is_empty() {
                What::Pass
            } else {
                What::Events
            },
            moved: moved.into_values().collect(),
            taken: events.len(),
        })
    }

    /// A decoding failure is a broken evidence prefix, not a market event. The
    /// caller must repair the decoder and replay; no filter or cut is advanced.
    pub fn step_owed(
        &self,
        _state: &mut LatentState,
        _view: &View,
        flow: &str,
    ) -> Result<Stepped, LatentError> {
        Err(LatentError::InvalidEvidence(flow.to_owned()))
    }

    /// Evaluate a batch of `(encoded, prior_state)` pairs on Flex, padding lone rows to 2 rows so
    /// incremental and batched replay agree to the bit.
    pub(crate) fn compute(&self, rows: &[(&Encoded, &[f32])]) -> Result<Computed, LatentError> {
        let inputs: Vec<_> = rows.iter().map(|(e, _)| *e).collect();
        let x = Self::encode_batch(&self.weights, &self.device, &inputs);
        let padded = rows.len().max(2);
        let mut states = Vec::with_capacity(padded * D);
        for (_, prior) in rows {
            states.extend_from_slice(prior);
        }
        for _ in rows.len()..padded {
            states.extend_from_slice(&self.initial);
        }
        let h = Tensor::<2>::from_data(TensorData::new(states, [padded, D]), &self.device);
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

    pub(crate) fn encode_batch(
        weights: &crate::model::Weights,
        device: &Device,
        inputs: &[&Encoded],
    ) -> Tensor<2> {
        let n = inputs.len();
        let padded = n.max(2);
        let mut kinds: Vec<i64> = Vec::with_capacity(padded);
        let mut coordinates: Vec<f32> = Vec::with_capacity(padded * WIDTH);
        let mut members: Vec<f32> = Vec::new();
        let mut member_sets: Vec<i64> = Vec::new();
        let mut owners: Vec<usize> = Vec::new();
        for (i, encoded) in inputs.iter().enumerate() {
            kinds.push(index_of(encoded.kind.index()));
            coordinates.extend_from_slice(&encoded.row);
            for member in &encoded.members {
                members.extend_from_slice(&member.at);
                member_sets.push(index_of(member.set.index()));
                owners.push(i * SETS + member.set.index());
            }
        }
        let padding = padded - n;
        kinds.extend(std::iter::repeat_n(0, padding));
        coordinates.extend(std::iter::repeat_n(0.0, padding * WIDTH));
        let sets = if owners.is_empty() {
            Tensor::<2>::zeros([padded, SETS * S], device)
        } else {
            let count = owners.len();
            weights.sets(
                Tensor::from_data(TensorData::new(members, [count, MEMBER]), device),
                Tensor::<1, Int>::from_data(TensorData::new(member_sets, [count]), device),
                &owners,
                padded,
            )
        };
        let kinds = Tensor::<1, Int>::from_data(TensorData::new(kinds, [padded]), device);
        let rows_in = Tensor::from_data(TensorData::new(coordinates, [padded, WIDTH]), device);
        weights.encode(kinds, rows_in, sets)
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
            let world = row.subject.is_world();
            let kept = state.subjects.entry(row.key.clone()).or_insert_with(|| {
                if world {
                    state.world_len += 1;
                }
                SubjectState::new(row.subject.clone(), &self.initial)
            });
            if world {
                let contribution = on_grid_row(&computed.contributions, i)?;
                for (j, (new, old)) in contribution.iter().zip(&kept.contribution).enumerate() {
                    state.universe[j] += i64::from(*new) - i64::from(*old);
                }
                kept.contribution = contribution;
            }
            kept.state = computed.next[i * D..(i + 1) * D].to_vec();
            kept.records += 1;
            if let Some(wall) = row.wall {
                kept.last_wall_ns = Some(wall);
            }
            if world {
                if let Some(trace) = &mut state.training {
                    trace.entry(row.key.clone()).or_default().push(row.encoded);
                }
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
