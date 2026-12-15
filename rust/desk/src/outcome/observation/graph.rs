//! Per-publication dependency graph. Snapshots share a revision. Writers fork
//! only the calibration cursors when appending and retire the entire affected
//! series on a correction. No lock is held across a market read.
use super::{
    down, octave, statistic::Statistic, up, Calibrated, Closure, Law, Path, Program, Refusal,
    Stratum,
};
use crate::outcome::upstream::Lognormal;
use exact::num::Q;
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
};

#[derive(Clone, Default)]
pub(super) struct Graph(Arc<Mutex<State>>);

type Trial = (i64, Closure, u32, i64);
#[derive(Default)]
struct State {
    cursors: BTreeMap<Trial, (i64, Stratum)>,
    programs: BTreeMap<Program, Arc<Node>>,
}

// Variance windows lose their left endpoint one millisecond after a whole
// second. Intermediate observations can also split an otherwise equal cell.
#[derive(PartialEq, Eq)]
struct Clock {
    second: i64,
    after_boundary: bool,
    intermediate: Option<i64>,
}

pub(super) struct Node {
    clock: Clock,
    pub(super) law: Law,
    pub(super) statistic: Statistic,
    pub(super) trial: Option<(u32, i64)>,
    pub(super) stratum: Stratum,
    probabilities: Mutex<BTreeMap<u64, Probability>>,
}

struct Probability {
    market: Option<Lognormal>,
    risk: u64,
    bounds: (Q, Q),
}

impl Graph {
    pub(super) fn changed(&mut self, correction: bool) {
        if correction {
            *self = Self::default();
        } else if let Some(state) = Arc::get_mut(&mut self.0) {
            state
                .get_mut()
                .expect("exclusive observation graph")
                .programs
                .clear();
        } else {
            // The snapshot may be advancing a long history. Intake can
            // always start with cold cursors instead of blocking on it.
            let cursors = match self.0.try_lock() {
                Ok(state) => state.cursors.clone(),
                Err(_) => BTreeMap::new(),
            };
            self.0 = Arc::new(Mutex::new(State {
                cursors,
                ..State::default()
            }));
        }
    }

    pub(super) fn node(
        &self,
        path: &Path,
        program: &Program,
        at: i64,
    ) -> Result<Arc<Node>, Refusal> {
        let clock = Clock {
            second: at.div_euclid(1000),
            after_boundary: at.rem_euclid(1000) != 0,
            intermediate: path.intermediate.range(..=at).next_back().map(|(&t, _)| t),
        };
        let mut state = self.0.lock().map_err(|_| "observation graph interrupted")?;
        if let Some(node) = state.programs.get(program).filter(|n| n.clock == clock) {
            return Ok(node.clone());
        }
        let law = Law::at(program, path, at)?;
        let statistic = Statistic::at(path, &law, at, program.trim, program.running)?;
        let phase = law.reference_ms.rem_euclid(1000);
        let lead = program.last_second_ms() - (law.reference_ms - phase);
        let trial = (lead > 0 && statistic.arithmetic()).then(|| (octave(lead), phase));
        let stratum = if let Some((k, phase)) = trial {
            let key = (program.seconds, program.closure, k, phase);
            // A backward query never reads later trials. An empty future
            // interval cannot advance the durable cursor past the tape.
            let through = match path.last_ms() {
                Some(last) => last.min(at),
                None => at,
            };
            let mut counts = match state.cursors.get(&key) {
                Some((cut, counts)) if *cut <= through => counts.clone(),
                _ => Stratum::new(0, k, phase),
            };
            counts.advance(path, program, through);
            if state
                .cursors
                .get(&key)
                .is_none_or(|(cut, _)| *cut < through)
            {
                state.cursors.insert(key, (through, counts.clone()));
            }
            if at > through {
                counts.advance(path, program, at);
            }
            counts
        } else {
            Stratum::new(0, 0, 0)
        };
        let node = Arc::new(Node {
            clock,
            law,
            statistic,
            trial,
            stratum,
            probabilities: Mutex::default(),
        });
        state.programs.insert(program.clone(), node.clone());
        Ok(node)
    }
}

impl Node {
    // The exact tie, crossing and completed-mean cases have been handled
    // before entering this floating model. Keep one price per raw threshold.
    pub(super) fn probability(
        &self,
        calibrated: &Calibrated,
        boundary: f64,
        market: Option<Lognormal>,
    ) -> Result<(Q, Q), Refusal> {
        let risk = calibrated.risk.to_bits();
        let mut prices = self
            .probabilities
            .lock()
            .map_err(|_| "observation price interrupted")?;
        let key = boundary.to_bits();
        if let Some(price) = prices
            .get(&key)
            .filter(|p| p.market == market && p.risk == risk)
        {
            return Ok(price.bounds.clone());
        }
        let model = self.statistic.forecast(&calibrated.law, market, boundary)?;
        let (lo, hi) = self.stratum.calibrated(
            model.0,
            model.1,
            calibrated.law.exposure_seconds,
            calibrated.risk,
        );
        let bounds = (down(lo), up(hi));
        prices.insert(
            key,
            Probability {
                market,
                risk,
                bounds: bounds.clone(),
            },
        );
        Ok(bounds)
    }
}
