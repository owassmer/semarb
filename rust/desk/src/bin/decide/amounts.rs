//! Only the three exact numbers used for reporting. Order selection,
//! evidence, cash usage and the two clocks are read from this cut.
use super::{ratio, Decision, Joint};
use exact::{
    factored::FactoredDomain,
    num::{PosQ, Q},
};
use proposer::factored::{envelope::cash_difference_floor, WorstCase};
use std::sync::{Arc, Mutex};

#[derive(Default)]
pub(super) struct State(Mutex<Option<Arc<Entry>>>);

struct Inputs {
    domain: Arc<FactoredDomain>,
    units: Arc<Vec<Q>>,
    hold: Arc<Vec<Q>>,
    chosen: Arc<WorstCase>,
    scale: PosQ,
}

impl Inputs {
    // The dual normalization, log bounds, support and law are not inputs
    // to cash_difference_floor. Even a new certificate can prove the same cash.
    fn matches(&self, other: &Self) -> bool {
        self.scale == other.scale
            && self.domain == other.domain
            && self.units == other.units
            && self.hold == other.hold
            && (Arc::ptr_eq(&self.chosen, &other.chosen)
                || (self.chosen.dual.rows == other.chosen.dual.rows
                    && self.chosen.lower.wealth_min == other.chosen.lower.wealth_min
                    && self.chosen.lower.wealth_max == other.chosen.lower.wealth_max))
    }

    fn compute(&self) -> Result<Q, String> {
        let lower = cash_difference_floor(&self.domain, &self.units, &self.hold, &self.chosen)
            .map_err(|e| e.to_string())?;
        Ok(if self.scale == PosQ::one() {
            lower
        } else {
            lower.mul(&self.scale.to_q())
        })
    }
}

struct Entry {
    inputs: Inputs,
    net: Q,
    seconds: [Option<Q>; 2],
    rendered: [Option<String>; 3],
}

fn hourly(net: &Q, seconds: &Q) -> Result<String, String> {
    // classified(wire_fact): seconds per hour
    let factor = proposer::qmath::q_div(&Q::from_u64(3600), seconds).map_err(|e| e.to_string())?;
    Ok(ratio(&net.mul(&factor)))
}

impl State {
    pub(super) fn report(
        &self,
        joint: &Joint,
        decision: &Decision,
        duration: Option<Q>,
        lock: Option<Q>,
    ) -> Result<[Option<String>; 3], String> {
        if let Some(net) = &decision.chosen_cash_floor {
            let d = match duration.filter(Q::is_positive) {
                Some(s) => Some(hourly(net, &s)?),
                None => None,
            };
            let l = match lock.filter(Q::is_positive) {
                Some(s) => Some(hourly(net, &s)?),
                None => None,
            };
            return Ok([Some(ratio(net)), d, l]);
        }
        let Some(chosen) = &decision.chosen else {
            return Ok([None, None, None]);
        };
        let inputs = Inputs {
            domain: joint.problem.domain.clone(),
            units: decision.units.clone(),
            hold: joint.hold.clone(),
            chosen: chosen.clone(),
            scale: joint.wealth_scale.clone(),
        };
        self.update(
            inputs,
            [duration.filter(Q::is_positive), lock.filter(Q::is_positive)],
        )
    }

    fn update(
        &self,
        inputs: Inputs,
        seconds: [Option<Q>; 2],
    ) -> Result<[Option<String>; 3], String> {
        let start = std::time::Instant::now();
        let prior = match self.0.try_lock() {
            Ok(slot) => slot.clone(),
            Err(_) => None,
        };
        let old = prior.as_deref();
        let hit = old.filter(|p| p.inputs.matches(&inputs));
        let net = match hit {
            Some(p) => p.net.clone(),
            None => inputs.compute()?,
        };
        let floor_time = start.elapsed();
        let same = old.filter(|p| p.net == net);
        let mut rendered = [
            match same {
                Some(p) => p.rendered[0].clone(),
                None => Some(ratio(&net)),
            },
            None,
            None,
        ];
        let mut recomputed = usize::from(hit.is_none());
        for (i, horizon) in seconds.iter().enumerate() {
            let Some(horizon) = horizon else { continue };
            if i == 1 && seconds[0] == seconds[1] {
                rendered[2] = rendered[1].clone();
            } else if let Some((p, j)) = same.and_then(|p| {
                p.seconds
                    .iter()
                    .position(|s| s.as_ref() == Some(horizon))
                    .map(|j| (p, j))
            }) {
                rendered[i + 1] = p.rendered[j + 1].clone();
            } else {
                recomputed += 1;
                rendered[i + 1] = Some(hourly(&net, horizon)?);
            }
        }
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            let (unchanged, invalidated) = match old {
                None => (0, 0),
                Some(p) => (
                    rendered
                        .iter()
                        .zip(&p.rendered)
                        .filter(|(a, b)| a == b)
                        .count(),
                    usize::from(hit.is_none())
                        + seconds
                            .iter()
                            .zip(&p.seconds)
                            .filter(|(s, prev)| s != prev || (prev.is_some() && same.is_none()))
                            .count(),
                ),
            };
            eprintln!(
                "economics {}",
                serde_json::json!({
                    "visited":3, "invalidated":invalidated, "recomputed":recomputed, "unchanged":unchanged,
                    "floor_ns":floor_time.as_nanos(), "total_ns":start.elapsed().as_nanos(),
                })
            );
        }
        #[cfg(test)]
        {
            let raw =
                cash_difference_floor(&inputs.domain, &inputs.units, &inputs.hold, &inputs.chosen)
                    .map_err(|e| e.to_string())?
                    .mul(&inputs.scale.to_q());
            assert_eq!(rendered[0], Some(ratio(&raw)));
            for (horizon, rate) in seconds.iter().zip(&rendered[1..]) {
                assert_eq!(
                    rate,
                    &horizon.as_ref().map(|s| ratio(
                        &proposer::qmath::q_div(&raw.mul(&Q::from_u64(3600)), s).unwrap()
                    ))
                );
            }
        }
        if hit.is_none_or(|p| seconds != p.seconds) {
            let entry = Arc::new(Entry {
                inputs,
                net,
                seconds,
                rendered: rendered.clone(),
            });
            let _previous = match self.0.try_lock() {
                Ok(mut slot) => slot.replace(entry),
                Err(_) => None,
            };
        }
        Ok(rendered)
    }
}

#[cfg(test)]
pub(super) fn check_reuse(joint: &Joint, decision: &Decision) {
    let state = State::default();
    let read =
        |decision: &Decision, lock| state.report(joint, decision, Some(Q::one()), lock).unwrap();
    let first = read(decision, Some(Q::one()));
    assert!(first[0].is_some());
    assert_eq!(first[1], first[2]);
    let mut next = decision.clone();
    let chosen = next.chosen.as_mut().unwrap();
    *chosen = Arc::new((**chosen).clone());
    let old = state.0.lock().unwrap().clone().unwrap();
    assert_eq!(read(&next, Some(Q::one())), first);
    assert!(Arc::ptr_eq(&old, state.0.lock().unwrap().as_ref().unwrap()));
    let later = read(&next, Some(Q::from_u64(2)));
    assert_eq!(first[..2], later[..2]);
    assert!(read(&next, None)[2].is_none());

    next.units = joint.hold.clone();
    let changed = read(&next, Some(Q::one()));
    assert_eq!(
        changed,
        State::default()
            .report(joint, &next, Some(Q::one()), Some(Q::one()))
            .unwrap()
    );
    next.units = decision.units.clone();
    assert_eq!(read(&next, Some(Q::one())), first);
    let mut malformed = (*next.chosen.take().unwrap()).clone();
    malformed.dual.rows.push(Q::one());
    next.chosen = Some(Arc::new(malformed));
    assert!(state.report(joint, &next, None, None).is_err());
}
