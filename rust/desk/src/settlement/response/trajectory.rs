//! Public event history of one joint path. Simultaneous observations form a
//! partial order: only a committed sequence can break a same-clock tie. A
//! contingent command must agree on all paths with the same information.
use super::{number, Path};
use proposer::q_to_ratio_string as ratio;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub elapsed_ns: u64,
    pub sequence: Option<u64>,
    pub leg: usize,
    pub event: Transition,
}

/// Protocol primitives, not strategy names. A hedge is another leg whose
/// activation can depend on any earlier public observation in the path.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Transition {
    Submit,
    Acknowledged,
    CancelRequested,
    CancelAcknowledged,
    Canceled,
    Expired,
    Rejected,
    Execution {
        index: usize,
    },
    Depth {
        buy: bool,
        price: String,
        quantity: String,
    },
}

type Clock = (u64, Option<u64>);
type Mark = (usize, Transition);
type Trace = BTreeMap<Clock, Vec<Mark>>;

fn trace(path: &Path, steps: &[Step]) -> Result<Trace, String> {
    let mut last = None;
    let mut result = Trace::new();
    for s in steps {
        let clock = (s.elapsed_ns, s.sequence);
        if s.leg >= path.fills.len()
            || s.elapsed_ns > path.elapsed_ns
            || last.is_some_and(|t: Clock| {
                t > clock
                    || (t.0 == clock.0
                        && (t.1.is_some() != clock.1.is_some() || (t.1.is_some() && t == clock)))
            })
        {
            return Err("invalid trajectory clock, tie sequence or leg".into());
        }
        last = Some(clock);
        let mut event = s.event.clone();
        if let Transition::Depth {
            price, quantity, ..
        } = &mut event
        {
            let q = number(quantity)?;
            if q.is_negative() {
                return Err("negative observed depth".into());
            }
            *price = ratio(&number(price)?);
            *quantity = ratio(&q);
        }
        result.entry(clock).or_default().push((s.leg, event));
    }
    let mut sent = BTreeSet::new();
    let mut cancel = BTreeSet::new();
    let mut closed = BTreeSet::new();
    let mut next = vec![0usize; path.fills.len()];
    for ((time, _), marks) in &mut result {
        // Canonicalize unordered groups, never decide a race by the order of
        // fields in a JSON object. Same-leg dependencies require precedence.
        marks.sort();
        let mut transitions = BTreeSet::new();
        for (leg, event) in marks {
            let leg = *leg;
            if matches!(event, Transition::Depth { .. }) {
                continue;
            }
            if !transitions.insert(leg) {
                return Err("ambiguous simultaneous same-leg transitions".into());
            }
            if matches!(event, Transition::Submit) {
                if !sent.insert(leg) {
                    return Err("duplicate trajectory activation".into());
                }
                continue;
            }
            if !sent.contains(&leg) || closed.contains(&leg) {
                return Err("transition outside executable lifetime".into());
            }
            match event {
                Transition::CancelRequested => {
                    cancel.insert(leg);
                }
                Transition::CancelAcknowledged | Transition::Canceled => {
                    if !cancel.contains(&leg) {
                        return Err("unrequested cancel reply".into());
                    }
                    if matches!(event, Transition::Canceled) {
                        closed.insert(leg);
                    }
                }
                Transition::Rejected | Transition::Expired => {
                    if matches!(event, Transition::Rejected) && next[leg] != 0 {
                        return Err("rejection after execution".into());
                    }
                    closed.insert(leg);
                }
                Transition::Execution { index } => {
                    if next[leg] != *index
                        || !path.fills[leg]
                            .get(*index)
                            .is_some_and(|f| f.elapsed_ns == *time)
                    {
                        return Err("trajectory differs from ordered fills".into());
                    }
                    next[leg] += 1;
                    // The actual observed amount and role distinguish histories.
                    // The ordinal alone must not identify public information.
                }
                Transition::Acknowledged | Transition::Depth { .. } | Transition::Submit => {}
            }
        }
    }
    if path
        .fills
        .iter()
        .zip(next)
        .any(|(fills, n)| fills.len() != n)
    {
        return Err("trajectory omits execution".into());
    }
    Ok(result)
}

/// Compare only at decision epochs. Omission of an instruction is a decision
/// too. Neither the eventual grade nor a future recovery is in the history.
pub(super) fn validate(paths: &[Path]) -> Result<(), String> {
    if paths.iter().all(|p| p.trajectory.is_none()) {
        return Ok(());
    }
    let traces = paths
        .iter()
        .map(|p| {
            trace(
                p,
                p.trajectory
                    .as_deref()
                    .ok_or("incomplete contingent plan")?,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut epochs = BTreeSet::new();
    let mut sequenced = BTreeMap::new();
    for trace in &traces {
        for &clock in trace.keys() {
            if sequenced
                .insert(clock.0, clock.1.is_some())
                .is_some_and(|prior| prior != clock.1.is_some())
            {
                return Err("incomparable same-clock order across branches".into());
            }
            epochs.insert(clock);
        }
    }
    let mut classes = vec![0usize; paths.len()];
    for clock in epochs {
        let mut menus = BTreeMap::new();
        let mut split = BTreeMap::new();
        for ((path, trace), class) in paths.iter().zip(&traces).zip(&mut classes) {
            let mut commands = Vec::new();
            let mut facts = Vec::new();
            for (leg, event) in trace.get(&clock).into_iter().flatten() {
                match event {
                    Transition::Submit | Transition::CancelRequested => {
                        commands.push((*leg, event))
                    }
                    Transition::Execution { index } => {
                        let f = &path.fills[*leg][*index];
                        facts.push((
                            *leg,
                            event,
                            Some((ratio(&f.quantity), ratio(&f.price), f.role)),
                        ));
                    }
                    Transition::Acknowledged
                    | Transition::CancelAcknowledged
                    | Transition::Canceled
                    | Transition::Expired
                    | Transition::Rejected
                    | Transition::Depth { .. } => facts.push((*leg, event, None)),
                }
            }
            if menus
                .insert(*class, commands.clone())
                .is_some_and(|old| old != commands)
            {
                return Err("contingent command anticipates an unobserved outcome".into());
            }
            let new = split.len();
            *class = *split.entry((*class, facts)).or_insert(new);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::Fill;
    use super::*;
    use exact::num::Q;
    use view::TermRole;

    fn step(elapsed_ns: u64, leg: usize, event: Transition) -> Step {
        Step {
            elapsed_ns,
            sequence: None,
            leg,
            event,
        }
    }
    fn path(filled: bool) -> Path {
        use Transition::*;
        let mut steps = vec![
            step(0, 0, Submit),
            step(1, 0, CancelRequested),
            step(2, 0, CancelAcknowledged),
        ];
        let mut first = Vec::new();
        if filled {
            steps.push(step(3, 0, Execution { index: 0 }));
            first.push(Fill {
                quantity: Q::one(),
                price: Q::one(),
                role: TermRole::Maker,
                elapsed_ns: 3,
            });
            steps.push(step(
                4,
                1,
                Depth {
                    buy: true,
                    price: "1".into(),
                    quantity: "2".into(),
                },
            ));
            steps.push(step(5, 1, Submit));
        }
        steps.push(step(6, 0, Canceled));
        Path {
            trajectory: Some(steps),
            fills: vec![first, Vec::new()],
            settlement_row: usize::from(filled),
            successor: "observation".into(),
            released: false,
            elapsed_ns: 8,
        }
    }
    #[test]
    fn late_fill_can_trigger_a_hedge_but_only_after_observation() {
        use Transition::*;
        assert!(validate(&[path(true), path(false)]).is_ok());
        let mut late = path(true);
        late.trajectory.as_mut().unwrap()[2].event = Canceled;
        assert!(validate(&[late]).is_err());
        let mut ex_post = path(false);
        ex_post
            .trajectory
            .as_mut()
            .unwrap()
            .insert(2, step(2, 1, Submit));
        assert!(validate(&[path(true), ex_post]).is_err());
        let mut tied = path(true);
        let tr = tied.trajectory.as_mut().unwrap();
        tr.remove(4);
        tr[4].elapsed_ns = 3;
        assert!(
            validate(&[tied, path(false)]).is_err(),
            "same timestamp is not precedence"
        );
        let mut ordered = path(true);
        let tr = ordered.trajectory.as_mut().unwrap();
        tr.remove(4);
        tr[4].elapsed_ns = 3;
        tr[3].sequence = Some(1);
        tr[4].sequence = Some(2);
        assert!(validate(&[ordered, path(false)]).is_ok());
        let mut missing = path(true);
        missing.trajectory = Some(Vec::new());
        assert!(validate(&[missing]).is_err());
        let mut uncommitted = path(true);
        uncommitted.trajectory = None;
        assert!(validate(&[uncommitted, path(false)]).is_err());
    }
}
