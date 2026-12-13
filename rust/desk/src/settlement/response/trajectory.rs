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
    /// Remainder canceled. Prior executions can still be reported.
    Canceled,
    Expired,
    FinalCount {
        quantity: String,
    },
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

pub type Clock = (u64, Option<u64>);
pub type Mark = (usize, Transition);

/// A public reply to a command, or an exogenous book change. For fills the
/// ordinal is insufficient: observed size, price and liquidity role matter.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Report {
    pub leg: usize,
    pub event: Transition,
    pub execution: Option<(String, String, bool)>,
}

#[derive(Default)]
struct Node {
    commands: Vec<Mark>,
    edges: BTreeMap<Vec<Report>, usize>,
}

/// A precompiled, nonanticipating strategy. Edges are indexed by information
/// already observed. No path number, probabilities or terminal labels are inputs.
pub struct Strategy {
    epochs: Vec<(Clock, BTreeMap<usize, Node>)>,
}

pub struct Cursor<'a> {
    strategy: &'a Strategy,
    index: usize,
    class: usize,
}

impl Strategy {
    /// The immediate dispatch path cannot implement subsequent commands,
    /// including cancellations of a previously submitted leg.
    pub(crate) fn needs_successor(&self) -> bool {
        self.epochs.iter().skip(1).any(|(_, classes)| {
            classes.values().any(|node| !node.commands.is_empty())
        })
    }
    pub fn cursor(&self) -> Cursor<'_> {
        Cursor {
            strategy: self,
            index: 0,
            class: 0,
        }
    }
    pub fn receipt(&self) -> serde_json::Value {
        serde_json::Value::Array(self.epochs.iter().map(|(clock,nodes)|serde_json::json!({"clock":clock,
            "classes":nodes.iter().map(|(class,n)|serde_json::json!({"class":class,"commands":n.commands,
            "edges":n.edges.iter().map(|(facts,next)|serde_json::json!([facts,next])).collect::<Vec<_>>()})).collect::<Vec<_>>()
        })).collect())
    }
}
impl Cursor<'_> {
    /// Commands are chosen *before* reports at this clock. Consume this cursor
    /// on transition so a caller cannot replay a prior command on a later state.
    pub fn commands(&self) -> Option<(Clock, &[Mark])> {
        let (time, nodes) = self.strategy.epochs.get(self.index)?;
        Some((*time, &nodes[&self.class].commands))
    }
    pub fn advance(mut self, time: Clock, reports: &[Report]) -> Result<Self, String> {
        let (epoch, nodes) = self
            .strategy
            .epochs
            .get(self.index)
            .ok_or("past strategy horizon")?;
        if time != *epoch {
            return Err("off-clock observation requires repricing".into());
        }
        self.class = *nodes[&self.class]
            .edges
            .get(reports)
            .ok_or("off-path observation requires repricing")?;
        self.index += 1;
        Ok(self)
    }
}
type Trace = BTreeMap<Clock, Vec<Mark>>;

impl Path {
    pub(crate) fn timeline(&self) -> Result<Trace, String> {
        trace(self, self.trajectory.as_deref().ok_or("missing command history")?)
    }
}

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
        if let Transition::FinalCount { quantity } = &mut event {
            let q = number(quantity)?;
            if q.is_negative() {
                return Err("negative terminal cumulative".into());
            }
            *quantity = ratio(&q);
        }
        result.entry(clock).or_default().push((s.leg, event));
    }
    let mut sent = BTreeSet::new();
    let mut cancel = BTreeSet::new();
    let mut stopped = BTreeSet::new();
    let mut final_counts = BTreeMap::new();
    let mut rejected = BTreeSet::new();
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
            if !sent.contains(&leg)
                || rejected.contains(&leg)
                || (stopped.contains(&leg)
                    && !matches!(
                        event,
                        Transition::Execution { .. } | Transition::FinalCount { .. }
                    ))
            {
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
                        stopped.insert(leg);
                    }
                }
                Transition::Rejected | Transition::Expired => {
                    if matches!(event, Transition::Rejected) && next[leg] != 0 {
                        return Err("rejection after execution".into());
                    }
                    if matches!(event, Transition::Rejected) {
                        rejected.insert(leg);
                    }
                    stopped.insert(leg);
                }
                Transition::FinalCount { quantity } => {
                    if final_counts.insert(leg, number(quantity)?).is_some() {
                        return Err("repeated terminal cumulative".into());
                    }
                    stopped.insert(leg);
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
    for (leg, count) in final_counts {
        let amounts = path.fills[leg]
            .iter()
            .map(|f| f.quantity.clone())
            .collect::<Vec<_>>();
        let total = exact::conservation::sum_postings(&amounts);
        if total.sub(&count).is_positive() || (path.released && total != count) {
            return Err("terminal cumulative disagrees with reported executions".into());
        }
    }
    Ok(result)
}

/// Compare only at decision epochs. Omission of an instruction is a decision
/// too. Neither the eventual grade nor a future recovery is in the history.
pub(super) fn validate(paths: &[Path]) -> Result<(), String> {
    compile(paths).map(|_| ())
}

pub(crate) fn compile(paths: &[Path]) -> Result<Option<Strategy>, String> {
    if paths.is_empty() {
        return Err("no execution trajectories".into());
    }
    if paths.iter().all(|p| p.trajectory.is_none()) {
        return Ok(None);
    }
    let traces = paths
        .iter()
        .map(Path::timeline)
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
    let mut strategy = Strategy { epochs: Vec::new() };
    for clock in epochs {
        let mut menus = BTreeMap::<usize, Node>::new();
        let mut split = BTreeMap::new();
        for ((path, trace), class) in paths.iter().zip(&traces).zip(&mut classes) {
            let mut commands = Vec::new();
            let mut facts = Vec::new();
            for (leg, event) in trace.get(&clock).into_iter().flatten() {
                match event {
                    Transition::Submit | Transition::CancelRequested => {
                        commands.push((*leg, event.clone()))
                    }
                    Transition::Execution { index } => {
                        let f = &path.fills[*leg][*index];
                        facts.push(Report {
                            leg: *leg,
                            event: event.clone(),
                            execution: Some((
                                ratio(&f.quantity),
                                ratio(&f.price),
                                f.role == view::TermRole::Maker,
                            )),
                        });
                    }
                    Transition::Acknowledged
                    | Transition::CancelAcknowledged
                    | Transition::Canceled
                    | Transition::Expired
                    | Transition::FinalCount { .. }
                    | Transition::Rejected
                    | Transition::Depth { .. } => facts.push(Report {
                        leg: *leg,
                        event: event.clone(),
                        execution: None,
                    }),
                }
            }
            let node = menus.entry(*class).or_insert_with(|| Node {
                commands: commands.clone(),
                edges: BTreeMap::new(),
            });
            if node.commands != commands {
                return Err("contingent command anticipates an unobserved outcome".into());
            }
            let new = split.len();
            *class = *split.entry((*class, facts.clone())).or_insert(new);
            node.edges.insert(facts, *class);
        }
        strategy.epochs.push((clock, menus));
    }
    Ok(Some(strategy))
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
        let s = compile(&[path(true), path(false)]).unwrap().unwrap();
        let before = || {
            s.cursor()
                .advance((0, None), &[])
                .unwrap()
                .advance((1, None), &[])
                .unwrap()
                .advance(
                    (2, None),
                    &[Report {
                        leg: 0,
                        event: CancelAcknowledged,
                        execution: None,
                    }],
                )
                .unwrap()
        };
        let fill = Report {
            leg: 0,
            event: Execution { index: 0 },
            execution: Some(("1".into(), "1".into(), true)),
        };
        let depth = Report {
            leg: 1,
            event: Depth {
                buy: true,
                price: "1".into(),
                quantity: "2".into(),
            },
            execution: None,
        };
        let hedge = before()
            .advance((3, None), std::slice::from_ref(&fill))
            .unwrap()
            .advance((4, None), &[depth])
            .unwrap();
        assert_eq!(hedge.commands().unwrap().1, &[(1, Submit)]);
        let wait = before()
            .advance((3, None), &[])
            .unwrap()
            .advance((4, None), &[])
            .unwrap();
        assert!(wait.commands().unwrap().1.is_empty());
        let mut wrong = fill;
        wrong.execution.as_mut().unwrap().0 = "2".into();
        assert!(before().advance((3, None), &[wrong]).is_err());
        assert!(before().advance((4, None), &[]).is_err());
        let mut late = path(true);
        let steps = late.trajectory.as_mut().unwrap();
        steps[2].event = Canceled;
        steps[6].event = FinalCount {
            quantity: "1".into(),
        };
        assert!(
            validate(std::slice::from_ref(&late)).is_ok(),
            "the report, not necessarily the match, followed cancellation"
        );
        late.trajectory.as_mut().unwrap()[6].event = FinalCount {
            quantity: "0".into(),
        };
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
