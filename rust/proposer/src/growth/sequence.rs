//! Perfect-recall, finite native policy optimization on one physical horizon.
//! A column is a sequence of OUR decisions, not a state or a contingent
//! policy. Its realization weight is independent of the hidden state and
//! of the persistent law. Chance reach goes into the objective exactly once.
//! The number of columns is at most the number of action records; the set
//! of policies need never be enumerated. Terminal wealth must already be
//! on the declared common basis; a release estimate is not a posting.
use crate::qmath::{q_cmp, q_div, q_dot, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};
use exact::{
    growth_certificate::probability_law,
    num::Q,
    policy_certificate::{derive_path_gains, PolicyModel},
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
type Result<T> = std::result::Result<T, ProposerError>;
mod causal;
mod conditional;
pub use causal::{solve_causal, verify_causal, CausalPlan, DomainProof, Intervention, Reference};
pub use conditional::{conditional_changes, Change};
fn invalid(reason: &str) -> ProposerError {
    ProposerError::InvalidInput(reason.into())
}

/// One conservation equation per information set. Multiple observations
/// after the same command each inherit its FULL realization mass.
struct Flow {
    parent: Option<usize>,
    columns: Vec<usize>,
}

/// Shared one- and multi-decision maximin game. A free value column makes
/// the price meaningful even when every eligible continuation loses.
fn saddle(
    rows: &[Vec<Q>], flows: &[Flow], choices: &BTreeMap<usize, usize>,
) -> Result<(Vec<Q>, Vec<Q>)> {
    let n = rows.first().ok_or(ProposerError::EmptyWorldSet)?.len();
    let width = n + 2 + rows.len();
    let offset = flows.len() + usize::from(!choices.is_empty());
    let mut a = vec![vec![Q::zero(); width]; offset + rows.len()];
    let mut b = vec![Q::zero(); a.len()];
    for (i, f) in flows.iter().enumerate() {
        for &j in &f.columns {
            a[i][j] = Q::one();
            // Every realization coordinate is nonnegative. One equation
            // setting the sum of all forbidden coordinates to zero fixes
            // each selected menu conditionally on its own incoming flow.
            if choices.get(&i).is_some_and(|&chosen| chosen != j) {
                a[flows.len()][j] = Q::one();
            }
        }
        match f.parent {
            None => b[i] = Q::one(),
            Some(j) => a[i][j] = Q::one().neg(),
        }
    }
    for (h, row) in rows.iter().enumerate() {
        let r = &mut a[h + offset];
        for (j, pay) in row.iter().enumerate() {
            r[j] = pay.neg();
        }
        r[n] = Q::one();
        r[n + 1] = Q::one().neg();
        r[n + 2 + h] = Q::one();
    }
    let mut c = vec![Q::zero(); width];
    c[n] = Q::one().neg();
    c[n + 1] = Q::one();
    let lp = StandardFormLp::build(a, b, c)?;
    let sol = solve_standard_form(&lp)?;
    verify_lp_solution(&lp, &sol)?;
    let LpSolution::Optimal {
        mut primal, dual, ..
    } = sol
    else {
        return Err(invalid("unbounded or infeasible policy flow"));
    };
    primal.truncate(n);
    Ok((primal, dual[offset..].iter().map(Q::neg).collect()))
}

pub(super) fn one_decision(rows: &[Vec<Q>]) -> Result<(Vec<Q>, Vec<Q>)> {
    let n = rows.first().ok_or(ProposerError::EmptyWorldSet)?.len();
    saddle(
        rows,
        &[Flow {
            parent: None,
            columns: (0..n).collect(),
        }],
        &BTreeMap::new(),
    )
}

/// Only explicitly discharged histories can terminate the policy. A
/// missing edge or a censored clock is not a terminal payoff.
#[derive(Clone, PartialEq, Eq)]
pub struct Horizon {
    pub seconds: Q,
    pub terminal: BTreeSet<usize>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Plan {
    pub horizon: Q,
    /// Conditional on the observation, indexed in the model's action order.
    pub action_probability: Vec<Q>,
    /// Dual separator over persistent laws. Not a predicted distribution.
    pub separator: Vec<Q>,
    pub lower_rate: Q,
    pub upper_rate: Q,
}
struct Tree {
    horizon: Q,
    flows: Vec<Flow>,
    sequence: Vec<usize>,
    lower: Vec<Vec<Q>>,
    upper: Vec<Vec<Q>>,
    observations: Vec<Scope>,
}
struct Scope {
    class: u64,
    reach: Vec<Q>,
}
struct Observation {
    flow: usize,
    parent: Option<usize>,
    clock: Q,
    menu: BTreeMap<u64, usize>,
}
impl Tree {
    fn compile(m: &PolicyModel, start: usize, terms: u64, end: &Horizon) -> Result<Self> {
        // Includes all zero-probability worlds, every postings/maintenance
        // prefix, exact successor balances and normalized scaling laws.
        let gains = verdict_to_result(derive_path_gains(m, terms))?;
        if m.laws.is_empty() {
            return Err(ProposerError::EmptyWorldSet);
        }
        let n = m.states.len();
        if start >= n {
            return Err(invalid("missing initial state"));
        }
        let mut laws = BTreeSet::new();
        for h in &m.laws {
            if !laws.insert(h.law_id)
                || h.probabilities.len() != m.actions.len()
                || h.probabilities
                    .iter()
                    .zip(&m.actions)
                    .any(|(p, a)| p.len() != a.outcomes.len() || !probability_law(p))
            {
                return Err(invalid("incomplete persistent transition law"));
            }
        }
        let mut available = vec![BTreeMap::new(); n];
        let mut incoming = vec![0usize; n];
        for (i, a) in m.actions.iter().enumerate() {
            available[a.from_state].insert(a.decision_id, i);
            for o in &a.outcomes {
                incoming[o.next_state] += 1;
            }
        }
        if incoming[start] != 0 || available[start].is_empty() {
            return Err(invalid("root is absent or recurrent"));
        }
        if !end.seconds.is_positive()
            || end.terminal.iter().any(|&i| i >= n)
            || available
                .iter()
                .enumerate()
                .any(|(i, v)| v.is_empty() != end.terminal.contains(&i))
        {
            return Err(invalid("undischarged terminal or truncated decision"));
        }
        let mut todo = VecDeque::from([start]);
        let mut classes = BTreeMap::<u64, Observation>::new();
        let mut observations = Vec::new();
        let mut flows = Vec::new();
        let mut sequence = vec![0; m.actions.len()];
        let mut predecessor = vec![None; n];
        let mut clock = vec![None; n];
        clock[start] = Some(Q::zero());
        let mut seen = 0;
        // Exogenous reach deliberately excludes OUR strategy. The same
        // law supplies each factor along the history, never a fresh worst
        // prior at an intermediate decision.
        let mut reach = vec![vec![Q::zero(); m.laws.len()]; n];
        reach[start].fill(Q::one());
        let mut lower = vec![Vec::<Q>::new(); m.laws.len()];
        let mut upper = lower.clone();
        while let Some(s) = todo.pop_front() {
            seen += 1;
            let t = clock[s]
                .as_ref()
                .ok_or_else(|| invalid("disconnected clock"))?
                .clone();
            let actions = &available[s];
            if actions.is_empty() {
                if t != end.seconds {
                    return Err(invalid("terminal paths do not share the declared horizon"));
                }
                continue;
            }
            let label = m.states[s].information_class;
            let obs = classes.entry(label).or_insert_with(|| {
                let mut menu = BTreeMap::new();
                for id in actions.keys() {
                    let col = lower[0].len();
                    for row in lower.iter_mut().chain(&mut upper) {
                        row.push(Q::zero());
                    }
                    menu.insert(*id, col);
                }
                let flow = flows.len();
                observations.push(Scope { class: label, reach: vec![Q::zero();m.laws.len()] });
                flows.push(Flow {
                    parent: predecessor[s],
                    columns: menu.values().copied().collect(),
                });
                Observation {
                    flow,
                    parent: predecessor[s],
                    clock: t.clone(),
                    menu,
                }
            });
            if obs.parent != predecessor[s] || obs.clock != t || !obs.menu.keys().eq(actions.keys())
            {
                return Err(invalid("hidden menu, clock alias or imperfect recall"));
            }
            for (mass, here) in observations[obs.flow].reach.iter_mut().zip(&reach[s]) {
                *mass = mass.add(here);
            }
            for (&id, &a) in actions {
                let col = obs.menu[&id];
                sequence[a] = col;
                for (j, o) in m.actions[a].outcomes.iter().enumerate() {
                    let next = o.next_state;
                    let when = t.add(&o.elapsed);
                    if clock[next]
                        .replace(when.clone())
                        .is_some_and(|old| old != when)
                        || (!available[next].is_empty()
                            && predecessor[next].replace(col).is_some_and(|old| old != col))
                    {
                        return Err(invalid("inconsistent successor clock or decision history"));
                    }
                    for (k, h) in m.laws.iter().enumerate() {
                        let mass = reach[s][k].mul(&h.probabilities[a][j]);
                        reach[next][k] = reach[next][k].add(&mass);
                        lower[k][col] = lower[k][col].add(&mass.mul(&gains[a][j].lower));
                        upper[k][col] = upper[k][col].add(&mass.mul(&gains[a][j].upper));
                    }
                    incoming[next] -= 1;
                    if incoming[next] == 0 {
                        todo.push_back(next);
                    }
                }
            }
        }
        if seen != n {
            return Err(invalid(
                "economic tree contains cycles or unreachable states",
            ));
        }
        Ok(Self {
            horizon: end.seconds.clone(),
            flows,
            sequence,
            lower,
            upper,
            observations,
        })
    }

    fn conditional(&self, x: &[Q]) -> Result<Vec<Q>> {
        let mut prob = vec![Q::zero(); x.len()];
        for flow in &self.flows {
            let mass = match flow.parent {
                Some(p) => x[p].clone(),
                None => Q::one(),
            };
            if mass.is_zero() {
                // A zero-realization history still needs a common policy.
                prob[flow.columns[0]] = Q::one();
            } else {
                for &j in &flow.columns {
                    prob[j] = q_div(&x[j], &mass)?;
                }
            }
        }
        Ok(self.sequence.iter().map(|&i| prob[i].clone()).collect())
    }

    fn realization(&self, p: &[Q]) -> Result<Vec<Q>> {
        if p.len() != self.sequence.len() {
            return Err(invalid("policy omits an action"));
        }
        let mut x = vec![Q::zero(); self.lower[0].len()];
        for (&i, v) in self.sequence.iter().zip(p) {
            x[i] = v.clone();
        }
        if self.sequence.iter().zip(p).any(|(&i, v)| &x[i] != v) {
            return Err(invalid("clairvoyant decision"));
        }
        for flow in &self.flows {
            if !probability_law(
                &flow
                    .columns
                    .iter()
                    .map(|&i| x[i].clone())
                    .collect::<Vec<_>>(),
            ) {
                return Err(invalid("invalid conditional policy"));
            }
            if let Some(parent) = flow.parent {
                for &i in &flow.columns {
                    x[i] = x[i].mul(&x[parent]);
                }
            }
        }
        Ok(x)
    }

    fn lower(&self, p: &[Q]) -> Result<Q> {
        let x = self.realization(p)?;
        let gain = self
            .lower
            .iter()
            .map(|v| q_dot(v, &x))
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .min_by(q_cmp)
            .ok_or(ProposerError::EmptyWorldSet)?;
        q_div(&gain, &self.horizon)
    }
    /// Independent backward best response against one prior mixture.
    /// Sum distinct observable branches, maximize only within a menu.
    fn upper(&self, w: &[Q], choices: &BTreeMap<usize, usize>) -> Result<Q> {
        if w.len() != self.upper.len() || !probability_law(w) {
            return Err(invalid("invalid law separator"));
        }
        let mut totals = vec![Q::zero(); self.upper[0].len()];
        for (row, weight) in self.upper.iter().zip(w) {
            for (v, d) in totals.iter_mut().zip(row) {
                *v = v.add(&weight.mul(d));
            }
        }
        let root = self.roll_up(&mut totals, choices)?;
        q_div(&root, &self.horizon)
    }

    /// Replace each column's immediate reward with its best attainable
    /// subtree sum, keeping the full reach of every distinct observation.
    fn roll_up(&self, totals: &mut [Q], choices: &BTreeMap<usize, usize>) -> Result<Q> {
        let mut root = Q::zero();
        for (i, f) in self.flows.iter().enumerate().rev() {
            let best = f
                .columns
                .iter()
                .filter(|&&j| choices.get(&i).is_none_or(|&choice| choice == j))
                .map(|&i| &totals[i])
                .max_by(|x, y| q_cmp(x, y))
                .ok_or(ProposerError::EmptyWorldSet)?
                .clone();
            match f.parent {
                Some(i) => totals[i] = totals[i].add(&best),
                None => root = root.add(&best),
            }
        }
        Ok(root)
    }
}

pub fn solve(
    model: &PolicyModel,
    start: usize,
    terms: u64,
    gap: &Q,
    end: &Horizon,
) -> Result<Plan> {
    let tree = Tree::compile(model, start, terms, end)?;
    let choices = BTreeMap::new();
    let (x, _) = saddle(&tree.lower, &tree.flows, &choices)?;
    let (_, separator) = saddle(&tree.upper, &tree.flows, &choices)?;
    let action_probability = tree.conditional(&x)?;
    let lower_rate = tree.lower(&action_probability)?;
    let upper_rate = tree.upper(&separator, &choices)?;
    let result = Plan {
        horizon: tree.horizon,
        action_probability,
        separator,
        lower_rate,
        upper_rate,
    };
    verify(model, start, terms, gap, end, &result)?;
    Ok(result)
}

/// No simplex search, supplied gain, counterfactual future label or
/// optimality status is trusted by the reconstruction.
pub fn verify(
    model: &PolicyModel,
    start: usize,
    terms: u64,
    gap: &Q,
    end: &Horizon,
    w: &Plan,
) -> Result<()> {
    let tree = Tree::compile(model, start, terms, end)?;
    if gap.is_negative()
        || w.horizon != tree.horizon
        || tree.lower(&w.action_probability)? != w.lower_rate
        || tree.upper(&w.separator, &BTreeMap::new())? != w.upper_rate
        || w.upper_rate.sub(&w.lower_rate).is_negative()
        || q_cmp(&w.upper_rate.sub(&w.lower_rate), gap).is_gt()
    {
        return Err(invalid("unverified causal growth interval"));
    }
    Ok(())
}
