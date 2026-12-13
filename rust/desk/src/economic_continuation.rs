//! Disintegrate the issued whole-response laws on their observable prefixes.
//! A venue cannot change yesterday's response to a command we send tomorrow:
//! two registered continuations of the same command must induce the same
//! prefix measure (including its coupling with settlement) under EACH law.
//! That identity, not equality of tags, licenses the splice. Every resulting
//! complete path is an original funded native path. The next decision still
//! needs current custody; a forecast branch never dispatches a future wire.
use super::*;
use crate::economic::PolicyTask;
use crate::settlement::response::{Clock, Path, Transition};
use proposer::growth::sequence::{self, CausalPlan, DomainProof, Horizon};
use std::collections::{BTreeSet, VecDeque};
use std::sync::Arc;

type Rows = BTreeMap<usize, Vec<usize>>;
type Commands = Vec<(String, Transition)>;
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub(in crate::economic) struct Signal {
    pub subject: String,
    pub event: Transition,
    pub fill: Option<(String, String, bool)>,
}

pub(in crate::economic) type Observations = Vec<(Clock, Vec<Signal>)>;

#[derive(Default)]
struct Trace {
    commands: BTreeMap<Clock, Commands>,
    replies: BTreeMap<Clock, Vec<Signal>>,
}

impl Trace {
    fn read(p: &Program, path: &Path) -> Result<Self, String> {
        let mut result = Self::default();
        if p.instructions.is_empty() {
            return Ok(result);
        }
        let receipt = p.receipt();
        let instructions = receipt["instructions"]
            .as_array()
            .ok_or("missing wire identities")?;
        if instructions
            .iter()
            .map(Value::to_string)
            .collect::<BTreeSet<_>>()
            .len()
            != instructions.len()
        {
            return Err("ambiguous repeated instruction in continuation".into());
        }
        if path.trajectory.is_none() {
            let batch = instructions
                .iter()
                .map(|wire| (wire.to_string(), Transition::Submit));
            result.commands.insert((0, None), batch.collect());
            // No sequencing evidence was registered for a legacy fill
            // vector. Its grade and fills are terminal outcomes only.
            return Ok(result);
        }
        for (clock, marks) in path.timeline()? {
            for (leg, event) in marks {
                let wire = instructions.get(leg).ok_or("unbound continuation leg")?;
                let (subject, fill) = match &event {
                    Transition::Submit | Transition::CancelRequested => {
                        result
                            .commands
                            .entry(clock)
                            .or_default()
                            .push((wire.to_string(), event));
                        continue;
                    }
                    // Public depth identifies a book, not the private order
                    // one might choose in response to it.
                    Transition::Depth { .. } => {
                        (json!([wire["origin"], wire["listing"]]).to_string(), None)
                    }
                    Transition::Execution { index } => {
                        let f = &path.fills[leg][*index];
                        (
                            wire.to_string(),
                            Some((
                                qs(&f.quantity),
                                qs(&f.price),
                                f.role == view::TermRole::Maker,
                            )),
                        )
                    }
                    Transition::Acknowledged
                    | Transition::CancelAcknowledged
                    | Transition::Canceled
                    | Transition::Expired
                    | Transition::FinalCount { .. }
                    | Transition::Rejected => (wire.to_string(), None),
                };
                result.replies.entry(clock).or_default().push(Signal {
                    subject,
                    event,
                    fill,
                });
            }
        }
        // Same-clock reports are an unordered batch. The command bundle,
        // in contrast, preserves the original native instruction order.
        for replies in result.replies.values_mut() {
            replies.sort();
        }
        Ok(result)
    }
}

struct History {
    state: usize,
    stage: usize,
    rows: Rows,
}

struct CashRow {
    grade: usize,
    paths: Vec<PolicyPoolPath>,
    clocks: Vec<Vec<u64>>,
    closing: PolicyState,
}

struct Segment {
    outcome: PolicyOutcome,
    next: PolicyState,
    clocks: Vec<Vec<u64>>,
}

impl Valuation {
    fn spendable(&self, mut state: PolicyState) -> Result<PolicyState, String> {
        if self.committed.len() != state.pools.len() {
            return Err("foreign committed balances".into());
        }
        for (pool, held) in state.pools.iter_mut().zip(&self.committed) {
            pool.opening_cash = checked(remaining_commitment(&pool.opening_cash, held))?;
        }
        Ok(state)
    }

    fn cash_row(
        &self,
        (i, j): (usize, usize),
        path: &Path,
        end: u64,
        book: &mut CashBook,
        initial: &PolicyState,
    ) -> Result<CashRow, String> {
        if path.elapsed_ns > end {
            return Err("cash path extends beyond the comparison clock".into());
        }
        let (observed, stamps, expected) = if let Some(a) = self.policy.model.actions.get(i) {
            let o = a.outcomes.get(j).ok_or("foreign execution path")?;
            (&o.pool_paths, &self.posting_ns[i][j], Some(o.next_state))
        } else {
            let allocation = &self.open_programs[i - self.programs.len()];
            (
                allocation.paths.get(j).ok_or("foreign open path")?,
                &allocation.posting_ns[j],
                None,
            )
        };
        let released = path.released || i == self.hold;
        let program = self.program(i)?;
        let mut clocks = Vec::new();
        for (k, ((p, t), pool)) in observed.iter().zip(stamps).zip(&initial.pools).enumerate() {
            if t.len() != p.postings.len()
                || p.maintenance.len() != p.postings.len() + 1
                || p.maintenance.iter().any(|m| m != &self.committed[k])
                || t.iter().any(|&at| at > path.elapsed_ns)
            {
                return Err("inconsistent native maintenance or posting clock".into());
            }
            let mut times = Vec::new();
            let mut drawn = Q::zero();
            for (&at, entry) in t.iter().zip(&p.postings) {
                let debit = entry.posting.amount.is_negative();
                if released || debit {
                    book.flows[k].push((at, !debit, entry.clone()));
                    times.push(at);
                }
                if debit {
                    drawn = drawn.sub(&entry.posting.amount);
                }
            }
            if !released {
                // All observed debits survive censoring. Keep every unfilled
                // unit and unconfirmed return locked through the decision
                // horizon. This extra draw is a bound, never a keeper posting.
                let gross = program
                    .instructions
                    .iter()
                    .filter(|l| l.pool_id == pool.pool_id)
                    .fold(Q::zero(), |sum, l| sum.add(&l.maximum_debit));
                let locked = checked(remaining_commitment(&gross, &drawn))?;
                if locked.is_positive() {
                    let amount = locked.neg();
                    let item = posting(
                        book.id()?,
                        vec![amount.clone()],
                        ScalarExpr::Input { name: 0 },
                        amount,
                    );
                    book.flows[k].push((end, false, item));
                    times.push(end);
                }
            }
            clocks.push(times);
        }
        let (closing, paths) = book.release(initial, &vec![Q::zero(); initial.pools.len()], 0)?;
        if let Some(s) = expected.filter(|_| released) {
            if self.spendable(self.policy.model.states[s].clone())?.pools != closing.pools {
                return Err("spendable path changed the released cash".into());
            }
        }
        Ok(CashRow {
            grade: path.settlement_row,
            paths,
            clocks,
            closing,
        })
    }
}

#[derive(serde::Serialize)]
struct Menu {
    state: usize,
    at: Clock,
    before: u64,
    commands: Commands,
    branches: Vec<(String, usize)>,
    allocations: Vec<usize>,
}

fn seconds(ns: u64) -> Result<Q, String> {
    proposer::q_ratio_u64(ns, 1_000_000_000).map_err(|e| e.to_string())
}

struct Tree<'a> {
    source: &'a Valuation,
    traces: Vec<Vec<Trace>>,
    cash: Vec<Vec<CashRow>>,
    epochs: Vec<Clock>,
    end: u64,
    model: PolicyModel,
    menus: Vec<Menu>,
    terminal: BTreeSet<usize>,
}

impl Tree<'_> {
    fn split(
        &self,
        state: usize,
        i: usize,
        j: usize,
        lo: u64,
        hi: u64,
        last: bool,
    ) -> Result<Segment, String> {
        let path = &self.cash[i][j];
        let mut next = self.model.states[state].clone();
        let mut pool_paths = Vec::new();
        let mut clocks = Vec::new();
        for (k, (pool, original)) in next.pools.iter_mut().zip(&path.paths).enumerate() {
            let times = &path.clocks[k];
            if times.len() != original.postings.len()
                || original.maintenance.len() != times.len() + 1
            {
                return Err("missing posting time or maintenance prefix".into());
            }
            // All commands at t precede a cash application stamped t. A
            // same-time report can be observed without financing the wire.
            let a = times.partition_point(|t| *t < lo);
            let b = if last {
                times.len()
            } else {
                times.partition_point(|t| *t < hi)
            };
            let postings = original.postings[a..b].to_vec();
            clocks.push(times[a..b].to_vec());
            let maintenance = original.maintenance[a..=b].to_vec();
            let amounts = postings
                .iter()
                .map(|p| p.posting.amount.clone())
                .collect::<Vec<_>>();
            pool.opening_cash =
                checked(check_cash_path(&pool.opening_cash, &amounts, &maintenance))?;
            pool_paths.push(PolicyPoolPath {
                postings,
                maintenance,
            });
        }
        if last && next.pools != path.closing.pools {
            return Err("continuation changed native closing balances".into());
        }
        Ok(Segment {
            outcome: PolicyOutcome {
                next_state: 0,
                elapsed: seconds(hi - lo)?,
                pool_paths,
            },
            next,
            clocks,
        })
    }

    fn reach(&self, i: usize, rows: &[usize]) -> Vec<Q> {
        self.source
            .policy
            .model
            .laws
            .iter()
            .enumerate()
            .map(|(law_id, law)| {
                let probabilities = match law.probabilities.get(i) {
                    Some(p) => p,
                    None => {
                        &self.source.open_programs[i - self.source.programs.len()].probabilities
                            [law_id]
                    }
                };
                exact::conservation::sum_postings(
                    &rows
                        .iter()
                        .map(|&j| probabilities[j].clone())
                        .collect::<Vec<_>>(),
                )
            })
            .collect()
    }

    fn expand(&mut self, h: History, queue: &mut VecDeque<History>) -> Result<(), String> {
        let at = self.epochs[h.stage];
        let before = self.epochs.get(h.stage + 1).copied();
        let hi = match before {
            Some(t) => t.0,
            None => self.end,
        };
        let mut menu = BTreeMap::<Commands, Rows>::new();
        for (i, rows) in h.rows {
            let commands = |j: usize| match self.traces[i][j].commands.get(&at) {
                Some(batch) => batch.clone(),
                None => Vec::new(),
            };
            let choice = commands(rows[0]);
            if rows.iter().any(|&j| commands(j) != choice) {
                return Err("unobserved command split".into());
            }
            menu.entry(choice).or_default().insert(i, rows);
        }
        for (commands, programs) in menu {
            let mut branches = BTreeMap::<String, Rows>::new();
            let mut edges = BTreeMap::new();
            let mut common = None;
            for (&i, rows) in &programs {
                let mut support = BTreeMap::<(String, usize), Vec<usize>>::new();
                for &j in rows {
                    let history = self.traces[i][j]
                        .replies
                        .range(at..)
                        .take_while(|(clock, _)| before.is_none_or(|t| **clock < t))
                        .collect::<Vec<_>>();
                    let Segment {
                        outcome: edge,
                        next,
                        clocks,
                    } = self.split(h.state, i, j, at.0, hi, before.is_none())?;
                    let grade = self.cash[i][j].grade;
                    // Generated occurrence numbers differ by allocation.
                    // Compare their actual ordered cash and maintenance
                    // effects, including every zero-net intraperiod draw.
                    let flows = edge
                        .pool_paths
                        .iter()
                        .zip(clocks)
                        .map(|(pool, times)| {
                            let amounts = pool
                                .postings
                                .iter()
                                .map(|p| qs(&p.posting.amount))
                                .collect::<Vec<_>>();
                            let maintenance = pool.maintenance.iter().map(qs).collect::<Vec<_>>();
                            (times, amounts, maintenance)
                        })
                        .collect::<Vec<_>>();
                    // Never expose a hidden settlement row to an intermediate
                    // decision. At discharge distinguish the actual cash paths.
                    let key = if before.is_none() {
                        json!([history, grade, flows])
                    } else {
                        json!(history)
                    }
                    .to_string();
                    if let Some((_, previous, prior)) =
                        edges.insert(key.clone(), (edge, next.clone(), flows.clone()))
                    {
                        if previous.pools != next.pools || prior != flows {
                            return Err("hidden capital change at a shared observation".into());
                        }
                    }
                    branches
                        .entry(key.clone())
                        .or_default()
                        .entry(i)
                        .or_default()
                        .push(j);
                    support.entry((key, grade)).or_default().push(j);
                }
                let measure = support
                    .into_iter()
                    .map(|(key, rows)| (key, self.reach(i, &rows)))
                    .collect::<BTreeMap<_, _>>();
                if common
                    .replace(measure.clone())
                    .is_some_and(|prior| prior != measure)
                {
                    return Err("later command changes earlier joint observation law".into());
                }
            }
            let (&first, all) = programs.first_key_value().ok_or("empty continuation")?;
            let reach = self.reach(first, all);
            let mut outcomes = Vec::new();
            let mut facts = Vec::new();
            let mut probabilities = vec![Vec::new(); reach.len()];
            for (key, rows) in branches {
                let (mut edge, mut next, _) =
                    edges.remove(&key).ok_or("missing continuation edge")?;
                edge.next_state = self.model.states.len();
                next.information_class = ordinal(edge.next_state)?;
                self.model.states.push(next);
                let mass = self.reach(first, &rows[&first]);
                for ((p, total), weight) in probabilities.iter_mut().zip(&reach).zip(mass) {
                    // Off-support conditionals carry zero reach under this
                    // law. Retain every structural edge and its solvency test.
                    p.push(if total.is_zero() {
                        if p.is_empty() {
                            Q::one()
                        } else {
                            Q::zero()
                        }
                    } else {
                        proposer::qmath::q_div(&weight, total).map_err(|e| e.to_string())?
                    });
                }
                if before.is_some() {
                    queue.push_back(History {
                        state: edge.next_state,
                        stage: h.stage + 1,
                        rows,
                    });
                } else {
                    self.terminal.insert(edge.next_state);
                }
                facts.push((key, edge.next_state));
                outcomes.push(edge);
            }
            for (law, row) in self.model.laws.iter_mut().zip(probabilities) {
                law.probabilities.push(row);
            }
            self.menus.push(Menu {
                state: h.state,
                at,
                before: hi,
                commands,
                branches: facts,
                allocations: programs.keys().copied().collect(),
            });
            self.model.actions.push(PolicyAction {
                from_state: h.state,
                decision_id: ordinal(self.model.actions.len())?,
                outcomes,
            });
        }
        Ok(())
    }
}

/// A single root command can implement several programs. Keep the
/// executable all-immediate fallback separate from the state-dependent
/// alternatives sharing its prefix.
pub(in crate::economic) struct Frontier {
    receipt: Value,
    roots: BTreeMap<usize, CausalPlan>,
    fallback: BTreeMap<usize, usize>,
    menus: Vec<Menu>,
    task: PolicyTask,
}

pub(in crate::economic) struct Selection {
    tree: Arc<Frontier>,
    pub(in crate::economic) plan: CausalPlan,
    fixed: Vec<Q>,
    paired: Vec<Q>,
    window: Window,
    refusals: BTreeMap<usize, &'static str>,
}

/// Time in the issue's monotonic coordinates. The prefix clock includes
/// receipts unrelated to this program and never moves backwards.
#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub(in crate::economic) struct Window {
    pub elapsed: u64,
    pub expires: u64,
}

fn plan_receipt(plan: &CausalPlan) -> Value {
    let selected = plan
        .action_probability
        .iter()
        .enumerate()
        .filter_map(|(i, p)| p.is_positive().then_some(i))
        .collect::<Vec<_>>();
    let cover = plan
        .proof
        .iter()
        .map(|proof| match proof {
            DomainProof::Split(at) => json!({"split":at}),
            DomainProof::NoImprovement(at) => json!({"conditional_refusal":at}),
            DomainProof::Ineligible(index) => json!({"command_refusal":index}),
            DomainProof::Bound(weights) => {
                json!({"weights":weights.iter().map(qs).collect::<Vec<_>>()})
            }
        })
        .collect::<Vec<_>>();
    json!({"root":plan.first,"selected":selected,"lower":qs(&plan.lower_rate),
        "upper":qs(&plan.upper_rate),"log_terms":plan.log_terms,"branch_cover":cover})
}

/// A command and the observable events that lead to it under the verified
/// deterministic policy. A branch stops being current at the next epoch.
/// No settlement row, path index or latent vertex crosses this boundary.
pub(in crate::economic) struct Route {
    pub state: usize,
    pub at: Clock,
    pub before: u64,
    pub signals: Observations,
    pub prior: Vec<(Clock, Commands)>,
    pub commands: Commands,
    pub change: Option<sequence::Change>,
}

impl Selection {
    pub(in crate::economic) fn routes(&self, horizon: u64) -> Result<Vec<Route>, String> {
        let PolicyTask::Through {
            policy,
            horizon: end,
        } = &self.tree.task
        else {
            return Err("no successor horizon".into());
        };
        let changes = sequence::conditional_changes(
            &policy.model,
            policy.initial_state,
            end,
            self.plan.log_terms,
            &self.plan.action_probability,
            &self.fixed,
        )
        .map_err(|e| e.to_string())?;
        let mut selected = BTreeMap::new();
        for (node, mass) in self.tree.menus.iter().zip(&self.plan.action_probability) {
            if mass.is_positive() && selected.insert(node.state, node).is_some() {
                return Err("multiple selected commands at one observation".into());
            }
        }
        let first = self
            .tree
            .menus
            .get(self.plan.first)
            .ok_or("missing continuation opening")?;
        let mut queue = VecDeque::from([(first, Observations::new(), Vec::new())]);
        let mut result = Vec::new();
        while let Some((node, observed, prior)) = queue.pop_front() {
            let before = node.before.min(horizon);
            for (key, next) in &node.branches {
                if let Some(next) = selected.get(next) {
                    if next.at.0 != node.before {
                        return Err("inconsistent command epoch".into());
                    }
                    let mut signals = observed.clone();
                    signals.extend(
                        serde_json::from_str::<Observations>(key).map_err(|e| e.to_string())?,
                    );
                    let mut path = prior.clone();
                    if node.state != first.state && !node.commands.is_empty() {
                        path.push((node.at, node.commands.clone()));
                    }
                    queue.push_back((*next, signals, path));
                }
            }
            if node.state != first.state {
                if !node.commands.is_empty()
                    && before.min(self.window.expires) <= node.at.0.max(self.window.elapsed)
                {
                    return Err("no physical activation interval".into());
                }
                let label = policy.model.states[node.state].information_class;
                result.push(Route {
                    state: node.state,
                    at: node.at,
                    before,
                    signals: observed,
                    prior,
                    commands: node.commands.clone(),
                    change: changes.get(&label).cloned(),
                });
            }
        }
        Ok(result)
    }

    pub(in crate::economic) fn check(
        &self,
        source: &Valuation,
        allocation: usize,
        bound: &proposer::growth::outer::frontier::At,
        window: Window,
    ) -> Result<(), String> {
        if self.window != window {
            return Err("continuation priced at a different physical cut".into());
        }
        let tree = &self.tree;
        let root = tree.at(allocation).ok_or("unfunded continuation root")?;
        let (fixed, paired) = tree.reference(allocation, source, bound)?;
        let refusals = tree.refusals(root.first, self.window)?;
        if self.fixed != fixed || self.paired != paired || self.refusals != refusals {
            return Err("different fallback or paired law at replay".into());
        }
        let PolicyTask::Through { policy, horizon } = &tree.task else {
            return Err("no terminal cash clock".into());
        };
        let admissible = tree.admissible(&refusals);
        let query = sequence::Intervention {
            model: &policy.model,
            start: policy.initial_state,
            horizon,
            first: root.first,
            reference: sequence::Reference::Continue {
                fixed: &fixed,
                paired_nats: &paired,
                admissible: &admissible,
            },
        };
        sequence::verify_causal(&query, policy.log_terms, &policy.maximum_gap, &self.plan)
            .map_err(|e| e.to_string())
    }

    pub(in crate::economic) fn receipt(&self) -> Value {
        json!({"plan":plan_receipt(&self.plan),"menus":self.tree.menus,
            "window":self.window,"command_refusals":self.refusals,
            "fixed":self.fixed.iter().map(qs).collect::<Vec<_>>(),
            "paired_nats":self.paired.iter().map(qs).collect::<Vec<_>>(),
            "scope":"funded fallback plus the same-law change from observable successor choices. Fresh custody is required at every subsequent command."})
    }
}

impl Frontier {
    fn refusals(
        &self,
        first: usize,
        window: Window,
    ) -> Result<BTreeMap<usize, &'static str>, String> {
        if window.elapsed >= window.expires {
            return Err("successor registration elapsed".into());
        }
        let opening = self
            .menus
            .get(first)
            .ok_or("unknown continuation opening")?;
        let mut refusals = BTreeMap::new();
        let mut missed = BTreeSet::new();
        let states = self.menus.iter().map(|m| m.state).collect::<BTreeSet<_>>();
        for (i, menu) in self.menus.iter().enumerate() {
            let late = missed.contains(&menu.state);
            for (key, next) in &menu.branches {
                if states.contains(next) {
                    let replies =
                        serde_json::from_str::<Observations>(key).map_err(|e| e.to_string())?;
                    if late || replies.iter().any(|(at, _)| at.0 <= window.elapsed) {
                        missed.insert(*next);
                    }
                }
            }
            if menu.commands.is_empty() || menu.state == opening.state {
                continue;
            }
            if late {
                refusals.insert(i, "required receipt already due before commitment");
            } else if menu.before.min(window.expires) <= menu.at.0.max(window.elapsed) {
                refusals.insert(i, "empty dispatch interval");
            } else if menu.commands.iter().any(|(wire, event)| {
                *event != Transition::CancelRequested
                    || !opening
                        .commands
                        .iter()
                        .any(|(id, cmd)| id == wire && *cmd == Transition::Submit)
            }) {
                refusals.insert(
                    i,
                    "additional exposure requires an independently funded current issue",
                );
            }
        }
        Ok(refusals)
    }

    fn admissible(&self, refusals: &BTreeMap<usize, &'static str>) -> Vec<bool> {
        (0..self.menus.len())
            .map(|i| !refusals.contains_key(&i))
            .collect()
    }

    pub(in crate::economic) fn receipt(&self) -> &Value {
        &self.receipt
    }

    pub(in crate::economic) fn at(&self, allocation: usize) -> Option<&CausalPlan> {
        self.roots.get(self.fallback.get(&allocation)?)
    }

    fn reference(
        &self,
        allocation: usize,
        source: &Valuation,
        bound: &proposer::growth::outer::frontier::At,
    ) -> Result<(Vec<Q>, Vec<Q>), String> {
        source.program(allocation)?.check_immediate()?;
        let PolicyTask::Through { policy, horizon } = &self.task else {
            return Err("no terminal cash clock".into());
        };
        if bound.elapsed != horizon.seconds
            || bound.positive.len() != bound.relative.len()
            || policy.model.laws.len() != source.survivors.len()
        {
            return Err("inconsistent continuation law or horizon".into());
        }
        let floors = bound
            .positive
            .iter()
            .zip(&bound.relative)
            .map(|(a, b)| a.value.min(&b.value))
            .collect::<Vec<_>>();
        let paired = if floors.len() == policy.model.laws.len() {
            floors
        } else {
            // Contamination support stores one joint LP for every
            // survivor, shared across all of that survivor's vertices.
            let groups = source.survivors.chunk_by(|a, b| a == b);
            if groups.clone().count() != floors.len() {
                return Err("inconsistent survivor partition".into());
            }
            groups
                .zip(floors)
                .flat_map(|(group, price)| std::iter::repeat_n(price, group.len()))
                .collect()
        };
        let mut decisions = BTreeMap::new();
        for (i, menu) in self.menus.iter().enumerate() {
            decisions.entry(menu.state).or_insert(i);
            if menu.commands.is_empty() {
                decisions.insert(menu.state, i);
            }
        }
        for (i, menu) in self.menus.iter().enumerate() {
            if menu.allocations.contains(&allocation) {
                decisions.insert(menu.state, i);
            }
        }
        let mut fixed = vec![Q::zero(); self.menus.len()];
        for i in decisions.into_values() {
            fixed[i] = Q::one();
        }
        Ok((fixed, paired))
    }

    /// A forecast of a better execution cannot raise the fallback's
    /// price. Optimize only the change from subsequent decisions on the
    /// same reports and same persistent law. The fixed program remains
    /// an available deterministic intervention at exactly its own floor.
    pub(in crate::economic) fn select(
        self: &Arc<Self>,
        allocation: usize,
        source: &Valuation,
        bound: &proposer::growth::outer::frontier::At,
        window: Window,
    ) -> Result<Option<Selection>, String> {
        let Some(root) = self.at(allocation) else {
            return Ok(None);
        };
        let PolicyTask::Through { policy, horizon } = &self.task else {
            return Err("no terminal cash clock".into());
        };
        let (fixed, paired) = self.reference(allocation, source, bound)?;
        let refusals = self.refusals(root.first, window)?;
        let admissible = self.admissible(&refusals);
        let query = sequence::Intervention {
            model: &policy.model,
            start: policy.initial_state,
            horizon,
            first: root.first,
            reference: sequence::Reference::Continue {
                fixed: &fixed,
                paired_nats: &paired,
                admissible: &admissible,
            },
        };
        let plan = sequence::solve_causal(&query, policy.log_terms, &policy.maximum_gap)
            .map_err(|e| e.to_string())?;
        Ok(Some(Selection {
            tree: Arc::clone(self),
            plan,
            fixed,
            paired,
            window,
            refusals,
        }))
    }

    fn solve(source: &Valuation, task: PolicyTask, menus: Vec<Menu>) -> Result<Self, String> {
        let PolicyTask::Through { policy, horizon } = &task else {
            return Err("no terminal cash clock".into());
        };
        let mut baseline = BTreeMap::new();
        for (i, menu) in menus.iter().enumerate() {
            baseline.entry(menu.state).or_insert(i);
            if menu.allocations.contains(&source.hold) {
                if !menu.commands.is_empty() {
                    return Err("holding requires a command".into());
                }
                baseline.insert(menu.state, i);
            }
        }
        let mut hold = vec![Q::zero(); menus.len()];
        for i in baseline.values() {
            hold[*i] = Q::one();
        }
        let mut roots = BTreeMap::new();
        let mut fallback = BTreeMap::new();
        let mut prices = Vec::new();
        for (first, menu) in menus
            .iter()
            .enumerate()
            .filter(|(_, m)| m.state == policy.initial_state)
        {
            let query = sequence::Intervention {
                model: &policy.model,
                start: policy.initial_state,
                horizon,
                first,
                reference: sequence::Reference::Hold(&hold),
            };
            let plan = sequence::solve_causal(&query, policy.log_terms, &policy.maximum_gap)
                .map_err(|e| e.to_string())?;
            let mut immediate = Vec::new();
            for &allocation in &menu.allocations {
                let program = source.program(allocation)?;
                if !program.instructions.is_empty() && program.check_immediate().is_ok() {
                    if fallback.insert(allocation, first).is_some() {
                        return Err("noncausal opening command".into());
                    }
                    immediate.push(allocation);
                }
            }
            let mut value = plan_receipt(&plan);
            value["immediate_fallbacks"] = json!(immediate);
            prices.push(value);
            roots.insert(first, plan);
        }
        let mut receipt = match task.solve() {
            Ok(value) => {
                let mut result = value.receipt(&policy.evidence);
                result["improves_fixed"] =
                    json!(value.lower().sub(&source.solution.upper).is_positive());
                result
            }
            Err(reason) => json!({"randomized_relaxation_error":reason}),
        };
        receipt["menus"] = json!(menus);
        receipt["fixed_upper"] = json!(qs(&source.solution.upper));
        receipt["deterministic"] = json!(prices);
        receipt["hold"] = json!(baseline);
        receipt["scope"] = json!("paired growth conditional on the issued response laws. Each successor requires fresh evidence and custody at its observation.");
        Ok(Self {
            roots,
            fallback,
            receipt,
            task,
            menus,
        })
    }
}

impl Valuation {
    pub(in crate::economic) fn causal(
        &self,
        actions: &[Basket],
        end: u64,
    ) -> Result<Frontier, String> {
        let seconds = seconds(end)?;
        let mut policy = self.policy.clone();
        let initial = self.spendable(policy.model.states[0].clone())?;
        let mut book = CashBook {
            next: self.last_occurrence,
            flows: vec![Vec::new(); initial.pools.len()],
        };
        let mut cash = Vec::new();
        let mut traces = Vec::new();
        let mut epochs = BTreeSet::new();
        let mut sequenced = BTreeMap::new();
        let mut rows = Rows::new();
        for (i, program) in self.allocations().enumerate() {
            let paths = &actions
                .get(program.action)
                .ok_or("missing response")?
                .outcomes;
            let mut records = Vec::new();
            if paths.is_empty() {
                return Err("empty response support".into());
            }
            let mut outcomes = Vec::new();
            for (j, path) in paths.iter().enumerate() {
                outcomes.push(self.cash_row((i, j), path, end, &mut book, &initial)?);
                let trace = Trace::read(program, path)?;
                for &clock in trace.commands.keys().chain(trace.replies.keys()) {
                    if sequenced
                        .insert(clock.0, clock.1.is_some())
                        .is_some_and(|s| s != clock.1.is_some())
                    {
                        return Err("incomparable report clocks".into());
                    }
                }
                epochs.extend(trace.commands.keys().copied());
                records.push(trace);
            }
            rows.insert(i, (0..records.len()).collect());
            cash.push(outcomes);
            traces.push(records);
        }
        let first = epochs.first().copied().ok_or("no contingent commands")?;
        if first.0 != 0
            || traces
                .iter()
                .flatten()
                .any(|t| t.replies.keys().any(|k| *k < first))
            || epochs.last().is_some_and(|t| t.0 >= end)
        {
            return Err("missing opening command or invalid decision horizon".into());
        }
        let mut model = policy.model;
        model.actions.clear();
        model.states.truncate(1);
        model.states[0] = initial;
        for law in &mut model.laws {
            law.probabilities.clear();
        }
        let mut tree = Tree {
            source: self,
            cash,
            traces,
            epochs: epochs.into_iter().collect(),
            end,
            model,
            menus: Vec::new(),
            terminal: BTreeSet::new(),
        };
        let mut queue = VecDeque::from([History {
            state: 0,
            stage: 0,
            rows,
        }]);
        while let Some(h) = queue.pop_front() {
            tree.expand(h, &mut queue)?;
        }
        policy.model = tree.model;
        policy.action_ids = tree
            .menus
            .iter()
            .map(|v| json!(v.commands).to_string())
            .collect();
        let task = PolicyTask::Through {
            policy,
            horizon: Horizon {
                seconds,
                terminal: tree.terminal,
            },
        };
        Frontier::solve(self, task, tree.menus)
    }
}
