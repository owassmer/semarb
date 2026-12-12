//! Price two actual counterfactual schedules from the same pre-cost inventory.
//! A latent atom is the same physical contingency before and after a read.
//! Its observation may split, never merge, an existing information class.
//! Time (seconds), decay, the observation debit and every no-result branch
//! belong in the native paths. The caller binds that causal interpretation,
//! the prior and the complete decision rosters, not just their numeric IDs.
//! This is a finite continuation comparison, not permission to acquire data.
use super::{game, invalid, Arm, DiscreteLaw, Interval, Menu, Problem};
use crate::growth::outer::frontier::{grouped, test_laws, Law, Path, Test};
use crate::qmath::{q_cmp, q_sum, verdict_to_result, ProposerError};
use exact::certificate::check_voi_claim;
use exact::num::Q;
use exact::policy_certificate::{
    derive_path_gains, derive_policy_moments, PolicyCoordinates, PolicyModel,
};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, ProposerError>;
pub type Prior = BTreeMap<u64, DiscreteLaw>;
pub type Policy = BTreeMap<u64, BTreeMap<u64, Q>>;

pub struct Schedule<'a> {
    pub model: &'a PolicyModel,
    pub unbounded: &'a [Vec<bool>],
    /// Common latent atom index -> state in this schedule. Every decision
    /// state occurs exactly once; terminal states do not carry prior mass.
    pub states: &'a [usize],
}

pub struct ByLaw {
    pub prior: DiscreteLaw,
    /// Conditional on this whole law, not optimized again after seeing it.
    pub excess: Interval,
    pub seconds: Q,
    pub cash_change: Option<Q>,
}

pub struct Value {
    /// Robust optimum in nats; upper includes every competing policy.
    pub optimum: Interval,
    pub policy: Policy,
    pub laws: BTreeMap<u64, ByLaw>,
}

pub struct Comparison {
    pub committed: Value,
    pub informed: Value,
    /// Signed, already net of path costs. Negative means a forced read hurts.
    pub improvement: Interval,
    pub cash: Option<Cash>,
}

/// Only available for a common fixed horizon and one actual unit of cash.
pub struct Cash {
    pub unit: u64,
    pub seconds: Q,
    pub best_committed: Q,
    pub best_informed: Q,
    /// Worst net change of the SAME policy attaining the informed log lower.
    pub selected: Q,
}

struct Frame<'a> {
    schedule: &'a Schedule<'a>,
    moments: Vec<Vec<exact::policy_certificate::PolicyActionMoments>>,
    index: Vec<BTreeMap<u64, usize>>,
    groups: BTreeMap<u64, Vec<usize>>,
    weights: Vec<Vec<Q>>,
}

impl<'a> Frame<'a> {
    fn new(s: &'a Schedule<'a>, prior: &Prior, terms: u64) -> Result<Self> {
        let m = s.model;
        if m.coordinates != PolicyCoordinates::NativeBalances
            || s.states.is_empty()
            || s.unbounded.len() != m.actions.len()
            || prior.len() != m.laws.len()
        {
            return Err(invalid("native schedule shape"));
        }
        let moments = verdict_to_result(derive_policy_moments(m, terms))?;
        let mut index = vec![BTreeMap::new(); m.states.len()];
        for (i, a) in m.actions.iter().enumerate() {
            if a.outcomes.len() != s.unbounded[i].len()
                || a.outcomes.iter().any(|o| !o.elapsed.is_positive())
                || index[a.from_state].insert(a.decision_id, i).is_some()
            {
                return Err(invalid("ambiguous program or clock"));
            }
        }
        let mut groups = BTreeMap::<u64, Vec<usize>>::new();
        let mut seen = vec![false; m.states.len()];
        for &i in s.states {
            if i >= seen.len()
                || seen[i]
                || index[i].is_empty()
                || m.states[i].pools != m.states[s.states[0]].pools
            {
                return Err(invalid(
                    "state missing, repeated or different opening inventory",
                ));
            }
            seen[i] = true;
            let group = groups.entry(m.states[i].information_class).or_default();
            if let Some(&first) = group.first() {
                if !index[i].keys().eq(index[first].keys()) {
                    return Err(invalid("menu depends on hidden state"));
                }
            }
            group.push(i);
        }
        if index
            .iter()
            .zip(seen)
            .any(|(row, used)| !used && !row.is_empty())
        {
            return Err(invalid("missing decision state"));
        }
        let mut weights = vec![];
        let mut ids = std::collections::BTreeSet::new();
        for h in &m.laws {
            let p = prior
                .get(&h.law_id)
                .ok_or_else(|| invalid("missing persistent prior"))?;
            if !ids.insert(h.law_id) || p.len() != s.states.len() {
                return Err(invalid("duplicate law or atom scope"));
            }
            let mut row = vec![Q::zero(); m.states.len()];
            for (&i, mass) in s.states.iter().zip(p.probs()) {
                row[i] = mass.clone();
            }
            weights.push(row);
        }
        Ok(Self {
            schedule: s,
            moments,
            index,
            groups,
            weights,
        })
    }

    fn solve(self, prior: &Prior, hurdle: &Q, cash: bool) -> Result<(Value, Option<Q>)> {
        let m = self.schedule.model;
        let n = m.laws.len();
        let problem = Problem {
            model: m,
            prior: self.weights.iter().map(Vec::as_slice).collect(),
            moments: self.moments,
            acts: self.index,
            unbounded: self.schedule.unbounded,
            hurdle,
        };
        let menus: Vec<_> = self
            .groups
            .iter()
            .map(|(&label, states)| problem.menu(label, states))
            .collect();
        let (lower, w) = game(&menus, n, false)?;
        let upper = game(&menus, n, true)?.0;
        let mut policy = Policy::new();
        let mut laws = BTreeMap::new();
        for h in &m.laws {
            laws.insert(
                h.law_id,
                ByLaw {
                    prior: prior[&h.law_id].clone(),
                    excess: Interval {
                        lower: Q::zero(),
                        upper: Q::zero(),
                    },
                    seconds: Q::zero(),
                    cash_change: cash.then(Q::zero),
                },
            );
        }
        let mut cash_menus = vec![];
        for (menu, draw) in menus.iter().zip(&w) {
            let mut row = BTreeMap::new();
            let mut arms = vec![];
            for (arm, x) in menu.arms.iter().zip(draw) {
                row.insert(arm.id, x.clone());
                let mut contribution = vec![];
                for (h, law) in m.laws.iter().enumerate() {
                    let v = laws
                        .get_mut(&law.law_id)
                        .ok_or_else(|| invalid("missing law"))?;
                    v.excess.lower = v.excess.lower.add(&x.mul(&arm.contribution[h].lower));
                    v.excess.upper = v.excess.upper.add(&x.mul(&arm.contribution[h].upper));
                    let mut change = Q::zero();
                    for &i in &self.groups[&menu.label] {
                        let a = problem.acts[i][&arm.id];
                        let mass = &problem.prior[h][i];
                        v.seconds = v
                            .seconds
                            .add(&x.mul(mass).mul(&problem.moments[h][a].duration));
                        if cash {
                            // Native successor balances were independently
                            // checked against every posting and opening pool.
                            for (o, p) in m.actions[a].outcomes.iter().zip(&law.probabilities[a]) {
                                let delta: Vec<_> = m.states[o.next_state]
                                    .pools
                                    .iter()
                                    .zip(&m.states[i].pools)
                                    .map(|(end, start)| end.opening_cash.sub(&start.opening_cash))
                                    .collect();
                                change = change.add(&mass.mul(p).mul(&q_sum(&delta)));
                            }
                        }
                    }
                    if let Some(amount) = &mut v.cash_change {
                        *amount = amount.add(&x.mul(&change));
                        contribution.push(Interval {
                            lower: change.clone(),
                            upper: change,
                        });
                    }
                }
                if cash {
                    arms.push(Arm {
                        id: arm.id,
                        contribution,
                    });
                }
            }
            if cash {
                cash_menus.push(Menu {
                    label: menu.label,
                    arms,
                });
            }
            policy.insert(menu.label, row);
        }
        let best = if cash {
            Some(game(&cash_menus, n, false)?.0)
        } else {
            None
        };
        Ok((
            Value {
                optimum: Interval { lower, upper },
                policy,
                laws,
            },
            best,
        ))
    }
}

fn common_clock(before: &Schedule<'_>, after: &Schedule<'_>) -> Option<Q> {
    let seconds = &before.model.actions[0].outcomes.first()?.elapsed;
    for s in [before, after] {
        if s.unbounded.iter().flatten().any(|&x| x)
            || s.model
                .actions
                .iter()
                .flat_map(|a| &a.outcomes)
                .any(|p| p.elapsed != *seconds)
        {
            return None;
        }
    }
    Some(seconds.clone())
}

/// The two games use one prior on latent atoms for each law ID. A policy
/// can depend only on the displayed class; the adversary sees the policy,
/// not its realized draw. No subtraction of inquiry costs a second time.
pub fn compare(
    before: &Schedule<'_>,
    after: &Schedule<'_>,
    prior: &Prior,
    hurdle: &Q,
    terms: u64,
) -> Result<Comparison> {
    if hurdle.is_negative() || before.states.len() != after.states.len() {
        return Err(invalid("hurdle or latent population"));
    }
    let a = Frame::new(before, prior, terms)?;
    let b = Frame::new(after, prior, terms)?;
    let mut labels = BTreeMap::new();
    for (&i, &j) in before.states.iter().zip(after.states) {
        let x = &before.model.states[i];
        let y = &after.model.states[j];
        if x.pools != y.pools
            || labels
                .insert(y.information_class, x.information_class)
                .is_some_and(|old| old != x.information_class)
        {
            return Err(invalid(
                "informed view forgot information or changed opening denominator",
            ));
        }
    }
    // Carry cancels exactly at a common horizon, even if cash units differ.
    // Never drop a time price while there is a differential or censored clock.
    let seconds = common_clock(before, after);
    if hurdle.is_zero() && seconds.is_none() {
        return Err(invalid("zero hurdle requires a fixed common horizon"));
    }
    let unit = before.model.states[0].pools[0].unit_id;
    let clock = seconds
        .filter(|_| {
            [before, after]
                .iter()
                .flat_map(|s| &s.model.states)
                .flat_map(|x| &x.pools)
                .all(|p| p.unit_id == unit && p.numeraire_rate == Q::one())
        })
        .map(|t| (unit, t));
    let (committed, base) = a.solve(prior, hurdle, clock.is_some())?;
    let (informed, paid) = b.solve(prior, hurdle, clock.is_some())?;
    let improvement = Interval {
        lower: informed.optimum.lower.sub(&committed.optimum.upper),
        upper: informed.optimum.upper.sub(&committed.optimum.lower),
    };
    let cash = if let Some((unit, seconds)) = clock {
        let selected = informed
            .laws
            .values()
            .filter_map(|v| v.cash_change.as_ref())
            .min_by(|x, y| q_cmp(x, y))
            .ok_or_else(|| invalid("empty cash comparison"))?
            .clone();
        Some(Cash {
            unit,
            seconds,
            best_committed: base.ok_or_else(|| invalid("missing committed cash"))?,
            best_informed: paid.ok_or_else(|| invalid("missing informed cash"))?,
            selected,
        })
    } else {
        None
    };
    Ok(Comparison {
        committed,
        informed,
        improvement,
        cash,
    })
}

/// A fixed, previously charged debit on every informed path, including the
/// no-answer decision. Must be a distinct, independently licensed posting.
pub struct Charge {
    pub pool: u64,
    pub term: u64,
    pub occurrence: u64,
    pub amount: Q,
    pub headroom: Q,
}

/// Demand both net robust log improvement and a separate exact funded cash
/// check. Recover the *gross* cash claim only by adding back an identified
/// debit; the exact checker then subtracts it once. No exponentiation of a
/// log expectation, and no release of reserves merely because this returns.
pub fn funded_net(
    before: &Schedule<'_>,
    after: &Schedule<'_>,
    prior: &Prior,
    hurdle: &Q,
    terms: u64,
    charge: &Charge,
) -> Result<Q> {
    let result = compare(before, after, prior, hurdle, terms)?;
    if !result.improvement.lower.is_positive() || !charge.amount.is_positive() {
        return Err(invalid("no strict paid information improvement"));
    }
    let cash = result
        .cash
        .ok_or_else(|| invalid("no comparable spendable cash horizon"))?;
    for (s, paid) in [(before, false), (after, true)] {
        let pools = &s.model.states[s.states[0]].pools;
        let index = pools
            .iter()
            .position(|p| p.pool_id == charge.pool)
            .ok_or_else(|| invalid("unknown acquisition pool"))?;
        if charge
            .headroom
            .sub(&pools[index].opening_cash)
            .is_positive()
        {
            return Err(invalid("headroom exceeds opening cash"));
        }
        for o in s.model.actions.iter().flat_map(|a| &a.outcomes) {
            let postings = &o.pool_paths[index].postings;
            let mut hits = postings.iter().enumerate().filter(|(_, p)| {
                p.posting.occurrence_id == charge.occurrence && p.posting.term_id == charge.term
            });
            if paid {
                let Some((0, p)) = hits.next() else {
                    return Err(invalid("missing initial inquiry debit"));
                };
                if p.posting.amount != charge.amount.neg() {
                    return Err(invalid("wrong inquiry amount"));
                }
            }
            if hits.next().is_some() {
                return Err(invalid("duplicate or common inquiry debit"));
            }
        }
    }
    let gross = cash
        .selected
        .add(&charge.amount)
        .sub(&cash.best_committed.max(&Q::zero()));
    verdict_to_result(check_voi_claim(
        &cash.best_committed,
        &cash.best_informed.add(&charge.amount),
        &gross,
        &charge.amount,
        &charge.headroom,
    ))
}

pub struct Stress {
    pub comparison: Comparison,
    pub laws: Vec<Law>,
}
impl Stress {
    pub fn test(&self, mass: &Q) -> Result<Test> {
        test_laws(&self.laws, mass)
    }
}

/// Keep the informed policy fixed but discard the informed execution kernel.
/// Retain the prior and the randomization in each observable class. Ask how
/// much mass on a predeclared event is needed to beat the *committed upper*
/// (in excess nats) across this larger set. Unobserved costs or missed path
/// support cannot be repaired by a statistical floor.
pub fn stress(
    before: &Schedule<'_>,
    after: &Schedule<'_>,
    prior: &Prior,
    hurdle: &Q,
    terms: u64,
    event: &[Vec<bool>],
) -> Result<Stress> {
    let comparison = compare(before, after, prior, hurdle, terms)?;
    let m = after.model;
    if event.len() != m.actions.len()
        || m.actions
            .iter()
            .zip(event)
            .any(|(a, mask)| a.outcomes.len() != mask.len())
    {
        return Err(invalid("incomplete acquisition event"));
    }
    let gains = verdict_to_result(derive_path_gains(m, terms))?;
    let mut laws = vec![];
    for h in &m.laws {
        let mut cells = vec![];
        for (&i, mass) in after.states.iter().zip(prior[&h.law_id].probs()) {
            let draw = &comparison.informed.policy[&m.states[i].information_class];
            for (k, a) in m
                .actions
                .iter()
                .enumerate()
                .filter(|(_, a)| a.from_state == i)
            {
                // A decision excluded for unbounded cost is not selected.
                let Some(x) = draw.get(&a.decision_id) else {
                    continue;
                };
                let paths = a
                    .outcomes
                    .iter()
                    .enumerate()
                    .map(|(j, o)| Path {
                        weight: Q::one(),
                        event: event[k][j],
                        censored: after.unbounded[k][j],
                        excess: gains[k][j]
                            .lower
                            .sub(&hurdle.mul(&o.elapsed))
                            .sub(&comparison.committed.optimum.upper),
                    })
                    .collect();
                cells.push((mass.mul(x), paths));
            }
        }
        laws.push(grouped(h.law_id, cells)?);
    }
    Ok(Stress { comparison, laws })
}
