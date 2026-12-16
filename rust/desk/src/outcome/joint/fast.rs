//! Price the executable portfolio and the unchanged incumbent on the same domain.
//! A search interruption is not evidence for either one.
use exact::num::Q;
use super::{resolution, Decision, Joint, Tier};
use crate::outcome::sleeve::{Sleeve, SleeveLedger};
use exact::factored::contingent_surplus;
use proposer::{
    factored::{
        envelope::{allocate, strict_entries, Allocation, Branches, Goal},
        with_deadline, WorstCase,
    },
    qmath::{verdict_to_result, ProposerError},
};
use std::time::Instant;

pub(crate) fn timed_out_decision(joint: &Joint) -> Decision {
    let mut decision = unchanged(joint);
    *decision
        .refusals
        .entry("search: wall-clock budget exceeded".to_owned())
        .or_default() += 1;
    decision.timed_out = true;
    decision
}

fn unchanged(joint: &Joint) -> Decision {
    Decision {
        tier: None,
        units: joint.hold.clone(),
        changed: Vec::new(),
        chosen: None,
        holding: None,
        same_law_lower: None,
        portfolio_upper: None,
        generated: 0,
        rounds: 0,
        refusals: joint.refusals.clone(),
        prices: Default::default(),
        timed_out: false,
        interrupted_after: None,
    }
}

/// Only mathematical inputs cross into background optimization. No
/// submission handle, market cursor or grant can be obtained here.
struct Kernel<'a> {
    problem: &'a super::FactoredProblem,
    hold: &'a std::sync::Arc<Vec<Q>>,
    depth: &'a super::depth::Depth,
    precision: &'a Q,
}

/// Each refuted sweep splits the executable lattice by the actual
/// excess. A published leaf carries the parent bound while other
/// branches are open. A closed search takes the largest leaf bound.
fn funded(
    joint: &Kernel<'_>,
    residual: Option<&Residual<'_>>,
    upper: Vec<exact::num::Q>,
    goal: Goal,
    terms: u64,
) -> Result<(WorstCase, Allocation), ProposerError> {
    use exact::num::{Cmp, Q};
    let mut branches = Branches::caps(upper);
    let mut best: Option<(WorstCase, Allocation)> = None;
    let mut ceiling = Q::zero();
    let mut root = None;
    while branches.advance() {
        let (held, mut solution) = allocate(
            joint.problem,
            joint.hold,
            branches.upper(),
            joint.precision,
            terms,
            goal,
        )?;
        let initial = root.get_or_insert_with(|| solution.upper.clone());
        let conflict = match residual {
            Some(plan) => joint.depth.conflict_against(&solution.units, &plan.reserved)?,
            None => joint.depth.conflict(&solution.units)?,
        };
        if conflict.is_empty() {
            if goal == Goal::Publish && solution.gain.is_positive() {
                solution.upper = initial.clone();
                return Ok((held, solution));
            }
            ceiling = ceiling.max(&solution.upper);
            let improves = best.as_ref().is_none_or(|(_, prev)| {
                solution.gain.compare(&prev.gain) == Cmp::Greater
                    || (solution.gain == prev.gain
                        && prev.units == **joint.hold
                        && solution.units != **joint.hold)
            });
            if improves {
                best = Some((held, solution));
            }
        } else {
            for (column, bound) in conflict {
                branches.push_upper(column, bound);
            }
        }
    }
    let (held, mut solution) =
        best.ok_or_else(|| ProposerError::InvalidInput("empty depth partition".into()))?;
    solution.upper = ceiling;
    Ok((held, solution))
}

pub(super) struct Residual<'a> {
    pub added: &'a std::collections::BTreeMap<usize, Q>,
    pub unavailable: &'a dyn Fn(&super::Column) -> bool,
    pub reserved: Vec<exact::liquidity::RouteUse>,
}

pub(super) fn decide_exact(
    joint: &Joint,
    sleeves: &SleeveLedger,
    column_sleeves: &[Sleeve],
    deadline: Option<Instant>,
    goal: Goal,
    residual: Option<&Residual<'_>>,
) -> Result<Decision, String> {
    let domain = &joint.problem.domain;
    // A retained settlement law or inventory still needs an admissible
    // joint law and solvent holding point even when the last act vanished.
    if joint.columns.is_empty() && domain.scopes.is_empty() {
        let mut decision = unchanged(joint);
        // Each eliminated scope admits a simultaneous adverse extension.
        // With no remaining uncertainty and a solvent hold, its relative
        // log gain of zero is also an attainable upper bound.
        if !joint.projected.is_empty()
            && domain.atoms.is_empty()
            && domain.bounds.is_empty()
            && domain.free_wealth.is_positive()
            && joint.problem.portfolio_b.iter().all(|bound| !bound.is_negative())
        {
            decision.same_law_lower = Some(Q::zero());
            decision.portfolio_upper = Some(Q::zero());
        }
        return Ok(decision);
    }
    if !column_sleeves.is_empty() && column_sleeves.len() != joint.columns.len() {
        return Err("one statistical attribution per portfolio column required".into());
    }
    let kernel = Kernel {
        problem: &joint.problem, hold: &joint.hold, precision: &joint.precision, depth: &joint.depth,
    };
    let eligible = |j: usize| column_sleeves.get(j).is_none_or(|&s| sleeves.is_active(s));
    let unavailable = |j: usize| residual.is_some_and(|plan| {
        plan.added.contains_key(&j) || (plan.unavailable)(&joint.columns[j])
    });
    match optimize(&kernel, eligible, unavailable, residual, deadline, goal)? {
        Some(mut decision) => {
            decision.refusals.clone_from(&joint.refusals);
            Ok(decision)
        }
        None => Ok(timed_out_decision(joint)),
    }
}

pub(super) fn refine(certificate: &super::Comparison, end: Instant) -> Result<Option<Decision>, String> {
    let kernel = Kernel {
        problem: &certificate.problem, hold: &certificate.hold,
        precision: &certificate.precision, depth: &certificate.depth,
    };
    let eligible = |j: usize| certificate.eligible.get(j).is_none_or(|&active| active);
    optimize(&kernel, eligible, |_| false, None, Some(end), Goal::CloseGap)
}

fn optimize(
    joint: &Kernel<'_>,
    eligible: impl Fn(usize) -> bool,
    unavailable: impl Fn(usize) -> bool,
    residual: Option<&Residual<'_>>,
    deadline: Option<Instant>,
    goal: Goal,
) -> Result<Option<Decision>, String> {
    let domain = &joint.problem.domain;
    let (_, terms) = resolution(domain, joint.hold, joint.precision)?;
    let structural = (0..domain.columns).any(|j| !eligible(j)).then(|| strict_entries(domain));
    // compile_geometry puts one quantity cap per column first. Cash
    // revisions and residual debits do not change that ordering.
    let upper = (0..domain.columns).map(|j| {
        if unavailable(j) || (!eligible(j) && !structural.as_ref().is_some_and(|entries| entries[j])) {
            joint.hold[j].clone()
        } else {
            joint.problem.portfolio_b[j].clone()
        }
    }).collect();
    let result = with_deadline(deadline, || funded(joint, residual, upper, goal, terms));
    let (holding, solution) = match result {
        Ok(value) => value,
        Err(ProposerError::BudgetExceeded) => return Ok(None),
        Err(e) => return Err(e.to_string()),
    };
    // Price the difference under a single joint law. A zero vector here
    // can still carry stochastic wealth in the scope's held claims.
    let same_law_lower = Some(solution.gain);
    let surplus = verdict_to_result(contingent_surplus(domain, &solution.units, joint.hold))
        .map_err(|e| e.to_string())?;
    let tier = if surplus {
        Some(Tier::CertifiedSurplus)
    } else if same_law_lower
        .as_ref()
        .is_some_and(|value| value.is_positive())
    {
        Some(Tier::CredalGrowth)
    } else {
        None
    };
    let acts = tier.is_some();
    let mut changed = Vec::new();
    if acts {
        for (index, (take, hold)) in solution.units.iter().zip(joint.hold.iter()).enumerate() {
            if take != hold {
                changed.push(index);
            }
        }
    }
    let holding = std::sync::Arc::new(holding);
    Ok(Some(Decision {
        tier,
        changed,
        units: if acts {
            std::sync::Arc::new(solution.units)
        } else {
            joint.hold.clone()
        },
        chosen: Some(if acts {
            std::sync::Arc::new(solution.worst)
        } else {
            holding.clone()
        }),
        holding: Some(holding),
        same_law_lower,
        portfolio_upper: Some(solution.upper),
        generated: solution.generated,
        rounds: solution.rounds,
        refusals: Default::default(),
        prices: std::sync::Arc::new(solution.prices),
        timed_out: false,
        interrupted_after: None,
    }))
}
