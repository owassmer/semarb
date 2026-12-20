//! Price the executable portfolio and the unchanged incumbent on the same domain.
//! A search interruption is not evidence for either one.
use exact::num::Q;
use super::{resolution, Decision, Joint, Tier};
use crate::outcome::sleeve::{Sleeve, SleeveLedger};
use exact::factored::contingent_surplus;
use proposer::{
    factored::{
        envelope::{allocate, infeasible_components, strict_entries, Allocation, Branches, Goal},
        with_deadline, FactoredProblem, WorstCase,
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
        chosen_cash_floor: None,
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
    let unavailable = |j: usize| {
        joint.blocked_unbounded_close.contains(&j)
            || residual.is_some_and(|plan| {
                plan.added.contains_key(&j) || (plan.unavailable)(&joint.columns[j])
            })
    };
    match optimize(&kernel, eligible, unavailable, residual, deadline, goal) {
        Ok(Some(mut decision)) => {
            if !decision.changed.is_empty() {
                joint.verify_tail_solvency(&decision.units)?;
                joint.verify_mdd_solvency(&decision.units, decision.tier)?;
            }
            decision.refusals.clone_from(&joint.refusals);
            Ok(decision)
        }
        Ok(None) => Ok(timed_out_decision(joint)),
        Err(OptimizeError::Infeasible) if goal == Goal::Publish => {
            // Meta-Law #3 local fail-closed isolation: when one component carries contradictory
            // credal rows (e.g. an observation marginal conflicting with a System One factor),
            // isolate ONLY the conflicting component(s) — widening their local credal set K_g -> Γ_g
            // to preserve exact worst-case solvency over any held inventory and locking their
            // columns at `hold` — so unrelated healthy components continue trading cleanly.
            let Some((isolated_problem, bad_cols, bad_count)) =
                isolate_infeasible(&joint.problem, &joint.columns)?
            else {
                return Err("invalid input: no joint law satisfies the credal rows".into());
            };
            let isolated_kernel = Kernel {
                problem: &isolated_problem,
                hold: &joint.hold,
                precision: &joint.precision,
                depth: &joint.depth,
            };
            let isolated_unavailable = |j: usize| bad_cols[j] || unavailable(j);
            match optimize(
                &isolated_kernel,
                eligible,
                isolated_unavailable,
                residual,
                deadline,
                goal,
            ) {
                Ok(Some(mut decision)) => {
                    if !decision.changed.is_empty() {
                        joint.verify_tail_solvency(&decision.units)?;
                        joint.verify_mdd_solvency(&decision.units, decision.tier)?;
                    }
                    decision.refusals.clone_from(&joint.refusals);
                    *decision
                        .refusals
                        .entry("credal: conflicting laws on component".to_owned())
                        .or_default() += u64::try_from(bad_count)
                        .map_err(|_| "infeasible component count overflow".to_owned())?;
                    Ok(decision)
                }
                Ok(None) => Ok(timed_out_decision(joint)),
                Err(OptimizeError::Infeasible) => {
                    Err("invalid input: no joint law satisfies the credal rows".into())
                }
                Err(OptimizeError::Other(msg)) => Err(msg),
            }
        }
        Err(OptimizeError::Infeasible) => {
            Err("invalid input: no joint law satisfies the credal rows".into())
        }
        Err(OptimizeError::Other(msg)) => Err(msg),
    }
}

fn isolate_infeasible(
    problem: &FactoredProblem,
    columns: &[super::Column],
) -> Result<Option<(FactoredProblem, Vec<bool>, usize)>, String> {
    let bad = infeasible_components(&problem.domain).map_err(|e| e.to_string())?;
    if bad.is_empty() {
        return Ok(None);
    }
    let mut bad_rows = vec![false; problem.domain.bounds.len()];
    let mut bad_cols = vec![false; problem.domain.columns];
    let mut bad_scope_count = 0usize;
    let mut bad_row_count = 0usize;
    for (scopes, rows) in &bad {
        bad_scope_count += scopes.len();
        for &r in rows {
            if !bad_rows[r] {
                bad_rows[r] = true;
                bad_row_count += 1;
            }
        }
        for &s in scopes {
            for leg in &problem.domain.scopes[s].legs {
                bad_cols[leg.column] = true;
            }
        }
    }
    let bad_col_count = bad_cols.iter().filter(|&&c| c).count();
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        // classified(measured_machine): sample cap for stderr diagnostic line
        const DIAGNOSTIC_SAMPLE: usize = 8;
        let sample: Vec<String> = bad_cols
            .iter()
            .enumerate()
            .filter(|(_, &b)| b)
            .take(DIAGNOSTIC_SAMPLE)
            .filter_map(|(j, _)| columns.get(j))
            .filter_map(|c| c.unit.first())
            .map(|l| format!("{}:{}", l.origin, String::from_utf8_lossy(&l.listing.1)))
            .collect();
        eprintln!(
            "credal_infeasible_isolated components={} scopes={} rows={} columns={} sample={:?}",
            bad.len(),
            bad_scope_count,
            bad_row_count,
            bad_col_count,
            sample,
        );
    }
    let mut isolated_domain = (*problem.domain).clone();
    for (r, &drop_row) in bad_rows.iter().enumerate() {
        if drop_row {
            isolated_domain.bounds[r] = Q::zero();
        }
    }
    for scope in &mut isolated_domain.scopes {
        scope.terms.retain(|t| !bad_rows[t.row]);
    }
    isolated_domain.atoms.retain(|a| !bad_rows[a.row]);
    Ok(Some((
        FactoredProblem {
            domain: isolated_domain.into(),
            portfolio_a: problem.portfolio_a.clone(),
            portfolio_b: problem.portfolio_b.clone(),
        },
        bad_cols,
        bad.len(),
    )))
}

#[derive(Debug)]
enum OptimizeError {
    Infeasible,
    Other(String),
}

fn optimize(
    joint: &Kernel<'_>,
    eligible: impl Fn(usize) -> bool,
    unavailable: impl Fn(usize) -> bool,
    residual: Option<&Residual<'_>>,
    deadline: Option<Instant>,
    goal: Goal,
) -> Result<Option<Decision>, OptimizeError> {
    let domain = &joint.problem.domain;
    let (_, terms) = resolution(domain, joint.hold, joint.precision)
        .map_err(OptimizeError::Other)?;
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
        Err(ProposerError::InvalidInput(msg)) if msg == "no joint law satisfies the credal rows" => {
            return Err(OptimizeError::Infeasible);
        }
        Err(e) => return Err(OptimizeError::Other(e.to_string())),
    };
    // Price the difference under a single joint law. A zero vector here
    // can still carry stochastic wealth in the scope's held claims.
    let same_law_lower = Some(solution.gain);
    let surplus = verdict_to_result(contingent_surplus(domain, &solution.units, joint.hold))
        .map_err(|e| OptimizeError::Other(e.to_string()))?;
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
        chosen_cash_floor: None,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        factored::{FactoredDomain, FactoredLeg, FactoredScope, FactoredTerm},
        num::{PosMag, Sign},
        sparse::{SparseCoefficient, SparseMatrix},
    };
    use std::sync::Arc;

    fn q(n: i64, d: u64) -> Q {
        let sign = if n < 0 { Sign::Neg } else { Sign::Pos };
        Q::from_u64_ratio(sign, n.unsigned_abs(), PosMag::from_u64(d).unwrap())
    }

    #[test]
    fn infeasible_credal_component_isolates_locally_without_halting_healthy_component() {
        // Component 0: healthy positive-edge binary bet (P(win) >= 3/4, payoff +1 / -1).
        // Component 1: contradictory credal rows (P(w=0) >= 3/4 AND P(w=1) >= 3/4, sum = 3/2 > 1)
        // with an open losing-tail holding (hold[1] = 1, payoff +1 / -2).
        let healthy = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: 0,
                cash: vec![Q::one(), q(-1, 1)],
            }],
            terms: vec![FactoredTerm {
                world: 0,
                row: 0,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let conflicted = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: 1,
                cash: vec![Q::one(), q(-2, 1)],
            }],
            terms: vec![
                FactoredTerm {
                    world: 0,
                    row: 1,
                    legs: Vec::new(),
                    coefficient: Q::one(),
                },
                FactoredTerm {
                    world: 1,
                    row: 2,
                    legs: Vec::new(),
                    coefficient: Q::one(),
                },
            ],
        };
        let problem = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(20),
                columns: 2,
                bounds: vec![q(3, 4), q(3, 4), q(3, 4)],
                scopes: vec![healthy, conflicted],
                atoms: Vec::new(),
            }
            .into(),
            portfolio_a: SparseMatrix {
                rows: 2,
                columns: 4,
                coefficients: vec![
                    SparseCoefficient { row: 0, column: 0, value: Q::one() },
                    SparseCoefficient { row: 0, column: 2, value: Q::one() },
                    SparseCoefficient { row: 1, column: 1, value: Q::one() },
                    SparseCoefficient { row: 1, column: 3, value: Q::one() },
                ],
            }
            .into(),
            portfolio_b: vec![Q::from_u64(2), Q::from_u64(2)].into(),
        };
        let hold = Arc::new(vec![Q::zero(), Q::one()]);
        let precision = q(1, 100);
        let depth = super::super::depth::Depth::default();
        let raw_kernel = Kernel {
            problem: &problem,
            hold: &hold,
            precision: &precision,
            depth: &depth,
        };
        assert!(matches!(
            optimize(&raw_kernel, |_| true, |_| false, None, None, Goal::Publish),
            Err(OptimizeError::Infeasible)
        ));

        let (isolated_problem, bad_cols, bad_count) =
            isolate_infeasible(&problem, &[]).unwrap().expect("must isolate conflicted component");
        assert_eq!(bad_count, 1);
        assert_eq!(bad_cols, vec![false, true]);
        let iso_kernel = Kernel {
            problem: &isolated_problem,
            hold: &hold,
            precision: &precision,
            depth: &depth,
        };
        let decision = optimize(
            &iso_kernel,
            |_| true,
            |j| bad_cols[j],
            None,
            None,
            Goal::Publish,
        )
        .unwrap()
        .expect("isolated solve must certify");
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        assert!(decision.units[0].is_positive(), "healthy component must trade");
        assert!(decision.units[1] == Q::one(), "conflicted component must stay locked at hold");
        // Adversarial solvency check: held -2 tail on conflicted component MUST remain priced in Γ.
        let holding_wc = decision.holding.as_ref().unwrap();
        assert!(holding_wc.lower.wealth_min == Q::from_u64(18));
    }
}
