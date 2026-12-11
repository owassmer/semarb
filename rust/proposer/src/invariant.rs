//! Untrusted construction of continuous source-event implication witnesses.
//!
//! The source program stays intact. Search chooses nonnegative dual multipliers and submits
//! every initial, successor, cash-prefix and positive-wealth obligation to the pure kernel.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_expression::expression_is_constant;
use exact::policy_interval::{expression_interval, ScalarInterval};
use exact::policy_invariant::{
    check_implication, check_invariant_program, condition_implication, coordinate_bound,
    event_claims, implication_residual, initial_claims, intersect_bounds, state_expression,
    Implication, ImplicationProof, InvariantClaimGroup, InvariantProgram, InvariantWitness,
    StateConstraint,
};
use exact::policy_normalization::{collect_coordinates, specialize_expression};
use exact::policy_operator::{constant_expression, subtract_expression};
use exact::policy_state::state_form;
use std::collections::BTreeSet;

use crate::qmath::{q_div, q_dot, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, LpSolution, StandardFormLp};

struct Claim<'a> {
    target: &'a StateConstraint,
    premises: &'a [StateConstraint],
    bounds: &'a [Opt<ScalarInterval>],
}

fn accepted(state: &[usize], claim: &Claim<'_>, multipliers: Vec<Q>) -> Option<ImplicationProof> {
    let proof = ImplicationProof::Region { multipliers };
    match check_implication(state, claim.target, claim.premises, claim.bounds, &proof) {
        Verdict::Established { checked: () } => Some(proof),
        Verdict::Rejected { .. } | Verdict::Refuted { .. } => None,
    }
}

fn linear_region_proof(
    state: &[usize],
    claim: &Claim<'_>,
) -> Result<ImplicationProof, ProposerError> {
    if claim.target.coefficients.len() != state.len()
        || claim
            .premises
            .iter()
            .any(|premise| premise.coefficients.len() != state.len())
    {
        return Err(ProposerError::InvalidInput(
            "source implication state coefficients have a different dimension".to_owned(),
        ));
    }
    let width = claim.premises.len();
    if let Some(proof) = accepted(state, claim, vec![Q::zero(); width]) {
        return Ok(proof);
    }
    // Exact structural candidates also work when independent interval objectives are
    // unbounded but the combined source residual cancels their state coefficients.
    for index in 0..width {
        if state.iter().enumerate().any(|(position, &coordinate)| {
            matches!(claim.bounds.get(coordinate), Some(Opt::None))
                && claim.target.coefficients[position]
                    != claim.premises[index].coefficients[position]
        }) {
            continue;
        }
        let mut multipliers = vec![Q::zero(); width];
        multipliers[index] = Q::one();
        if let Some(proof) = accepted(state, claim, multipliers) {
            return Ok(proof);
        }
    }
    let target = match expression_interval(&claim.target.remainder, claim.bounds) {
        Opt::None => return Err(ProposerError::InvalidInput("source implication needs a joint residual certificate beyond independent interval objectives".to_owned())),
        Opt::Some { value } => value.lower,
    };
    let bounded = claim
        .premises
        .iter()
        .enumerate()
        .filter_map(|(index, premise)| {
            match expression_interval(&premise.remainder, claim.bounds) {
                Opt::None => None,
                Opt::Some { value } => Some((index, value.upper)),
            }
        })
        .collect::<Vec<_>>();
    if bounded.is_empty() {
        return Err(ProposerError::InvalidInput(
            "source implication has no bounded dual objective in the current proof region"
                .to_owned(),
        ));
    }
    let a = (0..state.len())
        .map(|coordinate| {
            bounded
                .iter()
                .map(|(index, _)| claim.premises[*index].coefficients[coordinate].clone())
                .collect()
        })
        .collect();
    let objective: Vec<_> = bounded.iter().map(|(_, value)| value.clone()).collect();
    let problem = StandardFormLp::build(a, claim.target.coefficients.clone(), objective.clone())?;
    let candidate = match solve_standard_form(&problem)? {
        LpSolution::Optimal { primal, .. } => primal,
        LpSolution::Infeasible { .. } => {
            return Err(ProposerError::InvalidInput(
                "no state-canceling nonnegative dual exists in this source proof region".to_owned(),
            ));
        }
        LpSolution::Unbounded { point, ray } => {
            let amount = q_div(
                &q_dot(&objective, &point)?.sub(&target).max(&Q::zero()),
                &q_dot(&objective, &ray)?.neg(),
            )?;
            point
                .iter()
                .zip(ray)
                .map(|(value, direction)| value.add(&amount.mul(&direction)))
                .collect()
        }
    };
    let mut multipliers = vec![Q::zero(); width];
    for ((index, _), value) in bounded.into_iter().zip(candidate) {
        multipliers[index] = value;
    }
    accepted(state, claim, multipliers).ok_or_else(|| {
        ProposerError::VerificationFailed(
            "the proposed dual did not establish the original continuous implication".to_owned(),
        )
    })
}

fn region_proof(state: &[usize], claim: &Claim<'_>) -> Result<ImplicationProof, ProposerError> {
    if let Ok(proof) = linear_region_proof(state, claim) {
        return Ok(proof);
    }
    // These coordinates form a sparse algebraic basis for this one source implication.
    // Future coordinates stay outside the controller's information/state domain.
    let original = std::iter::once(claim.target).chain(claim.premises.iter());
    let mut expressions = Vec::with_capacity(claim.premises.len() + 1);
    let mut coordinates = Vec::new();
    for constraint in original {
        let expression = match implication_residual(state, constraint, &[], &[]) {
            Opt::None => {
                return Err(ProposerError::InvalidInput(
                    "source implication has a malformed coefficient vector".to_owned(),
                ));
            }
            Opt::Some { value } => specialize_expression(&value, claim.bounds),
        };
        collect_coordinates(&expression, &mut coordinates);
        expressions.push(expression);
    }
    let forms: Vec<_> = expressions
        .iter()
        .map(|expression| state_form(&coordinates, expression))
        .collect();
    let joint = Claim {
        target: &forms[0],
        premises: &forms[1..],
        bounds: claim.bounds,
    };
    let proof = linear_region_proof(&coordinates, &joint)?;
    // A solver's change of algebraic coordinates carries no admission authority. The
    // exact checker must establish the unchanged original source claim with the same dual.
    verdict_to_result(check_implication(
        state,
        claim.target,
        claim.premises,
        claim.bounds,
        &proof,
    ))?;
    Ok(proof)
}

fn conditional_interval(
    state: &[usize],
    coordinate: usize,
    claim: &Claim<'_>,
) -> Result<Option<ScalarInterval>, ProposerError> {
    let Some(position) = state.iter().position(|index| *index == coordinate) else {
        return Ok(None);
    };
    let (mut lower, mut upper) = match &claim.bounds[coordinate] {
        Opt::None => (None, None),
        Opt::Some { value } => (Some(value.lower.clone()), Some(value.upper.clone())),
    };
    for premise in claim.premises {
        if premise.coefficients.len() != state.len()
            || premise.coefficients[position].is_zero()
            || premise
                .coefficients
                .iter()
                .enumerate()
                .any(|(index, value)| index != position && !value.is_zero())
        {
            continue;
        }
        let Opt::Some { value } = expression_interval(&premise.remainder, claim.bounds) else {
            continue;
        };
        let bound = q_div(&value.upper.neg(), &premise.coefficients[position])?;
        if premise.coefficients[position].is_positive() {
            lower = Some(match lower {
                None => bound,
                Some(old) => old.max(&bound),
            });
        } else {
            upper = Some(match upper {
                None => bound,
                Some(old) => old.min(&bound),
            });
        }
    }
    let (Some(lower), Some(upper)) = (lower, upper) else {
        return Ok(None);
    };
    if matches!(lower.compare(&upper), exact::num::Cmp::Greater) {
        return Ok(None);
    }
    if let Opt::Some { value } = &claim.bounds[coordinate] {
        if value.lower == lower && value.upper == upper {
            return Ok(None);
        }
    }
    Ok(Some(ScalarInterval { lower, upper }))
}

fn prove_with_bounds(
    state: &[usize],
    claim: &Claim<'_>,
    derived: &BTreeSet<usize>,
) -> Result<ImplicationProof, ProposerError> {
    let direct_error = match region_proof(state, claim) {
        Ok(proof) => return Ok(proof),
        Err(error) => error,
    };
    for &coordinate in state {
        if derived.contains(&coordinate)
            || coordinate >= claim.bounds.len()
            || expression_is_constant(&claim.target.remainder, coordinate)
        {
            continue;
        }
        let Some(interval) = conditional_interval(state, coordinate, claim)? else {
            continue;
        };
        let lower_target =
            match coordinate_bound(claim.bounds.len(), state, coordinate, &interval.lower, true) {
                Opt::Some { value } => value,
                Opt::None => continue,
            };
        let upper_target = match coordinate_bound(
            claim.bounds.len(),
            state,
            coordinate,
            &interval.upper,
            false,
        ) {
            Opt::Some { value } => value,
            Opt::None => continue,
        };
        let lower_claim = Claim {
            target: &lower_target,
            premises: claim.premises,
            bounds: claim.bounds,
        };
        let upper_claim = Claim {
            target: &upper_target,
            premises: claim.premises,
            bounds: claim.bounds,
        };
        let (Ok(lower), Ok(upper)) = (
            region_proof(state, &lower_claim),
            region_proof(state, &upper_claim),
        ) else {
            continue;
        };
        let Opt::Some { value: bounds } = intersect_bounds(claim.bounds, coordinate, &interval)
        else {
            continue;
        };
        let child_claim = Claim {
            target: claim.target,
            premises: claim.premises,
            bounds: &bounds,
        };
        let mut next_derived = derived.clone();
        next_derived.insert(coordinate);
        if let Ok(child) = prove_with_bounds(state, &child_claim, &next_derived) {
            return Ok(ImplicationProof::Bounds {
                coordinate,
                interval,
                lower: Box::new(lower),
                upper: Box::new(upper),
                child: Box::new(child),
            });
        }
    }
    let condition = first_condition(&claim.target.remainder).or_else(|| {
        claim
            .premises
            .iter()
            .find_map(|premise| first_condition(&premise.remainder))
    });
    if let Some((left, right)) = condition {
        let child = |when_le| -> Result<ImplicationProof, ProposerError> {
            let Opt::Some { value } = condition_implication(
                state,
                claim.target,
                claim.premises,
                claim.bounds,
                &left,
                &right,
                when_le,
            ) else {
                return Err(ProposerError::InvalidInput(
                    "conditional proof cover does not bind the original source coordinates"
                        .to_owned(),
                ));
            };
            prove_with_bounds(
                state,
                &Claim {
                    target: &value.target,
                    premises: &value.premises,
                    bounds: &value.bounds,
                },
                derived,
            )
        };
        let proof = ImplicationProof::Condition {
            left: left.clone(),
            right: right.clone(),
            when_le: Box::new(child(true)?),
            otherwise: Box::new(child(false)?),
        };
        verdict_to_result(check_implication(
            state,
            claim.target,
            claim.premises,
            claim.bounds,
            &proof,
        ))?;
        return Ok(proof);
    }
    Err(direct_error)
}

/// Split actual source conditionals, including those below native rounding, without
/// enclosing the continuing cash/state domain in a finite box. Innermost comparisons
/// come first, so a child cannot reintroduce its removed comparison through its guard.
fn first_condition(
    expression: &ScalarExpr<usize>,
) -> Option<(ScalarExpr<usize>, ScalarExpr<usize>)> {
    match expression {
        ScalarExpr::Const { .. } | ScalarExpr::Input { .. } => None,
        ScalarExpr::Neg { a } | ScalarExpr::Round { a, .. } => first_condition(a),
        ScalarExpr::Add { a, b }
        | ScalarExpr::Mul { a, b }
        | ScalarExpr::Least { a, b }
        | ScalarExpr::Greatest { a, b } => first_condition(a).or_else(|| first_condition(b)),
        ScalarExpr::DivOr { a, b, otherwise } => first_condition(a)
            .or_else(|| first_condition(b))
            .or_else(|| first_condition(otherwise)),
        ScalarExpr::IfLe { a, b, .. } => first_condition(a)
            .or_else(|| first_condition(b))
            .or_else(|| Some(((**a).clone(), (**b).clone()))),
    }
}

pub fn prove_implication(
    state: &[usize],
    claim: &Implication,
) -> Result<ImplicationProof, ProposerError> {
    prove_constraint(state, &claim.target, &claim.premises, &claim.bounds)
}

/// Borrow the original shared source group; a witness search does not clone that group
/// into every target or every event.
pub fn prove_constraint(
    state: &[usize],
    target: &StateConstraint,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
) -> Result<ImplicationProof, ProposerError> {
    let borrowed = Claim {
        target,
        premises,
        bounds,
    };
    let proof = prove_with_bounds(state, &borrowed, &BTreeSet::new())?;
    verdict_to_result(check_implication(state, target, premises, bounds, &proof))?;
    Ok(proof)
}

fn append_group_proofs(
    state: &[usize],
    group: &InvariantClaimGroup,
    proofs: &mut Vec<ImplicationProof>,
    label: &str,
) -> Result<(), ProposerError> {
    for (index, target) in group.targets.iter().enumerate() {
        let claim = Claim {
            target,
            premises: &group.premises,
            bounds: &group.bounds,
        };
        let proof = prove_with_bounds(state, &claim, &BTreeSet::new()).map_err(|error| {
            ProposerError::VerificationFailed(format!(
                "{label} source implication {index}: {error}"
            ))
        })?;
        proofs.push(proof);
    }
    Ok(())
}

pub fn prove_invariant(
    program: &InvariantProgram,
    invariants: Vec<StateConstraint>,
    positive_wealth_floor: Q,
) -> Result<InvariantWitness, ProposerError> {
    let mut witness = InvariantWitness {
        invariants,
        positive_wealth_floor,
        proofs: Vec::new(),
    };
    let initial = match initial_claims(program, &witness) {
        Opt::None => {
            return Err(ProposerError::InvalidInput(
                "source initial state or candidate invariant has an invalid representation"
                    .to_owned(),
            ));
        }
        Opt::Some { value } => value,
    };
    append_group_proofs(&program.state, &initial, &mut witness.proofs, "initial")?;
    for index in 0..program.events.len() {
        let group = match event_claims(program, &witness, index) {
            Opt::None => {
                return Err(ProposerError::InvalidInput(format!(
                    "source event {index} has an invalid representation"
                )));
            }
            Opt::Some { value } => value,
        };
        append_group_proofs(
            &program.state,
            &group,
            &mut witness.proofs,
            &format!("event {index}"),
        )?;
    }
    verdict_to_result(check_invariant_program(program, &witness))?;
    Ok(witness)
}

/// The source compiler supplies the actual maintenance and already reserved cash of one
/// pool. A reserve is a liability against this pool, never an additional wealth component.
/// These are observable state expressions; future fills cannot enter a current control.
pub struct PoolSolvency {
    pub cash_coordinate: usize,
    pub maintenance: ScalarExpr<usize>,
    pub reserved: ScalarExpr<usize>,
}

/// Propose a funded continuing invariant from the complete source obligations. Cash may
/// move below its opening value whenever the source proves maintenance, outstanding
/// reservations and the separately supplied positive wealth floor remain covered.
///
/// Position and settlement signs are not inferred here. For example, a short claim with
/// prepaid opposing-outcome basis can have a legitimate negative settlement component;
/// the compiler supplies its actual joint entitlement and funding obligations intact.
/// Every proposed predicate must still pass the original initial/event/map checker.
pub fn funded_policy_constraints(
    program: &InvariantProgram,
    pools: &[PoolSolvency],
    mut source_obligations: Vec<StateConstraint>,
) -> Result<Vec<StateConstraint>, ProposerError> {
    if source_obligations.iter().any(|obligation| {
        obligation.coefficients.len() != program.state.len()
            || !state_expression(&obligation.remainder, &program.state)
    }) {
        return Err(ProposerError::InvalidInput(
            "funded invariant obligations must use the original observable state".to_owned(),
        ));
    }
    for pool in pools {
        if !program.state.contains(&pool.cash_coordinate)
            || !state_expression(&pool.maintenance, &program.state)
            || !state_expression(&pool.reserved, &program.state)
        {
            return Err(ProposerError::InvalidInput(
                "pool maintenance and reservations must bind original observable coordinates"
                    .to_owned(),
            ));
        }
        let available = subtract_expression(
            &subtract_expression(
                &ScalarExpr::Input {
                    name: pool.cash_coordinate,
                },
                &pool.maintenance,
            ),
            &pool.reserved,
        );
        source_obligations.push(state_form(&program.state, &available));
    }
    Ok(source_obligations)
}

/// Search the capital-preserving candidate without restricting the source state domain.
/// These inequalities are candidate invariants: every initial and native event obligation
/// is subsequently proved by the same kernel, so a negative pending payment or an unsafe
/// open order defeats the candidate instead of disappearing from its support.
pub fn prove_capital_preservation(
    program: &InvariantProgram,
    observations: &[Opt<Q>],
    cash_coordinates: &[usize],
    invariants: Vec<StateConstraint>,
) -> Result<InvariantWitness, ProposerError> {
    let (invariants, floor) =
        capital_preservation_candidate(program, observations, cash_coordinates, invariants)?;
    prove_invariant(program, invariants, floor)
}

/// Construct the same feasible-candidate predicates without pretending that the global
/// coordinates alone establish a native map invariant. The caller must submit these
/// predicates to the original global or joint-map claim stream before using them.
pub fn capital_preservation_constraints(
    program: &InvariantProgram,
    observations: &[Opt<Q>],
    cash_coordinates: &[usize],
    mut invariants: Vec<StateConstraint>,
) -> Result<Vec<StateConstraint>, ProposerError> {
    if observations.len() != program.state.len()
        || cash_coordinates
            .iter()
            .any(|coordinate| !program.state.contains(coordinate))
    {
        return Err(ProposerError::InvalidInput(
            "source initial cash coordinates have a different state dimension".to_owned(),
        ));
    }
    for (position, &coordinate) in program.state.iter().enumerate() {
        if coordinate >= program.bounds.len() {
            return Err(ProposerError::InvalidInput(
                "source state coordinate exceeds its environment".to_owned(),
            ));
        }
        let Opt::Some { value: initial } = &observations[position] else {
            continue;
        };
        let lower = if cash_coordinates.contains(&coordinate) {
            initial.clone()
        } else {
            initial.min(&Q::zero())
        };
        let mut coefficients = vec![Q::zero(); program.state.len()];
        coefficients[position] = Q::one();
        invariants.push(StateConstraint {
            coefficients,
            remainder: constant_expression(&lower.neg()),
        });
        if !cash_coordinates.contains(&coordinate) {
            let mut coefficients = vec![Q::zero(); program.state.len()];
            coefficients[position] = Q::one().neg();
            invariants.push(StateConstraint {
                coefficients,
                remainder: constant_expression(&initial.max(&Q::zero())),
            });
        }
    }
    Ok(invariants)
}

pub fn capital_preservation_candidate(
    program: &InvariantProgram,
    observations: &[Opt<Q>],
    cash_coordinates: &[usize],
    invariants: Vec<StateConstraint>,
) -> Result<(Vec<StateConstraint>, Q), ProposerError> {
    let invariants =
        capital_preservation_constraints(program, observations, cash_coordinates, invariants)?;
    let mut initial_bounds = program.bounds.clone();
    for (&coordinate, observation) in program.state.iter().zip(observations) {
        if let Opt::Some { value } = observation {
            initial_bounds[coordinate] = Opt::Some {
                value: ScalarInterval {
                    lower: value.clone(),
                    upper: value.clone(),
                },
            };
        }
    }
    let wealth = match implication_residual(&program.state, &program.wealth, &[], &[]) {
        Opt::None => {
            return Err(ProposerError::InvalidInput(
                "source wealth has an invalid dimension".to_owned(),
            ));
        }
        Opt::Some { value } => value,
    };
    let floor = match expression_interval(&wealth, &initial_bounds) {
        Opt::None => {
            return Err(ProposerError::InvalidInput(
                "the current candidate needs a joint initial-wealth bound".to_owned(),
            ));
        }
        Opt::Some { value } => value.lower,
    };
    if !floor.is_positive() {
        return Err(ProposerError::InvalidInput(
            "log wealth requires a positive source-established capital value".to_owned(),
        ));
    }
    Ok((invariants, floor))
}
