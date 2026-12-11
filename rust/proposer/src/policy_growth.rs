//! Candidate lower certificates derived from the source's proved positive capital floor.
//!
//! Search supplies an initial wealth bound and exact log precision. Every proposed bound
//! and every original native event is checked on the unchanged source relation. This is a
//! lower certificate; it does not supply a common adverse law or an optimality conclusion.

use exact::amount::ScalarExpr;
use exact::logarithm::log_interval;
use exact::num::{PosQ, Sign, Q};
use exact::opt::Opt;
use exact::policy_bellman::{build_bellman_residual, BellmanDirection};
use exact::policy_growth::{
    bias_bound_residual, check_policy_growth, state_premises, BellmanParameters, BiasBoundsWitness,
    ConditionalMoments, EventBellmanWitness, PolicyGrowthWitness,
};
use exact::policy_interval::{expression_interval, ScalarInterval};
use exact::policy_invariant::{
    check_implication, event_claims, implication_residual, initial_claims, ImplicationProof,
    InvariantClaimGroup, InvariantProgram, InvariantWitness, StateConstraint,
};
use exact::policy_log_bound::{
    check_residual_certificate, log_comparison_expression, log_comparison_residual,
    log_lower_residual, log_ratio_relation, log_ratio_residual, LogBoundWitness,
    LogComparisonWitness, LogRatioWitness, ResidualCertificate,
};
use exact::policy_normalization::{collect_coordinates, specialize_expression};
use exact::policy_operator::{constant_expression, subtract_expression};
use exact::policy_residual::{argument_coefficient, earlier_argument, LogTerm, PolicyResidual};
use exact::policy_state::state_form;

use crate::invariant::prove_constraint;
use crate::qmath::{q_div, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, LpSolution, StandardFormLp};
use exact::policy_map_program::{
    check_map_policy_growth, map_global_event_claims_with_aggregates, MapInvariantWitness,
    MapProgram,
};

pub use crate::policy_search::{
    prove_growth, prove_growth_with_ratios, prove_map_growth, prove_map_growth_with_ratios,
    rank_map_growth_candidates, BellmanSearch, MapGrowthCandidate, RankedMapGrowth,
};

fn required<T>(value: Opt<T>, context: &str) -> Result<T, ProposerError> {
    match value {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(ProposerError::InvalidInput(context.to_owned())),
    }
}

fn support_certificate(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    logarithms: Vec<LogBoundWitness>,
    log_terms: u64,
) -> Result<ResidualCertificate, ProposerError> {
    let lower = verdict_to_result(log_lower_residual(
        state,
        target,
        premises,
        bounds,
        &logarithms,
        log_terms,
    ))?;
    let claim = state_form(state, &lower);
    let scalar = prove_constraint(state, &claim, premises, bounds)?;
    Ok(ResidualCertificate::LogBounds { logarithms, scalar })
}

fn positive_number(value: Q, context: &str) -> Result<PosQ, ProposerError> {
    match value {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Ok(size),
        Q::Zero
        | Q::Of {
            sign: Sign::Neg,
            size: _,
        } => Err(ProposerError::InvalidInput(context.to_owned())),
    }
}

/// Find a source-supported ratio. These coordinates are an algebraic basis for proof
/// search, never new observed state variables or a restriction on the source support.
fn source_ratio(
    state: &[usize],
    numerator: &ScalarExpr<usize>,
    denominator: &ScalarExpr<usize>,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
) -> Result<(PosQ, ImplicationProof), ProposerError> {
    let mut expressions = Vec::with_capacity(premises.len() + 2);
    expressions.push(specialize_expression(numerator, bounds));
    expressions.push(specialize_expression(denominator, bounds));
    for premise in premises {
        let expression = required(
            implication_residual(state, premise, &[], &[]),
            "source ratio premise has malformed state coefficients",
        )?;
        expressions.push(specialize_expression(&expression, bounds));
    }
    let mut coordinates = Vec::new();
    for expression in &expressions {
        collect_coordinates(expression, &mut coordinates);
    }
    let forms: Vec<_> = expressions
        .iter()
        .map(|expression| state_form(&coordinates, expression))
        .collect();
    let numerator_constant = required(
        expression_interval(&forms[0].remainder, bounds),
        "source numerator needs a joint nonlinear comparison certificate",
    )?
    .lower;
    let denominator_constant = required(
        expression_interval(&forms[1].remainder, bounds),
        "source denominator needs a joint nonlinear comparison certificate",
    )?
    .upper;
    let bounded: Vec<_> = forms[2..]
        .iter()
        .enumerate()
        .filter_map(
            |(index, premise)| match expression_interval(&premise.remainder, bounds) {
                Opt::None => None,
                Opt::Some { value } => Some((index, value.upper)),
            },
        )
        .collect();
    let ratio_index = bounded.len();
    let mut matrix = Vec::with_capacity(coordinates.len() + 1);
    for coordinate in 0..coordinates.len() {
        let mut row: Vec<_> = bounded
            .iter()
            .map(|(index, _)| forms[index + 2].coefficients[coordinate].clone())
            .collect();
        row.push(forms[1].coefficients[coordinate].clone());
        row.push(Q::zero());
        matrix.push(row);
    }
    let mut constant_row: Vec<_> = bounded.iter().map(|(_, value)| value.clone()).collect();
    constant_row.push(denominator_constant);
    constant_row.push(Q::one());
    matrix.push(constant_row);
    let mut values = forms[0].coefficients.clone();
    values.push(numerator_constant);
    let mut objective = vec![Q::zero(); ratio_index + 2];
    objective[ratio_index] = Q::one().neg();
    let problem = StandardFormLp::build(matrix, values, objective)?;
    let candidate = match solve_standard_form(&problem)? {
        LpSolution::Optimal { primal, .. } => primal,
        LpSolution::Unbounded { point, ray } => point
            .into_iter()
            .zip(ray)
            .map(|(value, direction)| value.add(&direction))
            .collect(),
        LpSolution::Infeasible { .. } => {
            return Err(ProposerError::InvalidInput(
                "no source-supported nonnegative ratio in this proof region".to_owned(),
            ));
        }
    };
    let ratio = positive_number(
        candidate[ratio_index].clone(),
        "source comparison has no positive ratio",
    )?;
    let mut multipliers = vec![Q::zero(); premises.len()];
    for (position, (index, _)) in bounded.iter().enumerate() {
        multipliers[*index] = candidate[position].clone();
    }
    let proof = ImplicationProof::Region { multipliers };
    let comparison = log_comparison_expression(numerator, denominator, &ratio);
    let claim = state_form(state, &comparison);
    // The LP supplies a candidate only. The unchanged original source expressions,
    // coefficients and domain determine whether that candidate is admissible.
    verdict_to_result(check_implication(state, &claim, premises, bounds, &proof))?;
    Ok((ratio, proof))
}

fn source_argument_floor(
    state: &[usize],
    argument: &ScalarExpr<usize>,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
) -> Result<(PosQ, ImplicationProof), ProposerError> {
    if let Opt::Some { value } = expression_interval(argument, bounds) {
        if value.lower.is_positive() {
            let floor = positive_number(value.lower, "source logarithm floor must be positive")?;
            let claim = state_form(
                state,
                &subtract_expression(argument, &constant_expression(&floor.to_q())),
            );
            let proof = prove_constraint(state, &claim, premises, bounds)?;
            return Ok((floor, proof));
        }
    }
    source_ratio(
        state,
        argument,
        &constant_expression(&Q::one()),
        premises,
        bounds,
    )
}

/// A proposed normalized return expression names two ORIGINAL logarithm groups. It does
/// not assert their relationship: the pure kernel must prove numerator=denominator*ratio,
/// both original denominator and ratio positivity, and every bound used for the ratio.
#[derive(Clone)]
pub struct SourceRatioHint {
    pub numerator: usize,
    pub denominator: usize,
    pub ratio: ScalarExpr<usize>,
}

pub(crate) struct PreparedResidual {
    pub lower: ScalarExpr<usize>,
    ratios: Vec<LogRatioWitness>,
    comparisons: Vec<LogComparisonWitness>,
    logarithms: Vec<LogBoundWitness>,
}

fn source_argument_ceiling(
    state: &[usize],
    argument: &ScalarExpr<usize>,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
) -> Result<(Q, ImplicationProof), ProposerError> {
    let ceiling = match expression_interval(argument, bounds) {
        Opt::Some { value } => value.upper,
        Opt::None => {
            let (ratio, _) = source_ratio(
                state,
                &constant_expression(&Q::one()),
                argument,
                premises,
                bounds,
            )?;
            q_div(&Q::one(), &ratio.to_q())?
        }
    };
    let target = state_form(
        state,
        &subtract_expression(&constant_expression(&ceiling), argument),
    );
    let proof = prove_constraint(state, &target, premises, bounds)?;
    Ok((ceiling, proof))
}

fn normalized_ratio_witness(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    hint: &SourceRatioHint,
    coefficient: PosQ,
) -> Result<LogRatioWitness, ProposerError> {
    let (Some(numerator), Some(denominator)) = (
        target.logarithms.get(hint.numerator),
        target.logarithms.get(hint.denominator),
    ) else {
        return Err(ProposerError::InvalidInput(
            "normalized ratio names an absent original logarithm".to_owned(),
        ));
    };
    let (floor, floor_proof) =
        source_argument_floor(state, &denominator.argument, premises, bounds)?;
    let (ratio_floor, ratio_floor_proof) =
        source_argument_floor(state, &hint.ratio, premises, bounds)?;
    let relation = log_ratio_relation(&numerator.argument, &denominator.argument, &hint.ratio);
    let product_lower_proof =
        prove_constraint(state, &state_form(state, &relation), premises, bounds)?;
    let reverse = subtract_expression(&constant_expression(&Q::zero()), &relation);
    let product_upper_proof =
        prove_constraint(state, &state_form(state, &reverse), premises, bounds)?;
    Ok(LogRatioWitness {
        numerator: hint.numerator,
        denominator: hint.denominator,
        coefficient,
        ratio: hint.ratio.clone(),
        denominator_floor: floor.to_q(),
        floor_proof,
        ratio_floor: ratio_floor.to_q(),
        ratio_floor_proof,
        product_lower_proof,
        product_upper_proof,
    })
}

fn ratio_coefficient(coefficients: &[Q], hint: &SourceRatioHint) -> Result<PosQ, ProposerError> {
    let (Some(numerator), Some(denominator)) = (
        coefficients.get(hint.numerator),
        coefficients.get(hint.denominator),
    ) else {
        return Err(ProposerError::InvalidInput(
            "normalized ratio names an absent original logarithm".to_owned(),
        ));
    };
    if !numerator.is_positive() || !denominator.is_negative() {
        return Err(ProposerError::InvalidInput(
            "normalized ratio needs unconsumed original positive and negative mass".to_owned(),
        ));
    }
    positive_number(
        numerator.min(&denominator.neg()),
        "normalized ratio has no positive coefficient mass",
    )
}

fn consume_ratio(coefficients: &mut [Q], witness: &LogRatioWitness) {
    coefficients[witness.numerator] =
        coefficients[witness.numerator].sub(&witness.coefficient.to_q());
    coefficients[witness.denominator] =
        coefficients[witness.denominator].add(&witness.coefficient.to_q());
}

fn source_ratios(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    hints: &[SourceRatioHint],
) -> Result<Vec<LogRatioWitness>, ProposerError> {
    let mut coefficients = grouped_coefficients(target);
    let mut ratios = Vec::new();
    for hint in hints {
        let coefficient = ratio_coefficient(&coefficients, hint)?;
        let witness = normalized_ratio_witness(state, target, premises, bounds, hint, coefficient)?;
        consume_ratio(&mut coefficients, &witness);
        ratios.push(witness);
    }
    // Recognize an original explicit multiplicative ratio, retaining its shared world
    // coordinates. Other algebraic factorizations need a supplied hint and source proof;
    // failure here never changes the original source support or invents a probability law.
    for numerator in 0..target.logarithms.len() {
        for denominator in 0..target.logarithms.len() {
            if !coefficients[numerator].is_positive() || !coefficients[denominator].is_negative() {
                continue;
            }
            let ScalarExpr::Mul { a, b } = &target.logarithms[numerator].argument else {
                continue;
            };
            if **a != target.logarithms[denominator].argument {
                continue;
            }
            let hint = SourceRatioHint {
                numerator,
                denominator,
                ratio: (**b).clone(),
            };
            let coefficient = ratio_coefficient(&coefficients, &hint)?;
            if let Ok(witness) =
                normalized_ratio_witness(state, target, premises, bounds, &hint, coefficient)
            {
                consume_ratio(&mut coefficients, &witness);
                ratios.push(witness);
            }
        }
    }
    Ok(ratios)
}

fn grouped_coefficients(target: &PolicyResidual) -> Vec<Q> {
    (0..target.logarithms.len())
        .map(|index| {
            if earlier_argument(&target.logarithms, index) {
                Q::zero()
            } else {
                argument_coefficient(&target.logarithms, index)
            }
        })
        .collect()
}

pub(crate) fn prepare_residual_support_with_ratios(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    hints: &[SourceRatioHint],
    log_terms: u64,
) -> Result<PreparedResidual, ProposerError> {
    let ratios = source_ratios(state, target, premises, bounds, hints)?;
    let normalized = if ratios.is_empty() {
        target.clone()
    } else {
        verdict_to_result(log_ratio_residual(state, target, premises, bounds, &ratios))?
    };
    let target = &normalized;
    let mut coefficients = grouped_coefficients(target);
    let mut comparisons = Vec::new();
    for numerator in 0..coefficients.len() {
        for denominator in 0..coefficients.len() {
            if !coefficients[numerator].is_positive() || !coefficients[denominator].is_negative() {
                continue;
            }
            let denominator_argument = &target.logarithms[denominator].argument;
            let Ok((floor, floor_proof)) =
                source_argument_floor(state, denominator_argument, premises, bounds)
            else {
                continue;
            };
            let Ok((ratio, comparison_proof)) = source_ratio(
                state,
                &target.logarithms[numerator].argument,
                denominator_argument,
                premises,
                bounds,
            ) else {
                continue;
            };
            let amount = coefficients[numerator].min(&coefficients[denominator].neg());
            let coefficient = positive_number(amount.clone(), "comparison has no positive mass")?;
            comparisons.push(LogComparisonWitness {
                numerator,
                denominator,
                coefficient,
                ratio,
                denominator_floor: floor.to_q(),
                floor_proof,
                comparison_proof,
            });
            coefficients[numerator] = coefficients[numerator].sub(&amount);
            coefficients[denominator] = coefficients[denominator].add(&amount);
        }
    }
    let reduced = verdict_to_result(log_comparison_residual(
        state,
        target,
        premises,
        bounds,
        &comparisons,
        log_terms,
    ))?;
    let mut logarithms = Vec::with_capacity(reduced.logarithms.len());
    for term in &reduced.logarithms {
        let (floor, proof) = source_argument_floor(state, &term.argument, premises, bounds)?;
        if term.coefficient.is_positive() {
            let ceiling = source_argument_ceiling(state, &term.argument, premises, bounds);
            logarithms.push(match ceiling {
                Ok((ceiling, ceiling_proof))
                    if matches!(floor.to_q().compare(&ceiling), exact::num::Cmp::Less) =>
                {
                    LogBoundWitness::Secant {
                        floor: floor.to_q(),
                        proof,
                        ceiling,
                        ceiling_proof,
                    }
                }
                Ok(_) | Err(_) => LogBoundWitness::Monotone {
                    floor: floor.to_q(),
                    proof,
                },
            });
        } else {
            logarithms.push(LogBoundWitness::Tangent {
                floor: floor.to_q(),
                proof,
                anchor: floor,
            });
        }
    }
    let lower = verdict_to_result(log_lower_residual(
        state,
        &reduced,
        premises,
        bounds,
        &logarithms,
        log_terms,
    ))?;
    Ok(PreparedResidual {
        lower,
        ratios,
        comparisons,
        logarithms,
    })
}

pub(crate) fn prepare_residual_support(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    log_terms: u64,
) -> Result<PreparedResidual, ProposerError> {
    prepare_residual_support_with_ratios(state, target, premises, bounds, &[], log_terms)
}

pub(crate) fn finish_residual_support(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    prepared: PreparedResidual,
    log_terms: u64,
) -> Result<ResidualCertificate, ProposerError> {
    // The rate and conditional-moment coefficients may have changed during search. Rebuild
    // the scalar from the original residual; the prepared logarithms carry no scalar claim.
    let normalized = if prepared.ratios.is_empty() {
        target.clone()
    } else {
        verdict_to_result(log_ratio_residual(
            state,
            target,
            premises,
            bounds,
            &prepared.ratios,
        ))?
    };
    let reduced = verdict_to_result(log_comparison_residual(
        state,
        &normalized,
        premises,
        bounds,
        &prepared.comparisons,
        log_terms,
    ))?;
    let lower = verdict_to_result(log_lower_residual(
        state,
        &reduced,
        premises,
        bounds,
        &prepared.logarithms,
        log_terms,
    ))?;
    let scalar = prove_constraint(state, &state_form(state, &lower), premises, bounds)?;
    let witness = if prepared.ratios.is_empty() {
        ResidualCertificate::LogComparisons {
            comparisons: prepared.comparisons,
            logarithms: prepared.logarithms,
            scalar,
        }
    } else {
        ResidualCertificate::LogRatios {
            ratios: prepared.ratios,
            comparisons: prepared.comparisons,
            logarithms: prepared.logarithms,
            scalar,
        }
    };
    verdict_to_result(check_residual_certificate(
        state, target, premises, bounds, &witness, log_terms,
    ))?;
    Ok(witness)
}

/// Search over original grouped arguments, then submit the complete unchanged residual.
/// Every unmatched coefficient receives its own checked source floor/tangent. Failed
/// comparison search grants no admission; the pure kernel checks the resulting witness.
pub fn prove_residual_support(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    log_terms: u64,
) -> Result<ResidualCertificate, ProposerError> {
    let prepared = prepare_residual_support(state, target, premises, bounds, log_terms)?;
    finish_residual_support(state, target, premises, bounds, prepared, log_terms)
}

/// Consume proposed normalized returns only after their exact relationship to the original
/// log arguments is proved. In particular, supplying u/v does not bypass the identity proof.
pub fn prove_residual_support_with_ratios(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    hints: &[SourceRatioHint],
    log_terms: u64,
) -> Result<ResidualCertificate, ProposerError> {
    let prepared =
        prepare_residual_support_with_ratios(state, target, premises, bounds, hints, log_terms)?;
    finish_residual_support(state, target, premises, bounds, prepared, log_terms)
}

/// Construct h=-log(source wealth), with an initial lower bound and a continuing upper
/// bound. `initial_wealth_upper` is a proof-search anchor, not an asserted account fact:
/// its resulting tangent must be established from the original initial source relation.
pub fn prove_capital_floor_growth(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    source_moments: &[ConditionalMoments],
    initial_wealth_upper: &PosQ,
    log_terms: u64,
) -> Result<PolicyGrowthWitness, ProposerError> {
    let witness = capital_floor_growth_witness(
        program,
        invariant,
        source_moments,
        initial_wealth_upper,
        log_terms,
        |index| {
            required(
                event_claims(program, invariant, index),
                "invalid original event relation",
            )
        },
    )?;
    verdict_to_result(check_policy_growth(
        program,
        invariant,
        source_moments,
        &witness,
    ))?;
    Ok(witness)
}

/// The same bias and event search, consuming only the exact joint map support groups.
/// Final authority comes from the combined map/growth checker on the original source.
pub fn prove_map_capital_floor_growth(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    source_moments: &[ConditionalMoments],
    initial_wealth_upper: &PosQ,
    log_terms: u64,
) -> Result<PolicyGrowthWitness, ProposerError> {
    let witness = capital_floor_growth_witness(
        program,
        &invariant.global,
        source_moments,
        initial_wealth_upper,
        log_terms,
        |index| {
            required(
                map_global_event_claims_with_aggregates(program, maps, invariant, index),
                "invalid original joint map event relation",
            )
            .map(|group| group.claims)
        },
    )?;
    verdict_to_result(check_map_policy_growth(
        program,
        maps,
        invariant,
        source_moments,
        &witness,
    ))?;
    Ok(witness)
}

/// Certify a proposed rate with constant bias on the original continuous source support.
/// This proof family can establish positive growth without an upper wealth bound when
/// source transitions imply a sufficient joint wealth ratio. A proposed rate is never an
/// assumption: every original event and the complete hard invariant are checked below.
pub fn prove_constant_bias_growth(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    source_moments: &[ConditionalMoments],
    rate: &Q,
    log_terms: u64,
) -> Result<PolicyGrowthWitness, ProposerError> {
    let witness = constant_bias_growth_witness(
        program,
        invariant,
        source_moments,
        rate,
        log_terms,
        |index| {
            required(
                event_claims(program, invariant, index),
                "invalid original event relation",
            )
        },
    )?;
    verdict_to_result(check_policy_growth(
        program,
        invariant,
        source_moments,
        &witness,
    ))?;
    Ok(witness)
}

/// The same source ratio proof family with joint native-map support. Selected-cell
/// facts come only from the original map program and the combined kernel checks them.
pub fn prove_map_constant_bias_growth(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    source_moments: &[ConditionalMoments],
    rate: &Q,
    log_terms: u64,
) -> Result<PolicyGrowthWitness, ProposerError> {
    let witness = constant_bias_growth_witness(
        program,
        &invariant.global,
        source_moments,
        rate,
        log_terms,
        |index| {
            required(
                map_global_event_claims_with_aggregates(program, maps, invariant, index),
                "invalid original joint map event relation",
            )
            .map(|group| group.claims)
        },
    )?;
    verdict_to_result(check_map_policy_growth(
        program,
        maps,
        invariant,
        source_moments,
        &witness,
    ))?;
    Ok(witness)
}

fn constant_bias_growth_witness(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    source_moments: &[ConditionalMoments],
    rate: &Q,
    log_terms: u64,
    mut event_support: impl FnMut(usize) -> Result<InvariantClaimGroup, ProposerError>,
) -> Result<PolicyGrowthWitness, ProposerError> {
    if source_moments.len() != program.events.len() {
        return Err(ProposerError::InvalidInput(
            "conditional source moments do not cover every original event".to_owned(),
        ));
    }
    let parameters = BellmanParameters {
        rate: rate.clone(),
        bias: PolicyResidual {
            scalar: constant_expression(&Q::zero()),
            logarithms: Vec::new(),
        },
        log_terms,
    };
    let initial = required(
        initial_claims(program, invariant),
        "invalid original initial relation",
    )?;
    let continuing = required(
        state_premises(program, invariant),
        "invalid continuing source invariant",
    )?;
    let initial_lower_proof = prove_residual_support(
        &program.state,
        &bias_bound_residual(&parameters.bias, &Q::zero(), true),
        &initial.premises,
        &initial.bounds,
        log_terms,
    )?;
    let continuing_upper_proof = prove_residual_support(
        &program.state,
        &bias_bound_residual(&parameters.bias, &Q::zero(), false),
        &continuing,
        &program.bounds,
        log_terms,
    )?;
    let mut events = Vec::with_capacity(program.events.len());
    for (index, source) in source_moments.iter().enumerate() {
        let claims = event_support(index)?;
        let moment_multipliers = vec![Q::zero(); source.features.len()];
        let target = required(
            build_bellman_residual(
                program,
                index,
                &parameters.bias,
                &parameters.rate,
                BellmanDirection::Lower,
                &source.features,
                &moment_multipliers,
            ),
            "invalid original Bellman expression",
        )?;
        let residual = prove_residual_support(
            &program.state,
            &target,
            &claims.premises,
            &claims.bounds,
            log_terms,
        )?;
        let elapsed = state_form(&program.state, &program.events[index].transition.elapsed);
        let elapsed_nonnegative =
            prove_constraint(&program.state, &elapsed, &claims.premises, &claims.bounds)?;
        events.push(EventBellmanWitness {
            moment_multipliers,
            residual,
            elapsed_nonnegative,
        });
    }
    Ok(PolicyGrowthWitness {
        parameters,
        bias_bounds: BiasBoundsWitness {
            initial_lower: Q::zero(),
            continuing_upper: Q::zero(),
            initial_lower_proof,
            continuing_upper_proof,
        },
        events,
    })
}

fn capital_floor_growth_witness(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    source_moments: &[ConditionalMoments],
    initial_wealth_upper: &PosQ,
    log_terms: u64,
    mut event_support: impl FnMut(usize) -> Result<InvariantClaimGroup, ProposerError>,
) -> Result<PolicyGrowthWitness, ProposerError> {
    if source_moments.len() != program.events.len() {
        return Err(ProposerError::InvalidInput(
            "conditional source moments do not cover every original event".to_owned(),
        ));
    }
    let floor = &invariant.positive_wealth_floor;
    let wealth = required(
        implication_residual(&program.state, &program.wealth, &[], &[]),
        "source wealth has malformed coordinates",
    )?;
    let lower_log = required(
        log_interval(floor, log_terms),
        "capital floor is not positive",
    )?;
    let initial_log = required(
        log_interval(&initial_wealth_upper.to_q(), log_terms),
        "initial source wealth anchor has no logarithmic enclosure",
    )?;
    let parameters = BellmanParameters {
        rate: Q::zero(),
        bias: PolicyResidual {
            scalar: constant_expression(&Q::zero()),
            logarithms: vec![LogTerm {
                coefficient: Q::one().neg(),
                argument: wealth.clone(),
            }],
        },
        log_terms,
    };
    let initial_lower = initial_log.upper.neg();
    let continuing_upper = lower_log.lower.neg();
    let initial = required(
        initial_claims(program, invariant),
        "invalid original initial relation",
    )?;
    let continuing = required(
        state_premises(program, invariant),
        "invalid continuing source invariant",
    )?;
    let floor_claim = state_form(
        &program.state,
        &subtract_expression(&wealth, &constant_expression(floor)),
    );
    let initial_floor = prove_constraint(
        &program.state,
        &floor_claim,
        &initial.premises,
        &initial.bounds,
    )?;
    let continuing_floor =
        prove_constraint(&program.state, &floor_claim, &continuing, &program.bounds)?;
    let initial_lower_proof = support_certificate(
        &program.state,
        &bias_bound_residual(&parameters.bias, &initial_lower, true),
        &initial.premises,
        &initial.bounds,
        vec![LogBoundWitness::Tangent {
            floor: floor.clone(),
            proof: initial_floor,
            anchor: initial_wealth_upper.clone(),
        }],
        log_terms,
    )?;
    let continuing_upper_proof = support_certificate(
        &program.state,
        &bias_bound_residual(&parameters.bias, &continuing_upper, false),
        &continuing,
        &program.bounds,
        vec![LogBoundWitness::Monotone {
            floor: floor.clone(),
            proof: continuing_floor,
        }],
        log_terms,
    )?;
    let mut events = Vec::with_capacity(program.events.len());
    for (index, source) in source_moments.iter().enumerate() {
        let claims = event_support(index)?;
        let moment_multipliers = vec![Q::zero(); source.features.len()];
        let target = required(
            build_bellman_residual(
                program,
                index,
                &parameters.bias,
                &parameters.rate,
                BellmanDirection::Lower,
                &source.features,
                &moment_multipliers,
            ),
            "invalid original Bellman expression",
        )?;
        let residual = support_certificate(
            &program.state,
            &target,
            &claims.premises,
            &claims.bounds,
            Vec::new(),
            log_terms,
        )?;
        let elapsed = state_form(&program.state, &program.events[index].transition.elapsed);
        let elapsed_nonnegative =
            prove_constraint(&program.state, &elapsed, &claims.premises, &claims.bounds)?;
        events.push(EventBellmanWitness {
            moment_multipliers,
            residual,
            elapsed_nonnegative,
        });
    }
    let witness = PolicyGrowthWitness {
        parameters,
        bias_bounds: BiasBoundsWitness {
            initial_lower,
            continuing_upper,
            initial_lower_proof,
            continuing_upper_proof,
        },
        events,
    };
    Ok(witness)
}
