//! Rate and conditional-moment search on the complete original continuation operator.
//!
//! The LP chooses a proof, not a financial state space or a probability law. Each original
//! event keeps its source support, shared coordinates, native maps and conditional moments.
//! Its proposed rate is consumed only after the exact whole-program checker accepts it.

use exact::amount::ScalarExpr;
use exact::num::{Cmp, Q};
use exact::opt::Opt;
use exact::policy_bellman::{build_bellman_residual, BellmanDirection};
use exact::policy_growth::{
    bias_bound_residual, check_policy_growth, state_premises, BellmanParameters, BiasBoundsWitness,
    ConditionalMoments, EventBellmanWitness, PolicyGrowthWitness,
};
use exact::policy_interval::{expression_interval, ScalarInterval};
use exact::policy_invariant::{
    event_claims, implication_residual, initial_claims, InvariantClaimGroup, InvariantProgram,
    InvariantWitness, StateConstraint,
};
use exact::policy_map_program::{
    check_map_policy_growth, map_global_event_claims_with_aggregates, MapInvariantWitness,
    MapProgram,
};
use exact::policy_normalization::{collect_coordinates, specialize_expression};
use exact::policy_residual::PolicyResidual;
use exact::policy_state::state_form;

use crate::invariant::prove_constraint;
use crate::policy_growth::{
    finish_residual_support, prepare_residual_support_with_ratios, prove_residual_support,
    PreparedResidual, SourceRatioHint,
};
use crate::qmath::{q_div, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};

/// An observable bias and its proposed boundary values are search hints. Both boundaries
/// must be proved on the original initial relation and full continuing invariant. No wealth
/// ceiling, finite horizon, finite state quotient or unobserved control is introduced here.
pub struct BellmanSearch {
    pub bias: PolicyResidual,
    pub initial_bias_lower: Q,
    pub continuing_bias_upper: Q,
    pub log_terms: u64,
}

fn required<T>(value: Opt<T>, context: &str) -> Result<T, ProposerError> {
    match value {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(ProposerError::InvalidInput(context.to_owned())),
    }
}

struct LinearColumn {
    coefficients: Vec<Q>,
    constant: Q,
    moment: Option<usize>,
}

struct EventSearch {
    prepared: PreparedResidual,
    rate: Q,
    multipliers: Vec<Q>,
    ray: Option<(Q, Vec<Q>)>,
}

impl EventSearch {
    fn finite_rate(&self) -> Option<Q> {
        self.ray.is_none().then(|| self.rate.clone())
    }

    fn moment_multipliers(&self, rate: &Q) -> Result<Vec<Q>, ProposerError> {
        let amount = match &self.ray {
            None => {
                if matches!(rate.compare(&self.rate), Cmp::Greater) {
                    return Err(ProposerError::InvalidInput(
                        "common growth rate exceeds an original event certificate".to_owned(),
                    ));
                }
                Q::zero()
            }
            Some((increase, _)) => {
                if !increase.is_positive() {
                    return Err(ProposerError::VerificationFailed(
                        "growth search ray does not improve its stated rate".to_owned(),
                    ));
                }
                q_div(&rate.sub(&self.rate).max(&Q::zero()), increase)?
            }
        };
        Ok(match &self.ray {
            None => self.multipliers.clone(),
            Some((_, ray)) => self
                .multipliers
                .iter()
                .zip(ray)
                .map(|(value, direction)| value.add(&amount.mul(direction)))
                .collect(),
        })
    }
}

fn expression_form(
    expression: &ScalarExpr<usize>,
    coordinates: &[usize],
    bounds: &[Opt<ScalarInterval>],
) -> StateConstraint {
    state_form(coordinates, &specialize_expression(expression, bounds))
}

fn append_bounded_column(
    columns: &mut Vec<LinearColumn>,
    form: StateConstraint,
    bounds: &[Opt<ScalarInterval>],
    moment: Option<usize>,
) {
    if let Opt::Some { value } = expression_interval(&form.remainder, bounds) {
        columns.push(LinearColumn {
            coefficients: form.coefficients,
            constant: value.upper,
            moment,
        });
    }
}

/// A nonnegative dual on the original event. Rate has two nonnegative coordinates, so
/// negative certified rates remain representable. Conditional features and support facts
/// retain separate multipliers: moment information never becomes a hard-support premise.
fn search_event(
    state: &[usize],
    target: &PolicyResidual,
    elapsed: &ScalarExpr<usize>,
    moments: &ConditionalMoments,
    claims: &InvariantClaimGroup,
    ratios: &[SourceRatioHint],
    log_terms: u64,
) -> Result<EventSearch, ProposerError> {
    let prepared = prepare_residual_support_with_ratios(
        state,
        target,
        &claims.premises,
        &claims.bounds,
        ratios,
        log_terms,
    )?;
    let mut expressions = Vec::with_capacity(moments.features.len() + claims.premises.len() + 2);
    expressions.push(prepared.lower.clone());
    expressions.push(elapsed.clone());
    expressions.extend(moments.features.iter().cloned());
    for premise in &claims.premises {
        expressions.push(required(
            implication_residual(state, premise, &[], &[]),
            "growth support has malformed original state coefficients",
        )?);
    }
    let mut coordinates = Vec::new();
    for expression in &expressions {
        collect_coordinates(
            &specialize_expression(expression, &claims.bounds),
            &mut coordinates,
        );
    }
    let forms = expressions
        .iter()
        .map(|expression| expression_form(expression, &coordinates, &claims.bounds))
        .collect::<Vec<_>>();
    let target_constant = required(
        expression_interval(&forms[0].remainder, &claims.bounds),
        "growth search needs a joint nonlinear residual bound on the original support",
    )?
    .lower;
    let time_constant = required(
        expression_interval(&forms[1].remainder, &claims.bounds),
        "growth search needs a joint elapsed-time bound on the original support",
    )?;
    let mut columns = vec![
        LinearColumn {
            coefficients: forms[1].coefficients.clone(),
            constant: time_constant.upper,
            moment: None,
        },
        LinearColumn {
            coefficients: forms[1].coefficients.iter().map(Q::neg).collect(),
            constant: time_constant.lower.neg(),
            moment: None,
        },
    ];
    for (index, form) in forms.iter().skip(2).enumerate() {
        append_bounded_column(
            &mut columns,
            form.clone(),
            &claims.bounds,
            (index < moments.features.len()).then_some(index),
        );
    }
    // Source coordinate boxes can discharge the remaining affine residual. Their dual
    // weights are proof-search variables only; no additional moment or premise is emitted.
    for (position, &coordinate) in coordinates.iter().enumerate() {
        let bound = claims.bounds.get(coordinate).ok_or_else(|| {
            ProposerError::InvalidInput(
                "growth expression exceeds the original coordinate environment".to_owned(),
            )
        })?;
        if let Opt::Some { value } = bound {
            let mut lower = vec![Q::zero(); coordinates.len()];
            lower[position] = Q::one();
            columns.push(LinearColumn {
                coefficients: lower,
                constant: value.lower.neg(),
                moment: None,
            });
            let mut upper = vec![Q::zero(); coordinates.len()];
            upper[position] = Q::one().neg();
            columns.push(LinearColumn {
                coefficients: upper,
                constant: value.upper.clone(),
                moment: None,
            });
        }
    }
    columns.push(LinearColumn {
        coefficients: vec![Q::zero(); coordinates.len()],
        constant: Q::one(),
        moment: None,
    });
    let mut matrix = (0..coordinates.len())
        .map(|coordinate| {
            columns
                .iter()
                .map(|column| column.coefficients[coordinate].clone())
                .collect()
        })
        .collect::<Vec<_>>();
    matrix.push(
        columns
            .iter()
            .map(|column| column.constant.clone())
            .collect(),
    );
    let mut values = forms[0].coefficients.clone();
    values.push(target_constant);
    let mut objective = vec![Q::zero(); columns.len()];
    objective[0] = Q::one().neg();
    objective[1] = Q::one();
    let problem = StandardFormLp::build(matrix, values, objective)?;
    let solution = solve_standard_form(&problem)?;
    verify_lp_solution(&problem, &solution)?;
    let (point, ray) = match solution {
        LpSolution::Optimal { primal, .. } => (primal, None),
        LpSolution::Unbounded { point, ray } => (point, Some(ray)),
        LpSolution::Infeasible { .. } => {
            return Err(ProposerError::InvalidInput(
                "no Bellman rate certificate in this original-support proof family".to_owned(),
            ));
        }
    };
    let moment_values = |values: &[Q]| {
        let mut multipliers = vec![Q::zero(); moments.features.len()];
        for (index, column) in columns.iter().enumerate() {
            if let Some(moment) = column.moment {
                multipliers[moment] = values[index].clone();
            }
        }
        multipliers
    };
    Ok(EventSearch {
        prepared,
        rate: point[0].sub(&point[1]),
        multipliers: moment_values(&point),
        ray: ray.map(|direction| (direction[0].sub(&direction[1]), moment_values(&direction))),
    })
}

fn growth_witness(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    moments: &[ConditionalMoments],
    search: &BellmanSearch,
    ratios: &[Vec<SourceRatioHint>],
    mut event_support: impl FnMut(usize) -> Result<InvariantClaimGroup, ProposerError>,
) -> Result<PolicyGrowthWitness, ProposerError> {
    if program.events.is_empty()
        || moments.len() != program.events.len()
        || (!ratios.is_empty() && ratios.len() != program.events.len())
    {
        return Err(ProposerError::InvalidInput(
            "growth search must cover every original event and conditional statement".to_owned(),
        ));
    }
    let initial = required(
        initial_claims(program, invariant),
        "invalid original initial relation in growth search",
    )?;
    let continuing = required(
        state_premises(program, invariant),
        "invalid original continuing invariant in growth search",
    )?;
    let bias_bounds = BiasBoundsWitness {
        initial_lower: search.initial_bias_lower.clone(),
        continuing_upper: search.continuing_bias_upper.clone(),
        initial_lower_proof: prove_residual_support(
            &program.state,
            &bias_bound_residual(&search.bias, &search.initial_bias_lower, true),
            &initial.premises,
            &initial.bounds,
            search.log_terms,
        )?,
        continuing_upper_proof: prove_residual_support(
            &program.state,
            &bias_bound_residual(&search.bias, &search.continuing_bias_upper, false),
            &continuing,
            &program.bounds,
            search.log_terms,
        )?,
    };
    let mut events = Vec::with_capacity(program.events.len());
    let mut rate: Option<Q> = None;
    for (index, source) in moments.iter().enumerate() {
        let claims = event_support(index)?;
        let target = required(
            build_bellman_residual(
                program,
                index,
                &search.bias,
                &Q::zero(),
                BellmanDirection::Lower,
                &source.features,
                &vec![Q::zero(); source.features.len()],
            ),
            "invalid original Bellman expression in growth search",
        )?;
        let event = search_event(
            &program.state,
            &target,
            &program.events[index].transition.elapsed,
            source,
            &claims,
            if ratios.is_empty() {
                &[]
            } else {
                &ratios[index]
            },
            search.log_terms,
        )
        .map_err(|error| {
            ProposerError::VerificationFailed(format!("original Bellman event {index}: {error}"))
        })?;
        if let Some(bound) = event.finite_rate() {
            rate = Some(match rate {
                None => bound,
                Some(current) => current.min(&bound),
            });
        }
        events.push(event);
    }
    let rate = rate.ok_or_else(|| {
        ProposerError::InvalidInput(
            "the source event certificates have no finite elapsed-time growth rate".to_owned(),
        )
    })?;
    let parameters = BellmanParameters {
        rate,
        bias: search.bias.clone(),
        log_terms: search.log_terms,
    };
    let mut witnesses = Vec::with_capacity(events.len());
    for (index, event) in events.into_iter().enumerate() {
        let claims = event_support(index)?;
        let moment_multipliers = event.moment_multipliers(&parameters.rate)?;
        let target = required(
            build_bellman_residual(
                program,
                index,
                &parameters.bias,
                &parameters.rate,
                BellmanDirection::Lower,
                &moments[index].features,
                &moment_multipliers,
            ),
            "growth search produced an invalid original Bellman expression",
        )?;
        let residual = finish_residual_support(
            &program.state,
            &target,
            &claims.premises,
            &claims.bounds,
            event.prepared,
            search.log_terms,
        )?;
        let elapsed_nonnegative = prove_constraint(
            &program.state,
            &state_form(&program.state, &program.events[index].transition.elapsed),
            &claims.premises,
            &claims.bounds,
        )?;
        witnesses.push(EventBellmanWitness {
            moment_multipliers,
            residual,
            elapsed_nonnegative,
        });
    }
    Ok(PolicyGrowthWitness {
        parameters,
        bias_bounds,
        events: witnesses,
    })
}

/// Search one common lower rate and the conditional-moment multipliers for every original
/// event. The caller owns faithful source compilation and supplies an inductive funding
/// invariant; this function never replaces that invariant with cash-preservation bounds.
pub fn prove_growth(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    moments: &[ConditionalMoments],
    search: &BellmanSearch,
) -> Result<PolicyGrowthWitness, ProposerError> {
    prove_growth_with_ratios(program, invariant, moments, search, &[])
}

/// Source-normalized return hints preserve uncertain shared returns for the original
/// conditional moments. The source identity and every claimed ratio bound are checked.
pub fn prove_growth_with_ratios(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    moments: &[ConditionalMoments],
    search: &BellmanSearch,
    ratios: &[Vec<SourceRatioHint>],
) -> Result<PolicyGrowthWitness, ProposerError> {
    let witness = growth_witness(program, invariant, moments, search, ratios, |index| {
        required(
            event_claims(program, invariant, index),
            "invalid original event relation in growth search",
        )
    })?;
    verdict_to_result(check_policy_growth(program, invariant, moments, &witness))?;
    Ok(witness)
}

/// The same search with the original native maps. The final checker establishes every
/// retained/default cell, selected/untouched event, aggregate and funding prefix before
/// accepting the lower Bellman bound. A candidate list is never treated as all controls.
pub fn prove_map_growth(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    moments: &[ConditionalMoments],
    search: &BellmanSearch,
) -> Result<PolicyGrowthWitness, ProposerError> {
    prove_map_growth_with_ratios(program, maps, invariant, moments, search, &[])
}

/// The map-preserving search with source-normalized return hints for every original event.
/// An absent hint leaves the original logarithms intact; it does not omit that event.
pub fn prove_map_growth_with_ratios(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    moments: &[ConditionalMoments],
    search: &BellmanSearch,
    ratios: &[Vec<SourceRatioHint>],
) -> Result<PolicyGrowthWitness, ProposerError> {
    let witness = growth_witness(
        program,
        &invariant.global,
        moments,
        search,
        ratios,
        |index| {
            required(
                map_global_event_claims_with_aggregates(program, maps, invariant, index),
                "invalid original joint map event relation in growth search",
            )
            .map(|group| group.claims)
        },
    )?;
    verdict_to_result(check_map_policy_growth(
        program, maps, invariant, moments, &witness,
    ))?;
    Ok(witness)
}

/// A candidate retains its complete original program and evidence-owned conditional
/// statements. Supplying this reference does not establish source-law realization or a
/// native order binding; those remain obligations of the source compiler and admission.
pub struct MapGrowthCandidate<'a> {
    pub program: &'a InvariantProgram,
    pub maps: &'a MapProgram,
    pub invariant: &'a MapInvariantWitness,
    pub moments: &'a [ConditionalMoments],
    pub growth: &'a PolicyGrowthWitness,
}

/// The lower rate and finite-time bias correction remain separate. Ranking lower bounds
/// is a feasible-policy search decision, never an upper bound or an optimality certificate.
pub struct RankedMapGrowth {
    pub candidate: usize,
    pub lower_rate: Q,
    pub bias_correction: Q,
}

pub fn rank_map_growth_candidates(
    candidates: &[MapGrowthCandidate<'_>],
) -> Result<Vec<RankedMapGrowth>, ProposerError> {
    let mut ranked = Vec::with_capacity(candidates.len());
    for (candidate, source) in candidates.iter().enumerate() {
        verdict_to_result(check_map_policy_growth(
            source.program,
            source.maps,
            source.invariant,
            source.moments,
            source.growth,
        ))?;
        ranked.push(RankedMapGrowth {
            candidate,
            lower_rate: source.growth.parameters.rate.clone(),
            bias_correction: source
                .growth
                .bias_bounds
                .initial_lower
                .sub(&source.growth.bias_bounds.continuing_upper),
        });
    }
    ranked.sort_by(
        |left, right| match right.lower_rate.compare(&left.lower_rate) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Greater => std::cmp::Ordering::Greater,
            Cmp::Equal => match right.bias_correction.compare(&left.bias_correction) {
                Cmp::Less => std::cmp::Ordering::Less,
                Cmp::Greater => std::cmp::Ordering::Greater,
                Cmp::Equal => left.candidate.cmp(&right.candidate),
            },
        },
    );
    Ok(ranked)
}
