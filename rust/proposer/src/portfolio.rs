//! Joint portfolio proposals for the exact growth checker.
//!
//! Native quantities, fee reserves, cash pools and shared resource rows are supplied by the
//! economic compiler. Search never replaces them with independent ticket scores. A relaxed
//! optimum proposes quantities; the caller supplies the executable post-grid candidate, and
//! the kernel checks that candidate and an upper bound over the entire supplied relaxation.

use exact::growth_certificate::{
    after_cost_affine, check_growth, matrix_vector, transpose_vector, CheckedGrowth,
    GrowthCertificate, GrowthProblem,
};
use exact::num::Q;
use exact::opt::Opt;

use crate::qmath::{q_div, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};

#[derive(Clone, PartialEq, Eq)]
pub struct PortfolioProposal {
    pub quantities: Vec<Q>,
    pub reference_wealth: Vec<Q>,
    /// A joint law on all hard-support rows, obtained from the maximin LP dual.
    pub adverse_law: Vec<Q>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CertifiedPortfolio {
    pub witness: GrowthCertificate,
    pub checked: CheckedGrowth,
}

fn required<T>(value: Opt<T>) -> Result<T, ProposerError> {
    match value {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(ProposerError::InvalidInput(
            "portfolio dimensions disagree".to_owned(),
        )),
    }
}

fn optimum(lp: &StandardFormLp) -> Result<(Vec<Q>, Vec<Q>, Q), ProposerError> {
    let solution = solve_standard_form(lp)?;
    verify_lp_solution(lp, &solution)?;
    match solution {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            ..
        } => Ok((primal, dual, objective)),
        LpSolution::Infeasible { .. } => Err(ProposerError::InvalidInput(
            "portfolio domain is infeasible".to_owned(),
        )),
        LpSolution::Unbounded { .. } => Err(ProposerError::InvalidInput(
            "portfolio objective is unbounded".to_owned(),
        )),
    }
}

/// Maximize the minimum after-cost wealth on every hard-support row. For the full probability
/// simplex this has the same optimizer as robust log growth. A narrower supported credal family
/// may improve the value: this remains a feasible proposal and its checked gap reports the room.
pub fn propose_maximin_portfolio(
    problem: &GrowthProblem,
) -> Result<PortfolioProposal, ProposerError> {
    let columns = problem
        .cash_flow
        .first()
        .ok_or(ProposerError::EmptyWorldSet)?
        .len();
    let (base, exposure) = required(after_cost_affine(problem, columns))?;
    if problem.portfolio_a.len() != problem.portfolio_b.len() {
        return Err(ProposerError::InvalidInput(
            "portfolio constraint dimensions disagree".to_owned(),
        ));
    }
    let worlds = base.len();
    let width = columns + 2 + worlds;
    let mut a = Vec::new();
    let mut b = problem.portfolio_b.clone();
    for row in &problem.portfolio_a {
        if row.len() != columns {
            return Err(ProposerError::InvalidInput(
                "portfolio row width disagrees".to_owned(),
            ));
        }
        let mut extended = row.clone();
        extended.resize(width, Q::zero());
        a.push(extended);
    }
    for world in 0..worlds {
        let mut row = exposure[world].clone();
        row.resize(width, Q::zero());
        row[columns] = Q::one().neg();
        row[columns + 1] = Q::one();
        row[columns + 2 + world] = Q::one().neg();
        a.push(row);
        b.push(base[world].neg());
    }
    let mut objective = vec![Q::zero(); width];
    objective[columns] = Q::one().neg();
    objective[columns + 1] = Q::one();
    let (primal, dual, _) = optimum(&StandardFormLp::build(a, b, objective)?)?;
    let quantities = primal[..columns].to_vec();
    let contribution = required(matrix_vector(&exposure, &quantities))?;
    let reference_wealth: Vec<Q> = base
        .iter()
        .zip(&contribution)
        .map(|(a, b)| a.add(b))
        .collect();
    if reference_wealth.iter().any(|w| !w.is_positive()) {
        return Err(ProposerError::InvalidInput(
            "no strictly solvent portfolio on complete support".to_owned(),
        ));
    }
    Ok(PortfolioProposal {
        quantities,
        reference_wealth,
        adverse_law: dual[problem.portfolio_a.len()..].to_vec(),
    })
}

/// Build both LP duals and the log tangent witness, then call `exact::check_growth`.
/// `adverse_lift` is optional and must be a feasible *joint* lift in the declared credal domain.
/// No estimated fill probability, elapsed time, independence assumption or fixed recovery time
/// enters this static certificate.
pub fn certify_portfolio(
    problem: &GrowthProblem,
    candidate: &[Q],
    reference: &[Q],
    adverse_lift: Option<&[Q]>,
    log_terms: u64,
) -> Result<CertifiedPortfolio, ProposerError> {
    let columns = candidate.len();
    let (base, exposure) = required(after_cost_affine(problem, columns))?;
    let contribution = required(matrix_vector(&exposure, candidate))?;
    if reference.len() != base.len() {
        return Err(ProposerError::InvalidInput(
            "reference support differs from candidate support".to_owned(),
        ));
    }
    let mut lower_values = Vec::new();
    let mut upper_values = Vec::new();
    for world in 0..base.len() {
        let actual = base[world].add(&contribution[world]);
        let lower = required(exact::logarithm::log_interval(&actual, log_terms))?;
        let upper = required(exact::logarithm::log_interval(&reference[world], log_terms))?;
        lower_values.push(lower.lower.add(&problem.continuation[world]));
        upper_values.push(upper.upper);
    }
    let lifts = problem
        .credal
        .projection
        .first()
        .ok_or(ProposerError::EmptyWorldSet)?
        .len();
    let probability_cost = required(transpose_vector(
        &problem.credal.projection,
        &lower_values,
        lifts,
    ))?;
    let (worst_lift, probability_dual, lower) = optimum(&StandardFormLp::build(
        problem.credal.a.clone(),
        problem.credal.b.clone(),
        probability_cost,
    )?)?;
    let lift = match adverse_lift {
        Some(lift) => lift.to_vec(),
        None => worst_lift,
    };
    let law = required(matrix_vector(&problem.credal.projection, &lift))?;
    let mut scaled_law = Vec::new();
    let mut constant = Q::zero();
    for world in 0..base.len() {
        scaled_law.push(q_div(&law[world], &reference[world])?);
        let correction = q_div(&base[world].sub(&reference[world]), &reference[world])?;
        constant = constant.add(
            &law[world].mul(
                &upper_values[world]
                    .add(&correction)
                    .add(&problem.continuation[world]),
            ),
        );
    }
    let coefficients = required(transpose_vector(&exposure, &scaled_law, columns))?;
    let (_, portfolio_dual, tangent_objective) = optimum(&StandardFormLp::build(
        problem.portfolio_a.clone(),
        problem.portfolio_b.clone(),
        coefficients.iter().map(Q::neg).collect(),
    )?)?;
    let upper = constant.sub(&tangent_objective);
    let witness = GrowthCertificate {
        candidate: candidate.to_vec(),
        reference: reference.to_vec(),
        probability_dual,
        adverse_lifts: vec![lift],
        mixture: vec![Q::one()],
        portfolio_dual,
        log_terms,
        maximum_gap: upper.sub(&lower),
    };
    let checked = verdict_to_result(check_growth(problem, &witness))?;
    Ok(CertifiedPortfolio { witness, checked })
}
