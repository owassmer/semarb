//! Exact sparse portfolio search. Every native row and column remains in the problem.
//!
//! The economic compiler supplies inequalities with a nonnegative right-hand side and an
//! identity slack column per row. This supplies a feasible basis without a fabricated cash
//! state. Bland pivots operate on sparse dictionaries and an inverse column index; no dense
//! matrix, leg cutoff or search-step cutoff determines the answer.

use std::collections::{BTreeMap, BTreeSet};

use exact::growth_certificate::{CheckedGrowth, GrowthCertificate};
use exact::num::Q;
use exact::opt::Opt;
use exact::sparse::{check_sparse_growth, check_sparse_lp, SparseGrowthProblem, SparseMatrix};

use crate::portfolio::CertifiedPortfolio;
use crate::qmath::{q_div, q_lt, verdict_to_result, ProposerError};

#[derive(Clone, PartialEq, Eq)]
pub struct SparseSolution {
    pub primal: Vec<Q>,
    pub dual: Vec<Q>,
    pub objective: Q,
    pub pivots: usize,
}

fn invalid(message: &str) -> ProposerError {
    ProposerError::InvalidInput(message.to_owned())
}

fn dot(a: &[Q], b: &[Q]) -> Result<Q, ProposerError> {
    if a.len() != b.len() {
        return Err(invalid("sparse objective dimensions disagree"));
    }
    Ok(a.iter()
        .zip(b)
        .fold(Q::zero(), |v, (a, b)| v.add(&a.mul(b))))
}

fn replace_coefficient(
    rows: &mut [BTreeMap<usize, Q>],
    inverse: &mut [BTreeSet<usize>],
    row: usize,
    column: usize,
    value: Q,
) {
    if value.is_zero() {
        rows[row].remove(&column);
        inverse[column].remove(&row);
    } else {
        rows[row].insert(column, value);
        inverse[column].insert(row);
    }
}

/// Minimize c'x subject to Ax=b, x>=0. Slack columns are exactly `native_columns + row`.
/// Search returns a complete primal/dual pair only after the pure sparse kernel accepts it.
pub fn solve_with_slack_basis(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native_columns: usize,
) -> Result<SparseSolution, ProposerError> {
    if matrix.rows != b.len()
        || matrix.columns != c.len()
        || matrix.columns != native_columns + matrix.rows
    {
        return Err(invalid("sparse slack-basis dimensions disagree"));
    }
    if b.iter().any(Q::is_negative) || c[native_columns..].iter().any(|q| !q.is_zero()) {
        return Err(invalid(
            "native sparse basis requires nonnegative bounds and zero-cost identity slacks",
        ));
    }
    let mut rows = vec![BTreeMap::new(); matrix.rows];
    let mut inverse = vec![BTreeSet::new(); matrix.columns];
    let mut slack_seen = vec![false; matrix.rows];
    let mut previous = None;
    for entry in &matrix.coefficients {
        if entry.row >= matrix.rows
            || entry.column >= matrix.columns
            || entry.value.is_zero()
            || previous.is_some_and(|p| p >= (entry.row, entry.column))
        {
            return Err(invalid(
                "sparse matrix coordinates must be distinct, nonzero and ordered",
            ));
        }
        previous = Some((entry.row, entry.column));
        if entry.column >= native_columns {
            if entry.column != native_columns + entry.row || entry.value != Q::one() {
                return Err(invalid("native slack basis is not identity"));
            }
            slack_seen[entry.row] = true;
        } else {
            replace_coefficient(
                &mut rows,
                &mut inverse,
                entry.row,
                entry.column,
                entry.value.clone(),
            );
        }
    }
    if slack_seen.iter().any(|seen| !seen) {
        return Err(invalid("native slack column is missing"));
    }
    let mut rhs = b.to_vec();
    let mut basic: Vec<usize> = (native_columns..matrix.columns).collect();
    let mut reduced: BTreeMap<usize, Q> = c
        .iter()
        .enumerate()
        .filter(|(_, v)| !v.is_zero())
        .map(|(i, v)| (i, v.clone()))
        .collect();
    let mut negative: BTreeSet<usize> = reduced
        .iter()
        .filter(|(_, v)| v.is_negative())
        .map(|(&j, _)| j)
        .collect();
    let mut pivots = 0usize;
    while let Some(entering) = negative.iter().next().copied() {
        let mut leaving: Option<(usize, Q)> = None;
        for &i in &inverse[entering] {
            let coefficient = &rows[i][&entering];
            if !coefficient.is_positive() {
                continue;
            }
            let ratio = q_div(&rhs[i], coefficient)?;
            if leaving.as_ref().is_none_or(|(row, current)| {
                q_lt(&ratio, current) || (ratio == *current && basic[i] < basic[*row])
            }) {
                leaving = Some((i, ratio));
            }
        }
        let Some((pivot_row, next_rhs)) = leaving else {
            return Err(invalid(
                "native sparse relaxation has an improving unbounded ray",
            ));
        };
        let leaving_column = basic[pivot_row];
        let divisor = rows[pivot_row][&entering].clone();
        let mut pivot = BTreeMap::new();
        for (&column, value) in &rows[pivot_row] {
            if column != entering {
                pivot.insert(column, q_div(value, &divisor)?);
            }
        }
        pivot.insert(leaving_column, q_div(&Q::one(), &divisor)?);
        let affected: Vec<usize> = inverse[entering]
            .iter()
            .copied()
            .filter(|&i| i != pivot_row)
            .collect();
        for &column in rows[pivot_row].keys() {
            inverse[column].remove(&pivot_row);
        }
        rows[pivot_row] = pivot.clone();
        for &column in pivot.keys() {
            inverse[column].insert(pivot_row);
        }
        rhs[pivot_row] = next_rhs.clone();
        basic[pivot_row] = entering;
        for i in affected {
            let multiplier = rows[i][&entering].clone();
            replace_coefficient(&mut rows, &mut inverse, i, entering, Q::zero());
            rhs[i] = rhs[i].sub(&multiplier.mul(&next_rhs));
            for (&column, value) in &pivot {
                // A sparse coordinate absent from the map denotes the additive zero.
                let current = match rows[i].get(&column) {
                    Some(value) => value.clone(),
                    None => Q::zero(),
                };
                replace_coefficient(
                    &mut rows,
                    &mut inverse,
                    i,
                    column,
                    current.sub(&multiplier.mul(value)),
                );
            }
        }
        inverse[entering].clear();
        let multiplier = reduced
            .remove(&entering)
            .ok_or_else(|| invalid("entering objective coordinate disappeared"))?;
        negative.remove(&entering);
        for (&column, value) in &pivot {
            let current = match reduced.get(&column) {
                Some(value) => value.clone(),
                None => Q::zero(),
            };
            let next = current.sub(&multiplier.mul(value));
            if next.is_negative() {
                negative.insert(column);
            } else {
                negative.remove(&column);
            }
            if next.is_zero() {
                reduced.remove(&column);
            } else {
                reduced.insert(column, next);
            }
        }
        pivots = pivots
            .checked_add(1)
            .ok_or_else(|| invalid("pivot counter exceeded addressable memory"))?;
    }
    let mut primal = vec![Q::zero(); matrix.columns];
    for (row, &column) in basic.iter().enumerate() {
        primal[column] = rhs[row].clone();
    }
    let dual: Vec<Q> = (0..matrix.rows)
        .map(|row| match reduced.get(&(native_columns + row)) {
            Some(value) => value.neg(),
            None => Q::zero(),
        })
        .collect();
    let checked = verdict_to_result(check_sparse_lp(matrix, b, c, &primal, &dual))?;
    if !checked.gap.is_zero() {
        return Err(ProposerError::VerificationFailed(
            "sparse simplex returned a nonzero primal-dual gap".to_owned(),
        ));
    }
    let objective = dot(c, &primal)?;
    Ok(SparseSolution {
        primal,
        dual,
        objective,
        pivots,
    })
}

/// Full-simplex robust static growth has the optimizer of worst-case native cash wealth.
/// Γ factors have already been compiled as sparse epigraph constraints, producing one exact
/// worst-wealth coordinate. This routine does not assert any stochastic independence or time law.
pub fn solve_static_portfolio(
    problem: &SparseGrowthProblem,
    native_columns: usize,
) -> Result<SparseSolution, ProposerError> {
    if problem.base_cash.len() != 1 || problem.cash_flow.len() != 1 || problem.unit_cost.len() != 1
    {
        return Err(invalid(
            "factored native static problem requires one worst-wealth outcome",
        ));
    }
    let cost: Vec<Q> = problem.cash_flow[0]
        .iter()
        .zip(&problem.unit_cost[0])
        .map(|(flow, cost)| cost.sub(flow))
        .collect();
    solve_with_slack_basis(
        &problem.portfolio_a,
        &problem.portfolio_b,
        &cost,
        native_columns,
    )
}

/// Recheck the actual post-grid candidate and the whole-domain tangent upper in the pure kernel.
pub fn certify_static_portfolio(
    problem: &SparseGrowthProblem,
    candidate: &[Q],
    relaxation: &SparseSolution,
    terms: u64,
) -> Result<CertifiedPortfolio, ProposerError> {
    if problem.base_cash.len() != 1 {
        return Err(invalid(
            "static support was not reduced to its exact infimum",
        ));
    }
    let exposure: Vec<Q> = problem.cash_flow[0]
        .iter()
        .zip(&problem.unit_cost[0])
        .map(|(flow, cost)| {
            flow.sub(cost)
                .over(exact::num::Sign::Pos, &problem.bankroll)
        })
        .collect();
    let base = problem.base_cash[0]
        .sub(&problem.fixed_cost[0])
        .over(exact::num::Sign::Pos, &problem.bankroll);
    let wealth = base.add(&dot(&exposure, candidate)?);
    let reference = base.add(&dot(&exposure, &relaxation.primal)?);
    let logarithm = |value: &Q| match exact::logarithm::log_interval(value, terms) {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(invalid("native portfolio is not strictly solvent")),
    };
    let lower = logarithm(&wealth)?.lower.add(&problem.continuation[0]);
    let reference_log = logarithm(&reference)?.upper;
    let scale = problem.bankroll.to_q().mul(&reference);
    let portfolio_dual = relaxation
        .dual
        .iter()
        .map(|y| q_div(y, &scale))
        .collect::<Result<Vec<_>, _>>()?;
    let constant = reference_log
        .add(&q_div(&base.sub(&reference), &reference)?)
        .add(&problem.continuation[0]);
    let upper = constant.sub(&dot(&problem.portfolio_b, &portfolio_dual)?);
    let witness = GrowthCertificate {
        candidate: candidate.to_vec(),
        reference: vec![reference],
        probability_dual: vec![lower.clone()],
        adverse_lifts: vec![vec![Q::one()]],
        mixture: vec![Q::one()],
        portfolio_dual,
        log_terms: terms,
        maximum_gap: upper.sub(&lower),
    };
    let checked: CheckedGrowth = verdict_to_result(check_sparse_growth(problem, &witness))?;
    Ok(CertifiedPortfolio { witness, checked })
}
