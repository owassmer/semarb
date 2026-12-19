//! Exact sparse portfolio search. Every native row and column remains in the problem.
//!
//! The economic compiler supplies inequalities with a nonnegative right-hand side and an
//! identity slack column per row. This supplies a feasible basis without a fabricated cash
//! state. Bland pivots operate on sparse dictionaries and an inverse column index; no dense
//! matrix, leg cutoff or search-step cutoff determines the answer.

mod dixon;
pub(crate) mod numerical;
pub mod sensitivity;

use std::collections::{BTreeMap, BTreeSet};

use exact::growth_certificate::{
    matrix_vector, transpose_vector, CheckedGrowth, GrowthCertificate,
};
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::sparse::{
    after_cost_affine, check_sparse_growth, check_sparse_lp, check_sparse_primal,
    SparseCoefficient, SparseGrowthProblem, SparseMatrix,
};

use crate::portfolio::CertifiedPortfolio;
use crate::qmath::{q_div, q_floor_on_grid, q_lt, q_pos_from_q, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};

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

struct JointProfile(Option<std::time::Instant>);

impl JointProfile {
    fn new() -> Self {
        Self(std::env::var_os("SEMARB_JOINT_PROFILE").map(|_| std::time::Instant::now()))
    }

    fn mark(&self, stage: &str) {
        if let Some(start) = self.0 {
            eprintln!(
                "joint stage={stage} elapsed_ms={}",
                start.elapsed().as_millis()
            );
        }
    }

    fn iteration(&self, iteration: usize, cuts: usize, terms: u64, reference: &[Q]) {
        if let Some(start) = self.0 {
            let limbs = reference.iter().map(Self::limbs).max();
            eprintln!("joint iteration={iteration} cuts={cuts} log_terms={terms} reference_limbs={limbs:?} elapsed_ms={}", start.elapsed().as_millis());
        }
    }

    fn limbs(value: &Q) -> usize {
        match value {
            Q::Zero => 0,
            Q::Of { size, .. } => size
                .numer()
                .as_mag()
                .limb_len()
                .max(size.denom().as_mag().limb_len()),
        }
    }

    fn rounding(&self, original: &Q, rounded: &Q) {
        if self.0.is_some() {
            eprintln!("joint stage=search_cut_rounding delta_nonnegative=true delta_below_accuracy_quarter=true original_limbs={} rounded_limbs={}", Self::limbs(original), Self::limbs(rounded));
        }
    }

    fn gap(&self, stage: &str, gap: &Q, target: &Q) -> Result<(), ProposerError> {
        if self.0.is_some() {
            let ratio = q_div(gap, target)?;
            // Only the diagnostic display is capped. Solver comparisons retain the exact
            // rational gap and the caller's unchanged requested accuracy.
            let limit = Q::from_u64(1_000_000);
            let capped = q_lt(&limit, &ratio) || q_lt(&ratio, &limit.neg());
            let displayed = if q_lt(&limit, &ratio) {
                limit
            } else if q_lt(&ratio, &limit.neg()) {
                limit.neg()
            } else {
                ratio
            };
            let ceiling = exact::amount::Rounding::Up.apply(&PosQ::one(), &displayed);
            eprintln!(
                "joint stage={stage} gap_target_ceiling={} capped={capped} negative={}",
                crate::qmath::q_to_ratio_string(&ceiling),
                gap.is_negative()
            );
        }
        Ok(())
    }
}

fn required<T>(value: Opt<T>) -> Result<T, ProposerError> {
    match value {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(invalid(
            "joint portfolio dimensions or positive wealth disagree",
        )),
    }
}

fn credal_optimum(lp: &StandardFormLp) -> Result<(Vec<Q>, Vec<Q>, Q), ProposerError> {
    let solution = solve_standard_form(lp)?;
    verify_lp_solution(lp, &solution)?;
    match solution {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            ..
        } => Ok((primal, dual, objective)),
        LpSolution::Infeasible { .. } => Err(invalid("joint credal domain is infeasible")),
        LpSolution::Unbounded { .. } => Err(invalid("joint credal expectation is unbounded")),
    }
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

fn validate_slack_basis(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native_columns: usize,
) -> Result<(), ProposerError> {
    if matrix.rows != b.len()
        || matrix.columns != c.len()
        || matrix.columns
            != native_columns
                .checked_add(matrix.rows)
                .ok_or_else(|| invalid("slack dimensions overflow"))?
    {
        return Err(invalid("sparse slack-basis dimensions disagree"));
    }
    if b.iter().any(Q::is_negative) || c[native_columns..].iter().any(|q| !q.is_zero()) {
        return Err(invalid(
            "native sparse basis requires nonnegative bounds and zero-cost identity slacks",
        ));
    }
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
        }
    }
    if slack_seen.iter().any(|seen| !seen) {
        return Err(invalid("native slack column is missing"));
    }
    Ok(())
}

/// Minimize c'x subject to Ax=b, x>=0. Slack columns are exactly `native_columns + row`.
/// Tries exact-kernel-verified `numerical::checked_face` first so large decimal-fraction LPs
/// (such as multi-book `interval_cover` and `bracket` scopes) never stall in bigint `Tableau`,
/// falling back to `Tableau` only when numerical face recovery returns `None`.
pub fn solve_with_slack_basis(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native_columns: usize,
) -> Result<SparseSolution, ProposerError> {
    validate_slack_basis(matrix, b, c, native_columns)?;
    if let Some(solution) = numerical::checked_face(matrix, b, c, native_columns, false)? {
        return Ok(solution);
    }
    let mut tableau = Tableau::new(matrix, b, c, native_columns)?;
    tableau.primal()?;
    tableau.solution(matrix, b, c)
}

/// Same exact slack-form solve as [`solve_with_slack_basis`], additionally returning the optimal
/// basic column indices so callers like `BracketBasis` can rebind updated RHS vectors in O(active)
/// without retaining a dense `M x M` inverse matrix.
pub(crate) fn solve_with_slack_basis_and_basis(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native_columns: usize,
) -> Result<(SparseSolution, Vec<usize>), ProposerError> {
    validate_slack_basis(matrix, b, c, native_columns)?;
    if let Some(pair) = numerical::checked_face_with_basis(matrix, b, c, native_columns)? {
        return Ok(pair);
    }
    let mut tableau = Tableau::new(matrix, b, c, native_columns)?;
    tableau.primal()?;
    let basic = tableau.basic.clone();
    let sol = tableau.solution(matrix, b, c)?;
    Ok((sol, basic))
}

pub(crate) fn rebind_slack_primal(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native: usize,
    basic: &[usize],
    dual: &[Q],
    strict_except: Option<(usize, usize)>,
) -> Result<Option<Vec<Q>>, ProposerError> {
    numerical::rebind_primal(matrix, b, c, native, basic, dual, strict_except)
}

#[cfg(test)]
pub(crate) fn checked_face_for_test(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native_columns: usize,
) -> Result<Option<SparseSolution>, ProposerError> {
    numerical::checked_face(matrix, b, c, native_columns, false)
}

/// Nested sparse relaxations with the same variables and costs and only new
/// rows. Re-use the optimal dictionary; a new cut starts with a zero dual
/// multiplier and can violate only primal feasibility. Each answer is still
/// checked against the entire current matrix by the kernel.
#[derive(Default)]
pub(crate) struct GrowingMaster {
    face: numerical::Dictionary,
    repair: Option<Tableau>,
    initializing: bool,
}

impl GrowingMaster {
    pub(crate) fn solve(&mut self, matrix:&SparseMatrix, b:&[Q], c:&[Q], native:usize) -> Result<SparseSolution,ProposerError> {
        if self.repair.is_none() {
            if let Some(solution) = self.face.solve(matrix, b, c, native)? {
                return Ok(solution);
            }
            // Incremental Bland f64 updates can drift or cycle on degenerate rhs=0 cutting-plane
            // LPs; try one fresh steepest-edge exact-input numerical solve (exact-kernel verified)
            // before permanently falling back to arbitrary-precision bigint Tableau pivoting.
            if let Some(solution) = numerical::checked_face(matrix, b, c, native, false)? {
                self.face = numerical::Dictionary::default();
                return Ok(solution);
            }
            self.repair = Some(Tableau::new(matrix, b, c, native)?);
            self.initializing = true;
        }
        let tableau = self.repair.as_mut().expect("exact master");
        // Both simplex loops check their deadline between complete pivots.
        // An interrupted initial repair still needs primal optimization.
        if self.initializing {
            tableau.primal()?;
            self.initializing = false;
        } else {
            let first = tableau.rows.len();
            if matrix.rows < first || matrix.columns != native + matrix.rows || b.len()!=matrix.rows {
                return Err(invalid("incompatible master dimensions"));
            }
            let mut cursor = matrix.coefficients.partition_point(|e| e.row < first);
            for (i,bound) in b.iter().enumerate().skip(first) {
                let start = cursor;
                while matrix.coefficients.get(cursor).is_some_and(|e| e.row==i && e.column<native) {cursor+=1;}
                tableau.append(&matrix.coefficients[start..cursor],bound)?;
                cursor+=1;
            }
            tableau.dual()?;
        }
        tableau.solution(matrix, b, c)
    }
}

/// A sparse dictionary x_B = rhs − rows x_N. The inverse index is updated
/// on every pivot, including when elimination cancels a coefficient exactly.
#[derive(Clone)]
struct Tableau {
    rows: Vec<BTreeMap<usize, Q>>,
    inverse: Vec<BTreeSet<usize>>,
    rhs: Vec<Q>,
    basic: Vec<usize>,
    reduced: BTreeMap<usize, Q>,
    negative: BTreeSet<usize>,
    pivots: usize,
}

impl Tableau {
    fn new(
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native_columns: usize,
    ) -> Result<Self, ProposerError> {
        if matrix.rows != b.len()
            || matrix.columns != c.len()
            || matrix.columns
                != native_columns
                    .checked_add(matrix.rows)
                    .ok_or_else(|| invalid("slack dimensions overflow"))?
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
        let rhs = b.to_vec();
        let basic: Vec<usize> = (native_columns..matrix.columns).collect();
        let reduced: BTreeMap<usize, Q> = c
            .iter()
            .enumerate()
            .filter(|(_, v)| !v.is_zero())
            .map(|(i, v)| (i, v.clone()))
            .collect();
        let negative: BTreeSet<usize> = reduced
            .iter()
            .filter(|(_, v)| v.is_negative())
            .map(|(&j, _)| j)
            .collect();

        Ok(Self {
            rows,
            inverse,
            rhs,
            basic,
            reduced,
            negative,
            pivots: 0,
        })
    }

    fn primal(&mut self) -> Result<(), ProposerError> {
        while let Some(entering) = self.negative.iter().next().copied() {
            crate::factored::check_deadline()?;
            let mut leaving: Option<(usize, Q)> = None;
            for &i in &self.inverse[entering] {
                let coefficient = &self.rows[i][&entering];
                if !coefficient.is_positive() {
                    continue;
                }
                let ratio = q_div(&self.rhs[i], coefficient)?;
                if leaving.as_ref().is_none_or(|(row, current)| {
                    q_lt(&ratio, current) || (ratio == *current && self.basic[i] < self.basic[*row])
                }) {
                    leaving = Some((i, ratio));
                }
            }
            let Some((pivot_row, next_rhs)) = leaving else {
                return Err(invalid(
                    "native sparse relaxation has an improving unbounded ray",
                ));
            };
            self.pivot(pivot_row, entering, next_rhs)?;
        }
        Ok(())
    }

    fn pivot(
        &mut self,
        pivot_row: usize,
        entering: usize,
        next_rhs: Q,
    ) -> Result<(), ProposerError> {
        self.pivots = self
            .pivots
            .checked_add(1)
            .ok_or_else(|| invalid("pivot counter exceeded addressable memory"))?;
        let Self {
            rows,
            inverse,
            basic,
            rhs,
            negative,
            reduced,
            ..
        } = self;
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
            replace_coefficient(rows, inverse, i, entering, Q::zero());
            rhs[i] = rhs[i].sub(&multiplier.mul(&next_rhs));
            for (&column, value) in &pivot {
                // A sparse coordinate absent from the map denotes the additive zero.
                let current = match rows[i].get(&column) {
                    Some(value) => value.clone(),
                    None => Q::zero(),
                };
                replace_coefficient(
                    rows,
                    inverse,
                    i,
                    column,
                    current.sub(&multiplier.mul(value)),
                );
            }
        }
        inverse[entering].clear();
        // A dual pivot may enter a zero reduced-cost column.
        let Some(multiplier) = reduced.remove(&entering) else {
            return Ok(());
        };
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
        Ok(())
    }

    /// Append one zero-cost slack in the current basis. Its dual multiplier
    /// starts at zero; only primal feasibility can be lost. Eliminate the old
    /// basics with their *current* rows, not the original constraint matrix.
    fn append(&mut self, entries: &[SparseCoefficient], bound: &Q) -> Result<(), ProposerError> {
        let slack = self.inverse.len();
        let index = self.rows.len();
        let mut row = BTreeMap::new();
        for e in entries {
            if e.row != index
                || e.column >= slack
                || e.value.is_zero()
                || row.insert(e.column, e.value.clone()).is_some()
            {
                return Err(invalid("invalid incoming sparse master row"));
            }
        }
        let mut rhs = bound.clone();
        for (i, col) in self.basic.iter().enumerate() {
            let Some(k) = row.remove(col) else {
                continue;
            };
            rhs = rhs.sub(&k.mul(&self.rhs[i]));
            for (&j, v) in &self.rows[i] {
                // Absence from a sparse row denotes the additive identity.
                let old = match row.remove(&j) {
                    Some(x) => x,
                    None => Q::zero(),
                };
                let next = old.sub(&k.mul(v));
                if !next.is_zero() {
                    row.insert(j, next);
                }
            }
        }
        for j in row.keys() {
            self.inverse[*j].insert(index);
        }
        self.inverse.push(BTreeSet::new());
        self.basic.push(slack);
        self.rows.push(row);
        self.rhs.push(rhs);
        Ok(())
    }

    /// Bland's rule on the dual dictionary: smallest negative basic ID,
    /// then the minimum reduced-cost ratio with smallest column on ties.
    fn dual(&mut self) -> Result<(), ProposerError> {
        loop {
            crate::factored::check_deadline()?;
            if !self.negative.is_empty() {
                return Err(invalid("dual simplex lost dual feasibility"));
            }
            let Some(i) = (0..self.basic.len())
                .filter(|&r| self.rhs[r].is_negative())
                .min_by_key(|&r| self.basic[r])
            else {
                return Ok(());
            };
            let mut best: Option<(usize, Q)> = None;
            for (&j, a) in &self.rows[i] {
                if !a.is_negative() {
                    continue;
                }
                // Missing dictionary coordinates are algebraic zeros. A zero
                // ratio is minimal and columns are visited in ascending order.
                let Some(c) = self.reduced.get(&j) else {
                    best = Some((j, Q::zero()));
                    break;
                };
                let ratio = q_div(c, &a.neg())?;
                if best.as_ref().is_none_or(|(_, b)| q_lt(&ratio, b)) {
                    best = Some((j, ratio));
                }
            }
            let (j, _) =
                best.ok_or_else(|| invalid("appended cut makes sparse master infeasible"))?;
            let rhs = q_div(&self.rhs[i], &self.rows[i][&j])?;
            self.pivot(i, j, rhs)?;
        }
    }

    fn witness(&self, matrix: &SparseMatrix) -> (Vec<Q>, Vec<Q>) {
        let native_columns = matrix.columns - matrix.rows;
        let Self {
            basic,
            rhs,
            reduced,
            ..
        } = self;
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
        (primal, dual)
    }

    fn solution(
        &self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
    ) -> Result<SparseSolution, ProposerError> {
        let (primal, dual) = self.witness(matrix);
        let pivots = self.pivots;
        let checked = verdict_to_result(check_sparse_lp(matrix, b, c, &primal, &dual))?;
        if !checked.gap.is_zero() {
            return Err(ProposerError::VerificationFailed(
                "sparse simplex returned a nonzero primal-dual gap".to_owned(),
            ));
        }
        let objective = checked.primal_objective;
        Ok(SparseSolution {
            primal,
            dual,
            objective,
            pivots,
        })
    }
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

/// Certify a candidate against the complete joint credal family and sparse action relaxation.
/// `reference` contains strictly positive wealth on every outcome, including zero-probability
/// hard-solvency rows. The credal LP supplies a lower dual and an adverse joint law; the
/// sparse tangent LP supplies an upper over every portfolio column. A gap is reported exactly,
/// never replaced by an optimizer's convergence label. The caller binds the native domain and
/// preserves any persistent hypothesis identity required by a continuing policy.
pub fn certify_joint_portfolio(
    problem: &SparseGrowthProblem,
    candidate: &[Q],
    reference: &[Q],
    native_columns: usize,
    terms: u64,
) -> Result<CertifiedPortfolio, ProposerError> {
    joint_certificate_with_lift(problem, candidate, reference, native_columns, terms, None)
}

fn joint_certificate_with_lift(
    problem: &SparseGrowthProblem,
    candidate: &[Q],
    reference: &[Q],
    native_columns: usize,
    terms: u64,
    supplied_lift: Option<&[Q]>,
) -> Result<CertifiedPortfolio, ProposerError> {
    let profile = JointProfile::new();
    verdict_to_result(check_sparse_primal(
        &problem.portfolio_a,
        &problem.portfolio_b,
        candidate,
    ))?;
    let columns = candidate.len();
    let (base, exposure) = required(after_cost_affine(problem, columns))?;
    let contribution = required(matrix_vector(&exposure, candidate))?;
    if reference.len() != base.len() || problem.credal.projection.len() != base.len() {
        return Err(invalid(
            "joint reference and credal outcome domains disagree",
        ));
    }
    let mut lower_values = Vec::with_capacity(base.len());
    let mut reference_upper = Vec::with_capacity(base.len());
    for world in 0..base.len() {
        let wealth = base[world].add(&contribution[world]);
        let actual_log = required(exact::logarithm::log_interval(&wealth, terms))?;
        let reference_log_upper = if wealth == reference[world] {
            actual_log.upper.clone()
        } else {
            required(exact::logarithm::log_interval(&reference[world], terms))?.upper
        };
        lower_values.push(actual_log.lower.add(&problem.continuation[world]));
        reference_upper.push(reference_log_upper);
    }
    profile.mark("certificate_logs");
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
    let (worst_lift, probability_dual, lower) = credal_optimum(&StandardFormLp::build(
        problem.credal.a.clone(),
        problem.credal.b.clone(),
        probability_cost,
    )?)?;
    profile.mark("certificate_credal_lp");
    let adverse_lift = match supplied_lift {
        Some(lift) => lift.to_vec(),
        None => worst_lift,
    };
    let law = required(matrix_vector(&problem.credal.projection, &adverse_lift))?;
    let mut scaled_law = Vec::with_capacity(base.len());
    let mut constant = Q::zero();
    for world in 0..base.len() {
        scaled_law.push(q_div(&law[world], &reference[world])?);
        let correction = q_div(&base[world].sub(&reference[world]), &reference[world])?;
        constant = constant.add(
            &law[world].mul(
                &reference_upper[world]
                    .add(&correction)
                    .add(&problem.continuation[world]),
            ),
        );
    }
    let coefficients = required(transpose_vector(&exposure, &scaled_law, columns))?;
    let tangent = solve_with_slack_basis(
        &problem.portfolio_a,
        &problem.portfolio_b,
        &coefficients.iter().map(Q::neg).collect::<Vec<_>>(),
        native_columns,
    )?;
    profile.mark("certificate_tangent_lp");
    let upper = constant.sub(&tangent.objective);
    let witness = GrowthCertificate {
        candidate: candidate.to_vec(),
        reference: reference.to_vec(),
        probability_dual,
        adverse_lifts: vec![adverse_lift],
        mixture: vec![Q::one()],
        portfolio_dual: tangent.dual,
        log_terms: terms,
        maximum_gap: upper.sub(&lower),
    };
    let checked = verdict_to_result(check_sparse_growth(problem, &witness))?;
    profile.mark("certificate_exact_check");
    Ok(CertifiedPortfolio { witness, checked })
}

fn weighted_lift(lifts: &[Vec<Q>], weights: &[Q]) -> Result<Vec<Q>, ProposerError> {
    let columns = lifts.first().ok_or(ProposerError::EmptyWorldSet)?.len();
    if columns == 0
        || lifts.len() != weights.len()
        || lifts.iter().any(|lift| lift.len() != columns)
        || weights.iter().any(Q::is_negative)
        || weights.iter().fold(Q::zero(), |sum, q| sum.add(q)) != Q::one()
    {
        return Err(invalid("joint adverse mixture is not a probability law"));
    }
    required(transpose_vector(lifts, weights, columns))
}

/// Recheck executable, post-grid quantities while retaining the proposal's adverse-law
/// mixture and tangent reference. Every primal, dual and log bound is rebuilt and checked.
pub fn recertify_joint_portfolio(
    problem: &SparseGrowthProblem,
    candidate: &[Q],
    reference: &CertifiedPortfolio,
    native_columns: usize,
    terms: u64,
) -> Result<CertifiedPortfolio, ProposerError> {
    let lift = weighted_lift(&reference.witness.adverse_lifts, &reference.witness.mixture)?;
    joint_certificate_with_lift(
        problem,
        candidate,
        &reference.witness.reference,
        native_columns,
        terms,
        Some(&lift),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum JointSearchStatus {
    GapSatisfied,
    RepeatedUpperCut,
}

#[derive(Clone, PartialEq, Eq)]
pub struct JointPortfolioProposal {
    pub primal: Vec<Q>,
    /// Positive coordinates for the dual tangent. A mixture's harmonic reference need
    /// not be the wealth of a feasible portfolio; the candidate is checked separately.
    pub reference_wealth: Vec<Q>,
    pub certificate: CertifiedPortfolio,
    pub iterations: usize,
    pub pivots: usize,
    pub status: JointSearchStatus,
}

#[derive(Clone, PartialEq, Eq)]
struct JointUpperCut {
    constant: Q,
    coefficients: Vec<Q>,
    lift: Vec<Q>,
    scaled_law: Vec<Q>,
}

struct JointMaster {
    solution: SparseSolution,
    candidate: Vec<Q>,
    lift: Vec<Q>,
    reference: Vec<Q>,
    weighted_upper: Q,
}

fn upper_cut(
    problem: &SparseGrowthProblem,
    certificate: &CertifiedPortfolio,
) -> Result<JointUpperCut, ProposerError> {
    let (base, exposure) = required(after_cost_affine(problem, problem.portfolio_a.columns))?;
    let reference = &certificate.witness.reference;
    let law = &certificate.checked.adverse_law;
    let mut scaled_law = Vec::with_capacity(base.len());
    let mut constant = Q::zero();
    for world in 0..base.len() {
        scaled_law.push(q_div(&law[world], &reference[world])?);
        let logarithm = required(exact::logarithm::log_interval(
            &reference[world],
            certificate.witness.log_terms,
        ))?;
        let correction = q_div(&base[world].sub(&reference[world]), &reference[world])?;
        constant = constant.add(
            &law[world].mul(
                &logarithm
                    .upper
                    .add(&correction)
                    .add(&problem.continuation[world]),
            ),
        );
    }
    Ok(JointUpperCut {
        constant,
        coefficients: required(transpose_vector(
            &exposure,
            &scaled_law,
            problem.portfolio_a.columns,
        ))?,
        lift: weighted_lift(
            &certificate.witness.adverse_lifts,
            &certificate.witness.mixture,
        )?,
        scaled_law,
    })
}

/// Raise only a search tangent's intercept. The exact displacement is the same at every
/// portfolio point and is checked to lie in [0, quantum), so this remains an upper tangent.
/// The final certificate does not use this rounded intercept: it recomputes original log
/// intervals, an adverse joint law, and the full sparse tangent dual independently.
fn round_search_cut(
    cut: &mut JointUpperCut,
    quantum: &PosQ,
    profile: &JointProfile,
) -> Result<(), ProposerError> {
    let rounded = exact::amount::Rounding::Up.apply(quantum, &cut.constant);
    let displacement = rounded.sub(&cut.constant);
    if displacement.is_negative() || !q_lt(&displacement, &quantum.to_q()) {
        return Err(invalid(
            "search tangent intercept was not rounded outward within its quantum",
        ));
    }
    profile.rounding(&cut.constant, &rounded);
    cut.constant = rounded;
    Ok(())
}

/// Lives only inside one proposal: rows, objective, scales and law are
/// immutable borrows. The only possible edit is appending a new tangent and
/// its slack. A new evidence cut or revision always constructs a fresh master.
struct CutMaster<'a> {
    problem: &'a SparseGrowthProblem,
    native: usize,
    baseline: Q,
    cuts: Vec<JointUpperCut>,
    matrix: SparseMatrix,
    bounds: Vec<Q>,
    objective: Vec<Q>,
    tableau: Tableau,
}

impl<'a> CutMaster<'a> {
    fn new(
        problem: &'a SparseGrowthProblem,
        native_columns: usize,
        lower: &Q,
        quantum: &PosQ,
    ) -> Result<Self, ProposerError> {
        let master_native = native_columns
            .checked_add(1)
            .ok_or_else(|| invalid("master size"))?;
        let rows = problem.portfolio_a.rows;
        let columns = master_native
            .checked_add(rows)
            .ok_or_else(|| invalid("master size"))?;
        if problem.portfolio_a.columns != columns - 1 {
            return Err(invalid("master native dimensions"));
        }
        let mut coefficients = Vec::new();
        for coefficient in &problem.portfolio_a.coefficients {
            coefficients.push(SparseCoefficient {
                row: coefficient.row,
                column: if coefficient.column < native_columns {
                    coefficient.column
                } else {
                    coefficient
                        .column
                        .checked_add(1)
                        .ok_or_else(|| invalid("master size"))?
                },
                value: coefficient.value.clone(),
            });
        }

        let matrix = SparseMatrix {
            rows,
            columns,
            coefficients,
        };
        let bounds = problem.portfolio_b.clone();
        let mut objective = vec![Q::zero(); columns];
        objective[native_columns] = Q::one().neg();
        let tableau = Tableau::new(&matrix, &bounds, &objective, master_native)?;
        Ok(Self {
            problem,
            native: native_columns,
            baseline: exact::amount::Rounding::Down.apply(quantum, lower),
            cuts: Vec::new(),
            matrix,
            bounds,
            objective,
            tableau,
        })
    }

    /// Shift once, below the first certified lower bound. The incumbent
    /// remains feasible under every upper tangent. Later *raw* right-hand
    /// sides can be negative: dual simplex restores feasibility in basis
    /// coordinates, without altering the objective, law or original rows.
    fn append(&mut self, cut: JointUpperCut) -> Result<(), ProposerError> {
        let native_columns = self.native;
        if cut.coefficients.len() != self.problem.portfolio_a.columns
            || cut.coefficients[native_columns..]
                .iter()
                .any(|q| !q.is_zero())
        {
            return Err(invalid(
                "joint tangent assigns a value to a constraint slack",
            ));
        }
        if self.cuts.is_empty() && q_lt(&cut.constant, &self.baseline) {
            self.baseline = cut.constant.clone();
        }
        let bound = cut.constant.sub(&self.baseline);
        let row = self.matrix.rows;
        let slack = self.matrix.columns;
        self.matrix.columns = slack.checked_add(1).ok_or_else(|| invalid("master size"))?;
        self.matrix.rows += 1;
        let coefficients = &mut self.matrix.coefficients;
        let start = coefficients.len();
        for (column, value) in cut.coefficients[..native_columns].iter().enumerate() {
            if !value.is_zero() {
                coefficients.push(SparseCoefficient {
                    row,
                    column,
                    value: value.neg(),
                });
            }
        }
        coefficients.push(SparseCoefficient {
            row,
            column: native_columns,
            value: Q::one(),
        });

        self.tableau.append(&coefficients[start..], &bound)?;
        coefficients.push(SparseCoefficient {
            row,
            column: slack,
            value: Q::one(),
        });
        self.bounds.push(bound);
        self.objective.push(Q::zero());
        if self.cuts.is_empty() {
            self.tableau.primal()?;
        } else {
            self.tableau.dual()?;
        }
        self.cuts.push(cut);
        Ok(())
    }

    fn solve(&mut self) -> Result<JointMaster, ProposerError> {
        let problem = self.problem;
        let original_rows = problem.portfolio_a.rows;
        let native_columns = self.native;
        let master_native = self.native + 1;
        let cuts = &self.cuts;
        let baseline = &self.baseline;
        let master = self
            .tableau
            .solution(&self.matrix, &self.bounds, &self.objective)?;
        self.tableau.pivots = 0;
        let mut candidate = master.primal[..native_columns].to_vec();
        candidate.extend_from_slice(&master.primal[master_native..master_native + original_rows]);
        let raw_weights: Vec<Q> = master.dual[original_rows..].iter().map(Q::neg).collect();
        let mass = raw_weights.iter().fold(Q::zero(), |sum, q| sum.add(q));
        if !mass.is_positive() {
            return Err(invalid("joint master has no adverse-law mixture"));
        }
        let weights = raw_weights
            .iter()
            .map(|weight| q_div(weight, &mass))
            .collect::<Result<Vec<_>, _>>()?;
        let lift = weighted_lift(
            &cuts.iter().map(|cut| cut.lift.clone()).collect::<Vec<_>>(),
            &weights,
        )?;
        let law = required(matrix_vector(&problem.credal.projection, &lift))?;
        let scaled_law = required(transpose_vector(
            &cuts
                .iter()
                .map(|cut| cut.scaled_law.clone())
                .collect::<Vec<_>>(),
            &weights,
            law.len(),
        ))?;
        let reference = law
            .iter()
            .zip(&scaled_law)
            .map(|(probability, slope)| {
                if probability.is_zero() && slope.is_zero() {
                    // A zero-mass outcome contributes no tangent term. One is a positive dual
                    // reference, not a cash state; the candidate still has to survive this row.
                    Ok(Q::one())
                } else if probability.is_positive() && slope.is_positive() {
                    q_div(probability, slope)
                } else {
                    Err(invalid(
                        "joint tangent mixture has inconsistent probability and slope",
                    ))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        // Normalize the source-row master dual by the cut mass. Its bound for the weighted
        // affine cuts is baseline - objective / mass, including the case where the shifted
        // improvement coordinate is zero and the cut mass is greater than one.
        let weighted_upper = baseline.sub(&q_div(&master.objective, &mass)?);
        Ok(JointMaster {
            solution: master,
            candidate,
            lift,
            reference,
            weighted_upper,
        })
    }
}

fn portfolio_wealth(
    base: &[Q],
    exposure: &[Vec<Q>],
    candidate: &[Q],
) -> Result<Vec<Q>, ProposerError> {
    let contribution = required(matrix_vector(exposure, candidate))?;
    Ok(base
        .iter()
        .zip(contribution)
        .map(|(base, flow)| base.add(&flow))
        .collect())
}

/// Rational search points keep tangent intersections from recursively multiplying the
/// denominators used in logarithm powers. Round in bankroll-normalized coordinates so an
/// otherwise simple wealth fraction does not inherit the cash attestation's numerator twice.
/// A rounded point is only a target. If it crosses a source constraint, minimize its L1
/// distance over the original sparse feasible set; never relax the constraint or present
/// the rounded target as a feasible portfolio.
fn rational_search_point(
    problem: &SparseGrowthProblem,
    native_columns: usize,
    target: &[Q],
    grid: &PosMag,
) -> Result<(Vec<Q>, usize), ProposerError> {
    let bankroll = problem.bankroll.to_q();
    let native: Vec<Q> = target[..native_columns]
        .iter()
        .map(|q| Ok(q_floor_on_grid(&q_div(q, &bankroll)?, grid).mul(&bankroll)))
        .collect::<Result<_, ProposerError>>()?;
    let mut slacks = problem.portfolio_b.clone();
    for entry in &problem.portfolio_a.coefficients {
        if entry.column < native_columns {
            slacks[entry.row] = slacks[entry.row].sub(&entry.value.mul(&native[entry.column]));
        }
    }
    if slacks.iter().all(|slack| !slack.is_negative()) {
        let mut candidate = native;
        candidate.extend(slacks);
        verdict_to_result(check_sparse_primal(
            &problem.portfolio_a,
            &problem.portfolio_b,
            &candidate,
        ))?;
        return Ok((candidate, 0));
    }
    let projection_native = native_columns
        .checked_mul(2)
        .ok_or_else(|| invalid("projection size"))?;
    let original_rows = problem.portfolio_a.rows;
    let rows = original_rows
        .checked_add(native_columns)
        .ok_or_else(|| invalid("projection size"))?;
    let columns = projection_native
        .checked_add(rows)
        .ok_or_else(|| invalid("projection size"))?;
    let mut coefficients = Vec::new();
    for entry in &problem.portfolio_a.coefficients {
        coefficients.push(SparseCoefficient {
            row: entry.row,
            column: if entry.column < native_columns {
                entry.column
            } else {
                entry
                    .column
                    .checked_add(native_columns)
                    .ok_or_else(|| invalid("projection size"))?
            },
            value: entry.value.clone(),
        });
    }
    let mut b = problem.portfolio_b.clone();
    for (column, target) in native.into_iter().enumerate() {
        let row = original_rows + column;
        // x - excess + shortfall = target. The L1 objective is, up to constant target,
        // -x + 2*excess, so all identity-slack objective coefficients remain zero.
        coefficients.push(SparseCoefficient {
            row,
            column,
            value: Q::one(),
        });
        coefficients.push(SparseCoefficient {
            row,
            column: native_columns + column,
            value: Q::one().neg(),
        });
        coefficients.push(SparseCoefficient {
            row,
            column: projection_native + row,
            value: Q::one(),
        });
        b.push(target);
    }
    let mut objective = vec![Q::one().neg(); native_columns];
    objective.extend(vec![Q::from_u64(2); native_columns]);
    objective.resize(columns, Q::zero());
    let projected = solve_with_slack_basis(
        &SparseMatrix {
            rows,
            columns,
            coefficients,
        },
        &b,
        &objective,
        projection_native,
    )?;
    let mut candidate = projected.primal[..native_columns].to_vec();
    candidate
        .extend_from_slice(&projected.primal[projection_native..projection_native + original_rows]);
    verdict_to_result(check_sparse_primal(
        &problem.portfolio_a,
        &problem.portfolio_b,
        &candidate,
    ))?;
    Ok((candidate, projected.pivots))
}

fn accurate_log_terms(wealth: &[Q], minimum: u64, maximum_gap: &Q) -> Result<u64, ProposerError> {
    let error = q_div(maximum_gap, &Q::from_u64(4))?;
    let mut terms = minimum;
    loop {
        crate::factored::check_deadline()?;
        let mut sufficient = true;
        for value in wealth {
            let interval = required(exact::logarithm::log_interval(value, terms))?;
            if q_lt(&error, &interval.upper.sub(&interval.lower)) {
                sufficient = false;
                break;
            }
        }
        if sufficient {
            return Ok(terms);
        }
        terms = terms
            .checked_add(1)
            .ok_or_else(|| invalid("log refinement exceeds addressable precision"))?;
    }
}

/// Concave joint-growth search over the entire supplied relaxation. Every iteration adds an
/// adverse joint-law tangent and solves the sparse upper-cut master. Its dual weights provide
/// a mixed adverse law at ties. There is no scope or iteration cap: stopping is either the
/// caller's checked economic gap or a repeated cut, explicitly reported with its actual bracket.
pub fn propose_joint_portfolio(
    problem: &SparseGrowthProblem,
    native_columns: usize,
    initial: &[Q],
    terms: u64,
    maximum_gap: &Q,
) -> Result<JointPortfolioProposal, ProposerError> {
    let profile = JointProfile::new();
    if terms == 0 || !maximum_gap.is_positive() {
        return Err(invalid(
            "joint search requires positive log precision and economic gap",
        ));
    }
    let (base, exposure) = required(after_cost_affine(problem, initial.len()))?;
    let mut current = initial.to_vec();
    let mut reference = portfolio_wealth(&base, &exposure, &current)?;
    let mut terms = accurate_log_terms(&reference, terms, maximum_gap)?;
    let mut best = certify_joint_portfolio(problem, &current, &reference, native_columns, terms)?;
    let mut evaluated = Vec::new();
    // A search target needs only enough rational precision to produce a new feasible point.
    // Start coarse and refine on an actual repeated point; final accuracy belongs to the
    // independently checked L/U bracket, never to this proposal grid.
    let mut grid = PosMag::one();
    let intercept_quantum = q_pos_from_q(&q_div(maximum_gap, &Q::from_u64(4))?)?;
    let two = PosMag::from_u64(2).expect("two is positive");
    let mut search = CutMaster::new(
        problem,
        native_columns,
        &best.checked.lower,
        &intercept_quantum,
    )?;
    let mut iterations = 0usize;
    let mut pivots = 0usize;
    let status = 'search: loop {
        crate::factored::check_deadline()?;
        if !q_lt(maximum_gap, &best.checked.gap) {
            break JointSearchStatus::GapSatisfied;
        }
        iterations = iterations
            .checked_add(1)
            .ok_or_else(|| invalid("joint iteration count"))?;
        profile.iteration(iterations, search.cuts.len(), terms, &reference);
        terms = accurate_log_terms(&reference, terms, maximum_gap)?;
        let oracle = certify_joint_portfolio(problem, &current, &reference, native_columns, terms)?;
        if q_lt(&best.checked.lower, &oracle.checked.lower) {
            let retained_upper =
                recertify_joint_portfolio(problem, &current, &best, native_columns, terms)?;
            best = if q_lt(&retained_upper.checked.upper, &oracle.checked.upper) {
                retained_upper
            } else {
                oracle.clone()
            };
        }
        let mut cut = upper_cut(problem, &oracle)?;
        round_search_cut(&mut cut, &intercept_quantum, &profile)?;
        let repeated = search.cuts.contains(&cut);
        let timing = JointProfile::new();
        if !repeated {
            search.append(cut)?;
        }
        timing.mark("master_reoptimize");
        // Native portfolios can have the same wealth and tangent while differing in fee,
        // reserve, support or slack coordinates. Remember every evaluated feasible point;
        // otherwise a repeated cut can leave the proposal grid replaying an unrecorded point.
        if !evaluated.contains(&current) {
            evaluated.push(current.clone());
        }
        let master = search.solve()?;
        timing.mark("master_checked");
        profile.mark("upper_cut_master");
        pivots = pivots
            .checked_add(master.solution.pivots)
            .ok_or_else(|| invalid("joint pivot count"))?;
        // Retain the master mixture's slopes as well as its law. For outcome i the
        // harmonic reference p_bar[i] / sum_j alpha[j] p_j[i]/r_j[i] reproduces exactly
        // the weighted affine gradient. The true logarithmic intercept can only decrease
        // under this compression. Finite upper intervals add at most their actual width,
        // so refine that width and check the resulting full-domain upper explicitly.
        terms = accurate_log_terms(&master.reference, terms, maximum_gap)?;
        let mixture = joint_certificate_with_lift(
            problem,
            &best.witness.candidate,
            &master.reference,
            native_columns,
            terms,
            Some(&master.lift),
        )?;
        if q_lt(
            &master.weighted_upper.add(&intercept_quantum.to_q()),
            &mixture.checked.upper,
        ) {
            return Err(invalid(
                "harmonic tangent exceeded its weighted-cut upper and checked log allowance",
            ));
        }
        if q_lt(&mixture.checked.upper, &best.checked.upper) {
            best = mixture;
        }
        profile.gap("checked_gap", &best.checked.gap, maximum_gap)?;
        profile.gap(
            "master_gap",
            &master.weighted_upper.sub(&best.checked.lower),
            maximum_gap,
        )?;
        if !q_lt(maximum_gap, &best.checked.gap) {
            break JointSearchStatus::GapSatisfied;
        }
        let master_candidate = &master.candidate;
        if repeated && evaluated.contains(master_candidate) {
            break JointSearchStatus::RepeatedUpperCut;
        }
        // The master is an outer relaxation and may touch a zero-probability ruin boundary.
        // Exact midpoint backtracking evaluates a well-conditioned interior reference: no
        // outcome's wealth falls below half the checked incumbent's wealth in a single step.
        // This is only a search step, not an additional portfolio constraint. The incumbent
        // can approach a boundary over successive steps, and every upper still covers the
        // complete original domain. A merely positive grid residue is not a useful reference.
        let interior_floor = best
            .checked
            .candidate_wealth
            .iter()
            .map(|wealth| q_div(wealth, &Q::from_u64(2)))
            .collect::<Result<Vec<_>, _>>()?;
        loop {
            crate::factored::check_deadline()?;
            let (mut next, projection_pivots) =
                rational_search_point(problem, native_columns, master_candidate, &grid)?;
            let exact_target = next == *master_candidate;
            profile.mark("rational_feasible_projection");
            pivots = pivots
                .checked_add(projection_pivots)
                .ok_or_else(|| invalid("joint pivot count"))?;
            reference = portfolio_wealth(&base, &exposure, &next)?;
            while reference
                .iter()
                .zip(&interior_floor)
                .any(|(wealth, floor)| q_lt(wealth, floor))
            {
                next = next
                    .iter()
                    .zip(&best.witness.candidate)
                    .map(|(trial, anchor)| q_div(&trial.add(anchor), &Q::from_u64(2)))
                    .collect::<Result<Vec<_>, _>>()?;
                reference = portfolio_wealth(&base, &exposure, &next)?;
            }
            if repeated && exact_target && evaluated.contains(&next) {
                break 'search JointSearchStatus::RepeatedUpperCut;
            }
            if !evaluated.contains(&next) || evaluated.contains(master_candidate) || exact_target {
                current = next;
                break;
            }
            grid = grid.mul(&two);
        }
    };
    Ok(JointPortfolioProposal {
        primal: best.witness.candidate.clone(),
        reference_wealth: best.witness.reference.clone(),
        certificate: best,
        iterations,
        pivots,
        status,
    })
}

#[cfg(test)]
mod joint_tests {
    use exact::growth_certificate::{GrowthProblem, ProjectedCredalDomain};
    use exact::num::PosQ;

    use super::*;

    fn ratio(numerator: u64, denominator: u64) -> Q {
        Q::from_u64_ratio(
            exact::num::Sign::Pos,
            numerator,
            PosMag::from_u64(denominator).expect("positive denominator"),
        )
    }

    #[test]
    fn exact_repair_resumes_primal_and_dual_at_the_same_vertices() {
        let run = |interrupt| {
            let mut master = GrowingMaster::default();
            let mut solutions = Vec::new();
            for count in 1..=2 {
                let a = SparseMatrix {
                    rows: count, columns: 1 + count,
                    coefficients: (0..count).flat_map(|row| [0, row + 1].map(|column| {
                        SparseCoefficient { row, column, value: Q::one() }
                    })).collect(),
                };
                let b = &[Q::from_u64(2), Q::one()][..count];
                let mut c = vec![Q::zero(); a.columns];
                // A real improving price below the binary64 pivot tolerance
                // forces exact repair from a feasible slack dictionary.
                c[0] = ratio(1, 1 << 54).neg();
                if interrupt {
                    if count == 1 {
                        master.repair = Some(Tableau::new(&a, b, &c, 1).unwrap());
                        master.initializing = true;
                    }
                    let paused = crate::factored::with_deadline(Some(std::time::Instant::now()), || {
                        master.solve(&a, b, &c, 1)
                    });
                    assert!(matches!(paused, Err(ProposerError::BudgetExceeded)));
                    assert_eq!(master.initializing, count == 1);
                }
                let answer = master.solve(&a, b, &c, 1).unwrap();
                assert!(answer.primal[0] == b[count - 1]);
                assert!(master.repair.is_some() && !master.initializing);
                solutions.push(answer);
            }
            solutions
        };
        assert!(run(true) == run(false));
    }

    // Algebra control shared with the existing dense portfolio tests: the two joint
    // outcomes pay (2,-1) and (-1,2). Capacity one has the known maximin solution (1/2,1/2).
    fn correlated_control() -> SparseGrowthProblem {
        SparseGrowthProblem {
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: 3,
                coefficients: (0..3)
                    .map(|column| SparseCoefficient {
                        row: 0,
                        column,
                        value: Q::one(),
                    })
                    .collect(),
            },
            portfolio_b: vec![Q::one()],
            credal: ProjectedCredalDomain {
                a: vec![vec![Q::one(); 2]],
                b: vec![Q::one()],
                projection: vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]],
            },
            bankroll: PosQ::one(),
            base_cash: vec![Q::one(); 2],
            fixed_cost: vec![Q::zero(); 2],
            cash_flow: vec![
                vec![Q::from_u64(2), Q::one().neg(), Q::zero()],
                vec![Q::one().neg(), Q::from_u64(2), Q::zero()],
            ],
            unit_cost: vec![vec![Q::zero(); 3]; 2],
            continuation: vec![Q::zero(); 2],
        }
    }

    #[test]
    fn joint_sparse_certificate_matches_independent_dense_route() {
        let problem = correlated_control();
        let candidate = vec![ratio(1, 2), ratio(1, 2), Q::zero()];
        let reference = vec![ratio(3, 2); 2];
        let sparse = certify_joint_portfolio(&problem, &candidate, &reference, 2, 8).unwrap();
        let dense = crate::portfolio::certify_portfolio(
            &GrowthProblem {
                portfolio_a: vec![vec![Q::one(); 3]],
                portfolio_b: problem.portfolio_b.clone(),
                credal: problem.credal.clone(),
                bankroll: problem.bankroll.clone(),
                base_cash: problem.base_cash.clone(),
                fixed_cost: problem.fixed_cost.clone(),
                cash_flow: problem.cash_flow.clone(),
                unit_cost: problem.unit_cost.clone(),
                continuation: problem.continuation.clone(),
            },
            &candidate,
            &reference,
            None,
            8,
        )
        .unwrap();
        assert!(sparse.checked == dense.checked);
        let forged = vec![Q::one(), Q::one(), Q::zero()];
        assert!(certify_joint_portfolio(&problem, &forged, &reference, 2, 8).is_err());
    }

    #[test]
    fn joint_search_mixes_tied_laws_and_keeps_post_grid_gap() {
        let problem = correlated_control();
        let tolerance = ratio(1, 1_000);
        let proposal = propose_joint_portfolio(
            &problem,
            2,
            &[Q::zero(), Q::zero(), Q::one()],
            8,
            &tolerance,
        )
        .unwrap();
        assert!(matches!(proposal.status, JointSearchStatus::GapSatisfied));
        assert!(proposal.certificate.checked.lower.is_positive());
        assert!(!q_lt(&tolerance, &proposal.certificate.checked.gap));
        assert!(proposal.primal[0].is_positive() && proposal.primal[1].is_positive());
        assert!(proposal
            .certificate
            .checked
            .adverse_law
            .iter()
            .all(Q::is_positive));
        // The incumbent's quantities cannot be replaced by a rounded/costed executable plan
        // while retaining its old lower bound. Re-certification rebuilds that bound.
        let executable = vec![ratio(2, 5), ratio(2, 5), ratio(1, 5)];
        let post_grid = recertify_joint_portfolio(
            &problem,
            &executable,
            &proposal.certificate,
            2,
            proposal.certificate.witness.log_terms,
        )
        .unwrap();
        assert!(q_lt(
            &post_grid.checked.lower,
            &proposal.certificate.checked.lower
        ));
        assert!(post_grid.checked.gap.is_positive());
    }

    #[test]
    fn harmonic_reference_preserves_the_weighted_cut_upper() {
        let mut problem = correlated_control();
        problem.credal = ProjectedCredalDomain {
            a: vec![vec![Q::one()]],
            b: vec![Q::one()],
            projection: vec![vec![ratio(1, 2)], vec![ratio(1, 2)]],
        };
        let candidates = [
            vec![ratio(1, 4), ratio(3, 4), Q::zero()],
            vec![ratio(3, 4), ratio(1, 4), Q::zero()],
        ];
        let references = [
            vec![ratio(3, 4), ratio(9, 4)],
            vec![ratio(9, 4), ratio(3, 4)],
        ];
        let quantum = q_pos_from_q(&ratio(1, 4_000)).unwrap();
        let profile = JointProfile::new();
        let certificates = candidates
            .iter()
            .zip(&references)
            .map(|(candidate, reference)| {
                certify_joint_portfolio(&problem, candidate, reference, 2, 8).unwrap()
            })
            .collect::<Vec<_>>();
        let cuts = certificates
            .iter()
            .map(|certificate| {
                let mut cut = upper_cut(&problem, certificate).unwrap();
                round_search_cut(&mut cut, &quantum, &profile).unwrap();
                cut
            })
            .collect::<Vec<_>>();
        let mut search =
            CutMaster::new(&problem, 2, &certificates[0].checked.lower, &quantum).unwrap();
        for cut in &cuts {
            search.append(cut.clone()).unwrap();
        }
        let master = search.solve().unwrap();
        // Symmetric active cuts have equal master weights. Their mixed probability is
        // 1/2 and their mixed p/r is 4/9 on each outcome, giving reference wealth 9/8.
        assert!(master.reference == vec![ratio(9, 8); 2]);
        let independent_weighted_upper =
            q_div(&cuts[0].constant.add(&cuts[1].constant), &Q::from_u64(2))
                .unwrap()
                .add(&ratio(4, 9));
        assert!(master.weighted_upper == independent_weighted_upper);
        let compressed = joint_certificate_with_lift(
            &problem,
            &master.candidate,
            &master.reference,
            2,
            8,
            Some(&master.lift),
        )
        .unwrap();
        // Compare the actual finite-interval bounds, not just the true-log inequality.
        // Here compression strictly improves both the weighted master upper and each
        // separately maximized source tangent; the pure checker rederives the result.
        assert!(q_lt(&compressed.checked.upper, &master.weighted_upper));
        for certificate in &certificates {
            assert!(q_lt(&compressed.checked.upper, &certificate.checked.upper));
        }
        let independently_checked =
            verdict_to_result(check_sparse_growth(&problem, &compressed.witness)).unwrap();
        assert!(independently_checked == compressed.checked);
    }

    #[test]
    fn incremental_dual_matches_every_cold_dense_optimum() {
        // The later tangent need not be feasible at the old optimum, or
        // even have a nonnegative shifted intercept. Include exact ties,
        // zero reduced costs, repeated rows and constrained zero capacity.
        for capacity in 0..4 {
            for slope in 0..4 {
                let mut problem = correlated_control();
                problem.portfolio_b[0] = Q::from_u64(capacity);
                let mut search = CutMaster::new(&problem, 2, &Q::zero(), &PosQ::one()).unwrap();
                let slopes = [
                    (5, 0, 0),
                    (4, 0, -1),
                    (3, -1, 0),
                    (3, -1, 0),
                    (2, 1, -slope),
                    (1, -slope, 2),
                    (0, 1, 1),
                ];
                for (k, (c, x, y)) in slopes.into_iter().enumerate() {
                    let cut = JointUpperCut {
                        constant: Q::from_u64(c),
                        coefficients: vec![
                            crate::qmath::q_from_i64(x),
                            crate::qmath::q_from_i64(y),
                            Q::zero(),
                        ],
                        lift: vec![ratio(1, 2); 2],
                        scaled_law: vec![ratio(1, 2); 2],
                    };
                    search.append(cut).unwrap();
                    let answer = search.solve().unwrap();
                    let matrix = &search.matrix;
                    let mut dense = vec![vec![Q::zero(); matrix.columns]; matrix.rows];
                    for entry in &matrix.coefficients {
                        dense[entry.row][entry.column] = entry.value.clone();
                    }
                    let lp = StandardFormLp::build(
                        dense,
                        search.bounds.clone(),
                        search.objective.clone(),
                    )
                    .unwrap();
                    let LpSolution::Optimal { objective, .. } = solve_standard_form(&lp).unwrap()
                    else {
                        panic!("bounded")
                    };
                    assert!(
                        objective == answer.solution.objective,
                        "capacity={capacity},slope={slope},row={k}"
                    );
                    if k == 3 {
                        assert_eq!(answer.solution.pivots, 0);
                    }
                }
                // A changed row cannot pass by reusing the old certificate.
                search.bounds[0] = search.bounds[0].add(&Q::one());
                assert!(search.solve().is_err());
            }
        }
    }

    #[test]
    fn incremental_negative_rhs_and_infeasibility() {
        let problem = correlated_control();
        let mut search = CutMaster::new(&problem, 2, &Q::one(), &PosQ::one()).unwrap();
        for (c, m) in [(3, 0), (0, 2), (0, 0)] {
            let r = search.append(JointUpperCut {
                constant: Q::from_u64(c),
                coefficients: vec![Q::from_u64(m), Q::zero(), Q::zero()],
                lift: vec![Q::one(), Q::zero()],
                scaled_law: vec![Q::one(), Q::zero()],
            });
            if (c, m) == (0, 0) {
                assert!(r.is_err());
            } else {
                r.unwrap();
                assert!(search.solve().unwrap().weighted_upper == Q::from_u64(c + m));
            }
        }
    }

    #[test]
    fn zero_probability_row_still_prevents_ruin() {
        let problem = SparseGrowthProblem {
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: 2,
                coefficients: vec![
                    SparseCoefficient {
                        row: 0,
                        column: 0,
                        value: Q::one(),
                    },
                    SparseCoefficient {
                        row: 0,
                        column: 1,
                        value: Q::one(),
                    },
                ],
            },
            portfolio_b: vec![Q::from_u64(2)],
            credal: ProjectedCredalDomain {
                a: vec![vec![Q::one()]],
                b: vec![Q::one()],
                projection: vec![vec![Q::one()], vec![Q::zero()]],
            },
            bankroll: PosQ::one(),
            base_cash: vec![Q::one(); 2],
            fixed_cost: vec![Q::zero(); 2],
            cash_flow: vec![
                vec![ratio(1, 2), Q::zero()],
                vec![ratio(1, 2).neg(), Q::zero()],
            ],
            unit_cost: vec![vec![Q::zero(); 2]; 2],
            continuation: vec![Q::zero(); 2],
        };
        assert!(certify_joint_portfolio(
            &problem,
            &[Q::from_u64(2), Q::zero()],
            &[Q::one(), Q::one()],
            1,
            8,
        )
        .is_err());
        let proposal = propose_joint_portfolio(
            &problem,
            1,
            &[Q::zero(), Q::from_u64(2)],
            8,
            &ratio(1, 1_000),
        )
        .unwrap();
        assert!(matches!(proposal.status, JointSearchStatus::GapSatisfied));
        assert!(proposal.primal[0].is_positive());
        assert!(proposal
            .certificate
            .checked
            .candidate_wealth
            .iter()
            .all(Q::is_positive));
        assert!(proposal.certificate.checked.adverse_law[1].is_zero());
    }

    #[test]
    fn rational_projection_restores_a_coupled_source_constraint() {
        let mut problem = correlated_control();
        problem.portfolio_a = SparseMatrix {
            rows: 2,
            columns: 4,
            coefficients: vec![
                SparseCoefficient {
                    row: 0,
                    column: 0,
                    value: Q::one(),
                },
                SparseCoefficient {
                    row: 0,
                    column: 1,
                    value: Q::from_u64(2).neg(),
                },
                SparseCoefficient {
                    row: 0,
                    column: 2,
                    value: Q::one(),
                },
                SparseCoefficient {
                    row: 1,
                    column: 0,
                    value: Q::one(),
                },
                SparseCoefficient {
                    row: 1,
                    column: 3,
                    value: Q::one(),
                },
            ],
        };
        problem.portfolio_b = vec![Q::zero(), Q::one()];
        let (point, _) = rational_search_point(
            &problem,
            2,
            &[ratio(1, 2), ratio(1, 3), ratio(1, 6), ratio(1, 2)],
            &PosMag::from_u64(2).expect("positive search grid"),
        )
        .unwrap();
        assert!(point[0] == ratio(1, 2));
        assert!(point[1] == ratio(1, 4));
        assert!(verdict_to_result(check_sparse_primal(
            &problem.portfolio_a,
            &problem.portfolio_b,
            &point
        ))
        .is_ok());
    }

    #[test]
    fn growing_master_breaks_beale_degenerate_rhs_zero_cycle_in_f64_without_bigint_tableau() {
        // Beale's classic cycling LP (min -3/4 x0 + 20 x1 - 1/2 x2 + 6 x3 subject to
        // 1/4 x0 - 8 x1 - x2 + 9 x3 <= 0, 1/2 x0 - 12 x1 - 1/2 x2 + 3 x3 <= 0, x2 <= 1, x >= 0).
        // Under steepest-cost `PivotRule::Direction`, this degenerate rhs=0 LP cycles indefinitely;
        // switching in-place to `PivotRule::AntiCycle` (Bland) in f64 must resolve the exact face
        // (`x = [1, 0, 1, 0]`, objective `-5/4`) with zero bigint `Tableau` fallback!
        let matrix = SparseMatrix {
            rows: 3,
            columns: 7,
            coefficients: vec![
                // row 0: 1/4 x0 - 8 x1 - x2 + 9 x3 + s0 = 0
                SparseCoefficient { row: 0, column: 0, value: ratio(1, 4) },
                SparseCoefficient { row: 0, column: 1, value: Q::from_u64(8).neg() },
                SparseCoefficient { row: 0, column: 2, value: Q::one().neg() },
                SparseCoefficient { row: 0, column: 3, value: Q::from_u64(9) },
                SparseCoefficient { row: 0, column: 4, value: Q::one() },
                // row 1: 1/2 x0 - 12 x1 - 1/2 x2 + 3 x3 + s1 = 0
                SparseCoefficient { row: 1, column: 0, value: ratio(1, 2) },
                SparseCoefficient { row: 1, column: 1, value: Q::from_u64(12).neg() },
                SparseCoefficient { row: 1, column: 2, value: ratio(1, 2).neg() },
                SparseCoefficient { row: 1, column: 3, value: Q::from_u64(3) },
                SparseCoefficient { row: 1, column: 5, value: Q::one() },
                // row 2: x2 + s2 = 1
                SparseCoefficient { row: 2, column: 2, value: Q::one() },
                SparseCoefficient { row: 2, column: 6, value: Q::one() },
            ],
        };
        let b = vec![Q::zero(), Q::zero(), Q::one()];
        let c = vec![
            ratio(3, 4).neg(),
            Q::from_u64(20),
            ratio(1, 2).neg(),
            Q::from_u64(6),
            Q::zero(),
            Q::zero(),
            Q::zero(),
        ];
        let mut master = GrowingMaster::default();
        let sol = master
            .solve(&matrix, &b, &c, 4)
            .expect("exact checked solution");
        assert!(
            master.repair.is_none(),
            "degenerate rhs=0 cycling LP must resolve via f64 AntiCycle + exact face recovery without latching bigint Tableau"
        );
        assert!(sol.objective == ratio(5, 4).neg());
        assert!(sol.primal[0] == Q::one());
        assert!(sol.primal[1].is_zero());
        assert!(sol.primal[2] == Q::one());
        assert!(sol.primal[3].is_zero());
        assert!(matches!(
            check_sparse_lp(&matrix, &b, &c, &sol.primal, &sol.dual),
            exact::certificate::Verdict::Established { checked } if checked.gap.is_zero()
        ));
    }

    #[test]
    fn dense_480x235_decimal_phase_one_solves_subsecond_without_bigint_tableau() {
        use exact::num::{PosMag, Sign};
        let dec = |num: i64| -> Q {
            if num == 0 {
                return Q::zero();
            }
            let sign = if num < 0 { Sign::Neg } else { Sign::Pos };
            Q::from_u64_ratio(sign, num.unsigned_abs(), PosMag::from_u64(1000).unwrap())
        };
        let t = 480usize;
        let cuts = 235usize;
        let native = t + 2;
        let rows = t + cuts;
        let columns = native + rows;
        let mut coefficients = Vec::with_capacity(t * 2 + cuts * (t + 3));
        let mut b = Vec::with_capacity(rows);
        for j in 0..t {
            coefficients.push(SparseCoefficient {
                row: j,
                column: j,
                value: Q::one(),
            });
            coefficients.push(SparseCoefficient {
                row: j,
                column: native + j,
                value: Q::one(),
            });
            b.push(Q::one());
        }
        // Build 235 dense decimal-fraction rhs=0 cuts matching `support.rs:1337-1344`.
        // Construct cuts so a nontrivial convex combination of cuts 0..16 covers every row
        // (`sum m_k a_{k,j} >= 0`), giving exact shortfall 0 with genuine Carathéodory support.
        for k in 0..cuts {
            let row = t + k;
            for j in 0..t {
                let raw = if k < 16 {
                    // Each of the 16 support cuts is positive on its own slice and mixed
                    // decimal-fraction elsewhere, with strictly positive equal-weight average.
                    let phase = i64::try_from((k * 31 + j * 17 + 5) % 41).unwrap() - 16;
                    if j % 16 == k {
                        phase + 85
                    } else {
                        phase
                    }
                } else {
                    // Non-support dense decimal-fraction cuts mixing negative and positive values.
                    let v = i64::try_from((k * 37 + j * 13 + 7) % 199).unwrap() - 105;
                    if v == 0 { 1 } else { v }
                };
                if raw != 0 {
                    coefficients.push(SparseCoefficient {
                        row,
                        column: j,
                        value: dec(raw),
                    });
                }
            }
            coefficients.push(SparseCoefficient {
                row,
                column: t,
                value: Q::one(),
            });
            coefficients.push(SparseCoefficient {
                row,
                column: t + 1,
                value: Q::one().neg(),
            });
            coefficients.push(SparseCoefficient {
                row,
                column: native + row,
                value: Q::one(),
            });
            b.push(Q::zero());
        }
        let mut c = vec![Q::zero(); columns];
        c[t] = Q::one().neg();
        c[t + 1] = Q::one();
        let matrix = SparseMatrix {
            rows,
            columns,
            coefficients,
        };
        let mut master = GrowingMaster::default();
        let started = std::time::Instant::now();
        let sol = master
            .solve(&matrix, &b, &c, native)
            .expect("dense 480x235 decimal phase_one LP must solve cleanly");
        let elapsed = started.elapsed();
        assert!(
            master.repair.is_none(),
            "dense 480x235 decimal phase_one LP must not latch bigint Tableau (took {elapsed:?})"
        );
        assert!(
            sol.objective.is_zero(),
            "feasible convex support must establish zero shortfall"
        );
        assert!(
            elapsed < std::time::Duration::from_secs(5),
            "dense 480x235 decimal phase_one LP took {elapsed:?} (expected < 5s even under parallel opt-level=1 CI load)"
        );
        assert!(matches!(
            check_sparse_lp(&matrix, &b, &c, &sol.primal, &sol.dual),
            exact::certificate::Verdict::Established { checked } if checked.gap.is_zero()
        ));
    }

    #[test]
    fn tiny_slack_rhs_lp_preserves_exact_face_under_relative_perturbation() {
        use exact::num::{PosMag, Sign};
        let tiny = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(1_000_000).unwrap());
        let two_tiny = Q::from_u64_ratio(Sign::Pos, 2, PosMag::from_u64(1_000_000).unwrap());
        // 3 native vars, 2 degenerate rhs=0 rows + 2 tiny-slack (1e-6, 2e-6) binding rows.
        // An unscaled 1e-7 perturbation distorts the 1e-6 facet; relative scaling keeps it exact.
        let native = 3usize;
        let rows = 4usize;
        let columns = native + rows;
        let mut coefficients = Vec::new();
        // Row 0: x0 - x1 + s0 = 0
        // Row 1: x1 - x2 + s1 = 0
        // Row 2: x0 + x2 + s2 = 2e-6
        // Row 3: x0 + s3 = 1e-6
        let entries = [
            (0, 0, Q::one()),
            (0, 1, Q::one().neg()),
            (0, native, Q::one()),
            (1, 1, Q::one()),
            (1, 2, Q::one().neg()),
            (1, native + 1, Q::one()),
            (2, 0, Q::one()),
            (2, 2, Q::one()),
            (2, native + 2, Q::one()),
            (3, 0, Q::one()),
            (3, native + 3, Q::one()),
        ];
        for (row, column, value) in entries {
            coefficients.push(SparseCoefficient { row, column, value });
        }
        let b = vec![Q::zero(), Q::zero(), two_tiny, tiny.clone()];
        let mut c = vec![Q::zero(); columns];
        c[0] = Q::from_u64(3).neg();
        c[1] = Q::from_u64(2).neg();
        c[2] = Q::one().neg();
        let matrix = SparseMatrix {
            rows,
            columns,
            coefficients,
        };
        let mut master = GrowingMaster::default();
        let sol = master
            .solve(&matrix, &b, &c, native)
            .expect("tiny-slack LP must solve cleanly");
        assert!(master.repair.is_none());
        assert!(sol.primal[0] == tiny);
        assert!(sol.primal[1] == tiny);
        assert!(sol.primal[2] == tiny);
        assert!(matches!(
            check_sparse_lp(&matrix, &b, &c, &sol.primal, &sol.dual),
            exact::certificate::Verdict::Established { checked } if checked.gap.is_zero()
        ));
    }
}
