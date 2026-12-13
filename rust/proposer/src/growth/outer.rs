//! Partial identification of a one-release action. The public law fixes
//! settlement marginals, not the coupling of executions with settlements.
//! For each law keep a single nonnegative probability vector over all
//! (action, whole path) pairs. Source-bound rows can couple multiple actions.
//! No independence/product assumption or vertex enumeration of that lift.
//!
//! A marked path with fixed terminal cash permits any later finite release
//! without changed costs. Open executions instead have unidentified payoffs.
//! Such programs stay in Gamma and in the joint constraints but receive no
//! fixed-payoff rate. Endogenous clock costs need explicit additional paths.
pub mod frontier;

use super::PureComparison;
use crate::qmath::{q_cmp, q_div, q_dot, q_gt, q_lt, verdict_to_result, ProposerError};
use crate::simplex::{solve_standard_form, LpSolution, StandardFormLp};
use exact::growth_certificate::probability_law;
use exact::logarithm::LogInterval;
use exact::num::Q;
use exact::policy_certificate::{
    bellman_excess, derive_path_gains, PolicyCoordinates, PolicyModel,
};
use exact::sparse::{check_sparse_lp, SparseCoefficient, SparseMatrix};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, ProposerError>;
fn invalid(s: &str) -> ProposerError {
    ProposerError::InvalidInput(s.to_owned())
}

#[derive(Clone, PartialEq, Eq)]
pub struct Restriction {
    /// Index into the authenticated model.laws, not a replacement law.
    pub law: usize,
    /// (action, whole path, coefficient). Each coordinate occurs once.
    pub terms: Vec<(usize, usize, Q)>,
    pub lower: Q,
    pub upper: Q,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Support {
    /// Dense grade for each action and whole structural path.
    pub grades: Vec<Vec<usize>>,
    /// One settlement distribution for each common law. No execution
    /// probability from the nominal kernel is inherited by the LP.
    pub marginals: Vec<Vec<Q>>,
    /// Other vertices of the same surviving hypothesis. A single vector
    /// of barycentric weights fixes the grades of ALL actions jointly. An
    /// empty map denotes precisely one marginal per hypothesis.
    pub mixtures: BTreeMap<usize, Vec<Vec<Q>>>,
    pub restrictions: Vec<Restriction>,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Certificate {
    /// Action-major whole path masses, followed by inequality slacks.
    pub primal: Vec<Q>,
    pub dual: Vec<Q>,
    pub value: Q,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Proof {
    /// Endpoints for the infimum over the identified execution set at the
    /// lower clock endpoints, before intersecting with the unbounded ray.
    pub lower: Certificate,
    pub upper: Certificate,
    /// Upper endpoint for the supremum, for uniform hold comparison.
    pub ceiling: Certificate,
    /// Maximum feasible censored mass, not mass in the proposed kernel.
    pub delayed: Certificate,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Solution {
    pub comparison: PureComparison,
    pub proofs: Vec<Vec<Proof>>,
}

struct Domain {
    a: SparseMatrix,
    b: Vec<Q>,
    offsets: Vec<usize>,
    groups: Vec<Vec<usize>>,
    mixture: Option<(usize, Vec<Vec<Q>>)>,
}

impl Domain {
    fn build(s: &Support, h: usize) -> Result<Self> {
        let marginal = &s.marginals[h];
        let paths = s.grades.iter().map(Vec::len).sum();
        let mixture = s.mixtures.get(&h).map(|others| {
            let vertices = std::iter::once(marginal)
                .chain(others)
                .cloned()
                .collect::<Vec<_>>();
            (paths, vertices)
        });
        let mut columns = 0usize;
        let mut offsets = Vec::new();
        let mut coefficients = Vec::new();
        let mut groups = Vec::new();
        let mut b = Vec::new();
        for grades in &s.grades {
            offsets.push(columns);
            let mut by_grade = vec![vec![]; marginal.len()];
            for &grade in grades {
                by_grade[grade].push(columns);
                columns += 1;
            }
            for (g, (cells, mass)) in by_grade.into_iter().zip(marginal).enumerate() {
                if cells.is_empty() {
                    return Err(invalid("action omits a structural settlement grade"));
                }
                for &column in &cells {
                    coefficients.push(SparseCoefficient {
                        row: b.len(),
                        column,
                        value: Q::one(),
                    });
                }
                groups.push(cells);
                if let Some((first, vertices)) = &mixture {
                    for (k, v) in vertices.iter().enumerate() {
                        if !v[g].is_zero() {
                            coefficients.push(SparseCoefficient {
                                row: b.len(),
                                column: first + k,
                                value: v[g].neg(),
                            });
                        }
                    }
                    b.push(Q::zero());
                } else {
                    b.push(mass.clone());
                }
            }
        }
        if let Some((_, vertices)) = &mixture {
            for _ in vertices {
                coefficients.push(SparseCoefficient {
                    row: b.len(),
                    column: columns,
                    value: Q::one(),
                });
                columns += 1;
            }
            b.push(Q::one());
        }
        for r in s.restrictions.iter().filter(|r| r.law == h) {
            if r.terms.is_empty() || q_lt(&r.upper, &r.lower) {
                return Err(invalid("empty or inverted intervention constraint"));
            }
            let mut terms = BTreeMap::new();
            for (i, j, c) in &r.terms {
                if s.grades.get(*i).is_none_or(|g| *j >= g.len())
                    || c.is_zero()
                    || terms.insert(offsets[*i] + j, c).is_some()
                {
                    return Err(invalid("invalid intervention coordinate"));
                }
            }
            for low in [false, true] {
                for (&column, &v) in &terms {
                    coefficients.push(SparseCoefficient {
                        row: b.len(),
                        column,
                        value: if low { v.neg() } else { v.clone() },
                    });
                }
                if r.lower != r.upper {
                    coefficients.push(SparseCoefficient {
                        row: b.len(),
                        column: columns,
                        value: Q::one(),
                    });
                    columns += 1;
                }
                b.push(if low { r.lower.neg() } else { r.upper.clone() });
                if r.lower == r.upper {
                    break;
                }
            }
        }
        Ok(Self {
            a: SparseMatrix {
                rows: b.len(),
                columns,
                coefficients,
            },
            b,
            groups,
            mixture,
            offsets,
        })
    }

    fn optimize(&self, c: &[Q]) -> Result<(Vec<Q>, Vec<Q>)> {
        if self.groups.len() + usize::from(self.mixture.is_some()) == self.b.len() {
            // A product of grade simplices. Minimum coefficient per cell
            // is the exact dual; a tied minimizer provides a primal.
            let mut x = vec![Q::zero(); self.a.columns];
            let mut y = Vec::new();
            for (group, mass) in self.groups.iter().zip(&self.b) {
                let &j = group
                    .iter()
                    .min_by(|&&i, &&j| q_cmp(&c[i], &c[j]))
                    .ok_or(ProposerError::EmptyWorldSet)?;
                x[j] = mass.clone();
                y.push(c[j].clone());
            }
            if let Some((first, vertices)) = &self.mixture {
                // Without intervention rows a linear price reaches a vertex.
                // AFTER conditioning, keep every mixture in the LP below.
                let value = |v: &[Q]| {
                    y.iter()
                        .zip(v.iter().cycle())
                        .fold(Q::zero(), |s, (a, b)| s.add(&a.mul(b)))
                };
                let (k, cost) = vertices
                    .iter()
                    .enumerate()
                    .map(|(k, v)| (k, value(v)))
                    .min_by(|a, b| q_cmp(&a.1, &b.1))
                    .ok_or(ProposerError::EmptyWorldSet)?;
                x[first + k] = Q::one();
                for ((group, price), mass) in
                    self.groups.iter().zip(&y).zip(vertices[k].iter().cycle())
                {
                    let j = group
                        .iter()
                        .find(|&&j| c[j] == *price)
                        .ok_or(ProposerError::EmptyWorldSet)?;
                    x[*j] = mass.clone();
                }
                y.push(cost);
            }
            return Ok((x, y));
        }
        let mut a = vec![vec![Q::zero(); self.a.columns]; self.a.rows];
        for e in &self.a.coefficients {
            a[e.row][e.column] = e.value.clone();
        }
        let lp = StandardFormLp::build(a, self.b.clone(), c.to_vec())?;
        match solve_standard_form(&lp)? {
            LpSolution::Optimal { primal, dual, .. } => Ok((primal, dual)),
            LpSolution::Infeasible { .. } => {
                Err(invalid("incompatible execution restrictions: empty law"))
            }
            LpSolution::Unbounded { .. } => Err(invalid("unbounded normalized execution law")),
        }
    }

    fn check(&self, c: &[Q], p: &Certificate, target: &Q) -> Result<()> {
        let checked = verdict_to_result(check_sparse_lp(&self.a, &self.b, c, &p.primal, &p.dual))?;
        if !checked.gap.is_zero() || checked.dual_objective != *target {
            return Err(ProposerError::VerificationFailed(
                "execution extreme not certified".into(),
            ));
        }
        Ok(())
    }
}

struct Column<'a> {
    domain: &'a Domain,
    offset: usize,
    times: Vec<Q>,
    gains: &'a [LogInterval],
    mask: &'a [bool],
}
#[derive(Clone, Copy)]
enum Bound {
    Lower,
    Upper,
    Ceiling,
}
impl Column<'_> {
    fn cost(&self, values: impl Iterator<Item = Q>) -> Vec<Q> {
        let mut c = vec![Q::zero(); self.domain.a.columns];
        for (entry, v) in c[self.offset..].iter_mut().zip(values) {
            *entry = v;
        }
        c
    }
    fn delayed_cost(&self) -> Vec<Q> {
        self.cost(
            self.mask
                .iter()
                .map(|&b| if b { Q::one().neg() } else { Q::zero() }),
        )
    }
    fn delay(&self) -> Result<Certificate> {
        let c = self.delayed_cost();
        let (primal, dual) = self.domain.optimize(&c)?;
        let value = q_dot(&c, &primal)?.neg();
        let p = Certificate {
            primal,
            dual,
            value,
        };
        self.domain.check(&c, &p, &p.value.neg())?;
        Ok(p)
    }
    fn gain(g: &LogInterval, b: Bound) -> &Q {
        match b {
            Bound::Lower => &g.lower,
            Bound::Upper | Bound::Ceiling => &g.upper,
        }
    }
    fn objective(&self, r: &Q, b: Bound) -> Vec<Q> {
        self.cost(self.gains.iter().zip(&self.times).map(|(g, t)| {
            let excess = bellman_excess(Self::gain(g, b), &Q::zero(), &Q::zero(), r, t);
            if matches!(b, Bound::Ceiling) {
                excess.neg()
            } else {
                excess
            }
        }))
    }
    // Fractional LP: Dinkelbach pivots through finitely many extreme ratios.
    // At equality an exact primal and dual certify the zero of the excess.
    fn optimum(&self, b: Bound) -> Result<Certificate> {
        let mut r = Q::zero();
        let mut first = true;
        loop {
            let c = self.objective(&r, b);
            let (primal, dual) = self.domain.optimize(&c)?;
            let weights = &primal[self.offset..self.offset + self.times.len()];
            let gs = self
                .gains
                .iter()
                .map(|g| Self::gain(g, b).clone())
                .collect::<Vec<_>>();
            let next = q_div(&q_dot(weights, &gs)?, &q_dot(weights, &self.times)?)?;
            if next == r {
                let p = Certificate {
                    primal,
                    dual,
                    value: r,
                };
                self.domain.check(&c, &p, &Q::zero())?;
                return Ok(p);
            }
            if !first && (matches!(b, Bound::Ceiling) != q_gt(&next, &r)) {
                return Err(invalid("fractional optimizer failed to advance"));
            }
            first = false;
            r = next;
        }
    }
    fn solve(&self) -> Result<Proof> {
        Ok(Proof {
            lower: self.optimum(Bound::Lower)?,
            upper: self.optimum(Bound::Upper)?,
            ceiling: self.optimum(Bound::Ceiling)?,
            delayed: self.delay()?,
        })
    }
    fn verify(&self, p: &Proof) -> Result<()> {
        for (point, b) in [
            (&p.lower, Bound::Lower),
            (&p.upper, Bound::Upper),
            (&p.ceiling, Bound::Ceiling),
        ] {
            self.domain
                .check(&self.objective(&point.value, b), point, &Q::zero())?;
        }
        self.domain
            .check(&self.delayed_cost(), &p.delayed, &p.delayed.value.neg())
    }
}

fn prepare(
    m: &PolicyModel,
    mask: &[Vec<bool>],
    open: &[Vec<bool>],
    hold: usize,
    terms: u64,
    s: &Support,
) -> Result<Vec<Vec<LogInterval>>> {
    let n = m.actions.len();
    if m.coordinates != PolicyCoordinates::NativeBalances
        || hold >= n
        || mask.len() != n
        || open.len() != n
        || open[hold].iter().any(|&v| v)
        || s.grades.len() != n
        || s.marginals.len() != m.laws.len()
        || s.mixtures.iter().any(|(&h, vertices)| {
            h >= s.marginals.len()
                || vertices.is_empty()
                || vertices
                    .iter()
                    .any(|p| p.len() != s.marginals[h].len() || !probability_law(p))
        })
        || s.restrictions.iter().any(|r| r.law >= m.laws.len())
    {
        return Err(invalid("invalid outer release scope"));
    }
    let gains = verdict_to_result(derive_path_gains(m, terms))?;
    for (i, a) in m.actions.iter().enumerate() {
        if a.from_state != 0
            || a.outcomes.iter().any(|o| !o.elapsed.is_positive())
            || mask[i].len() != a.outcomes.len()
            || open[i].len() != a.outcomes.len()
            || s.grades[i].len() != a.outcomes.len()
        {
            return Err(invalid("path or clock mismatch"));
        }
    }
    let mut ids = std::collections::BTreeSet::new();
    for (h, law) in m.laws.iter().enumerate() {
        let p = &s.marginals[h];
        if p.len() != s.marginals[0].len()
            || !probability_law(p)
            || !ids.insert(law.law_id)
            || law.probabilities.len() != n
        {
            return Err(invalid("invalid settlement law"));
        }
        for (q, grades) in law.probabilities.iter().zip(&s.grades) {
            if q.len() != grades.len() || !probability_law(q) {
                return Err(invalid("invalid nominal action law"));
            }
            let mut projected = vec![Q::zero(); p.len()];
            for (&y, mass) in grades.iter().zip(q) {
                let x = projected
                    .get_mut(y)
                    .ok_or_else(|| invalid("foreign grade"))?;
                *x = x.add(mass);
            }
            if &projected != p {
                return Err(invalid("nominal action changed settlement marginal"));
            }
        }
    }
    Ok(gains)
}

fn comparison(
    m: &PolicyModel,
    open: &[Vec<bool>],
    hold: usize,
    proofs: &[Vec<Proof>],
) -> Result<PureComparison> {
    let mut rates = Vec::new();
    let mut uniform: Option<Q> = None;
    for (i, flags) in open.iter().enumerate() {
        let mut bounds: Option<(Q, Q)> = None;
        for row in proofs {
            let p = &row[i];
            let delay = p.delayed.value.is_positive();
            let cap = |v: &Q| if delay { v.min(&Q::zero()) } else { v.clone() };
            let (lo, hi) = (cap(&p.lower.value), cap(&p.upper.value));
            bounds = Some(match bounds {
                Some((l, u)) => (l.min(&lo), u.min(&hi)),
                None => (lo, hi),
            });
            if i == hold {
                let top = if delay {
                    p.ceiling.value.max(&Q::zero())
                } else {
                    p.ceiling.value.clone()
                };
                uniform = Some(match uniform {
                    Some(old) => old.max(&top),
                    None => top,
                });
            }
        }
        rates.push(if flags.iter().any(|&x| x) {
            None
        } else {
            bounds
        });
    }
    let hold_upper = rates[hold]
        .as_ref()
        .ok_or(ProposerError::EmptyWorldSet)?
        .1
        .clone();
    let hold_uniform_upper = uniform.ok_or(ProposerError::EmptyWorldSet)?;
    let choose = |price: &Q| {
        rates
            .iter()
            .enumerate()
            .filter_map(|(i, r)| {
                let (lo, _) = r.as_ref()?;
                (i != hold && lo.is_positive() && q_gt(lo, price)).then_some((i, lo))
            })
            .max_by(|(i, x), (j, y)| {
                q_cmp(x, y).then_with(|| m.actions[*j].decision_id.cmp(&m.actions[*i].decision_id))
            })
            .map(|(i, _)| i)
    };
    Ok(PureComparison {
        best: choose(&hold_upper),
        dominant: choose(&hold_uniform_upper),
        hold_upper,
        hold_uniform_upper,
        rates,
    })
}

fn column<'a>(
    m: &PolicyModel,
    mask: &'a [Vec<bool>],
    gains: &'a [Vec<LogInterval>],
    d: &'a Domain,
    i: usize,
) -> Column<'a> {
    Column {
        domain: d,
        offset: d.offsets[i],
        times: m.actions[i]
            .outcomes
            .iter()
            .map(|o| o.elapsed.clone())
            .collect(),
        gains: &gains[i],
        mask: &mask[i],
    }
}

/// A missing or empty feasible law is an error, not a favorable exclusion.
pub fn solve(
    model: &PolicyModel,
    mask: &[Vec<bool>],
    open_execution: &[Vec<bool>],
    hold: usize,
    log_terms: u64,
    support: &Support,
) -> Result<Solution> {
    let gains = prepare(model, mask, open_execution, hold, log_terms, support)?;
    let mut proofs = Vec::new();
    for h in 0..model.laws.len() {
        let d = Domain::build(support, h)?;
        let row = (0..model.actions.len())
            .map(|i| column(model, mask, &gains, &d, i).solve())
            .collect::<Result<Vec<_>>>()?;
        proofs.push(row);
    }
    Ok(Solution {
        comparison: comparison(model, open_execution, hold, &proofs)?,
        proofs,
    })
}

/// Rebuild every constraint and cash-derived objective. No search during verification.
pub fn verify(
    model: &PolicyModel,
    mask: &[Vec<bool>],
    open_execution: &[Vec<bool>],
    hold: usize,
    log_terms: u64,
    support: &Support,
    solution: &Solution,
) -> Result<()> {
    let gains = prepare(model, mask, open_execution, hold, log_terms, support)?;
    if solution.proofs.len() != model.laws.len() {
        return Err(invalid("missing law proof"));
    }
    for (h, row) in solution.proofs.iter().enumerate() {
        if row.len() != model.actions.len() {
            return Err(invalid("missing action proof"));
        }
        let d = Domain::build(support, h)?;
        for (i, p) in row.iter().enumerate() {
            column(model, mask, &gains, &d, i).verify(p)?;
        }
    }
    if comparison(model, open_execution, hold, &solution.proofs)? != solution.comparison {
        return Err(invalid("comparison disagrees with checked rates"));
    }
    Ok(())
}
