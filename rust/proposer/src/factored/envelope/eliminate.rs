//! Exact presolve by extending the adversary. A scope can leave the
//! master when it has a feasible *single* realization on which every
//! new column pays at most zero, the incumbent is constant, no law or
//! column crosses its boundary, and using it can only consume resources.
//! Any law of the remaining problem then extends by that realization.
//! Restoring all deleted quantities to zero attains the reverse bound.
//! The final sparse primal, adverse laws and log bounds are checked on
//! the original domain. Contingent surplus ties are resolved there too.
use super::*;
use exact::factored::FactoredScope;

fn witness(
    scope: &FactoredScope,
    bounds: &[Q],
    activity: &mut [Q],
    hold: &[Q],
) -> Option<(usize, Vec<bool>)> {
    let mut rows: Vec<_> = scope.terms.iter().map(|t| t.row).collect();
    rows.sort_unstable();
    rows.dedup();
    for world in 0..scope.worlds {
        for &row in &rows {
            activity[row] = Q::zero();
        }
        let fills: Vec<_> = scope
            .legs
            .iter()
            .map(|l| {
                if hold[l.column].is_positive() {
                    !l.cash[world].is_negative()
                } else {
                    !l.cash[world].is_positive()
                }
            })
            .collect();
        let start = scope.terms.partition_point(|t| t.world < world);
        for t in scope.terms[start..].iter().take_while(|t| t.world == world) {
            if t.legs.iter().all(|&i| fills[i]) {
                activity[t.row] = activity[t.row].add(&t.coefficient);
            }
        }
        if rows.iter().all(|&r| !q_lt(&activity[r], &bounds[r])) {
            return Some((world, fills));
        }
    }
    None
}

/// Even a random incumbent can be certified indifferent to every
/// change under one adverse law. This shortcut does not project away
/// its risk when any active opportunity survives.
pub(super) fn adverse_point(d: &FactoredDomain, hold: &[Q], upper: &[Q]) -> Option<FactoredPoint> {
    if hold
        .iter()
        .zip(upper)
        .any(|(h, u)| h.is_positive() && h != u)
    {
        return None;
    }
    let mut full = seed(d);
    let mut activity = vec![Q::zero(); d.bounds.len()];
    for (s, scope) in d.scopes.iter().enumerate() {
        let (w, fills) = witness(scope, &d.bounds, &mut activity, hold)?;
        full.worlds[s] = w;
        full.fills[s] = fills;
    }
    Some(full)
}

pub(super) struct Index {
    pub(super) old: Vec<usize>,
    pub(super) new: Vec<usize>,
}
impl Index {
    pub(super) fn keep(mask: &[bool]) -> Self {
        let mut old = Vec::new();
        let mut new = vec![0; mask.len()];
        for (i, &retain) in mask.iter().enumerate() {
            if retain {
                new[i] = old.len();
                old.push(i);
            }
        }
        Self { old, new }
    }
    pub(super) fn select<T: Clone>(&self, values: &[T]) -> Vec<T> {
        self.old.iter().map(|&i| values[i].clone()).collect()
    }
    pub(super) fn restore(&self, values: &[Q]) -> Vec<Q> {
        let mut full = vec![Q::zero(); self.new.len()];
        for (&i, v) in self.old.iter().zip(values) {
            full[i] = v.clone();
        }
        full
    }
}

struct Extension {
    scopes: Index,
    columns: Index,
    rows: Index,
    resources: Index,
    point: FactoredPoint,
}

impl Extension {
    fn restore(&self, d: &FactoredDomain, x: &[Q], worst: WorstCase) -> Result<WorstCase> {
        let mut dual = worst.dual;
        dual.rows = self.rows.restore(&dual.rows);
        let support = worst
            .support
            .into_iter()
            .map(|part| {
                let mut full = self.point.clone();
                for ((&s, w), fill) in self.scopes.old.iter().zip(part.worlds).zip(part.fills) {
                    full.worlds[s] = w;
                    full.fills[s] = fill;
                }
                full
            })
            .collect();
        absolute(d, x, dual, support, worst.law)
    }
}

fn mark(index: &mut Option<usize>, s: usize, coupled: &mut [bool]) {
    if let Some(other) = *index {
        if other != s {
            coupled[other] = true;
            coupled[s] = true;
        }
    } else {
        *index = Some(s);
    }
}

fn project(p: &FactoredProblem, hold: &[Q]) -> Result<Option<(FactoredProblem, Extension)>> {
    let d = &p.domain;
    let mut coupled = vec![false; d.scopes.len()];
    let mut columns = vec![None; d.columns];
    let mut rows = vec![None; d.bounds.len()];
    for (s, scope) in d.scopes.iter().enumerate() {
        for leg in &scope.legs {
            mark(&mut columns[leg.column], s, &mut coupled);
            coupled[s] |= !hold[leg.column].is_zero();
        }
        for term in &scope.terms {
            mark(&mut rows[term.row], s, &mut coupled);
        }
    }
    for atom in &d.atoms {
        if let Some(s) = rows[atom.row] {
            coupled[s] = true;
        }
        for test in &atom.tests {
            coupled[test.scope] = true;
        }
    }
    if p.portfolio_a
        .coefficients
        .iter()
        .any(|e| e.column < d.columns && e.value.is_negative())
    {
        return Ok(None);
    }
    let mut point = seed(d);
    let mut activity = vec![Q::zero(); d.bounds.len()];
    let mut free = d.free_wealth.clone();
    for (s, scope) in d.scopes.iter().enumerate() {
        check_deadline()?;
        if coupled[s]
            || scope.base.iter().any(|b| *b != scope.base[0])
            || scope.continuation.iter().any(|q| !q.is_zero())
        {
            coupled[s] = true;
            continue;
        }
        match witness(scope, &d.bounds, &mut activity, hold) {
            Some((world, fills)) => {
                point.worlds[s] = world;
                point.fills[s] = fills;
                free = free.add(&scope.base[0]);
            }
            None => coupled[s] = true,
        }
    }
    if coupled.iter().all(|&keep| keep) {
        return Ok(None);
    }
    let retained = |s: &Option<usize>| s.is_none_or(|i| coupled[i]);
    let column_mask: Vec<_> = columns.iter().map(retained).collect();
    let columns = Index::keep(&column_mask);
    let rows = Index::keep(&rows.iter().map(retained).collect::<Vec<_>>());
    let scopes = Index::keep(&coupled);
    let mut kept = scopes.select(&d.scopes);
    for scope in &mut kept {
        for leg in &mut scope.legs {
            leg.column = columns.new[leg.column];
        }
        for term in &mut scope.terms {
            term.row = rows.new[term.row];
        }
    }
    let mut atoms = d.atoms.clone();
    for atom in &mut atoms {
        atom.row = rows.new[atom.row];
        for test in &mut atom.tests {
            test.scope = scopes.new[test.scope];
        }
    }
    let mut resource_mask = vec![false; p.portfolio_b.len()];
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && column_mask[e.column] {
            resource_mask[e.row] = true;
        }
    }
    let resources = Index::keep(&resource_mask);
    let mut coefficients = Vec::new();
    let n = columns.old.len();
    for e in &p.portfolio_a.coefficients {
        if !resource_mask[e.row] {
            continue;
        }
        let row = resources.new[e.row];
        if e.column >= d.columns {
            if e.column != d.columns + e.row || e.value != Q::one() {
                return Ok(None);
            }
            coefficients.push(SparseCoefficient {
                row,
                column: n + row,
                value: Q::one(),
            });
        } else if column_mask[e.column] {
            coefficients.push(SparseCoefficient {
                row,
                column: columns.new[e.column],
                value: e.value.clone(),
            });
        }
    }
    let count = resources.old.len();
    let problem = FactoredProblem {
        domain: FactoredDomain {
            free_wealth: free,
            scopes: kept,
            atoms,
            columns: n,
            bounds: rows.select(&d.bounds),
        }.into(),
        portfolio_a: SparseMatrix {
            rows: count,
            columns: n + count,
            coefficients,
        }.into(),
        portfolio_b: resources.old.iter().map(|&i| p.portfolio_b[i].clone()).collect::<Vec<_>>().into(),
    };
    Ok(Some((
        problem,
        Extension {
            scopes,
            columns,
            rows,
            resources,
            point,
        },
    )))
}

pub(super) fn reduce(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<Option<(WorstCase, Allocation)>> {
    let Some((sub, ext)) = project(p, hold)? else {
        return Ok(None);
    };
    let d = &p.domain;
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        eprintln!(
            "adverse extension: {} of {} columns require search, {} of {} rows",
            sub.domain.columns,
            d.columns,
            sub.domain.bounds.len(),
            d.bounds.len()
        );
    }
    if sub.domain.scopes.is_empty() && sub.domain.bounds.is_empty() && d.columns == hold.len() {
        let (low, high) = wealth_range(d, hold);
        let end = if low == high { low.add(&low) } else { high };
        let dual = FactoredDual {
            normalization: Q::zero(),
            rows: vec![Q::zero(); d.bounds.len()],
            breakpoints: vec![low, end],
            log_terms: terms,
        };
        let worst = absolute(d, hold, dual, vec![ext.point], vec![Q::one()])?;
        let best = Allocation {
            units: hold.to_vec(),
            gain: Q::zero(),
            upper: Q::zero(),
            worst: worst.clone(),
            prices: vec![Q::zero(); p.portfolio_b.len()],
            rounds: 0,
            generated: 1,
        };
        return Ok(Some((worst, best)));
    }
    if sub.domain.columns == 0 {
        return Ok(None);
    }
    let h = ext.columns.select(hold);
    let u = ext.columns.select(upper);
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        let holding = sub
            .domain
            .scopes
            .iter()
            .filter(|s| s.base.iter().any(|w| !w.is_zero()))
            .count();
        let working = h.iter().filter(|v| !v.is_zero()).count();
        let products = sub
            .domain
            .scopes
            .iter()
            .flat_map(|s| &s.terms)
            .filter(|t| t.legs.len() > 1)
            .count();
        eprintln!("residual scopes {}, holdings {holding}, working {working}, products {products}, joint {}",sub.domain.scopes.len(),sub.domain.atoms.len());
    }
    let (baseline, mut best) = solve_master(&sub, &h, &u, tolerance, terms, goal)?;
    let incumbent = ext.restore(d, hold, baseline)?;
    best.units = ext.columns.restore(&best.units);
    let primal = hold_point(p, &best.units)?;
    verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal))?;
    best.prices = ext.resources.restore(&best.prices);
    best.worst = ext.restore(d, &best.units, best.worst)?;
    if best.units != hold {
        best.gain = verdict_to_result(same_law_lower(d, &best.units, hold, &best.worst.dual))?;
    }
    Ok(Some((incumbent, best)))
}
