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
    fn contains(&self, i: usize) -> bool {
        self.old.get(self.new[i]) == Some(&i)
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

/// Restrict a scope to selected coordinates. An absent fill bit is
/// fixed at false, so its entire product vanishes, never just the bit.
pub(super) fn restrict(
    scope: &FactoredScope,
    columns: &Index,
    rows: &Index,
) -> (FactoredScope, Option<Vec<usize>>) {
    let used: Vec<_> = scope.legs.iter().map(|l| columns.contains(l.column)).collect();
    let bits = Index::keep(&used);
    let mut legs = bits.select(&scope.legs);
    for leg in &mut legs {
        leg.column = columns.new[leg.column];
    }
    let mut terms = Vec::new();
    for term in &scope.terms {
        if !rows.contains(term.row) || term.legs.iter().any(|&i| !used[i]) {
            continue;
        }
        let mut local = term.clone();
        local.row = rows.new[term.row];
        for bit in &mut local.legs {
            *bit = bits.new[*bit];
        }
        terms.push(local);
    }
    let lift = (legs.len() != scope.legs.len()).then_some(bits.old);
    let kept = FactoredScope {
        worlds: scope.worlds,
        base: scope.base.clone(),
        continuation: scope.continuation.clone(),
        legs,
        terms,
    };
    (kept, lift)
}

struct Extension {
    scopes: Index,
    columns: Index,
    rows: Index,
    resources: Index,
    fills: Vec<Option<Vec<usize>>>,
    point: FactoredPoint,
}

impl Extension {
    fn restore(&self, d: &FactoredDomain, x: &[Q], worst: WorstCase) -> Result<WorstCase> {
        let mut dual = worst.dual;
        dual.rows = self.rows.restore(&dual.rows);
        if worst.support.is_empty() && worst.law.is_empty() {
            let (x_low, x_high) = wealth_range(d, x);
            if x_low != worst.lower.wealth_min || x_high != worst.lower.wealth_max {
                return Err(invalid("compositional wealth range mismatch on extension"));
            }
            return Ok(WorstCase {
                lower: worst.lower,
                upper: worst.upper,
                dual,
                support: Vec::new(),
                law: Vec::new(),
            });
        }
        let support = worst
            .support
            .into_iter()
            .map(|part| {
                let mut full = self.point.clone();
                for (i, (w, fill)) in part.worlds.into_iter().zip(part.fills).enumerate() {
                    let s = self.scopes.old[i];
                    full.worlds[s] = w;
                    if let Some(bits) = &self.fills[i] {
                        for (&bit, value) in bits.iter().zip(fill) {
                            full.fills[s][bit] = value;
                        }
                    } else {
                        full.fills[s] = fill;
                    }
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
    // In a retained scope nature can set a new column's bits to zero
    // whenever that only increases activity in every E[A] >= b row.
    // Projecting any feasible law then preserves every remaining payoff
    // and admits the reverse lift by zero fills. Buying such a column can
    // never improve the worst case. Keep held units, resource credits and
    // every possible strict structural surplus for the tie check.
    let mut required: Vec<_> = hold.iter().map(|q| !q.is_zero()).collect();
    let mut nonpositive = vec![false; d.columns];
    let mut columns = vec![None; d.columns];
    let mut rows = vec![None; d.bounds.len()];
    for (s, scope) in d.scopes.iter().enumerate() {
        for leg in &scope.legs {
            mark(&mut columns[leg.column], s, &mut coupled);
            nonpositive[leg.column] |= leg.cash.iter().any(|q| !q.is_positive());
            coupled[s] |= !hold[leg.column].is_zero();
        }
        for term in &scope.terms {
            mark(&mut rows[term.row], s, &mut coupled);
            if term.coefficient.is_positive() {
                for &bit in &term.legs {
                    required[scope.legs[bit].column] = true;
                }
            }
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
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && e.value.is_negative() {
            required[e.column] = true;
            if let Some(s) = columns[e.column] {
                coupled[s] = true;
            }
        }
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
    let retained = |s: &Option<usize>| s.is_none_or(|i| coupled[i]);
    let column_mask: Vec<_> = columns.iter().enumerate()
        .map(|(j, scope)| retained(scope) && (required[j] || !nonpositive[j]))
        .collect();
    if coupled.iter().all(|&keep| keep) && column_mask.iter().all(|&keep| keep) {
        return Ok(None);
    }
    let columns = Index::keep(&column_mask);
    let rows = Index::keep(&rows.iter().map(retained).collect::<Vec<_>>());
    let scopes = Index::keep(&coupled);
    let mut kept = Vec::with_capacity(scopes.old.len());
    let mut fills = Vec::with_capacity(scopes.old.len());
    for &s in &scopes.old {
        check_deadline()?;
        let (scope, lift) = restrict(&d.scopes[s], &columns, &rows);
        kept.push(scope);
        fills.push(lift);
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
            fills,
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
    if sub.domain.scopes.is_empty() {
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
    let (baseline, mut best) = components::solve_partitioned(&sub, &h, &u, tolerance, terms, goal)?;
    let started = std::time::Instant::now();
    best.units = ext.columns.restore(&best.units);
    best.prices = ext.resources.restore(&best.prices);
    let mut dual = best.worst.dual.clone();
    dual.rows = ext.rows.restore(&dual.rows);
    let units = &best.units;
    let compositional = best.worst.support.is_empty() && best.worst.law.is_empty();
    let pts = best.worst.support.len();
    let (
        (incumbent, restore_inc_s),
        (worst, restore_worst_s),
        (gain, gain_s),
        (primal, primal_s),
    ) = direction::independent(
        d.columns,
        || {
            let t = std::time::Instant::now();
            (ext.restore(d, hold, baseline), t.elapsed().as_secs_f64())
        },
        || {
            let t = std::time::Instant::now();
            (ext.restore(d, units, best.worst), t.elapsed().as_secs_f64())
        },
        || {
            let t = std::time::Instant::now();
            let res: Result<Q> = (|| {
                if units == hold || compositional {
                    Ok(best.gain)
                } else {
                    let mesh = verdict_to_result(same_law_lower(d, units, hold, &dual))?;
                    if mesh.is_positive() || !best.gain.is_positive() {
                        Ok(mesh)
                    } else {
                        // A screened incumbent can be certified by the endpoint
                        // slopes. Recompute on the full domain and restored prices.
                        let gain = direction::endpoint_floor(d, units, hold, &dual.rows)?;
                        if q_lt(&best.upper, &gain) {
                            return Err(invalid("restored endpoint gain exceeds upper bound"));
                        }
                        Ok(mesh.max(&gain))
                    }
                }
            })();
            (res, t.elapsed().as_secs_f64())
        },
        || {
            let t = std::time::Instant::now();
            let res = (|| {
                let primal = hold_point(p, units)?;
                verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal))
            })();
            (res, t.elapsed().as_secs_f64())
        },
    );
    let incumbent = incumbent?;
    primal?;
    best.worst = worst?;
    best.gain = gain?;
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        eprintln!(
            "extension_checked seconds={} restore_inc_s={restore_inc_s:.3} restore_worst_s={restore_worst_s:.3} gain_s={gain_s:.3} primal_s={primal_s:.3} pts={pts} scopes={}",
            started.elapsed().as_secs_f64(),
            d.scopes.len()
        );
    }
    Ok(Some((incumbent, best)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::factored::{FactoredLeg, FactoredTerm};
    use std::sync::Arc;

    #[test]
    fn zero_fill_extension_respects_products_held_units_and_credit_rows() {
        let scope = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::one()],
            continuation: vec![Q::zero(); 2],
            legs: (0..3).map(|column| FactoredLeg {
                column,
                cash: vec![Q::one(), Q::one().neg()],
            }).collect(),
            terms: vec![
                FactoredTerm { world: 0, row: 0, legs: vec![0, 1], coefficient: Q::one().neg() },
                FactoredTerm { world: 0, row: 1, legs: vec![1, 2], coefficient: Q::one() },
            ],
        };
        let mut p = super::super::tests::problem(vec![scope], vec![Q::zero(), Q::one()], 3);
        let hold = vec![Q::zero(); 3];
        let (sub, ext) = project(&p, &hold).unwrap().unwrap();
        assert_eq!(ext.columns.old, [1, 2]);
        let terms = &sub.domain.scopes[0].terms;
        assert_eq!(terms.len(), 1);
        assert_eq!(terms[0].legs, [0, 1]);
        let (_, result) = allocate(&p, &hold, &[Q::one(), Q::one(), Q::one()], &Q::one(), 8, Goal::Publish).unwrap();
        assert!(result.units == [Q::zero(), Q::one(), Q::one()]);
        assert!(result.worst.support.iter().all(|point| point.fills[0] == [false, true, true]));
        assert!(project(&p, &[Q::one(), Q::zero(), Q::zero()]).unwrap().is_none());

        p.portfolio_b = vec![Q::zero()].into();
        p.portfolio_a = SparseMatrix {
            rows: 1,
            columns: 4,
            coefficients: vec![
                SparseCoefficient { row: 0, column: 0, value: Q::one().neg() },
                SparseCoefficient { row: 0, column: 3, value: Q::one() },
            ],
        }.into();
        assert!(project(&p, &hold).unwrap().is_none());
        Arc::make_mut(&mut p.portfolio_a).coefficients[0].value = Q::one();
        Arc::make_mut(&mut p.domain).scopes[0].terms[0].coefficient = Q::one();
        assert!(project(&p, &hold).unwrap().is_none());
    }

    #[test]
    fn compositional_certificate_restores_across_eliminated_zero_fill_scope() {
        // Two disjoint positive-gain scopes (so `components::solve_partitioned` produces a
        // Lean-4-proved compositional certificate with empty `support`/`law`) PLUS one scope
        // whose single leg has zero fill probability (`eliminate::project` strips it before
        // solving and `Extension::restore` must restore the compositional certificate cleanly).
        let q = |n: i64, d: u64| {
            let sign = if n < 0 { exact::num::Sign::Neg } else { exact::num::Sign::Pos };
            Q::from_u64_ratio(sign, n.unsigned_abs(), exact::num::PosMag::from_u64(d).unwrap())
        };
        let mk_positive = |col: usize, ev_row: usize| FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: col,
                cash: vec![Q::one(), q(-1, 2)],
            }],
            terms: vec![
                FactoredTerm { world: 0, row: ev_row, legs: vec![0], coefficient: Q::one() },
            ],
        };
        let zero_fill = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: 2,
                cash: vec![Q::one(), Q::one().neg()],
            }],
            terms: vec![
                FactoredTerm { world: 0, row: 2, legs: vec![0], coefficient: Q::one().neg() },
                FactoredTerm { world: 1, row: 2, legs: vec![0], coefficient: Q::one().neg() },
            ],
        };
        let mut coeffs = Vec::new();
        for k in 0..3 {
            coeffs.push(SparseCoefficient { row: k, column: k, value: Q::one() });
            coeffs.push(SparseCoefficient { row: k, column: 3 + k, value: Q::one() });
        }
        let p = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(10),
                columns: 3,
                bounds: vec![q(3, 4), q(3, 4), Q::zero()],
                scopes: vec![mk_positive(0, 0), mk_positive(1, 1), zero_fill],
                atoms: Vec::new(),
            }
            .into(),
            portfolio_a: SparseMatrix { rows: 3, columns: 6, coefficients: coeffs }.into(),
            portfolio_b: vec![Q::from_u64(2), Q::from_u64(2), Q::from_u64(2)].into(),
        };
        let hold = vec![Q::zero(); 3];
        let upper = vec![Q::from_u64(2); 3];
        let (_, result) = allocate(&p, &hold, &upper, &q(1, 100), 12, Goal::Publish)
            .expect("compositional certificate across eliminated scope must not dimension-mismatch");
        assert!(result.gain.is_positive(), "expected positive compositional gain");
        assert!(result.worst.support.is_empty(), "expected compositional certificate");
        assert!(result.units[0].is_positive());
        assert!(result.units[1].is_positive());
        assert!(result.units[2].is_zero());
    }
}
