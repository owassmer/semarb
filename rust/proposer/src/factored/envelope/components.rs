//! Automatic connected-component partitioning of the `(Pool ∪ Resource ∪ World-Factor)`
//! bipartite graph (`CONSTITUTION.md` §6.2, `ACCEPTANCE.md` C2).
//!
//! Two variables/scopes belong to the same component iff they are linked by any shared scope leg,
//! any shared `portfolio_a` row (cash pool, shared collateral group, shared depth resource, or
//! inventory limit), or any shared evidence row / joint atom in `domain.bounds`. Disjoint
//! components carry zero closed venue enumerations, solve independently in parallel with
//! certified-surplus and small components prioritized first, and compose into a single
//! full-problem allocation independently certified through the `#![no_std]` exact kernel.
use super::*;
use exact::factored::FactoredScope;

struct Part {
    scopes: eliminate::Index,
    columns: eliminate::Index,
    rows: eliminate::Index,
    resources: eliminate::Index,
    has_strict: bool,
    sub: FactoredProblem,
    hold: Vec<Q>,
    upper: Vec<Q>,
    hold_low: Q,
    hold_high: Q,
}

fn find(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

fn union(parent: &mut [usize], a: usize, b: usize) {
    let ra = find(parent, a);
    let rb = find(parent, b);
    if ra != rb {
        if ra < rb {
            parent[rb] = ra;
        } else {
            parent[ra] = rb;
        }
    }
}

/// Partition `p` into disjoint `(Pool ∪ Resource ∪ World-Factor)` connected components.
/// Returns `None` when the problem forms a single component or carries non-standard rows.
fn partition(p: &FactoredProblem, hold: &[Q], upper: &[Q]) -> Result<Option<(Vec<Part>, Q, Q)>> {
    let d = &p.domain;
    let n_scopes = d.scopes.len();
    let n_cols = d.columns;
    let n_port = p.portfolio_b.len();
    let n_ev = d.bounds.len();
    if n_scopes <= 1 {
        return Ok(None);
    }
    // Require standard identity slacks on portfolio rows (exact same invariant as `eliminate.rs`).
    for e in &p.portfolio_a.coefficients {
        if e.column >= n_cols && (e.column != n_cols + e.row || e.value != Q::one()) {
            return Ok(None);
        }
    }

    let col_off = n_scopes;
    let port_off = col_off + n_cols;
    let ev_off = port_off + n_port;
    let total = ev_off + n_ev;
    let mut parent: Vec<usize> = (0..total).collect();

    let mut col_seen = vec![false; n_cols];
    let mut ev_seen = vec![false; n_ev];
    let mut port_seen = vec![false; n_port];

    for (s, scope) in d.scopes.iter().enumerate() {
        for leg in &scope.legs {
            col_seen[leg.column] = true;
            union(&mut parent, s, col_off + leg.column);
        }
        for term in &scope.terms {
            ev_seen[term.row] = true;
            union(&mut parent, s, ev_off + term.row);
        }
    }
    for atom in &d.atoms {
        ev_seen[atom.row] = true;
        for test in &atom.tests {
            union(&mut parent, test.scope, ev_off + atom.row);
        }
    }
    for e in &p.portfolio_a.coefficients {
        if e.column < n_cols && !e.value.is_zero() {
            port_seen[e.row] = true;
            union(&mut parent, col_off + e.column, port_off + e.row);
        }
    }
    // Any orphan column, orphan nonzero evidence row, or orphan negative portfolio bound keeps the
    // problem whole so no unattached constraint can be dropped.
    if col_seen.iter().any(|&seen| !seen)
        || ev_seen.iter().enumerate().any(|(r, &seen)| !seen && !d.bounds[r].is_zero())
        || port_seen
            .iter()
            .enumerate()
            .any(|(r, &seen)| !seen && p.portfolio_b[r].is_negative())
    {
        return Ok(None);
    }

    let mut groups: std::collections::BTreeMap<usize, Vec<usize>> = std::collections::BTreeMap::new();
    for s in 0..n_scopes {
        groups.entry(find(&mut parent, s)).or_default().push(s);
    }
    if groups.len() <= 1 {
        return Ok(None);
    }

    let strict = strict_entries(d);
    let mut root_to_part: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
    let mut scope_masks: Vec<Vec<bool>> = Vec::with_capacity(groups.len());
    let mut col_masks: Vec<Vec<bool>> = Vec::with_capacity(groups.len());
    let mut ev_masks: Vec<Vec<bool>> = Vec::with_capacity(groups.len());
    let mut port_masks: Vec<Vec<bool>> = Vec::with_capacity(groups.len());
    let mut atom_lists: Vec<Vec<usize>> = Vec::with_capacity(groups.len());
    for (root, scopes) in groups {
        let idx = scope_masks.len();
        root_to_part.insert(root, idx);
        let mut sm = vec![false; n_scopes];
        for s in scopes {
            sm[s] = true;
        }
        scope_masks.push(sm);
        col_masks.push(vec![false; n_cols]);
        ev_masks.push(vec![false; n_ev]);
        port_masks.push(vec![false; n_port]);
        atom_lists.push(Vec::new());
    }
    for (j, _) in col_seen.iter().enumerate() {
        let Some(&idx) = root_to_part.get(&find(&mut parent, col_off + j)) else {
            return Ok(None);
        };
        col_masks[idx][j] = true;
    }
    for r in 0..n_ev {
        if ev_seen[r] {
            let Some(&idx) = root_to_part.get(&find(&mut parent, ev_off + r)) else {
                return Ok(None);
            };
            ev_masks[idx][r] = true;
        }
    }
    for r in 0..n_port {
        if port_seen[r] {
            let Some(&idx) = root_to_part.get(&find(&mut parent, port_off + r)) else {
                return Ok(None);
            };
            port_masks[idx][r] = true;
        }
    }
    for (a, atom) in d.atoms.iter().enumerate() {
        let Some(&idx) = root_to_part.get(&find(&mut parent, ev_off + atom.row)) else {
            return Ok(None);
        };
        atom_lists[idx].push(a);
    }

    // Measure each component's standalone incumbent wealth range `[hold_low_k, hold_high_k]`.
    let mut parts_raw = Vec::with_capacity(scope_masks.len());
    let mut sum_low = Q::zero();
    let mut sum_high = Q::zero();
    for idx in 0..scope_masks.len() {
        check_deadline()?;
        let scopes = eliminate::Index::keep(&scope_masks[idx]);
        let columns = eliminate::Index::keep(&col_masks[idx]);
        let rows = eliminate::Index::keep(&ev_masks[idx]);
        let resources = eliminate::Index::keep(&port_masks[idx]);
        let mut kept: Vec<FactoredScope> = Vec::with_capacity(scopes.old.len());
        for &s in &scopes.old {
            let (local_scope, lift) = eliminate::restrict(&d.scopes[s], &columns, &rows);
            if lift.is_some() {
                return Ok(None);
            }
            kept.push(local_scope);
        }
        let mut atoms = Vec::with_capacity(atom_lists[idx].len());
        for &a in &atom_lists[idx] {
            let mut atom = d.atoms[a].clone();
            atom.row = rows.new[atom.row];
            for test in &mut atom.tests {
                test.scope = scopes.new[test.scope];
            }
            atoms.push(atom);
        }
        let sub_hold = columns.select(hold);
        let sub_upper = columns.select(upper);
        let has_strict = columns.old.iter().any(|&j| strict[j]);
        let local_domain = FactoredDomain {
            free_wealth: Q::zero(),
            columns: columns.old.len(),
            bounds: rows.select(&d.bounds),
            scopes: kept,
            atoms,
        };
        let (hold_low, hold_high) = wealth_range(&local_domain, &sub_hold);
        sum_low = sum_low.add(&hold_low);
        sum_high = sum_high.add(&hold_high);
        parts_raw.push((
            scopes,
            columns,
            rows,
            resources,
            has_strict,
            local_domain,
            sub_hold,
            sub_upper,
            hold_low,
            hold_high,
        ));
    }

    let full_low = d.free_wealth.add(&sum_low);
    let full_high = d.free_wealth.add(&sum_high);
    if !full_low.is_positive() {
        return Ok(None);
    }

    // Build each component's standalone `FactoredProblem` with `free_wealth_k = full_low - hold_low_k`
    // and, whenever outside incumbent holdings vary (`other_hi > other_lo`), the exact 2-world
    // `[0, other_hi - other_lo]` bracket scope so `solve_component` optimizes directly against the
    // real full-portfolio wealth spread and its certified dual transfers verbatim to
    // `certify_compositional` without failing or falling back to `solve_master`.
    let mut parts = Vec::with_capacity(parts_raw.len());
    for (
        scopes,
        columns,
        rows,
        resources,
        has_strict,
        mut local_domain,
        sub_hold,
        sub_upper,
        hold_low,
        hold_high,
    ) in parts_raw
    {
        let other_lo = full_low.sub(&hold_low);
        let other_hi = full_high.sub(&hold_high);
        local_domain.free_wealth = other_lo.clone();
        let spread = other_hi.sub(&other_lo);
        if spread.is_positive() {
            local_domain.scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), spread],
                continuation: vec![Q::zero(), Q::zero()],
                legs: Vec::new(),
                terms: Vec::new(),
            });
        }
        let n = columns.old.len();
        let count = resources.old.len();
        let mut coefficients = Vec::new();
        for e in &p.portfolio_a.coefficients {
            if !port_masks[parts.len()][e.row] {
                continue;
            }
            let row = resources.new[e.row];
            if e.column >= n_cols {
                coefficients.push(SparseCoefficient {
                    row,
                    column: n + row,
                    value: Q::one(),
                });
            } else {
                coefficients.push(SparseCoefficient {
                    row,
                    column: columns.new[e.column],
                    value: e.value.clone(),
                });
            }
        }
        let sub = FactoredProblem {
            domain: local_domain.into(),
            portfolio_a: SparseMatrix {
                rows: count,
                columns: n + count,
                coefficients,
            }
            .into(),
            portfolio_b: resources
                .old
                .iter()
                .map(|&r| p.portfolio_b[r].clone())
                .collect::<Vec<_>>()
                .into(),
        };
        parts.push(Part {
            scopes,
            columns,
            rows,
            resources,
            has_strict,
            sub,
            hold: sub_hold,
            upper: sub_upper,
            hold_low,
            hold_high,
        });
    }
    Ok(Some((parts, full_low, full_high)))
}

/// Couple component marginal distributions `(support_k, law_k)` into one full-domain joint
/// distribution whose marginals on each component match `(support_k, law_k)` identically.
fn couple_parts(
    d: &FactoredDomain,
    parts: &[Part],
    marginals: &[(&[FactoredPoint], &[Q])],
) -> Result<(Vec<FactoredPoint>, Vec<Q>)> {
    struct Cursor<'a> {
        scopes: &'a [usize],
        points: &'a [FactoredPoint],
        masses: &'a [Q],
        pos: usize,
        end: Q,
    }
    let mut cursors: Vec<Cursor<'_>> = parts
        .iter()
        .zip(marginals)
        .map(|(part, &(points, masses))| Cursor {
            scopes: &part.scopes.old,
            points,
            masses,
            pos: 0,
            end: Q::zero(),
        })
        .collect();
    let mut point = seed(d);
    let mut start = Q::zero();
    let mut out_points = Vec::new();
    let mut out_masses = Vec::new();
    while q_lt(&start, &Q::one()) {
        check_deadline()?;
        let mut next_end = Q::one();
        for c in &mut cursors {
            if c.end == start {
                let atom = c
                    .points
                    .get(c.pos)
                    .ok_or_else(|| invalid("short component marginal support"))?;
                let mass = c
                    .masses
                    .get(c.pos)
                    .ok_or_else(|| invalid("short component marginal mass"))?;
                for (i, &s) in c.scopes.iter().enumerate() {
                    point.worlds[s] = atom.worlds[i];
                    point.fills[s].clone_from(&atom.fills[i]);
                }
                c.end = c.end.add(mass);
                c.pos += 1;
            }
            next_end = next_end.min(&c.end);
        }
        if !q_lt(&start, &next_end) {
            return Err(invalid("nonpositive coupled component mass"));
        }
        out_points.push(point.clone());
        out_masses.push(next_end.sub(&start));
        start = next_end;
    }
    if cursors
        .iter()
        .any(|c| c.end != Q::one() || c.pos != c.points.len())
    {
        return Err(invalid("excess component marginal mass"));
    }
    Ok((out_points, out_masses))
}

/// Exact $O(\text{nnz})$ weak-duality upper bound on $\max \{ c^\top x : A x \le b,\, 0 \le x \le u \}$.
/// For any $y \ge 0$ and any primal-feasible $x$:
///   $c^\top x = y^\top A x + (c - A^\top y)^\top x \le y^\top b + \sum_j \max(0, c_j - (A^\top y)_j)\, u_j$.
/// Every summand is outwardly rounded onto a shared $2^{-24}$ dyadic grid (`floor` on $A^\top y$,
/// `ceil` on $y$, $y^\top b$, and positive residuals) so every addition stays at bounded 24-bit
/// denominators with zero big-integer GCD blowup while preserving exact mathematical soundness,
/// including when `A` contains negative sell-credit entries.
fn fast_dual_upper(p: &FactoredProblem, c: &[Q], upper: &[Q]) -> Result<Q> {
    // classified(measured_machine): 2^-24 shared dyadic grid prevents rational denominator blowup across thousands of terms
    const GRID_BITS: u32 = 24;
    let grid = super::super::two_to(GRID_BITS);
    let floor_grid = |v: &Q| crate::qmath::q_floor_on_grid(v, &grid);
    let ceil_grid = |v: &Q| crate::qmath::q_floor_on_grid(&v.neg(), &grid).neg();

    let n = p.domain.columns;
    let m = p.portfolio_b.len();
    let mut best_row: Vec<Option<(usize, Q, Q)>> = vec![None; n];
    for e in &p.portfolio_a.coefficients {
        if e.column >= n || !e.value.is_positive() {
            continue;
        }
        let j = e.column;
        if !c[j].is_positive() {
            continue;
        }
        let r = e.row;
        if p.portfolio_b[r].is_negative() {
            continue;
        }
        let ratio = ceil_grid(&q_div(&c[j], &e.value)?);
        let cap = ratio.mul(&p.portfolio_b[r]);
        let box_cap = c[j].mul(&upper[j]);
        if !q_lt(&cap, &box_cap) {
            continue;
        }
        let replace = match &best_row[j] {
            None => true,
            Some((_, _, best_cap)) => q_lt(&cap, best_cap),
        };
        if replace {
            best_row[j] = Some((r, ratio, cap));
        }
    }
    let mut y = vec![Q::zero(); m];
    for choice in best_row.into_iter().flatten() {
        let (r, ratio, _) = choice;
        if q_lt(&y[r], &ratio) {
            y[r] = ratio;
        }
    }
    let mut aty_low = vec![Q::zero(); n];
    for e in &p.portfolio_a.coefficients {
        if e.column < n && !y[e.row].is_zero() {
            let term_low = floor_grid(&e.value.mul(&y[e.row]));
            aty_low[e.column] = aty_low[e.column].add(&term_low);
        }
    }
    let mut bound = Q::zero();
    for r in 0..m {
        if !y[r].is_zero() && !p.portfolio_b[r].is_zero() {
            bound = bound.add(&ceil_grid(&y[r].mul(&p.portfolio_b[r])));
        }
    }
    for j in 0..n {
        let residual = c[j].sub(&aty_low[j]);
        if residual.is_positive() && !upper[j].is_zero() {
            bound = bound.add(&ceil_grid(&residual.mul(&upper[j])));
        }
    }
    Ok(bound)
}

enum FixedGradient {
    Constant {
        grad_high: Vec<Q>,
        grad_low: Vec<Q>,
    },
    General {
        grad_high: Vec<Q>,
        hold_floor: Q,
    },
}

fn neg_u128_to_i128(mag: u128) -> Option<i128> {
    if mag == i128::MIN.unsigned_abs() {
        return Some(i128::MIN);
    }
    let Ok(val) = i128::try_from(mag) else {
        return None;
    };
    val.checked_neg()
}

/// Exact outward `(floor(v * 2^bits), ceil(v * 2^bits))` in `i128` with zero Euclidean GCD
/// (`PosQ::of`). Single-limb rationals execute in one hardware `u128` division with zero heap
/// allocations; wider rationals perform one `Mag::div_rem`. Returns `None` strictly if either
/// endpoint overflows `i128`.
fn fixed_bounds(v: &Q, bits: u32, grid: &exact::num::PosMag) -> Option<(i128, i128)> {
    use exact::num::Sign;
    let Q::Of { sign, size } = v else {
        return Some((0, 0));
    };
    let numer = size.numer().as_mag();
    let denom = size.denom().as_mag();
    let (q_u128, rem_nonzero) =
        if numer.limb_len() <= 1 && denom.limb_len() <= 1 && bits <= u64::BITS {
            let n = u128::from(numer.limb_at(0)) << bits;
            let d = u128::from(denom.limb_at(0));
            (n / d, !n.is_multiple_of(d))
        } else {
            let scaled = numer.mul(grid.as_mag());
            let div = scaled.div_rem(size.denom());
            let q = div.quot;
            // classified(wire_fact): an i128 holds two 64-bit limbs
            if q.limb_len() > 2 {
                return None;
            }
            let low = u128::from(q.limb_at(0));
            let high = if q.limb_len() > 1 {
                u128::from(q.limb_at(1))
            } else {
                0
            };
            ((high << u64::BITS) | low, !div.rem.is_zero())
        };
    match sign {
        Sign::Pos => {
            let hi_u = if rem_nonzero {
                q_u128.checked_add(1)?
            } else {
                q_u128
            };
            let Ok(lo) = i128::try_from(q_u128) else {
                return None;
            };
            let Ok(hi) = i128::try_from(hi_u) else {
                return None;
            };
            Some((lo, hi))
        }
        Sign::Neg => {
            let lo_mag = if rem_nonzero {
                q_u128.checked_add(1)?
            } else {
                q_u128
            };
            Some((neg_u128_to_i128(lo_mag)?, neg_u128_to_i128(q_u128)?))
        }
    }
}

fn fixed_to_q(v: i128, grid: &exact::num::PosMag) -> Q {
    use exact::num::{Mag, Sign};
    if v == 0 {
        return Q::zero();
    }
    let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
    Q::from_ratio(sign, Mag::from_u128(v.unsigned_abs()), grid.clone())
}

/// Outward-rounded run-length accumulation in fixed-width `i128` words on the `2^-bits` dyadic
/// grid covering `prefix_low`/`prefix_high`, `constant_wealth`, `flush_general`, and
/// `multi_scopes`. Zero big-int `Q` allocations execute inside the support loop; `i128 -> Q`
/// runs once per column at the end. Returns `Ok(None)` strictly on actual `i128` overflow.
fn component_linear_upper_fixed(
    part: &Part,
    worst: &WorstCase,
    full_low: &Q,
    full_high: &Q,
    bits: u32,
    grid: &exact::num::PosMag,
) -> Result<Option<FixedGradient>> {
    let up = |x: i128| -> Option<i128> { x.checked_neg()?.checked_shr(bits)?.checked_neg() };
    let down = |x: i128| -> Option<i128> { x.checked_shr(bits) };
    let sub_d = &part.sub.domain;
    let n = sub_d.columns;
    let t_len = worst.support.len();
    let mut prefix_low = Vec::with_capacity(worst.law.len() + 1);
    let mut prefix_high = Vec::with_capacity(worst.law.len() + 1);
    prefix_low.push(0i128);
    prefix_high.push(0i128);
    for (i, mass) in worst.law.iter().enumerate() {
        let Some((m_lo, m_hi)) = fixed_bounds(mass, bits, grid) else {
            return Ok(None);
        };
        let (Some(next_lo), Some(next_hi)) = (
            prefix_low[i].checked_add(m_lo),
            prefix_high[i].checked_add(m_hi),
        ) else {
            return Ok(None);
        };
        prefix_low.push(next_lo);
        prefix_high.push(next_hi);
    }
    let mut leg_cash: Vec<Vec<Vec<(i128, i128)>>> = Vec::with_capacity(sub_d.scopes.len());
    for scope in &sub_d.scopes {
        let mut s_legs = Vec::with_capacity(scope.legs.len());
        for leg in &scope.legs {
            let mut worlds = Vec::with_capacity(leg.cash.len());
            for c in &leg.cash {
                let Some(pair) = fixed_bounds(c, bits, grid) else {
                    return Ok(None);
                };
                worlds.push(pair);
            }
            s_legs.push(worlds);
        }
        leg_cash.push(s_legs);
    }
    let constant_wealth = full_low == full_high;
    let mut col_leg_count = vec![0usize; n];
    if !constant_wealth {
        for scope in &sub_d.scopes {
            for leg in &scope.legs {
                col_leg_count[leg.column] += 1;
            }
        }
    }
    struct RunLeg {
        scope: usize,
        leg: usize,
        column: usize,
        run_start: usize,
        world: usize,
        filled: bool,
    }
    let first_atom = &worst.support[0];
    let mut run_legs = Vec::new();
    let mut multi_scopes = Vec::new();
    for (s, scope) in sub_d.scopes.iter().enumerate() {
        let mut has_multi = false;
        for (i, leg) in scope.legs.iter().enumerate() {
            if constant_wealth || col_leg_count[leg.column] <= 1 {
                run_legs.push(RunLeg {
                    scope: s,
                    leg: i,
                    column: leg.column,
                    run_start: 0,
                    world: first_atom.worlds[s],
                    filled: first_atom.fills[s][i],
                });
            } else {
                has_multi = true;
            }
        }
        if has_multi {
            multi_scopes.push(s);
        }
    }
    let mut grad_high = vec![0i128; n];
    if constant_wealth {
        let mut grad_low = vec![0i128; n];
        let mut flush = |rl: &RunLeg, end: usize| -> Option<()> {
            if !rl.filled {
                return Some(());
            }
            let (c_lo, c_hi) = leg_cash[rl.scope][rl.leg][rl.world];
            if c_lo == 0 && c_hi == 0 {
                return Some(());
            }
            let w_lo = prefix_low[end].checked_sub(prefix_low[rl.run_start])?;
            let w_hi = prefix_high[end].checked_sub(prefix_high[rl.run_start])?;
            let hi_w = if c_hi > 0 { w_hi } else { w_lo };
            let lo_w = if c_lo >= 0 { w_lo } else { w_hi };
            let hi_term = up(c_hi.checked_mul(hi_w)?)?;
            let lo_term = down(c_lo.checked_mul(lo_w)?)?;
            grad_high[rl.column] = grad_high[rl.column].checked_add(hi_term)?;
            grad_low[rl.column] = grad_low[rl.column].checked_add(lo_term)?;
            Some(())
        };
        for (t, atom) in worst.support.iter().enumerate().skip(1) {
            check_deadline()?;
            for rl in &mut run_legs {
                let w = atom.worlds[rl.scope];
                let f = atom.fills[rl.scope][rl.leg];
                if f != rl.filled || (f && w != rl.world) {
                    if flush(rl, t).is_none() {
                        return Ok(None);
                    }
                    rl.run_start = t;
                    rl.world = w;
                    rl.filled = f;
                }
            }
        }
        for rl in &run_legs {
            if flush(rl, t_len).is_none() {
                return Ok(None);
            }
        }
        return Ok(Some(FixedGradient::Constant {
            grad_high: grad_high.into_iter().map(|v| fixed_to_q(v, grid)).collect(),
            grad_low: grad_low.into_iter().map(|v| fixed_to_q(v, grid)).collect(),
        }));
    }

    let Some((_, inverse_low_up)) = fixed_bounds(&q_div(&Q::one(), full_low)?, bits, grid) else {
        return Ok(None);
    };
    let Some((inverse_high_down, _)) = fixed_bounds(&q_div(&Q::one(), full_high)?, bits, grid) else {
        return Ok(None);
    };
    if inverse_low_up < 0 || inverse_high_down < 0 {
        return Ok(None);
    }
    let mut hold_bounds = Vec::with_capacity(n);
    for h in &part.hold {
        let Some(pair) = fixed_bounds(h, bits, grid) else {
            return Ok(None);
        };
        hold_bounds.push(pair);
    }
    let mut hold_floor = 0i128;
    let mut flush_general = |rl: &RunLeg, end: usize| -> Option<()> {
        if !rl.filled {
            return Some(());
        }
        let (c_lo, c_hi) = leg_cash[rl.scope][rl.leg][rl.world];
        if c_lo == 0 && c_hi == 0 {
            return Some(());
        }
        let w_lo = prefix_low[end].checked_sub(prefix_low[rl.run_start])?;
        let w_hi = prefix_high[end].checked_sub(prefix_high[rl.run_start])?;
        let (x_scale, x_mass) = if c_hi > 0 {
            (inverse_low_up, w_hi)
        } else {
            (inverse_high_down, w_lo)
        };
        let x_scaled = up(c_hi.checked_mul(x_scale)?)?;
        let x_term = up(x_scaled.checked_mul(x_mass)?)?;
        grad_high[rl.column] = grad_high[rl.column].checked_add(x_term)?;
        let (h_lo, h_hi) = hold_bounds[rl.column];
        if h_hi != 0 {
            let (h_scale, h_mass, held) = if c_lo >= 0 {
                (inverse_high_down, w_lo, h_lo)
            } else {
                (inverse_low_up, w_hi, h_hi)
            };
            let h_scaled = down(c_lo.checked_mul(h_scale)?)?;
            let h_weighted = down(h_scaled.checked_mul(h_mass)?)?;
            let h_term = down(h_weighted.checked_mul(held)?)?;
            hold_floor = hold_floor.checked_add(h_term)?;
        }
        Some(())
    };
    for (t, atom) in worst.support.iter().enumerate().skip(1) {
        check_deadline()?;
        for rl in &mut run_legs {
            let w = atom.worlds[rl.scope];
            let f = atom.fills[rl.scope][rl.leg];
            if f != rl.filled || (f && w != rl.world) {
                if flush_general(rl, t).is_none() {
                    return Ok(None);
                }
                rl.run_start = t;
                rl.world = w;
                rl.filled = f;
            }
        }
    }
    for rl in &run_legs {
        if flush_general(rl, t_len).is_none() {
            return Ok(None);
        }
    }
    if !multi_scopes.is_empty() {
        let mut net_lo = vec![0i128; n];
        let mut net_hi = vec![0i128; n];
        let mut seen = vec![false; n];
        let mut touched = Vec::new();
        for (t, atom) in worst.support.iter().enumerate() {
            let (Some(m_lo), Some(m_hi)) = (
                prefix_low[t + 1].checked_sub(prefix_low[t]),
                prefix_high[t + 1].checked_sub(prefix_high[t]),
            ) else {
                return Ok(None);
            };
            if m_lo == 0 && m_hi == 0 {
                continue;
            }
            check_deadline()?;
            for &s in &multi_scopes {
                let scope = &sub_d.scopes[s];
                for (i, leg) in scope.legs.iter().enumerate() {
                    if col_leg_count[leg.column] > 1 && atom.fills[s][i] {
                        let j = leg.column;
                        if !seen[j] {
                            seen[j] = true;
                            touched.push(j);
                        }
                        let (c_lo, c_hi) = leg_cash[s][i][atom.worlds[s]];
                        let (Some(next_lo), Some(next_hi)) = (
                            net_lo[j].checked_add(c_lo),
                            net_hi[j].checked_add(c_hi),
                        ) else {
                            return Ok(None);
                        };
                        net_lo[j] = next_lo;
                        net_hi[j] = next_hi;
                    }
                }
            }
            for j in touched.drain(..) {
                seen[j] = false;
                let v_lo = std::mem::take(&mut net_lo[j]);
                let v_hi = std::mem::take(&mut net_hi[j]);
                if v_lo == 0 && v_hi == 0 {
                    continue;
                }
                let (x_scale, x_mass) = if v_hi > 0 {
                    (inverse_low_up, m_hi)
                } else {
                    (inverse_high_down, m_lo)
                };
                let Some(x_term) = v_hi
                    .checked_mul(x_scale)
                    .and_then(up)
                    .and_then(|v| v.checked_mul(x_mass))
                    .and_then(up)
                else {
                    return Ok(None);
                };
                let Some(next_g) = grad_high[j].checked_add(x_term) else {
                    return Ok(None);
                };
                grad_high[j] = next_g;
                let (h_lo, h_hi) = hold_bounds[j];
                if h_hi != 0 {
                    let (h_scale, h_mass, held) = if v_lo >= 0 {
                        (inverse_high_down, m_lo, h_lo)
                    } else {
                        (inverse_low_up, m_hi, h_hi)
                    };
                    let Some(h_term) = v_lo
                        .checked_mul(h_scale)
                        .and_then(down)
                        .and_then(|v| v.checked_mul(h_mass))
                        .and_then(down)
                        .and_then(|v| v.checked_mul(held))
                        .and_then(down)
                    else {
                        return Ok(None);
                    };
                    let Some(next_h) = hold_floor.checked_add(h_term) else {
                        return Ok(None);
                    };
                    hold_floor = next_h;
                }
            }
        }
    }
    Ok(Some(FixedGradient::General {
        grad_high: grad_high.into_iter().map(|v| fixed_to_q(v, grid)).collect(),
        hold_floor: fixed_to_q(hold_floor, grid),
    }))
}

/// Sound linear upper bound on component `k`'s contribution to full-problem log growth under its
/// own feasible law `P_k = (worst.support, worst.law)`:
///   `E_{P_k}[Δ_k(x_k) / W(h)] <= sum_j x_j E_{P_k}[pos(c_j)/h_low + neg(c_j)/h_high]`
///                             `- sum_j h_j E_{P_k}[pos(c_j)/h_high + neg(c_j)/h_low]`.
/// Because `log(1 + sum_k Δ_k/W(h)) <= sum_k Δ_k/W(h)` for every sign of `Δ_k` and the product
/// law `⊗ P_k` is admissible in `K`, summing these bounds across all disjoint components yields a
/// mathematically exact global upper bound over every feasible portfolio of the full problem.
///
/// Computed in one cache-sequential run-length pass in fixed-width `i128` words on a `2^-40`
/// outward-rounded dyadic grid (falling back to exact `Q` run-length arithmetic strictly on
/// `i128` overflow), eliminating per-run and per-atom big-int `Q` / `PosQ::of` allocations.
fn component_linear_upper(
    part: &Part,
    worst: &WorstCase,
    full_low: &Q,
    full_high: &Q,
    goal: Goal,
) -> Result<Q> {
    if worst.support.is_empty() || worst.law.is_empty() {
        return trivial_component_upper(part, full_low);
    }
    // classified(measured_machine): 2^-40 outward dyadic grid keeps 23+ bits of i128 headroom while staying 256x tighter than 2^-16 slack
    const GRADIENT_GRID_BITS: u32 = 40;
    let grid = super::super::two_to(GRADIENT_GRID_BITS);
    if let Some(fixed) =
        component_linear_upper_fixed(part, worst, full_low, full_high, GRADIENT_GRID_BITS, &grid)?
    {
        return match fixed {
            FixedGradient::Constant { grad_high, grad_low } => {
                if grad_high
                    .iter()
                    .zip(&grad_low)
                    .zip(&part.hold)
                    .zip(&part.upper)
                    .all(|(((high, low), h), u)| {
                        (!high.is_positive() || h == u) && (!low.is_negative() || h.is_zero())
                    })
                {
                    return Ok(Q::zero());
                }
                let max_cash = match goal {
                    Goal::Publish => fast_dual_upper(&part.sub, &grad_high, &part.upper)?,
                    Goal::CloseGap => maximize(&part.sub, &grad_high, &part.upper)?.2,
                };
                let hold_cash = q_dot(&grad_low, &part.hold)?;
                let bound_cash = max_cash.sub(&hold_cash).max(&Q::zero());
                q_div(&bound_cash, full_low)
            }
            FixedGradient::General {
                grad_high,
                hold_floor,
            } => {
                let max_x = match goal {
                    Goal::Publish => fast_dual_upper(&part.sub, &grad_high, &part.upper)?,
                    Goal::CloseGap => maximize(&part.sub, &grad_high, &part.upper)?.2,
                };
                Ok(max_x.sub(&hold_floor).max(&Q::zero()))
            }
        };
    }
    let floor_grid = |v: &Q| crate::qmath::q_floor_on_grid(v, &grid);
    let ceil_grid = |v: &Q| crate::qmath::q_floor_on_grid(&v.neg(), &grid).neg();
    let sub_d = &part.sub.domain;
    let n = sub_d.columns;
    let t_len = worst.support.len();
    let mut prefix_low = Vec::with_capacity(worst.law.len() + 1);
    let mut prefix_high = Vec::with_capacity(worst.law.len() + 1);
    prefix_low.push(Q::zero());
    prefix_high.push(Q::zero());
    for (i, mass) in worst.law.iter().enumerate() {
        prefix_low.push(prefix_low[i].add(&floor_grid(mass)));
        prefix_high.push(prefix_high[i].add(&ceil_grid(mass)));
    }
    let constant_wealth = full_low == full_high;
    let mut col_leg_count = vec![0usize; n];
    if !constant_wealth {
        for scope in &sub_d.scopes {
            for leg in &scope.legs {
                col_leg_count[leg.column] += 1;
            }
        }
    }
    struct RunLeg {
        scope: usize,
        leg: usize,
        column: usize,
        run_start: usize,
        world: usize,
        filled: bool,
    }
    let first_atom = &worst.support[0];
    let mut run_legs = Vec::new();
    let mut multi_scopes = Vec::new();
    for (s, scope) in sub_d.scopes.iter().enumerate() {
        let mut has_multi = false;
        for (i, leg) in scope.legs.iter().enumerate() {
            if constant_wealth || col_leg_count[leg.column] <= 1 {
                run_legs.push(RunLeg {
                    scope: s,
                    leg: i,
                    column: leg.column,
                    run_start: 0,
                    world: first_atom.worlds[s],
                    filled: first_atom.fills[s][i],
                });
            } else {
                has_multi = true;
            }
        }
        if has_multi {
            multi_scopes.push(s);
        }
    }
    let mut grad_high = vec![Q::zero(); n];
    if constant_wealth {
        let mut grad_low = vec![Q::zero(); n];
        let mut flush = |rl: &RunLeg, end: usize| {
            if !rl.filled {
                return;
            }
            let cash = &sub_d.scopes[rl.scope].legs[rl.leg].cash[rl.world];
            if cash.is_zero() {
                return;
            }
            let weight_low = prefix_low[end].sub(&prefix_low[rl.run_start]);
            let weight_high = prefix_high[end].sub(&prefix_high[rl.run_start]);
            let (for_high, for_low) = if cash.is_positive() {
                (&weight_high, &weight_low)
            } else {
                (&weight_low, &weight_high)
            };
            grad_high[rl.column] = grad_high[rl.column].add(&ceil_grid(&cash.mul(for_high)));
            grad_low[rl.column] = grad_low[rl.column].add(&floor_grid(&cash.mul(for_low)));
        };
        for (t, atom) in worst.support.iter().enumerate().skip(1) {
            check_deadline()?;
            for rl in &mut run_legs {
                let w = atom.worlds[rl.scope];
                let f = atom.fills[rl.scope][rl.leg];
                if f != rl.filled || (f && w != rl.world) {
                    flush(rl, t);
                    rl.run_start = t;
                    rl.world = w;
                    rl.filled = f;
                }
            }
        }
        for rl in &run_legs {
            flush(rl, t_len);
        }
        if grad_high
            .iter()
            .zip(&grad_low)
            .zip(&part.hold)
            .zip(&part.upper)
            .all(|(((high, low), h), u)| (!high.is_positive() || h == u) && (!low.is_negative() || h.is_zero()))
        {
            return Ok(Q::zero());
        }
        let max_cash = match goal {
            Goal::Publish => fast_dual_upper(&part.sub, &grad_high, &part.upper)?,
            Goal::CloseGap => maximize(&part.sub, &grad_high, &part.upper)?.2,
        };
        let hold_cash = q_dot(&grad_low, &part.hold)?;
        let bound_cash = max_cash.sub(&hold_cash).max(&Q::zero());
        return q_div(&bound_cash, full_low);
    }

    let inverse_low_up = ceil_grid(&q_div(&Q::one(), full_low)?);
    let inverse_high_down = floor_grid(&q_div(&Q::one(), full_high)?);
    let mut hold_floor = Q::zero();
    let mut flush_general = |rl: &RunLeg, end: usize| {
        if !rl.filled {
            return;
        }
        let cash = &sub_d.scopes[rl.scope].legs[rl.leg].cash[rl.world];
        if cash.is_zero() {
            return;
        }
        let weight_low = prefix_low[end].sub(&prefix_low[rl.run_start]);
        let weight_high = prefix_high[end].sub(&prefix_high[rl.run_start]);
        let pos = cash.is_positive();
        let (mass_for_high, mass_for_low) = if pos {
            (&weight_high, &weight_low)
        } else {
            (&weight_low, &weight_high)
        };
        let x_scale = if pos { &inverse_low_up } else { &inverse_high_down };
        let x_term = ceil_grid(&cash.mul(x_scale)).mul(mass_for_high);
        grad_high[rl.column] = grad_high[rl.column].add(&ceil_grid(&x_term));
        if !part.hold[rl.column].is_zero() {
            let h_scale = if pos { &inverse_high_down } else { &inverse_low_up };
            let h_term = floor_grid(&cash.mul(h_scale))
                .mul(mass_for_low)
                .mul(&part.hold[rl.column]);
            hold_floor = hold_floor.add(&floor_grid(&h_term));
        }
    };
    for (t, atom) in worst.support.iter().enumerate().skip(1) {
        check_deadline()?;
        for rl in &mut run_legs {
            let w = atom.worlds[rl.scope];
            let f = atom.fills[rl.scope][rl.leg];
            if f != rl.filled || (f && w != rl.world) {
                flush_general(rl, t);
                rl.run_start = t;
                rl.world = w;
                rl.filled = f;
            }
        }
    }
    for rl in &run_legs {
        flush_general(rl, t_len);
    }
    if !multi_scopes.is_empty() {
        let mut net = vec![Q::zero(); n];
        let mut touched = Vec::new();
        for (atom, mass) in worst.support.iter().zip(&worst.law) {
            if mass.is_zero() {
                continue;
            }
            check_deadline()?;
            let mass_low = floor_grid(mass);
            let mass_high = ceil_grid(mass);
            for &s in &multi_scopes {
                let scope = &sub_d.scopes[s];
                for (i, leg) in scope.legs.iter().enumerate() {
                    if col_leg_count[leg.column] > 1 && atom.fills[s][i] {
                        if net[leg.column].is_zero() {
                            touched.push(leg.column);
                        }
                        net[leg.column] = net[leg.column].add(&leg.cash[atom.worlds[s]]);
                    }
                }
            }
            for j in touched.drain(..) {
                let value = std::mem::replace(&mut net[j], Q::zero());
                if value.is_zero() {
                    continue;
                }
                let pos = value.is_positive();
                let (mass_for_high, mass_for_low) = if pos {
                    (&mass_high, &mass_low)
                } else {
                    (&mass_low, &mass_high)
                };
                let x_scale = if pos { &inverse_low_up } else { &inverse_high_down };
                let x_term = ceil_grid(&value.mul(x_scale)).mul(mass_for_high);
                grad_high[j] = grad_high[j].add(&ceil_grid(&x_term));
                if !part.hold[j].is_zero() {
                    let h_scale = if pos { &inverse_high_down } else { &inverse_low_up };
                    let h_term = floor_grid(&value.mul(h_scale))
                        .mul(mass_for_low)
                        .mul(&part.hold[j]);
                    hold_floor = hold_floor.add(&floor_grid(&h_term));
                }
            }
        }
    }
    let max_x = match goal {
        Goal::Publish => fast_dual_upper(&part.sub, &grad_high, &part.upper)?,
        Goal::CloseGap => maximize(&part.sub, &grad_high, &part.upper)?.2,
    };
    Ok(max_x.sub(&hold_floor).max(&Q::zero()))
}

/// The same bound with every sum exact: the reference the outward-rounded bound is held to.
#[cfg(test)]
fn component_linear_upper_exact(
    part: &Part,
    worst: &WorstCase,
    full_low: &Q,
    full_high: &Q,
    goal: Goal,
) -> Result<Q> {
    let sub_d = &part.sub.domain;
    let n = sub_d.columns;
    if full_low == full_high {
        // Common-uniform coupled supports repeat each scope's local outcome across
        // other scopes' breakpoints. Sum probability mass via prefix sums once per run
        // in cash units, and divide by the constant incumbent wealth once at the end.
        let mut prefix = Vec::with_capacity(worst.law.len() + 1);
        prefix.push(Q::zero());
        for (i, mass) in worst.law.iter().enumerate() {
            prefix.push(prefix[i].add(mass));
        }
        let mut cash_grad = vec![Q::zero(); n];
        for (s, scope) in sub_d.scopes.iter().enumerate() {
            check_deadline()?;
            for (i, leg) in scope.legs.iter().enumerate() {
                let mut start = 0;
                while start < worst.support.len() {
                    let point = &worst.support[start];
                    let world = point.worlds[s];
                    let filled = point.fills[s][i];
                    let mut end = start + 1;
                    while end < worst.support.len()
                        && worst.support[end].fills[s][i] == filled
                        && (!filled || worst.support[end].worlds[s] == world)
                    {
                        end += 1;
                    }
                    if filled && !leg.cash[world].is_zero() {
                        let weight = prefix[end].sub(&prefix[start]);
                        if !weight.is_zero() {
                            let g = &mut cash_grad[leg.column];
                            *g = if weight == Q::one() {
                                g.add(&leg.cash[world])
                            } else {
                                g.add(&leg.cash[world].mul(&weight))
                            };
                        }
                    }
                    start = end;
                }
            }
        }
        if cash_grad
            .iter()
            .zip(&part.hold)
            .zip(&part.upper)
            .all(|((g, h), u)| (!g.is_positive() || h == u) && (!g.is_negative() || h.is_zero()))
        {
            return Ok(Q::zero());
        }
        let max_cash = match goal {
            Goal::Publish => fast_dual_upper(&part.sub, &cash_grad, &part.upper)?,
            Goal::CloseGap => maximize(&part.sub, &cash_grad, &part.upper)?.2,
        };
        let hold_cash = q_dot(&cash_grad, &part.hold)?;
        let bound_cash = max_cash.sub(&hold_cash).max(&Q::zero());
        return q_div(&bound_cash, full_low);
    }
    let mut grad_x = vec![Q::zero(); n];
    let mut hold_floor = Q::zero();
    for (atom, mass) in worst.support.iter().zip(&worst.law) {
        if mass.is_zero() {
            continue;
        }
        let mut net = vec![Q::zero(); n];
        for (s, scope) in sub_d.scopes.iter().enumerate() {
            for (i, leg) in scope.legs.iter().enumerate() {
                if atom.fills[s][i] {
                    net[leg.column] = net[leg.column].add(&leg.cash[atom.worlds[s]]);
                }
            }
        }
        for j in 0..n {
            if net[j].is_zero() {
                continue;
            }
            let pos = net[j].is_positive();
            let x_denom = if pos { full_low } else { full_high };
            let x_term = q_div(&net[j], x_denom)?.mul(mass);
            grad_x[j] = grad_x[j].add(&x_term);
            if !part.hold[j].is_zero() {
                let h_denom = if pos { full_high } else { full_low };
                let h_term = q_div(&net[j], h_denom)?.mul(mass).mul(&part.hold[j]);
                hold_floor = hold_floor.add(&h_term);
            }
        }
    }
    let max_x = match goal {
        Goal::Publish => fast_dual_upper(&part.sub, &grad_x, &part.upper)?,
        Goal::CloseGap => maximize(&part.sub, &grad_x, &part.upper)?.2,
    };
    Ok(max_x.sub(&hold_floor).max(&Q::zero()))
}

/// Sound O(|legs|) upper bound on an unfinished straggler component's maximum possible log-growth
/// contribution when fast disjoint winners preempt it on live `Goal::Publish`:
/// `log(1 + Δ_k / W) <= max_w Δ_k^+ / full_low`, computed without running any LP or simplex pivot.
fn trivial_component_upper(part: &Part, full_low: &Q) -> Result<Q> {
    let sub = &part.sub.domain;
    let n = sub.columns;
    let mut max_pos = vec![Q::zero(); n];
    let mut max_neg = vec![Q::zero(); n];
    for scope in &sub.scopes {
        for leg in &scope.legs {
            let mut best_pos = Q::zero();
            let mut worst_neg = Q::zero();
            for c in &leg.cash {
                if q_lt(&best_pos, c) {
                    best_pos = c.clone();
                }
                if q_lt(c, &worst_neg) {
                    worst_neg = c.clone();
                }
            }
            max_pos[leg.column] = max_pos[leg.column].add(&best_pos);
            max_neg[leg.column] = max_neg[leg.column].add(&worst_neg.neg());
        }
    }
    let mut cash_cap = Q::zero();
    for j in 0..n {
        let up = part.upper[j].sub(&part.hold[j]);
        if up.is_positive() && max_pos[j].is_positive() {
            cash_cap = cash_cap.add(&max_pos[j].mul(&up));
        }
        if part.hold[j].is_positive() && max_neg[j].is_positive() {
            cash_cap = cash_cap.add(&max_neg[j].mul(&part.hold[j]));
        }
    }
    q_div(&cash_cap, full_low)
}

struct LiftCtx<'a> {
    problem: &'a FactoredProblem,
    hold: &'a [Q],
    terms: u64,
    parts: &'a [Part],
    solved: &'a [(WorstCase, Allocation)],
    full_upper: &'a Q,
}

/// Exact `[delta_min, delta_max]` range of component `k`'s cash increment
/// `Δ_k(ω_k, f_k) = W_k(units; ω_k, f_k) - W_k(hold; ω_k, f_k)` over all admissible
/// worlds and fill subsets of `domain`.
fn component_delta_range(domain: &FactoredDomain, units: &[Q], hold: &[Q]) -> (Q, Q) {
    let mut total_min = Q::zero();
    let mut total_max = Q::zero();
    for scope in &domain.scopes {
        if scope.worlds == 0 {
            continue;
        }
        let mut scope_min: Option<Q> = None;
        let mut scope_max: Option<Q> = None;
        for w in 0..scope.worlds {
            let mut w_min = Q::zero();
            let mut w_max = Q::zero();
            for leg in &scope.legs {
                let dx = units[leg.column].sub(&hold[leg.column]);
                if dx.is_zero() {
                    continue;
                }
                let contrib = leg.cash[w].mul(&dx);
                if contrib.is_negative() {
                    w_min = w_min.add(&contrib);
                } else if contrib.is_positive() {
                    w_max = w_max.add(&contrib);
                }
            }
            scope_min = Some(match scope_min {
                Some(prev) => prev.min(&w_min),
                None => w_min,
            });
            scope_max = Some(match scope_max {
                Some(prev) => prev.max(&w_max),
                None => w_max,
            });
        }
        if let Some(m) = scope_min {
            total_min = total_min.add(&m);
        }
        if let Some(m) = scope_max {
            total_max = total_max.add(&m);
        }
    }
    (total_min, total_max)
}

/// Construct the 2-world bracketed domain `D_br` for component `part`:
/// adds one unconstrained 2-world scope with `base = [0, other_hi - other_lo]` so
/// `#![no_std] exact::factored::same_law_lower(&D_br, units, hold, dual)` evaluates
/// `min_{B in {other_lo, other_hi}} log((W_k(x_k) + B) / (W_k(h_k) + B))` pointwise inside
/// `E_{P_k}[·]`, discharging the exact hypothesis of Lean 4's
/// `SemArb.FactorCertificates.telescoping_additive_log_growth` with zero edits to `rust/exact`.
fn bracketed_component_domain(part: &Part, other_lo: &Q, other_hi: &Q) -> FactoredDomain {
    let sub = &part.sub.domain;
    let mut scopes = sub.scopes[..part.scopes.old.len()].to_vec();
    let spread = other_hi.sub(other_lo);
    if spread.is_positive() {
        scopes.push(FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), spread],
            continuation: vec![Q::zero(), Q::zero()],
            legs: Vec::new(),
            terms: Vec::new(),
        });
    }
    FactoredDomain {
        free_wealth: other_lo.clone(),
        columns: sub.columns,
        bounds: sub.bounds.clone(),
        scopes,
        atoms: sub.atoms.clone(),
    }
}

/// Refine a sorted secant breakpoint grid once by inserting the midpoint of every interval
/// (`CONSTITUTION.md §V.3` refinement-on-failure).
fn refine_breakpoints(knots: &[Q], floor_grid: &impl Fn(&Q) -> Q) -> Vec<Q> {
    let two = Q::from_u64(2);
    let mut out = Vec::with_capacity(knots.len() * 2);
    for pair in knots.windows(2) {
        out.push(pair[0].clone());
        if let Ok(mid) = q_div(&pair[0].add(&pair[1]), &two) {
            let snapped = floor_grid(&mid);
            if q_lt(&pair[0], &snapped) && q_lt(&snapped, &pair[1]) {
                out.push(snapped);
            }
        }
    }
    if let Some(last) = knots.last() {
        out.push(last.clone());
    }
    out.sort_by(crate::qmath::q_cmp);
    out.dedup();
    out
}

/// Compositional additive certification for disjoint Milestone B winners backed by machine-checked
/// `SemArb.FactorCertificates.telescoping_additive_log_growth` (zero runtime `couple_parts`
/// Cartesian law products; zero cross-component independence assumption; falls back cleanly to
/// `certify_lifted` / `solve_master` whenever joint search or tighter gap closure is needed).
fn certify_compositional(
    ctx: &LiftCtx<'_>,
    active_parts: &[bool],
) -> Result<Option<(WorstCase, Allocation)>> {
    let solved_refs: Vec<Option<&(WorstCase, Allocation)>> =
        ctx.solved.iter().map(Some).collect();
    certify_compositional_subset(
        ctx.problem,
        ctx.hold,
        ctx.terms,
        ctx.parts,
        &solved_refs,
        ctx.full_upper,
        active_parts,
    )
}

#[allow(clippy::too_many_arguments)]
fn certify_compositional_subset(
    p: &FactoredProblem,
    hold: &[Q],
    terms: u64,
    parts: &[Part],
    solved: &[Option<&(WorstCase, Allocation)>],
    full_upper: &Q,
    active_parts: &[bool],
) -> Result<Option<(WorstCase, Allocation)>> {
    let d = &p.domain;

    let mut units = hold.to_vec();
    let mut prices = vec![Q::zero(); p.portfolio_b.len()];
    let mut dual_rows = vec![Q::zero(); d.bounds.len()];
    let mut rounds = 0usize;
    let mut generated = 0usize;

    for (k, (part, entry)) in parts.iter().zip(solved).enumerate() {
        let Some((_, alloc)) = entry else {
            if active_parts[k] {
                return Ok(None);
            }
            continue;
        };
        rounds += alloc.rounds;
        generated += alloc.generated;
        if active_parts[k] {
            for (&orig, val) in part.columns.old.iter().zip(&alloc.units) {
                units[orig] = val.clone();
            }
            for (&orig, price) in part.resources.old.iter().zip(&alloc.prices) {
                prices[orig] = price.clone();
            }
        }
    }
    if units == hold {
        return Ok(None);
    }

    let primal = hold_point(p, &units)?;
    if verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal)).is_err() {
        return Ok(None);
    }
    let (x_low, x_high) = wealth_range(d, &units);
    if !x_low.is_positive() {
        return Ok(None);
    }
    let (h_low, h_high) = wealth_range(d, hold);
    if !h_low.is_positive() {
        return Ok(None);
    }

    // classified(measured_machine): 2^-40 shared dyadic grid for compositional dual coordinates
    const COMP_GRID_BITS: u32 = 40;
    let grid = super::super::two_to(COMP_GRID_BITS);
    let floor_grid = |v: &Q| crate::qmath::q_floor_on_grid(v, &grid);
    let ceil_grid = |v: &Q| crate::qmath::q_floor_on_grid(&v.neg(), &grid).neg();
    let two = Q::from_u64(2);

    let mut run_lo = h_low.clone();
    let mut run_hi = h_high.clone();
    let mut total_gain = Q::zero();

    for (k, (part, entry)) in parts.iter().zip(solved).enumerate() {
        if !active_parts[k] {
            continue;
        }
        let Some((_, alloc)) = entry else {
            return Ok(None);
        };
        check_deadline()?;
        let (delta_min, delta_max) = component_delta_range(&part.sub.domain, &alloc.units, &part.hold);
        let next_lo = run_lo.add(&delta_min);
        let next_hi = run_hi.add(&delta_max);
        if !next_lo.is_positive() {
            return Ok(None);
        }
        let other_lo = run_lo.sub(&part.hold_low);
        let other_hi = run_hi.sub(&part.hold_high);
        if q_lt(&other_hi, &other_lo) {
            return Ok(None);
        }
        let bracketed = bracketed_component_domain(part, &other_lo, &other_hi);
        let (bx_lo, bx_hi) = wealth_range(&bracketed, &alloc.units);
        let (bh_lo, bh_hi) = wealth_range(&bracketed, &part.hold);
        if !bx_lo.is_positive() || !bh_lo.is_positive() {
            return Ok(None);
        }
        let raw_lo = bx_lo.min(&bh_lo);
        let raw_hi = bx_hi.max(&bh_hi);
        let lo_floor = floor_grid(&raw_lo);
        let lo = if lo_floor.is_positive() { lo_floor } else { raw_lo };
        let hi_raw = if lo == raw_hi { lo.add(&lo) } else { raw_hi };
        let hi = ceil_grid(&hi_raw);
        let mut knots = vec![lo.clone(), hi.clone()];
        let mid = q_div(&lo.add(&hi), &two)?;
        for knot in [mid, bx_lo, bx_hi, bh_lo.clone(), bh_hi.clone()]
            .into_iter()
            .chain(alloc.worst.dual.breakpoints.iter().cloned())
        {
            let snapped = floor_grid(&knot);
            if q_lt(&lo, &snapped) && q_lt(&snapped, &hi) {
                knots.push(snapped);
            }
        }
        knots.sort_by(crate::qmath::q_cmp);
        knots.dedup();

        let eval_part = |rows: &[Q], bp: &[Q]| -> Result<Q> {
            let dual = FactoredDual {
                normalization: Q::zero(),
                rows: rows.to_vec(),
                breakpoints: bp.to_vec(),
                log_terms: terms,
            };
            let mesh = verdict_to_result(same_law_lower(&bracketed, &alloc.units, &part.hold, &dual))?;
            if mesh.is_positive() {
                Ok(mesh)
            } else {
                let ep = direction::endpoint_floor(&bracketed, &alloc.units, &part.hold, rows)?;
                Ok(mesh.max(&ep))
            }
        };

        // Fast path 0: When `bracketed` matches `part.sub.domain` (exact for any single-winner
        // component because `partition()` already attaches the external `[0, other_hi - other_lo]`
        // bracket scope), test `alloc.worst.dual` verbatim with zero grid-rounding loss first.
        let mut best_rows = alloc.worst.dual.rows.clone();
        let mut best_gain = if bracketed == *part.sub.domain {
            let mesh = verdict_to_result(same_law_lower(
                &bracketed,
                &alloc.units,
                &part.hold,
                &alloc.worst.dual,
            ))?;
            if mesh.is_positive() {
                mesh
            } else {
                let ep = direction::endpoint_floor(
                    &bracketed,
                    &alloc.units,
                    &part.hold,
                    &alloc.worst.dual.rows,
                )?;
                mesh.max(&ep)
            }
        } else {
            Q::zero()
        };

        // Exact optimal bracket dual LP over `[bh_lo, bh_hi]`: solves for the globally optimal
        // nonnegative dual `y*` maximizing exact concave log-growth over the widened combined
        // wealth bracket in one tiny active-scope LP, then verifies via `#![no_std]` `same_law_lower`.
        if !best_gain.is_positive() {
            if let Some(opt_rows) = direction::optimal_scaled_dual(
                &bracketed,
                &alloc.units,
                &part.hold,
                &bh_lo,
                &bh_hi,
                &lo,
                &hi,
            )? {
                let snapped_opt: Vec<Q> = opt_rows
                    .iter()
                    .map(|r| if r.is_zero() { Q::zero() } else { floor_grid(r) })
                    .collect();
                let g_snap = eval_part(&snapped_opt, &knots)?;
                if q_lt(&best_gain, &g_snap) {
                    best_gain = g_snap;
                    best_rows = snapped_opt;
                }
                if !best_gain.is_positive() {
                    let g_exact = eval_part(&opt_rows, &knots)?;
                    if q_lt(&best_gain, &g_exact) {
                        best_gain = g_exact;
                        best_rows = opt_rows;
                    }
                }
                if !best_gain.is_positive() {
                    let refined_knots = refine_breakpoints(&knots, &floor_grid);
                    let g_ref = eval_part(&best_rows, &refined_knots)?;
                    if q_lt(&best_gain, &g_ref) {
                        best_gain = g_ref;
                    }
                }
            }
        }

        if !best_gain.is_positive() {
            let base_rows: Vec<Q> = alloc
                .worst
                .dual
                .rows
                .iter()
                .map(|r| if r.is_zero() { Q::zero() } else { floor_grid(r) })
                .collect();
            let g_base = eval_part(&base_rows, &knots)?;
            if q_lt(&best_gain, &g_base) {
                best_gain = g_base;
                best_rows = base_rows.clone();
            }
            if !best_gain.is_positive() {
                let refined_knots = refine_breakpoints(&knots, &floor_grid);
                let g_ref = eval_part(&best_rows, &refined_knots)?;
                if q_lt(&best_gain, &g_ref) {
                    best_gain = g_ref;
                }
            }
        }
        if !best_gain.is_positive() {
            return Ok(None);
        }
        total_gain = total_gain.add(&best_gain);
        for (&orig, row_price) in part.rows.old.iter().zip(&best_rows) {
            dual_rows[orig] = row_price.clone();
        }
        run_lo = next_lo;
        run_hi = next_hi;
    }

    if !total_gain.is_positive() || q_lt(full_upper, &total_gain) {
        return Ok(None);
    }

    let Opt::Some { value: h_low_log } = exact::logarithm::log_interval(&h_low, terms) else {
        return Ok(None);
    };
    let Opt::Some { value: h_high_log } = exact::logarithm::log_interval(&h_high, terms) else {
        return Ok(None);
    };
    let Opt::Some { value: x_high_log } = exact::logarithm::log_interval(&x_high, terms) else {
        return Ok(None);
    };
    let chosen_lower = h_low_log.lower.add(&total_gain);
    let chosen_upper = h_high_log.upper.add(full_upper).min(&x_high_log.upper);
    if q_lt(&chosen_upper, &chosen_lower) {
        return Ok(None);
    }

    let x_end = if x_low == x_high { x_low.add(&x_low) } else { x_high.clone() };
    let h_end = if h_low == h_high { h_low.add(&h_low) } else { h_high.clone() };
    let worst = WorstCase {
        lower: exact::factored::CheckedFactored {
            lower: chosen_lower,
            wealth_min: x_low.clone(),
            wealth_max: x_high,
        },
        upper: chosen_upper,
        dual: FactoredDual {
            normalization: Q::zero(),
            rows: dual_rows,
            breakpoints: vec![x_low, x_end],
            log_terms: terms,
        },
        support: Vec::new(),
        law: Vec::new(),
    };
    let incumbent = WorstCase {
        lower: exact::factored::CheckedFactored {
            lower: h_low_log.lower,
            wealth_min: h_low.clone(),
            wealth_max: h_high,
        },
        upper: h_high_log.upper,
        dual: FactoredDual {
            normalization: Q::zero(),
            rows: vec![Q::zero(); d.bounds.len()],
            breakpoints: vec![h_low, h_end],
            log_terms: terms,
        },
        support: Vec::new(),
        law: Vec::new(),
    };

    Ok(Some((
        incumbent,
        Allocation {
            units,
            worst,
            gain: total_gain,
            upper: full_upper.clone(),
            prices,
            rounds,
            generated,
        },
    )))
}

/// Certify candidate `units` (built from a subset of winning disjoint components) directly on the
/// full original `FactoredProblem` through the `#![no_std]` exact kernel.
fn certify_lifted(
    ctx: &LiftCtx<'_>,
    active_parts: &[bool],
) -> Result<Option<(WorstCase, Allocation)>> {
    let p = ctx.problem;
    let d = &p.domain;
    let hold = ctx.hold;
    let terms = ctx.terms;
    let parts = ctx.parts;
    let solved = ctx.solved;
    let full_upper = ctx.full_upper;
    let mut units = hold.to_vec();
    let mut prices = vec![Q::zero(); p.portfolio_b.len()];
    let mut dual_rows = vec![Q::zero(); d.bounds.len()];
    let mut rounds = 0usize;
    let mut generated = 0usize;

    for (k, (part, (_, alloc))) in parts.iter().zip(solved).enumerate() {
        rounds += alloc.rounds;
        generated += alloc.generated;
        if active_parts[k] {
            for (&orig, val) in part.columns.old.iter().zip(&alloc.units) {
                units[orig] = val.clone();
            }
            for (&orig, price) in part.resources.old.iter().zip(&alloc.prices) {
                prices[orig] = price.clone();
            }
            for (&orig, row_price) in part.rows.old.iter().zip(&alloc.worst.dual.rows) {
                dual_rows[orig] = row_price.clone();
            }
        }
    }
    if units == hold {
        return Ok(None);
    }

    let primal = hold_point(p, &units)?;
    if verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal)).is_err() {
        return Ok(None);
    }
    let (x_low, x_high) = wealth_range(d, &units);
    if !x_low.is_positive() {
        return Ok(None);
    }
    let (h_low, h_high) = wealth_range(d, hold);

    // Couple the winning components' worst-case laws with the remaining components' incumbent laws.
    let mut worst_margs: Vec<(&[FactoredPoint], &[Q])> = Vec::with_capacity(parts.len());
    let mut inc_margs: Vec<(&[FactoredPoint], &[Q])> = Vec::with_capacity(parts.len());
    for (k, (inc, alloc)) in solved.iter().enumerate() {
        if active_parts[k] {
            worst_margs.push((&alloc.worst.support, &alloc.worst.law));
        } else {
            worst_margs.push((&inc.support, &inc.law));
        }
        inc_margs.push((&inc.support, &inc.law));
    }
    let (worst_support, worst_law) = couple_parts(d, parts, &worst_margs)?;
    let (inc_support, inc_law) = couple_parts(d, parts, &inc_margs)?;

    // Build sorted strictly increasing secant breakpoints covering both `[x_low, x_high]` and
    // `[h_low, h_high]`, including interior knots from the winning components' duals.
    let lo = x_low.min(&h_low);
    let raw_hi = x_high.max(&h_high);
    let hi = if lo == raw_hi { lo.add(&lo) } else { raw_hi };
    let two = Q::from_u64(2);
    let mid = q_div(&lo.add(&hi), &two)?;
    // A dual is a certificate the exact kernel verifies whole: it recomputes the bound from
    // whatever rows and covering breakpoints it is given. The winning components' prices and
    // wealth ends carry unrelated denominators, which every kernel sum would then inherit, so
    // the certificate is stated on one dyadic grid. The ends still cover `[lo, hi]` (the lower
    // rounded down while it stays positive, the upper rounded up) and every row stays
    // nonnegative. A rounded certificate that proves less is refused like any other.
    // classified(measured_machine): 2^-40 shared dyadic grid for a lifted certificate's rows and breakpoints
    const CERTIFICATE_GRID_BITS: u32 = 40;
    let grid = super::super::two_to(CERTIFICATE_GRID_BITS);
    let floor_grid = |v: &Q| crate::qmath::q_floor_on_grid(v, &grid);
    let ceil_grid = |v: &Q| crate::qmath::q_floor_on_grid(&v.neg(), &grid).neg();
    let lo_floor = floor_grid(&lo);
    let lo = if lo_floor.is_positive() { lo_floor } else { lo };
    let hi = ceil_grid(&hi);
    for row in &mut dual_rows {
        if !row.is_zero() {
            *row = floor_grid(row);
        }
    }
    let mut knots = vec![lo.clone(), hi.clone()];
    let mut interior = vec![mid, x_low, x_high, h_low.clone(), h_high.clone()];
    for (k, (_, alloc)) in solved.iter().enumerate() {
        if active_parts[k] {
            interior.extend(alloc.worst.dual.breakpoints.iter().cloned());
        }
    }
    for knot in &interior {
        let knot = floor_grid(knot);
        if q_lt(&lo, &knot) && q_lt(&knot, &hi) {
            knots.push(knot);
        }
    }
    knots.sort_by(crate::qmath::q_cmp);
    knots.dedup();
    let eval_dual = |dual: &FactoredDual| -> Result<Q> {
        let mesh = verdict_to_result(same_law_lower(d, &units, hold, dual))?;
        if mesh.is_positive() {
            Ok(mesh)
        } else {
            let ep = direction::endpoint_floor(d, &units, hold, &dual.rows)?;
            Ok(mesh.max(&ep))
        }
    };
    let mut dual = FactoredDual {
        normalization: Q::zero(),
        rows: dual_rows,
        breakpoints: knots,
        log_terms: terms,
    };
    let mut gain = eval_dual(&dual)?;
    // When lifting multiple winning components together, concave log utility makes each
    // component's marginal win worth less at the higher combined wealth `hi > part_hi`.
    // Try per-component `part_hi / hi` attenuation and uniform halvings (`3/4`, `1/2`, `1/4`)
    // and verify every candidate strictly through the `#![no_std]` exact kernel.
    if !gain.is_positive() && active_parts.iter().filter(|&&b| b).count() > 1 {
        let mut candidates: Vec<Vec<Q>> = Vec::with_capacity(4);
        let mut by_hi = vec![Q::zero(); d.bounds.len()];
        for (k, (part, (_, alloc))) in parts.iter().zip(solved).enumerate() {
            if !active_parts[k] {
                continue;
            }
            let Some(part_hi) = alloc.worst.dual.breakpoints.last() else {
                continue;
            };
            if !part_hi.is_positive() {
                continue;
            }
            for (&orig, row_price) in part.rows.old.iter().zip(&alloc.worst.dual.rows) {
                if !row_price.is_zero() {
                    by_hi[orig] = floor_grid(&q_div(&row_price.mul(part_hi), &hi)?);
                }
            }
        }
        candidates.push(by_hi);
        for (num, den) in [(3u64, 4u64), (1, 2), (1, 4)] {
            let num_q = Q::from_u64(num);
            let den_q = Q::from_u64(den);
            let mut scaled = vec![Q::zero(); d.bounds.len()];
            for (orig, row_price) in dual.rows.iter().enumerate() {
                if !row_price.is_zero() {
                    scaled[orig] = q_div(&row_price.mul(&num_q), &den_q)?;
                }
            }
            candidates.push(scaled);
        }
        for rows in candidates {
            let trial = FactoredDual {
                normalization: Q::zero(),
                rows,
                breakpoints: dual.breakpoints.clone(),
                log_terms: terms,
            };
            let trial_gain = eval_dual(&trial)?;
            if q_lt(&gain, &trial_gain) {
                dual = trial;
                gain = trial_gain;
                if gain.is_positive() {
                    break;
                }
            }
        }
    }
    if !gain.is_positive() || q_lt(full_upper, &gain) {
        return Ok(None);
    }

    let worst = absolute(d, &units, dual, worst_support, worst_law)?;
    let h_end = if h_low == h_high { h_low.add(&h_low) } else { h_high };
    let inc_dual = FactoredDual {
        normalization: Q::zero(),
        rows: vec![Q::zero(); d.bounds.len()],
        breakpoints: vec![h_low, h_end],
        log_terms: terms,
    };
    let incumbent = absolute(d, hold, inc_dual, inc_support, inc_law)?;

    Ok(Some((
        incumbent,
        Allocation {
            units,
            worst,
            gain,
            upper: full_upper.clone(),
            prices,
            rounds,
            generated,
        },
    )))
}

/// Automatically decompose `p` into disjoint `(Pool ∪ Resource ∪ World-Factor)` connected
/// components, solve them in parallel prioritizing certified-surplus and small components, and
/// return a full-domain kernel-certified solution whenever valid; otherwise delegate to
/// `solve_master`.
pub(super) fn solve_partitioned(
    p: &FactoredProblem,
    hold: &[Q],
    upper: &[Q],
    tolerance: &Q,
    terms: u64,
    goal: Goal,
) -> Result<(WorstCase, Allocation)> {
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let t0 = std::time::Instant::now();
    let Some((parts, full_low, full_high)) = partition(p, hold, upper)? else {
        return solve_master(p, hold, upper, tolerance, terms, goal);
    };
    let d = &p.domain;
    let all_constant_incumbent = parts.iter().all(|part| part.hold_low == part.hold_high);

    // Deterministic priority order: certified structural surplus first, then smallest scope count.
    let mut order: Vec<usize> = (0..parts.len()).collect();
    order.sort_by_key(|&k| (!parts[k].has_strict, parts[k].scopes.old.len(), parts[k].scopes.old[0]));

    let workers = worker_threads().min(parts.len()).max(1);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let dl = current_deadline();
    let intr = current_interrupt();
    // On live timed/interruptible `Goal::Publish`, once the first fast disjoint winner certifies,
    // allow a bounded grace window for sibling fast components and then preempt multi-second
    // stragglers cleanly so fast winners emit asynchronously without head-of-line stalls.
    // Untimed deterministic replay (`dl.is_none() && intr.is_none()`) never arms a wave cutoff.
    // classified(measured_machine): 500 ms fast-wave grace window after first certified winner
    const FAST_WAVE_GRACE: std::time::Duration = std::time::Duration::from_millis(500);
    let wave_deadline = (goal == Goal::Publish && (dl.is_some() || intr.is_some()))
        .then(|| std::sync::Arc::new(std::sync::OnceLock::<std::time::Instant>::new()));
    type PartOutcome = Result<(WorstCase, Allocation)>;
    let results: Vec<std::sync::Mutex<Option<PartOutcome>>> =
        (0..parts.len()).map(|_| std::sync::Mutex::new(None)).collect();

    crate::parallel::pool().scope(|scope| {
        for _ in 0..workers {
            let parts = &parts;
            let order = &order;
            let next = &next;
            let results = &results;
            let intr = intr.clone();
            let wave = wave_deadline.clone();
            scope.spawn(move |_| {
                with_deadline(dl, || {
                    with_interrupt(intr, || {
                        crate::factored::with_wave_deadline(wave.clone(), || {
                            while let Some(&k) =
                                order.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                            {
                                let part = &parts[k];
                                let answer = solve_component(
                                    &part.sub,
                                    &part.hold,
                                    &part.upper,
                                    tolerance,
                                    terms,
                                    goal,
                                );
                                if let (Some(cell), Ok((_, alloc))) = (&wave, &answer) {
                                    if alloc.gain.is_positive() && alloc.units != part.hold {
                                        let _ = cell.set(std::time::Instant::now() + FAST_WAVE_GRACE);
                                    }
                                }
                                let mut slot = results[k].lock().expect("component slot");
                                *slot = Some(answer);
                            }
                        })
                    })
                });
            });
        }
    });

    let mut solved_opt: Vec<Option<(WorstCase, Allocation)>> = Vec::with_capacity(parts.len());
    let mut budget_hit = false;
    for slot in results {
        match slot.into_inner().expect("component slot") {
            Some(Ok(answer)) => solved_opt.push(Some(answer)),
            Some(Err(ProposerError::BudgetExceeded)) if goal == Goal::Publish => {
                budget_hit = true;
                solved_opt.push(None);
            }
            Some(Err(err)) => return Err(err),
            None if goal == Goal::Publish => {
                budget_hit = true;
                solved_opt.push(None);
            }
            None => return Err(invalid("missing component solve result")),
        }
    }

    if budget_hit {
        let partial_winners: Vec<usize> = solved_opt
            .iter()
            .zip(&parts)
            .enumerate()
            .filter_map(|(k, (entry, part))| {
                let (_, alloc) = entry.as_ref()?;
                (alloc.gain.is_positive() && alloc.units != part.hold).then_some(k)
            })
            .collect();
        if partial_winners.is_empty() {
            return Err(ProposerError::BudgetExceeded);
        }
        let t_solve = t0.elapsed().as_secs_f64();
        let t_upper_start = std::time::Instant::now();
        let mut full_upper = Q::zero();
        for (part, entry) in parts.iter().zip(&solved_opt) {
            let bound = match entry {
                Some((_, alloc)) => {
                    component_linear_upper(part, &alloc.worst, &full_low, &full_high, goal)?
                }
                None => trivial_component_upper(part, &full_low)?,
            };
            full_upper = full_upper.add(&bound);
        }
        let t_upper = t_upper_start.elapsed().as_secs_f64();
        let t_lift_start = std::time::Instant::now();
        let solved_refs: Vec<Option<&(WorstCase, Allocation)>> =
            solved_opt.iter().map(Option::as_ref).collect();
        let mut active_all = vec![false; parts.len()];
        for &k in &partial_winners {
            active_all[k] = true;
        }
        let certified = with_interrupt(None, || {
            crate::factored::with_wave_deadline(None, || {
                certify_compositional_subset(
                    p,
                    hold,
                    terms,
                    &parts,
                    &solved_refs,
                    &full_upper,
                    &active_all,
                )
            })
        })?;
        if let Some((inc, alloc)) = certified {
            if profile {
                eprintln!(
                    "components_profile parts={} solved={} winners={} solve_s={t_solve:.3} upper_s={t_upper:.3} lift_s={:.3} outcome=compositional_fast_wave",
                    parts.len(),
                    solved_opt.iter().filter(|e| e.is_some()).count(),
                    partial_winners.len(),
                    t_lift_start.elapsed().as_secs_f64()
                );
            }
            return Ok((inc, alloc));
        }
        return Err(ProposerError::BudgetExceeded);
    }

    let solved: Vec<(WorstCase, Allocation)> = solved_opt
        .into_iter()
        .map(|entry| entry.ok_or_else(|| invalid("missing component solve result")))
        .collect::<Result<_>>()?;

    // Case 1: Every disjoint component proved stationary hold (`gain == 0`, `upper == 0`) with
    // constant incumbent wealth: lift their adverse supports into one exact global certificate.
    if all_constant_incumbent
        && solved
            .iter()
            .zip(&parts)
            .all(|((_, alloc), part)| alloc.units == part.hold && alloc.gain.is_zero() && alloc.upper.is_zero())
    {
        let margs: Vec<(&[FactoredPoint], &[Q])> = solved
            .iter()
            .map(|(_, alloc)| (alloc.worst.support.as_slice(), alloc.worst.law.as_slice()))
            .collect();
        let (support, law) = couple_parts(d, &parts, &margs)?;
        let mut dual_rows = vec![Q::zero(); d.bounds.len()];
        for (part, (_, alloc)) in parts.iter().zip(&solved) {
            for (&orig, row_price) in part.rows.old.iter().zip(&alloc.worst.dual.rows) {
                dual_rows[orig] = row_price.clone();
            }
        }
        let dual = FactoredDual {
            normalization: Q::zero(),
            rows: dual_rows,
            breakpoints: vec![full_low.clone(), full_low.add(&full_low)],
            log_terms: terms,
        };
        let worst = absolute(d, hold, dual, support, law)?;
        let rounds = solved.iter().map(|(_, a)| a.rounds).sum();
        let generated = solved.iter().map(|(_, a)| a.generated).sum();
        let allocation = Allocation {
            units: hold.to_vec(),
            gain: Q::zero(),
            upper: Q::zero(),
            prices: vec![Q::zero(); p.portfolio_b.len()],
            rounds,
            generated,
            worst: worst.clone(),
        };
        return Ok((worst, allocation));
    }

    // Case 2: On live `Goal::Publish`, compose disjoint components strictly compositionally with
    // ZERO fallback to monolithic `solve_master` (deleting `fallback_master`).
    let winners: Vec<usize> = solved
        .iter()
        .zip(&parts)
        .enumerate()
        .filter_map(|(k, ((_, alloc), part))| {
            (alloc.gain.is_positive() && alloc.units != part.hold).then_some(k)
        })
        .collect();
    let t_solve = t0.elapsed().as_secs_f64();
    let compute_full_upper = || -> Result<Q> {
        let mut full_upper = Q::zero();
        for (part, (_, alloc)) in parts.iter().zip(&solved) {
            let bound = component_linear_upper(part, &alloc.worst, &full_low, &full_high, goal)?;
            #[cfg(test)]
            {
                // Sound: never below the exact bound. Tight: within the grid's accumulated slack.
                let exact = component_linear_upper_exact(part, &alloc.worst, &full_low, &full_high, goal)?;
                assert!(!q_lt(&bound, &exact), "the rounded component bound fell below the exact one");
                let slack = Q::from_ratio(
                    exact::num::Sign::Pos,
                    exact::num::Mag::one(),
                    super::super::two_to(16),
                );
                assert!(q_lt(&bound.sub(&exact), &slack), "the rounded component bound is loose");
            }
            full_upper = full_upper.add(&bound);
        }
        Ok(full_upper)
    };
    let compositional_hold = |full_upper: Q| -> Result<(WorstCase, Allocation)> {
        let Opt::Some { value: h_low_log } = exact::logarithm::log_interval(&full_low, terms) else {
            return Err(invalid("compositional hold lower log"));
        };
        let Opt::Some { value: h_high_log } = exact::logarithm::log_interval(&full_high, terms) else {
            return Err(invalid("compositional hold upper log"));
        };
        let h_end = if full_low == full_high {
            full_low.add(&full_low)
        } else {
            full_high.clone()
        };
        let incumbent = WorstCase {
            lower: exact::factored::CheckedFactored {
                lower: h_low_log.lower,
                wealth_min: full_low.clone(),
                wealth_max: full_high.clone(),
            },
            upper: h_high_log.upper,
            dual: FactoredDual {
                normalization: Q::zero(),
                rows: vec![Q::zero(); d.bounds.len()],
                breakpoints: vec![full_low.clone(), h_end],
                log_terms: terms,
            },
            support: Vec::new(),
            law: Vec::new(),
        };
        let rounds = solved.iter().map(|(_, a)| a.rounds).sum();
        let generated = solved.iter().map(|(_, a)| a.generated).sum();
        Ok((
            incumbent.clone(),
            Allocation {
                units: hold.to_vec(),
                worst: incumbent,
                gain: Q::zero(),
                upper: full_upper,
                prices: vec![Q::zero(); p.portfolio_b.len()],
                rounds,
                generated,
            },
        ))
    };
    if !winners.is_empty() {
        let t_upper_start = std::time::Instant::now();
        let full_upper = compute_full_upper()?;
        let t_upper = t_upper_start.elapsed().as_secs_f64();
        let t_lift_start = std::time::Instant::now();
        let lift_ctx = LiftCtx {
            problem: p,
            hold,
            terms,
            parts: &parts,
            solved: &solved,
            full_upper: &full_upper,
        };
        let mut active_all = vec![false; parts.len()];
        for &k in &winners {
            active_all[k] = true;
        }
        if goal == Goal::Publish {
            if let Some((inc, alloc)) = certify_compositional(&lift_ctx, &active_all)? {
                if profile {
                    eprintln!(
                        "components_profile parts={} winners={} solve_s={t_solve:.3} upper_s={t_upper:.3} lift_s={:.3} outcome=compositional_all",
                        parts.len(),
                        winners.len(),
                        t_lift_start.elapsed().as_secs_f64()
                    );
                }
                return Ok((inc, alloc));
            }
            if winners.len() > 1 {
                let mut ranked = winners.clone();
                ranked.sort_by(|&a, &b| {
                    if q_lt(&solved[a].1.gain, &solved[b].1.gain) {
                        std::cmp::Ordering::Greater
                    } else if q_lt(&solved[b].1.gain, &solved[a].1.gain) {
                        std::cmp::Ordering::Less
                    } else {
                        a.cmp(&b)
                    }
                });
                let mut chosen_mask = vec![false; parts.len()];
                let mut best_certified: Option<(WorstCase, Allocation)> = None;
                for k in ranked {
                    chosen_mask[k] = true;
                    if let Some(certified) = certify_compositional(&lift_ctx, &chosen_mask)? {
                        best_certified = Some(certified);
                    } else {
                        chosen_mask[k] = false;
                    }
                }
                if let Some((inc, alloc)) = best_certified {
                    if profile {
                        eprintln!(
                            "components_profile parts={} winners={} solve_s={t_solve:.3} upper_s={t_upper:.3} lift_s={:.3} outcome=compositional_subset",
                            parts.len(),
                            winners.len(),
                            t_lift_start.elapsed().as_secs_f64()
                        );
                    }
                    return Ok((inc, alloc));
                }
            }
            if profile {
                eprintln!(
                    "components_profile parts={} winners={} solve_s={t_solve:.3} upper_s={t_upper:.3} lift_s={:.3} outcome=compositional_hold",
                    parts.len(),
                    winners.len(),
                    t_lift_start.elapsed().as_secs_f64()
                );
            }
            return compositional_hold(full_upper);
        }
        if let Some((inc, alloc)) = certify_lifted(&lift_ctx, &active_all)? {
            if !q_lt(tolerance, &alloc.upper.sub(&alloc.gain)) {
                if profile {
                    eprintln!(
                        "components_profile parts={} winners={} solve_s={t_solve:.3} upper_s={t_upper:.3} lift_s={:.3} outcome=lifted_all",
                        parts.len(),
                        winners.len(),
                        t_lift_start.elapsed().as_secs_f64()
                    );
                }
                return Ok((inc, alloc));
            }
        }
    } else if goal == Goal::Publish {
        let t_upper_start = std::time::Instant::now();
        let full_upper = compute_full_upper()?;
        if profile {
            eprintln!(
                "components_profile parts={} winners=0 solve_s={t_solve:.3} upper_s={:.3} lift_s=0.000 outcome=compositional_hold",
                parts.len(),
                t_upper_start.elapsed().as_secs_f64()
            );
        }
        return compositional_hold(full_upper);
    }

    solve_master(p, hold, upper, tolerance, terms, goal)
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::factored::{FactoredLeg, FactoredScope, FactoredTerm};
    use exact::num::{PosMag, Sign};

    fn q(n: i64, d: u64) -> Q {
        let sign = if n < 0 { Sign::Neg } else { Sign::Pos };
        Q::from_u64_ratio(sign, n.unsigned_abs(), PosMag::from_u64(d).unwrap())
    }

    #[test]
    fn disjoint_pool_components_partition_automatically_and_certify_jointly_without_shared_pool_leak() {
        // Two completely disjoint venues/pools (Pool 0 on scope 0, Pool 1 on scope 1) with
        // separate cash rows and separate world-factor evidence rows: partition MUST find 2
        // components, solve them in parallel, and certify the combined portfolio on the full
        // original problem via exact::factored.
        let scope_a = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: 0,
                cash: vec![q(1, 2), q(-1, 4)],
            }],
            terms: vec![FactoredTerm {
                world: 0,
                row: 0,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let scope_b = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: 1,
                cash: vec![q(3, 5), q(-1, 5)],
            }],
            terms: vec![FactoredTerm {
                world: 0,
                row: 1,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        // Portfolio rows: col 0 <= 2 (Pool A cash), col 1 <= 3 (Pool B cash).
        let disjoint = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(10),
                columns: 2,
                bounds: vec![q(3, 4), q(3, 4)],
                scopes: vec![scope_a.clone(), scope_b.clone()],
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
            portfolio_b: vec![Q::from_u64(2), Q::from_u64(3)].into(),
        };
        let hold = vec![Q::zero(), Q::zero()];
        let upper = vec![Q::from_u64(2), Q::from_u64(3)];
        let tol = q(1, 100);
        let (parts, _, _) = partition(&disjoint, &hold, &upper).unwrap().expect("2 disjoint components");
        assert_eq!(parts.len(), 2, "disjoint pools must partition automatically into 2 components");

        let (_, alloc) = solve_partitioned(&disjoint, &hold, &upper, &tol, 12, Goal::Publish).unwrap();
        assert!(alloc.gain.is_positive(), "combined disjoint acts must certify positive gain");
        assert!(alloc.units[0].is_positive() && alloc.units[1].is_positive());
        assert!(!q_lt(&alloc.upper, &alloc.gain));
        let primal = hold_point(&disjoint, &alloc.units).unwrap();
        verdict_to_result(check_sparse_primal(&disjoint.portfolio_a, &disjoint.portfolio_b, &primal))
            .expect("lifted portfolio must satisfy full sparse primal");

        // Adversarial control: coupling col 0 and col 1 through ONE shared pool row (budget = 2)
        // MUST merge them into 1 component so they NEVER double-spend the shared pool!
        let coupled = FactoredProblem {
            domain: disjoint.domain.clone(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: 3,
                coefficients: vec![
                    SparseCoefficient { row: 0, column: 0, value: Q::one() },
                    SparseCoefficient { row: 0, column: 1, value: Q::one() },
                    SparseCoefficient { row: 0, column: 2, value: Q::one() },
                ],
            }
            .into(),
            portfolio_b: vec![Q::from_u64(2)].into(),
        };
        assert!(
            partition(&coupled, &hold, &upper).unwrap().is_none(),
            "columns sharing a cash pool row must stay in one component"
        );
        let (_, shared_alloc) =
            solve_partitioned(&coupled, &hold, &upper, &tol, 12, Goal::Publish).unwrap();
        assert!(
            !q_lt(&Q::from_u64(2), &shared_alloc.units[0].add(&shared_alloc.units[1])),
            "shared cash pool must never be double-spent"
        );
    }

    #[test]
    fn stationary_disjoint_components_certify_zero_gain_in_parallel() {
        // Two disjoint losing bets across separate pools: both components prove zero gain and
        // lift cleanly into a single exact zero-gain certificate.
        let mk_scope = |col: usize, row: usize| FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: col,
                cash: vec![q(1, 4), q(-3, 4)],
            }],
            terms: vec![FactoredTerm {
                world: 0,
                row,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let p = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(10),
                columns: 2,
                bounds: vec![q(1, 2), q(1, 2)],
                scopes: vec![mk_scope(0, 0), mk_scope(1, 1)],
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
        let hold = vec![Q::zero(), Q::zero()];
        let upper = vec![Q::from_u64(2), Q::from_u64(2)];
        let (_, alloc) =
            solve_partitioned(&p, &hold, &upper, &q(1, 100), 12, Goal::Publish).unwrap();
        assert!(alloc.units == hold);
        assert!(alloc.gain.is_zero() && alloc.upper.is_zero());
    }

    #[test]
    fn fast_dual_upper_bounds_exact_maximize_with_negative_credits_and_box_caps() {
        // Three columns: col 0 constrained by cash pool (row 0), col 1 with negative sell-credit
        // entry in row 0 plus tight box bound, col 2 negative gradient (zero at optimum).
        let p = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(10),
                columns: 3,
                bounds: Vec::new(),
                scopes: Vec::new(),
                atoms: Vec::new(),
            }
            .into(),
            portfolio_a: SparseMatrix {
                rows: 2,
                columns: 5,
                coefficients: vec![
                    SparseCoefficient { row: 0, column: 0, value: Q::from_u64(2) },
                    SparseCoefficient { row: 0, column: 1, value: q(-1, 1) },
                    SparseCoefficient { row: 0, column: 2, value: Q::one() },
                    SparseCoefficient { row: 0, column: 3, value: Q::one() },
                    SparseCoefficient { row: 1, column: 1, value: Q::one() },
                    SparseCoefficient { row: 1, column: 4, value: Q::one() },
                ],
            }
            .into(),
            portfolio_b: vec![Q::from_u64(4), Q::from_u64(2)].into(),
        };
        let grad = vec![q(3, 1), q(1, 2), q(-2, 1)];
        let upper = vec![Q::from_u64(10), Q::from_u64(2), Q::from_u64(5)];
        let (_, _, exact_opt) = maximize(&p, &grad, &upper).unwrap();
        let fast = fast_dual_upper(&p, &grad, &upper).unwrap();
        assert!(
            !q_lt(&fast, &exact_opt),
            "weak-duality bound must never fall below exact LP optimum"
        );
        // Tight check: exact optimum is x1=2, x0=3 => 9 + 1 = 10; y0=3/2 => 3/2*4 + (1/2 - (-3/2))*2 = 6 + 4 = 10.
        assert!(fast == exact_opt, "fast_dual_upper must equal exact optimum on tight pool+box case");
    }

    #[test]
    fn multi_component_lift_rescales_dual_rows_when_combined_wealth_widens() {
        // Two disjoint winning bets with large upside/downside swings so combining both
        // widens [x_low, x_high] significantly beyond either standalone component.
        let mk_scope = |col: usize, row: usize| FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: col,
                cash: vec![q(9, 1), q(-1, 1)],
            }],
            terms: vec![FactoredTerm {
                world: 0,
                row,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let p = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(10),
                columns: 2,
                bounds: vec![q(3, 5), q(3, 5)],
                scopes: vec![mk_scope(0, 0), mk_scope(1, 1)],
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
            portfolio_b: vec![Q::from_u64(3), Q::from_u64(3)].into(),
        };
        let hold = vec![Q::zero(), Q::zero()];
        let upper = vec![Q::from_u64(3), Q::from_u64(3)];
        let (_, alloc) =
            solve_partitioned(&p, &hold, &upper, &q(1, 100), 12, Goal::Publish).unwrap();
        assert!(
            alloc.units[0].is_positive() && alloc.units[1].is_positive(),
            "both winning disjoint components must lift simultaneously"
        );
        assert!(alloc.gain.is_positive());
        assert!(!q_lt(&alloc.upper, &alloc.gain));
    }

    #[test]
    fn fast_dual_upper_avoids_bigint_gcd_blowup_across_distinct_prime_denominators() {
        // Adversarial control: 200 columns whose gradients carry distinct coprime denominators
        // (simulating rational worst-case laws) must finish in milliseconds with a sound bound.
        let n = 200usize;
        let mut coefficients = Vec::with_capacity(n + 1);
        let mut grad = Vec::with_capacity(n);
        let mut upper = Vec::with_capacity(n);
        for j in 0..n {
            coefficients.push(SparseCoefficient {
                row: 0,
                column: j,
                value: Q::from_u64(10),
            });
            let den = 1_000_003u64 + u64::try_from(j).unwrap() * 2;
            grad.push(q(1, den));
            upper.push(Q::from_u64(1));
        }
        coefficients.push(SparseCoefficient {
            row: 0,
            column: n,
            value: Q::one(),
        });
        let p = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(100),
                columns: n,
                bounds: Vec::new(),
                scopes: Vec::new(),
                atoms: Vec::new(),
            }
            .into(),
            portfolio_a: SparseMatrix {
                rows: 1,
                columns: n + 1,
                coefficients,
            }
            .into(),
            portfolio_b: vec![Q::from_u64(10_000)].into(),
        };
        let t0 = std::time::Instant::now();
        let bound = fast_dual_upper(&p, &grad, &upper).unwrap();
        let elapsed = t0.elapsed();
        assert!(
            elapsed < std::time::Duration::from_millis(250),
            "dyadic weak-duality bound must avoid big-int GCD blowup (took {elapsed:?})"
        );
        // Trivial primal point x_j = 1 is feasible (sum 10*1 = 2000 <= 10000); bound must cover it.
        let mut primal_val = Q::zero();
        for g in &grad {
            primal_val = primal_val.add(g);
        }
        assert!(
            !q_lt(&bound, &primal_val),
            "dyadic rounded upper bound must stay strictly >= any feasible primal objective"
        );
    }

    #[test]
    fn compositional_additive_certificate_sound_under_adversarial_correlation_and_stochastic_hold() {
        // 1. Positive + Adversarial correlation soundness:
        //    Three disjoint venues/pools (each winning with P >= 3/4, payoff +1 vs -1/2).
        //    `certify_compositional` certifies all 3 jointly with ZERO `couple_parts` Cartesian
        //    products (`support.is_empty()`), computes a valid `cash_difference_floor`, AND its
        //    certified `gain` stays <= true E_P[log(W(x)/W(h))] under BOTH 100% comonotonic
        //    (perfectly positively correlated) AND 100% anti-correlated joint laws!
        let mut scopes = Vec::new();
        let mut coeffs = Vec::new();
        let mut bounds = Vec::new();
        for k in 0..3usize {
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs: vec![FactoredLeg {
                    column: k,
                    cash: vec![Q::one(), q(-1, 2)],
                }],
                terms: vec![FactoredTerm {
                    world: 0,
                    row: k,
                    legs: vec![0],
                    coefficient: Q::one(),
                }],
            });
            bounds.push(q(3, 4));
            coeffs.push(SparseCoefficient {
                row: k,
                column: k,
                value: Q::one(),
            });
            coeffs.push(SparseCoefficient {
                row: k,
                column: 3 + k,
                value: Q::one(),
            });
        }
        let p = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(10),
                columns: 3,
                bounds,
                scopes,
                atoms: Vec::new(),
            }
            .into(),
            portfolio_a: SparseMatrix {
                rows: 3,
                columns: 6,
                coefficients: coeffs,
            }
            .into(),
            portfolio_b: vec![Q::from_u64(2), Q::from_u64(2), Q::from_u64(2)].into(),
        };
        let hold = vec![Q::zero(); 3];
        let upper = vec![Q::from_u64(2); 3];
        let (inc, alloc) =
            solve_partitioned(&p, &hold, &upper, &q(1, 100), 12, Goal::Publish).unwrap();
        assert!(alloc.gain.is_positive());
        assert!(alloc.units.iter().all(Q::is_positive));
        assert!(
            alloc.worst.support.is_empty() && inc.support.is_empty(),
            "compositional certification must bypass runtime couple_parts Cartesian products"
        );
        assert!(!q_lt(&alloc.upper, &alloc.gain));
        let cash_floor = cash_difference_floor(&p.domain, &alloc.units, &hold, &alloc.worst)
            .expect("cash_difference_floor must work on compositional WorstCase");
        assert!(cash_floor.is_positive());

        // Check adversarial joint laws:
        // (a) Perfect positive correlation: P(0,0,0)=3/4, P(1,1,1)=1/4.
        let mut w_all_win = Q::from_u64(10);
        let mut w_all_lose = Q::from_u64(10);
        for u in &alloc.units {
            w_all_win = w_all_win.add(u);
            w_all_lose = w_all_lose.sub(&u.mul(&q(1, 2)));
        }
        let ratio_win = q_div(&w_all_win, &Q::from_u64(10)).unwrap();
        let ratio_lose = q_div(&w_all_lose, &Q::from_u64(10)).unwrap();
        let Opt::Some { value: log_win } = exact::logarithm::log_interval(&ratio_win, 16) else {
            panic!("log win");
        };
        let Opt::Some { value: log_lose } = exact::logarithm::log_interval(&ratio_lose, 16) else {
            panic!("log lose");
        };
        let e_pos_corr_upper = q(3, 4).mul(&log_win.upper).add(&q(1, 4).mul(&log_lose.upper));
        assert!(
            !q_lt(&e_pos_corr_upper, &alloc.gain),
            "compositional gain must never exceed true expected log growth under 100% positive correlation"
        );

        // (b) Maximal negative correlation (disjoint losses):
        //     P(1,0,0)=1/4, P(0,1,0)=1/4, P(0,0,1)=1/4, P(0,0,0)=1/4.
        let mut e_neg_corr_upper = q(1, 4).mul(&log_win.upper);
        for lose_idx in 0..3 {
            let mut w = Q::from_u64(10);
            for (k, u) in alloc.units.iter().enumerate() {
                if k == lose_idx {
                    w = w.sub(&u.mul(&q(1, 2)));
                } else {
                    w = w.add(u);
                }
            }
            let r = q_div(&w, &Q::from_u64(10)).unwrap();
            let Opt::Some { value: lr } = exact::logarithm::log_interval(&r, 16) else {
                panic!("log mixed");
            };
            e_neg_corr_upper = e_neg_corr_upper.add(&q(1, 4).mul(&lr.upper));
        }
        assert!(
            !q_lt(&e_neg_corr_upper, &alloc.gain),
            "compositional gain must never exceed true expected log growth under maximal negative correlation"
        );

        // 2. Positive: stochastic non-zero held wealth (`hold != 0` with base swings) still
        //    certifies cleanly via world-dependent bracketed domains.
        let mut p_stoch = p.clone();
        std::sync::Arc::make_mut(&mut p_stoch.domain).scopes[0].base = vec![Q::from_u64(2), Q::zero()];
        std::sync::Arc::make_mut(&mut p_stoch.domain).scopes[1].base = vec![Q::from_u64(1), Q::zero()];
        let hold_stoch = vec![q(1, 2), Q::zero(), Q::zero()];
        let (_, alloc_stoch) =
            solve_partitioned(&p_stoch, &hold_stoch, &upper, &q(1, 100), 12, Goal::Publish).unwrap();
        assert!(alloc_stoch.gain.is_positive());
        assert!(alloc_stoch.worst.support.is_empty());

        // 3. Adversarial (§6.2(3) coupled bundle preservation):
        //    Two legs sharing a single world scope where NEITHER leg alone has positive EV, yet
        //    buying BOTH legs together yields a sure +1/2 arbitrage — `partition` keeps them
        //    together (returns `None`) and joint search certifies the bundle!
        let coupled_bundle = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(10),
                columns: 2,
                bounds: vec![Q::one()],
                scopes: vec![FactoredScope {
                    worlds: 2,
                    base: vec![Q::zero(), Q::zero()],
                    continuation: vec![Q::zero(), Q::zero()],
                    legs: vec![
                        FactoredLeg {
                            column: 0,
                            cash: vec![q(3, 4), q(-1, 4)],
                        },
                        FactoredLeg {
                            column: 1,
                            cash: vec![q(-1, 4), q(3, 4)],
                        },
                    ],
                    terms: vec![
                        FactoredTerm {
                            world: 0,
                            row: 0,
                            legs: vec![0, 1],
                            coefficient: Q::one(),
                        },
                        FactoredTerm {
                            world: 1,
                            row: 0,
                            legs: vec![0, 1],
                            coefficient: Q::one(),
                        },
                    ],
                }],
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
        assert!(
            partition(&coupled_bundle, &[Q::zero(), Q::zero()], &[Q::from_u64(2), Q::from_u64(2)])
                .unwrap()
                .is_none(),
            "coupled bundle sharing a world scope must stay in one component"
        );
        let (_, bundle_alloc) = solve_partitioned(
            &coupled_bundle,
            &[Q::zero(), Q::zero()],
            &[Q::from_u64(2), Q::from_u64(2)],
            &q(1, 100),
            12,
            Goal::Publish,
        )
        .unwrap();
        assert!(bundle_alloc.gain.is_positive());
        assert!(bundle_alloc.units[0].is_positive() && bundle_alloc.units[1].is_positive());

        // 4. Fast-wave partial certification: when a straggler component is preempted (`None`)
        //    after fast disjoint winners close, `certify_compositional_subset` +
        //    `trivial_component_upper` certifies the completed winners cleanly while holding the
        //    straggler at `hold` with sound `full_upper >= gain`.
        let (parts, full_low, full_high) = partition(&p, &hold, &upper).unwrap().unwrap();
        let solved0 = solve_component(&parts[0].sub, &parts[0].hold, &parts[0].upper, &q(1, 100), 12, Goal::Publish).unwrap();
        let solved1 = solve_component(&parts[1].sub, &parts[1].hold, &parts[1].upper, &q(1, 100), 12, Goal::Publish).unwrap();
        let partial_refs = [Some(&solved0), Some(&solved1), None];
        let u0 = component_linear_upper(&parts[0], &solved0.1.worst, &full_low, &full_high, Goal::Publish).unwrap();
        let u1 = component_linear_upper(&parts[1], &solved1.1.worst, &full_low, &full_high, Goal::Publish).unwrap();
        let u2 = trivial_component_upper(&parts[2], &full_low).unwrap();
        let partial_upper = u0.add(&u1).add(&u2);
        let (_, partial_alloc) = certify_compositional_subset(
            &p,
            &hold,
            12,
            &parts,
            &partial_refs,
            &partial_upper,
            &[true, true, false],
        )
        .unwrap()
        .expect("partial fast-wave winners must certify compositionally");
        assert!(partial_alloc.gain.is_positive());
        assert!(!q_lt(&partial_alloc.upper, &partial_alloc.gain));
        assert!(partial_alloc.units[0].is_positive() && partial_alloc.units[1].is_positive());
        assert!(partial_alloc.units[2].is_zero());
    }

    #[test]
    fn single_winner_beside_stochastic_open_holding_certifies_compositionally_without_master_fallback() {
        // Exact Kalshi structure: Component 0 is a stationary open holding whose payout varies
        // over `[0, 5]` (making `full_low = 20 < full_high = 25`, where dividing cash duals by `hi`
        // yields `2/25 = 0.080` < minimum feasible `1/12 = 0.0833`, while `1/lo = 0.100` fails at
        // `hi`). Component 1 is a disjoint +1/-1 bet with P(win) >= 3/5 (whose exact optimal
        // bracket dual is `y* = 1/11 ≈ 0.0909`). `solve_partitioned` must certify Component 1
        // compositionally (`support.is_empty()`) with zero `fallback_master` and positive
        // `cash_difference_floor`.
        let held_scope = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs: vec![FactoredLeg {
                column: 0,
                cash: vec![Q::from_u64(5), Q::zero()],
            }],
            terms: vec![FactoredTerm {
                world: 0,
                row: 0,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let bet_scope = FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs: vec![FactoredLeg {
                column: 1,
                cash: vec![Q::one(), q(-1, 1)],
            }],
            terms: vec![FactoredTerm {
                world: 0,
                row: 1,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        };
        let p = FactoredProblem {
            domain: FactoredDomain {
                free_wealth: Q::from_u64(20),
                columns: 2,
                bounds: vec![q(1, 2), q(3, 5)],
                scopes: vec![held_scope, bet_scope],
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
            portfolio_b: vec![Q::one(), Q::one()].into(),
        };
        let hold = vec![Q::one(), Q::zero()];
        let upper = vec![Q::one(), Q::one()];
        let (inc, alloc) =
            solve_partitioned(&p, &hold, &upper, &q(1, 100), 12, Goal::Publish).unwrap();
        assert!(alloc.gain.is_positive(), "single winner beside stochastic hold must certify");
        assert!(alloc.units[0] == Q::one() && alloc.units[1].is_positive());
        assert!(
            alloc.worst.support.is_empty() && inc.support.is_empty(),
            "must certify compositionally without falling back to solve_master"
        );
        assert!(!q_lt(&alloc.upper, &alloc.gain));
        let cash_floor = cash_difference_floor(&p.domain, &alloc.units, &hold, &alloc.worst)
            .expect("cash floor must succeed");
        assert!(cash_floor.is_positive());
    }

    #[test]
    fn component_linear_upper_i128_run_pass_matches_exact_without_bigint_storm() {
        // Locking regression test for W1A (preventing 116e1619's deletion of 01ccbe49's i128
        // upper bound from recurring): verifies exact outward soundness against
        // `component_linear_upper_exact`, proves `component_linear_upper_fixed` returns `Some`
        // (zero silent fallback) on both constant and varied wealth (including multi-leg columns
        // and held positions with large denominators), and proves a 5,000-atom / 100-scope
        // varied-wealth problem finishes in well under 250 ms even in unoptimized test builds.
        let grid_bits: u32 = 40;
        let grid = crate::factored::two_to(grid_bits);
        let mk_problem = |scopes_n: usize, multi_leg: bool| -> Part {
            let mut scopes = Vec::with_capacity(scopes_n);
            let mut cols_n = 0usize;
            for s in 0..scopes_n {
                let col = if multi_leg && s < 2 { 0 } else {
                    let c = cols_n;
                    cols_n += 1;
                    c
                };
                if multi_leg && s == 0 {
                    cols_n = 1;
                }
                let gain = q(37 + i64::try_from(s % 19).unwrap(), 100);
                let loss = q(-(63 - i64::try_from(s % 17).unwrap()), 100);
                scopes.push(FactoredScope {
                    worlds: 2,
                    base: vec![Q::zero(), Q::zero()],
                    continuation: vec![Q::zero(), Q::zero()],
                    legs: vec![FactoredLeg {
                        column: col,
                        cash: vec![gain, loss],
                    }],
                    terms: Vec::new(),
                });
            }
            let n = cols_n;
            let mut coeffs = Vec::with_capacity(n + 1);
            for j in 0..n {
                coeffs.push(SparseCoefficient {
                    row: 0,
                    column: j,
                    value: q(63, 100),
                });
            }
            coeffs.push(SparseCoefficient {
                row: 0,
                column: n,
                value: Q::one(),
            });
            let hold: Vec<Q> = (0..n).map(|j| if j == 0 { Q::from_u64(5) } else { Q::zero() }).collect();
            let upper = vec![Q::from_u64(20); n];
            let sub = FactoredProblem {
                domain: FactoredDomain {
                    free_wealth: Q::from_u64(99),
                    columns: n,
                    bounds: Vec::new(),
                    scopes,
                    atoms: Vec::new(),
                }
                .into(),
                portfolio_a: SparseMatrix {
                    rows: 1,
                    columns: n + 1,
                    coefficients: coeffs,
                }
                .into(),
                portfolio_b: vec![Q::from_u64(99)].into(),
            };
            Part {
                scopes: eliminate::Index::keep(&vec![true; scopes_n]),
                columns: eliminate::Index::keep(&vec![true; n]),
                resources: eliminate::Index::keep(&[true]),
                rows: eliminate::Index::keep(&[]),
                has_strict: false,
                hold,
                upper,
                sub,
                hold_low: Q::from_u64(90),
                hold_high: Q::from_u64(130),
            }
        };

        // 1. Exactness + zero-fallback control on varied wealth (`full_low < full_high`) with
        //    multi-leg column + held position + coprime rational masses.
        let part = mk_problem(4, true);
        let support: Vec<FactoredPoint> = (0..8)
            .map(|k| FactoredPoint {
                worlds: (0..4).map(|s| (k >> s) & 1).collect(),
                fills: vec![vec![true]; 4],
            })
            .collect();
        let law = vec![
            q(1, 7),
            q(1, 11),
            q(1, 13),
            q(1, 17),
            q(1, 19),
            q(1, 23),
            q(1, 29),
            Q::one()
                .sub(&q(1, 7))
                .sub(&q(1, 11))
                .sub(&q(1, 13))
                .sub(&q(1, 17))
                .sub(&q(1, 19))
                .sub(&q(1, 23))
                .sub(&q(1, 29)),
        ];
        let worst = WorstCase {
            dual: FactoredDual {
                normalization: Q::zero(),
                rows: Vec::new(),
                breakpoints: vec![Q::from_u64(90), Q::from_u64(130)],
                log_terms: 8,
            },
            lower: exact::factored::CheckedFactored {
                lower: Q::zero(),
                wealth_min: Q::from_u64(90),
                wealth_max: Q::from_u64(130),
            },
            upper: Q::zero(),
            support,
            law,
        };
        let full_low = q(1980999, 20000);
        let full_high = q(2620999, 20000);
        assert!(
            component_linear_upper_fixed(&part, &worst, &full_low, &full_high, grid_bits, &grid)
                .unwrap()
                .is_some(),
            "varied-wealth live-scale multi-leg upper bound must execute in i128 without fallback"
        );
        let rounded =
            component_linear_upper(&part, &worst, &full_low, &full_high, Goal::Publish).unwrap();
        let exact_bound =
            component_linear_upper_exact(&part, &worst, &full_low, &full_high, Goal::Publish)
                .unwrap();
        assert!(!q_lt(&rounded, &exact_bound), "i128 bound fell below exact bound");
        let slack = Q::from_ratio(
            exact::num::Sign::Pos,
            exact::num::Mag::one(),
            crate::factored::two_to(16),
        );
        assert!(q_lt(&rounded.sub(&exact_bound), &slack), "i128 bound too loose");

        // Constant wealth also runs cleanly in i128.
        assert!(
            component_linear_upper_fixed(&part, &worst, &full_low, &full_low, grid_bits, &grid)
                .unwrap()
                .is_some(),
            "constant-wealth upper bound must execute in i128 without fallback"
        );
        let rounded_const =
            component_linear_upper(&part, &worst, &full_low, &full_low, Goal::Publish).unwrap();
        let exact_const =
            component_linear_upper_exact(&part, &worst, &full_low, &full_low, Goal::Publish)
                .unwrap();
        assert!(!q_lt(&rounded_const, &exact_const));
        assert!(q_lt(&rounded_const.sub(&exact_const), &slack));

        // 2. Scale control: 5,000 atoms x 100 scopes on varied wealth with large coprime masses.
        let big = mk_problem(100, false);
        let atoms = 5_000usize;
        let big_support: Vec<FactoredPoint> = (0..atoms)
            .map(|t| FactoredPoint {
                worlds: (0..100).map(|s| usize::from(t >= (s + 1) * 40)).collect(),
                fills: vec![vec![true]; 100],
            })
            .collect();
        let big_law = vec![q(1, u64::try_from(atoms).unwrap()); atoms];
        let big_worst = WorstCase {
            support: big_support,
            law: big_law,
            ..worst
        };
        let t0 = std::time::Instant::now();
        let fixed = component_linear_upper_fixed(
            &big, &big_worst, &full_low, &full_high, grid_bits, &grid,
        )
        .unwrap();
        let elapsed_ms = t0.elapsed().as_millis();
        assert!(fixed.is_some(), "5,000-atom 100-scope varied-wealth pass must stay in i128");
        assert!(
            elapsed_ms < 500,
            "5,000-atom 100-scope i128 pass took {elapsed_ms} ms (expected < 500 ms)"
        );
    }
}
