//! A convexity row allocates at most one unit of weight among its
//! offers, with unused weight at (0,0). If each row draws from at most
//! one shared resource, its lower convex hull gives the exact cost of
//! every intermediate draw. Merge the increasing slopes per resource.
//! A credit is a negative draw, so start at the leftmost vertex even
//! when that vertex costs money. Multi-resource blocks need the joint LP.
use super::*;
use crate::qmath::{cmp_to_ordering, q_cmp};
use exact::num::{Int, Sign};
use std::collections::BTreeMap;

struct Vertex {
    column: usize,
    draw: Q,
    cost: Q,
}

// Only the marginal edge contributes a resource price. Order the other
// slopes by exact cross products without reducing each quotient to lowest
// terms. Widths are strictly positive after equal draws have been merged.
struct Slope {
    numer: Int,
    denom: PosMag,
}

impl Slope {
    fn of(rise: Q, width: &Q) -> Result<Self> {
        let Q::Of { sign: Sign::Pos, size: run } = width else {
            return Err(invalid("nonpositive funding edge width"));
        };
        Ok(match rise {
            Q::Zero => Self { numer: Int::Zero, denom: PosMag::one() },
            Q::Of { sign, size } => Self {
                numer: Int::Of { sign, mag: size.numer().mul(run.denom()) },
                denom: size.denom().mul(run.numer()),
            },
        })
    }

    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let scale = |x: &Int, k: &PosMag| match x {
            Int::Zero => Int::Zero,
            Int::Of { sign, mag } => Int::Of { sign: *sign, mag: mag.mul(k) },
        };
        cmp_to_ordering(scale(&self.numer, &other.denom).compare(&scale(&other.numer, &self.denom)))
    }
}

struct Edge {
    from: usize,
    to: usize,
    width: Q,
    slope: Slope,
}

fn hull(mut vertices: Vec<Vertex>) -> Result<(Vertex, Vec<Edge>)> {
    vertices.sort_by(|a, b| q_cmp(&a.draw, &b.draw).then_with(|| q_cmp(&a.cost, &b.cost)));
    vertices.dedup_by(|a, b| a.draw == b.draw);
    let mut chain = Vec::<Vertex>::new();
    let mut edges = Vec::<Edge>::new();
    for point in vertices {
        while let Some(last) = chain.last() {
            let width = point.draw.sub(&last.draw);
            let slope = Slope::of(point.cost.sub(&last.cost), &width)?;
            if edges.last().is_none_or(|edge| edge.slope.cmp(&slope).is_lt()) {
                edges.push(Edge { from: last.column, to: point.column, width, slope });
                break;
            }
            chain.pop();
            edges.pop();
        }
        chain.push(point);
    }
    Ok((chain.swap_remove(0), edges))
}

// Both masters need the selected weights and resource prices. Only
// the original LP needs its local duals and exact gap certificate.
struct Selection<'a> {
    draw: Vec<Option<(usize, &'a Q)>>,
    primal: Vec<Q>,
    dual: Vec<Q>,
}

fn select<'a>(
    a: &'a SparseMatrix,
    b: &[Q],
    c: &[Q],
    resources: usize,
    caps: Option<&[(Q, &SparseCoefficient)]>,
) -> Result<Option<Selection<'a>>> {
    let native = a.columns - a.rows;
    let mut draw = vec![None; native];
    let mut groups = BTreeMap::<usize, (Option<usize>, Vec<Vertex>)>::new();
    for entry in &a.coefficients {
        let j = entry.column;
        if j >= native {
            continue;
        }
        if entry.row < resources {
            if draw[j].replace((entry.row, &entry.value)).is_some() {
                return Ok(None);
            }
            continue;
        }
        let (resource, offers) = groups.entry(entry.row).or_default();
        let amount = match draw[j] {
            Some((row, amount)) => {
                if *resource.get_or_insert(row) != row {
                    return Ok(None);
                }
                amount.clone()
            }
            None => Q::zero(),
        };
        offers.push(Vertex { column: j, draw: amount, cost: c[j].clone() });
    }
    let mut remaining = b[..resources].to_vec();
    let mut markets = BTreeMap::<usize, Vec<Edge>>::new();
    let mut primal = vec![Q::zero(); a.columns];
    for (row, (resource, mut offers)) in groups {
        check_deadline()?;
        // A bounded column has just one nonzero offer. Multiplying both
        // coordinates by its cap changes only the width, never the slope.
        let scale = if let Some(caps) = caps {
            let [offer] = offers.as_slice() else {
                return Err(invalid("multiple offers for one tangent cap"));
            };
            let limit = &caps[offer.column].0;
            if limit.is_zero() {
                primal[native + row] = Q::one();
                continue;
            }
            Some(limit)
        } else {
            None
        };
        // The convexity slack itself is the zero offer.
        offers.push(Vertex { column: native + row, draw: Q::zero(), cost: Q::zero() });
        let (mut start, mut edges) = hull(offers)?;
        if let Some(limit) = scale {
            start.draw = start.draw.mul(limit);
            for edge in &mut edges {
                edge.width = edge.width.mul(limit);
            }
        }
        primal[start.column] = Q::one();
        if let Some(i) = resource {
            remaining[i] = remaining[i].sub(&start.draw);
            markets.entry(i).or_default().extend(edges);
        }
    }
    let mut dual = vec![Q::zero(); a.rows];
    for (resource, mut edges) in markets {
        check_deadline()?;
        edges.sort_by(|a, b| a.slope.cmp(&b.slope));
        let cash = &mut remaining[resource];
        for edge in edges {
            let Int::Of { sign: Sign::Neg, mag } = edge.slope.numer else {
                break;
            };
            if q_lt(cash, &edge.width) {
                let fraction = q_div(cash, &edge.width)?;
                primal[edge.from] = Q::one().sub(&fraction);
                primal[edge.to] = fraction;
                *cash = Q::zero();
                dual[resource] = PosQ::of(mag, edge.slope.denom).to_q().neg();
                break;
            }
            primal[edge.from] = Q::zero();
            primal[edge.to] = Q::one();
            *cash = cash.sub(&edge.width);
        }
    }
    primal[native..native + resources].clone_from_slice(&remaining);
    Ok(Some(Selection { draw, primal, dual }))
}

pub(super) fn solve(
    a: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    resources: usize,
) -> Result<Option<SparseSolution>> {
    let Some(Selection { draw, primal, mut dual }) = select(a, b, c, resources, None)? else {
        return Ok(None);
    };
    let native = a.columns - a.rows;
    for entry in &a.coefficients {
        let j = entry.column;
        if entry.row >= resources && j < native {
            let reduced = match draw[j] {
                Some((i, usage)) => c[j].sub(&dual[i].mul(usage)),
                None => c[j].clone(),
            };
            dual[entry.row] = dual[entry.row].min(&reduced);
        }
    }
    let checked = verdict_to_result(check_sparse_lp(a, b, c, &primal, &dual))?;
    if !checked.gap.is_zero() {
        return Err(invalid("funding frontier has a nonzero dual gap"));
    }
    Ok(Some(SparseSolution { primal, dual, objective: checked.primal_objective, pivots: 0 }))
}

/// Price a bounded tangent with at most one shared draw per column.
/// Each unary row competes to own the tightest cap. A fraction of that
/// cap is a unit-weight offer in the same convexity master as funding.
/// Restore prices to the original rows and check the full LP including
/// every discarded (weaker) cap before returning an optimum.
pub(in crate::factored::envelope) fn bounded(
    a: &SparseMatrix, b: &[Q], c: &[Q],
) -> Result<Option<SparseSolution>> {
    let n = a.columns - a.rows;
    if b.iter().any(Q::is_negative) {
        return Ok(None);
    }
    let mut counts = vec![0usize; a.rows];
    for e in &a.coefficients {
        if e.column < n {
            counts[e.row] += 1;
        }
    }
    let mut master = Rows::default();
    let mut shared = vec![None; a.rows];
    for (i, &count) in counts.iter().enumerate() {
        if count > 1 {
            shared[i] = Some(master.push(b[i].clone()));
        }
    }
    let resources = master.rhs.len();
    let mut cap = vec![None; n];
    let mut draw = vec![None; n];
    for e in &a.coefficients {
        let j = e.column;
        if j >= n {
            continue;
        }
        if let Some(i) = shared[e.row] {
            if draw[j].replace((i, &e.value)).is_some() {
                return Ok(None);
            }
        } else if e.value.is_positive() {
            let limit = q_div(&b[e.row], &e.value)?;
            if cap[j].as_ref().is_none_or(|(old, _)| q_lt(&limit, old)) {
                cap[j] = Some((limit, e));
            }
        }
    }
    let Some(caps) = cap.into_iter().collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    for (j, debit) in draw.iter().enumerate() {
        check_deadline()?;
        if let Some((i, value)) = *debit {
            master.add(i, j, value.clone());
        }
        let row = master.push(Q::one());
        master.add(row, j, Q::one());
    }
    let (matrix, rhs, cost) = master.standard(c[..n].to_vec());
    let Some(face) = select(&matrix, &rhs, &cost, resources, Some(&caps))? else {
        return Ok(None);
    };
    let mut primal = vec![Q::zero(); a.columns];
    let mut dual = vec![Q::zero(); a.rows];
    for (i, index) in shared.into_iter().enumerate() {
        if let Some(r) = index {
            dual[i] = face.dual[r].clone();
        }
    }
    for (j, (limit, owner)) in caps.into_iter().enumerate() {
        primal[j] = face.primal[j].mul(&limit);
        // A slack cap must have zero price. The original sparse check
        // still certifies every column against all its resource costs.
        if primal[j] != limit {
            continue;
        }
        // Recover the price even for a zero cap, where dividing the
        // unit-weight price by the maximum possible draw is undefined.
        let reduced = match draw[j] {
            Some((i, value)) => c[j].sub(&face.dual[i].mul(value)),
            None => c[j].clone(),
        };
        if reduced.is_negative() {
            dual[owner.row] = q_div(&reduced, &owner.value)?;
        }
    }
    primal[n..].clone_from_slice(b);
    for e in &a.coefficients {
        if e.column < n {
            primal[n + e.row] = primal[n + e.row].sub(&e.value.mul(&primal[e.column]));
        }
    }
    let checked = verdict_to_result(check_sparse_lp(a, b, c, &primal, &dual))?;
    if !checked.gap.is_zero() {
        return Err(invalid("bounded tangent certificate disagrees with frontier"));
    }
    Ok(Some(SparseSolution { primal, dual, objective: checked.primal_objective, pivots: 0 }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edge_order_agrees_with_reduced_ratios_including_equal_slopes() {
        let half = q_div(&Q::one(), &Q::from_u64(2)).unwrap();
        let tiny = q_div(&Q::one(), &Q::from_u64(u64::MAX)).unwrap();
        let rises = [tiny.neg(), Q::one().neg(), half.neg(), Q::zero(), half.clone(), Q::one(), tiny.clone()];
        let widths = [tiny, half, Q::one(), Q::from_u64(2)];
        let mut cases = Vec::new();
        for rise in rises {
            for width in &widths {
                cases.push((Slope::of(rise.clone(), width).unwrap(), q_div(&rise, width).unwrap()));
            }
        }
        for (left, a) in &cases {
            for (right, b) in &cases {
                assert_eq!(left.cmp(right), q_cmp(a, b));
            }
        }
        assert!(Slope::of(Q::one(), &Q::zero()).is_err());
    }

    #[test]
    fn tangent_restores_tight_caps_and_signed_draws_before_certifying() {
        let one = Q::one();
        let two = Q::from_u64(2);
        let three = Q::from_u64(3);
        let mut rows = Rows::default();
        // Freeing one unit adds two to the first budget. A second,
        // tighter cap consumes two at a time on the highest-return leg.
        let first = rows.push(three.clone());
        let second = rows.push(one.clone());
        rows.add(first, 0, two.neg());
        rows.add(first, 1, two.clone());
        rows.add(first, 2, two.clone());
        rows.add(second, 3, two.clone());
        rows.add(second, 4, one.clone());
        let tight = rows.push(three.clone());
        rows.add(tight, 1, two.clone());
        for (j, limit) in [one.clone(), three.clone(), three.clone(),
                           two.clone(), Q::zero(), two.clone()].into_iter().enumerate() {
            let row = rows.push(limit);
            rows.add(row, j, one.clone());
        }
        let cost = vec![one.clone(), Q::from_u64(5).neg(), two.neg(),
                        two.neg(), three.neg(), one.neg()];
        let (mut a, b, c) = rows.standard(cost);
        let face = bounded(&a, &b, &c).unwrap().unwrap();
        let direct = GrowingMaster::default().solve(&a, &b, &c, 6).unwrap();
        assert!(face.objective == direct.objective);
        assert!(face.primal[0] == one && face.primal[2] == one);
        assert!(face.primal[1] == q_div(&three, &two).unwrap());
        assert!(face.primal[3] == q_div(&one, &two).unwrap());
        assert!(face.primal[4].is_zero() && face.primal[5] == two);
        assert!(face.dual[tight].is_negative());
        // An additional shared incidence couples the two budgets.
        a.coefficients.insert(3, SparseCoefficient { row: first, column: 3, value: one });
        assert!(bounded(&a, &b, &c).unwrap().is_none());
    }

    #[test]
    fn credits_fractional_draws_and_cross_resource_links() {
        let mut rows = Rows::default();
        let first = rows.push(Q::one());
        let second = rows.push(Q::one());
        let two = Q::from_u64(2);
        let three = Q::from_u64(3);
        // Paying one unit to release two creates three units for the
        // second block. Its intermediate offer lies above its lower hull.
        rows.add(first, 0, two.neg());
        rows.add(first, 1, two.clone());
        rows.add(first, 2, Q::from_u64(4));
        rows.add(second, 3, two.clone());
        for block in [vec![0], vec![1, 2], vec![3], vec![4, 5]] {
            let r = rows.push(Q::one());
            for j in block {
                rows.add(r, j, Q::one());
            }
        }
        let costs = vec![Q::one(), Q::one().neg(), Q::from_u64(8).neg(),
                         two.neg(), Q::one().neg(), three.neg()];
        let (mut a, b, c) = rows.standard(costs);
        let face = solve(&a, &b, &c, 2).unwrap().unwrap();
        assert!(face.objective == Q::from_u64(9).neg());
        assert!(face.primal[0] == Q::one() && face.primal[1].is_zero());
        assert!(face.primal[2] == q_div(&three, &Q::from_u64(4)).unwrap());
        assert!(face.primal[3] == q_div(&Q::one(), &two).unwrap());
        assert!(face.primal[5] == Q::one());
        assert!(face.dual[0] == two.neg() && face.dual[1] == Q::one().neg());
        let general = GrowingMaster::default().solve(&a, &b, &c, 6).unwrap();
        assert!(general.objective == face.objective);
        a.coefficients.insert(3, SparseCoefficient { row: first, column: 3, value: Q::one() });
        assert!(solve(&a, &b, &c, 2).unwrap().is_none());
    }
}
