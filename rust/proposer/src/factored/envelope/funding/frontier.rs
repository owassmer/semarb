//! A convexity row allocates at most one unit of weight among its
//! offers, with unused weight at (0,0). If each row draws from at most
//! one shared resource, its lower convex hull gives the exact cost of
//! every intermediate draw. Merge the increasing slopes per resource.
//! A credit is a negative draw, so start at the leftmost vertex even
//! when that vertex costs money. Multi-resource blocks need the joint LP.
use super::*;
use crate::qmath::q_cmp;
use std::collections::BTreeMap;

struct Vertex {
    column: usize,
    draw: Q,
    cost: Q,
}

struct Edge {
    from: usize,
    to: usize,
    width: Q,
    slope: Q,
}

fn hull(mut vertices: Vec<Vertex>) -> Result<(Vertex, Vec<Edge>)> {
    vertices.sort_by(|a, b| q_cmp(&a.draw, &b.draw).then_with(|| q_cmp(&a.cost, &b.cost)));
    vertices.dedup_by(|a, b| a.draw == b.draw);
    let mut chain = Vec::<Vertex>::new();
    let mut edges = Vec::<Edge>::new();
    for point in vertices {
        while let Some(last) = chain.last() {
            let width = point.draw.sub(&last.draw);
            let slope = q_div(&point.cost.sub(&last.cost), &width)?;
            if edges.last().is_none_or(|edge| q_lt(&edge.slope, &slope)) {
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

pub(super) fn solve(
    a: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    resources: usize,
) -> Result<Option<SparseSolution>> {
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
        // The convexity slack itself is the zero offer.
        offers.push(Vertex { column: native + row, draw: Q::zero(), cost: Q::zero() });
        let (start, edges) = hull(offers)?;
        primal[start.column] = Q::one();
        if let Some(i) = resource {
            remaining[i] = remaining[i].sub(&start.draw);
            markets.entry(i).or_default().extend(edges);
        }
    }
    let mut dual = vec![Q::zero(); a.rows];
    for (resource, mut edges) in markets {
        check_deadline()?;
        edges.sort_by(|a, b| q_cmp(&a.slope, &b.slope));
        let cash = &mut remaining[resource];
        for edge in edges {
            if !edge.slope.is_negative() {
                break;
            }
            if q_lt(cash, &edge.width) {
                let fraction = q_div(cash, &edge.width)?;
                primal[edge.from] = Q::one().sub(&fraction);
                primal[edge.to] = fraction;
                *cash = Q::zero();
                dual[resource] = edge.slope;
                break;
            }
            primal[edge.from] = Q::zero();
            primal[edge.to] = Q::one();
            *cash = cash.sub(&edge.width);
        }
    }
    primal[native..native + resources].clone_from_slice(&remaining);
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

#[cfg(test)]
mod tests {
    use super::*;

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
