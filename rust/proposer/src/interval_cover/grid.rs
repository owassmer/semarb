//! Exact lot-grid proof. Each split covers all admissible lots, not just a
//! neighborhood of a continuous optimum. In each child write Ax ≤ bλ,
//! including branch limits, with 0 ≤ λ ≤ 1. The origin is always feasible.
//! At any positive optimum λ=1: capacities force zero quantities when λ=0,
//! and otherwise dividing by λ improves any positive solution with λ<1.
//! Thus infeasible children have checked upper zero, never a silent prune.
use super::{invalid, Problem, Program, Result};
use crate::qmath::{q_div, q_floor_on_grid, q_gt, verdict_to_result};
use crate::sparse_portfolio::solve_with_slack_basis;
use exact::num::{PosMag, Q};
use exact::payout::Interval;
use exact::sparse::{check_sparse_lp, SparseCoefficient, SparseMatrix};
use std::collections::BTreeMap;

/// Preorder certificate, left (≤ at) then right (≥ at + quantum).
#[derive(Clone, PartialEq, Eq)]
pub enum Node {
    Split { leg: u64, at: Q },
    Leaf { primal: Vec<Q>, dual: Vec<Q> },
}

#[derive(Clone, PartialEq, Eq)]
pub struct GridCover {
    pub quantities: BTreeMap<u64, Q>,
    pub cells: Vec<(Interval, Q)>,
    pub exceptional: Vec<Q>,
    pub lower: Q,
    pub upper: Q,
    pub proof: Vec<Node>,
}

#[derive(Clone)]
struct Cut {
    j: usize,
    at: Q,
    lower: bool,
}

struct Relaxation {
    matrix: SparseMatrix,
    rhs: Vec<Q>,
    cost: Vec<Q>,
    native: usize,
}

impl Relaxation {
    fn new(lp: &Program, path: &[Cut]) -> Self {
        let scale = lp.native;
        let native = scale + 1;
        let rows = lp.a.rows + path.len() + 1;
        let columns = native + rows;
        let mut coefficients = Vec::new();
        let mut push = |row, column, value: Q| {
            if !value.is_zero() {
                coefficients.push(SparseCoefficient { row, column, value });
            }
        };
        // Replace each original identity slack with −b_i λ + s_i.
        // The original columns and cash objective always retain their order.
        for e in &lp.a.coefficients {
            if e.column < lp.native {
                push(e.row, e.column, e.value.clone());
            } else {
                push(e.row, scale, lp.b[e.row].neg());
                push(e.row, native + e.row, Q::one());
            }
        }
        for (k, bound) in path.iter().enumerate() {
            let row = lp.a.rows + k;
            if bound.lower {
                push(row, bound.j, Q::one().neg());
                push(row, scale, bound.at.clone());
            } else {
                push(row, bound.j, Q::one());
                push(row, scale, bound.at.neg());
            }
            push(row, native + row, Q::one());
        }
        push(rows - 1, scale, Q::one());
        push(rows - 1, columns - 1, Q::one());
        let mut rhs = vec![Q::zero(); rows];
        rhs[rows - 1] = Q::one();
        let mut cost = vec![Q::zero(); columns];
        cost[..lp.native].clone_from_slice(&lp.c[..lp.native]);
        Self {
            matrix: SparseMatrix {
                rows,
                columns,
                coefficients,
            },
            rhs,
            cost,
            native,
        }
    }

    fn bound(&self, x: &[Q], y: &[Q]) -> Result<Q> {
        let check = verdict_to_result(check_sparse_lp(&self.matrix, &self.rhs, &self.cost, x, y))?;
        let value = check.dual_objective.neg();
        if !check.gap.is_zero() || (value.is_positive() && x[self.native - 1] != Q::one()) {
            return Err(invalid("uncertified lot node"));
        }
        Ok(value)
    }
}

struct Grid {
    legs: Vec<(u64, Q)>,
    index: BTreeMap<u64, usize>,
}
impl Grid {
    fn new(p: &Problem, quantum: &BTreeMap<u64, Q>) -> Result<Self> {
        if p.legs.len() != quantum.len() {
            return Err(invalid("lot population"));
        }
        let mut legs = vec![];
        let mut index = BTreeMap::new();
        for leg in &p.legs {
            let step = quantum.get(&leg.id).ok_or_else(|| invalid("missing lot"))?;
            if !step.is_positive() || index.insert(leg.id, legs.len()).is_some() {
                return Err(invalid("invalid lot coordinate"));
            }
            legs.push((leg.id, step.clone()));
        }
        Ok(Self { legs, index })
    }
    fn floor(&self, j: usize, x: &Q) -> Result<Q> {
        let step = &self.legs[j].1;
        Ok(q_floor_on_grid(&q_div(x, step)?, &PosMag::one()).mul(step))
    }
    fn split(&self, x: &[Q]) -> Result<Option<(u64, Q)>> {
        for (j, (id, _)) in self.legs.iter().enumerate() {
            let at = self.floor(j, &x[j])?;
            if at != x[j] {
                return Ok(Some((*id, at)));
            }
        }
        Ok(None)
    }
    fn children(
        &self,
        stack: &mut Vec<Vec<Cut>>,
        mut path: Vec<Cut>,
        leg: u64,
        at: &Q,
    ) -> Result<()> {
        let j = *self
            .index
            .get(&leg)
            .ok_or_else(|| invalid("foreign split coordinate"))?;
        if at.is_negative() || self.floor(j, at)? != *at {
            return Err(invalid("off-grid split"));
        }
        let mut right = path.clone();
        right.push(Cut {
            j,
            at: at.add(&self.legs[j].1),
            lower: true,
        });
        path.push(Cut {
            j,
            at: at.clone(),
            lower: false,
        });
        stack.push(right);
        stack.push(path);
        Ok(())
    }
}

/// Maximize the cash floor over nonnegative multiples of each supplied
/// quantum. The caller must bind fee scope, native tick/lot law and every
/// other order-level constraint. No assumption of integral LP vertices.
pub fn solve_grid(p: &Problem, quantum: &BTreeMap<u64, Q>) -> Result<GridCover> {
    let grid = Grid::new(p, quantum)?;
    let lp = Program::build(p)?;
    // Exact 0-pivot weak-duality certificate when an exception (such as an all-refund void)
    // yields non-positive net cash on every leg: dual y[ex_row] = -1 with x = 0 certifies
    // upper = lower = 0 via `check_sparse_lp` without running simplex on the refund LP.
    if let Some((ex_idx, _)) = lp
        .exceptions
        .iter()
        .enumerate()
        .find(|(_, net)| net.values().all(|v| !v.is_positive()))
    {
        let relaxation = Relaxation::new(&lp, &[]);
        let ex_row = lp.a.rows - lp.exceptions.len() + ex_idx;
        let mut primal = vec![Q::zero(); relaxation.matrix.columns];
        primal[relaxation.matrix.columns - 1] = Q::one();
        let mut dual = vec![Q::zero(); relaxation.matrix.rows];
        dual[ex_row] = Q::one().neg();
        if relaxation.bound(&primal, &dual)?.is_zero() {
            return replay(p, &lp, &grid, vec![Node::Leaf { primal, dual }]);
        }
    }
    let mut stack = vec![vec![]];
    let mut proof = vec![];
    let mut incumbent = Q::zero();
    while let Some(path) = stack.pop() {
        let relaxation = Relaxation::new(&lp, &path);
        let sol = solve_with_slack_basis(
            &relaxation.matrix,
            &relaxation.rhs,
            &relaxation.cost,
            relaxation.native,
        )?;
        let upper = sol.objective.neg();
        if q_gt(&upper, &incumbent) {
            if let Some((leg, at)) = grid.split(&sol.primal)? {
                grid.children(&mut stack, path, leg, &at)?;
                proof.push(Node::Split { leg, at });
                continue;
            }
            incumbent = upper;
        }
        proof.push(Node::Leaf {
            primal: sol.primal,
            dual: sol.dual,
        });
    }
    replay(p, &lp, &grid, proof)
}

// No solver here. Reconstruct every leaf, recover the best feasible witness
// and the maximum dual bound, require them to coincide. Even a zero bound
// on a child is not a quantity witness for that child: hold is global only.
fn replay(p: &Problem, lp: &Program, grid: &Grid, proof: Vec<Node>) -> Result<GridCover> {
    let mut stack = vec![vec![]];
    let mut selected = vec![Q::zero(); p.legs.len()];
    let mut lower = Q::zero();
    let mut upper = Q::zero();
    for node in &proof {
        let path = stack.pop().ok_or_else(|| invalid("trailing lot node"))?;
        match node {
            Node::Split { leg, at } => grid.children(&mut stack, path, *leg, at)?,
            Node::Leaf { primal, dual } => {
                let bound = Relaxation::new(lp, &path).bound(primal, dual)?;
                upper = upper.max(&bound);
                if q_gt(&bound, &lower) && grid.split(primal)?.is_none() {
                    selected.clone_from_slice(&primal[..p.legs.len()]);
                    lower = bound;
                }
            }
        }
    }
    if !stack.is_empty() || lower != upper {
        return Err(invalid("incomplete lot coverage or proof gap"));
    }
    let (quantities, cells, exceptional) = lp.settle(p, &selected, &lower)?;
    Ok(GridCover {
        quantities,
        cells,
        exceptional,
        lower,
        upper,
        proof,
    })
}

pub fn verify_grid(p: &Problem, quantum: &BTreeMap<u64, Q>, c: &GridCover) -> Result<()> {
    let grid = Grid::new(p, quantum)?;
    let lp = Program::build(p)?;
    if replay(p, &lp, &grid, c.proof.clone())? != *c {
        return Err(invalid("grid receipt mismatch"));
    }
    Ok(())
}

#[cfg(test)]
mod grid_perf_tests {
    use super::*;
    use crate::interval_cover::{Leg, Limit, Strip};
    use crate::qmath::q_ratio_u64;
    use exact::liquidity::{ResourceCapacity, RouteCapacity};
    use exact::payout::End;

    #[test]
    fn live_shaped_80_book_281_level_41_cell_interval_cover_uses_checked_face_without_bigint_stall() {
        // Matches live probe-2 S1 scope shape (`books=80 levels=281 cells=41 exceptions=3280`)
        // that previously burned 85.81% of prepare CPU in bigint `Tableau::pivot`.
        let cells = 41usize;
        let books = 80usize;
        let domain: Vec<Interval> = (0..cells)
            .map(|i| {
                let v = Q::from_u64(u64::try_from(i).unwrap());
                Interval {
                    low: End::Closed { value: v.clone() },
                    high: End::Closed { value: v },
                }
            })
            .collect();
        let mut legs = Vec::new();
        let mut resources = Vec::new();
        let mut routes = Vec::new();
        let mut limits = Vec::new();
        let mut lots = BTreeMap::new();
        let mut refund_exception = Vec::new();
        let mut next_id = 1u64;
        for b in 0..books {
            let levels_for_book = if b < 41 { 4 } else { 3 }; // 41*4 + 39*3 = 281 levels
            // Start strikes at cell >= 1 so cell 0 pays 0 on every leg (no free-lunch arbitrage
            // in cell 0, matching live S1 `full_positive=false conditional_positive=false`).
            let strike = 1 + (b % (cells - 1));
            let low = End::Closed {
                value: Q::from_u64(u64::try_from(strike).unwrap()),
            };
            let high = End::Closed {
                value: Q::from_u64(u64::try_from(cells - 1).unwrap()),
            };
            let strip = Strip {
                interval: Interval { low, high },
                payout: Q::one(),
            };
            for lvl in 0..levels_for_book {
                let id = next_id;
                next_id += 1;
                // Realistic decimal-fraction ask prices + fees (no free-lunch arbitrage so
                // ordinary optimum is 0, matching live S1 `full_positive=false conditional_positive=false`).
                let price_cents = 52u64 + u64::try_from((b + lvl * 3) % 40).unwrap();
                let cost = q_ratio_u64(price_cents, 100).unwrap();
                let fee = q_ratio_u64(7, 1000).unwrap();
                let qty = Q::from_u64(10 + u64::try_from(lvl * 5).unwrap());
                resources.push(ResourceCapacity {
                    id,
                    source: id,
                    observation: 1,
                    capacity: qty.clone(),
                });
                routes.push(RouteCapacity {
                    id,
                    resource_id: id,
                    source: id,
                    observation: 1,
                    units: Q::one(),
                    capacity: qty.clone(),
                });
                legs.push(Leg {
                    id,
                    route_id: id,
                    cash: cost.add(&fee).neg(),
                    strips: vec![strip.clone()],
                });
                limits.push(Limit {
                    terms: vec![(id, Q::one())],
                    bound: qty,
                });
                lots.insert(id, Q::one());
                refund_exception.push((id, cost));
            }
        }
        assert_eq!(legs.len(), 281);

        // 1. Refund-bounded full problem must certify exact zero in 0 pivots (1-leaf dual witness).
        let with_refund = Problem {
            domain: domain.clone(),
            legs: legs.clone(),
            resources: resources.clone(),
            routes: routes.clone(),
            reserved: Vec::new(),
            limits: limits.clone(),
            exceptions: vec![refund_exception],
        };
        let started_refund = std::time::Instant::now();
        let full = solve_grid(&with_refund, &lots).expect("refund grid cover");
        assert!(full.lower.is_zero() && full.upper.is_zero());
        assert_eq!(full.proof.len(), 1);
        verify_grid(&with_refund, &lots, &full).expect("verify refund grid cover");
        assert!(
            started_refund.elapsed() < std::time::Duration::from_secs(1),
            "0-pivot refund proof took {:?}",
            started_refund.elapsed()
        );

        // 2. Ordinary (exception-free) 281-level 41-cell rhs=0 relaxation MUST resolve directly
        //    through `numerical::checked_face` (zero silent bigint Tableau fallback) and finish fast.
        let ordinary = Problem {
            domain,
            legs,
            resources,
            routes,
            reserved: Vec::new(),
            limits,
            exceptions: Vec::new(),
        };
        let lp = Program::build(&ordinary).expect("ordinary program");
        let root_rel = Relaxation::new(&lp, &[]);
        let face_started = std::time::Instant::now();
        let checked = crate::sparse_portfolio::checked_face_for_test(
            &root_rel.matrix,
            &root_rel.rhs,
            &root_rel.cost,
            root_rel.native,
        )
        .expect("checked_face must not error");
        assert!(
            checked.is_some(),
            "281-level 41-cell interval_cover root relaxation MUST resolve via numerical::checked_face without falling back to bigint Tableau"
        );
        let ord = solve_grid(&ordinary, &lots).expect("ordinary grid cover");
        assert!(ord.lower.is_zero() && ord.upper.is_zero());
        verify_grid(&ordinary, &lots, &ord).expect("verify ordinary grid cover");
        assert!(
            face_started.elapsed() < std::time::Duration::from_secs(2),
            "281-level 41-cell ordinary interval_cover took {:?}",
            face_started.elapsed()
        );
    }
}
