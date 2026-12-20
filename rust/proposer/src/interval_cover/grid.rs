//! Exact lot-grid proof. Each split covers all admissible lots, not just a
//! neighborhood of a continuous optimum. In each child write Ax ≤ bλ,
//! including branch limits, with 0 ≤ λ ≤ 1. The origin is always feasible.
//! At any positive optimum λ=1: capacities force zero quantities when λ=0,
//! and otherwise dividing by λ improves any positive solution with λ<1.
//! Thus infeasible children have checked upper zero, never a silent prune.
use super::{invalid, Problem, Program, Result};
use crate::qmath::{q_div, q_floor_on_grid, q_gt, verdict_to_result};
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
    // Exact 0-pivot weak-duality certificate when any ordinary cell OR exception (such as an
    // all-refund void) yields non-positive net cash on every leg: lifts unit dual weight directly
    // onto `check_sparse_lp` with zero LP solves.
    if let Some((primal, dual)) = lp.zero_certificate(0, true) {
        let relaxation = Relaxation::new(&lp, &[]);
        if relaxation.bound(&primal, &dual)?.is_zero() {
            return replay(p, &lp, &grid, vec![Node::Leaf { primal, dual }]);
        }
    }
    let mut stack: Vec<Vec<Cut>> = vec![vec![]];
    let mut proof = vec![];
    let mut incumbent = Q::zero();
    while let Some(path) = stack.pop() {
        let cuts: Vec<(usize, Q, bool)> = path
            .iter()
            .map(|c| (c.j, c.at.clone(), c.lower))
            .collect();
        let (primal, dual, objective) = lp.solve_lifted(&cuts, true)?;
        let upper = objective.neg();
        if q_gt(&upper, &incumbent) {
            if let Some((leg, at)) = grid.split(&primal)? {
                grid.children(&mut stack, path, leg, &at)?;
                proof.push(Node::Split { leg, at });
                continue;
            }
            incumbent = upper;
        }
        proof.push(Node::Leaf { primal, dual });
    }
    replay(p, &lp, &grid, proof)
}

// No solver here. Reconstruct every leaf, recover the best feasible witness
// and the maximum dual bound, require them to coincide. Even a zero bound
// on a child is not a quantity witness for that child: hold is global only.
fn replay(p: &Problem, lp: &Program, grid: &Grid, proof: Vec<Node>) -> Result<GridCover> {
    let mut stack: Vec<Vec<Cut>> = vec![vec![]];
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

    #[test]
    fn live_shaped_8_book_29_level_4179_cell_interval_cover_lifts_exact_certificate_in_milliseconds() {
        // Matches live probe-2 S1 scope (`books=8 levels=29 cells=4179 exceptions=16`) that stalled
        // `prepare` for 280s+ when pivoting an 8,358-row telescoping chain in `Dictionary`.
        // Includes both long and short/offsetting legs so NO single cell/exception is all-<= 0,
        // exercising the full reduced LP + O(cells) telescoping dual lift + exact `verify_grid`.
        let n_cells = 4_179usize;
        let domain: Vec<Interval> = (0..n_cells)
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
        let mut lots = BTreeMap::new();
        let mut next_id = 1u64;
        // 8 books (4 long on [2000..4178], 4 complementary long on [0..1999]) -> 29 total levels,
        // where cell 0..1999 pays +1 on books 4..7 and cell 2000..4178 pays +1 on books 0..3.
        for b in 0..8usize {
            let levels_for_book = if b < 5 { 4 } else { 3 }; // 5*4 + 3*3 = 29 levels
            let (lo_i, hi_i) = if b < 4 {
                (2_000u64, u64::try_from(n_cells - 1).unwrap())
            } else {
                (0u64, 1_999u64)
            };
            let strip = Strip {
                interval: Interval {
                    low: End::Closed { value: Q::from_u64(lo_i) },
                    high: End::Closed { value: Q::from_u64(hi_i) },
                },
                payout: Q::one(),
            };
            for lvl in 0..levels_for_book {
                let id = next_id;
                next_id += 1;
                // Slightly overpriced sums (52..60c each) so no cell is all-<= 0 yet optimum is 0,
                // except make level 0 of book 0 and book 4 sum to 94c (positive arb!) in sub-test 2.
                let cents = 52u64 + u64::try_from((b + lvl * 2) % 9).unwrap();
                let cost = q_ratio_u64(cents, 100).unwrap();
                resources.push(ResourceCapacity {
                    id,
                    source: id,
                    observation: 1,
                    capacity: Q::from_u64(25),
                });
                routes.push(RouteCapacity {
                    id,
                    resource_id: id,
                    source: id,
                    observation: 1,
                    units: Q::one(),
                    capacity: Q::from_u64(25),
                });
                legs.push(Leg {
                    id,
                    route_id: id,
                    cash: cost.neg(),
                    strips: vec![strip.clone()],
                });
                lots.insert(id, Q::one());
            }
        }
        // 16 non-all-negative exceptions (paying +1 on one half, 0 on the other).
        let exceptions: Vec<Vec<(u64, Q)>> = (0..16usize)
            .map(|e| {
                legs.iter()
                    .enumerate()
                    .map(|(idx, l)| {
                        let pay = if (idx < 16) == (e % 2 == 0) {
                            Q::one()
                        } else {
                            Q::zero()
                        };
                        (l.id, pay)
                    })
                    .collect()
            })
            .collect();
        let limits = vec![Limit {
            terms: legs.iter().map(|l| (l.id, Q::one())).collect(),
            bound: Q::from_u64(100),
        }];
        let zero_problem = Problem {
            domain: domain.clone(),
            legs: legs.clone(),
            resources: resources.clone(),
            routes: routes.clone(),
            reserved: Vec::new(),
            limits: limits.clone(),
            exceptions: exceptions.clone(),
        };
        let t0 = std::time::Instant::now();
        let grid_zero = solve_grid(&zero_problem, &lots).expect("4179-cell zero-arb solve_grid");
        let elapsed_zero = t0.elapsed();
        assert!(grid_zero.lower.is_zero() && grid_zero.upper.is_zero());
        verify_grid(&zero_problem, &lots, &grid_zero).expect("verify 4179-cell zero-arb grid");
        assert!(
            elapsed_zero < std::time::Duration::from_millis(500),
            "4179-cell zero-arb solve_grid took {elapsed_zero:?} (expected < 500 ms)"
        );

        // Positive-arbitrage 4,179-cell control (book 0 lvl 0 = 45c + book 4 lvl 0 = 47c -> +8c/lot):
        // exercises full nonzero primal+dual telescoping lift across all 4,179 cells + verify_grid + verify!
        let mut arb_legs = legs;
        arb_legs[0].cash = q_ratio_u64(45, 100).unwrap().neg();
        arb_legs[16].cash = q_ratio_u64(47, 100).unwrap().neg();
        let arb_problem = Problem {
            domain,
            legs: arb_legs,
            resources,
            routes,
            reserved: Vec::new(),
            limits,
            exceptions,
        };
        let t1 = std::time::Instant::now();
        let grid_arb = solve_grid(&arb_problem, &lots).expect("4179-cell arb solve_grid");
        let cont_arb = crate::interval_cover::solve(&arb_problem).expect("4179-cell arb solve");
        let elapsed_arb = t1.elapsed();
        assert!(
            grid_arb.lower == Q::from_u64(2) && grid_arb.upper == Q::from_u64(2),
            "expected exact +$2.00 arb across 25 lots * $0.08, got {}..{}",
            crate::qmath::q_to_ratio_string(&grid_arb.lower),
            crate::qmath::q_to_ratio_string(&grid_arb.upper)
        );
        assert!(cont_arb.lower == Q::from_u64(2) && cont_arb.upper == Q::from_u64(2));
        verify_grid(&arb_problem, &lots, &grid_arb).expect("verify 4179-cell arb grid");
        crate::interval_cover::verify(&arb_problem, &cont_arb).expect("verify 4179-cell arb cont");
        assert!(
            elapsed_arb < std::time::Duration::from_millis(500),
            "4179-cell positive-arb solve_grid+solve took {elapsed_arb:?} (expected < 500 ms)"
        );
    }
}
