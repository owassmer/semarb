//! Multi-level, endpoint, execution-resource and review controls. Native
//! quotes below are retained observations, NOT simultaneous or current fills.
use exact::{
    liquidity::{ResourceCapacity, RouteCapacity, RouteUse},
    num::Q,
    payout::{End, Interval},
};
use proposer::{
    interval_cover::{
        payout_rows, solve, solve_grid, verify, verify_grid, Leg, Limit, Node, Problem, Strip,
    },
    q_ratio_u64,
};
use std::collections::BTreeMap;

#[test]
fn exact_lot_coverage_cannot_skip_the_missing_side_of_a_split() {
    let mut p = program(vec![(1, 1, 75, 2, above(8)), (2, 2, 20, 2, through(9))]);
    p.exceptions.push(vec![(1, q(0)), (2, cents(91))]);
    let lots = BTreeMap::from([(1, q(1)), (2, q(1))]);
    let g = solve_grid(&p, &lots).unwrap();
    verify_grid(&p, &lots, &g).unwrap();
    assert!(g.upper.is_zero() && g.lower.is_zero() && g.proof.len() > 1);
    let mut fake = g.clone();
    fake.proof.pop();
    assert!(verify_grid(&p, &lots, &fake).is_err());
    let mut fake = g.clone();
    fake.proof.push(g.proof[0].clone());
    assert!(verify_grid(&p, &lots, &fake).is_err());
    let mut fake = g.clone();
    fake.proof[0] = Node::Split {
        leg: 1,
        at: cents(50),
    };
    assert!(verify_grid(&p, &lots, &fake).is_err());
    let mut fake = g.clone();
    let Node::Leaf { dual, .. } = fake.proof.last_mut().unwrap() else {
        panic!()
    };
    dual.clear();
    assert!(verify_grid(&p, &lots, &fake).is_err());
    let fractional = BTreeMap::from([(1, cents(1)), (2, q(1))]);
    let v = solve_grid(&p, &fractional).unwrap();
    verify_grid(&p, &fractional, &v).unwrap();
    assert!(v.quantities[&1] == cents(182) && v.lower == q_ratio_u64(55, 1000).unwrap());
    assert!(verify_grid(&p, &lots, &v).is_err());
    assert!(solve_grid(&p, &BTreeMap::from([(1, q(1))])).is_err());
    assert!(solve_grid(&p, &BTreeMap::from([(1, q(1)), (2, q(0))])).is_err());
}

#[test]
fn every_small_grid_matches_independent_enumeration() {
    let mut n = 0;
    for a in [21, 60, 77] {
        for b in [10, 33, 51] {
            for x_step in [50, 100, 200] {
                for y_step in [50, 100, 200] {
                    let mut p = program(vec![(1, 1, a, 3, above(8)), (2, 2, b, 5, through(9))]);
                    p.exceptions.push(vec![(1, cents(8)), (2, cents(83))]);
                    let grid = BTreeMap::from([(1, cents(x_step)), (2, cents(y_step))]);
                    let v = solve_grid(&p, &grid).unwrap();
                    verify_grid(&p, &grid, &v).unwrap();
                    let mut best = 0;
                    for i in 0..=300 / x_step {
                        for j in 0..=500 / y_step {
                            let x = x_step * i;
                            let y = y_step * j;
                            let debit = a * x + b * y;
                            let proceeds = (100 * x).min(100 * y).min(8 * x + 83 * y);
                            if proceeds > debit {
                                best = best.max(proceeds - debit);
                            }
                        }
                    }
                    assert!(v.lower == q_ratio_u64(best, 10_000).unwrap() && v.upper == v.lower);
                    n += 1;
                }
            }
        }
    }
    assert_eq!(n, 81);
}

#[test]
fn forecast_vectors_preserve_gross_units_and_ordinary_atoms() {
    let mut p = program(vec![(9, 4, 81, 16, above(54)), (8, 7, 26, 14, through(55))]);
    let rows = payout_rows(&p).unwrap();
    assert_eq!(rows.len(), 5);
    let values: Vec<_> = rows.iter().map(|(_, v)| v.clone()).collect();
    assert!(
        values
            == [
                vec![q(0), q(1)],
                vec![q(0), q(1)],
                vec![q(1), q(1)],
                vec![q(1), q(1)],
                vec![q(1), q(0)]
            ]
    );
    p.legs.reverse();
    p.legs[0].cash = q(999);
    p.routes.clear();
    p.resources.clear();
    let permuted = payout_rows(&p).unwrap();
    for ((c, x), (d, y)) in rows.iter().zip(permuted) {
        assert!(*c == d && x[0] == y[1] && x[1] == y[0]);
    }
}

fn q(n: u64) -> Q {
    Q::from_u64(n)
}
fn cents(n: u64) -> Q {
    q_ratio_u64(n, 100).unwrap()
}
fn all() -> Interval {
    Interval {
        low: End::Unbounded,
        high: End::Unbounded,
    }
}
fn above(x: u64) -> Interval {
    Interval {
        low: End::Open { value: q(x) },
        high: End::Unbounded,
    }
}
fn through(x: u64) -> Interval {
    Interval {
        low: End::Unbounded,
        high: End::Closed { value: q(x) },
    }
}
fn program(rows: Vec<(u64, u64, u64, u64, Interval)>) -> Problem {
    let mut p = Problem {
        domain: vec![all()],
        legs: vec![],
        resources: vec![],
        routes: vec![],
        reserved: vec![],
        limits: vec![],
        exceptions: vec![],
    };
    for (id, seq, ask, size, interval) in rows {
        p.resources.push(ResourceCapacity {
            id,
            source: id,
            observation: seq,
            capacity: q(size),
        });
        p.routes.push(RouteCapacity {
            id,
            resource_id: id,
            source: id,
            observation: seq,
            units: q(1),
            capacity: q(size),
        });
        p.legs.push(Leg {
            id,
            route_id: id,
            cash: cents(ask).neg(),
            strips: vec![Strip {
                interval,
                payout: q(1),
            }],
        });
    }
    p
}

#[test]
fn native_asks_before_and_after_per_contract_debit() {
    // Public type-1 native quotes.jsonl, 2026-12-13 UTC, Seq 13/26 and
    // 25/34 respectively. The intervening $0.01 debit is a cost scenario.
    let atl = program(vec![
        (954926347, 13, 81, 16, above(54)),
        (954926357, 26, 26, 14, through(55)),
    ]);
    let a = solve(&atl).unwrap();
    verify(&atl, &a).unwrap();
    assert!(a.upper.is_zero());
    let mut nhs = program(vec![
        (757582345, 25, 56, 10, above(790000)),
        (769644001, 34, 42, 10, through(990000)),
    ]);
    let b = solve(&nhs).unwrap();
    verify(&nhs, &b).unwrap();
    assert!(b.lower == cents(20) && b.quantities[&757582345] == q(10));
    // Above 790000 is strict, NO above 990000 includes the point 990000.
    let payouts: Vec<_> = b.cells.iter().map(|(_, v)| v.clone()).collect();
    assert!(payouts == [cents(20), cents(20), cents(1020), cents(1020), cents(20)]);
    for leg in &mut nhs.legs {
        leg.cash = leg.cash.sub(&cents(1));
    }
    assert!(verify(&nhs, &b).is_err());
    let net = solve(&nhs).unwrap();
    assert!(net.lower.is_zero() && net.upper.is_zero());
}

#[test]
fn omitted_point_disjoint_domain_and_nonmonotone_review() {
    let mut p = program(vec![(1, 1, 75, 2, above(8)), (2, 2, 20, 2, through(9))]);
    let ordinary = solve(&p).unwrap();
    assert!(ordinary.lower == cents(10));
    // Vancouver review 2026-293: >8 YES 0, >9 YES .09, hence NO .91.
    // Prices and sizes are stresses. A monotone ordinary lower bound cannot
    // be extended through even this one review vector.
    p.exceptions.push(vec![(2, cents(91)), (1, q(0))]);
    assert!(verify(&p, &ordinary).is_err());
    let reviewed = solve(&p).unwrap();
    verify(&p, &reviewed).unwrap();
    // Equal quantities lose, but that is NOT an upper on every competitor.
    // At x=.91y we maximize min(x,.91y)−.75x−.20y. The LP earns .055
    // at x=1.82,y=2; no positive integral pair exists at these capacities.
    assert!(reviewed.lower == q_ratio_u64(55, 1000).unwrap());
    assert!(reviewed.quantities[&1] == cents(182) && reviewed.quantities[&2] == q(2));
    for x in 0..=2 {
        for y in 0..=2 {
            let receipts = (100 * x).min(91 * y);
            assert!(receipts <= 75 * x + 20 * y);
        }
    }
    p.legs[0].cash = cents(79).neg();
    assert!(solve(&p).unwrap().upper.is_zero());
    p.legs[0].cash = cents(75).neg();
    p.exceptions[0].pop();
    assert!(solve(&p).is_err());
    p.exceptions.clear();
    p.legs[1].strips[0].interval.high = End::Open { value: q(8) };
    let gapped = solve(&p).unwrap();
    assert!(gapped.upper.is_zero());
    p.domain = vec![
        Interval {
            low: End::Unbounded,
            high: End::Open { value: q(8) },
        },
        above(8),
        above(8),
    ];
    let no_point = solve(&p).unwrap();
    assert!(no_point.lower == cents(10));
    assert_eq!(no_point.cells.len(), 2);
    p.domain.push(Interval {
        low: End::Closed { value: q(8) },
        high: End::Closed { value: q(8) },
    });
    assert!(solve(&p).unwrap().upper.is_zero());
    p.domain.push(Interval {
        low: End::Open { value: q(8) },
        high: End::Closed { value: q(8) },
    });
    assert!(solve(&p).is_err());
}

#[test]
fn mirrors_existing_reservations_and_general_shared_limits_are_not_free_depth() {
    let mut p = program(vec![(31, 9, 20, 8, above(0)), (42, 9, 30, 8, through(0))]);
    p.resources.pop();
    p.routes[1].resource_id = 31;
    p.routes[1].source = 31;
    p.routes[1].units = q(2);
    p.reserved.push(RouteUse {
        route_id: 31,
        quantity: q(2),
    });
    // x+2y≤6 and both cells must be covered. Best x=y=2.
    let c = solve(&p).unwrap();
    verify(&p, &c).unwrap();
    assert!(c.lower == q(1) && c.quantities[&42] == q(2) && c.quantities[&31] == q(2));
    p.limits.push(Limit {
        terms: vec![(31, cents(20)), (42, cents(30))],
        bound: cents(75),
    });
    let c = solve(&p).unwrap();
    assert!(c.lower == cents(75));
    let mut bad = c.clone();
    bad.quantities.insert(42, q(2));
    assert!(verify(&p, &bad).is_err());
    let mut bad = c.clone();
    bad.cells.pop();
    assert!(verify(&p, &bad).is_err());
    let mut bad = c.clone();
    bad.upper = bad.upper.add(&q(1));
    assert!(verify(&p, &bad).is_err());
    let mut bad = c.clone();
    bad.primal[0] = q(8);
    assert!(verify(&p, &bad).is_err());
    let mut bad = c.clone();
    bad.dual.fill(Q::zero());
    assert!(verify(&p, &bad).is_err());
    p.routes[1].observation = 10;
    assert!(solve(&p).is_err());
    p.routes[1].observation = 9;
    p.reserved[0].quantity = q(9);
    assert!(solve(&p).is_err());
}

#[test]
fn every_level_and_overlaid_signed_strip_counts() {
    let mut p = program(vec![
        (101, 1, 30, 3, above(54)),
        (102, 2, 45, 7, above(54)),
        (103, 3, 60, 5, above(54)),
        (201, 4, 40, 8, through(54)),
    ]);
    // A spread can be declared as an additive signed overlay; two opposing
    // strips must cancel even when their endpoint splits an existing cell.
    for payout in [q(3), q(3).neg()] {
        p.legs[1].strips.push(Strip {
            interval: above(60),
            payout,
        });
    }
    let a = solve(&p).unwrap();
    verify(&p, &a).unwrap();
    assert!(
        a.lower == cents(165)
            && a.quantities[&101] == q(3)
            && a.quantities[&102] == q(5)
            && a.quantities[&103].is_zero()
    );
    p.legs.reverse();
    p.routes.reverse();
    p.resources.reverse();
    let b = solve(&p).unwrap();
    assert!(a.quantities == b.quantities && a.lower == b.lower && a.cells == b.cells);
    p.legs[0].id = p.legs[1].id;
    assert!(solve(&p).is_err());
}
