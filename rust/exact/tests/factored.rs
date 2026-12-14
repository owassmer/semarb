//! Controls for the factored joint-growth bounds: the scope-by-scope minimum equals the minimum
//! over every listed joint world, a dual that holds there establishes its bound, and forged
//! duals, uncovering breakpoints and laws outside the family are refused.

use exact::certificate::{RejectReason, Verdict, WitnessKind};
use exact::factored::{
    check_factored_lower, check_factored_upper, secant_minimum, secants, wealth_range,
    FactoredDomain, FactoredDual, FactoredLeg, FactoredPoint, FactoredScope, FactoredTerm,
};
use exact::num::{PosMag, Sign, Q};

fn q(numerator: i64, denominator: u64) -> Q {
    let sign = if numerator < 0 { Sign::Neg } else { Sign::Pos };
    Q::from_u64_ratio(
        sign,
        numerator.unsigned_abs(),
        PosMag::from_u64(denominator).expect("positive denominator"),
    )
}

fn term(row: usize, world: usize, legs: &[usize], coefficient: Q) -> FactoredTerm {
    FactoredTerm {
        row,
        world,
        legs: legs.to_vec(),
        coefficient,
    }
}

/// Two scopes: a three-world scope with two legs and a term coupling both legs, and a two-world
/// scope with one leg. Three credal rows span both scopes.
fn domain() -> FactoredDomain {
    let a = FactoredScope {
        worlds: 3,
        base: vec![q(1, 10), q(0, 1), q(-1, 20)],
        continuation: vec![q(0, 1), q(1, 100), q(-1, 50)],
        legs: vec![
            FactoredLeg {
                column: 0,
                cash: vec![q(3, 10), q(-2, 10), q(-1, 10)],
            },
            FactoredLeg {
                column: 1,
                cash: vec![q(-1, 10), q(1, 10), q(2, 10)],
            },
        ],
        terms: vec![
            term(1, 0, &[0], q(1, 1)),
            term(0, 1, &[], q(1, 1)),
            term(1, 2, &[1], q(-1, 2)),
            term(2, 2, &[0, 1], q(1, 1)),
        ],
    };
    let b = FactoredScope {
        worlds: 2,
        base: vec![q(1, 20), q(-1, 40)],
        continuation: vec![q(0, 1), q(0, 1)],
        legs: vec![FactoredLeg {
            column: 2,
            cash: vec![q(-1, 5), q(1, 5)],
        }],
        terms: vec![term(0, 0, &[], q(1, 2)), term(1, 1, &[0], q(1, 1))],
    };
    FactoredDomain {
        free_wealth: q(1, 1),
        scopes: vec![a, b],
        bounds: vec![q(1, 4), q(1, 10), q(1, 20)],
        columns: 3,
    }
}

/// Every joint world: a world of each scope and every assignment of each scope's bits.
fn every_point(domain: &FactoredDomain) -> Vec<FactoredPoint> {
    let mut points = vec![FactoredPoint {
        worlds: Vec::new(),
        fills: Vec::new(),
    }];
    for scope in &domain.scopes {
        let mut next = Vec::new();
        for prefix in &points {
            for w in 0..scope.worlds {
                for mask in 0u32..(1u32 << scope.legs.len()) {
                    let mut point = prefix.clone();
                    point.worlds.push(w);
                    point
                        .fills
                        .push((0..scope.legs.len()).map(|l| mask & (1 << l) != 0).collect());
                    next.push(point);
                }
            }
        }
        points = next;
    }
    points
}

/// Wealth, continuation and row activity of one joint world, computed from the definitions.
fn evaluate(domain: &FactoredDomain, candidate: &[Q], point: &FactoredPoint) -> (Q, Q, Vec<Q>) {
    let mut wealth = domain.free_wealth.clone();
    let mut continuation = Q::zero();
    let mut rows = vec![Q::zero(); domain.bounds.len()];
    for (s, scope) in domain.scopes.iter().enumerate() {
        let w = point.worlds[s];
        wealth = wealth.add(&scope.base[w]);
        continuation = continuation.add(&scope.continuation[w]);
        for (l, leg) in scope.legs.iter().enumerate() {
            if point.fills[s][l] {
                wealth = wealth.add(&candidate[leg.column].mul(&leg.cash[w]));
            }
        }
        for t in &scope.terms {
            if t.world == w && t.legs.iter().all(|&l| point.fills[s][l]) {
                rows[t.row] = rows[t.row].add(&t.coefficient);
            }
        }
    }
    (wealth, continuation, rows)
}

fn brute_secant_minimum(
    domain: &FactoredDomain,
    intercept: &Q,
    slope: &Q,
    candidate: &[Q],
    duals: &[Q],
) -> Q {
    let mut best: Option<Q> = None;
    for point in every_point(domain) {
        let (wealth, continuation, rows) = evaluate(domain, candidate, &point);
        let mut value = intercept.add(&slope.mul(&wealth)).add(&continuation);
        for (r, a) in rows.iter().enumerate() {
            value = value.sub(&duals[r].mul(a));
        }
        best = Some(match best {
            None => value,
            Some(b) => b.min(&value),
        });
    }
    best.expect("a joint world")
}

#[test]
fn the_scope_by_scope_minimum_is_the_minimum_over_every_joint_world() {
    let domain = domain();
    let candidate = vec![q(1, 2), q(1, 1), q(2, 1)];
    let duals = vec![q(1, 3), q(1, 5), q(2, 7)];
    for (intercept, slope) in [
        (q(0, 1), q(1, 2)),
        (q(-1, 3), q(1, 1)),
        (q(1, 7), q(5, 3)),
        (q(2, 1), q(-1, 3)),
    ] {
        let factored = secant_minimum(&domain, &intercept, &slope, &candidate, &duals);
        let listed = brute_secant_minimum(&domain, &intercept, &slope, &candidate, &duals);
        assert!(factored == listed, "a secant's factored minimum differs from the listed one");
    }
    // 3 · 4 · 2 · 2 = 48 joint worlds were listed for each secant.
    assert_eq!(every_point(&domain).len(), 48);
}

fn covering_breakpoints(domain: &FactoredDomain, candidate: &[Q]) -> Vec<Q> {
    let (low, high) = wealth_range(domain, candidate);
    // Breakpoints from the least to the greatest wealth in equal steps.
    let steps = 16u64;
    let width = high.sub(&low);
    (0..=steps)
        .map(|k| {
            low.add(&width.mul(&Q::from_u64_ratio(
                Sign::Pos,
                k,
                PosMag::from_u64(steps).expect("positive"),
            )))
        })
        .collect()
}

/// The best normalization dual with every row dual given: the least minorant difference over
/// every joint world.
fn tightest_normalization(domain: &FactoredDomain, candidate: &[Q], dual: &FactoredDual) -> Q {
    let pieces = match secants(&dual.breakpoints, dual.log_terms) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted { .. } | Verdict::Rejected { .. } => panic!("valid breakpoints"),
    };
    pieces
        .iter()
        .map(|(a, b)| secant_minimum(domain, a, b, candidate, &dual.rows))
        .reduce(|x, y| x.min(&y))
        .expect("a secant")
}

#[test]
fn a_dual_that_holds_at_every_joint_world_bounds_every_law_from_below() {
    let domain = domain();
    let candidate = vec![q(1, 2), q(1, 1), q(2, 1)];
    let mut dual = FactoredDual {
        normalization: Q::zero(),
        rows: vec![q(1, 3), q(1, 5), q(2, 7)],
        breakpoints: covering_breakpoints(&domain, &candidate),
        log_terms: 24,
    };
    dual.normalization = tightest_normalization(&domain, &candidate, &dual);
    let checked = match check_factored_lower(&domain, &candidate, &dual) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
            panic!("the tightest normalization holds at every joint world")
        }
    };
    // Any law in the family has expected log value at least the bound: one that meets every
    // row, on four joint worlds.
    let points = every_point(&domain);
    let pick = |worlds: [usize; 2], fills: [&[bool]; 2]| {
        points
            .iter()
            .position(|p| p.worlds == worlds && p.fills[0] == fills[0] && p.fills[1] == fills[1])
            .expect("listed")
    };
    let support = vec![
        points[pick([1, 0], [&[false, false], &[false]])].clone(),
        points[pick([0, 1], [&[true, false], &[true]])].clone(),
        points[pick([2, 0], [&[true, true], &[false]])].clone(),
        points[pick([1, 1], [&[false, true], &[true]])].clone(),
    ];
    let law = vec![q(1, 4), q(1, 4), q(1, 4), q(1, 4)];
    let upper = match check_factored_upper(&domain, &candidate, &support, &law, 24) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted { .. } | Verdict::Rejected { .. } => panic!("the law meets every row"),
    };
    assert!(!matches!(checked.lower.compare(&upper), exact::num::Cmp::Greater));

    // A normalization above the least difference is refuted at the secant that fails.
    let mut forged = dual.clone();
    forged.normalization = dual.normalization.add(&q(1, 1_000_000));
    assert!(matches!(
        check_factored_lower(&domain, &candidate, &forged),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            ..
        }
    ));
    // A negative row dual is no dual of a `>=` row.
    let mut negative = dual.clone();
    negative.rows[1] = q(-1, 5);
    assert!(matches!(
        check_factored_lower(&domain, &candidate, &negative),
        Verdict::Rejected {
            reason: RejectReason::NegativeQuantity
        }
    ));
}

#[test]
fn breakpoints_that_miss_some_joint_wealth_carry_no_minorant() {
    let domain = domain();
    let candidate = vec![q(1, 2), q(1, 1), q(2, 1)];
    let mut breakpoints = covering_breakpoints(&domain, &candidate);
    breakpoints.pop();
    let dual = FactoredDual {
        normalization: q(-10, 1),
        rows: vec![Q::zero(); 3],
        breakpoints,
        log_terms: 24,
    };
    assert!(matches!(
        check_factored_lower(&domain, &candidate, &dual),
        Verdict::Rejected {
            reason: RejectReason::LogDomain
        }
    ));
}

#[test]
fn a_law_that_misses_a_row_is_outside_the_family() {
    let domain = domain();
    let candidate = vec![q(1, 2), q(1, 1), q(2, 1)];
    // All mass on one joint world where row 0 (bound 1/4) has no activity.
    let support = vec![FactoredPoint {
        worlds: vec![0, 1],
        fills: vec![vec![false, false], vec![false]],
    }];
    assert!(matches!(
        check_factored_upper(&domain, &candidate, &support, &[Q::one()], 24),
        Verdict::Refuted {
            kind: WitnessKind::InvalidProbabilityProjection,
            ..
        }
    ));
}

#[test]
fn a_joint_world_of_nonpositive_wealth_has_no_logarithm() {
    let mut domain = domain();
    domain.free_wealth = q(1, 100);
    let candidate = vec![q(4, 1), q(4, 1), q(4, 1)];
    let dual = FactoredDual {
        normalization: q(-10, 1),
        rows: vec![Q::zero(); 3],
        breakpoints: vec![q(1, 1), q(2, 1)],
        log_terms: 24,
    };
    assert!(matches!(
        check_factored_lower(&domain, &candidate, &dual),
        Verdict::Refuted {
            kind: WitnessKind::NonPositiveWealth,
            ..
        }
    ));
}
