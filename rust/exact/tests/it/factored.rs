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
        atoms: Vec::new(),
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
    for atom in &domain.atoms {
        if atom.tests.iter().all(|test| test.worlds.contains(&point.worlds[test.scope])) {
            rows[atom.row] = rows[atom.row].add(&atom.coefficient);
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
fn a_shared_law_keeps_partial_assignments_and_mixed_product_rows_exact() {
    use exact::factored::joint::{JointAtom, WorldTest};
    let mut d = domain();
    d.atoms.push(JointAtom {
        row: 2,
        coefficient: q(-1, 7),
        tests: vec![
            WorldTest {
                scope: 0,
                worlds: vec![2],
            },
            WorldTest {
                scope: 1,
                worlds: vec![0],
            },
        ],
    });
    let x = [q(1, 2), q(1, 1), q(2, 1)];
    let law = [q(1, 7), q(0, 1), q(1, 3), q(11, 21)];
    let point = |a, b, c| FactoredPoint {
        worlds: vec![2, b],
        fills: vec![vec![true, a], vec![c]],
    };
    // Hold each of the two scopes fixed in turn. Vary both the world and
    // the bits of the other, then vary only its product at a fixed world.
    for mut support in [
        // Overlapping local runs, unequal masses and an interior zero.
        [
            point(true, 0, true),
            point(true, 1, false),
            point(false, 1, false),
            point(false, 1, true),
        ],
        [
            point(true, 0, true),
            point(true, 1, false),
            point(true, 0, true),
            point(true, 1, true),
        ],
        [
            point(true, 0, true),
            point(false, 0, true),
            point(true, 0, true),
            point(false, 0, true),
        ],
        [
            point(true, 1, false),
            point(true, 1, false),
            point(true, 1, false),
            point(true, 1, false),
        ],
    ] {
        let mut expected = Q::zero();
        d.bounds.fill(Q::zero());
        for (p, mass) in support.iter().zip(&law) {
            let (wealth, continuation, rows) = evaluate(&d, &x, p);
            let Opt::Some { value: log } = log_interval(&wealth, 8) else {
                panic!("the portfolio is solvent")
            };
            expected = expected.add(&mass.mul(&log.upper.add(&continuation)));
            for (bound, activity) in d.bounds.iter_mut().zip(rows) {
                *bound = bound.add(&mass.mul(&activity));
            }
        }
        assert!(matches!(check_factored_upper(&d,&x,&support,&law,8),
            Verdict::Established {checked} if checked == expected));
        for row in 0..d.bounds.len() {
            let saved = d.bounds[row].clone();
            d.bounds[row] = saved.add(&q(1, 1_000_000));
            assert!(matches!(
                check_factored_upper(&d, &x, &support, &law, 8),
                Verdict::Refuted {
                    kind: WitnessKind::InvalidProbabilityProjection,
                    ..
                }
            ));
            d.bounds[row] = saved;
        }
        let mut bad = law.clone();
        bad[1] = Q::one();
        assert!(matches!(
            check_factored_upper(&d, &x, &support, &bad, 8),
            Verdict::Rejected {
                reason: RejectReason::InvalidProbabilityLaw
            }
        ));
        support[1].fills[0].pop();
        assert!(matches!(
            check_factored_upper(&d, &x, &support, &law, 8),
            Verdict::Rejected {
                reason: RejectReason::DimensionMismatch
            }
        ));
    }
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

use exact::factored::{
    check_factored_affine, contingent_surplus, same_law_lower, same_law_partition_lower, HoldRegion,
};
use exact::logarithm::log_interval;
use exact::opt::Opt;

fn relative_dual(rows: Vec<Q>, breakpoints: Vec<Q>) -> FactoredDual {
    FactoredDual {
        normalization: q(1_000_000, 1), // ignored, even if the proposer forges it
        rows,
        breakpoints,
        log_terms: 8,
    }
}

fn established<T>(v: Verdict<T>) -> T {
    match v {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { .. } | Verdict::Refuted { .. } => {
            panic!("expected a valid certificate")
        }
    }
}

#[test]
fn positive_improvement_with_shared_wealth_and_a_tie_on_no_fill() {
    // Both portfolios share inventory, and its continuation varies by 200.
    // The new fill earns 1/10 in either world, with probability at least 1/2.
    let mut d = FactoredDomain {
        atoms: Vec::new(),
        free_wealth: Q::one(),
        columns: 1,
        scopes: vec![FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::one()],
            continuation: vec![q(-100, 1), q(100, 1)],
            legs: vec![FactoredLeg {
                column: 0,
                cash: vec![q(1, 10); 2],
            }],
            terms: vec![term(0, 0, &[0], Q::one()), term(0, 1, &[0], Q::one())],
        }],
        bounds: vec![q(1, 2)],
    };
    let x = [Q::one()];
    let h = [Q::zero()];
    let mut dual = relative_dual(vec![q(1, 25)], (10..=21).map(|i| q(i, 10)).collect());
    let lower = established(same_law_lower(&d, &x, &h, &dual));
    // The conditional anchor leaves just the logarithm enclosure error.
    assert!(lower.sub(&q(19999, 1_000_000)).is_positive());
    assert!(!lower.sub(&q(1, 50)).is_positive());
    assert!(established(contingent_surplus(&d, &x, &h)));
    assert!(!established(contingent_surplus(&d, &h, &h)));
    d.scopes[0].continuation = vec![Q::zero(); 2];
    assert!(established(same_law_lower(&d, &x, &h, &dual)) == lower);
    d.bounds[0] = Q::zero();
    assert!(!established(same_law_lower(&d, &x, &h, &dual)).is_positive());
    d.scopes[0].legs[0].cash[1] = Q::zero();
    assert!(!established(contingent_surplus(&d, &x, &h)));
    d.scopes[0].legs[0].cash[1] = q(-1, 10);
    assert!(!established(contingent_surplus(&d, &x, &h)));
    dual.rows[0] = q(-1, 10);
    assert!(matches!(
        same_law_lower(&d, &x, &h, &dual),
        Verdict::Rejected {
            reason: RejectReason::NegativeQuantity
        }
    ));
}

fn log_upper(x: &Q) -> Q {
    match log_interval(x, 12) {
        Opt::Some { value } => value.upper,
        Opt::None => panic!("positive wealth"),
    }
}

#[test]
fn each_joint_point_bounds_the_certificate_for_either_product_sign_and_region_multiplier() {
    let x = [q(1, 2), q(1, 1), q(2, 1)];
    let h = [q(3, 4), q(1, 4), q(1, 2)];
    for coefficient in [q(1, 1), q(-1, 1)] {
        let mut d = domain();
        use exact::factored::joint::{JointAtom, WorldTest};
        d.scopes[0].terms[3].coefficient = coefficient.clone();
        d.atoms.push(JointAtom {
            row: 2,
            coefficient,
            tests: vec![
                WorldTest { scope: 0, worlds: vec![1, 2] },
                WorldTest { scope: 1, worlds: vec![0] },
            ],
        });
        let dual = relative_dual(
            vec![q(1, 9), q(1, 5), q(2, 5)],
            covering_breakpoints(&d, &x),
        );
        let (low, high) = wealth_range(&d, &h);
        let mut regions = vec![
            HoldRegion {
                upper: Q::one(),
                tangent: low,
                multiplier: q(1, 8),
            },
            HoldRegion {
                upper: high,
                tangent: Q::one(),
                multiplier: q(-1, 7),
            },
        ];
        for point in every_point(&d) {
            let (wx, continuation, row) = evaluate(&d, &x, &point);
            let (wh, _, _) = evaluate(&d, &h, &point);
            // The point mass is feasible with exactly this RHS.
            d.bounds = row;
            let (absolute, normalization) = established(check_factored_affine(&d, &x, &dual));
            assert!(!absolute.lower.sub(&log_upper(&wx).add(&continuation)).is_positive());
            let mut proof = dual.clone();
            proof.normalization = normalization;
            let checked = established(check_factored_lower(&d, &x, &proof));
            assert!(checked.lower == absolute.lower);
            let upper = log_upper(&wx).add(&match log_interval(&wh, 12) {
                Opt::Some { value } => value.lower.neg(),
                Opt::None => panic!("positive hold"),
            });
            for checked in [
                same_law_lower(&d, &x, &h, &dual),
                same_law_partition_lower(&d, &x, &h, &dual, &regions),
            ] {
                assert!(!established(checked).sub(&upper).is_positive());
            }
        }
        assert!(matches!(
            same_law_partition_lower(&d, &x, &h, &dual, &regions[..1]),
            Verdict::Rejected { .. }
        ));
        regions[0].tangent = Q::zero();
        assert!(matches!(
            same_law_partition_lower(&d, &x, &h, &dual, &regions),
            Verdict::Rejected { .. }
        ));
        assert!(matches!(
            same_law_lower(&d, &x, &h[..2], &dual),
            Verdict::Rejected { .. }
        ));
        assert!(matches!(
            same_law_lower(&d, &x, &[q(10, 1), Q::one(), Q::one()], &dual),
            Verdict::Refuted {
                kind: WitnessKind::NonPositiveWealth,
                ..
            }
        ));
    }
}

#[test]
fn a_coupled_fill_of_arbitrary_width_does_not_enumerate_masks() {
    let size = 513;
    let d = FactoredDomain {
        atoms: Vec::new(),
        free_wealth: Q::one(),
        columns: 1,
        scopes: vec![FactoredScope {
            worlds: 1,
            base: vec![Q::zero()],
            continuation: vec![q(1, 7)],
            legs: vec![
                FactoredLeg {
                    column: 0,
                    cash: vec![q(1, 513)]
                };
                size
            ],
            terms: vec![term(0, 0, &(0..size).collect::<Vec<_>>(), Q::one())],
        }],
        bounds: vec![Q::one()],
    };
    let dual = relative_dual(vec![q(2, 3)], vec![Q::one(), q(2, 1)]);
    let lower = established(same_law_lower(&d, &[Q::one()], &[Q::zero()], &dual));
    assert!(lower == q(2, 3));
    let (absolute, normalization) = established(check_factored_affine(&d, &[Q::one()], &dual));
    assert!(absolute.lower == lower.add(&q(1, 7)));
    assert!(normalization == q(1, 7));
}
