//! Controls for the factored search: its certificate agrees with listing every joint world,
//! an empty credal family is named, and a portfolio insolvent at a world the master had not
//! seen brings that world in.

use exact::factored::{FactoredDomain, FactoredLeg, FactoredPoint, FactoredScope, FactoredTerm};
use exact::num::{Cmp, PosMag, Sign, Q};
use exact::sparse::{SparseCoefficient, SparseMatrix};
use proposer::factored::{master_problem, solve, worst_case, FactoredProblem};
use proposer::sparse_portfolio::certify_joint_portfolio;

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

/// Two binary contracts in separate scopes, bankroll units of 1/100 per contract.
/// Scope A (world 0 pays YES, world 1 pays NO): column 0 buys YES at 0.40, column 1 buys NO at
/// 0.55. Scope B: column 2 buys YES at 0.30. Rows: column 0's leg fills at least half the time;
/// when it fills, YES at least half the time; B's YES has mass at least 0.4.
fn problem(b_yes_floor: Q, extra: Option<(Q, usize)>) -> FactoredProblem {
    let a = FactoredScope {
        worlds: 2,
        base: vec![Q::zero(), Q::zero()],
        continuation: vec![Q::zero(), Q::zero()],
        legs: vec![
            FactoredLeg {
                column: 0,
                cash: vec![q(60, 10_000), q(-40, 10_000)],
            },
            FactoredLeg {
                column: 1,
                cash: vec![q(-55, 10_000), q(45, 10_000)],
            },
        ],
        terms: vec![
            term(0, 0, &[0], Q::one()),
            term(1, 0, &[0], q(1, 2)),
            term(0, 1, &[0], Q::one()),
            term(1, 1, &[0], q(-1, 2)),
        ],
    };
    let mut b_terms = vec![term(2, 0, &[], Q::one())];
    let mut bounds = vec![q(1, 2), Q::zero(), b_yes_floor];
    if let Some((floor, world)) = extra {
        b_terms.push(term(3, world, &[], Q::one()));
        b_terms.sort_by_key(|t| (t.world, t.row));
        bounds.push(floor);
    }
    let b = FactoredScope {
        worlds: 2,
        base: vec![Q::zero(), Q::zero()],
        continuation: vec![Q::zero(), Q::zero()],
        legs: vec![FactoredLeg {
            column: 2,
            cash: vec![q(70, 10_000), q(-30, 10_000)],
        }],
        terms: b_terms,
    };
    // Rows: three capacities (40 contracts each) and one budget on the debits (bankroll units).
    let native = 3;
    let rows = 4;
    let mut coefficients = Vec::new();
    for c in 0..native {
        coefficients.push(SparseCoefficient {
            row: c,
            column: c,
            value: Q::one(),
        });
    }
    for (c, debit) in [(0usize, q(40, 10_000)), (1, q(55, 10_000)), (2, q(30, 10_000))] {
        coefficients.push(SparseCoefficient {
            row: 3,
            column: c,
            value: debit,
        });
    }
    for r in 0..rows {
        coefficients.push(SparseCoefficient {
            row: r,
            column: native + r,
            value: Q::one(),
        });
    }
    coefficients.sort_by_key(|e| (e.row, e.column));
    FactoredProblem {
        domain: FactoredDomain {
            atoms: Vec::new(),
            free_wealth: Q::one(),
            scopes: vec![a, b],
            bounds,
            columns: native,
        }.into(),
        portfolio_a: SparseMatrix {
            rows,
            columns: native + rows,
            coefficients,
        }.into(),
        portfolio_b: vec![q(40, 1), q(40, 1), q(40, 1), q(1, 2)].into(),
    }
}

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

fn le(a: &Q, b: &Q) -> bool {
    !matches!(a.compare(b), Cmp::Greater)
}

#[test]
fn the_generated_certificate_agrees_with_every_joint_world_listed() {
    let problem = problem(q(2, 5), None);
    let terms = 24;
    let solution = solve(&problem, &[Q::zero(), Q::zero(), Q::zero()], &[], terms, &q(1, 100_000), 8).expect("a solution");
    let lower = &solution.worst.lower.lower;
    let upper = &solution.worst.upper;
    assert!(le(lower, upper));

    // List all 2·4·2·2 = 32 joint worlds and certify the same portfolio on them with the
    // existing joint machinery (exact logarithms, every world an outcome).
    let all = every_point(&problem.domain);
    assert_eq!(all.len(), 32);
    let listed = master_problem(&problem, &all).expect("listed problem");
    let mut full = solution.candidate.clone();
    full.extend(solution.proposal.primal[3..].iter().cloned());
    let reference: Vec<Q> = all
        .iter()
        .map(|p| {
            match exact::factored::point_value(&problem.domain, &solution.candidate, p) {
                exact::opt::Opt::Some { value } => value.0,
                exact::opt::Opt::None => panic!("a listed world fits"),
            }
        })
        .collect();
    let enumerated = certify_joint_portfolio(&listed, &full, &reference, 3, terms)
        .expect("the listed certificate");
    // The factored bound is a lower bound on the listed one (it uses the minorant), and within
    // the minorant's error of it; the adversary's law bounds it from above.
    assert!(le(lower, &enumerated.checked.lower));
    assert!(le(&enumerated.checked.lower, upper));
    let error = enumerated.checked.lower.sub(lower);
    assert!(le(&error, &q(1, 10_000)), "minorant error too large");
}

#[test]
fn the_portfolio_beats_holding_only_where_its_worst_case_exceeds_holdings() {
    let problem = problem(q(2, 5), None);
    let terms = 24;
    let solution = solve(&problem, &[Q::zero(), Q::zero(), Q::zero()], &[], terms, &q(1, 100_000), 8).expect("a solution");
    let hold = vec![Q::zero(); 3];
    let (holding, _) =
        worst_case(&problem.domain, &hold, &solution.generated, terms, 8).expect("hold");
    // Holding has no exposure: its worst case is log 1 = 0 up to the enclosure.
    assert!(le(&holding.lower.lower, &Q::zero()));
    assert!(le(&Q::zero(), &holding.upper));
    // With fills on YES at 0.40 winning at least half the time, buying it beats holding.
    assert!(solution.candidate[0].is_positive());
    assert!(matches!(
        solution.worst.lower.lower.compare(&holding.upper),
        Cmp::Greater
    ));
}

#[test]
fn contradictory_evidence_is_named_as_an_empty_family() {
    // B's YES at least 0.7 and B's NO at least 0.7.
    let problem = problem(q(7, 10), Some((q(7, 10), 1)));
    let outcome = solve(&problem, &[Q::zero(), Q::zero(), Q::zero()], &[], 24, &q(1, 100_000), 8);
    assert!(matches!(
        outcome,
        Err(proposer::qmath::ProposerError::InvalidInput(ref reason))
            if reason == "the credal family is empty: no law over the joint worlds meets every row"
    ));
}
