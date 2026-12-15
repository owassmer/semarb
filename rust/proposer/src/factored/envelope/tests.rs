use super::*;
use exact::factored::{FactoredLeg, FactoredScope, FactoredTerm};

fn problem(scopes: Vec<FactoredScope>, bounds: Vec<Q>, columns: usize) -> FactoredProblem {
    FactoredProblem {
        domain: FactoredDomain {
            atoms: Vec::new(),
            free_wealth: Q::from_u64(10),
            scopes,
            bounds,
            columns,
        },
        portfolio_a: SparseMatrix {
            rows: 0,
            columns,
            coefficients: Vec::new(),
        },
        portfolio_b: Vec::new(),
    }
}
fn test_solve(p: &FactoredProblem) -> Result<Allocation> {
    let n = p.domain.columns;
    let epsilon = crate::qmath::q_ratio_u64(1, 1_000_000)?;
    let (hold, best) = allocate(
        p,
        &vec![Q::zero(); n],
        &vec![Q::one(); n],
        &epsilon,
        8,
        Goal::CloseGap,
    )?;
    assert!(!q_lt(&best.upper, &best.gain));
    assert!(!q_lt(&epsilon, &best.upper.sub(&best.gain)));
    assert!(best.gain.is_positive());
    // The lower and upper absolute envelopes may overlap for random
    // incumbent wealth. The required comparison uses the same law.
    if p.domain
        .scopes
        .iter()
        .all(|s| s.base.iter().all(Q::is_zero))
    {
        assert!(q_lt(&hold.upper, &best.worst.lower.lower));
    }
    Ok(best)
}

#[test]
fn an_adverse_contact_law_must_clear_every_marginal_and_joint_row() {
    let scope = FactoredScope {
        worlds: 2,
        base: vec![Q::one(), Q::zero()],
        continuation: vec![Q::zero(); 2],
        legs: vec![
            FactoredLeg {
                column: 0,
                cash: vec![Q::from_u64(2), Q::one().neg()],
            },
            FactoredLeg {
                column: 1,
                cash: vec![Q::one().neg(), Q::from_u64(2)],
            },
        ],
        terms: (0..2)
            .flat_map(|world| {
                (0..2).map(move |row| FactoredTerm {
                    row,
                    world,
                    legs: vec![row],
                    coefficient: Q::one(),
                })
            })
            .collect(),
    };
    let mut p = problem(
        vec![scope],
        vec![crate::qmath::q_ratio_u64(1, 2).unwrap(); 2],
        2,
    );
    let (_, best) = allocate(
        &p,
        &[Q::zero(), Q::zero()],
        &[Q::one(), Q::one()],
        &Q::one(),
        8,
        Goal::CloseGap,
    )
    .unwrap();
    assert!(best.gain.is_zero() && best.upper.is_zero());
    assert_eq!(best.rounds, 0);
    assert_eq!(best.worst.support.len(), 2);
    p.domain.bounds.fill(Q::one());
    let best = test_solve(&p).unwrap();
    let ratio = crate::qmath::q_ratio_u64(12, 11).unwrap();
    let Opt::Some { value: expected } = log_interval(&ratio, 8) else {
        panic!("positive ratio")
    };
    assert!(!q_lt(&expected.upper, &best.gain));
    assert!(!q_lt(&best.upper, &expected.lower));
    assert!(best.units == vec![Q::one(); 2]);
}

#[test]
fn a_joint_direction_wins_although_neither_coordinate_can() {
    let scope = FactoredScope {
        worlds: 2,
        base: vec![Q::zero(); 2],
        continuation: vec![Q::zero(); 2],
        legs: vec![
            FactoredLeg {
                column: 0,
                cash: vec![Q::from_u64(2), Q::one().neg()],
            },
            FactoredLeg {
                column: 1,
                cash: vec![Q::one().neg(), Q::from_u64(2)],
            },
        ],
        terms: (0..2)
            .map(|world| FactoredTerm {
                row: 0,
                world,
                legs: vec![0, 1],
                coefficient: Q::one(),
            })
            .collect(),
    };
    let p = problem(vec![scope], vec![Q::one()], 2);
    let best = test_solve(&p).unwrap();
    assert!(best.units == vec![Q::one(); 2]);
    // Independent enumeration: both fills are forced; the isolated legs each lose 1,
    // and the complete pair gains 1, in the respective worst world.
    for (a, b, least) in [(0, 0, 10), (1, 0, 9), (0, 1, 9), (1, 1, 11)] {
        let units = [Q::from_u64(a), Q::from_u64(b)];
        let wealth = |w| {
            evaluate(
                &p.domain,
                &units,
                &FactoredPoint {
                    worlds: vec![w],
                    fills: vec![vec![true, true]],
                },
            )
            .unwrap()
            .0
        };
        assert!(wealth(0).min(&wealth(1)) == Q::from_u64(least));
    }
}

#[test]
fn a_shared_row_can_require_nine_coupled_legs_and_a_second_scope() {
    let scope = |n: usize, col: usize| FactoredScope {
        worlds: 1,
        base: vec![Q::zero()],
        continuation: vec![Q::zero()],
        legs: (0..n)
            .map(|_| FactoredLeg {
                column: col,
                cash: vec![Q::one()],
            })
            .collect(),
        terms: vec![FactoredTerm {
            row: 0,
            world: 0,
            legs: (0..n).collect(),
            coefficient: Q::one(),
        }],
    };
    let mut p = problem(vec![scope(9, 0), scope(1, 1)], vec![Q::from_u64(2)], 2);
    let best = test_solve(&p).unwrap();
    assert!(best.units == vec![Q::one(); 2]);
    p.domain.bounds[0] = Q::from_u64(3);
    assert!(
        matches!(test_solve(&p),Err(ProposerError::InvalidInput(message)) if message == "no joint law satisfies the credal rows")
    );
}

#[test]
fn same_law_selects_a_different_portfolio_with_stochastic_held_wealth() {
    // Two mutually exclusive one-unit orders. In the two worlds the
    // incumbent is worth 10 and 20. The first order maximizes standalone
    // worst wealth at 14 but loses 3 in the second world. The second
    // guarantees a 10% improvement on either realization.
    let mut p = problem(
        vec![FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::from_u64(10)],
            continuation: vec![Q::zero(), Q::from_u64(9)],
            legs: vec![
                FactoredLeg {
                    column: 0,
                    cash: vec![Q::from_u64(4), Q::from_u64(3).neg()],
                },
                FactoredLeg {
                    column: 1,
                    cash: vec![Q::one(), Q::from_u64(2)],
                },
            ],
            terms: (0..2)
                .map(|world| FactoredTerm {
                    row: 0,
                    world,
                    legs: vec![0, 1],
                    coefficient: Q::one(),
                })
                .collect(),
        }],
        vec![Q::one()],
        2,
    );
    p.portfolio_b = vec![Q::one()];
    p.portfolio_a = SparseMatrix {
        rows: 1,
        columns: 3,
        coefficients: (0..3)
            .map(|column| SparseCoefficient {
                row: 0,
                column,
                value: Q::one(),
            })
            .collect(),
    };
    let epsilon = crate::qmath::q_ratio_u64(1, 1_000_000).unwrap();
    let (_, best) = allocate(
        &p,
        &[Q::zero(), Q::zero()],
        &[Q::one(), Q::one()],
        &epsilon,
        8,
        Goal::CloseGap,
    )
    .unwrap();
    assert!(best.units == vec![Q::zero(), Q::one()]);
    assert!(best.gain.is_positive() && !q_lt(&best.upper, &best.gain));
}

#[test]
fn conjunction_is_settled_once_across_scopes_and_contradictions_are_reported() {
    use exact::factored::joint::{JointAtom, WorldTest};
    let scopes = (0..2)
        .map(|i| FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: i,
                cash: vec![Q::one().neg(), Q::one()],
            }],
            terms: (0..2)
                .map(|world| FactoredTerm {
                    row: i,
                    world,
                    legs: vec![0],
                    coefficient: Q::one(),
                })
                .collect(),
        })
        .collect();
    let mut p = problem(scopes, vec![Q::one(); 3], 2);
    let both = JointAtom {
        row: 2,
        coefficient: Q::one(),
        tests: (0..2)
            .map(|scope| WorldTest {
                scope,
                worlds: vec![1],
            })
            .collect(),
    };
    p.domain.atoms.push(both.clone());
    let best = test_solve(&p).unwrap();
    assert!(best.units == vec![Q::one(); 2]);
    // The conjunction is allowed to restrict K, never Gamma.
    assert!(best.worst.lower.wealth_min == Q::from_u64(8));
    assert!(best.worst.support.iter().all(|p| p.worlds == vec![1, 1]));
    p.domain.bounds.push(Q::zero());
    p.domain.atoms.push(JointAtom {
        row: 3,
        coefficient: Q::one().neg(),
        ..both
    });
    assert!(
        matches!(test_solve(&p),Err(ProposerError::InvalidInput(message)) if message == "no joint law satisfies the credal rows")
    );
    p.domain.atoms[0].tests[1].scope = 0;
    assert!(verdict_to_result(check_domain(&p.domain, &[Q::one(), Q::one()])).is_err());
}

#[test]
fn unobserved_surplus_competes_for_depth_even_when_no_execution_is_possible_under_one_law() {
    let mut p = problem(
        vec![FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![
                FactoredLeg {
                    column: 0,
                    cash: vec![Q::from_u64(4), Q::one()],
                },
                FactoredLeg {
                    column: 1,
                    cash: vec![Q::from_u64(3), Q::from_u64(3)],
                },
                FactoredLeg {
                    column: 2,
                    cash: vec![Q::from_u64(100), Q::zero()],
                },
                FactoredLeg {
                    column: 3,
                    cash: vec![Q::from_u64(99), Q::one().neg()],
                },
            ],
            terms: vec![],
        }],
        vec![],
        4,
    );
    // Three units of depth. The second order uses two units for one lot.
    p.portfolio_b = vec![Q::from_u64(3)];
    p.portfolio_a = SparseMatrix {
        rows: 1,
        columns: 5,
        coefficients: [1, 2, 1, 1, 1]
            .into_iter()
            .enumerate()
            .map(|(column, value)| SparseCoefficient {
                row: 0,
                column,
                value: Q::from_u64(value),
            })
            .collect(),
    };
    let hold = vec![Q::zero(); 4];
    let (_, best) = allocate(
        &p,
        &hold,
        &vec![Q::from_u64(3); 4],
        &Q::one(),
        8,
        Goal::CloseGap,
    )
    .unwrap();
    assert!(best.gain.is_zero() && best.upper.is_zero());
    assert!(best.units == vec![Q::one(), Q::one(), Q::zero(), Q::zero()]);
    assert!(verdict_to_result(exact::factored::contingent_surplus(
        &p.domain,
        &best.units,
        &hold
    ))
    .unwrap());
}
