use super::*;
use exact::factored::{FactoredLeg, FactoredScope, FactoredTerm};

pub(super) fn problem(scopes: Vec<FactoredScope>, bounds: Vec<Q>, columns: usize) -> FactoredProblem {
    FactoredProblem {
        domain: FactoredDomain {
            atoms: Vec::new(),
            free_wealth: Q::from_u64(10),
            scopes,
            bounds,
            columns,
        }.into(),
        portfolio_a: SparseMatrix {
            rows: 0,
            columns,
            coefficients: Vec::new(),
        }.into(),
        portfolio_b: Vec::new().into(),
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
    std::sync::Arc::make_mut(&mut p.domain).bounds.fill(Q::one());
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
fn an_adverse_law_can_require_winning_fills_and_unequal_weights() {
    let third = crate::qmath::q_ratio_u64(1, 3).unwrap();
    let scope = FactoredScope {
        worlds: 2,
        base: vec![Q::zero(), Q::one()],
        continuation: vec![Q::zero(); 2],
        legs: vec![FactoredLeg {
            column: 0,
            cash: vec![Q::one(), Q::one().neg()],
        }],
        terms: vec![
            FactoredTerm {
                world: 0,
                legs: vec![],
                row: 0,
                coefficient: Q::one(),
            },
            FactoredTerm {
                world: 0,
                legs: vec![],
                row: 1,
                coefficient: Q::one().neg(),
            },
            FactoredTerm {
                world: 0,
                legs: vec![0],
                row: 2,
                coefficient: Q::one(),
            },
            FactoredTerm {
                world: 1,
                legs: vec![0],
                row: 2,
                coefficient: Q::one(),
            },
        ],
    };
    let mut p = problem(vec![scope], vec![third.clone(), third.neg(), Q::one()], 1);
    let hold = [Q::zero()];
    let upper = [Q::one()];
    let law = support::adverse(&p.domain, &hold, &upper).unwrap().unwrap();
    assert_eq!(law.points.len(), 2);
    assert!(law.points.iter().all(|point| point.fills[0][0]));
    let mut cached = Some(law.clone());
    let mut screened = None;
    let held = direction::incumbent(&p, &hold, &upper, 8, &mut cached, &mut screened)
        .unwrap()
        .unwrap()
        .1;
    assert!(held.upper.is_zero() && held.units == hold);
    std::sync::Arc::make_mut(&mut p.domain).scopes[0].legs[0].cash[0] = Q::from_u64(4);
    assert!(support::adverse(&p.domain, &hold, &upper)
        .unwrap()
        .is_none());
    let mut cached_win = Some(law);
    let mut screened_win = None;
    let winning = direction::incumbent(&p, &hold, &upper, 8, &mut cached_win, &mut screened_win)
        .unwrap()
        .unwrap()
        .1;
    assert!(winning.gain.is_positive() && winning.units == upper);
    let dollars = cash_difference_floor(&p.domain, &upper, &hold, &winning.worst).unwrap();
    let exact = crate::qmath::q_ratio_u64(2, 3).unwrap();
    assert!(dollars.is_positive() && !q_lt(&exact, &dollars));
    std::sync::Arc::make_mut(&mut p.domain).scopes[0].base[1] = Q::from_u64(1000);
    std::sync::Arc::make_mut(&mut p.domain).scopes[0].continuation[0] = Q::one().neg();
    assert!(cash_difference_floor(&p.domain, &upper, &hold, &winning.worst).unwrap() == dollars);
    let mut forged = winning.worst;
    forged.dual.rows[0] = Q::one().neg();
    assert!(cash_difference_floor(&p.domain, &upper, &hold, &forged).is_err());
}

#[test]
fn credited_unfilled_quotes_share_one_execution_law() {
    // Payment requires no fill. A half chance of payment together with a
    // half chance of execution force disjoint outcomes on this one order.
    let term = |row, legs: &[usize], negative| FactoredTerm {
        row,
        world: 0,
        legs: legs.to_vec(),
        coefficient: if negative { Q::one().neg() } else { Q::one() },
    };
    let scope = FactoredScope {
        worlds: 1,
        base: vec![Q::zero()],
        continuation: vec![Q::zero()],
        legs: (0..3)
            .map(|column| FactoredLeg {
                column,
                cash: vec![Q::one()],
            })
            .collect(),
        terms: vec![
            term(0, &[0], false),
            term(1, &[1], false),
            term(1, &[0, 1], true),
            term(2, &[1, 2], false),
        ],
    };
    let half = crate::qmath::q_ratio_u64(1, 2).unwrap();
    let mut d = std::sync::Arc::unwrap_or_clone(problem(vec![scope], vec![half; 3], 3).domain);
    let law = support::feasible(&d).unwrap();
    let hold = [Q::zero(), Q::zero(), Q::zero()];
    verdict_to_result(check_factored_upper(&d, &hold, &law.points, &law.masses, 8)).unwrap();
    d.bounds[0] = crate::qmath::q_ratio_u64(3, 4).unwrap();
    assert!(support::feasible(&d).is_err());
    // Closing a contradictory parity cycle sends the same constraints
    // through joint separation, which must also reject it.
    d.scopes[0].terms.push(term(3, &[0, 2], false));
    d.bounds.push(Q::one());
    assert!(support::orientations(&d).is_none());
    assert!(support::feasible(&d).is_err());
}

#[test]
fn joint_fill_masses_split_each_world_and_cannot_exceed_its_mass() {
    let frac = |n| crate::qmath::q_ratio_u64(n, 8).unwrap();
    let mut scope = FactoredScope {
        worlds: 2,
        base: vec![Q::zero(); 2],
        continuation: vec![Q::zero(); 2],
        legs: (0..3)
            .map(|column| FactoredLeg {
                column,
                cash: vec![Q::one(), Q::one().neg()],
            })
            .collect(),
        terms: Vec::new(),
    };
    let mut bounds = Vec::new();
    for (world, legs, mass) in [
        (0, vec![], 5),
        (0, vec![0], 1),
        (0, vec![1], 4),
        (0, vec![2], 3),
        (1, vec![1], 3),
    ] {
        for sign in [Q::one(), Q::one().neg()] {
            scope.terms.push(FactoredTerm {
                world,
                legs: legs.clone(),
                row: bounds.len(),
                coefficient: sign.clone(),
            });
            bounds.push(sign.mul(&frac(mass)));
        }
    }
    let mut d = std::sync::Arc::unwrap_or_clone(problem(vec![scope], bounds, 3).domain);
    let law = support::feasible(&d).unwrap();
    assert_eq!(law.points.len(), 5);
    verdict_to_result(check_factored_upper(
        &d,
        &[Q::zero(), Q::zero(), Q::zero()],
        &law.points,
        &law.masses,
        8,
    ))
    .unwrap();
    d.bounds[8] = frac(4);
    d.bounds[9] = frac(4).neg();
    assert!(support::feasible(&d).is_err());
}

#[test]
fn phase_one_couples_disconnected_rows_without_imposing_independence() {
    let mut scopes = Vec::new();
    let mut bounds = Vec::new();
    for denominator in [2, 3, 5] {
        let mass = crate::qmath::q_ratio_u64(1, denominator).unwrap();
        let row = bounds.len();
        bounds.extend([mass.clone(), mass.neg()]);
        scopes.push(FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: 0,
                cash: vec![Q::one(), Q::one().neg()],
            }],
            terms: vec![
                FactoredTerm {
                    world: 0,
                    legs: vec![],
                    row,
                    coefficient: Q::one(),
                },
                FactoredTerm {
                    world: 0,
                    legs: vec![],
                    row: row + 1,
                    coefficient: Q::one().neg(),
                },
            ],
        });
    }
    let mut d = std::sync::Arc::unwrap_or_clone(problem(scopes, bounds, 1).domain);
    let law = support::feasible(&d).unwrap();
    assert_eq!(law.points.len(), 4);
    let check = |d: &FactoredDomain| {
        verdict_to_result(check_factored_upper(
            d,
            &[Q::zero()],
            &law.points,
            &law.masses,
            8,
        ))
    };
    assert!(check(&d).is_ok());
    d.bounds[0] = Q::one();
    assert!(check(&d).is_err());
    assert!(support::feasible(&d).is_err());
}

#[test]
fn publishing_competes_with_joint_settlement_and_conditional_execution() {
    use exact::factored::joint::{JointAtom, WorldTest};
    let half = crate::qmath::q_ratio_u64(1, 2).unwrap();
    let scope = |column, row| FactoredScope {
        worlds: 2,
        base: vec![Q::zero(); 2],
        continuation: vec![Q::zero(); 2],
        legs: vec![FactoredLeg {
            column,
            cash: vec![Q::from_u64(4), Q::one().neg()],
        }],
        terms: vec![
            FactoredTerm {
                world: 0,
                legs: Vec::new(),
                row,
                coefficient: half.neg(),
            },
            FactoredTerm {
                world: 0,
                legs: vec![0],
                row,
                coefficient: Q::one(),
            },
        ],
    };
    let mut p = problem(
        vec![scope(0, 0), scope(1, 1)],
        vec![Q::zero(), Q::zero(), half.clone(), half.neg()],
        2,
    );
    let tests = vec![
        WorldTest {
            scope: 0,
            worlds: vec![0],
        },
        WorldTest {
            scope: 1,
            worlds: vec![0],
        },
    ];
    std::sync::Arc::make_mut(&mut p.domain).atoms = vec![
        JointAtom {
            row: 2,
            tests: tests.clone(),
            coefficient: Q::one(),
        },
        JointAtom {
            row: 3,
            tests,
            coefficient: Q::one().neg(),
        },
    ];
    let hold = vec![Q::zero(); 2];
    let upper = vec![Q::one(); 2];
    let tolerance = crate::qmath::q_ratio_u64(1, 1_000_000).unwrap();
    let (_, best) = allocate(&p, &hold, &upper, &tolerance, 8, Goal::Publish).unwrap();
    assert!(best.gain.is_positive());
    assert!(!q_lt(&best.upper, &best.gain));
    assert!(best.worst.support.len() > 1);
    assert!(
        verdict_to_result(same_law_lower(
            &p.domain,
            &best.units,
            &hold,
            &best.worst.dual
        ))
        .unwrap()
            == best.gain
    );
    std::sync::Arc::make_mut(&mut p.domain).bounds[2] = Q::one();
    assert!(
        matches!(allocate(&p,&hold,&upper,&tolerance,8,Goal::Publish),
        Err(ProposerError::InvalidInput(message)) if message=="no joint law satisfies the credal rows")
    );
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
    std::sync::Arc::make_mut(&mut p.domain).bounds[0] = Q::from_u64(3);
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
    p.portfolio_b = vec![Q::one()].into();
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
    }.into();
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
    std::sync::Arc::make_mut(&mut p.domain).atoms.push(both.clone());
    let best = test_solve(&p).unwrap();
    assert!(best.units == vec![Q::one(); 2]);
    // The conjunction is allowed to restrict K, never Gamma.
    assert!(best.worst.lower.wealth_min == Q::from_u64(8));
    assert!(best.worst.support.iter().all(|p| p.worlds == vec![1, 1]));
    // Interleave an independent copy whose terms use the first row.
    // Its adverse world is unconstrained by the conjunction of 0 and 2.
    // The cash floor also checks the unscaled oracle under cfg(test).
    let mut mixed = (*p.domain).clone();
    mixed.scopes.insert(1, mixed.scopes[0].clone());
    mixed.atoms[0].tests[1].scope = 2;
    let mut marked = best.worst.clone();
    marked.dual.rows = vec![Q::one(); 3];
    let compare = |domain: &FactoredDomain| {
        cash_difference_floor(domain, &best.units, &[Q::zero(), Q::zero()], &marked).unwrap()
    };
    let linked = compare(&mixed);
    let mut fractional = mixed.clone();
    mixed.atoms.clear();
    assert!(q_lt(&linked, &compare(&mixed)));

    let q = |n, d| crate::qmath::q_ratio_u64(n, d).unwrap();
    fractional.bounds = vec![q(2, 3), q(5, 7).neg(), q(3, 8)];
    fractional.atoms[0].coefficient = q(7, 13);
    let one = &mut fractional.scopes[0];
    one.legs.push(one.legs[0].clone());
    one.legs[1].cash[1] = q(3, 17).neg();
    one.terms[1].legs.push(1);
    one.terms[1].coefficient = q(1, 6);
    marked.dual.rows = vec![q(9, 10), q(1, 25), q(3, 5)];
    marked.lower.wealth_min = q(1, 19);
    marked.lower.wealth_max = q(89, 23);
    let floor = cash_difference_floor(
        &fractional, &[q(1, 2), q(2, 11)], &[q(3, 4), Q::zero()], &marked,
    ).unwrap();
    assert!(floor.is_negative());

    std::sync::Arc::make_mut(&mut p.domain).bounds.push(Q::zero());
    std::sync::Arc::make_mut(&mut p.domain).atoms.push(JointAtom {
        row: 3,
        coefficient: Q::one().neg(),
        ..both
    });
    assert!(
        matches!(test_solve(&p),Err(ProposerError::InvalidInput(message)) if message == "no joint law satisfies the credal rows")
    );
    std::sync::Arc::make_mut(&mut p.domain).atoms[0].tests[1].scope = 0;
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
    p.portfolio_b = vec![Q::from_u64(3)].into();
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
    }.into();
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

#[test]
fn independent_zero_directions_leave_only_the_funded_winner() {
    let scopes = (0..3).map(|column| FactoredScope {
        worlds: 1,
        base: vec![Q::zero()],
        continuation: vec![Q::zero()],
        legs: vec![FactoredLeg {
            column,
            cash: vec![if column == 1 { Q::one() } else { Q::one().neg() }],
        }],
        terms: vec![FactoredTerm {
            world: 0, row: column, legs: vec![0], coefficient: Q::one(),
        }],
    }).collect();
    let mut p = problem(scopes, vec![Q::one(); 3], 3);
    p.portfolio_b = vec![Q::one()].into();
    p.portfolio_a = SparseMatrix {
        rows: 1,
        columns: 4,
        coefficients: (0..4).map(|column| SparseCoefficient {
            row: 0, column, value: Q::one(),
        }).collect(),
    }.into();
    let hold = vec![Q::zero(); 3];
    let upper = vec![Q::one(); 3];
    let screen = |p: &FactoredProblem| support::screen(p, &hold, &upper).unwrap();
    assert!(matches!(screen(&p), support::Reduction::Active(v, _) if v == [false, true, false]));
    let law = support::feasible(&p.domain).unwrap();
    let (_, result) = direction::incumbent(&p, &hold, &upper, 8, &mut Some(law.clone()), &mut None).unwrap().unwrap();
    assert!(result.units == [Q::zero(), Q::one(), Q::zero()]);
    assert!(result.gain.is_positive());
    // Funding can force zero even when the residual has positive
    // marginal value. The witness must still satisfy the removed rows.
    p.portfolio_b = p.portfolio_b.revised([(0, Q::zero())].into()).unwrap();
    let (held, result) = direction::incumbent(&p, &hold, &upper, 8, &mut Some(law.clone()), &mut None).unwrap().unwrap();
    assert!(result.units == hold);
    assert!(result.upper.is_zero());
    assert!(held.support.iter().all(|point| point.fills[0][0] && point.fills[2][0]));
    p.portfolio_b = p.portfolio_b.revised([(0, Q::one())].into()).unwrap();
    std::sync::Arc::make_mut(&mut p.portfolio_a).coefficients[0].value = Q::one().neg();
    assert!(matches!(screen(&p), support::Reduction::Active(v, _) if v == [true; 3]));
    std::sync::Arc::make_mut(&mut p.portfolio_a).coefficients[0].value = Q::one();
    std::sync::Arc::make_mut(&mut p.domain).scopes[1].legs[0].cash[0] = Q::zero();
    assert!(matches!(screen(&p), support::Reduction::Stationary(_)));
    let (_, held) = direction::incumbent(&p, &hold, &upper, 8, &mut Some(law), &mut None).unwrap().unwrap();
    assert!(held.units == hold && held.upper.is_zero());
}

#[test]
fn shared_funding_reprices_local_alternatives_and_proves_the_original_gap() {
    // Each component prefers its costly alternative alone. With three
    // shared units the optimum buys both cheaper alternatives instead.
    let mut rows = Rows::default();
    let budget = rows.push(Q::from_u64(3));
    for (j, use_) in [3, 1, 3, 2].into_iter().enumerate() {
        rows.add(budget, j, Q::from_u64(use_));
    }
    for j in [0, 2] {
        let row = rows.push(Q::one());
        rows.add(row, j, Q::one());
        rows.add(row, j + 1, Q::one());
    }
    let costs = [6, 5, 8, 7].into_iter().map(|v| Q::from_u64(v).neg()).collect();
    let (a, b, c) = rows.standard(costs);
    let result = funding::solve(&a, &b, &c, 4, 1).unwrap().unwrap();
    assert!(result.objective == Q::from_u64(12).neg());
    assert!(result.primal[..4] == [Q::zero(), Q::one(), Q::zero(), Q::one()]);
    let hold = funding::solve(&a, &b, &vec![Q::zero(); c.len()], 4, 1).unwrap().unwrap();
    assert!(hold.objective.is_zero());
    assert!(hold.primal[..4].iter().all(Q::is_zero));
}

#[test]
fn retained_master_matches_fresh_on_new_capacity_and_law() {
    let scope = FactoredScope {
        worlds: 1, base: vec![Q::zero()], continuation: vec![Q::zero()],
        legs: vec![FactoredLeg { column: 0, cash: vec![Q::one()] }],
        terms: vec![FactoredTerm { world: 0, row: 0, legs: vec![0], coefficient: Q::one() }],
    };
    let mut p = problem(vec![scope], vec![Q::one()], 1);
    p.portfolio_a = SparseMatrix {
        rows: 1, columns: 2,
        coefficients: (0..2).map(|column| SparseCoefficient { row: 0, column, value: Q::one() }).collect(),
    }.into();
    for (cap, floor) in [(1, 1), (1, 1), (0, 1), (1, 0), (1, 1)] {
        p.portfolio_b = vec![Q::from_u64(cap)].into();
        std::sync::Arc::make_mut(&mut p.domain).bounds[0] = Q::from_u64(floor);
        let (held, result) = solve_master(&p, &[Q::zero()], &[Q::one()], &Q::one(), 8, Goal::Publish).unwrap();
        let (cold, fresh) = solve_fresh(&p, &[Q::zero()], &[Q::one()], &Q::one(), 8, Goal::Publish).unwrap();
        assert!(held.law == cold.law && held.support == cold.support && held.upper == cold.upper);
        assert!(result.units == fresh.units && result.prices == fresh.prices);
        assert!(result.gain == fresh.gain && result.upper == fresh.upper);
        assert!(result.worst.support == fresh.worst.support && result.worst.law == fresh.worst.law);
        assert!(result.worst.dual.rows == fresh.worst.dual.rows);
        assert_eq!(result.gain.is_positive(), cap == 1 && floor == 1);
    }
}

#[test]
fn an_interrupted_master_retains_the_current_branch_and_matches_cold() {
    let p = problem(vec![FactoredScope {
        worlds: 1,
        base: vec![Q::zero()],
        continuation: vec![Q::zero()],
        legs: vec![FactoredLeg { column: 0, cash: vec![Q::one()] }],
        terms: vec![FactoredTerm {
            row: 0, world: 0, legs: vec![0], coefficient: Q::one(),
        }],
    }], vec![Q::one()], 1);
    let hold = [Q::zero()];
    let tolerance = crate::qmath::q_ratio_u64(1, 1_000_000).unwrap();
    let solve = |interrupt| {
        let mut cuts = Vec::new();
        for point in support::feasible(&p.domain).unwrap().points {
            let anchor = evaluate(&p.domain, &hold, &point).unwrap().0;
            cuts.push(tangent(&p.domain, point, &anchor, 8, &hold).unwrap());
        }
        let mut search = Search {
            problem: &p, hold: &hold, cuts, solvency: vec![], terms: 8,
            tolerance: &tolerance, rounds: 0,
        };
        let mut frontier = Frontier::new(Node { lower: hold.to_vec(), upper: vec![Q::one()] });
        if interrupt {
            let expired = with_deadline(Some(std::time::Instant::now()), || {
                search.solve(&mut frontier, Goal::CloseGap)
            });
            assert!(matches!(expired, Err(ProposerError::BudgetExceeded)));
            assert!(frontier.visiting);
            let stopped = with_deadline(Some(std::time::Instant::now()), || {
                search.master(&frontier.branches.node, &mut frontier.basis)
            });
            assert!(matches!(stopped, Err(ProposerError::BudgetExceeded)));
            assert!(frontier.basis.shift.is_some());
            assert!(!std::ptr::eq(Goal::Publish.state(), Goal::CloseGap.state()));
            let published = solve_master(&p, &hold, &[Q::one()], &tolerance, 8, Goal::Publish)
                .unwrap().1;
            assert!(published.gain.is_positive());
        }
        search.solve(&mut frontier, Goal::CloseGap).unwrap()
    };
    let warm = solve(true);
    let cold = solve(false);
    assert!(warm.gain.is_positive() && warm.units == cold.units && warm.gain == cold.gain);
    assert!(warm.upper == cold.upper && warm.prices == cold.prices && warm.rounds == cold.rounds);
    assert!(warm.generated == cold.generated && warm.worst.dual == cold.worst.dual);
    assert!(warm.worst.support == cold.worst.support && warm.worst.law == cold.worst.law);
    assert!(warm.worst.upper == cold.worst.upper && warm.worst.lower == cold.worst.lower);
}

#[test]
fn interrupted_second_cut_keeps_the_uninterrupted_tied_vertex() {
    // Maximize t <= x+y on the unit square. The next cut t <= 1
    // ties both axes. Dropping the first dictionary changes the corner.
    let p = problem(vec![], vec![], 2);
    let held = vec![Q::zero(); 2];
    let cap = vec![Q::one(); 2];
    let node = Node { lower: held.clone(), upper: cap.clone() };
    let run = |interrupt: bool, skip_first: bool| {
        let tolerance = Q::one();
        let cut = |height, flow: Vec<Q>| Cut {
            world: FactoredPoint { worlds: vec![], fills: vec![] },
            activity_nz: vec![],
            height,
            neg_flow_nz: flow
                .into_iter()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .map(|(j, v)| (j, v.neg()))
                .collect(),
        };
        let mut search = Search {
            problem: &p, hold: &held, cuts: vec![cut(Q::zero(), cap.clone())],
            solvency: vec![], terms: 8, tolerance: &tolerance, rounds: 0,
        };
        let mut basis = Basis::default();
        if !skip_first {
            let (first, bound) = search.master(&node, &mut basis).unwrap().unwrap();
            assert!(first.primal[..2] == cap && bound == Q::from_u64(2));
        }
        search.cuts.push(cut(Q::one(), held.clone()));
        if interrupt {
            for _ in 0..2 {
                let expired = with_deadline(Some(std::time::Instant::now()), || {
                    search.master(&node, &mut basis)
                });
                assert!(matches!(expired, Err(ProposerError::BudgetExceeded)));
            }
        }
        let (answer, bound) = search.master(&node, &mut basis).unwrap().unwrap();
        assert!(bound == Q::one());
        answer
    };
    let resumed = run(true, false);
    let replay = run(false, false);
    let restarted = run(false, true);
    assert!(resumed == replay);
    assert!(resumed.primal != restarted.primal && resumed.objective == restarted.objective);
    eprintln!("tied master: interruptions=2 resumed_pivots={} cold_pivots={} restarted_pivots={}",
        resumed.pivots, replay.pivots, restarted.pivots);
}

/// Outcome-liveness + bit-for-bit parity control: a large multi-scope universe
/// with distinct per-scope fill probabilities (`low == high`, `continuation == 0`)
/// MUST bypass the quadratic `Chain::propose` allocation blowup via O(N) component
/// screening (`direction::incumbent`) and certify both positive-EV trades and
/// all-stationary holds well inside the live deadline, with exact cached/cold parity.
#[test]
fn large_distinct_probability_universe_bypasses_quadratic_chain_and_certifies_fast() {
    let n = 600usize;
    let mut scopes = Vec::with_capacity(n);
    let mut bounds = Vec::with_capacity(n * 2);
    for i in 0..n {
        let p_fill = if i == 0 {
            // P(fill) >= 3/4 and P(win) >= 1/2 forces P(fill & win) >= 1/4 (gain > 0 even adversely).
            crate::qmath::q_ratio_u64(3, 4).unwrap()
        } else {
            crate::qmath::q_ratio_u64(
                u64::try_from(i).unwrap(),
                u64::try_from(n + 2).unwrap(),
            )
            .unwrap()
        };
        let row_fill = bounds.len();
        bounds.push(p_fill);
        let row_win = bounds.len();
        bounds.push(crate::qmath::q_ratio_u64(1, 2).unwrap());
        let win_cash = if i == 0 { Q::from_u64(4) } else { Q::from_u64(1) };
        let lose_cash = if i == 0 { Q::one().neg() } else { Q::from_u64(2).neg() };
        scopes.push(FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: i,
                cash: vec![win_cash, lose_cash],
            }],
            terms: vec![
                FactoredTerm { row: row_fill, world: 0, legs: vec![0], coefficient: Q::one() },
                FactoredTerm { row: row_win, world: 0, legs: vec![], coefficient: Q::one() },
                FactoredTerm { row: row_fill, world: 1, legs: vec![0], coefficient: Q::one() },
            ],
        });
    }
    let mut p = problem(scopes, bounds, n);
    let hold = vec![Q::zero(); n];
    let upper = vec![Q::one(); n];
    let tolerance = crate::qmath::q_ratio_u64(1, 1000).unwrap();

    // 1. Positive-EV trade on scope 0 among 599 stationary distinct-probability scopes:
    // completes cleanly inside a 2 s deadline and matches warm-cached second solve bit-for-bit.
    let deadline = Some(std::time::Instant::now() + std::time::Duration::from_secs(2));
    let (w1, a1) = with_deadline(deadline, || {
        solve_master(&p, &hold, &upper, &tolerance, 8, Goal::Publish)
    })
    .expect("large distinct-probability solve must finish well within 2 s");
    assert!(a1.units[0] == Q::one(), "positive-EV scope 0 must be selected");
    assert!(a1.units[1..].iter().all(Q::is_zero), "599 negative-EV scopes must stay at 0");
    assert!(a1.gain.is_positive(), "certified gain must be strictly positive");

    // Clear master certified cache so second solve actually exercises `SCREENS` + `FEASIBLE` caches.
    if let Ok(mut slot) = Goal::Publish.state().certified.lock() {
        *slot = None;
    }
    let (w2, a2) = with_deadline(
        Some(std::time::Instant::now() + std::time::Duration::from_secs(2)),
        || solve_master(&p, &hold, &upper, &tolerance, 8, Goal::Publish),
    )
    .expect("warm cached solve must pass");
    assert!(a1.units == a2.units);
    assert!(a1.gain == a2.gain);
    assert!(a1.upper == a2.upper);
    assert_eq!(a1.rounds, a2.rounds);
    assert_eq!(a1.generated, a2.generated);
    assert!(w1.dual == w2.dual);

    // 2. All-stationary universe: proves Hold with zero calls to support::feasible.
    std::sync::Arc::make_mut(&mut p.domain).scopes[0].legs[0].cash[0] = Q::from_u64(1);
    std::sync::Arc::make_mut(&mut p.domain).scopes[0].legs[0].cash[1] = Q::from_u64(2).neg();
    let mut lazy = None;
    let (_, held) = with_deadline(
        Some(std::time::Instant::now() + std::time::Duration::from_secs(2)),
        || direction::incumbent(&p, &hold, &upper, 8, &mut lazy, &mut None),
    )
    .expect("all-stationary solve must finish fast")
    .expect("all-stationary solve must certify hold");
    assert!(lazy.is_none(), "stationary hold must never call support::feasible");
    assert!(held.units == hold && held.upper.is_zero());
}

#[test]
fn screen_cache_survives_scope_index_shifts_and_adverse_law_precheck_matches_exact() {
    use crate::qmath::q_ratio_u64;
    use exact::factored::{FactoredLeg, FactoredScope, FactoredTerm};

    let make_scope = |col: usize, row_fill: usize, row_win: usize, win: u64| {
        FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: col,
                cash: vec![Q::from_u64(win), Q::from_u64(2).neg()],
            }],
            terms: vec![
                FactoredTerm { row: row_fill, world: 0, legs: vec![0], coefficient: Q::one() },
                FactoredTerm { row: row_win, world: 0, legs: vec![], coefficient: Q::one() },
                FactoredTerm { row: row_fill, world: 1, legs: vec![0], coefficient: Q::one() },
            ],
        }
    };
    let mut scopes = Vec::new();
    let mut bounds = Vec::new();
    let n = 48usize;
    for i in 0..n {
        let row_fill = bounds.len();
        bounds.push(q_ratio_u64(1, 3).unwrap());
        let row_win = bounds.len();
        bounds.push(q_ratio_u64(3, 5).unwrap());
        scopes.push(make_scope(i, row_fill, row_win, 1));
    }
    let p1 = problem(scopes.clone(), bounds.clone(), n);
    let hold1 = vec![Q::zero(); n];
    let upper1 = vec![Q::one(); n];
    let tol = q_ratio_u64(1, 1000).unwrap();

    // Warm the content-keyed `SCREENS` cache at `n = 48` scopes.
    let (_, a1) = solve_master(&p1, &hold1, &upper1, &tol, 8, Goal::Publish)
        .expect("initial 48-scope stationary solve");
    assert!(a1.units == hold1 && a1.upper.is_zero());

    // Prepend a new 64-world scope at index 0, shifting EVERY existing scope index by +1
    // (the exact `4007 -> 4008` shift that caused 100% cache misses under slot indexing)
    // and testing `adverse_law`'s single-scope precheck across `width = 64`.
    let mut shifted_bounds = vec![q_ratio_u64(1, 3).unwrap(), q_ratio_u64(3, 4).unwrap()];
    shifted_bounds.extend(bounds);
    let mut shifted_scopes = Vec::with_capacity(n + 1);
    let mut big_cash = vec![Q::from_u64(2).neg(); 64];
    big_cash[0] = Q::from_u64(1);
    shifted_scopes.push(FactoredScope {
        worlds: 64,
        base: vec![Q::zero(); 64],
        continuation: vec![Q::zero(); 64],
        legs: vec![FactoredLeg { column: 0, cash: big_cash }],
        terms: vec![
            FactoredTerm { row: 0, world: 0, legs: vec![0], coefficient: Q::one() },
            FactoredTerm { row: 1, world: 0, legs: vec![], coefficient: Q::one() },
        ],
    });
    for (i, mut sc) in scopes.into_iter().enumerate() {
        sc.legs[0].column = i + 1;
        for t in &mut sc.terms {
            t.row += 2;
        }
        shifted_scopes.push(sc);
    }
    let p2 = problem(shifted_scopes, shifted_bounds, n + 1);
    let hold2 = vec![Q::zero(); n + 1];
    let upper2 = vec![Q::one(); n + 1];
    let (low2, high2) = wealth_range(&p2.domain, &hold2);
    // Single-scope precheck rejects uniform rotation cleanly on the 64-world scope (1/64 < 3/4).
    assert!(adverse_law(&p2.domain, &hold2, &upper2, 8, (&low2, &high2)).unwrap().is_none());
    let (_, a2) = solve_master(&p2, &hold2, &upper2, &tol, 8, Goal::Publish)
        .expect("shifted 49-scope solve");
    assert!(a2.units == hold2 && a2.upper.is_zero());

    // Mutate book depths (`upper`), free cash (`free_wealth`), and open-holding wealth spread
    // (`low < high`): gauge-free monotonic `SCREENS` remains sound and reuses cached witnesses.
    let mut p3 = p1.clone();
    std::sync::Arc::make_mut(&mut p3.domain).free_wealth = Q::from_u64(120);
    std::sync::Arc::make_mut(&mut p3.domain).scopes[0].base = vec![Q::from_u64(4), Q::zero()];
    let upper3 = vec![Q::from_u64(5); n];
    if let Ok(mut slot) = Goal::Publish.state().certified.lock() {
        *slot = None;
    }
    let (_, a3) = solve_master(&p3, &hold1, &upper3, &tol, 8, Goal::Publish)
        .expect("wealth-shifted and depth-changed solve");
    assert!(a3.units == hold1 && a3.upper.is_zero());

    // Positive control for `adverse_law`: a 3-world scope whose uniform rotation (1/3 >= 1/4)
    // IS feasible still certifies directly via `adverse_law`.
    let feasible_scope = FactoredScope {
        worlds: 3,
        base: vec![Q::zero(); 3],
        continuation: vec![Q::zero(); 3],
        legs: vec![FactoredLeg {
            column: 0,
            cash: vec![Q::from_u64(1).neg(), Q::from_u64(1).neg(), Q::from_u64(1)],
        }],
        terms: vec![
            FactoredTerm { row: 0, world: 0, legs: vec![0], coefficient: Q::one() },
            FactoredTerm { row: 1, world: 2, legs: vec![], coefficient: Q::one() },
        ],
    };
    let p_adv = problem(
        vec![feasible_scope],
        vec![q_ratio_u64(1, 4).unwrap(), q_ratio_u64(1, 4).unwrap()],
        1,
    );
    let h_adv = [Q::zero()];
    let u_adv = [Q::one()];
    let (lo, hi) = wealth_range(&p_adv.domain, &h_adv);
    let cert = adverse_law(&p_adv.domain, &h_adv, &u_adv, 8, (&lo, &hi))
        .expect("adverse_law ok")
        .expect("uniform rotation satisfies 1/3 >= 1/4");
    assert_eq!(cert.support.len(), 3);
}

#[test]
fn large_coupled_atoms_component_resolves_fast_and_separates_non_comonotonic_atoms() {
    use crate::qmath::q_ratio_u64;
    use exact::factored::joint::{JointAtom, WorldTest};
    let n = 280usize;
    let mut scopes = Vec::with_capacity(n);
    let mut bounds = Vec::new();
    let mut atoms = Vec::new();
    // Build a 280-scope strike ladder: scope i has world 0 = NO, world 1 = YES,
    // with loose individual bounds (P(YES) >= 1/10) but cross-scope atoms forcing
    // P(S_i = YES & S_{i+1} = YES) >= (n - i) / (n + 2) so disconnected coupled_witness
    // misses the joint atoms and linear_relaxed solves all 280 scopes in one LP.
    for i in 0..n {
        let row_min = bounds.len();
        bounds.push(q_ratio_u64(1, 10).unwrap());
        scopes.push(FactoredScope {
            worlds: 2,
            base: vec![Q::zero(); 2],
            continuation: vec![Q::zero(); 2],
            legs: vec![FactoredLeg {
                column: i,
                cash: vec![Q::one().neg(), Q::from_u64(2)],
            }],
            terms: vec![FactoredTerm {
                row: row_min,
                world: 1,
                legs: vec![],
                coefficient: Q::one(),
            }],
        });
    }
    for i in 0..(n - 1) {
        let row = bounds.len();
        let req = q_ratio_u64(u64::try_from(n - 1 - i).unwrap(), u64::try_from(n + 2).unwrap())
            .unwrap();
        bounds.push(req);
        atoms.push(JointAtom {
            row,
            coefficient: Q::one(),
            tests: vec![
                WorldTest { scope: i, worlds: vec![1] },
                WorldTest { scope: i + 1, worlds: vec![1] },
            ],
        });
    }
    let domain = FactoredDomain {
        columns: n,
        free_wealth: Q::from_u64(10),
        scopes,
        bounds,
        atoms,
    };
    let law = with_deadline(
        Some(std::time::Instant::now() + std::time::Duration::from_secs(3)),
        || support::feasible(&domain),
    )
    .expect("280-scope coupled atoms component must certify feasible fast");
    let zero = vec![Q::zero(); n];
    assert!(matches!(
        check_factored_upper(&domain, &zero, &law.points, &law.masses, 1),
        exact::certificate::Verdict::Established { .. }
    ));

    // Adversarial: adding P(S_0 = YES) <= 1/4 contradicts P(S_0 = YES & S_1 = YES) >= 279/282.
    let mut bad = domain.clone();
    let cap_row = bad.bounds.len();
    bad.bounds.push(q_ratio_u64(1, 4).unwrap().neg());
    bad.scopes[0].terms.push(FactoredTerm {
        row: cap_row,
        world: 1,
        legs: vec![],
        coefficient: Q::one().neg(),
    });
    bad.scopes[0].terms.sort_by_key(|t| (t.world, t.row));
    let refuted = with_deadline(
        Some(std::time::Instant::now() + std::time::Duration::from_secs(3)),
        || support::feasible(&bad),
    );
    assert!(refuted.is_err(), "contradictory 280-scope atoms must be proved infeasible fast");

    // Non-comonotonic separation control: P(A=YES) >= 1/2, P(B=YES) >= 1/2, P(A=YES & B=YES) <= 0.
    // Common-uniform coupling fails, so phase_one must fall through linear_relaxed to cutting-plane
    // separation and produce an exact anti-correlated witness.
    let mut_excl = FactoredDomain {
        columns: 2,
        free_wealth: Q::from_u64(10),
        scopes: vec![
            FactoredScope {
                worlds: 2,
                base: vec![Q::zero(); 2],
                continuation: vec![Q::zero(); 2],
                legs: vec![FactoredLeg { column: 0, cash: vec![Q::zero(), Q::zero()] }],
                terms: vec![FactoredTerm { row: 0, world: 1, legs: vec![], coefficient: Q::one() }],
            },
            FactoredScope {
                worlds: 2,
                base: vec![Q::zero(); 2],
                continuation: vec![Q::zero(); 2],
                legs: vec![FactoredLeg { column: 1, cash: vec![Q::zero(), Q::zero()] }],
                terms: vec![FactoredTerm { row: 1, world: 1, legs: vec![], coefficient: Q::one() }],
            },
        ],
        bounds: vec![
            q_ratio_u64(1, 2).unwrap(),
            q_ratio_u64(1, 2).unwrap(),
            Q::zero(),
        ],
        atoms: vec![JointAtom {
            row: 2,
            coefficient: Q::one().neg(),
            tests: vec![
                WorldTest { scope: 0, worlds: vec![1] },
                WorldTest { scope: 1, worlds: vec![1] },
            ],
        }],
    };
    let anti = support::feasible(&mut_excl).expect("anti-correlated atoms feasible via separation");
    assert!(matches!(
        check_factored_upper(&mut_excl, &[Q::zero(), Q::zero()], &anti.points, &anti.masses, 1),
        exact::certificate::Verdict::Established { .. }
    ));
}

#[test]
fn tangent_outward_dyadic_grid_stays_single_limb_and_soundly_bounds_log_growth() {
    use crate::qmath::q_ratio_u64;
    // Non-dyadic anchor + held wealth at `terms = 12` previously emitted 20-40 limb Taylor
    // denominators in `Cut::height` and arbitrary prime denominators in `Cut::neg_flow_nz`,
    // stalling `Search::solve -> refine_gsw -> solve_face` on live PMUS and Kalshi.
    let d = FactoredDomain {
        free_wealth: q_ratio_u64(1325999, 10000).unwrap(),
        columns: 2,
        scopes: vec![FactoredScope {
            worlds: 2,
            base: vec![q_ratio_u64(17, 13).unwrap(), q_ratio_u64(31, 19).unwrap()],
            continuation: vec![Q::zero(), Q::zero()],
            legs: vec![
                FactoredLeg {
                    column: 0,
                    cash: vec![q_ratio_u64(43, 100).unwrap().neg(), q_ratio_u64(57, 100).unwrap()],
                },
                FactoredLeg {
                    column: 1,
                    cash: vec![q_ratio_u64(61, 100).unwrap(), q_ratio_u64(39, 100).unwrap().neg()],
                },
            ],
            terms: Vec::new(),
        }],
        bounds: Vec::new(),
        atoms: Vec::new(),
    };
    let hold = vec![Q::one(), Q::zero()];
    let world = FactoredPoint {
        worlds: vec![0],
        fills: vec![vec![true, true]],
    };
    let at = q_ratio_u64(13317, 101).unwrap();
    let cut = tangent(&d, world.clone(), &at, 12, &hold).expect("tangent succeeds");
    let limb_len = |q: &Q| match q {
        Q::Zero => 0,
        Q::Of { size, .. } => size.denom().as_mag().limb_len(),
    };
    assert!(
        limb_len(&cut.height) <= 1,
        "tangent height denominator must stay single-limb, got {} limbs",
        limb_len(&cut.height)
    );
    for (_, neg_flow) in &cut.neg_flow_nz {
        assert!(
            limb_len(neg_flow) <= 1,
            "tangent neg_flow denominator must stay single-limb, got {} limbs",
            limb_len(neg_flow)
        );
    }
    // Verify soundness: for arbitrary x >= 0, `cut.height + dot_neg_flow(&cut.neg_flow_nz, &x)`
    // must strictly upper-bound `log(W(x)/W(hold))`.
    let held_w = evaluate(&d, &hold, &world).unwrap().0;
    for &(x0, x1) in &[(0u64, 0u64), (1, 0), (10, 5), (0, 20), (50, 50)] {
        let x = vec![Q::from_u64(x0), Q::from_u64(x1)];
        let wx = evaluate(&d, &x, &world).unwrap().0;
        let ratio = q_div(&wx, &held_w).unwrap();
        let Opt::Some { value: exact_log } = log_interval(&ratio, 12) else {
            panic!("positive wealth ratio");
        };
        let upper_cut = cut.height.add(&dot_neg_flow(&cut.neg_flow_nz, &x));
        assert!(
            !q_lt(&upper_cut, &exact_log.lower),
            "rounded outer tangent must never fall below exact log(W(x)/W(hold))"
        );
    }
}

#[test]
fn kalshi_676_scope_screened_search_prunes_sub_one_lot_branches_subsecond() {
    // Live-shaped Kalshi Cut #1 scenario ($20.49 bankroll, 676 scopes total: 672 inactive
    // negative-edge scopes screened out by `support::screen` + 4 active scopes with 12 sub-1-lot
    // tiny-edge columns whose continuous Kelly size is < 0.25 lots so every 1-lot move has
    // negative exact log-growth). Previously `direction::certify` exhausted and dumped all 676
    // scopes into unseeded `Search::solve` (`best = None`), burning 5+ min in `Dictionary::eliminate`.
    // Exact Jensen active-scope projection + seeded `hold` incumbent must certify Hold in < 2s.
    let bankroll = crate::qmath::q_ratio_u64(2049, 100).unwrap();
    let n_inactive = 672usize;
    let n_active_scopes = 4usize;
    let cols_per_active = 3usize;
    let total_cols = n_inactive + n_active_scopes * cols_per_active;
    let mut scopes = Vec::with_capacity(n_inactive + n_active_scopes);
    let mut bounds = Vec::new();
    let mut coeffs = Vec::new();

    // 672 inactive scopes (each negative EV: lose $0.55 / win $0.45 at p >= 0.45).
    let in_risk = crate::qmath::q_ratio_u64(55, 100).unwrap();
    let in_win = crate::qmath::q_ratio_u64(45, 100).unwrap();
    let p_in = crate::qmath::q_ratio_u64(45, 100).unwrap();
    for j in 0..n_inactive {
        let r = bounds.len();
        bounds.push(p_in.clone());
        scopes.push(FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs: vec![FactoredLeg {
                column: j,
                cash: vec![in_risk.neg(), in_win.clone()],
            }],
            terms: vec![FactoredTerm {
                row: r,
                world: 1,
                legs: vec![0],
                coefficient: Q::one(),
            }],
        });
        coeffs.push(SparseCoefficient {
            row: 0,
            column: j,
            value: in_risk.clone(),
        });
    }

    // 4 active scopes × 3 columns = 12 legs where each leg risks $15.00 to win $15.05 at p >= 0.50:
    // linear derivative at 0+ is +$0.025 > 0 (passes `support::screen` & `direction::incumbent`),
    // yet at 1 whole lot, E[log(W(1)/W(0))] = 0.5*log(5.49/20.49) + 0.5*log(35.54/20.49) = -0.383 < 0!
    let risk = Q::from_u64(15);
    let win = crate::qmath::q_ratio_u64(1505, 100).unwrap();
    let half = crate::qmath::q_ratio_u64(1, 2).unwrap();
    let mut col = n_inactive;
    for _ in 0..n_active_scopes {
        let r = bounds.len();
        bounds.push(half.clone());
        let mut legs = Vec::with_capacity(cols_per_active);
        let mut terms = vec![FactoredTerm {
            row: r,
            world: 1,
            legs: Vec::new(),
            coefficient: Q::one(),
        }];
        for l in 0..cols_per_active {
            legs.push(FactoredLeg {
                column: col,
                cash: vec![risk.neg(), win.clone()],
            });
            let rf = bounds.len();
            bounds.push(Q::one());
            terms.push(FactoredTerm {
                row: rf,
                world: 0,
                legs: vec![l],
                coefficient: Q::one(),
            });
            terms.push(FactoredTerm {
                row: rf,
                world: 1,
                legs: vec![l],
                coefficient: Q::one(),
            });
            coeffs.push(SparseCoefficient {
                row: 0,
                column: col,
                value: risk.clone(),
            });
            col += 1;
        }
        terms.sort_by_key(|t| (t.world, t.row));
        scopes.push(FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs,
            terms,
        });
    }
    coeffs.push(SparseCoefficient {
        row: 0,
        column: total_cols,
        value: Q::one(),
    });
    let domain = FactoredDomain {
        free_wealth: bankroll.clone(),
        columns: total_cols,
        scopes,
        bounds,
        atoms: Vec::new(),
    };
    let mut p = FactoredProblem {
        domain: domain.into(),
        portfolio_a: SparseMatrix {
            rows: 1,
            columns: total_cols + 1,
            coefficients: coeffs,
        }
        .into(),
        portfolio_b: vec![bankroll].into(),
    };
    let hold = vec![Q::zero(); total_cols];
    let upper = vec![Q::one(); total_cols];
    let tol = crate::qmath::q_ratio_u64(1, 1000).unwrap();
    let t0 = std::time::Instant::now();
    let (_, alloc) = allocate(&p, &hold, &upper, &tol, 8, Goal::Publish)
        .expect("screened Kalshi Search::solve must succeed cleanly");
    let elapsed_ms = t0.elapsed().as_millis();
    assert!(alloc.units == hold, "1-lot negative-log Kalshi legs must resolve to Hold");
    assert!(alloc.gain.is_zero());
    assert!(
        elapsed_ms < 5_000,
        "676-scope screened Kalshi Search::solve took {elapsed_ms} ms (expected < 5,000 ms)"
    );

    // Positive control on the same 676-scope Kalshi structure: give 1 of the active legs a genuine
    // positive-Kelly edge (risk $0.40 to win $0.60 at p >= 0.70) buried beside 672 inactive scopes
    // and 11 sub-1-lot negative-log legs; must certify the winning Kalshi leg cleanly sub-second.
    let win_col = n_inactive;
    {
        let dom = std::sync::Arc::make_mut(&mut p.domain);
        dom.scopes[n_inactive].legs[0].cash = vec![
            crate::qmath::q_ratio_u64(40, 100).unwrap().neg(),
            crate::qmath::q_ratio_u64(60, 100).unwrap(),
        ];
        // Raise that scope's world-1 probability lower bound (`legs.is_empty()`) to 0.70.
        let r_win = dom.scopes[n_inactive]
            .terms
            .iter()
            .find(|t| t.legs.is_empty())
            .expect("world probability row")
            .row;
        dom.bounds[r_win] = crate::qmath::q_ratio_u64(70, 100).unwrap();
        let mat = std::sync::Arc::make_mut(&mut p.portfolio_a);
        for coeff in &mut mat.coefficients {
            if coeff.column == win_col {
                coeff.value = crate::qmath::q_ratio_u64(40, 100).unwrap();
            }
        }
    }
    let t1 = std::time::Instant::now();
    let (_, win_alloc) = allocate(&p, &hold, &upper, &tol, 8, Goal::Publish)
        .expect("screened Kalshi positive control must certify");
    let win_ms = t1.elapsed().as_millis();
    assert!(
        win_alloc.gain.is_positive(),
        "genuine winning Kalshi leg buried in 676 scopes must certify positive log growth"
    );
    assert!(
        win_alloc.units[win_col].is_positive(),
        "winning Kalshi leg must be taken"
    );
    assert!(
        win_ms < 2_000,
        "676-scope screened Kalshi positive trade took {win_ms} ms (expected < 2,000 ms)"
    );
}
