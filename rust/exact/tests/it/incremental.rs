//! Compare the sealed transition to full independent certification. The
//! caller supplies edits to the LP and to its witness, not an activity set.
use exact::certificate::{Verdict, WitnessKind};
use exact::num::{PosMag, Sign, Q};
use exact::sparse::{
    check_sparse_lp,
    incremental::{Certified, Delta},
    SparseCoefficient, SparseMatrix,
};

fn q(i: i64) -> Q {
    Q::from_u64_ratio(
        if i < 0 { Sign::Neg } else { Sign::Pos },
        i.unsigned_abs(),
        PosMag::from_u64(7).unwrap(),
    )
}
fn matrix() -> SparseMatrix {
    SparseMatrix {
        rows: 2,
        columns: 3,
        coefficients: [(0, 0), (0, 1), (1, 0), (1, 2)]
            .into_iter()
            .map(|(row, column)| SparseCoefficient {
                row,
                column,
                value: Q::one(),
            })
            .collect(),
    }
}
fn initial() -> Certified {
    let Verdict::Established { checked } = Certified::start(
        matrix(),
        vec![q(2), q(3)],
        vec![q(-7), Q::zero(), Q::zero()],
        vec![q(2), Q::zero(), q(1)],
        vec![q(-7), Q::zero()],
        8,
    ) else {
        panic!("valid starting vertex")
    };
    checked
}
fn changes(a: &[Q], b: &[Q]) -> Vec<(usize, Q)> {
    a.iter()
        .zip(b)
        .enumerate()
        .filter(|(_, (x, y))| x != y)
        .map(|(j, (_, x))| (j, x.clone()))
        .collect()
}
fn cold(v: &Certified) {
    let Verdict::Established { checked } =
        check_sparse_lp(v.matrix(), v.bounds(), v.costs(), v.primal(), v.dual())
    else {
        panic!("infeasible incremental result")
    };
    assert!(
        checked.gap.is_zero()
            && checked.primal_objective == *v.objective()
            && checked.dual_objective == *v.objective()
    );
}

#[test]
fn simultaneous_repricing_resizing_and_basis_switches() {
    let mut s = initial();
    // Maximize (c1+c2−c0)·x0 up to min(b0,b1), including ties and
    // nonzero slack prices. Both sides of the dot products change together.
    for rev in 8..4104u64 {
        let a = q(i64::try_from((rev * 17) % 19).unwrap());
        let b = q(i64::try_from((rev * 13) % 17).unwrap());
        let c: Vec<_> = [5, 7, 11]
            .into_iter()
            .map(|k| q(i64::try_from((rev * k) % 23).unwrap() - 10))
            .collect();
        let mut y = vec![c[1].clone(), c[2].clone()];
        let gain = c[1].add(&c[2]).sub(&c[0]);
        let mut x0 = Q::zero();
        if gain.is_positive() {
            x0 = a.min(&b);
            let i = usize::from(x0 != a);
            y[i] = y[i].sub(&gain);
        }
        let x = vec![x0.clone(), a.sub(&x0), b.sub(&x0)];
        let rhs = vec![a, b];
        let d = Delta {
            from: rev,
            to: rev + 1,
            bounds: &changes(s.bounds(), &rhs),
            costs: &changes(s.costs(), &c),
            primal: &changes(s.primal(), &x),
            dual: &changes(s.dual(), &y),
        };
        let Verdict::Established { checked } = s.advance(&d) else {
            panic!("replacement rejected at {rev}")
        };
        assert!(
            s.bounds() == rhs
                && s.costs() == c
                && s.primal() == x
                && s.dual() == y
                && s.objective() == &checked
                && s.revision() == rev + 1
        );
        cold(&s);
    }
}

#[test]
fn no_omitted_edges_and_failures_do_not_publish() {
    let mut s = initial();
    let start = initial();
    let noop = Delta {
        from: 8,
        to: 9,
        bounds: &[],
        costs: &[],
        primal: &[],
        dual: &[],
    };
    // The second constraint is not named by the proposer. It still has
    // to hold. The transpose control omits a nonbasic column.
    for (d, reason) in [
        (
            Delta {
                bounds: &[(0, q(1))],
                primal: &[(0, q(1))],
                ..noop
            },
            WitnessKind::LpPrimalEquality,
        ),
        (
            Delta {
                dual: &[(0, q(1)), (1, q(-8))],
                ..noop
            },
            WitnessKind::LpDualInfeasible,
        ),
        (
            Delta {
                primal: &[(0, q(3)), (1, q(-1)), (2, Q::zero())],
                ..noop
            },
            WitnessKind::LpPrimalNegative,
        ),
        (
            Delta {
                costs: &[(0, q(-6))],
                ..noop
            },
            WitnessKind::LpDualityGap,
        ),
        (
            Delta {
                primal: &[(0, q(1)), (1, q(1)), (2, q(2))],
                ..noop
            },
            WitnessKind::LpDualityGap,
        ),
    ] {
        assert!(
            matches!(s.advance(&d),Verdict::Refuted{kind,violation,..} if kind==reason && violation.is_positive())
        );
        assert!(
            s.revision() == 8
                && s.bounds() == start.bounds()
                && s.costs() == start.costs()
                && s.primal() == start.primal()
                && s.dual() == start.dual()
        );
        cold(&s);
    }
    for d in [
        Delta { from: 7, ..noop },
        Delta { to: 8, ..noop },
        Delta {
            bounds: &[(0, q(2)), (0, q(2))],
            ..noop
        },
        Delta {
            costs: &[(2, q(0)), (1, q(0))],
            ..noop
        },
        Delta {
            dual: &[(2, q(0))],
            ..noop
        },
        Delta {
            primal: &[(usize::MAX, q(0))],
            ..noop
        },
    ] {
        assert!(matches!(s.advance(&d), Verdict::Rejected { .. }));
    }
    // Reuse of scratch indices from failed patches cannot hide a cell.
    let good = Delta {
        bounds: &[(0, q(1))],
        primal: &[(0, q(1)), (2, q(2))],
        costs: &[(0, q(-3))],
        dual: &[(0, q(-3))],
        ..noop
    };
    assert!(matches!(s.advance(&good),Verdict::Established{checked} if checked==q(1).mul(&q(-3))));
    cold(&s);
    assert!(matches!(s.advance(&good), Verdict::Rejected { .. }));
}

#[test]
fn signed_incidence_cross_terms_and_untouched_cells() {
    // Construct an optimal primal/dual pair independently: b=Ax,
    // c=Aᵀy+s, s≥0 and s·x=0. Include a zero row, a zero column and
    // simultaneous opposing contributions to a shared non-unit edge.
    let rows = 7;
    let columns = 11;
    let mut a = SparseMatrix {
        rows,
        columns,
        coefficients: vec![],
    };
    for row in 0..rows - 1 {
        for column in 0..columns - 1 {
            let n = i64::try_from((row * 13 + column * 3) % 17).unwrap() - 8;
            if n != 0 && (row + column) % 3 != 0 {
                a.coefficients.push(SparseCoefficient {
                    row,
                    column,
                    value: q(n),
                });
            }
        }
    }
    let Verdict::Established { checked: mut s } = Certified::start(
        a.clone(),
        vec![Q::zero(); rows],
        vec![Q::zero(); columns],
        vec![Q::zero(); columns],
        vec![Q::zero(); rows],
        0,
    ) else {
        panic!()
    };
    let mut x = s.primal().to_vec();
    let mut y = s.dual().to_vec();
    for i in 0..1024 {
        let k = (i * 31) % columns;
        x[k] = if i % 3 == 0 {
            Q::zero()
        } else {
            q(i64::try_from(i % 47).unwrap())
        };
        y[i % rows] = q(i64::try_from(i % 23).unwrap() - 11);
        let mut b = vec![Q::zero(); rows];
        let mut c = vec![Q::zero(); columns];
        for e in &a.coefficients {
            b[e.row] = b[e.row].add(&x[e.column].mul(&e.value));
            c[e.column] = c[e.column].add(&y[e.row].mul(&e.value));
        }
        if x[k].is_zero() {
            c[k] = c[k].add(&q(3));
        }
        let from = u64::try_from(i).unwrap();
        let d = Delta {
            from,
            to: from + 1,
            bounds: &changes(s.bounds(), &b),
            costs: &changes(s.costs(), &c),
            primal: &changes(s.primal(), &x),
            dual: &changes(s.dual(), &y),
        };
        // Forge a marginal outside the native support, then reuse every
        // scratch buffer with the correct simultaneous replacement.
        let mut bad = c.clone();
        bad[columns - 1] = q(-1);
        let rejected = Delta {
            costs: &changes(s.costs(), &bad),
            ..d
        };
        assert!(matches!(
            s.advance(&rejected),
            Verdict::Refuted {
                kind: WitnessKind::LpDualInfeasible,
                ..
            }
        ));
        assert!(s.revision() == from);
        cold(&s);
        assert!(matches!(s.advance(&d), Verdict::Established { .. }));
        assert!(s.primal() == x && s.dual() == y && s.costs() == c && s.bounds() == b);
        cold(&s);
    }
}

#[test]
fn starting_matrix_and_all_unpriced_coordinates_are_bound() {
    let s = initial();
    let mut a = matrix();
    a.coefficients[2].value = q(8);
    let begin = |a, x| {
        Certified::start(
            a,
            s.bounds().to_vec(),
            s.costs().to_vec(),
            x,
            s.dual().to_vec(),
            8,
        )
    };
    assert!(!matches!(
        begin(a, s.primal().to_vec()),
        Verdict::Established { .. }
    ));
    assert!(!matches!(
        begin(matrix(), vec![q(1), q(1), q(2)]),
        Verdict::Established { .. }
    ));
    let a = SparseMatrix {
        rows: 1,
        columns: 1,
        coefficients: vec![],
    };
    let Verdict::Established { checked: mut z } =
        Certified::start(a, vec![q(0)], vec![q(0)], vec![q(0)], vec![q(0)], 0)
    else {
        panic!()
    };
    let noop = Delta {
        from: 0,
        to: 1,
        primal: &[],
        dual: &[],
        bounds: &[],
        costs: &[],
    };
    assert!(matches!(
        z.advance(&Delta {
            costs: &[(0, q(-1))],
            ..noop
        }),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            ..
        }
    ));
    assert!(matches!(
        z.advance(&Delta {
            bounds: &[(0, q(1))],
            ..noop
        }),
        Verdict::Refuted {
            kind: WitnessKind::LpPrimalEquality,
            ..
        }
    ));
    assert!(matches!(z.advance(&noop), Verdict::Established { .. }));
    cold(&z);
}
