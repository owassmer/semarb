use exact::num::Q;
use exact::sparse::{SparseCoefficient, SparseMatrix};
use proposer::sparse_portfolio::solve_with_slack_basis;
use proposer::{q_from_i64, solve_standard_form, LpSolution, StandardFormLp};

#[test]
fn sparse_native_rows_match_independent_dense_solver_including_degeneracy() {
    for bound in 0..5 {
        for reward in 1..5 {
            let a = vec![
                vec![Q::one(), Q::one(), Q::one(), Q::zero()],
                vec![Q::one(), Q::zero(), Q::zero(), Q::one()],
            ];
            let b = vec![Q::from_u64(bound), Q::from_u64(2)];
            let c = vec![q_from_i64(-reward), q_from_i64(-1), Q::zero(), Q::zero()];
            let mut coefficients = Vec::new();
            for (row, values) in a.iter().enumerate() {
                for (column, value) in values.iter().enumerate() {
                    if !value.is_zero() {
                        coefficients.push(SparseCoefficient {
                            row,
                            column,
                            value: value.clone(),
                        });
                    }
                }
            }
            let matrix = SparseMatrix {
                rows: 2,
                columns: 4,
                coefficients,
            };
            let sparse = solve_with_slack_basis(&matrix, &b, &c, 2).unwrap();
            let dense = solve_standard_form(&StandardFormLp::build(a, b, c).unwrap()).unwrap();
            let LpSolution::Optimal { objective, .. } = dense else {
                panic!("bounded control must be optimal");
            };
            assert!(sparse.objective == objective);
        }
    }
}

#[test]
fn full_source_scale_retains_every_native_column_and_row() {
    // Cardinality of the supplied real tape's native full books. This control tests the
    // representation and complete audit, not market economics or a performance acceptance claim.
    let n = 34_576usize;
    let mut coefficients = Vec::with_capacity(2 * n);
    for row in 0..n {
        coefficients.push(SparseCoefficient {
            row,
            column: row,
            value: Q::one(),
        });
        coefficients.push(SparseCoefficient {
            row,
            column: n + row,
            value: Q::one(),
        });
    }
    let matrix = SparseMatrix {
        rows: n,
        columns: 2 * n,
        coefficients,
    };
    let b = vec![Q::one(); n];
    let mut c = vec![Q::one().neg(); n];
    c.resize(2 * n, Q::zero());
    let result = solve_with_slack_basis(&matrix, &b, &c, n).unwrap();
    assert!(result.primal[..n].iter().all(|x| *x == Q::one()));
    assert!(result.primal[n..].iter().all(Q::is_zero));
    assert!(result.dual.iter().all(|y| *y == Q::one().neg()));
    assert!(result.objective == Q::from_u64(34_576).neg());
}

#[test]
fn missing_slack_or_unbounded_native_ray_is_an_error() {
    let missing = SparseMatrix {
        rows: 1,
        columns: 2,
        coefficients: vec![SparseCoefficient {
            row: 0,
            column: 0,
            value: Q::one(),
        }],
    };
    assert!(
        solve_with_slack_basis(&missing, &[Q::one()], &[Q::one().neg(), Q::zero()], 1).is_err()
    );
    let unbounded = SparseMatrix {
        rows: 1,
        columns: 2,
        coefficients: vec![SparseCoefficient {
            row: 0,
            column: 1,
            value: Q::one(),
        }],
    };
    assert!(
        solve_with_slack_basis(&unbounded, &[Q::one()], &[Q::one().neg(), Q::zero()], 1).is_err()
    );
}
