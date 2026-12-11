use exact::certificate::{Verdict, WitnessKind};
use exact::growth_certificate::{
    check_growth, GrowthCertificate, GrowthProblem, ProjectedCredalDomain,
};
use exact::logarithm::log_interval;
use exact::num::{PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::sparse::{
    check_sparse_dual, check_sparse_growth, check_sparse_lp, check_sparse_primal,
    check_sparse_structure, sparse_matrix_vector, sparse_transpose_vector, SparseCoefficient,
    SparseGrowthProblem, SparseMatrix,
};

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap())
}
fn coefficient(row: usize, column: usize, value: Q) -> SparseCoefficient {
    SparseCoefficient { row, column, value }
}
fn value(result: Opt<Vec<Q>>) -> Vec<Q> {
    match result {
        Opt::Some { value } => value,
        Opt::None => panic!("valid shape"),
    }
}

#[test]
fn sparse_lp_checks_actual_objectives_and_all_implicit_zero_coordinates() {
    let matrix = SparseMatrix {
        rows: 1,
        columns: 3,
        coefficients: vec![coefficient(0, 0, Q::one()), coefficient(0, 1, Q::one())],
    };
    let primal = vec![Q::one(), Q::zero(), Q::zero()];
    let dual = vec![Q::one()];
    let costs = vec![Q::one(), q(2, 1), Q::zero()];
    let Verdict::Established { checked } =
        check_sparse_lp(&matrix, &[Q::one()], &costs, &primal, &dual)
    else {
        panic!("known optimum")
    };
    assert!(checked.primal_objective == Q::one());
    assert!(checked.dual_objective == Q::one());
    assert!(checked.gap.is_zero());
    // Column2 has no stored coefficient and no proposed quantity, but its dual inequality
    // still matters. Omitting this column would incorrectly certify an unbounded objective.
    assert!(matches!(
        check_sparse_dual(&matrix, &[Q::one(), q(2, 1), Q::one().neg()], &dual),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            ..
        }
    ));
    let zero_row = SparseMatrix {
        rows: 2,
        columns: 1,
        coefficients: vec![coefficient(0, 0, Q::one())],
    };
    assert!(matches!(
        check_sparse_primal(&zero_row, &[Q::one(), Q::one()], &[Q::one()]),
        Verdict::Refuted {
            kind: WitnessKind::LpPrimalEquality,
            ..
        }
    ));
}

#[test]
fn rectangular_sparse_products_match_independent_hand_calculation() {
    let matrix = SparseMatrix {
        rows: 2,
        columns: 3,
        coefficients: vec![
            coefficient(0, 0, q(2, 1)),
            coefficient(0, 2, q(3, 1)),
            coefficient(1, 1, Q::one().neg()),
            coefficient(1, 2, q(1, 2)),
        ],
    };
    assert!(
        value(sparse_matrix_vector(&matrix, &[q(2, 1), q(3, 1), q(4, 1)]))
            == vec![q(16, 1), Q::one().neg()]
    );
    assert!(
        value(sparse_transpose_vector(&matrix, &[q(3, 1), q(2, 1)]))
            == vec![q(6, 1), q(2, 1).neg(), q(10, 1)]
    );
}

#[test]
fn duplicate_unordered_and_out_of_dimension_coefficients_are_rejected() {
    let mut matrix = SparseMatrix {
        rows: 1,
        columns: 2,
        coefficients: vec![coefficient(0, 0, Q::one()), coefficient(0, 0, Q::one())],
    };
    assert!(matches!(
        check_sparse_structure(&matrix),
        Verdict::Rejected { .. }
    ));
    matrix.coefficients = vec![coefficient(0, 1, Q::one()), coefficient(0, 0, Q::one())];
    assert!(matches!(
        check_sparse_structure(&matrix),
        Verdict::Rejected { .. }
    ));
    matrix.coefficients = vec![coefficient(0, 2, Q::one())];
    assert!(matches!(
        check_sparse_structure(&matrix),
        Verdict::Rejected { .. }
    ));
    assert!(matches!(
        sparse_matrix_vector(&matrix, &[Q::one(), Q::one()]),
        Opt::None
    ));
}

fn growth_control() -> (GrowthProblem, SparseGrowthProblem, GrowthCertificate) {
    let reference = vec![q(3, 2), q(3, 4)];
    let lower = |x: &Q| match log_interval(x, 8) {
        Opt::Some { value } => value.lower,
        Opt::None => panic!("positive"),
    };
    let dense = GrowthProblem {
        portfolio_a: vec![vec![Q::one(), Q::one()]],
        portfolio_b: vec![Q::one()],
        credal: ProjectedCredalDomain {
            a: vec![vec![Q::one()]],
            b: vec![Q::one()],
            projection: vec![vec![q(1, 2)], vec![q(1, 2)]],
        },
        bankroll: PosQ::one(),
        base_cash: vec![Q::one(), Q::one()],
        fixed_cost: vec![Q::zero(), Q::zero()],
        cash_flow: vec![vec![Q::one(), Q::zero()], vec![q(1, 2).neg(), Q::zero()]],
        unit_cost: vec![vec![Q::zero(), Q::zero()], vec![Q::zero(), Q::zero()]],
        continuation: vec![Q::zero(), Q::zero()],
    };
    let sparse = SparseGrowthProblem {
        portfolio_a: SparseMatrix {
            rows: 1,
            columns: 2,
            coefficients: vec![coefficient(0, 0, Q::one()), coefficient(0, 1, Q::one())],
        },
        portfolio_b: dense.portfolio_b.clone(),
        credal: dense.credal.clone(),
        bankroll: dense.bankroll.clone(),
        base_cash: dense.base_cash.clone(),
        fixed_cost: dense.fixed_cost.clone(),
        cash_flow: dense.cash_flow.clone(),
        unit_cost: dense.unit_cost.clone(),
        continuation: dense.continuation.clone(),
    };
    let certificate = GrowthCertificate {
        candidate: vec![q(1, 2), q(1, 2)],
        reference: reference.clone(),
        probability_dual: vec![q(1, 2).mul(&lower(&reference[0]).add(&lower(&reference[1])))],
        adverse_lifts: vec![vec![Q::one()]],
        mixture: vec![Q::one()],
        portfolio_dual: vec![Q::zero()],
        log_terms: 8,
        maximum_gap: q(3, 1_000_000_000_000),
    };
    (dense, sparse, certificate)
}

#[test]
fn nonlinear_sparse_control_matches_proved_dense_bracket_and_refutes_forgery() {
    let (dense, sparse, mut certificate) = growth_control();
    let actual = check_sparse_growth(&sparse, &certificate);
    assert!(
        matches!(&actual,Verdict::Established {checked} if checked.candidate_wealth==vec![q(3,2),q(3,4)])
    );
    assert!(actual == check_growth(&dense, &certificate));
    certificate.portfolio_dual[0] = Q::one();
    assert!(matches!(
        check_sparse_growth(&sparse, &certificate),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            ..
        }
    ));
}

#[test]
fn sparse_growth_keeps_zero_probability_solvency_worlds() {
    let (_, mut sparse, certificate) = growth_control();
    sparse.credal.projection = vec![vec![Q::one()], vec![Q::zero()]];
    sparse.fixed_cost[1] = q(2, 1);
    assert!(matches!(
        check_sparse_growth(&sparse, &certificate),
        Verdict::Refuted {
            kind: WitnessKind::NonPositiveWealth,
            ..
        }
    ));
}

#[test]
fn full_dimension_control_does_not_allocate_a_dense_matrix() {
    let dimension = 34_576;
    let matrix = SparseMatrix {
        rows: dimension,
        columns: dimension,
        coefficients: (0..dimension)
            .map(|index| coefficient(index, index, Q::one()))
            .collect(),
    };
    let ones = vec![Q::one(); dimension];
    let Verdict::Established { checked } = check_sparse_lp(&matrix, &ones, &ones, &ones, &ones)
    else {
        panic!("diagonal full-dimensional optimum")
    };
    assert!(checked.primal_objective == Q::from_u64(34_576));
    assert!(checked.gap.is_zero());
}
