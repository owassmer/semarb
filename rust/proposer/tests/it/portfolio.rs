use exact::growth_certificate::{GrowthProblem, ProjectedCredalDomain};
use exact::num::{PosQ, Q};
use proposer::portfolio::{certify_portfolio, propose_maximin_portfolio};
use proposer::{q_from_i64, q_ratio_u64};

fn identity(size: usize) -> Vec<Vec<Q>> {
    (0..size)
        .map(|i| {
            (0..size)
                .map(|j| if i == j { Q::one() } else { Q::zero() })
                .collect()
        })
        .collect()
}

#[test]
fn correlated_portfolio_gets_one_joint_bracket() {
    let problem = GrowthProblem {
        portfolio_a: vec![vec![Q::one(), Q::one(), Q::one()]],
        portfolio_b: vec![Q::one()],
        credal: ProjectedCredalDomain {
            a: vec![vec![Q::one(); 2]],
            b: vec![Q::one()],
            projection: identity(2),
        },
        bankroll: PosQ::one(),
        base_cash: vec![Q::one(); 2],
        fixed_cost: vec![Q::zero(); 2],
        cash_flow: vec![
            vec![Q::from_u64(2), q_from_i64(-1), Q::zero()],
            vec![q_from_i64(-1), Q::from_u64(2), Q::zero()],
        ],
        unit_cost: vec![vec![Q::zero(); 3]; 2],
        continuation: vec![Q::zero(); 2],
    };
    let proposal = propose_maximin_portfolio(&problem).unwrap();
    assert!(proposal.quantities[0] == q_ratio_u64(1, 2).unwrap());
    assert!(proposal.quantities[1] == q_ratio_u64(1, 2).unwrap());
    let result = certify_portfolio(
        &problem,
        &proposal.quantities,
        &proposal.reference_wealth,
        Some(&proposal.adverse_law),
        8,
    )
    .unwrap();
    assert!(result.checked.lower.is_positive());
    assert!(result.checked.candidate_wealth == vec![q_ratio_u64(3, 2).unwrap(); 2]);
    assert!(!result.checked.gap.is_negative());
}

#[test]
fn separate_cash_pools_do_not_duplicate_shared_depth() {
    let problem = GrowthProblem {
        portfolio_a: vec![
            vec![Q::one(), Q::zero(), Q::one(), Q::zero(), Q::zero()],
            vec![Q::zero(), Q::one(), Q::zero(), Q::one(), Q::zero()],
            vec![Q::one(), Q::one(), Q::zero(), Q::zero(), Q::one()],
        ],
        portfolio_b: vec![Q::one(); 3],
        credal: ProjectedCredalDomain {
            a: vec![vec![Q::one()]],
            b: vec![Q::one()],
            projection: identity(1),
        },
        bankroll: PosQ::one(),
        base_cash: vec![Q::one()],
        fixed_cost: vec![Q::zero()],
        cash_flow: vec![vec![Q::one(), Q::one(), Q::zero(), Q::zero(), Q::zero()]],
        unit_cost: vec![vec![Q::zero(); 5]],
        continuation: vec![Q::zero()],
    };
    let proposal = propose_maximin_portfolio(&problem).unwrap();
    assert!(proposal.quantities[0].add(&proposal.quantities[1]) == Q::one());
    let result = certify_portfolio(
        &problem,
        &proposal.quantities,
        &proposal.reference_wealth,
        None,
        8,
    )
    .unwrap();
    assert!(result.checked.candidate_wealth == vec![Q::from_u64(2)]);
    let forged = vec![Q::one(), Q::one(), Q::zero(), Q::zero(), Q::zero()];
    assert!(certify_portfolio(&problem, &forged, &proposal.reference_wealth, None, 8).is_err());
}

#[test]
fn actual_nonaffine_charge_is_in_lower_while_relaxation_stays_upper() {
    // x is one executed order, f its actual ticket charge, s the native quantity slack.
    // The upper relaxation is allowed to omit the ticket; the lower candidate must pay it.
    let problem = GrowthProblem {
        portfolio_a: vec![vec![Q::one(), Q::zero(), Q::one()]],
        portfolio_b: vec![Q::one()],
        credal: ProjectedCredalDomain {
            a: vec![vec![Q::one()]],
            b: vec![Q::one()],
            projection: identity(1),
        },
        bankroll: PosQ::one(),
        base_cash: vec![Q::one()],
        fixed_cost: vec![Q::zero()],
        cash_flow: vec![vec![Q::one(), Q::one().neg(), Q::zero()]],
        unit_cost: vec![vec![Q::zero(); 3]],
        continuation: vec![Q::zero()],
    };
    let proposal = propose_maximin_portfolio(&problem).unwrap();
    let actual = vec![Q::one(), q_ratio_u64(1, 10).unwrap(), Q::zero()];
    let result = certify_portfolio(&problem, &actual, &proposal.reference_wealth, None, 8).unwrap();
    assert!(result.checked.candidate_wealth == vec![q_ratio_u64(19, 10).unwrap()]);
    assert!(result.checked.gap.is_positive());
    let ruin = vec![Q::one(), Q::from_u64(2), Q::zero()];
    assert!(certify_portfolio(&problem, &ruin, &proposal.reference_wealth, None, 8).is_err());
}
