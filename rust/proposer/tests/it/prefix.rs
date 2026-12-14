//! Ordered posting controls, not forecasts. In particular the disposition
//! of future credit is a path input, never a grant of present liquidity.
use exact::amount::ScalarExpr;
use exact::conservation::{Occurrence, PostingTerm, TermPosting};
use exact::policy_certificate::{
    InputScaling, PolicyAction, PolicyCoordinates, PolicyLaw, PolicyModel, PolicyOutcome,
    PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState,
};
use proposer::growth::prefix::requirements;
use proposer::q_from_i64 as q;

fn path(start: u64, postings: &[i64], maintenance: &[i64]) -> PolicyPoolPath {
    PolicyPoolPath {
        postings: postings
            .iter()
            .enumerate()
            .map(|(i, &amount)| {
                let id = start + u64::try_from(i).unwrap();
                PolicyPosting {
                    occurrence: Occurrence {
                        id,
                        inputs: vec![q(amount)],
                    },
                    term: PostingTerm {
                        id,
                        input_count: 1,
                        expression: ScalarExpr::Input { name: 0 },
                    },
                    term_input_scaling: vec![InputScaling::Fixed],
                    posting: TermPosting {
                        occurrence_id: id,
                        term_id: id,
                        amount: q(amount),
                    },
                }
            })
            .collect(),
        maintenance: maintenance.iter().copied().map(q).collect(),
    }
}
fn model() -> PolicyModel {
    let pool = |pool_id| PolicyPool {
        pool_id,
        unit_id: 42,
        opening_cash: q(100),
        numeraire_rate: q(1),
    };
    let branch = |x, y| PolicyOutcome {
        next_state: 0,
        elapsed: q(1),
        pool_paths: vec![x, y],
    };
    PolicyModel {
        coordinates: PolicyCoordinates::NativeBalances,
        states: vec![PolicyState {
            information_class: 0,
            pools: vec![pool(1), pool(2)],
        }],
        actions: vec![PolicyAction {
            from_state: 0,
            decision_id: 12,
            outcomes: vec![
                branch(
                    path(1, &[-30, 10, -12, 32], &[1, 20, 0, 1, 1]),
                    path(5, &[-8, 8], &[2, 2, 2]),
                ),
                branch(
                    path(7, &[5, -5], &[0, 0, 0]),
                    path(9, &[-45, 45], &[0, 11, 0]),
                ),
            ],
        }],
        laws: vec![PolicyLaw {
            law_id: 1,
            probabilities: vec![vec![q(1), q(0)]],
        }],
    }
}

#[test]
fn cash_draw_is_not_maintenance_or_sum_of_exclusive_outcomes() {
    let r = requirements(&model(), 0, 8).unwrap();
    assert_eq!(r.unit, 42);
    let first = &r.paths[0][0];
    assert_eq!(
        (first.pool_id, first.binding_prefix, first.draw_prefix),
        (1, 1, 3)
    );
    assert!(first.required == q(50) && first.peak_draw == q(32));
    assert!(r.paths[0][1].required == q(10));
    assert!(r.paths[1][0].peak_draw == q(0));
    assert_eq!(r.paths[1][0].draw_prefix, 0);
    assert!(r.reserve == [q(50), q(56)]);
    // max(32+8,0+45); the zero-probability structural branch binds.
    assert!(r.cash_draw == q(45));
}

#[test]
fn reject_bad_unit_corrupt_evidence_and_bankrupt_prefix_on_null_branch() {
    let mut m = model();
    assert!(requirements(&m, 1, 8).is_err());
    m.states[0].pools[1].unit_id = 2;
    assert!(requirements(&m, 0, 8).is_err());
    m = model();
    m.actions[0].outcomes[1].pool_paths[1] = path(9, &[-101, 101], &[0, 0, 0]);
    assert!(requirements(&m, 0, 8).is_err());
    m = model();
    m.actions[0].outcomes[0].pool_paths[0].postings[0]
        .posting
        .amount = q(0);
    assert!(requirements(&m, 0, 8).is_err());
    m = model();
    m.coordinates = PolicyCoordinates::CapitalNormalized;
    assert!(requirements(&m, 0, 8).is_err());
}

#[test]
fn timing_separates_otherwise_identical_cash_totals() {
    let mut m = model();
    for (debit, credit) in [(70, 30), (2, 1), (99, 1)] {
        for (seq, worst) in [
            ([credit, -debit, debit - credit], debit - credit),
            ([-debit, credit, debit - credit], debit),
        ] {
            m.actions[0].outcomes[0].pool_paths[0] = path(1, &seq, &[0, 0, 0, 0]);
            let r = requirements(&m, 0, 8).unwrap();
            assert!(r.paths[0][0].required == q(worst));
            assert!(r.paths[0][0].peak_draw == q(worst));
        }
    }
}
