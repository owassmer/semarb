//! The quantity, execution debit, fee and cash denominator are real recorded
//! coordinates. The pairing, horizon and restrictions are controlled changes,
//! NOT a claim about an actual intervention or available capital at submission.
#[path = "frontier.rs"]
mod frontier;
#[path = "conversion.rs"]
mod conversion;
#[path = "sequence.rs"]
mod sequence;
#[path = "successor.rs"]
mod successor;

use super::{amount, object, qu, JsonParser};
use exact::{
    amount::ScalarExpr,
    certificate::WitnessKind,
    conservation::{Occurrence, PostingTerm, TermPosting},
    num::Q,
    policy_certificate::{
        InputScaling, PolicyAction, PolicyCoordinates, PolicyLaw, PolicyModel, PolicyOutcome,
        PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState,
    },
};
use proposer::{
    growth::{
        compare_pure,
        outer::{solve, verify, Restriction, Support},
    },
    ProposerError,
};

fn model() -> (PolicyModel, Support, Vec<Vec<bool>>) {
    let cash = JsonParser::new(include_str!(
        "../../../../tests/fixtures/exchange_truth/kalshi_balance.json"
    ))
    .parse_val();
    let wealth = amount(&object(&cash)["balance_dollars"]);
    let order = JsonParser::new(include_str!(
        "../../../../tests/fixtures/exchange_truth/kalshi_order_canceled_partial.json"
    ))
    .parse_val();
    let row = object(&object(&order)["order"]);
    let qty = amount(&row["fill_count_fp"]);
    let cost = qty.mul(&amount(&row["yes_price_dollars"]));
    assert!(cost == amount(&row["maker_fill_cost_dollars"]) && cost == qu(53924, 10000));
    assert!(qty == qu(1037, 100) && qty.sub(&amount(&row["initial_count_fp"])).is_negative());
    let commission = amount(&row["maker_fees_dollars"]).add(&amount(&row["taker_fees_dollars"]));
    let opening = PolicyState {
        information_class: 0,
        pools: vec![PolicyPool {
            pool_id: 1,
            unit_id: 1,
            opening_cash: wealth.clone(),
            numeraire_rate: Q::one(),
        }],
    };
    let mut states = vec![opening.clone()];
    let mut path = |ts: u64, postings: Vec<Q>| {
        let mut next = opening.clone();
        next.information_class = u64::try_from(states.len()).unwrap();
        next.pools[0].opening_cash = wealth.add(&exact::conservation::sum_postings(&postings));
        states.push(next);
        let maintenance = vec![Q::zero(); postings.len() + 1];
        let postings = postings
            .into_iter()
            .enumerate()
            .map(|(i, amount)| {
                let id = u64::try_from(i).unwrap();
                PolicyPosting {
                    occurrence: Occurrence {
                        id,
                        inputs: vec![amount.clone()],
                    },
                    term: PostingTerm {
                        id,
                        input_count: 1,
                        expression: ScalarExpr::Input { name: 0 },
                    },
                    term_input_scaling: vec![InputScaling::Fixed],
                    posting: TermPosting {
                        term_id: id,
                        occurrence_id: id,
                        amount,
                    },
                }
            })
            .collect();
        PolicyOutcome {
            next_state: states.len() - 1,
            elapsed: Q::from_u64(ts),
            pool_paths: vec![PolicyPoolPath {
                maintenance,
                postings,
            }],
        }
    };
    let hold = PolicyAction {
        from_state: 0,
        decision_id: 19,
        outcomes: vec![path(5, vec![]), path(5, vec![])],
    };
    let trade = PolicyAction {
        from_state: 0,
        decision_id: 20,
        outcomes: vec![
            path(5, vec![]),
            path(2, vec![cost.neg(), commission.neg(), qty]),
            path(5, vec![]),
            path(3, vec![cost.neg(), commission.neg()]),
        ],
    };
    let law = PolicyLaw {
        law_id: 0,
        probabilities: vec![
            vec![qu(4, 5), qu(1, 5)],
            vec![Q::zero(), qu(4, 5), qu(1, 5), Q::zero()],
        ],
    };
    (
        PolicyModel {
            coordinates: PolicyCoordinates::NativeBalances,
            states,
            actions: vec![hold, trade],
            laws: vec![law],
        },
        Support {
            grades: vec![vec![0, 1], vec![0, 0, 1, 1]],
            marginals: vec![vec![qu(4, 5), qu(1, 5)]],
            mixtures: std::collections::BTreeMap::new(),
            restrictions: vec![],
        },
        vec![vec![false; 2], vec![false; 4]],
    )
}

#[test]
fn partial_fill_marginals_and_licensed_restrictions_have_different_rates() {
    let (mut m, mut s, no) = model();
    let fixed = compare_pure(&m, &no, &no, 0, 6).unwrap();
    assert_eq!(fixed.best, Some(1));
    let free = solve(&m, &no, &no, 0, 6, &s).unwrap();
    verify(&m, &no, &no, 0, 6, &s, &free).unwrap();
    assert_eq!(free.comparison.best, None);
    assert!(free.proofs[0][1].upper.value.is_negative());
    assert!(free.proofs[0][1].lower.primal[3].is_zero());
    assert!(free.proofs[0][1].lower.primal[5] == qu(1, 5));
    // A lower bound on favorable execution mass, NOT unconditional fills.
    s.restrictions.push(Restriction {
        law: 0,
        terms: vec![(1, 1, Q::one())],
        lower: qu(3, 5),
        upper: qu(4, 5),
    });
    let priced = solve(&m, &no, &no, 0, 6, &s).unwrap();
    verify(&m, &no, &no, 0, 6, &s, &priced).unwrap();
    assert_eq!(priced.comparison.dominant, Some(1));
    assert!(priced.proofs[0][1].lower.primal[3] == qu(3, 5));
    let mut wrong = priced.clone();
    wrong.proofs[0][1].lower.dual[0] = Q::one();
    assert!(verify(&m, &no, &no, 0, 6, &s, &wrong).is_err());
    let mut wrong = priced.clone();
    wrong.proofs[0][1].upper.primal[1] = Q::zero();
    assert!(verify(&m, &no, &no, 0, 6, &s, &wrong).is_err());
    let mut wrong = priced.clone();
    wrong.comparison.best = None;
    assert!(verify(&m, &no, &no, 0, 6, &s, &wrong).is_err());
    let mut open = no.clone();
    open[1][3] = true;
    let pending = solve(&m, &no, &open, 0, 6, &s).unwrap();
    assert!(pending.comparison.rates[1].is_none());
    assert_eq!(pending.comparison.best, None);
    // A nominal zero does not exclude positive mass in the outer set.
    let delayed = solve(&m, &open, &no, 0, 6, &s).unwrap();
    assert!(delayed.proofs[0][1].delayed.value == qu(1, 5));
    assert!(delayed.comparison.rates[1].as_ref().unwrap().1.is_zero());
    assert!(verify(&m, &open, &no, 0, 6, &s, &priced).is_err());
    s.restrictions.push(Restriction {
        law: 0,
        terms: vec![(1, 3, Q::one())],
        lower: Q::zero(),
        upper: Q::zero(),
    });
    let bounded = solve(&m, &open, &no, 0, 6, &s).unwrap();
    assert_eq!(bounded.comparison.best, Some(1));
    // Every Null path is still checked structurally.
    m.actions[1].outcomes[3].pool_paths[0].maintenance[0] = Q::from_u64(1000);
    assert!(matches!(
        solve(&m, &open, &no, 0, 6, &s),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PoolShortfall,
            ..
        })
    ));
}

#[test]
fn joint_row_binds_all_programs_without_vacuous_laws() {
    let (m, mut s, no) = model();
    s.restrictions.push(Restriction {
        law: 0,
        terms: vec![(1, 1, Q::one()), (0, 0, Q::one().neg())],
        lower: Q::zero(),
        upper: Q::zero(),
    });
    let r = solve(&m, &no, &no, 0, 6, &s).unwrap();
    assert!(r.proofs[0][1].lower.primal[3] == qu(4, 5));
    assert_eq!(r.comparison.best, Some(1));
    s.restrictions[0].upper = Q::one();
    s.restrictions[0].lower = qu(1, 100);
    assert!(solve(&m, &no, &no, 0, 6, &s).is_err());
    s.restrictions[0].lower = Q::zero();
    s.restrictions[0].terms.push((0, 0, Q::one()));
    assert!(solve(&m, &no, &no, 0, 6, &s).is_err());
    s.restrictions.clear();
    s.marginals[0].reverse();
    assert!(solve(&m, &no, &no, 0, 6, &s).is_err());
}
