use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::PostingTerm;
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::policy_growth::check_policy_growth;
use exact::policy_growth::ConditionalMoments;
use exact::policy_invariant::{
    observed_state_constraints, CashMaintenance, InvariantEvent, InvariantProgram, StateConstraint,
};
use exact::policy_log_bound::ResidualCertificate;
use exact::policy_operator::{
    constant_expression, SymbolicPath, SymbolicPosting, SymbolicTransition,
};
use proposer::invariant::prove_invariant;
use proposer::policy_growth::{prove_capital_floor_growth, prove_constant_bias_growth};

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}

fn source() -> InvariantProgram {
    let Opt::Some { value: initial } =
        observed_state_constraints(3, &[0], &[Opt::Some { value: Q::one() }])
    else {
        panic!("original initial relation")
    };
    InvariantProgram {
        dimension: 3,
        state: vec![0],
        initial,
        bounds: vec![Opt::None; 3],
        premises: vec![],
        events: vec![InvariantEvent {
            updated: vec![0],
            transition: SymbolicTransition {
                constraints: vec![input(1), input(2)],
                elapsed: input(2),
                coordinates: vec![SymbolicPath {
                    opening: input(0),
                    postings: vec![SymbolicPosting {
                        occurrence_id: 1,
                        occurs: constant_expression(&Q::one()),
                        term: PostingTerm {
                            id: 1,
                            input_count: 1,
                            expression: input(0),
                        },
                        inputs: vec![input(1)],
                    }],
                }],
            },
            cash: vec![CashMaintenance {
                coordinate: 0,
                required: vec![constant_expression(&Q::zero()); 2],
            }],
        }],
        wealth: StateConstraint {
            coefficients: vec![Q::one()],
            remainder: constant_expression(&Q::zero()),
        },
    }
}

#[test]
fn search_derives_the_full_unbounded_source_certificate() {
    let program = source();
    let invariant = prove_invariant(&program, vec![], Q::one()).expect("source dual construction");
    let moments = [ConditionalMoments { features: vec![] }];
    let growth = prove_capital_floor_growth(&program, &invariant, &moments, &PosQ::one(), 8)
        .expect("actual growth and bias certificate");
    assert!(growth.parameters.rate.is_zero());
    assert_eq!(growth.events.len(), program.events.len());
    let unsupported = PosQ::unit_fraction(PosMag::from_u64(2).expect("positive denominator"));
    assert!(prove_capital_floor_growth(&program, &invariant, &moments, &unsupported, 8).is_err());
    assert!(prove_capital_floor_growth(&program, &invariant, &[], &PosQ::one(), 8).is_err());
}

#[test]
fn search_cannot_relabel_an_unbounded_debit_as_capital_preservation() {
    let mut program = source();
    program.events[0].transition.coordinates[0].postings[0].inputs[0] = ScalarExpr::Neg {
        a: Box::new(input(1)),
    };
    assert!(prove_invariant(&program, vec![], Q::one()).is_err());
}

/// An algebraic continuing-growth control, not a claim that a venue supplies this return.
/// Every W >= 1 remains in the source support; the original posting itself credits W.
#[test]
fn search_proves_positive_growth_from_the_original_unbounded_wealth_ratio() {
    let mut program = source();
    program.events[0].transition.coordinates[0].postings[0].inputs[0] = input(0);
    program.events[0].transition.elapsed = constant_expression(&Q::one());
    let invariant = prove_invariant(&program, vec![], Q::one()).expect("original hard invariant");
    let moments = [ConditionalMoments { features: vec![] }];
    let rate = PosQ::unit_fraction(PosMag::from_u64(2).expect("positive denominator")).to_q();
    let witness = prove_constant_bias_growth(&program, &invariant, &moments, &rate, 8)
        .expect("positive source ratio certificate");
    assert!(witness.parameters.rate == rate);
    assert!(witness.parameters.rate.is_positive());
    assert!(program
        .bounds
        .iter()
        .all(|bound| matches!(bound, Opt::None)));
    let ResidualCertificate::LogComparisons {
        comparisons,
        logarithms,
        ..
    } = &witness.events[0].residual
    else {
        panic!("the original wealth logarithms must be compared jointly")
    };
    assert_eq!(comparisons.len(), 1);
    assert!(logarithms.is_empty());
    assert!(matches!(
        check_policy_growth(&program, &invariant, &moments, &witness),
        Verdict::Established { .. }
    ));

    let mut no_credit = program.clone();
    no_credit.events[0].transition.coordinates[0].postings[0].inputs[0] =
        constant_expression(&Q::zero());
    let preserved = prove_invariant(&no_credit, vec![], Q::one())
        .expect("zero growth still preserves the original capital floor");
    assert!(prove_constant_bias_growth(&no_credit, &preserved, &moments, &rate, 8).is_err());
    assert!(!matches!(
        check_policy_growth(&no_credit, &preserved, &moments, &witness),
        Verdict::Established { .. }
    ));

    let mut excessive = witness.clone();
    excessive.parameters.rate = Q::one();
    assert!(!matches!(
        check_policy_growth(&program, &invariant, &moments, &excessive),
        Verdict::Established { .. }
    ));
    assert!(prove_constant_bias_growth(&program, &invariant, &moments, &Q::one(), 8).is_err());

    let mut slower = program.clone();
    slower.events[0].transition.elapsed = constant_expression(&Q::one().add(&Q::one()));
    let preserved = prove_invariant(&slower, vec![], Q::one()).expect("same cash invariant");
    assert!(!matches!(
        check_policy_growth(&slower, &preserved, &moments, &witness),
        Verdict::Established { .. }
    ));
}
