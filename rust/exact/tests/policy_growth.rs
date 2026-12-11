//! Algebraic positive/adverse controls for actual growth-certificate composition.
//! These do not substitute for original account/book production correspondence controls.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::PostingTerm;
use exact::num::{PosQ, Q};
use exact::opt::Opt;
use exact::policy_growth::{
    BellmanParameters, BiasBoundsWitness, ConditionalMoments, EventBellmanWitness,
    PolicyGrowthWitness, check_bellman_event, check_bias_bounds, check_policy_growth,
};
use exact::policy_invariant::{
    CashMaintenance, ImplicationProof, InvariantEvent, InvariantProgram, InvariantWitness,
    StateConstraint, check_invariant_program, implication_residual, observed_state_constraints,
};
use exact::policy_log_bound::{LogBoundWitness, ResidualCertificate};
use exact::policy_operator::{
    SymbolicPath, SymbolicPosting, SymbolicTransition, constant_expression,
};
use exact::policy_residual::{LogTerm, PolicyResidual};

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}
fn region(multipliers: Vec<Q>) -> ImplicationProof {
    ImplicationProof::Region { multipliers }
}
fn some<T>(value: Opt<T>) -> T {
    match value {
        Opt::Some { value } => value,
        Opt::None => panic!("valid control construction"),
    }
}
fn positive(value: Verdict<()>) -> bool {
    matches!(value, Verdict::Established { checked: () })
}

fn capital_floor() -> (
    InvariantProgram,
    InvariantWitness,
    Vec<ConditionalMoments>,
    PolicyGrowthWitness,
) {
    let program = InvariantProgram {
        dimension: 3,
        state: vec![0],
        initial: some(observed_state_constraints(
            3,
            &[0],
            &[Opt::Some { value: Q::one() }],
        )),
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
    };
    let invariant = InvariantWitness {
        invariants: vec![],
        positive_wealth_floor: Q::one(),
        proofs: vec![
            region(vec![Q::one(), Q::zero()]),
            region(vec![Q::one(), Q::one(), Q::zero()]),
            region(vec![Q::one(), Q::zero(), Q::zero()]),
            region(vec![Q::one(), Q::one(), Q::zero()]),
        ],
    };
    let wealth = some(implication_residual(
        &program.state,
        &program.wealth,
        &[],
        &[],
    ));
    let witness = PolicyGrowthWitness {
        parameters: BellmanParameters {
            rate: Q::zero(),
            bias: PolicyResidual {
                scalar: constant_expression(&Q::zero()),
                logarithms: vec![LogTerm {
                    coefficient: Q::one().neg(),
                    argument: wealth,
                }],
            },
            log_terms: 8,
        },
        bias_bounds: BiasBoundsWitness {
            initial_lower: Q::zero(),
            continuing_upper: Q::zero(),
            initial_lower_proof: ResidualCertificate::LogBounds {
                logarithms: vec![LogBoundWitness::Tangent {
                    floor: Q::one(),
                    proof: region(vec![Q::one(), Q::zero()]),
                    anchor: PosQ::one(),
                }],
                scalar: region(vec![Q::zero(), Q::one()]),
            },
            continuing_upper_proof: ResidualCertificate::LogBounds {
                logarithms: vec![LogBoundWitness::Monotone {
                    floor: Q::one(),
                    proof: region(vec![Q::one()]),
                }],
                scalar: region(vec![Q::zero()]),
            },
        },
        events: vec![EventBellmanWitness {
            moment_multipliers: vec![],
            residual: ResidualCertificate::LogBounds {
                logarithms: vec![],
                scalar: region(vec![Q::zero(); 3]),
            },
            elapsed_nonnegative: region(vec![Q::zero(), Q::zero(), Q::one()]),
        }],
    };
    (
        program,
        invariant,
        vec![ConditionalMoments { features: vec![] }],
        witness,
    )
}

#[test]
fn capital_floor_gives_zero_lower_rate_without_wealth_or_clock_ceilings() {
    let (program, invariant, moments, witness) = capital_floor();
    assert!(
        positive(check_invariant_program(&program, &invariant)),
        "original hard invariant"
    );
    assert!(
        positive(check_bias_bounds(
            &program,
            &invariant,
            &witness.parameters,
            &witness.bias_bounds
        )),
        "original initial lower and continuing upper bias"
    );
    assert!(
        positive(check_bellman_event(
            &program,
            &invariant,
            0,
            exact::policy_bellman::BellmanDirection::Lower,
            &moments[0],
            &witness.parameters,
            &witness.events[0]
        )),
        "original Bellman residual and nonnegative unbounded clock"
    );
    assert!(positive(check_policy_growth(
        &program, &invariant, &moments, &witness
    )));
    let mut unsupported = witness.clone();
    unsupported.parameters.rate = Q::one();
    assert!(!positive(check_policy_growth(
        &program,
        &invariant,
        &moments,
        &unsupported
    )));
}

#[test]
fn log_cancellation_cannot_bypass_original_solvency_or_the_clock() {
    let (program, mut invariant, moments, witness) = capital_floor();
    invariant.positive_wealth_floor = Q::zero();
    assert!(!positive(check_policy_growth(
        &program, &invariant, &moments, &witness
    )));
    let (mut program, invariant, moments, witness) = capital_floor();
    program.events[0].transition.coordinates[0].postings[0].inputs[0] = ScalarExpr::Neg {
        a: Box::new(input(1)),
    };
    assert!(!positive(check_policy_growth(
        &program, &invariant, &moments, &witness
    )));
    let (mut program, invariant, moments, witness) = capital_floor();
    program.events[0].transition.elapsed = ScalarExpr::Neg {
        a: Box::new(input(2)),
    };
    assert!(!positive(check_policy_growth(
        &program, &invariant, &moments, &witness
    )));
}

#[test]
fn source_conditions_and_every_original_event_remain_bound() {
    let (program, invariant, moments, mut witness) = capital_floor();
    witness.events.clear();
    assert!(!positive(check_policy_growth(
        &program, &invariant, &moments, &witness
    )));
    let (program, invariant, _, witness) = capital_floor();
    assert!(!positive(check_policy_growth(
        &program,
        &invariant,
        &[],
        &witness
    )));
    let (program, invariant, moments, mut witness) = capital_floor();
    witness.parameters.bias.scalar = input(2);
    assert!(!positive(check_policy_growth(
        &program, &invariant, &moments, &witness
    )));
    let (mut program, invariant, moments, witness) = capital_floor();
    program.events[0].transition.constraints.pop();
    assert!(!positive(check_policy_growth(
        &program, &invariant, &moments, &witness
    )));
}
