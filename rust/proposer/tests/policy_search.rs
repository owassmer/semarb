//! Algebraic positive/negative controls for proof search. These programs state their
//! complete mathematical source relations; they assert no fabricated venue or fill law.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::PostingTerm;
use exact::logarithm::log_interval;
use exact::num::{Cmp, Q};
use exact::opt::Opt;
use exact::policy_growth::{check_policy_growth, ConditionalMoments};
use exact::policy_interval::ScalarInterval;
use exact::policy_invariant::{
    observed_state_constraints, InvariantEvent, InvariantProgram, InvariantWitness,
};
use exact::policy_log_bound::{check_residual_certificate, LogBoundWitness, ResidualCertificate};
use exact::policy_map_program::{MapEvent, MapInvariantWitness, MapProgram};
use exact::policy_operator::{
    constant_expression, subtract_expression, SymbolicPath, SymbolicPosting, SymbolicTransition,
};
use exact::policy_residual::{LogTerm, PolicyResidual};
use exact::policy_state::state_form;
use proposer::invariant::prove_invariant;
use proposer::policy_growth::{
    prove_growth, prove_map_growth, prove_residual_support, prove_residual_support_with_ratios,
    rank_map_growth_candidates, BellmanSearch, MapGrowthCandidate, SourceRatioHint,
};
use proposer::policy_map::prove_map_invariant;

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}

fn constant(value: u64) -> ScalarExpr<usize> {
    constant_expression(&Q::from_u64(value))
}

fn some<T>(value: Opt<T>) -> T {
    match value {
        Opt::Some { value } => value,
        Opt::None => panic!("well-formed mathematical source"),
    }
}

fn source(credit: ScalarExpr<usize>) -> InvariantProgram {
    let state = vec![0];
    InvariantProgram {
        dimension: 2,
        state: state.clone(),
        initial: some(observed_state_constraints(
            2,
            &state,
            &[Opt::Some { value: Q::one() }],
        )),
        bounds: vec![Opt::None; 2],
        premises: vec![],
        events: vec![InvariantEvent {
            updated: state.clone(),
            transition: SymbolicTransition {
                constraints: vec![],
                elapsed: constant(1),
                coordinates: vec![SymbolicPath {
                    opening: input(0),
                    postings: vec![SymbolicPosting {
                        occurrence_id: 1,
                        occurs: constant(1),
                        term: PostingTerm {
                            id: 1,
                            input_count: 1,
                            expression: input(0),
                        },
                        inputs: vec![credit],
                    }],
                }],
            },
            cash: vec![],
        }],
        wealth: state_form(&state, &input(0)),
    }
}

fn constant_bias() -> BellmanSearch {
    BellmanSearch {
        bias: PolicyResidual {
            scalar: constant(0),
            logarithms: vec![],
        },
        initial_bias_lower: Q::zero(),
        continuing_bias_upper: Q::zero(),
        log_terms: 8,
    }
}

fn empty_moments(events: usize) -> Vec<ConditionalMoments> {
    (0..events)
        .map(|_| ConditionalMoments { features: vec![] })
        .collect()
}

fn prove_source_invariant(program: &InvariantProgram) -> InvariantWitness {
    prove_invariant(program, vec![], Q::one()).expect("original positive wealth invariant")
}

fn map_invariant(program: &InvariantProgram) -> (MapProgram, MapInvariantWitness) {
    let maps = MapProgram {
        maps: vec![],
        events: program
            .events
            .iter()
            .map(|_| MapEvent { accesses: vec![] })
            .collect(),
    };
    let witness = prove_map_invariant(program, &maps, vec![], vec![], Q::one())
        .expect("complete original map program");
    (maps, witness)
}

#[test]
fn searches_a_positive_rate_on_unbounded_original_wealth() {
    let program = source(input(0));
    let invariant = prove_source_invariant(&program);
    let moments = empty_moments(program.events.len());
    let growth = prove_growth(&program, &invariant, &moments, &constant_bias())
        .expect("doubling on the full unbounded source relation");
    let logarithm = some(log_interval(&Q::from_u64(2), 8));
    assert!(growth.parameters.rate == logarithm.lower);
    assert!(growth.parameters.rate.is_positive());
    assert!(program
        .bounds
        .iter()
        .all(|bound| matches!(bound, Opt::None)));
    assert!(matches!(
        check_policy_growth(&program, &invariant, &moments, &growth),
        Verdict::Established { .. }
    ));

    let idle = source(constant(0));
    let idle_invariant = prove_source_invariant(&idle);
    assert!(!matches!(
        check_policy_growth(&idle, &idle_invariant, &moments, &growth),
        Verdict::Established { .. }
    ));
    let idle_growth = prove_growth(&idle, &idle_invariant, &moments, &constant_bias())
        .expect("preservation has zero rate");
    assert!(idle_growth.parameters.rate.is_zero());
}

#[test]
fn every_source_event_and_elapsed_time_limit_the_same_rate() {
    let mut program = source(input(0));
    let mut slower = program.events[0].clone();
    slower.transition.elapsed = constant(2);
    program.events.push(slower);
    let invariant = prove_source_invariant(&program);
    let moments = empty_moments(program.events.len());
    let growth = prove_growth(&program, &invariant, &moments, &constant_bias())
        .expect("both original events constrain the same rate");
    let logarithm = some(log_interval(&Q::from_u64(2), 8));
    assert!(growth.parameters.rate.add(&growth.parameters.rate) == logarithm.lower);
    assert_eq!(growth.events.len(), 2);
    assert!(prove_growth(&program, &invariant, &moments[..1], &constant_bias()).is_err());

    program.events[1].transition.elapsed = input(1);
    program.events[1].transition.constraints = vec![input(1)];
    let invariant = prove_source_invariant(&program);
    let growth = prove_growth(&program, &invariant, &moments, &constant_bias())
        .expect("an unbounded source delay cannot be assigned a finite artificial horizon");
    assert!(growth.parameters.rate.is_zero());
}

#[test]
fn uses_the_original_conditional_moment_without_turning_it_into_support() {
    let mut program = source(constant(0));
    program.dimension = 3;
    program.state.push(1);
    program.bounds = vec![
        Opt::None,
        Opt::None,
        Opt::Some {
            value: ScalarInterval {
                lower: Q::zero(),
                upper: Q::one(),
            },
        },
    ];
    program.initial = some(observed_state_constraints(
        3,
        &program.state,
        &[
            Opt::Some { value: Q::one() },
            Opt::Some { value: Q::zero() },
        ],
    ));
    program.wealth = state_form(&program.state, &input(0));
    program.events[0].updated.push(1);
    program.events[0].transition.coordinates.push(SymbolicPath {
        opening: input(1),
        postings: vec![SymbolicPosting {
            occurrence_id: 2,
            occurs: constant(1),
            term: PostingTerm {
                id: 2,
                input_count: 1,
                expression: input(0),
            },
            inputs: vec![subtract_expression(&input(2), &input(1))],
        }],
    });
    let invariant = prove_invariant(
        &program,
        vec![
            state_form(&program.state, &input(1)),
            state_form(
                &program.state,
                &subtract_expression(&constant(1), &input(1)),
            ),
        ],
        Q::one(),
    )
    .expect("the observed coordinate range is inductive, never assumed as a source box");
    let search = BellmanSearch {
        bias: PolicyResidual {
            scalar: input(1),
            logarithms: vec![],
        },
        initial_bias_lower: Q::zero(),
        continuing_bias_upper: Q::one(),
        log_terms: 8,
    };
    // E[next-current | original event information] >= 0 admits the stationary law
    // next=current. The hard support still contains next<current and is not narrowed.
    let moments = [ConditionalMoments {
        features: vec![subtract_expression(&input(2), &input(1))],
    }];
    let growth = prove_growth(&program, &invariant, &moments, &search)
        .expect("conditional drift is consumed with its own checked multiplier");
    assert!(growth.parameters.rate.is_zero());
    assert!(growth.events[0].moment_multipliers[0] == Q::one());

    let without_moments = empty_moments(1);
    let unsupported = prove_growth(&program, &invariant, &without_moments, &search)
        .expect("the unrestricted conditional law still has an honest lower bound");
    assert!(unsupported.parameters.rate == Q::one().neg());
    assert!(!matches!(
        check_policy_growth(&program, &invariant, &without_moments, &growth),
        Verdict::Established { .. }
    ));
    assert!(program.events[0].transition.constraints.is_empty());
}

#[test]
fn candidate_ranking_checks_each_original_program_and_keeps_bias_correction() {
    let idle = source(constant(0));
    let growing = source(input(0));
    let (idle_maps, idle_invariant) = map_invariant(&idle);
    let (growing_maps, growing_invariant) = map_invariant(&growing);
    let moments = empty_moments(1);
    let idle_growth = prove_map_growth(
        &idle,
        &idle_maps,
        &idle_invariant,
        &moments,
        &constant_bias(),
    )
    .expect("idle candidate");
    let growing_growth = prove_map_growth(
        &growing,
        &growing_maps,
        &growing_invariant,
        &moments,
        &constant_bias(),
    )
    .expect("positive source candidate");
    let candidates = [
        MapGrowthCandidate {
            program: &idle,
            maps: &idle_maps,
            invariant: &idle_invariant,
            moments: &moments,
            growth: &idle_growth,
        },
        MapGrowthCandidate {
            program: &growing,
            maps: &growing_maps,
            invariant: &growing_invariant,
            moments: &moments,
            growth: &growing_growth,
        },
    ];
    let ranking = rank_map_growth_candidates(&candidates).expect("independent source checks");
    assert_eq!(
        ranking
            .iter()
            .map(|entry| entry.candidate)
            .collect::<Vec<_>>(),
        [1, 0]
    );
    assert!(matches!(
        ranking[0].lower_rate.compare(&ranking[1].lower_rate),
        Cmp::Greater
    ));
    assert!(ranking.iter().all(|entry| entry.bias_correction.is_zero()));

    let wrong_source = [MapGrowthCandidate {
        program: &idle,
        maps: &idle_maps,
        invariant: &idle_invariant,
        moments: &moments,
        growth: &growing_growth,
    }];
    assert!(rank_map_growth_candidates(&wrong_source).is_err());
}

#[test]
fn normalized_return_secant_retains_the_shared_random_return_at_unbounded_wealth() {
    let state = [0];
    let bounds = [
        Opt::None,
        Opt::Some {
            value: ScalarInterval {
                lower: Q::one(),
                upper: Q::from_u64(2),
            },
        },
    ];
    let premises = [state_form(
        &state,
        &subtract_expression(&input(0), &constant(1)),
    )];
    let half = proposer::qmath::q_ratio_u64(1, 2).expect("positive exact coefficient");
    let target = PolicyResidual {
        scalar: ScalarExpr::Mul {
            a: Box::new(constant_expression(&half.neg())),
            b: Box::new(subtract_expression(&input(1), &constant(1))),
        },
        logarithms: vec![
            LogTerm {
                coefficient: Q::one(),
                argument: ScalarExpr::Mul {
                    a: Box::new(input(0)),
                    b: Box::new(input(1)),
                },
            },
            LogTerm {
                coefficient: Q::one().neg(),
                argument: input(0),
            },
        ],
    };
    let certificate = prove_residual_support(&state, &target, &premises, &bounds, 8)
        .expect("the source return remains symbolic inside a checked secant");
    let ResidualCertificate::LogRatios {
        ratios, logarithms, ..
    } = &certificate
    else {
        panic!("a constant worst-case ratio would lose the original conditional feature")
    };
    assert_eq!(ratios.len(), 1);
    assert!(ratios[0].ratio == input(1));
    assert!(matches!(logarithms[0], LogBoundWitness::Secant { .. }));
    assert!(matches!(bounds[0], Opt::None));
    assert!(matches!(
        check_residual_certificate(&state, &target, &premises, &bounds, &certificate, 8),
        Verdict::Established { .. }
    ));

    let false_ratio = [SourceRatioHint {
        numerator: 0,
        denominator: 1,
        ratio: input(0),
    }];
    assert!(prove_residual_support_with_ratios(
        &state,
        &target,
        &premises,
        &bounds,
        &false_ratio,
        8,
    )
    .is_err());
    let mut changed = target.clone();
    changed.logarithms[0].argument = input(0);
    assert!(!matches!(
        check_residual_certificate(&state, &changed, &premises, &bounds, &certificate, 8),
        Verdict::Established { .. }
    ));
}
