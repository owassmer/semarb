//! Control feasibility is established before the proposed controls restrict an event.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::Occurrence;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_invariant::{
    ImplicationProof, InvariantEvent, InvariantProgram, InvariantWitness, StateConstraint,
};
use exact::policy_map_program::{
    check_map_control_admissibility, map_control_claims, MapEvent, MapInvariantWitness, MapProgram,
};
use exact::policy_operator::{constant_expression, subtract_expression, SymbolicTransition};

fn constant(value: u64) -> ScalarExpr<usize> {
    constant_expression(&Q::from_u64(value))
}

fn source(guards: Vec<ScalarExpr<usize>>) -> (InvariantProgram, MapProgram, MapInvariantWitness) {
    let mut constraints = vec![constant(11)];
    constraints.extend(guards);
    let program = InvariantProgram {
        dimension: 1,
        state: vec![0],
        initial: vec![],
        bounds: vec![Opt::None],
        premises: vec![],
        wealth: StateConstraint {
            coefficients: vec![Q::one()],
            remainder: constant(0),
        },
        events: vec![InvariantEvent {
            updated: vec![],
            transition: SymbolicTransition {
                constraints,
                elapsed: constant(1),
                coordinates: vec![],
            },
            cash: vec![],
        }],
    };
    let maps = MapProgram {
        maps: vec![],
        events: vec![MapEvent { accesses: vec![] }],
    };
    let invariant = MapInvariantWitness {
        global: InvariantWitness {
            invariants: vec![],
            positive_wealth_floor: Q::one(),
            proofs: vec![],
        },
        predicates: vec![],
    };
    (program, maps, invariant)
}

fn region() -> ImplicationProof {
    ImplicationProof::Region {
        multipliers: vec![Q::zero(); 2],
    }
}

#[test]
fn valid_controls_are_proved_without_their_own_conditions() {
    let (program, maps, invariant) = source(vec![constant(2), constant(3)]);
    let Opt::Some { value: group } = map_control_claims(&program, &maps, &invariant, 0, &[1, 2])
    else {
        panic!("source control conditions are valid");
    };
    assert_eq!(group.claims.premises.len(), 2);
    assert_eq!(group.claims.targets.len(), 2);
    assert!(matches!(
        check_map_control_admissibility(
            &program,
            &maps,
            &invariant,
            0,
            &[1, 2],
            &[region(), region()]
        ),
        Verdict::Established { .. }
    ));
    assert!(!matches!(
        check_map_control_admissibility(
            &program,
            &maps,
            &invariant,
            0,
            &[1, 2],
            &[region(), region(), region()]
        ),
        Verdict::Established { .. }
    ));
}

#[test]
fn mutually_restricting_controls_cannot_make_admission_vacuous() {
    let cash = ScalarExpr::Input { name: 0 };
    let (program, maps, invariant) = source(vec![
        subtract_expression(&cash, &constant(10)),
        subtract_expression(&constant(10), &cash),
    ]);
    let Opt::Some { value: group } = map_control_claims(&program, &maps, &invariant, 0, &[1, 2])
    else {
        panic!("source control conditions are valid");
    };
    let before = Occurrence {
        id: 0,
        inputs: vec![Q::one()],
    };
    let value = |constraint: &StateConstraint| {
        constraint.coefficients[0].add(&constraint.remainder.eval(&before))
    };
    assert!(group
        .claims
        .premises
        .iter()
        .all(|premise| !value(premise).is_negative()));
    assert!(value(&group.claims.targets[0]).is_negative());
    assert_eq!(
        group.claims.premises.len(),
        2,
        "both proposed conditions must be removed together"
    );
    let borrow_wealth_floor = ImplicationProof::Region {
        multipliers: vec![Q::one(), Q::zero()],
    };
    assert!(!matches!(
        check_map_control_admissibility(
            &program,
            &maps,
            &invariant,
            0,
            &[1, 2],
            &[borrow_wealth_floor, region()]
        ),
        Verdict::Established { .. }
    ));
}

#[test]
fn original_condition_identities_and_exact_proof_consumption_are_required() {
    let (program, maps, invariant) = source(vec![constant(2), constant(3)]);
    for conditions in [&[][..], &[1, 1], &[1, 3]] {
        assert!(matches!(
            map_control_claims(&program, &maps, &invariant, 0, conditions),
            Opt::None
        ));
    }
    assert!(matches!(
        map_control_claims(&program, &maps, &invariant, 1, &[1]),
        Opt::None
    ));
    assert!(!matches!(
        check_map_control_admissibility(&program, &maps, &invariant, 0, &[1, 2], &[region()]),
        Verdict::Established { .. }
    ));
}
