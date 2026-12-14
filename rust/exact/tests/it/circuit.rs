//! Exact settlement ports exercised with recorded public Kalshi determinations. The circuits
//! are controls on the algebra, not assertions of a cross-contract settlement rule.
use exact::amount::{Inputs, Rounding, ScalarExpr};
use exact::certificate::{RejectReason, Verdict};
use exact::circuit::{
    check, validate, Output,
    Sort::{self, Flag, Scalar},
};
use exact::decimal::{read, Exponents};
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::unit::{Denominator, Dimension, UnitSpec};

type Step = ScalarExpr<usize>;

fn q(value: &str) -> Q {
    read(value.as_bytes(), Exponents::None).expect("exact decimal")
}
fn observed(raw: &[u8]) -> Q {
    let row: serde_json::Value = serde_json::from_slice(raw).expect("recorded public receipt");
    let message = &row["payload"]["msg"];
    assert_eq!(message["event_type"], "determined");
    q(message["settlement_value"]
        .as_str()
        .expect("settlement amount"))
}
fn graded() -> Q {
    observed(include_bytes!(
        "../../../../rows/evidence/fixtures/kalshi/lifecycle_determined_scalar_fractional.json"
    ))
}
fn settled_zero() -> Q {
    observed(include_bytes!(
        "../../../../rows/evidence/fixtures/kalshi/mve_lifecycle_determined.json"
    ))
}
fn ratio() -> UnitSpec {
    UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one())
}
fn known(value: Q) -> Opt<Q> {
    Opt::Some { value }
}
fn port(name: usize) -> Box<Step> {
    Box::new(Step::Input { name })
}
fn output(slot: usize, sort: Sort) -> Output {
    Output {
        guard: Opt::None,
        slot,
        sort,
    }
}
fn checked(verdict: Verdict<Vec<Opt<Q>>>) -> Vec<Opt<Q>> {
    let Verdict::Established { checked } = verdict else {
        panic!("valid circuit refused")
    };
    checked
}

#[test]
fn inactive_is_not_zero_and_unknown_is_not_false() {
    let sorts = [Flag, Scalar, Scalar, Flag, Scalar, Scalar];
    let units = [ratio(), ratio(), ratio()];
    let steps = [
        Step::Const { value: Q::zero() },
        // guard <= false selects the observed grade, bypassing the missing value.
        Step::IfLe {
            a: port(0),
            b: port(3),
            when_le: port(1),
            otherwise: port(2),
        },
        // Missing numerator is harmless only for an actual zero divisor.
        Step::DivOr {
            a: port(2),
            b: port(1),
            otherwise: port(4),
        },
    ];
    let outputs = [
        output(0, Flag),
        Output {
            guard: Opt::Some { value: 0 },
            slot: 2,
            sort: Scalar,
        },
        output(4, Scalar),
        output(5, Scalar),
    ];
    let run = |x: &[Opt<Q>]| check(x, &units, &sorts, &steps, &outputs);
    let zero = known(settled_zero());
    let half = known(graded());
    let mut inputs = [zero.clone(), zero.clone(), Opt::None];
    assert!(checked(run(&inputs)) == vec![zero.clone(), Opt::None, zero.clone(), zero.clone()]);
    inputs[0] = Opt::None;
    assert!(matches!(
        run(&inputs),
        Verdict::Rejected {
            reason: RejectReason::ConditioningUncovered
        }
    ));
    inputs[0] = known(Q::one());
    assert!(matches!(
        run(&inputs),
        Verdict::Rejected {
            reason: RejectReason::ConditioningUncovered
        }
    ));
    inputs[0] = zero;
    inputs[1] = half.clone();
    assert!(matches!(
        run(&inputs),
        Verdict::Rejected {
            reason: RejectReason::ConditioningUncovered
        }
    ));
    inputs[2] = half.clone();
    let result = checked(run(&inputs));
    assert!(result[1] == Opt::None && result[2] == half && result[3] == known(Q::one()));
}

#[test]
fn rejects_foreign_slots_wrong_units_and_nonflat_untaken_arms() {
    let sorts = [Scalar, Scalar];
    let units = [ratio()];
    let inputs = [known(graded())];
    let outputs = [output(1, Scalar)];
    let choose = |otherwise| Step::IfLe {
        a: port(0),
        b: port(0),
        when_le: port(0),
        otherwise,
    };
    for illegal in [
        port(1),
        port(2),
        port(usize::MAX),
        Box::new(Step::Neg { a: port(0) }),
    ] {
        assert!(matches!(
            check(&inputs, &units, &sorts, &[choose(illegal)], &outputs),
            Verdict::Rejected {
                reason: RejectReason::InvalidBasis
            }
        ));
    }
    let steps = [choose(port(0))];
    assert!(checked(check(&inputs, &units, &sorts, &steps, &outputs)) == inputs);
    for wrong in [
        UnitSpec::of(Dimension::Count, Denominator::One, PosQ::one()),
        UnitSpec::of(Dimension::Probability, Denominator::One, PosQ::one()),
        UnitSpec::of(
            Dimension::Ratio,
            Denominator::Of {
                dimension: Dimension::Ratio,
            },
            PosQ::one(),
        ),
        UnitSpec::of(
            Dimension::Ratio,
            Denominator::One,
            PosQ::unit_fraction(PosMag::from_u64(100).unwrap()),
        ),
    ] {
        assert!(matches!(
            validate(&[wrong], &sorts, &steps, &outputs),
            Verdict::Rejected {
                reason: RejectReason::DimensionMismatch
            }
        ));
    }
    for wrong in [
        output(1, Flag),
        output(2, Scalar),
        Output {
            guard: Opt::Some { value: 0 },
            slot: 1,
            sort: Scalar,
        },
    ] {
        assert!(matches!(
            validate(&units, &sorts, &steps, &[wrong]),
            Verdict::Rejected {
                reason: RejectReason::InvalidProjection
            }
        ));
    }
    assert!(matches!(
        validate(&units, &sorts, &steps, &[]),
        Verdict::Rejected {
            reason: RejectReason::EmptyInput
        }
    ));
    assert!(matches!(
        check(&[], &units, &sorts, &steps, &outputs),
        Verdict::Rejected {
            reason: RejectReason::DimensionMismatch
        }
    ));
    assert!(matches!(
        validate(&units, &[], &steps, &outputs),
        Verdict::Rejected {
            reason: RejectReason::DimensionMismatch
        }
    ));
    assert!(matches!(
        check(&inputs, &units, &[Flag], &[], &[output(0, Flag)]),
        Verdict::Rejected {
            reason: RejectReason::PayoffRangeViolated
        }
    ));
    assert!(matches!(
        validate(&units, &[Scalar, Flag], &steps, &[output(1, Flag)]),
        Verdict::Rejected {
            reason: RejectReason::InvalidBasis
        }
    ));
}

struct Full(Vec<Q>);
impl Inputs<usize> for Full {
    fn value(&self, slot: &usize) -> Q {
        self.0[*slot].clone()
    }
}

#[test]
fn all_operators_match_total_scalar_algebra_and_only_boundary_fractions_are_bounded() {
    let steps = [
        Step::Input { name: 0 },
        Step::Const {
            value: Q::from_u64(3),
        },
        Step::Mul {
            a: port(2),
            b: port(3),
        },
        Step::Neg { a: port(0) },
        Step::Add {
            a: port(4),
            b: port(5),
        },
        Step::Least {
            a: port(6),
            b: port(0),
        },
        Step::Greatest {
            a: port(7),
            b: port(1),
        },
        Step::DivOr {
            a: port(8),
            b: port(3),
            otherwise: port(1),
        },
        Step::Round {
            mode: Rounding::Down,
            quantum: PosQ::unit_fraction(PosMag::from_u64(100).unwrap()),
            a: port(9),
        },
        Step::IfLe {
            a: port(8),
            b: port(1),
            when_le: port(0),
            otherwise: port(10),
        },
    ];
    let mut full = Full(vec![graded(), settled_zero()]);
    let inputs = full.0.iter().cloned().map(known).collect::<Vec<_>>();
    for step in &steps {
        full.0.push(step.eval(&full));
    }
    assert!(full.0[11] == q("0.16"));
    let sorts = [Scalar; 12];
    let run = |out: &[Output]| check(&inputs, &[ratio(), ratio()], &sorts, &steps, out);
    let ids = [11, 0, 1, 2, 6, 7, 8, 9, 10, 11];
    assert!(checked(run(&ids.map(|i| output(i, Scalar)))) == ids.map(|i| known(full.0[i].clone())));
    for invalid in [3, 4, 5] {
        assert!(matches!(
            run(&[output(11, Scalar), output(invalid, Scalar)]),
            Verdict::Rejected {
                reason: RejectReason::PayoffRangeViolated
            }
        ));
    }
}

#[test]
fn repeated_shared_subtrees_are_not_expanded() {
    // The fully expanded tree would contain 2^4096 reads of the same determination.
    let steps: Vec<_> = (0..4096)
        .map(|i| Step::Greatest {
            a: port(i),
            b: port(i),
        })
        .collect();
    let inputs = [known(graded())];
    assert!(
        checked(check(
            &inputs,
            &[ratio()],
            &vec![Scalar; steps.len() + 1],
            &steps,
            &[output(steps.len(), Scalar)]
        )) == inputs
    );
}
