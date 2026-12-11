use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::{Occurrence, PostingTerm};
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_interval::ScalarInterval;
use exact::policy_operator::{
    check_cash_region, constant_expression, path_prefixes, posting_expression,
    substitute_expression, SymbolicPath, SymbolicPosting,
};

fn input(index: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name: index }
}

fn product(left: ScalarExpr<usize>, right: ScalarExpr<usize>) -> ScalarExpr<usize> {
    ScalarExpr::Mul {
        a: Box::new(left),
        b: Box::new(right),
    }
}

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("exact control")
}

fn evaluated(expression: &ScalarExpr<usize>, inputs: Vec<Q>) -> Q {
    expression.eval(&Occurrence { id: 1, inputs })
}

#[test]
fn source_input_substitution_keeps_one_fill_coordinate_in_cash_and_position() {
    let term = product(input(0), input(1));
    let bindings = vec![input(3), input(2)];
    let Opt::Some { value } = substitute_expression(&term, &bindings) else {
        panic!("all source inputs are bound");
    };
    assert!(evaluated(&value, vec![Q::zero(), Q::zero(), q("0.57"), q("2.5")]) == q("1.425"));
    // Cash and signed position see the exact same continuous fill, not separate sampled bins.
    let Opt::Some { value: quantity } = substitute_expression(&input(0), &bindings) else {
        panic!("quantity bound");
    };
    assert!(evaluated(&quantity, vec![Q::zero(), Q::zero(), q("0.57"), q("2.5")]) == q("2.5"));
    assert!(matches!(
        substitute_expression(&input(2), &bindings),
        Opt::None
    ));
}

#[test]
fn a_settlement_occurrence_is_present_or_absent_not_fractionally_copied() {
    let posting = SymbolicPosting {
        occurrence_id: 7,
        occurs: input(0),
        term: PostingTerm {
            id: 11,
            input_count: 2,
            expression: product(input(0), input(1)),
        },
        inputs: vec![input(1), input(2)],
    };
    let Opt::Some { value } = posting_expression(&posting) else {
        panic!("bound settlement");
    };
    assert!(evaluated(&value, vec![Q::zero(), q("-2.5"), q("0.57")]).is_zero());
    assert!(evaluated(&value, vec![Q::one(), q("-2.5"), q("0.57")]) == q("-1.425"));
    // The source-domain predicate licenses an occurrence. Its numeric encoding is not a fee
    // or settlement multiplier even if an invalid nonbinary world is submitted for evaluation.
    assert!(evaluated(&value, vec![q("0.5"), q("-2.5"), q("0.57")]) == q("-1.425"));
}

#[test]
fn all_prefixes_are_checked_even_when_the_final_cash_recovers() {
    let amount = |id, value| SymbolicPosting {
        occurrence_id: id,
        occurs: constant_expression(&Q::one()),
        term: PostingTerm {
            id,
            input_count: 0,
            expression: constant_expression(&value),
        },
        inputs: vec![],
    };
    let path = SymbolicPath {
        opening: constant_expression(&q("1")),
        postings: vec![amount(1, q("-2")), amount(2, q("3"))],
    };
    let Opt::Some { value: prefixes } = path_prefixes(&path) else {
        panic!("bound native path");
    };
    assert!(evaluated(&prefixes[2], vec![]) == q("2"));
    let maintenance = vec![constant_expression(&Q::zero()); 3];
    assert!(matches!(
        check_cash_region(&path, &maintenance, &[]),
        Verdict::Rejected { .. }
    ));
    let funded = SymbolicPath {
        opening: constant_expression(&q("2")),
        postings: path.postings,
    };
    assert!(matches!(
        check_cash_region(&funded, &maintenance, &[]),
        Verdict::Established { .. }
    ));
}

#[test]
fn a_shared_fill_region_preserves_continuous_cash_debits() {
    let debit = SymbolicPosting {
        occurrence_id: 1,
        occurs: constant_expression(&Q::one()),
        term: PostingTerm {
            id: 1,
            input_count: 2,
            expression: ScalarExpr::Neg {
                a: Box::new(product(input(0), input(1))),
            },
        },
        inputs: vec![input(0), constant_expression(&q("0.57"))],
    };
    let path = SymbolicPath {
        opening: constant_expression(&q("1.425")),
        postings: vec![debit],
    };
    let bounds = vec![Opt::Some {
        value: ScalarInterval {
            lower: Q::zero(),
            upper: q("2.5"),
        },
    }];
    let maintenance = vec![constant_expression(&Q::zero()); 2];
    assert!(matches!(
        check_cash_region(&path, &maintenance, &bounds),
        Verdict::Established { .. }
    ));
    let invalid = vec![Opt::Some {
        value: ScalarInterval {
            lower: Q::zero(),
            upper: q("2.5001"),
        },
    }];
    assert!(matches!(
        check_cash_region(&path, &maintenance, &invalid),
        Verdict::Rejected { .. }
    ));
}
