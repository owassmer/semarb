//! `exact::num` and `exact::amount::Rounding` against Python's integers and `Fraction`.
//!
//! The cases are `vectors/arithmetic.txt`, written by `vectors/arithmetic.py`, whose head states
//! the form. A number in a case is turned into limbs here by reading its hexadecimal digits, so
//! what is expected reaches the comparison without passing through the arithmetic under test.

use exact::amount::Rounding;
use exact::num::{Cmp, Int, Mag, Part, PosMag, PosQ, Sign, Q};

const CASES: &str = include_str!("../vectors/arithmetic.txt");

/// A natural number from its hexadecimal digits: sixteen digits to a limb, from the right.
fn natural(hex: &str) -> Mag {
    let digits = hex.as_bytes();
    let mut limbs = Vec::new();
    let mut end = digits.len();
    while end > 0 {
        let start = if end >= 16 { end - 16 } else { 0 };
        let limb = std::str::from_utf8(&digits[start..end]).expect("hex is ASCII");
        limbs.push(u64::from_str_radix(limb, 16).expect("a limb of hexadecimal digits"));
        end = start;
    }
    Mag::from_limbs(limbs)
}

fn positive(hex: &str) -> PosMag {
    PosMag::from_mag(natural(hex)).expect("the case states a number that is not zero")
}

/// An integer's sign and size as written: a `-` or nothing, then hexadecimal digits. `None` for
/// no sign, on zero. The sign is the first token of the grammar, compared whole.
fn signed(text: &str) -> (Option<Sign>, Mag) {
    let (sign, digits) = match text.split_at_checked(1) {
        Some(("-", rest)) => (Sign::Neg, rest),
        Some(_) | None => (Sign::Pos, text),
    };
    let size = natural(digits);
    if size.is_zero() {
        (None, size)
    } else {
        (Some(sign), size)
    }
}

/// An integer's sign and size as the crate holds it.
fn int_parts(value: &Int) -> (Option<Sign>, Mag) {
    match value {
        Int::Zero => (None, Mag::zero()),
        Int::Of { sign, mag } => (Some(*sign), mag.as_mag().clone()),
    }
}

/// A rational's sign, numerator and denominator as written, in lowest terms.
fn rational_parts(text: &str) -> (Option<Sign>, Mag, Mag) {
    let (numer, denom) = text.split_once('/').expect("a rational has a `/`");
    let (sign, numer) = signed(numer);
    (sign, numer, natural(denom))
}

/// A rational's sign, numerator and denominator as the crate holds it.
fn q_parts(value: &Q) -> (Option<Sign>, Mag, Mag) {
    match value {
        Q::Zero => (None, Mag::zero(), Mag::one()),
        Q::Of { sign, size } => (
            Some(*sign),
            size.numer().as_mag().clone(),
            size.denom().as_mag().clone(),
        ),
    }
}

/// The rational a case states, made through the crate's own constructor.
fn rational(text: &str) -> Q {
    let (numer, denom) = text.split_once('/').expect("a rational has a `/`");
    let (sign, numer) = signed(numer);
    match sign {
        None => Q::zero(),
        Some(sign) => Q::from_ratio(sign, numer, positive(denom)),
    }
}

fn quantum(text: &str) -> PosQ {
    match rational(text) {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => size,
        Q::Zero
        | Q::Of {
            sign: Sign::Neg, ..
        } => panic!("a quantum is positive: {text}"),
    }
}

fn mode(name: &str) -> Rounding {
    match name {
        "down" => Rounding::Down,
        "up" => Rounding::Up,
        "halfup" => Rounding::HalfUp,
        "halfeven" => Rounding::HalfEven,
        other => panic!("no such mode: {other}"),
    }
}

/// Whether the crate's answer to one case is the case's.
fn holds(line: &str) -> bool {
    let (asked, expected) = line.split_once(" = ").expect("a case has ` = `");
    let asked: Vec<&str> = asked.split(' ').collect();
    let expected: Vec<&str> = expected.split(' ').collect();
    match (asked.as_slice(), expected.as_slice()) {
        (["diff", a, b], [i]) => int_parts(&natural(a).difference(&natural(b))) == signed(i),
        (["add", a, b], [c]) => natural(a).add(&natural(b)) == natural(c),
        (["mul", a, b], [c]) => natural(a).mul(&natural(b)) == natural(c),
        (["divrem", a, b], [q, r]) => {
            let parts = natural(a).div_rem(&positive(b));
            parts.quot == natural(q) && parts.rem == natural(r)
        }
        (["ratio", sign, n, d], [x]) => {
            let sign = if *sign == "-" { Sign::Neg } else { Sign::Pos };
            q_parts(&Q::from_ratio(sign, natural(n), positive(d))) == rational_parts(x)
        }
        (["qadd", x, y], [z]) => q_parts(&rational(x).add(&rational(y))) == rational_parts(z),
        (["qsub", x, y], [z]) => q_parts(&rational(x).sub(&rational(y))) == rational_parts(z),
        (["qmul", x, y], [z]) => q_parts(&rational(x).mul(&rational(y))) == rational_parts(z),
        (["qover", x, y], [z]) => match rational(y) {
            Q::Zero => panic!("the case divides by zero: {line}"),
            Q::Of { sign, size } => q_parts(&rational(x).over(sign, &size)) == rational_parts(z),
        },
        (["qcmp", x, y], [c]) => {
            let found = match rational(x).compare(&rational(y)) {
                Cmp::Less => "<",
                Cmp::Equal => "=",
                Cmp::Greater => ">",
            };
            found == *c
        }
        (["floor", x], [i, p]) => {
            let floored = rational(x).floored();
            let part = match floored.part {
                Part::Whole => "W",
                Part::UnderHalf => "U",
                Part::Half => "H",
                Part::OverHalf => "O",
            };
            int_parts(&floored.floor) == signed(i) && part == *p
        }
        (["round", m, g, x], [z]) => {
            q_parts(&mode(m).apply(&quantum(g), &rational(x))) == rational_parts(z)
        }
        _ => panic!("not a case: {line}"),
    }
}

#[test]
fn every_case_agrees_with_python() {
    let mut count = 0;
    let mut failed = Vec::new();
    for line in CASES.lines() {
        count += 1;
        if !holds(line) {
            failed.push(line);
        }
    }
    assert!(count > 900, "the cases were read: {count}");
    assert!(
        failed.is_empty(),
        "{} of {count} cases differ, the first: {}",
        failed.len(),
        failed[0]
    );
}

/// A case that is false is found false: the comparison is not one that passes whatever it is given.
#[test]
fn a_false_case_is_found_false() {
    assert!(holds("diff 5 3 = 2"));
    assert!(!holds("diff 5 3 = -2"));
    assert!(!holds("diff 5 3 = 3"));
    assert!(holds("ratio + 6 4 = 3/2"));
    assert!(!holds("ratio + 6 4 = 6/4"));
    assert!(!holds("ratio - 6 4 = 3/2"));
    assert!(holds("floor -3/2 = -2 H"));
    assert!(!holds("floor -3/2 = -1 H"));
    assert!(!holds("floor -3/2 = -2 U"));
    assert!(holds("round halfeven 1/1 5/2 = 2/1"));
    assert!(!holds("round halfeven 1/1 5/2 = 3/1"));
    assert!(holds("qcmp -1/2 1/3 = <"));
    assert!(!holds("qcmp -1/2 1/3 = >"));
}

/// Each number has one value: zero has no sign, and a fraction is held in lowest terms however
/// it was given.
#[test]
fn a_number_has_one_value() {
    let two = PosMag::from_u64(2).expect("two is not zero");
    let four = PosMag::from_u64(4).expect("four is not zero");
    assert!(Q::from_ratio(Sign::Neg, Mag::zero(), two.clone()) == Q::Zero);
    assert!(Q::from_ratio(Sign::Pos, Mag::zero(), four.clone()) == Q::Zero);
    assert!(Q::from_u64(0) == Q::Zero);
    assert!(
        Q::from_ratio(Sign::Pos, Mag::from_u64(2), four)
            == Q::from_ratio(Sign::Pos, Mag::one(), two)
    );
    assert!(Int::of(Sign::Neg, Mag::zero()) == Int::Zero);
    assert!(Mag::from_limbs(vec![7, 0, 0]) == Mag::from_u64(7));
    assert!(Mag::from_limbs(vec![]) == Mag::zero());
    assert!(Mag::from_limbs(vec![0, 1, 0]) == Mag::from_u128(1u128 << 64));
}

/// What the type of a divisor rules out is not a number: there is no zero among them.
#[test]
fn a_divisor_is_not_zero() {
    assert!(PosMag::from_u64(0).is_none());
    assert!(PosMag::from_mag(Mag::zero()).is_none());
    assert!(PosMag::from_mag(Mag::from_limbs(vec![0, 0])).is_none());
    assert!(PosMag::from_u64(1).is_some());
}

/// A natural difference is one or it is not, and which is read from the difference itself.
#[test]
fn minus_is_the_difference_where_it_is_natural() {
    let wide = Mag::from_u128(1u128 << 64);
    let one = Mag::one();
    assert!(wide.minus(&one) == Some(Mag::from_u64(u64::MAX)));
    assert!(wide.minus(&wide) == Some(Mag::zero()));
    assert!(one.minus(&wide).is_none());
    assert!(Mag::zero().minus(&one).is_none());
}
