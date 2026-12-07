//! Claims about `exact::decimal::read`: a number is the rational its digits denote, and bytes that
//! are not a number are refused at the byte where they stop being one.

use exact::decimal::{read, Decimal, POWER_BOUND};
use exact::num::{Mag, PosMag, Sign, Q};

fn ratio(sign: Sign, numer: u64, denom: u64) -> Q {
    Q::from_ratio(
        sign,
        Mag::from_u64(numer),
        PosMag::from_u64(denom).expect("a test's denominator is positive"),
    )
}

fn value_of(text: &str) -> Q {
    match read(text.as_bytes()) {
        Decimal::Value { value } => value,
        Decimal::Malformed { at } => panic!("{text:?} was refused at {at}"),
        Decimal::Beyond => panic!("{text:?} was beyond the bound"),
    }
}

fn refused_at(text: &str) -> usize {
    match read(text.as_bytes()) {
        Decimal::Malformed { at } => at,
        Decimal::Value { .. } => panic!("{text:?} was read as a number"),
        Decimal::Beyond => panic!("{text:?} was beyond the bound, not malformed"),
    }
}

#[test]
fn digits_denote_their_rational() {
    assert!(value_of("0") == Q::zero());
    assert!(value_of("7") == ratio(Sign::NonNeg, 7, 1));
    assert!(value_of("0.1") == ratio(Sign::NonNeg, 1, 10));
    assert!(value_of("12.340") == ratio(Sign::NonNeg, 617, 50));
    assert!(value_of("-0.5300") == ratio(Sign::Neg, 53, 100));
    assert!(value_of("1e3") == ratio(Sign::NonNeg, 1000, 1));
    assert!(value_of("1E+3") == ratio(Sign::NonNeg, 1000, 1));
    assert!(value_of("1.5E-2") == ratio(Sign::NonNeg, 3, 200));
    assert!(value_of("25e-1") == ratio(Sign::NonNeg, 5, 2));
    assert!(value_of("2.50e1") == ratio(Sign::NonNeg, 25, 1));
}

/// The witness that a path through a binary fraction fails: these two tokens are different
/// numbers, and a 64-bit float reads them as one.
#[test]
fn seventeen_places_are_kept() {
    let tenth = value_of("0.1");
    let near = value_of("0.10000000000000001");
    assert!(tenth != near);
    assert!(near == ratio(Sign::NonNeg, 10_000_000_000_000_001, 100_000_000_000_000_000));
    let as_float = |text: &str| text.parse::<f64>().expect("a float parses").to_bits();
    assert_eq!(as_float("0.1"), as_float("0.10000000000000001"));
}

#[test]
fn a_zero_has_no_sign() {
    assert!(value_of("-0") == Q::zero());
    assert!(value_of("-0.000") == Q::zero());
    assert!(value_of("0e5") == Q::zero());
}

#[test]
fn an_integer_wider_than_a_word_is_exact() {
    let wide = value_of("340282366920938463463374607431768211456");
    let two_to_64 = Mag::from_u128(1u128 << 64);
    let two_to_128 = two_to_64.mul(&two_to_64);
    assert!(wide == Q::from_ratio(Sign::NonNeg, two_to_128, PosMag::one()));
}

#[test]
fn what_is_not_a_number_is_refused_where_it_fails() {
    assert_eq!(refused_at(""), 0);
    assert_eq!(refused_at("-"), 1);
    assert_eq!(refused_at("+1"), 0);
    assert_eq!(refused_at(".5"), 0);
    assert_eq!(refused_at("01"), 1);
    assert_eq!(refused_at("-01"), 2);
    assert_eq!(refused_at("1."), 2);
    assert_eq!(refused_at("1.e3"), 2);
    assert_eq!(refused_at("1e"), 2);
    assert_eq!(refused_at("1e+"), 3);
    assert_eq!(refused_at("1 "), 1);
    assert_eq!(refused_at(" 1"), 0);
    assert_eq!(refused_at("1.2.3"), 3);
    assert_eq!(refused_at("0x10"), 1);
    assert_eq!(refused_at("NaN"), 0);
    assert_eq!(refused_at("Infinity"), 0);
    assert_eq!(refused_at("1,000"), 1);
}

#[test]
fn the_power_of_ten_is_bounded_both_ways() {
    let at_bound_up = format!("1e{POWER_BOUND}");
    let past_bound_up = format!("1e{}", POWER_BOUND + 1);
    let at_bound_down = format!("1e-{POWER_BOUND}");
    let past_bound_down = format!("1e-{}", POWER_BOUND + 1);
    assert!(matches!(read(at_bound_up.as_bytes()), Decimal::Value { .. }));
    assert!(matches!(read(past_bound_up.as_bytes()), Decimal::Beyond));
    assert!(matches!(read(at_bound_down.as_bytes()), Decimal::Value { .. }));
    assert!(matches!(read(past_bound_down.as_bytes()), Decimal::Beyond));

    // The bound is on the power of ten, so fraction digits and an exponent that cancel are read.
    let cancelling = format!("0.{}1e{}", "0".repeat(9), POWER_BOUND);
    assert!(matches!(read(cancelling.as_bytes()), Decimal::Value { .. }));
    let many_places = format!("0.{}1", "0".repeat(POWER_BOUND));
    assert!(matches!(read(many_places.as_bytes()), Decimal::Beyond));

    // An exponent too long to hold is beyond the bound, and is still checked to its end.
    assert!(matches!(read(b"1e99999999999999999999999999999999"), Decimal::Beyond));
    assert_eq!(refused_at("1e99999999999999999999999999999999x"), 34);
}
