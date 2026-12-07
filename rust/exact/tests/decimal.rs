//! Claims about `exact::decimal::read`: a numeral is the rational its digits denote, bytes that
//! are not a numeral are not read as a number, and which exponents are read is what the source
//! is stated to write.

use exact::decimal::{read, Exponents};
use exact::num::{Mag, PosMag, Sign, Q};

/// A source that writes exponents to three hundred and eight, as one that prints doubles does.
const DOUBLES: Exponents = Exponents::UpTo { greatest: 308 };

fn ratio(sign: Sign, numer: u64, denom: u64) -> Q {
    Q::from_ratio(
        sign,
        Mag::from_u64(numer),
        PosMag::from_u64(denom).expect("a test's denominator is not zero"),
    )
}

fn value_under(text: &str, exponents: Exponents) -> Q {
    match read(text.as_bytes(), exponents) {
        Some(value) => value,
        None => panic!("{text:?} was not read as a numeral"),
    }
}

fn value_of(text: &str) -> Q {
    value_under(text, DOUBLES)
}

/// These bytes are no numeral of a source that writes these exponents.
fn no_numeral_under(text: &str, exponents: Exponents) -> bool {
    read(text.as_bytes(), exponents).is_none()
}

fn no_numeral(text: &str) -> bool {
    no_numeral_under(text, DOUBLES)
}

#[test]
fn digits_denote_their_rational() {
    assert!(value_of("0") == Q::zero());
    assert!(value_of("7") == ratio(Sign::Pos, 7, 1));
    assert!(value_of("0.1") == ratio(Sign::Pos, 1, 10));
    assert!(value_of("12.340") == ratio(Sign::Pos, 617, 50));
    assert!(value_of("-0.5300") == ratio(Sign::Neg, 53, 100));
    assert!(value_of("1e3") == ratio(Sign::Pos, 1000, 1));
    assert!(value_of("1E+3") == ratio(Sign::Pos, 1000, 1));
    assert!(value_of("1.5E-2") == ratio(Sign::Pos, 3, 200));
    assert!(value_of("25e-1") == ratio(Sign::Pos, 5, 2));
    assert!(value_of("2.50e1") == ratio(Sign::Pos, 25, 1));
    assert!(value_of("1e0") == Q::one());
}

/// A numeral is positional notation, and each of these is a way of writing a number in it. A
/// format's own rule for writing one (no leading zero, no `+`, a digit on each side of the
/// point) is that format's.
#[test]
fn the_same_number_written_other_ways_is_the_same_number() {
    assert!(value_of("+1") == Q::one());
    assert!(value_of("01") == Q::one());
    assert!(value_of("007") == ratio(Sign::Pos, 7, 1));
    assert!(value_of("-01") == ratio(Sign::Neg, 1, 1));
    assert!(value_of(".5") == ratio(Sign::Pos, 1, 2));
    assert!(value_of("-.5") == ratio(Sign::Neg, 1, 2));
    assert!(value_of("1.") == Q::one());
    assert!(value_of("1.e3") == ratio(Sign::Pos, 1000, 1));
    assert!(value_of("+.5e1") == ratio(Sign::Pos, 5, 1));
    assert!(value_of("03.787") == ratio(Sign::Pos, 3787, 1000));
    assert!(value_of("+0") == Q::zero());
    assert!(value_of("000.000") == Q::zero());
}

/// The witness that a path through a binary fraction fails: these two tokens are different
/// numbers, and a 64-bit float reads them as one.
#[test]
fn seventeen_places_are_kept() {
    let tenth = value_of("0.1");
    let near = value_of("0.10000000000000001");
    assert!(tenth != near);
    assert!(near == ratio(Sign::Pos, 10_000_000_000_000_001, 100_000_000_000_000_000));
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
    assert!(wide == Q::from_ratio(Sign::Pos, two_to_128, PosMag::one()));
}

#[test]
fn what_is_not_a_numeral_is_not_read_as_a_number() {
    for text in [
        "", "-", "+", ".", "-.", "+-1", "--1", "e3", ".e3", "1..2", "1e", "1e+", "1 ", " 1",
        "1.2.3", "0x10", "NaN", "Infinity", "1,000", "1e3x", "1_000", "١",
    ] {
        assert!(no_numeral(text), "{text:?}");
    }
}

/// A source that writes plain decimals writes no exponent: the mark of one is where its number
/// stops being a number.
#[test]
fn a_source_of_plain_decimals_writes_no_exponent() {
    assert!(value_under("0.5300", Exponents::None) == ratio(Sign::Pos, 53, 100));
    assert!(value_under("-12", Exponents::None) == ratio(Sign::Neg, 12, 1));
    assert!(no_numeral_under("1e3", Exponents::None));
    assert!(no_numeral_under("1.5E-2", Exponents::None));
    assert!(no_numeral_under("1e0", Exponents::None));
}

/// The greatest exponent read is the one the row states of its source, and nothing else bounds
/// it: the same token is a numeral of one source and no numeral of another.
#[test]
fn the_exponent_is_held_to_what_the_source_is_stated_to_write() {
    let to = |greatest: usize| Exponents::UpTo { greatest };
    assert!(value_under("1e3", to(3)) == ratio(Sign::Pos, 1000, 1));
    assert!(no_numeral_under("1e4", to(3)));
    assert!(value_under("1e-3", to(3)) == ratio(Sign::Pos, 1, 1000));
    assert!(no_numeral_under("1e-4", to(3)));
    assert!(no_numeral_under("1e309", DOUBLES));
    assert!(read(b"1e309", to(309)).is_some());
    assert!(value_under("0e0", to(0)) == Q::zero());
    assert!(no_numeral_under("1e1", to(0)));

    // Leading zeros of an exponent are digits of it and do not carry it past.
    assert!(value_under("1e0003", to(3)) == ratio(Sign::Pos, 1000, 1));

    // An exponent too long for a word is past any greatest a row can state.
    assert!(no_numeral_under(
        "1e99999999999999999999999999999999",
        to(usize::MAX)
    ));
}

/// Fraction digits have no bound: they cost what the token costs.
#[test]
fn fraction_digits_are_read_however_many() {
    let places = 5000;
    let text = format!("0.{}1", "0".repeat(places - 1));
    let value = value_under(&text, Exponents::None);
    let mut expected = Q::one();
    let tenth = ratio(Sign::Pos, 1, 10);
    for _ in 0..places {
        expected = expected.mul(&tenth);
    }
    assert!(value == expected);

    // Fraction digits and an exponent that cancel are read under a small greatest.
    let cancelling = format!("0.{}1e10", "0".repeat(9));
    assert!(value_under(&cancelling, Exponents::UpTo { greatest: 10 }) == Q::one());
}
