//! Claims about the two forms a source writes an instant in: a count since the Unix epoch, and
//! RFC 3339. The expected instants come by a second route: a day count that walks the calendar a
//! year and a month at a time, where the reader uses a closed formula.

use exact::decimal::{read, Decimal};
use exact::instant::{counted, stamped, Counted, Precision, Stamped};
use exact::num::Q;

fn leap(year: u64) -> bool {
    (year % 4 == 0 && year % 100 != 0) || year % 400 == 0
}

/// Days from 1970-01-01 to a date, by walking.
fn days_walked(year: u64, month: u64, day: u64) -> u64 {
    let mut days = 0;
    for y in 1970..year {
        days += if leap(y) { 366 } else { 365 };
    }
    for m in 1..month {
        days += match m {
            2 if leap(year) => 29,
            2 => 28,
            4 | 6 | 9 | 11 => 30,
            _ => 31,
        };
    }
    days + day - 1
}

fn ns_walked(date: (u64, u64, u64), time: (u64, u64, u64), fraction_ns: u64) -> u64 {
    let seconds = days_walked(date.0, date.1, date.2) * 86_400 + time.0 * 3600 + time.1 * 60 + time.2;
    seconds * 1_000_000_000 + fraction_ns
}

fn at(text: &str) -> u64 {
    match stamped(text.as_bytes()) {
        Stamped::At { ns } => ns,
        Stamped::Malformed { at } => panic!("{text:?} was refused at {at}"),
        Stamped::LeapSecond => panic!("{text:?} was read as a leap second"),
        Stamped::BeforeEpoch => panic!("{text:?} was read as before the epoch"),
        Stamped::TooFine => panic!("{text:?} was read as too fine"),
        Stamped::Beyond => panic!("{text:?} was read as beyond the bound"),
    }
}

fn refused_at(text: &str) -> usize {
    match stamped(text.as_bytes()) {
        Stamped::Malformed { at } => at,
        Stamped::At { ns } => panic!("{text:?} was read as {ns}"),
        Stamped::LeapSecond | Stamped::BeforeEpoch | Stamped::TooFine | Stamped::Beyond => {
            panic!("{text:?} was refused for another reason")
        }
    }
}

fn number(text: &str) -> Q {
    match read(text.as_bytes()) {
        Decimal::Value { value } => value,
        Decimal::Malformed { .. } | Decimal::Beyond => panic!("{text:?} is not a number"),
    }
}

fn step(step_ns: u64) -> Precision {
    Precision::of(step_ns).expect("a test's step is positive")
}

#[test]
fn the_epoch_and_two_dates_everyone_knows() {
    assert_eq!(at("1970-01-01T00:00:00Z"), 0);
    assert_eq!(at("2000-01-01T00:00:00Z"), 946_684_800 * 1_000_000_000);
    assert_eq!(at("2038-01-19T03:14:07Z"), 2_147_483_647 * 1_000_000_000);
}

#[test]
fn the_formula_agrees_with_walking_the_calendar() {
    let dates = [
        (1970, 1, 1),
        (1970, 3, 1),
        (1972, 2, 29),
        (1999, 12, 31),
        (2000, 2, 29),
        (2000, 3, 1),
        (2024, 2, 29),
        (2026, 12, 7),
        (2100, 2, 28),
        (2100, 3, 1),
        (2400, 2, 29),
        (2554, 7, 21),
    ];
    for (year, month, day) in dates {
        let text = format!("{year:04}-{month:02}-{day:02}T16:32:03.787Z");
        let walked = ns_walked((year, month, day), (16, 32, 3), 787_000_000);
        assert_eq!(at(&text), walked, "{text}");
    }
}

#[test]
fn an_offset_is_applied() {
    assert_eq!(at("1970-01-01T01:00:00+01:00"), 0);
    assert_eq!(at("1969-12-31T23:00:00-01:00"), 0);
    assert_eq!(at("2026-12-07T11:32:03-05:00"), at("2026-12-07T16:32:03Z"));
    assert_eq!(at("2026-12-07T22:02:03+05:30"), at("2026-12-07T16:32:03Z"));
    assert!(matches!(stamped(b"1970-01-01T00:00:00+00:01"), Stamped::BeforeEpoch));
    assert!(matches!(stamped(b"1969-12-31T23:59:59Z"), Stamped::BeforeEpoch));
    assert!(matches!(stamped(b"0000-01-01T00:00:00Z"), Stamped::BeforeEpoch));
}

#[test]
fn a_fraction_is_nanoseconds_and_no_finer() {
    let whole = at("2026-12-07T16:32:03Z");
    assert_eq!(at("2026-12-07T16:32:03.5Z"), whole + 500_000_000);
    assert_eq!(at("2026-12-07T16:32:03.000000001Z"), whole + 1);
    assert_eq!(at("2026-12-07T16:32:03.123456789Z"), whole + 123_456_789);
    assert_eq!(at("2026-12-07T16:32:03.1234567890000Z"), whole + 123_456_789);
    assert!(matches!(stamped(b"2026-12-07T16:32:03.1234567891Z"), Stamped::TooFine));
}

#[test]
fn a_leap_second_is_refused_as_one() {
    assert!(matches!(stamped(b"2016-12-31T23:59:60Z"), Stamped::LeapSecond));
    assert_eq!(refused_at("2016-12-31T23:59:61Z"), 17);
}

#[test]
fn what_is_not_a_timestamp_is_refused_where_it_fails() {
    assert_eq!(refused_at(""), 0);
    assert_eq!(refused_at("2026-12-07"), 10);
    assert_eq!(refused_at("2026-12-07 16:32:03Z"), 10);
    assert_eq!(refused_at("2026-12-07T16:32:03"), 19);
    assert_eq!(refused_at("2026-12-07T16:32:03.Z"), 20);
    assert_eq!(refused_at("2026-12-07T16:32:03Zx"), 20);
    assert_eq!(refused_at("2026-12-07T16:32:03+05"), 22);
    assert_eq!(refused_at("2026-12-07T16:32:03+0530"), 22);
    assert_eq!(refused_at("2026-12-07T16:32:03+24:00"), 20);
    assert_eq!(refused_at("2026-12-07T16:32:03+05:60"), 23);
    assert_eq!(refused_at("2026-13-07T16:32:03Z"), 5);
    assert_eq!(refused_at("2026-00-07T16:32:03Z"), 5);
    assert_eq!(refused_at("2026-02-29T00:00:00Z"), 8);
    assert_eq!(refused_at("2100-02-29T00:00:00Z"), 8);
    assert_eq!(refused_at("2026-04-31T00:00:00Z"), 8);
    assert_eq!(refused_at("2026-12-00T00:00:00Z"), 8);
    assert_eq!(refused_at("2026-12-07T24:00:00Z"), 11);
    assert_eq!(refused_at("2026-12-07T16:60:00Z"), 14);
    assert_eq!(refused_at("26-12-07T16:32:03Z"), 2);
    assert_eq!(refused_at("2026/12/07T16:32:03Z"), 4);
}

#[test]
fn lower_case_marks_are_the_same_marks() {
    assert_eq!(at("2026-12-07t16:32:03z"), at("2026-12-07T16:32:03Z"));
}

#[test]
fn past_64_bits_of_nanoseconds_is_beyond() {
    assert_eq!(at("2554-07-21T23:34:33.709551615Z"), u64::MAX);
    assert!(matches!(stamped(b"2554-07-21T23:34:33.709551616Z"), Stamped::Beyond));
    assert!(matches!(stamped(b"9999-12-31T23:59:59Z"), Stamped::Beyond));
}

#[test]
fn a_count_is_a_whole_number_of_nanoseconds() {
    let seconds = step(1_000_000_000);
    let milliseconds = step(1_000_000);
    assert!(counted(&number("0"), seconds) == Counted::At { ns: 0 });
    assert!(counted(&number("1796601300"), seconds) == Counted::At { ns: 1_796_601_300_000_000_000 });
    assert!(counted(&number("1796601300048"), milliseconds) == Counted::At { ns: 1_796_601_300_048_000_000 });
    assert!(counted(&number("1.5"), seconds) == Counted::At { ns: 1_500_000_000 });
    assert!(counted(&number("1.000000001"), seconds) == Counted::At { ns: 1_000_000_001 });
    assert!(counted(&number("1.0000000001"), seconds) == Counted::NotWhole);
    assert!(counted(&number("0.5"), step(1)) == Counted::NotWhole);
    assert!(counted(&number("-1"), seconds) == Counted::Negative);
    assert!(counted(&number("-0"), seconds) == Counted::At { ns: 0 });
    assert!(counted(&number("18446744073709551615"), step(1)) == Counted::At { ns: u64::MAX });
    assert!(counted(&number("18446744073709551616"), step(1)) == Counted::Beyond);
    assert!(counted(&number("18446744074"), seconds) == Counted::Beyond);
}

/// The two forms agree on one instant.
#[test]
fn a_count_and_a_timestamp_of_one_instant_agree() {
    let from_text = at("2026-12-07T01:15:00.048Z");
    let seconds = days_walked(2026, 12, 7) * 86_400 + 3600 + 15 * 60;
    let count = format!("{}", seconds * 1000 + 48);
    assert!(counted(&number(&count), step(1_000_000)) == Counted::At { ns: from_text });
}
