//! Claims about the two forms a source writes an instant in: a count since the Unix epoch, and
//! RFC 3339. The expected instants come by a second route: a day count that walks the calendar a
//! year and a month at a time, either way from 1970, where the reader uses a closed formula.

use exact::decimal::{read, Decimal, Exponents};
use exact::instant::{counted, stamped, Counted, Precision, Stamped};
use exact::num::{Int, Mag, PosMag, Sign, Q};

fn leap(year: i128) -> bool {
    (year % 4 == 0 && year % 100 != 0) || year % 400 == 0
}

fn days_in_year(year: i128) -> i128 {
    if leap(year) {
        366
    } else {
        365
    }
}

/// Days from 1970-01-01 to a date, by walking: forward a year at a time from 1970, or back.
fn days_walked(year: i128, month: i128, day: i128) -> i128 {
    let mut days = 0;
    if year >= 1970 {
        for y in 1970..year {
            days += days_in_year(y);
        }
    } else {
        for y in year..1970 {
            days -= days_in_year(y);
        }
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

fn ns_walked(date: (i128, i128, i128), time: (i128, i128, i128), fraction_ns: i128) -> i128 {
    let seconds =
        days_walked(date.0, date.1, date.2) * 86_400 + time.0 * 3600 + time.1 * 60 + time.2;
    seconds * 1_000_000_000 + fraction_ns
}

/// An integer of nanoseconds as the crate holds one.
fn whole(ns: i128) -> Int {
    let sign = if ns < 0 { Sign::Neg } else { Sign::Pos };
    Int::of(sign, Mag::from_u128(ns.unsigned_abs()))
}

fn at(text: &str) -> Int {
    match stamped(text.as_bytes()) {
        Stamped::At { ns } => ns,
        Stamped::Malformed { at } => panic!("{text:?} was refused at {at}"),
        Stamped::LeapSecond => panic!("{text:?} was read as a leap second"),
        Stamped::TooFine => panic!("{text:?} was read as too fine"),
    }
}

fn refused_at(text: &str) -> usize {
    match stamped(text.as_bytes()) {
        Stamped::Malformed { at } => at,
        Stamped::At { .. } => panic!("{text:?} was read as an instant"),
        Stamped::LeapSecond | Stamped::TooFine => panic!("{text:?} was refused for another reason"),
    }
}

fn number(text: &str) -> Q {
    match read(text.as_bytes(), Exponents::None) {
        Decimal::Value { value } => value,
        Decimal::Malformed { .. } | Decimal::Beyond => panic!("{text:?} is not a number"),
    }
}

fn step(step_ns: u64) -> Precision {
    Precision::of(PosMag::from_u64(step_ns).expect("a test's step is not zero"))
}

#[test]
fn the_epoch_and_two_dates_everyone_knows() {
    assert!(at("1970-01-01T00:00:00Z") == Int::Zero);
    assert!(at("2000-01-01T00:00:00Z") == whole(946_684_800 * 1_000_000_000));
    assert!(at("2038-01-19T03:14:07Z") == whole(2_147_483_647 * 1_000_000_000));
}

#[test]
fn the_formula_agrees_with_walking_the_calendar() {
    let dates = [
        (0, 1, 1),
        (0, 2, 29),
        (0, 3, 1),
        (1, 1, 1),
        (100, 2, 28),
        (100, 3, 1),
        (400, 2, 29),
        (1582, 10, 15),
        (1600, 2, 29),
        (1900, 2, 28),
        (1900, 3, 1),
        (1913, 1, 1),
        (1969, 12, 31),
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
        (2554, 7, 22),
        (9999, 12, 31),
    ];
    for (year, month, day) in dates {
        let text = format!("{year:04}-{month:02}-{day:02}T16:32:03.787Z");
        let walked = ns_walked((year, month, day), (16, 32, 3), 787_000_000);
        assert!(at(&text) == whole(walked), "{text}");
    }
}

#[test]
fn an_offset_is_applied() {
    assert!(at("1970-01-01T01:00:00+01:00") == Int::Zero);
    assert!(at("1969-12-31T23:00:00-01:00") == Int::Zero);
    assert!(at("2026-12-07T11:32:03-05:00") == at("2026-12-07T16:32:03Z"));
    assert!(at("2026-12-07T22:02:03+05:30") == at("2026-12-07T16:32:03Z"));
    assert!(at("2026-12-07T16:32:03-00:00") == at("2026-12-07T16:32:03Z"));
}

/// An instant before the epoch is an instant: a negative number of nanoseconds.
#[test]
fn before_the_epoch_is_negative() {
    assert!(at("1969-12-31T23:59:59Z") == whole(-1_000_000_000));
    assert!(at("1970-01-01T00:00:00+00:01") == whole(-60 * 1_000_000_000));
    assert!(at("1969-12-31T23:59:59.999999999Z") == whole(-1));
    assert!(at("1947-01-01T00:00:00Z") == whole(ns_walked((1947, 1, 1), (0, 0, 0), 0)));
    assert!(at("0000-01-01T00:00:00Z") == whole(ns_walked((0, 1, 1), (0, 0, 0), 0)));
    // The first instant of year 0, read an offset further back still.
    assert!(
        at("0000-01-01T00:00:00+23:59")
            == whole(ns_walked((0, 1, 1), (0, 0, 0), 0) - (23 * 3600 + 59 * 60) * 1_000_000_000)
    );
}

/// There is no latest instant: one past what 64 bits of nanoseconds hold is read as it is.
#[test]
fn past_a_word_of_nanoseconds_is_an_instant() {
    assert!(at("2554-07-21T23:34:33.709551615Z") == whole(i128::from(u64::MAX)));
    assert!(at("2554-07-21T23:34:33.709551616Z") == whole(i128::from(u64::MAX) + 1));
    assert!(
        at("9999-12-31T23:59:59.999999999Z")
            == whole(ns_walked((9999, 12, 31), (23, 59, 59), 999_999_999))
    );
}

#[test]
fn a_fraction_is_nanoseconds_and_no_finer() {
    let whole_second = ns_walked((2026, 12, 7), (16, 32, 3), 0);
    assert!(at("2026-12-07T16:32:03.5Z") == whole(whole_second + 500_000_000));
    assert!(at("2026-12-07T16:32:03.000000001Z") == whole(whole_second + 1));
    assert!(at("2026-12-07T16:32:03.123456789Z") == whole(whole_second + 123_456_789));
    assert!(at("2026-12-07T16:32:03.1234567890000Z") == whole(whole_second + 123_456_789));
    assert!(matches!(
        stamped(b"2026-12-07T16:32:03.1234567891Z"),
        Stamped::TooFine
    ));
}

#[test]
fn a_leap_second_is_refused_as_one() {
    assert!(matches!(
        stamped(b"2016-12-31T23:59:60Z"),
        Stamped::LeapSecond
    ));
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
    assert!(at("2026-12-07t16:32:03z") == at("2026-12-07T16:32:03Z"));
}

#[test]
fn a_count_is_a_whole_number_of_nanoseconds() {
    let seconds = step(1_000_000_000);
    let milliseconds = step(1_000_000);
    let at_ns = |ns: i128| Counted::At { ns: whole(ns) };
    assert!(counted(&number("0"), &seconds) == at_ns(0));
    assert!(counted(&number("1796601300"), &seconds) == at_ns(1_796_601_300_000_000_000));
    assert!(counted(&number("1796601300048"), &milliseconds) == at_ns(1_796_601_300_048_000_000));
    assert!(counted(&number("1.5"), &seconds) == at_ns(1_500_000_000));
    assert!(counted(&number("1.000000001"), &seconds) == at_ns(1_000_000_001));
    assert!(counted(&number("1.0000000001"), &seconds) == Counted::NotWhole);
    assert!(counted(&number("0.5"), &step(1)) == Counted::NotWhole);
    assert!(counted(&number("-0"), &seconds) == at_ns(0));
    // A count before the epoch, and one past a word of nanoseconds, are counts.
    assert!(counted(&number("-1"), &seconds) == at_ns(-1_000_000_000));
    assert!(counted(&number("-0.5"), &seconds) == at_ns(-500_000_000));
    assert!(counted(&number("18446744073709551616"), &step(1)) == at_ns(i128::from(u64::MAX) + 1));
    assert!(counted(&number("18446744074"), &seconds) == at_ns(18_446_744_074_000_000_000));
}

/// The two forms agree on one instant, on either side of the epoch.
#[test]
fn a_count_and_a_timestamp_of_one_instant_agree() {
    let milliseconds = step(1_000_000);
    let after = days_walked(2026, 12, 7) * 86_400 + 3600 + 15 * 60;
    let count = format!("{}", after * 1000 + 48);
    assert!(
        counted(&number(&count), &milliseconds)
            == Counted::At {
                ns: at("2026-12-07T01:15:00.048Z")
            }
    );

    let before = days_walked(1947, 6, 1) * 86_400 + 3600 + 15 * 60;
    let count = format!("{}", before * 1000 + 48);
    assert!(
        counted(&number(&count), &milliseconds)
            == Counted::At {
                ns: at("1947-06-01T01:15:00.048Z")
            }
    );
}
