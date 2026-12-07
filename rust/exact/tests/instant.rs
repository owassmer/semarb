//! Claims about the two ways a source says an instant: a count from the Unix epoch, and a date
//! with or without a time of day. The expected instants come by a second route: a day count
//! that walks the calendar a year and a month at a time, either way from 1970, where the reader
//! counts days in closed form.

use exact::decimal::{read, Decimal, Exponents};
use exact::instant::{
    civil, counted, Civil, Counted, Date, Field, Offset, Precision, Time, TimeOfDay,
};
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

fn number(text: &str) -> Q {
    match read(text.as_bytes(), Exponents::None) {
        Decimal::Value { value } => value,
        Decimal::Malformed { .. } | Decimal::Beyond => panic!("{text:?} is not a number"),
    }
}

fn n(value: u64) -> Mag {
    Mag::from_u64(value)
}

fn date(year: u64, month: u64, day: u64) -> Date {
    Date {
        year: n(year),
        month: n(month),
        day: n(day),
    }
}

/// A time of day, its second as a source writes it.
fn time(hour: u64, minute: u64, second: &str) -> Time {
    Time::At {
        time: TimeOfDay {
            hour: n(hour),
            minute: n(minute),
            second: number(second),
        },
    }
}

fn ahead(hours: u64, minutes: u64) -> Offset {
    Offset::Ahead {
        hours: n(hours),
        minutes: n(minutes),
    }
}

fn behind(hours: u64, minutes: u64) -> Offset {
    Offset::Behind {
        hours: n(hours),
        minutes: n(minutes),
    }
}

fn at(date: &Date, time: &Time, offset: &Offset) -> Int {
    match civil(date, time, offset) {
        Civil::At { ns } => ns,
        Civil::OutOfRange { .. } => panic!("a field was out of range"),
        Civil::LeapSecond => panic!("it was read as a leap second"),
        Civil::TooFine => panic!("it was read as too fine"),
    }
}

fn utc(year: u64, month: u64, day: u64, hour: u64, minute: u64, second: &str) -> Int {
    at(
        &date(year, month, day),
        &time(hour, minute, second),
        &Offset::Universal,
    )
}

fn out_of_range(date: &Date, time: &Time, offset: &Offset) -> Field {
    match civil(date, time, offset) {
        Civil::OutOfRange { field } => field,
        Civil::At { .. } | Civil::LeapSecond | Civil::TooFine => {
            panic!("no field was out of range")
        }
    }
}

fn step(step_ns: u64) -> Precision {
    Precision::of(PosMag::from_u64(step_ns).expect("a test's step is not zero"))
}

#[test]
fn the_epoch_and_two_dates_everyone_knows() {
    assert!(utc(1970, 1, 1, 0, 0, "0") == Int::Zero);
    assert!(utc(2000, 1, 1, 0, 0, "0") == whole(946_684_800 * 1_000_000_000));
    assert!(utc(2038, 1, 19, 3, 14, "7") == whole(2_147_483_647 * 1_000_000_000));
}

#[test]
fn the_count_of_days_agrees_with_walking_the_calendar() {
    let dates: [(u64, u64, u64); 26] = [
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
        let walked = ns_walked(
            (i128::from(year), i128::from(month), i128::from(day)),
            (16, 32, 3),
            787_000_000,
        );
        assert!(
            utc(year, month, day, 16, 32, "03.787") == whole(walked),
            "{year}-{month}-{day}"
        );
    }
}

/// Every day of four years that hold a leap day and a century that has none, against the walk.
#[test]
fn every_day_of_some_years_agrees_with_walking() {
    for year in [1899u64, 1900, 1901, 1999, 2000, 2001, 2024, 2100] {
        for month in 1..=12u64 {
            let days = match month {
                2 if leap(i128::from(year)) => 29,
                2 => 28,
                4 | 6 | 9 | 11 => 30,
                _ => 31,
            };
            for day in 1..=days {
                let walked = ns_walked(
                    (i128::from(year), i128::from(month), i128::from(day)),
                    (0, 0, 0),
                    0,
                );
                assert!(
                    at(
                        &date(year, month, day),
                        &Time::StartOfDay,
                        &Offset::Universal
                    ) == whole(walked),
                    "{year}-{month}-{day}"
                );
            }
        }
    }
}

/// A year is a natural number of any size: four hundred years are 146,097 days wherever they
/// are, so a date that many years on is that many days on.
#[test]
fn a_year_of_any_size_is_read() {
    let cycles = Mag::from_u128(10u128.pow(30));
    let far = Date {
        year: cycles.mul(&n(400)).add(&n(2026)),
        month: n(12),
        day: n(7),
    };
    let near = utc(2026, 12, 7, 16, 32, "03.787");
    let days_on = cycles.mul(&n(146_097));
    let ns_on = days_on.mul(&n(86_400)).mul(&n(1_000_000_000));
    assert!(at(&far, &time(16, 32, "03.787"), &Offset::Universal) == near.plus(&ns_on));
}

#[test]
fn an_offset_is_applied() {
    assert!(at(&date(1970, 1, 1), &time(1, 0, "0"), &ahead(1, 0)) == Int::Zero);
    assert!(at(&date(1969, 12, 31), &time(23, 0, "0"), &behind(1, 0)) == Int::Zero);
    let universal = utc(2026, 12, 7, 16, 32, "3");
    assert!(at(&date(2026, 12, 7), &time(11, 32, "3"), &behind(5, 0)) == universal);
    assert!(at(&date(2026, 12, 7), &time(22, 2, "3"), &ahead(5, 30)) == universal);
    assert!(at(&date(2026, 12, 7), &time(16, 32, "3"), &behind(0, 0)) == universal);
    assert!(at(&date(2026, 12, 7), &time(16, 32, "3"), &ahead(0, 0)) == universal);
    // An offset's hours are any natural number.
    assert!(at(&date(2026, 12, 8), &time(16, 32, "3"), &ahead(24, 0)) == universal);
}

/// An instant before the epoch is an instant: a negative number of nanoseconds.
#[test]
fn before_the_epoch_is_negative() {
    assert!(utc(1969, 12, 31, 23, 59, "59") == whole(-1_000_000_000));
    assert!(at(&date(1970, 1, 1), &time(0, 0, "0"), &ahead(0, 1)) == whole(-60 * 1_000_000_000));
    assert!(utc(1969, 12, 31, 23, 59, "59.999999999") == whole(-1));
    assert!(utc(1947, 1, 1, 0, 0, "0") == whole(ns_walked((1947, 1, 1), (0, 0, 0), 0)));
    assert!(utc(0, 1, 1, 0, 0, "0") == whole(ns_walked((0, 1, 1), (0, 0, 0), 0)));
    assert!(
        at(&date(0, 1, 1), &time(0, 0, "0"), &ahead(23, 59))
            == whole(ns_walked((0, 1, 1), (0, 0, 0), 0) - (23 * 3600 + 59 * 60) * 1_000_000_000)
    );
}

/// There is no latest instant: one past what 64 bits of nanoseconds hold is read as it is.
#[test]
fn past_a_word_of_nanoseconds_is_an_instant() {
    assert!(utc(2554, 7, 21, 23, 34, "33.709551615") == whole(i128::from(u64::MAX)));
    assert!(utc(2554, 7, 21, 23, 34, "33.709551616") == whole(i128::from(u64::MAX) + 1));
}

/// A date with no time of day is the day's first instant.
#[test]
fn a_date_alone_is_the_start_of_its_day() {
    let start = at(&date(2026, 12, 7), &Time::StartOfDay, &Offset::Universal);
    assert!(start == utc(2026, 12, 7, 0, 0, "0"));
    assert!(
        at(&date(2026, 12, 7), &Time::StartOfDay, &behind(5, 0)) == utc(2026, 12, 7, 5, 0, "0")
    );
}

/// An hour of 24 with nothing after it is the end of the day, which is the start of the next,
/// across a month's end and a year's.
#[test]
fn the_end_of_a_day_is_the_start_of_the_next() {
    assert!(utc(2026, 12, 7, 24, 0, "0") == utc(2026, 12, 8, 0, 0, "0"));
    assert!(utc(2026, 12, 31, 24, 0, "0.000") == utc(2027, 1, 1, 0, 0, "0"));
    assert!(utc(2024, 2, 28, 24, 0, "0") == utc(2024, 2, 29, 0, 0, "0"));
    let day = date(2026, 12, 7);
    assert!(out_of_range(&day, &time(24, 0, "0.5"), &Offset::Universal) == Field::Hour);
    assert!(out_of_range(&day, &time(24, 30, "0"), &Offset::Universal) == Field::Hour);
    assert!(out_of_range(&day, &time(25, 0, "0"), &Offset::Universal) == Field::Hour);
}

#[test]
fn a_field_out_of_its_range_is_named() {
    let noon = time(12, 0, "0");
    let universal = Offset::Universal;
    assert!(out_of_range(&date(2026, 0, 7), &noon, &universal) == Field::Month);
    assert!(out_of_range(&date(2026, 13, 7), &noon, &universal) == Field::Month);
    assert!(out_of_range(&date(2026, 12, 0), &noon, &universal) == Field::Day);
    assert!(out_of_range(&date(2026, 12, 32), &noon, &universal) == Field::Day);
    assert!(out_of_range(&date(2026, 4, 31), &noon, &universal) == Field::Day);
    assert!(out_of_range(&date(2026, 2, 29), &noon, &universal) == Field::Day);
    assert!(out_of_range(&date(2100, 2, 29), &noon, &universal) == Field::Day);
    assert!(out_of_range(&date(2024, 2, 30), &noon, &universal) == Field::Day);
    let day = date(2026, 12, 7);
    assert!(out_of_range(&day, &time(12, 60, "0"), &universal) == Field::Minute);
    assert!(out_of_range(&day, &time(12, 0, "61"), &universal) == Field::Second);
    assert!(out_of_range(&day, &time(12, 0, "61.5"), &universal) == Field::Second);
    assert!(out_of_range(&day, &time(12, 0, "-1"), &universal) == Field::Second);
    assert!(out_of_range(&day, &time(12, 0, "-0.000000001"), &universal) == Field::Second);
    assert!(out_of_range(&day, &noon, &ahead(5, 60)) == Field::OffsetMinutes);
    assert!(out_of_range(&day, &noon, &behind(0, 60)) == Field::OffsetMinutes);

    // A number too wide for a word is out of range like any other that is too great.
    let wide = Mag::from_u128(1u128 << 64);
    let with = |month: Mag, day: Mag| Date {
        year: n(2026),
        month,
        day,
    };
    assert!(out_of_range(&with(wide.clone(), n(1)), &noon, &universal) == Field::Month);
    assert!(out_of_range(&with(n(12), wide.clone()), &noon, &universal) == Field::Day);
    let at_hour = Time::At {
        time: TimeOfDay {
            hour: wide,
            minute: n(0),
            second: Q::zero(),
        },
    };
    assert!(out_of_range(&day, &at_hour, &universal) == Field::Hour);
}

/// Where several fields are out of range, the first is named: month, day, hour, minute, second,
/// the offset's minutes.
#[test]
fn the_first_field_out_of_range_is_the_one_named() {
    let bad_offset = ahead(0, 60);
    assert!(out_of_range(&date(2026, 13, 40), &time(25, 60, "61"), &bad_offset) == Field::Month);
    assert!(out_of_range(&date(2026, 12, 40), &time(25, 60, "61"), &bad_offset) == Field::Day);
    assert!(out_of_range(&date(2026, 12, 7), &time(25, 60, "61"), &bad_offset) == Field::Hour);
    assert!(out_of_range(&date(2026, 12, 7), &time(23, 60, "61"), &bad_offset) == Field::Minute);
    assert!(out_of_range(&date(2026, 12, 7), &time(23, 59, "61"), &bad_offset) == Field::Second);
    assert!(
        out_of_range(&date(2026, 12, 7), &time(23, 59, "59"), &bad_offset) == Field::OffsetMinutes
    );
}

/// A second of 60 up to 61 is a leap second, refused as one once every field is in its range.
#[test]
fn a_leap_second_is_refused_as_one() {
    let day = date(2016, 12, 31);
    assert!(matches!(
        civil(&day, &time(23, 59, "60"), &Offset::Universal),
        Civil::LeapSecond
    ));
    assert!(matches!(
        civil(&day, &time(23, 59, "60.999999999"), &Offset::Universal),
        Civil::LeapSecond
    ));
    assert!(matches!(
        civil(&day, &time(23, 59, "59.999999999"), &Offset::Universal),
        Civil::At { .. }
    ));
    // A field out of its range is said first.
    assert!(out_of_range(&day, &time(23, 59, "60"), &ahead(0, 60)) == Field::OffsetMinutes);
}

#[test]
fn a_second_is_nanoseconds_and_no_finer() {
    let whole_second = ns_walked((2026, 12, 7), (16, 32, 3), 0);
    assert!(utc(2026, 12, 7, 16, 32, "3.5") == whole(whole_second + 500_000_000));
    assert!(utc(2026, 12, 7, 16, 32, "03.000000001") == whole(whole_second + 1));
    assert!(utc(2026, 12, 7, 16, 32, "03.123456789") == whole(whole_second + 123_456_789));
    assert!(utc(2026, 12, 7, 16, 32, "03.1234567890000") == whole(whole_second + 123_456_789));
    let too_fine = civil(
        &date(2026, 12, 7),
        &time(16, 32, "03.1234567891"),
        &Offset::Universal,
    );
    assert!(matches!(too_fine, Civil::TooFine));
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

/// The two ways of saying one instant agree, on either side of the epoch.
#[test]
fn a_count_and_a_date_of_one_instant_agree() {
    let milliseconds = step(1_000_000);
    let after = days_walked(2026, 12, 7) * 86_400 + 3600 + 15 * 60;
    let count = format!("{}", after * 1000 + 48);
    assert!(
        counted(&number(&count), &milliseconds)
            == Counted::At {
                ns: utc(2026, 12, 7, 1, 15, "00.048")
            }
    );

    let before = days_walked(1947, 6, 1) * 86_400 + 3600 + 15 * 60;
    let count = format!("{}", before * 1000 + 48);
    assert!(
        counted(&number(&count), &milliseconds)
            == Counted::At {
                ns: utc(1947, 6, 1, 1, 15, "00.048")
            }
    );
}
