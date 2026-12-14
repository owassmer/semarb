//! Calendar arithmetic, and the clock zones a text names by abbreviation, so that a date or a time
//! of day as a text writes it can be compared with an instant an issuer declares.
//!
//! Days are counted from 1970-01-01 on the proleptic Gregorian calendar (H. Hinnant's
//! `days_from_civil` and `civil_from_days`). A zone is what its abbreviation names: a fixed offset
//! from UTC (`EST` is five hours behind), or a United States zone that keeps daylight saving time
//! (`ET`), one hour ahead of its standard offset from the second Sunday of March at 02:00 local
//! standard time to the first Sunday of November at 02:00 local daylight time, the rule in force
//! since 2007.

// classified(wire_fact): a second is 10^9 nanoseconds (SI)
pub const SECOND_NS: i128 = 1_000_000_000;
// classified(wire_fact): an hour of UTC civil time is 3,600 seconds; POSIX time counts no leap second (POSIX.1-2017 4.16)
pub const HOUR_NS: i128 = 3_600 * SECOND_NS;
// classified(wire_fact): a day of POSIX time is 24 hours (POSIX.1-2017 4.16)
pub const DAY_NS: i128 = 24 * HOUR_NS;

/// A clock zone, by the abbreviation a text writes.
#[derive(Debug, PartialEq, Eq)]
pub struct Zone {
    pub name: &'static str,
    /// Hours from UTC in standard time.
    pub standard_hours: i64,
    /// One hour more from the second Sunday of March to the first Sunday of November.
    pub us_daylight: bool,
}

// classified(venue_cited): US standard time zones and their offsets (15 U.S.C. 261) and daylight time (15 U.S.C. 260a), as venue rules write them
static ZONES: [Zone; 14] = [
    Zone { name: "UTC", standard_hours: 0, us_daylight: false },
    Zone { name: "GMT", standard_hours: 0, us_daylight: false },
    Zone { name: "ET", standard_hours: -5, us_daylight: true },
    Zone { name: "EST", standard_hours: -5, us_daylight: false },
    Zone { name: "EDT", standard_hours: -4, us_daylight: false },
    Zone { name: "CT", standard_hours: -6, us_daylight: true },
    Zone { name: "CST", standard_hours: -6, us_daylight: false },
    Zone { name: "CDT", standard_hours: -5, us_daylight: false },
    Zone { name: "MT", standard_hours: -7, us_daylight: true },
    Zone { name: "MST", standard_hours: -7, us_daylight: false },
    Zone { name: "MDT", standard_hours: -6, us_daylight: false },
    Zone { name: "PT", standard_hours: -8, us_daylight: true },
    Zone { name: "PST", standard_hours: -8, us_daylight: false },
    Zone { name: "PDT", standard_hours: -7, us_daylight: false },
];

/// Coordinated Universal Time.
pub fn utc() -> &'static Zone {
    &ZONES[0]
}

/// The zone an abbreviation names, compared whole.
pub fn zone(word: &str) -> Option<&'static Zone> {
    ZONES.iter().find(|z| z.name == word)
}

/// Days from 1970-01-01 to a date.
pub fn days_from_civil(year: i128, month: i128, day: i128) -> i128 {
    // classified(wire_fact): the proleptic Gregorian computus counts January and February with the year before (days_from_civil)
    let y = if month <= 2 { year - 1 } else { year };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let mp = (month + 9) % 12;
    let doy = (153 * mp + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// The date a count of days from 1970-01-01 is: year, month, day.
pub fn civil_from_days(days: i128) -> (i128, i128, i128) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    // classified(wire_fact): the proleptic Gregorian computus, the inverse of days_from_civil: March is month 0 of its year
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    // classified(wire_fact): January and February belong to the computus year after (civil_from_days)
    let year = yoe + era * 400 + i128::from(month <= 2);
    (year, month, day)
}

/// The day of the week, 0 for Sunday; 1970-01-01 was a Thursday.
fn weekday(days: i128) -> i128 {
    (days + 4).rem_euclid(7)
}

/// The day of the `nth` Sunday of a month.
fn nth_sunday(year: i128, month: i128, nth: i128) -> i128 {
    let first = days_from_civil(year, month, 1);
    first + (7 - weekday(first)).rem_euclid(7) + 7 * (nth - 1)
}

/// The zone's offset from UTC at an instant, in nanoseconds.
pub fn offset_ns(zone: &Zone, utc_ns: i128) -> i128 {
    let standard = i128::from(zone.standard_hours) * HOUR_NS;
    if !zone.us_daylight {
        return standard;
    }
    let (year, _, _) = civil_from_days((utc_ns + standard).div_euclid(DAY_NS));
    let begins = nth_sunday(year, 3, 2) * DAY_NS + 2 * HOUR_NS - standard;
    let ends = nth_sunday(year, 11, 1) * DAY_NS + 2 * HOUR_NS - (standard + HOUR_NS);
    if begins <= utc_ns && utc_ns < ends {
        standard + HOUR_NS
    } else {
        standard
    }
}

/// An instant read on a zone's civil clock.
pub struct Civil {
    pub year: i128,
    pub month: i128,
    pub day: i128,
    pub of_day_ns: i128,
}

/// The civil date and time of day of an instant in a zone.
pub fn civil(utc_ns: i128, zone: &Zone) -> Civil {
    let local = utc_ns + offset_ns(zone, utc_ns);
    let (year, month, day) = civil_from_days(local.div_euclid(DAY_NS));
    Civil { year, month, day, of_day_ns: local.rem_euclid(DAY_NS) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(year: i128, month: i128, day: i128, hour: i128) -> i128 {
        days_from_civil(year, month, day) * DAY_NS + hour * HOUR_NS
    }

    #[test]
    fn days_round_trip_and_the_epoch_is_a_thursday() {
        assert_eq!(days_from_civil(1970, 1, 1), 0);
        assert_eq!(civil_from_days(days_from_civil(2026, 12, 9)), (2026, 12, 9));
        assert_eq!(civil_from_days(days_from_civil(2024, 2, 29)), (2024, 2, 29));
        assert_eq!(civil_from_days(days_from_civil(1969, 12, 31)), (1969, 12, 31));
        assert_eq!(weekday(0), 4);
    }

    #[test]
    fn eastern_time_keeps_daylight_saving_time_and_eastern_standard_time_does_not() {
        let et = zone("ET").expect("ET");
        let est = zone("EST").expect("EST");
        assert_eq!(nth_sunday(2026, 3, 2), days_from_civil(2026, 3, 8));
        assert_eq!(nth_sunday(2026, 11, 1), days_from_civil(2026, 11, 1));
        let dec = civil(at(2026, 12, 9, 22), et);
        assert_eq!((dec.year, dec.month, dec.day, dec.of_day_ns), (2026, 12, 9, 17 * HOUR_NS));
        let jul = civil(at(2026, 7, 9, 21), et);
        assert_eq!((jul.day, jul.of_day_ns), (9, 17 * HOUR_NS));
        assert_eq!(civil(at(2026, 7, 9, 21), est).of_day_ns, 16 * HOUR_NS);
        assert_eq!(offset_ns(et, at(2026, 3, 8, 7) - 1), -5 * HOUR_NS);
        assert_eq!(offset_ns(et, at(2026, 3, 8, 7)), -4 * HOUR_NS);
        assert_eq!(offset_ns(et, at(2026, 11, 1, 6) - 1), -4 * HOUR_NS);
        assert_eq!(offset_ns(et, at(2026, 11, 1, 6)), -5 * HOUR_NS);
    }
}
