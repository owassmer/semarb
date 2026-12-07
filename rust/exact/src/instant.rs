//! Instants.
//!
//! An instant is a reading of one clock: nanoseconds on it, and the precision its source reports
//! at. It stands for the interval `[ticks, ticks + step)`, since a source that reports whole
//! seconds has said only that much. Two readings are ordered by their intervals, so a coarse one is
//! before another only when all of it is.
//!
//! The nanoseconds are an integer, as `Schema.lean`'s `ticksNs` is: an instant before the epoch
//! is a negative one, and there is no latest instant a reading can hold.
//!
//! This module holds instants on the UTC scale, which is the scale every entry of the world's
//! logs is stated on, with `Schema.lean`'s four comparisons, and the two forms a source writes one
//! in:
//!
//! - **a count since the Unix epoch**, in a step the row states (seconds, milliseconds, ...): the
//!   count times the step must be a whole number of nanoseconds;
//! - **RFC 3339**: `date "T" time offset`, of the proleptic Gregorian calendar, with the offset
//!   applied. A second of `60` is refused as a leap second, which this scale of 86,400-second
//!   days cannot hold. A fraction finer than a nanosecond is refused unless its further digits
//!   are zeros.
//!
//! Both readings are total: bytes or a number that is not an instant in the form give the reason.
//! A reading gives nanoseconds only. The clock and the precision are the row's to state, and
//! only this crate puts the three together.

use crate::decimal::digit;
use crate::name::Clock;
use crate::num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q};

/// The step a source reports instants in, in nanoseconds.
#[derive(Clone, PartialEq, Eq)]
pub struct Precision {
    step_ns: PosMag,
}

impl Precision {
    pub fn of(step_ns: PosMag) -> Precision {
        Precision { step_ns }
    }

    pub fn step_ns(&self) -> &PosMag {
        &self.step_ns
    }
}

/// A reading of a clock on the UTC scale: the interval `[ticks_ns, ticks_ns + step)`, in
/// nanoseconds from the Unix epoch.
#[derive(Clone, PartialEq, Eq)]
pub struct UtcInstant {
    clock: Clock,
    ticks_ns: Int,
    precision: Precision,
}

fn at_or_before(left: &Int, right: &Int) -> bool {
    match left.compare(right) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

impl UtcInstant {
    pub(crate) fn on(clock: Clock, ticks_ns: Int, precision: Precision) -> UtcInstant {
        UtcInstant {
            clock,
            ticks_ns,
            precision,
        }
    }

    pub fn clock(&self) -> &Clock {
        &self.clock
    }

    pub fn ticks_ns(&self) -> &Int {
        &self.ticks_ns
    }

    pub fn precision(&self) -> &Precision {
        &self.precision
    }

    /// The end of the interval.
    fn end(&self) -> Int {
        self.ticks_ns.plus(self.precision.step_ns.as_mag())
    }

    /// All of this instant's interval is before the other's begins.
    pub fn strictly_before(&self, other: &UtcInstant) -> bool {
        at_or_before(&self.end(), &other.ticks_ns)
    }

    /// Some of this instant's interval is before the other's ends.
    pub fn possibly_before_or_at(&self, other: &UtcInstant) -> bool {
        match self.ticks_ns.compare(&other.end()) {
            Cmp::Less => true,
            Cmp::Equal | Cmp::Greater => false,
        }
    }

    /// None of this instant's interval is before `low` begins.
    pub fn starts_at_or_after(&self, low: &UtcInstant) -> bool {
        at_or_before(&low.ticks_ns, &self.ticks_ns)
    }

    /// None of this instant's interval is after `high` ends.
    pub fn ends_at_or_before(&self, high: &UtcInstant) -> bool {
        at_or_before(&self.end(), &high.end())
    }
}

/// What a count since the Unix epoch is, as nanoseconds.
#[derive(Clone, PartialEq, Eq)]
pub enum Counted {
    /// An instant, this many nanoseconds from the epoch.
    At { ns: Int },
    /// The count times the step is not a whole number of nanoseconds.
    NotWhole,
}

/// A count of `step`s since the Unix epoch, as nanoseconds.
pub fn counted(count: &Q, step: &Precision) -> Counted {
    match count.scaled(Sign::Pos, &PosQ::whole(step.step_ns.clone())) {
        Q::Zero => Counted::At { ns: Int::Zero },
        Q::Of { sign, size } => {
            if size.denom().is_one() {
                Counted::At {
                    ns: Int::Of {
                        sign,
                        mag: size.numer().clone(),
                    },
                }
            } else {
                Counted::NotWhole
            }
        }
    }
}

/// What the bytes of an RFC 3339 timestamp are, as nanoseconds.
#[derive(Clone, PartialEq, Eq)]
pub enum Stamped {
    /// An instant, this many nanoseconds from the epoch.
    At { ns: Int },
    /// Not a timestamp: `at` is the first position at which the grammar or a field's range fails.
    Malformed { at: usize },
    /// The second is `60`.
    LeapSecond,
    /// The fraction has a digit other than zero past the ninth.
    TooFine,
}

/// A field of `width` digits at `at`, or the first position that is not a digit.
enum Field {
    Value { value: u64 },
    Bad { at: usize },
}

fn field(bytes: &[u8], at: usize, width: usize) -> Field {
    let mut value: u64 = 0;
    let mut i: usize = 0;
    while i < width {
        if at + i >= bytes.len() {
            return Field::Bad { at: bytes.len() };
        }
        match digit(bytes[at + i]) {
            Some(d) => {
                value = value * 10 + d.word;
                i += 1;
            }
            None => return Field::Bad { at: at + i },
        }
    }
    Field::Value { value }
}

/// Whether the byte at `at` is `one` or `other`.
fn is_either(bytes: &[u8], at: usize, one: u8, other: u8) -> bool {
    at < bytes.len() && (bytes[at] == one || bytes[at] == other)
}

fn days_in_month(year: u64, month: u64) -> u64 {
    if month == 2 {
        let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
        if leap {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// Days from the first of March four hundred years before the year 0 to the given date of the
/// proleptic Gregorian calendar.
///
/// The count runs from a March so that a leap day is the last day of its year, and from four
/// hundred years before the calendar's year 0 so that the January and February of year 0, which
/// count in the year before, are after its start. Four hundred years are a whole number of days
/// and of leap cycles, so the dates of a year and of the year four hundred later fall alike.
fn days_from_origin(year: u64, month: u64, day: u64) -> u64 {
    let shifted = year + 400;
    let counted_year = if month <= 2 { shifted - 1 } else { shifted };
    let era = counted_year / 400;
    let year_of_era = counted_year - era * 400;
    let month_from_march = if month > 2 { month - 3 } else { month + 9 };
    let day_of_year = (153 * month_from_march + 2) / 5 + day - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    era * 146_097 + day_of_era
}

/// Days from that origin to 1970-01-01: the 146,097 days of four hundred years, and the 719,468
/// from the March of year 0.
const EPOCH_DAYS_FROM_ORIGIN: u64 = 146_097 + 719_468;

/// The fraction's digits from `start` on, as nanoseconds, with whether a digit past the ninth
/// was other than zero, how many digits there were and where they stop.
struct Fraction {
    ns: u64,
    too_fine: bool,
    count: usize,
    end: usize,
}

fn fraction(bytes: &[u8], start: usize) -> Fraction {
    let mut ns: u64 = 0;
    let mut too_fine = false;
    let mut count: usize = 0;
    let mut i: usize = start;
    while i < bytes.len() {
        match digit(bytes[i]) {
            Some(d) => {
                if count < 9 {
                    ns = ns * 10 + d.word;
                } else if d.word != 0 {
                    too_fine = true;
                }
                count += 1;
                i += 1;
            }
            None => {
                return Fraction {
                    ns,
                    too_fine,
                    count,
                    end: i,
                };
            }
        }
    }
    Fraction {
        ns,
        too_fine,
        count,
        end: i,
    }
}

/// `ns` as read from `count` digits, where `count` is fewer than nine: the digits are the
/// leading ones of nine.
fn scaled_to_nine(ns: u64, count: usize) -> u64 {
    let mut out = ns;
    let mut i: usize = count;
    while i < 9 {
        out *= 10;
        i += 1;
    }
    out
}

/// The instant an RFC 3339 timestamp denotes, as nanoseconds from the Unix epoch.
pub fn stamped(bytes: &[u8]) -> Stamped {
    // full-date "T" partial-time, at fixed positions.
    let year = match field(bytes, 0, 4) {
        Field::Value { value } => value,
        Field::Bad { at } => return Stamped::Malformed { at },
    };
    if !is_either(bytes, 4, 45, 45) {
        return Stamped::Malformed { at: 4 };
    }
    let month = match field(bytes, 5, 2) {
        Field::Value { value } => value,
        Field::Bad { at } => return Stamped::Malformed { at },
    };
    if !is_either(bytes, 7, 45, 45) {
        return Stamped::Malformed { at: 7 };
    }
    let day = match field(bytes, 8, 2) {
        Field::Value { value } => value,
        Field::Bad { at } => return Stamped::Malformed { at },
    };
    if !is_either(bytes, 10, 84, 116) {
        return Stamped::Malformed { at: 10 };
    }
    let hour = match field(bytes, 11, 2) {
        Field::Value { value } => value,
        Field::Bad { at } => return Stamped::Malformed { at },
    };
    if !is_either(bytes, 13, 58, 58) {
        return Stamped::Malformed { at: 13 };
    }
    let minute = match field(bytes, 14, 2) {
        Field::Value { value } => value,
        Field::Bad { at } => return Stamped::Malformed { at },
    };
    if !is_either(bytes, 16, 58, 58) {
        return Stamped::Malformed { at: 16 };
    }
    let second = match field(bytes, 17, 2) {
        Field::Value { value } => value,
        Field::Bad { at } => return Stamped::Malformed { at },
    };
    let mut at: usize = 19;

    // An optional fraction of a second.
    let mut fraction_ns: u64 = 0;
    let mut too_fine = false;
    if is_either(bytes, at, 46, 46) {
        let read = fraction(bytes, at + 1);
        if read.count == 0 {
            return Stamped::Malformed { at: at + 1 };
        }
        fraction_ns = if read.count < 9 {
            scaled_to_nine(read.ns, read.count)
        } else {
            read.ns
        };
        too_fine = read.too_fine;
        at = read.end;
    }

    // The offset: "Z", or a sign, hours, ":" and minutes.
    let mut offset_ahead = true;
    let mut offset_seconds: u64 = 0;
    if is_either(bytes, at, 90, 122) {
        at += 1;
    } else if is_either(bytes, at, 43, 45) {
        offset_ahead = bytes[at] == 43;
        let offset_hour = match field(bytes, at + 1, 2) {
            Field::Value { value } => value,
            Field::Bad { at } => return Stamped::Malformed { at },
        };
        if !is_either(bytes, at + 3, 58, 58) {
            return Stamped::Malformed { at: at + 3 };
        }
        let offset_minute = match field(bytes, at + 4, 2) {
            Field::Value { value } => value,
            Field::Bad { at } => return Stamped::Malformed { at },
        };
        if offset_hour > 23 {
            return Stamped::Malformed { at: at + 1 };
        }
        if offset_minute > 59 {
            return Stamped::Malformed { at: at + 4 };
        }
        offset_seconds = offset_hour * 3600 + offset_minute * 60;
        at += 6;
    } else {
        return Stamped::Malformed { at };
    }
    if at < bytes.len() {
        return Stamped::Malformed { at };
    }

    // Each field in its range.
    if month == 0 || month > 12 {
        return Stamped::Malformed { at: 5 };
    }
    if day == 0 || day > days_in_month(year, month) {
        return Stamped::Malformed { at: 8 };
    }
    if hour > 23 {
        return Stamped::Malformed { at: 11 };
    }
    if minute > 59 {
        return Stamped::Malformed { at: 14 };
    }
    if second == 60 {
        return Stamped::LeapSecond;
    }
    if second > 60 {
        return Stamped::Malformed { at: 17 };
    }
    if too_fine {
        return Stamped::TooFine;
    }

    // The instant is the stated date and time less the offset, less the epoch. Both sides are
    // counted in seconds from the origin, with an offset behind universal time added to the
    // stated side and one ahead of it to the epoch's, so that one difference of two natural
    // numbers gives the integer.
    let stated = days_from_origin(year, month, day) * 86_400 + hour * 3600 + minute * 60 + second;
    let epoch = EPOCH_DAYS_FROM_ORIGIN * 86_400;
    let stated_side = if offset_ahead {
        stated
    } else {
        stated + offset_seconds
    };
    let epoch_side = if offset_ahead {
        epoch + offset_seconds
    } else {
        epoch
    };
    let stated_ns =
        Mag::from_u128(u128::from(stated_side) * 1_000_000_000 + u128::from(fraction_ns));
    let epoch_ns = Mag::from_u128(u128::from(epoch_side) * 1_000_000_000);
    Stamped::At {
        ns: stated_ns.difference(&epoch_ns),
    }
}

#[cfg(test)]
mod tests {
    //! The four comparisons, on readings only this crate can make.

    use super::{Precision, UtcInstant};
    use crate::name::{Clock, Scoped};
    use crate::num::{Int, Mag, PosMag, Sign};

    fn whole(ns: i64) -> Int {
        let sign = if ns < 0 { Sign::Neg } else { Sign::Pos };
        Int::of(sign, Mag::from_u64(ns.unsigned_abs()))
    }

    fn reading(ticks_ns: i64, step_ns: u64) -> UtcInstant {
        let clock = Clock::of(Scoped::of(b"clock", b"a clock"));
        let step = PosMag::from_u64(step_ns).expect("a test's step is not zero");
        UtcInstant::on(clock, whole(ticks_ns), Precision::of(step))
    }

    /// A coarse reading is before another only when all of its interval is.
    #[test]
    fn order_is_of_intervals() {
        let nine_to_eleven = reading(9, 2);
        let ten = reading(10, 1);
        let eleven = reading(11, 1);
        assert!(!nine_to_eleven.strictly_before(&ten));
        assert!(nine_to_eleven.strictly_before(&eleven));
        assert!(nine_to_eleven.possibly_before_or_at(&ten));
        assert!(ten.possibly_before_or_at(&nine_to_eleven));
        assert!(!eleven.possibly_before_or_at(&nine_to_eleven));
    }

    /// The control `Evidence.lean` states: `[9, 11)` overlaps a window that begins at 10 and is
    /// not within it, and `[10, 12)` is not within a window that ends with `[10, 11)`.
    #[test]
    fn a_straddling_interval_is_not_within_a_window() {
        let bound = reading(10, 1);
        let straddles_start = reading(9, 2);
        let straddles_end = reading(10, 2);
        assert!(bound.possibly_before_or_at(&straddles_start));
        assert!(!straddles_start.starts_at_or_after(&bound));
        assert!(!straddles_end.ends_at_or_before(&bound));
        assert!(bound.starts_at_or_after(&bound));
        assert!(bound.ends_at_or_before(&bound));
    }

    /// An interval that straddles the epoch is ordered as any other is.
    #[test]
    fn the_epoch_is_one_instant_among_the_others() {
        let before = reading(-5, 2);
        let straddling = reading(-1, 2);
        let after = reading(1, 1);
        assert!(before.strictly_before(&straddling));
        assert!(!straddling.strictly_before(&reading(0, 1)));
        assert!(straddling.strictly_before(&after));
        assert!(before.strictly_before(&after));
        assert!(!after.possibly_before_or_at(&before));
        assert!(straddling.starts_at_or_after(&before));
        assert!(!before.starts_at_or_after(&straddling));
    }

    /// An interval's end is its true end, whatever the size of the numbers.
    #[test]
    fn an_end_past_a_word_is_its_true_end() {
        let last = reading(i64::MAX, u64::MAX);
        let first = reading(0, 1);
        assert!(!last.strictly_before(&first));
        assert!(first.strictly_before(&last));
        assert!(first.ends_at_or_before(&last));
        assert!(!last.ends_at_or_before(&first));
    }
}
