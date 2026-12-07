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
//! logs is stated on, with `Schema.lean`'s four comparisons, and the two ways a source says one:
//!
//! - **a count** from the Unix epoch, in a step the row states (seconds, milliseconds, ...): the
//!   count times the step must be a whole number of nanoseconds;
//! - **a date**, with or without a time of day, of the proleptic Gregorian calendar, and how far
//!   it is from universal time.
//!
//! No source's layout of a date or a time is here. A codec, which holds its source's grammar,
//! slices what was written into fields as it slices a frame into tokens, and this module is
//! given the fields as numbers: a year, a month, a day, an hour, a minute, a second. What it
//! holds is the calendar's arithmetic, which is the same for every source.
//!
//! - A year is a natural number of any size; 0 is the calendar's year 0, a leap year.
//! - A month is 1 to 12, and a day is 1 to the days of that month.
//! - An hour is 0 to 23, or 24 with a minute and a second of zero, which is the end of that day.
//! - A minute is 0 to 59, of the time and of the offset alike.
//! - A second is at least 0 and less than 60. One of 60 or more and less than 61 is a leap
//!   second, which this scale of 86,400-second days cannot hold, and is refused as that.
//! - A date with no time of day reads as the first instant of that day.
//!
//! Both readings are total, and every number in them is exact and of any size: a field that is
//! out of its range, a leap second, or a reading that is not a whole number of nanoseconds is
//! given as that. A reading gives nanoseconds only. The clock and the precision are the row's to
//! state, and only this crate puts the three together.

use crate::decimal::ten_to;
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

/// A number of seconds as nanoseconds, where that is a whole number of them.
fn whole_nanoseconds(seconds: &Q) -> Option<Int> {
    match seconds.scaled(Sign::Pos, &PosQ::whole(ten_to(9))) {
        Q::Zero => Some(Int::Zero),
        Q::Of { sign, size } => {
            if size.denom().is_one() {
                Some(Int::Of {
                    sign,
                    mag: size.numer().clone(),
                })
            } else {
                None
            }
        }
    }
}

/// What a count from the Unix epoch is, as nanoseconds.
#[derive(Clone, PartialEq, Eq)]
pub enum Counted {
    /// An instant, this many nanoseconds from the epoch.
    At { ns: Int },
    /// The count times the step is not a whole number of nanoseconds.
    NotWhole,
}

/// A count of `step`s from the Unix epoch, as nanoseconds.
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

/// A date of the proleptic Gregorian calendar, as its three numbers.
#[derive(Clone, PartialEq, Eq)]
pub struct Date {
    pub year: Mag,
    pub month: Mag,
    pub day: Mag,
}

/// A time of day, as its three numbers.
#[derive(Clone, PartialEq, Eq)]
pub struct TimeOfDay {
    pub hour: Mag,
    pub minute: Mag,
    pub second: Q,
}

/// What a source writes with a date: nothing, which is the day's first instant, or a time of day.
#[derive(Clone, PartialEq, Eq)]
pub enum Time {
    StartOfDay,
    At { time: TimeOfDay },
}

/// How far what was written is from universal time.
#[derive(Clone, PartialEq, Eq)]
pub enum Offset {
    /// It is universal time.
    Universal,
    /// It is ahead of universal time by this much, and so that much later than the instant.
    Ahead { hours: Mag, minutes: Mag },
    /// It is behind universal time by this much.
    Behind { hours: Mag, minutes: Mag },
}

/// A field of a date or a time that has a range.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Field {
    Month,
    Day,
    Hour,
    Minute,
    Second,
    OffsetMinutes,
}

/// What a date, a time and an offset are, as nanoseconds.
#[derive(Clone, PartialEq, Eq)]
pub enum Civil {
    /// An instant, this many nanoseconds from the epoch.
    At { ns: Int },
    /// A field is outside its range: the first that is, of month, day, hour, minute, second and
    /// the offset's minutes.
    OutOfRange { field: Field },
    /// The second is 60 or more and less than 61.
    LeapSecond,
    /// The instant is not a whole number of nanoseconds.
    TooFine,
}

// A test of a field below is bound to a name before it is combined with another, and `both`
// and `either` combine them. Aeneas cannot join the sides of a short-circuit `&&` or `||` whose
// operands borrow (nightly-2026.12.06).

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

fn either(left: bool, right: bool) -> bool {
    if left {
        true
    } else {
        right
    }
}

/// A natural number as a rational.
fn natural(n: &Mag) -> Q {
    Int::of(Sign::Pos, n.clone()).to_q()
}

/// A word as a natural number.
fn of_word(value: u64) -> Mag {
    Mag::from_u64(value)
}

/// The remainder of a natural number by the number after `one_less`.
fn remainder(n: &Mag, one_less: u64) -> Mag {
    n.div_rem(&PosMag::after(&of_word(one_less))).rem
}

/// How often the number after `one_less` goes into a natural number.
fn quotient(n: &Mag, one_less: u64) -> Mag {
    n.div_rem(&PosMag::after(&of_word(one_less))).quot
}

/// Whether a year of the proleptic Gregorian calendar has a 29th of February: one that four
/// divides and a hundred does not, or that four hundred divides. What a year leaves of four
/// hundred leaves the same of four and of a hundred as the year does.
fn is_leap(year: &Mag) -> bool {
    let of_400 = remainder(year, 399);
    let by_4 = remainder(&of_400, 3).is_zero();
    let by_100 = remainder(&of_400, 99).is_zero();
    let by_400 = of_400.is_zero();
    either(both(by_4, !by_100), by_400)
}

/// A month, in a year counted from the first of March so that a leap day is its last day: how
/// many days of that year are before the month, how many the month has, and whether the month is
/// January or February, which are counted in the year that began the March before.
struct Month {
    days_before: u64,
    days: u64,
    in_year_before: bool,
}

/// A month from March to December, which is counted in its own year.
fn from_march(days_before: u64, days: u64) -> Month {
    Month {
        days_before,
        days,
        in_year_before: false,
    }
}

fn month(number: &Mag, leap: bool) -> Option<Month> {
    match number {
        Mag::Wide { limbs: _ } => None,
        Mag::Small { value } => match *value {
            1 => Some(Month {
                days_before: 306,
                days: 31,
                in_year_before: true,
            }),
            2 => Some(Month {
                days_before: 337,
                days: if leap { 29 } else { 28 },
                in_year_before: true,
            }),
            3 => Some(from_march(0, 31)),
            4 => Some(from_march(31, 30)),
            5 => Some(from_march(61, 31)),
            6 => Some(from_march(92, 30)),
            7 => Some(from_march(122, 31)),
            8 => Some(from_march(153, 31)),
            9 => Some(from_march(184, 30)),
            10 => Some(from_march(214, 31)),
            11 => Some(from_march(245, 30)),
            12 => Some(from_march(275, 31)),
            _ => None,
        },
    }
}

/// Whether a natural number is 1 to `most`.
fn is_one_to(n: &Mag, most: u64) -> bool {
    match n {
        Mag::Wide { limbs: _ } => false,
        Mag::Small { value } => {
            let word = *value;
            both(word >= 1, word <= most)
        }
    }
}

/// Whether a number is less than this word.
fn is_under(q: &Q, word: u64) -> bool {
    match q.compare(&Q::from_u64(word)) {
        Cmp::Less => true,
        Cmp::Equal | Cmp::Greater => false,
    }
}

/// Whether a natural number is this word.
fn is_word(n: &Mag, word: u64) -> bool {
    match n {
        Mag::Wide { limbs: _ } => false,
        Mag::Small { value } => *value == word,
    }
}

/// Whether a natural number is at most `most`.
fn is_at_most(n: &Mag, most: u64) -> bool {
    match n {
        Mag::Wide { limbs: _ } => false,
        Mag::Small { value } => *value <= most,
    }
}

/// The days of a date, as two natural numbers whose difference is the days from 1970-01-01 to
/// it: what is counted towards it, and what is counted away.
///
/// Days are counted from the first of March four hundred years before the calendar's year 0, so
/// that the January and February of year 0, which count in the year before, are after the start.
/// Four hundred years are 146,097 days and a whole number of leap cycles. Within them a year
/// counted from March is 365 days, one more for each fourth year, one fewer for each hundredth;
/// the one fewer is counted away, with the day that a date's own number is ahead of the days
/// before it, and with the 865,565 days from the start to 1970-01-01 (146,097 and 719,468).
struct Days {
    towards: Mag,
    away: Mag,
}

fn days(year: &Mag, of_month: &Month, day: &Mag) -> Days {
    let shift: u64 = if of_month.in_year_before { 399 } else { 400 };
    let counted_year = year.add(&of_word(shift));
    let eras = quotient(&counted_year, 399);
    let year_of_era = remainder(&counted_year, 399);
    let towards = eras
        .mul(&of_word(146_097))
        .add(&year_of_era.mul(&of_word(365)))
        .add(&quotient(&year_of_era, 3))
        .add(&of_word(of_month.days_before))
        .add(day);
    let away = quotient(&year_of_era, 99).add(&of_word(1 + 865_565));
    Days { towards, away }
}

/// An offset's size in seconds, where its minutes are in their range.
fn offset_seconds(hours: &Mag, minutes: &Mag) -> Option<Mag> {
    if is_at_most(minutes, 59) {
        Some(hours.mul(&of_word(3600)).add(&minutes.mul(&of_word(60))))
    } else {
        None
    }
}

/// The seconds an offset adds to each side of the difference that gives the instant: an offset
/// behind universal time to what is counted towards, one ahead of it to what is counted away.
struct Shift {
    towards: Mag,
    away: Mag,
}

fn shift(offset: &Offset) -> Option<Shift> {
    match offset {
        Offset::Universal => Some(Shift {
            towards: Mag::zero(),
            away: Mag::zero(),
        }),
        Offset::Ahead { hours, minutes } => match offset_seconds(hours, minutes) {
            Some(seconds) => Some(Shift {
                towards: Mag::zero(),
                away: seconds,
            }),
            None => None,
        },
        Offset::Behind { hours, minutes } => match offset_seconds(hours, minutes) {
            Some(seconds) => Some(Shift {
                towards: seconds,
                away: Mag::zero(),
            }),
            None => None,
        },
    }
}

/// A time of day as seconds from the day's start, or the field that is out of its range, or that
/// its second is a leap second. A leap second is told apart here and refused by the caller after
/// every range is checked.
enum Clocked {
    Seconds { seconds: Q, leap_second: bool },
    OutOfRange { field: Field },
}

fn clocked(time: &Time) -> Clocked {
    match time {
        Time::StartOfDay => Clocked::Seconds {
            seconds: Q::zero(),
            leap_second: false,
        },
        Time::At { time } => {
            let hour_of_a_day = is_at_most(&time.hour, 23);
            let hour_is_24 = is_word(&time.hour, 24);
            let no_minute = time.minute.is_zero();
            let no_second = time.second.is_zero();
            let end_of_day = both(hour_is_24, both(no_minute, no_second));
            if !either(hour_of_a_day, end_of_day) {
                return Clocked::OutOfRange { field: Field::Hour };
            }
            let minute_of_an_hour = is_at_most(&time.minute, 59);
            if !minute_of_an_hour {
                return Clocked::OutOfRange {
                    field: Field::Minute,
                };
            }
            let not_negative = !time.second.is_negative();
            let under_sixty_one = is_under(&time.second, 61);
            if !both(not_negative, under_sixty_one) {
                return Clocked::OutOfRange {
                    field: Field::Second,
                };
            }
            let leap_second = !is_under(&time.second, 60);
            let seconds = natural(&time.hour.mul(&of_word(3600)))
                .add(&natural(&time.minute.mul(&of_word(60))))
                .add(&time.second);
            Clocked::Seconds {
                seconds,
                leap_second,
            }
        }
    }
}

/// The instant a date, a time and an offset denote, as nanoseconds from the Unix epoch.
pub fn civil(date: &Date, time: &Time, offset: &Offset) -> Civil {
    let of_month = match month(&date.month, is_leap(&date.year)) {
        Some(of_month) => of_month,
        None => {
            return Civil::OutOfRange {
                field: Field::Month,
            }
        }
    };
    if !is_one_to(&date.day, of_month.days) {
        return Civil::OutOfRange { field: Field::Day };
    }
    let (seconds_of_day, leap_second) = match clocked(time) {
        Clocked::Seconds {
            seconds,
            leap_second,
        } => (seconds, leap_second),
        Clocked::OutOfRange { field } => return Civil::OutOfRange { field },
    };
    let shift = match shift(offset) {
        Some(shift) => shift,
        None => {
            return Civil::OutOfRange {
                field: Field::OffsetMinutes,
            }
        }
    };
    if leap_second {
        return Civil::LeapSecond;
    }

    // The instant is what is counted towards it less what is counted away, in seconds: the days
    // at 86,400 seconds each, the time of day, and the offset on the side it belongs to.
    let days = days(&date.year, &of_month, &date.day);
    let day_seconds = of_word(86_400);
    let towards = natural(&days.towards.mul(&day_seconds).add(&shift.towards)).add(&seconds_of_day);
    let away = natural(&days.away.mul(&day_seconds).add(&shift.away));
    match whole_nanoseconds(&towards.sub(&away)) {
        Some(ns) => Civil::At { ns },
        None => Civil::TooFine,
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
