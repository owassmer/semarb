//! Values a text writes: numbers, calendar dates and times of day. Each is a run of tokens read
//! whole by its grammar, with its exact value and the pattern it is written in.
//!
//! At each token the date grammar is tried first, then the time of day, then the number; the
//! tokens a run reads are not read again.
//!
//! - A date: `Dec 9, 2026`, `December 9th 2026`, `Dec. 9`, `December 2026`, `9 December 2026`,
//!   `2026-12-09`, `12/09/2026`. A month is named in English, capitalized.
//! - A time of day: `5 PM`, `5:00 p.m.`, `17:00`, `11:59:59 PM`. A clock time with no meridiem is
//!   on the 24-hour clock. A zone abbreviation may follow, bare or in parentheses.
//! - A number: a numeral, with a minus sign directly before it that does not follow a digit.

use exact::num::Q;

use crate::civil::{self, Zone, SECOND_NS};
use crate::tokens::{self, Kind, Token};

/// The form of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Form {
    Number,
    Date,
    Time,
}

impl Form {
    pub fn name(self) -> &'static str {
        match self {
            Form::Number => "number",
            Form::Date => "date",
            Form::Time => "time",
        }
    }
}

/// A value as written.
#[derive(Clone, PartialEq, Eq)]
pub enum Written {
    Number { value: Q },
    /// A calendar date: the year and the day where written.
    Date { year: Option<i64>, month: i64, day: Option<i64> },
    /// A time of day in nanoseconds after midnight, with the zone written beside it.
    Time { of_day_ns: i128, zone: Option<&'static Zone> },
}

impl Written {
    /// The value written, canonically: an exact rational; an ISO 8601 date, `--MM-DD` with no
    /// year; `HH:MM:SS` with the zone written beside it.
    pub fn key(&self) -> String {
        match self {
            Written::Number { value } => tokens::ratio(value),
            Written::Date { year, month, day } => match (year, day) {
                (Some(y), Some(d)) => format!("{y:04}-{month:02}-{d:02}"),
                (Some(y), None) => format!("{y:04}-{month:02}"),
                (None, Some(d)) => format!("--{month:02}-{d:02}"),
                (None, None) => format!("--{month:02}"),
            },
            Written::Time { of_day_ns, zone } => {
                let s = of_day_ns / SECOND_NS;
                let clock = format!("{:02}:{:02}:{:02}", s / 3_600, s / 60 % 60, s % 60);
                match zone {
                    Some(z) => format!("{clock} {}", z.name),
                    None => clock,
                }
            }
        }
    }
}

/// One value a text writes.
pub struct Run {
    pub form: Form,
    /// Its first token, and the token after its last.
    pub first: usize,
    pub after: usize,
    /// Its half-open UTF-8 byte range in the text.
    pub start: usize,
    pub end: usize,
    pub written: Written,
    /// How it is written: each digit as `9`, a month as `Month` or `Mon`.
    pub pattern: String,
}

// classified(wire_fact): the Gregorian months by English name and number (Unicode CLDR, locale en, gregorian months)
const MONTHS: [(&str, i64, bool); 24] = [
    ("January", 1, true),
    ("February", 2, true),
    ("March", 3, true),
    ("April", 4, true),
    ("May", 5, true),
    ("June", 6, true),
    ("July", 7, true),
    ("August", 8, true),
    ("September", 9, true),
    ("October", 10, true),
    ("November", 11, true),
    ("December", 12, true),
    ("Jan", 1, false),
    ("Feb", 2, false),
    ("Mar", 3, false),
    ("Apr", 4, false),
    ("Jun", 6, false),
    ("Jul", 7, false),
    ("Aug", 8, false),
    ("Sep", 9, false),
    ("Sept", 9, false),
    ("Oct", 10, false),
    ("Nov", 11, false),
    ("Dec", 12, false),
];

const ORDINAL_SUFFIXES: [&str; 4] = ["st", "nd", "rd", "th"];

/// The month a word names, and whether the word is its full name.
fn month_named(word: &str) -> Option<(i64, bool)> {
    MONTHS.iter().find(|(name, _, _)| *name == word).map(|(_, number, full)| (*number, *full))
}

struct Reader<'a> {
    text: &'a str,
    toks: &'a [Token],
}

impl<'a> Reader<'a> {
    fn of_kind(&self, i: usize, kind: Kind) -> Option<&'a str> {
        let t = self.toks.get(i)?;
        let text: &'a str = self.text;
        if t.kind == kind {
            Some(&text[t.start..t.end])
        } else {
            None
        }
    }

    fn word(&self, i: usize) -> Option<&'a str> {
        self.of_kind(i, Kind::Word)
    }

    fn mark(&self, i: usize, mark: &str) -> bool {
        self.of_kind(i, Kind::Mark) == Some(mark)
    }

    fn adjacent(&self, i: usize, j: usize) -> bool {
        if let (Some(a), Some(b)) = (self.toks.get(i), self.toks.get(j)) {
            a.end == b.start
        } else {
            false
        }
    }

    /// A numeral of digits alone: its value and its number of digits.
    fn integer(&self, i: usize) -> Option<(i64, usize)> {
        let s = self.of_kind(i, Kind::Numeral)?;
        if !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        match s.parse::<i64>() {
            Ok(v) => Some((v, s.len())),
            Err(_) => None,
        }
    }

    fn number(&self, i: usize) -> Option<Q> {
        tokens::numeral(self.of_kind(i, Kind::Numeral)?)
    }

    fn date_at(&self, i: usize) -> Option<(usize, Written)> {
        if let Some(w) = self.word(i) {
            let (month, _) = month_named(w)?;
            let mut j = i + 1;
            if self.mark(j, ".") && self.adjacent(i, j) {
                j += 1;
            }
            let (n, digits) = self.integer(j)?;
            if digits == 4 {
                return Some((j + 1, Written::Date { year: Some(n), month, day: None }));
            }
            // classified(wire_fact): a Gregorian day of the month is 1-31, written in at most two digits
            if digits > 2 || !(1..=31).contains(&n) {
                return None;
            }
            let mut k = j + 1;
            if let Some(suffix) = self.word(k) {
                if self.adjacent(j, k) && ORDINAL_SUFFIXES.contains(&suffix) {
                    k += 1;
                }
            }
            if self.mark(k, ",") {
                if let Some((year, 4)) = self.integer(k + 1) {
                    return Some((k + 2, Written::Date { year: Some(year), month, day: Some(n) }));
                }
            }
            if let Some((year, 4)) = self.integer(k) {
                return Some((k + 1, Written::Date { year: Some(year), month, day: Some(n) }));
            }
            return Some((k, Written::Date { year: None, month, day: Some(n) }));
        }
        let (n, digits) = self.integer(i)?;
        // classified(wire_fact): a Gregorian day of the month is 1-31, written in at most two digits
        if digits <= 2 && (1..=31).contains(&n) {
            if let Some((month, _)) = self.word(i + 1).and_then(month_named) {
                if let Some((year, 4)) = self.integer(i + 2) {
                    return Some((i + 3, Written::Date { year: Some(year), month, day: Some(n) }));
                }
                return Some((i + 2, Written::Date { year: None, month, day: Some(n) }));
            }
        }
        if !(i..i + 4).all(|k| self.adjacent(k, k + 1)) {
            return None;
        }
        let (b, b_digits) = self.integer(i + 2)?;
        let (c, c_digits) = self.integer(i + 4)?;
        if digits == 4
            && self.mark(i + 1, "-")
            && self.mark(i + 3, "-")
            // classified(wire_fact): ISO 8601 calendar dates write the month and day in two digits
            && b_digits <= 2
            // classified(wire_fact): ISO 8601 calendar dates write the month and day in two digits
            && c_digits <= 2
            && (1..=12).contains(&b)
            && (1..=31).contains(&c)
        {
            return Some((i + 5, Written::Date { year: Some(n), month: b, day: Some(c) }));
        }
        // classified(wire_fact): a US numeric date writes month and day in at most two digits (MM/DD/YYYY)
        if digits <= 2
            && self.mark(i + 1, "/")
            && self.mark(i + 3, "/")
            // classified(wire_fact): a US numeric date writes month and day in at most two digits (MM/DD/YYYY)
            && b_digits <= 2
            && c_digits == 4
            && (1..=12).contains(&n)
            && (1..=31).contains(&b)
        {
            return Some((i + 5, Written::Date { year: Some(c), month: n, day: Some(b) }));
        }
        None
    }

    /// A meridiem at `j`: whether it is after noon, and the token after it.
    fn meridiem(&self, j: usize) -> Option<(bool, usize)> {
        let w = self.word(j)?;
        let pm = match w {
            "AM" | "am" => return Some((false, j + 1)),
            "PM" | "pm" => return Some((true, j + 1)),
            "a" | "A" => false,
            "p" | "P" => true,
            _ => return None,
        };
        let m = self.word(j + 2)?;
        if self.mark(j + 1, ".")
            && (m == "m" || m == "M")
            && self.adjacent(j, j + 1)
            && self.adjacent(j + 1, j + 2)
        {
            let next = if self.mark(j + 3, ".") { j + 4 } else { j + 3 };
            return Some((pm, next));
        }
        None
    }

    fn time_at(&self, i: usize) -> Option<(usize, Written)> {
        let (hour, digits) = self.integer(i)?;
        // classified(wire_fact): an hour of the clock is written in at most two digits
        if digits > 2 {
            return None;
        }
        let mut j = i + 1;
        let mut minute = 0;
        let mut second = 0;
        let mut clock = false;
        if self.mark(j, ":") && self.adjacent(i, j) && self.adjacent(j, j + 1) {
            let (m, m_digits) = self.integer(j + 1)?;
            // classified(wire_fact): a clock's minutes are 00-59, two digits (ISO 8601)
            if m_digits != 2 || m > 59 {
                return None;
            }
            minute = m;
            clock = true;
            j += 2;
            if self.mark(j, ":") && self.adjacent(j - 1, j) && self.adjacent(j, j + 1) {
                if let Some((s, 2)) = self.integer(j + 1) {
                    // classified(wire_fact): a clock's seconds are 00-59 outside a leap second, which POSIX time does not count
                    if s <= 59 {
                        second = s;
                        j += 2;
                    }
                }
            }
        }
        let hour = match self.meridiem(j) {
            Some((pm, next)) => {
                if !(1..=12).contains(&hour) {
                    return None;
                }
                j = next;
                match (pm, hour == 12) {
                    (false, true) => 0,
                    (true, true) => 12,
                    (false, false) => hour,
                    (true, false) => hour + 12,
                }
            }
            None => {
                // classified(wire_fact): a 24-hour clock's hours are 00-23 (ISO 8601)
                if !clock || hour > 23 {
                    return None;
                }
                hour
            }
        };
        let mut zone = None;
        if let Some(z) = self.word(j).and_then(civil::zone) {
            zone = Some(z);
            j += 1;
        } else if self.mark(j, "(") && self.mark(j + 2, ")") {
            if let Some(z) = self.word(j + 1).and_then(civil::zone) {
                zone = Some(z);
                j += 3;
            }
        }
        let of_day_ns = i128::from((hour * 60 + minute) * 60 + second) * SECOND_NS;
        Some((j, Written::Time { of_day_ns, zone }))
    }

    /// A `-` directly before a numeral and not directly after one.
    fn minus_at(&self, i: usize) -> bool {
        if !self.mark(i, "-") || !self.adjacent(i, i + 1) || self.of_kind(i + 1, Kind::Numeral).is_none() {
            return false;
        }
        match i.checked_sub(1) {
            Some(p) => !(self.of_kind(p, Kind::Numeral).is_some() && self.adjacent(p, i)),
            None => true,
        }
    }

    fn run(&self, form: Form, first: usize, after: usize, written: Written) -> Run {
        let mut pattern = String::new();
        for k in first..after {
            let t = &self.toks[k];
            if k > first && self.toks[k - 1].end < t.start {
                pattern.push(' ');
            }
            let s = &self.text[t.start..t.end];
            match t.kind {
                Kind::Numeral => pattern.extend(s.chars().map(|c| if c.is_ascii_digit() { '9' } else { c })),
                Kind::Word => match month_named(s) {
                    Some((_, true)) => pattern.push_str("Month"),
                    Some((_, false)) => pattern.push_str("Mon"),
                    None => pattern.push_str(s),
                },
                Kind::Mark => pattern.push_str(s),
            }
        }
        Run {
            form,
            first,
            after,
            start: self.toks[first].start,
            end: self.toks[after - 1].end,
            written,
            pattern,
        }
    }
}

/// Every value a text writes, in order.
pub fn runs(text: &str, toks: &[Token]) -> Vec<Run> {
    let r = Reader { text, toks };
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if let Some((after, written)) = r.date_at(i) {
            out.push(r.run(Form::Date, i, after, written));
            i = after;
            continue;
        }
        if let Some((after, written)) = r.time_at(i) {
            out.push(r.run(Form::Time, i, after, written));
            i = after;
            continue;
        }
        if r.minus_at(i) {
            if let Some(value) = r.number(i + 1) {
                out.push(r.run(Form::Number, i, i + 2, Written::Number { value: Q::zero().sub(&value) }));
                i += 2;
                continue;
            }
        }
        if let Some(value) = r.number(i) {
            out.push(r.run(Form::Number, i, i + 1, Written::Number { value }));
        }
        i += 1;
    }
    out
}

/// The zones a text names, in order, and UTC, against which a date it writes is read.
pub fn zones_in(text: &str, toks: &[Token]) -> Vec<&'static Zone> {
    let mut out: Vec<&'static Zone> = Vec::new();
    for t in toks {
        if t.kind != Kind::Word {
            continue;
        }
        if let Some(z) = civil::zone(&text[t.start..t.end]) {
            if !out.iter().any(|seen| seen.name == z.name) {
                out.push(z);
            }
        }
    }
    let utc = civil::utc();
    if !out.iter().any(|seen| seen.name == utc.name) {
        out.push(utc);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(s: &str) -> Vec<(String, &'static str, String, String)> {
        let toks = tokens::tokens(s);
        runs(s, &toks)
            .into_iter()
            .map(|r| (s[r.start..r.end].to_owned(), r.form.name(), r.written.key(), r.pattern))
            .collect()
    }

    fn keys(s: &str) -> Vec<String> {
        read(s).into_iter().map(|(_, _, key, _)| key).collect()
    }

    #[test]
    fn a_rule_reads_as_a_number_a_time_and_a_date() {
        let s = "If BRTI is above \u{24}101,249.99 at 5 PM EST on Dec 9, 2026, then it resolves to Yes.";
        let want: Vec<(String, &str, String, String)> = vec![
            ("101,249.99".into(), "number", "10124999/100".into(), "999,999.99".into()),
            ("5 PM EST".into(), "time", "17:00:00 EST".into(), "9 PM EST".into()),
            ("Dec 9, 2026".into(), "date", "2026-12-09".into(), "Mon 9, 9999".into()),
        ];
        assert_eq!(read(s), want);
    }

    #[test]
    fn dates_and_times_are_read_in_their_other_writings() {
        assert_eq!(
            keys("December 9th 2026; 2026-12-09; 12/09/2026; 9 December 2026; Dec. 9; December 2026"),
            ["2026-12-09", "2026-12-09", "2026-12-09", "2026-12-09", "--12-09", "2026-12"]
        );
        assert_eq!(
            keys("5:30 p.m. (ET); 17:00; 11:59:59 PM; 12 AM"),
            ["17:30:00 ET", "17:00:00", "23:59:59", "00:00:00"]
        );
        assert_eq!(keys("-3 and 45-46, 3:1 odds"), ["-3", "45", "46", "3", "1"]);
    }

    #[test]
    fn a_text_names_its_zones_and_utc_is_always_one() {
        let s = "at 5 PM ET or 4 PM CT";
        let toks = tokens::tokens(s);
        let names: Vec<&str> = zones_in(s, &toks).iter().map(|z| z.name).collect();
        assert_eq!(names, ["ET", "CT", "UTC"]);
    }
}
