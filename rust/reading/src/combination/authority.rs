//! Event dates are arguments, not version numbers. A filing's lower bound
//! excludes an earlier issue. It never proves issuance. Nor is a date printed
//! on a notice evidence of the instant the desk received it.
use crate::{
    align::{tokens, Example, Head},
    calendar::Calendar,
    source_text::{PassageText, SourceText},
};
use exact::{
    instant::{civil, Date, Offset, Time},
    num::Mag,
};
use serde_json::Value;
use std::ops::Range;

pub(super) const TRAINING: &str = include_str!("../../training/authority.jsonl");
const ROLES: [&str; 6] = [
    "not_before",
    "notice",
    "effective",
    "corrected",
    "credited",
    "receipt",
];
const WIDTH: usize = ROLES.len() + 1;
const ARG: &str = "◊";

/// A civil date on its source calendar. No UTC conversion until the zone,
/// precision and any business-day calendar are supplied by that source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Day {
    year: u64,
    month: u64,
    day: u64,
}
impl Day {
    pub fn new(year: u64, month: u64, day: u64) -> Result<Self, String> {
        // Validate Gregorian fields; do not assign an instant to a civil day.
        let ymd = Date {
            year: Mag::from_u64(year),
            month: Mag::from_u64(month),
            day: Mag::from_u64(day),
        };
        civil(&ymd, &Time::StartOfDay, &Offset::Universal).ok_or("invalid calendar day")?;
        Ok(Self { year, month, day })
    }
    pub fn fields(self) -> [u64; 3] {
        [self.year, self.month, self.day]
    }
}
#[derive(Clone)]
pub struct Dated {
    pub site: PassageText,
    pub date: PassageText,
    pub day: Day,
    /// Role names in score order, with null at index zero. Never posterior mass.
    pub scores: [i64; WIDTH],
}
impl Dated {
    pub fn roles(&self) -> impl Iterator<Item = &'static str> + '_ {
        let best = self.scores.iter().copied().max();
        ROLES.iter().copied().enumerate().filter_map(move |(i, k)| {
            (Some(self.scores[i + 1]) == best && self.scores[i + 1] > self.scores[0]).then_some(k)
        })
    }
}
pub struct Reader {
    head: Head<WIDTH>,
    calendar: Calendar,
}
fn context(raw: &str, begin: usize) -> Range<usize> {
    let left = &raw[..begin];
    let start = ["\n\n", ". ", "; ", ".\n", "---\n"]
        .into_iter()
        .filter_map(|s| left.rsplit_once(s).map(|(body, _)| body.len() + s.len()))
        .fold(0, usize::max);
    start..begin
}
fn argument(text: &str) -> String {
    // The weekday is redundant with the date. It must not determine whether
    // the action is a correction, a payment, or a restriction on issuance.
    let mut prefix = text.trim_end();
    if let Some((before, "")) = prefix.rsplit_once(',') {
        if let Some((left, word)) = before.rsplit_once(char::is_whitespace) {
            if matches!(
                word,
                "Monday" | "Tuesday" | "Wednesday" | "Thursday" | "Friday" | "Saturday" | "Sunday"
            ) {
                prefix = left;
            }
        }
    }
    format!("{} {ARG}", prefix.trim_end())
}
impl Reader {
    pub fn fit() -> Result<Self, String> {
        let mut rows = Vec::new();
        for line in TRAINING.lines() {
            let row: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
            let text = row["text"].as_str().ok_or("training text")?;
            let date = row["day"].as_str().ok_or("date argument")?;
            let split = usize::try_from(row["span"].as_u64().ok_or("date address absent")?)
                .map_err(|_| "date address overflow")?;
            let (prefix, suffix) = text
                .split_at_checked(split)
                .ok_or("date address outside layer")?;
            if suffix != date {
                return Err("wrong date address".into());
            }
            let role = if row["role"].is_null() {
                None
            } else {
                Some(
                    ROLES
                        .iter()
                        .position(|x| row["role"] == *x)
                        .ok_or("unknown authority role")?
                        + 1,
                )
            };
            rows.push((argument(prefix), role));
        }
        let examples = rows
            .iter()
            .map(|(body, role)| Example {
                body,
                question: "",
                marks: role
                    .iter()
                    .map(|k| (body.len() - ARG.len()..body.len(), *k))
                    .collect(),
            })
            .collect::<Vec<_>>();
        Ok(Self {
            head: Head::fit_scoped(&examples, false, true, 300)?,
            calendar: Calendar::english(),
        })
    }
    pub fn read(&self, source: &SourceText<'_>) -> Result<Vec<Dated>, String> {
        let mut out = vec![];
        for page in 1..=source.page_count() {
            let raw = source.page(page).ok_or("missing dated layer")?;
            let words = tokens(raw);
            for window in words.windows(4) {
                let [month, day, comma, year] = window else {
                    unreachable!()
                };
                let Some(&m) = self.calendar.months.get(&raw[month.span.clone()]) else {
                    continue;
                };
                if !year.numeric || !day.numeric || &raw[comma.span.clone()] != "," {
                    continue;
                }
                let number = |r: Range<usize>| raw[r].parse::<u64>().map_err(|_| "date field");
                let date = Day::new(number(year.span.clone())?, m, number(day.span.clone())?)?;
                let left = context(raw, month.span.start);
                let body = argument(&raw[left.clone()]);
                let chart = self.head.read("", &body);
                let (i, scores) = chart.sites.last().ok_or("date site absent")?;
                if chart.tokens[*i].span.end != body.len() {
                    return Err("lost date anchor".into());
                }
                let cite = |start| {
                    source
                        .cite(page, start..year.span.end)
                        .map_err(|e| e.to_string())
                };
                out.push(Dated {
                    site: cite(left.start)?,
                    date: cite(month.span.start)?,
                    day: date,
                    scores: *scores,
                });
            }
        }
        Ok(out)
    }
}
