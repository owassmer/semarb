//! Align dated changes to station reports. A public report may bear on
//! another party's contract without amending that party's declaration.
use super::{Entry, Role};
use crate::{
    align::{tokens, Example, Head},
    calendar::Calendar,
    combination::authority::Day,
    quantity::quantity,
};
use serde_json::Value;
use std::{ops::Range, sync::OnceLock};
use view::release::{Bulletin, Series};

fn field<'a>(v: &'a Value, k: &str) -> Result<&'a str, String> {
    v[k].as_str().ok_or_else(|| format!("missing schema {k}"))
}
fn span(b: &Bulletin, x: &str) -> Result<Range<usize>, String> {
    let offset = x
        .as_ptr()
        .addr()
        .checked_sub(b.text.as_ptr().addr())
        .ok_or("nonlocal citation")?;
    if b.text.get(offset..offset + x.len()) != Some(x) {
        return Err("foreign bulletin citation".into());
    }
    Ok(offset..offset + x.len())
}
fn date(month: &str, day: &str, year: &str) -> Result<String, String> {
    static MONTHS: OnceLock<Calendar> = OnceLock::new();
    let cal = MONTHS.get_or_init(Calendar::english);
    let m = cal
        .months
        .iter()
        .find_map(|(k, n)| k.eq_ignore_ascii_case(month).then_some(*n))
        .ok_or("invalid month")?;
    let y = year.parse().map_err(|_| "invalid year")?;
    let d = day.parse().map_err(|_| "invalid day")?;
    let [y, m, d] = Day::new(y, m, d)?.fields();
    Ok(format!("{y:04}-{m:02}-{d:02}"))
}
fn mark<'a>(text: &'a str, tag: &str) -> Result<&'a str, String> {
    let values = text
        .lines()
        .filter_map(|l| l.split_once(':'))
        .filter(|(k, _)| k.trim() == tag)
        .map(|(_, v)| v.trim());
    let mut chosen = None;
    for v in values {
        if v.is_empty() || chosen.is_some_and(|x| v != x) {
            return Err(format!("conflicting {tag}"));
        }
        chosen = Some(v);
    }
    chosen.ok_or_else(|| format!("unbound {tag}"))
}
struct Route<'a> {
    b: &'a Bulletin,
    spec: &'a Value,
    party: &'a str,
    subject: &'a str,
}
impl Route<'_> {
    fn series(&self, axis: &Value, period: &str) -> Result<Series, String> {
        Ok(Series {
            party: self.party.into(),
            subject: self.subject.into(),
            period: period.into(),
            quantity: axis[0].as_str().ok_or("quantity")?.into(),
            unit: axis[1].as_str().ok_or("unit")?.into(),
        })
    }
    fn add(
        &self,
        out: &mut Vec<Entry>,
        series: Series,
        role: Role,
        literal: &str,
        sites: &[&str],
    ) -> Result<(), String> {
        let b = self.b;
        let value = quantity(literal);
        if value.is_none() && !self.symbolic(literal) {
            return Err("unrecognized measurement code".into());
        }
        let mut evidence = Vec::new();
        for site in sites {
            evidence.push(b.cite(span(b, site)?)?);
        }
        let site = b.cite(span(b, literal)?)?;
        out.push(Entry {
            series,
            role,
            value,
            literal: literal.into(),
            site,
            evidence,
            office: b.office.clone(),
            issued: b.issued.clone(),
            seq: b.seq,
        });
        Ok(())
    }
    fn table(&self, out: &mut Vec<Entry>) -> Result<(), String> {
        let spec = self.spec;
        let text = &self.b.text;
        let m = mark(text, field(spec, "month")?)?;
        let y = mark(text, field(spec, "year")?)?;
        let station = mark(text, field(spec, "subject")?)?;
        let marker = field(spec, "day")?;
        let units = field(spec, "units")?;
        let unit_row = text
            .lines()
            .map(str::trim)
            .find(|l| l.get(..units.len()) == Some(units))
            .ok_or("measurement units not in table")?;
        let mut lines = text.lines();
        // Labels can recur under different grouped headers: e.g. MIN
        // temperature and MIN sunshine. Require the published field code
        // and the leaf name together. Day numbers are not field codes.
        let code = field(&spec["fields"], marker)?;
        let codes = lines
            .find(|l| l.split_whitespace().next() == Some(code))
            .ok_or("missing field numbers")?;
        let header = lines
            .find(|l| l.split_whitespace().next() == Some(marker))
            .ok_or("missing day column")?;
        let columns = header
            .split_whitespace()
            .enumerate()
            .filter_map(|(i, w)| {
                let number = codes.split_whitespace().nth(i)?;
                if spec["fields"][w] != number {
                    return None;
                }
                spec["column"].get(w).map(|axis| (i, w, number, axis))
            })
            .collect::<Vec<_>>();
        if columns.len() != spec["column"].as_object().ok_or("no fields")?.len() {
            return Err("ambiguous measurement columns".into());
        }
        let mut seen = std::collections::BTreeSet::new();
        for line in lines.map(str::trim).filter(|l| !l.is_empty()) {
            if line.bytes().all(|x| x == b'=') {
                if seen.is_empty() {
                    continue;
                }
                break;
            }
            let row: Vec<_> = line.split_whitespace().collect();
            let day = row[0];
            if !day.bytes().all(|b| b.is_ascii_digit()) {
                return Err("unconsumed daily row".into());
            }
            let period = date(m, day, y)?;
            if !seen.insert(period.clone()) {
                return Err("duplicate observation date".into());
            }
            for &(i, w, code, axis) in &columns {
                let raw = *row.get(i).ok_or("truncated daily row")?;
                self.add(
                    out,
                    self.series(axis, &period)?,
                    Role::Table,
                    raw,
                    &[station, m, y, day, unit_row, code, w],
                )?;
            }
        }
        if seen.is_empty() {
            return Err("no dated rows".into());
        }
        Ok(())
    }
    fn symbolic(&self, raw: &str) -> bool {
        self.spec["symbols"]
            .as_array()
            .is_some_and(|vs| vs.iter().any(|v| v == raw))
    }
    fn summary(&self, out: &mut Vec<Entry>) -> Result<(), String> {
        let spec = self.spec;
        let raw = &self.b.text;
        let title = field(spec, "title")?;
        let basis = field(spec, "basis")?;
        let unit = field(spec, "units")?;
        let mut lines = raw.lines().map(str::trim);
        let Some((site, tail)) = lines.find_map(|s| s.split_once(title)) else {
            return Err("missing summary title".into());
        };
        let fields: Vec<_> = tail.split_whitespace().collect();
        let [m, d, y, ..] = fields.as_slice() else {
            return Err("summary date".into());
        };
        let year = y.split('.').next().ok_or("summary year")?;
        let period = date(m, d, year)?;
        let units = lines.find(|s| *s == unit).ok_or("missing daily units")?;
        let row = lines
            .find(|s| !s.is_empty())
            .ok_or("daily observation basis")?;
        // An intraday update is not the completed day. Its record remains in
        // the public lineage and cannot displace the complete measurement.
        if row != basis {
            return Ok(());
        }
        let mut seen = std::collections::BTreeSet::new();
        for line in lines.take_while(|l| !l.is_empty()) {
            let mut cols = line.split_whitespace();
            let Some(key) = cols.next() else { continue };
            let Some(axis) = spec["column"].get(key) else {
                continue;
            };
            if !seen.insert(key) {
                return Err("duplicate measurement row".into());
            }
            let value = cols.next().ok_or("absent daily value")?;
            let mut literal = value;
            for flag in spec["flags"].as_array().ok_or("no flag syntax")? {
                if let Some((n, "")) = value.rsplit_once(flag.as_str().ok_or("invalid flag")?) {
                    literal = n;
                }
            }
            self.add(
                out,
                self.series(axis, &period)?,
                Role::Daily,
                literal,
                &[site, m, d, year, units, row, key, value],
            )?;
        }
        if seen.len() != spec["column"].as_object().ok_or("no daily measures")?.len() {
            return Err("incomplete measurement inventory".into());
        }
        Ok(())
    }
    fn notice(&self, out: &mut Vec<Entry>) -> Result<(), String> {
        // A new record and the old all-time record it beats are NOT a
        // correction pair. Train on all numbers including dates and records.
        static HEAD: OnceLock<Head<3>> = OnceLock::new();
        let head = HEAD.get_or_init(|| {
            let rows: Vec<Value> = include_str!("../../../training/revisions.jsonl")
                .lines()
                .map(|l| serde_json::from_str(l).expect("archived revision alignment"))
                .collect();
            let samples = rows
                .iter()
                .map(|r| {
                    let body = r["text"].as_str().expect("bulletin");
                    let marks: Vec<(usize, usize, usize)> =
                        serde_json::from_value(r["marks"].clone()).expect("numeric addresses");
                    Example {
                        question: "",
                        body,
                        marks: marks.into_iter().map(|(i, j, role)| (i..j, role)).collect(),
                    }
                })
                .collect::<Vec<_>>();
            Head::fit_scoped(&samples, true, false, 300).expect("revision alignment")
        });
        let raw = self.b.text.as_str();
        let chart = head.read("", raw);
        let mut prior = vec![];
        let mut corrected = vec![];
        for (i, [none, old, new]) in chart.sites {
            let site = chart.tokens[i].span.clone();
            if old > none && old > new {
                prior.push(site);
            } else if new > none && new > old {
                corrected.push(site);
            }
        }
        if prior.is_empty() && corrected.is_empty() {
            return Ok(());
        }
        let ([old], [new]) = (prior.as_slice(), corrected.as_slice()) else {
            return Err("unpaired or ambiguous revision roles".into());
        };
        let old_literal = &raw[old.clone()];
        let new_literal = &raw[new.clone()];
        let before = quantity(old_literal).ok_or("non-numeric retraction")?;
        let after = quantity(new_literal).ok_or("non-numeric correction")?;
        if before == after {
            return Err("no numeric revision".into());
        }
        // Local publication time in the header is not a valid date for
        // the assertion. Look for its own dated subject attachment.
        let at = chart.tokens.partition_point(|t| t.span.start < new.end);
        let attached = &chart.tokens[at..];
        let end = match attached
            .iter()
            .position(|t| matches!(&raw[t.span.clone()], "." | "!" | ";"))
        {
            Some(i) => i,
            None => attached.len(),
        };
        let Some((period, day)) = dated(raw, &attached[..end])? else {
            return Err("no unique corrected date".into());
        };
        let mut found = None;
        for role in self.spec["roles"].as_array().ok_or("missing roles")? {
            let measure = role[0].as_str().ok_or("missing measured field")?;
            let words = tokens(measure);
            if words.is_empty() {
                return Err("empty measured field".into());
            }
            for run in chart.tokens.windows(words.len()) {
                if run.iter().zip(&words).all(|(t, u)| {
                    raw[t.span.clone()].eq_ignore_ascii_case(&measure[u.span.clone()])
                }) {
                    let axis = serde_json::json!([role[1], role[2]]);
                    let key = self.series(&axis, &period)?;
                    if found.as_ref().is_some_and(|(s, _)| s != &key) {
                        return Err("competing measured fields in revision".into());
                    }
                    found = Some((key, &raw[run[0].span.start..run[run.len() - 1].span.end]));
                }
            }
        }
        let (series, method) = found.ok_or("uncited revised measurement")?;
        self.add(
            out,
            series,
            Role::Correction { before },
            new_literal,
            &[old_literal, method, day],
        )
    }
}
fn dated<'a>(s: &'a str, ts: &[crate::align::Token]) -> Result<Option<(String, &'a str)>, String> {
    let mut seen = None;
    for (i, m) in ts.iter().enumerate() {
        let Some(d) = ts.get(i + 1).filter(|t| t.numeric) else {
            continue;
        };
        let mut j = i + 2;
        if let Some(t) = ts.get(j) {
            if matches!(
                s[t.span.clone()].to_ascii_lowercase().as_str(),
                "st" | "nd" | "rd" | "th"
            ) {
                j += 1;
            }
        }
        if ts.get(j).is_some_and(|t| &s[t.span.clone()] == ",") {
            j += 1;
        }
        let Some(y) = ts.get(j).filter(|t| t.numeric && t.span.len() == 4) else {
            continue;
        };
        let Ok(day) = date(&s[m.span.clone()], &s[d.span.clone()], &s[y.span.clone()]) else {
            continue;
        };
        if seen.as_ref().is_some_and(|(k, _)| k != &day) {
            return Err("ambiguous corrected date".into());
        }
        seen = Some((day, &s[m.span.start..y.span.end]));
    }
    Ok(seen)
}

pub(super) fn extract(b: &Bulletin) -> Result<Vec<Entry>, String> {
    static PROFILE: OnceLock<Value> = OnceLock::new();
    let profile = PROFILE.get_or_init(|| {
        serde_json::from_str(include_str!("../../../training/comparables.json"))
            .expect("publication schemas")
    });
    let mut entries = vec![];
    for kind in ["tables", "summaries", "notices"] {
        for spec in profile[kind].as_array().ok_or("no layouts")? {
            let product = field(spec, "product")?;
            let signature = field(spec, "heading")?;
            if b.product.get(..product.len()) != Some(product)
                || b.heading.get(..signature.len()) != Some(signature)
            {
                continue;
            }
            let subject = &b.product[product.len()..];
            if subject.is_empty() {
                return Err("no publication subject".into());
            }
            let r = Route {
                b,
                spec,
                party: field(profile, "party")?,
                subject,
            };
            match kind {
                "tables" => r.table(&mut entries)?,
                "summaries" => r.summary(&mut entries)?,
                "notices" => r.notice(&mut entries)?,
                _ => unreachable!(),
            }
        }
    }
    Ok(entries)
}
