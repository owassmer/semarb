//! A quoted column reference into a dated publication. Effective dates order the
//! rows *inside* a given snapshot. They do not establish when that snapshot was
//! observable. Keep the authority, header, row and cell addresses together.
use crate::calendar::Calendar;
use crate::quantity::quantity;
use crate::source_text::{PassageText, SourceText};
use exact::{
    instant::{civil, Date, Offset, Time},
    num::{Cmp, Mag, Q},
};
use std::collections::BTreeMap;
use std::ops::Range;

pub struct Entry {
    pub date: u64,
    pub header: PassageText,
    pub year: PassageText,
    pub row: PassageText,
    pub cell: PassageText,
}

pub struct Columns {
    fields: BTreeMap<String, BTreeMap<u64, Vec<Entry>>>,
}

pub struct Reference<'a> {
    pub occurrence: PassageText,
    entries: &'a BTreeMap<u64, Vec<Entry>>,
}

fn cells(line: &str, base: usize) -> Result<Vec<Range<usize>>, String> {
    if !matches!(line.as_bytes(), [b'|', .., b'|']) || line.split_once("\\|").is_some() {
        return Err("ambiguous column boundary".into());
    }
    let mut start = 1;
    let mut fields = Vec::new();
    for (end, _) in line.char_indices().skip(1).filter(|(_, c)| *c == '|') {
        let s = &line[start..end];
        let a = base + start + s.len() - s.trim_start().len();
        fields.push(a..a + s.trim().len());
        start = end + 1;
    }
    Ok(fields)
}

fn valid_date(year: u64, month: u64, day: u64) -> Result<u64, String> {
    let d = Date {
        year: Mag::from_u64(year),
        month: Mag::from_u64(month),
        day: Mag::from_u64(day),
    };
    civil(&d, &Time::StartOfDay, &Offset::Universal).ok_or("invalid row date")?;
    year.checked_mul(10000)
        .and_then(|n| n.checked_add(month * 100 + day))
        .ok_or_else(|| "date overflow".into())
}

impl Columns {
    /// Year headings, month/day row keys and Markdown tables. Preserve every
    /// named column and every dated occurrence, including same-day revisions.
    pub fn read(source: &SourceText<'_>, calendar: &Calendar) -> Result<Self, String> {
        let mut fields = BTreeMap::<String, BTreeMap<u64, Vec<Entry>>>::new();
        for page in 1..=source.page_count() {
            let text = source.page(page).ok_or("missing page")?;
            let cite = |r| source.cite(page, r).map_err(|e| e.to_string());
            let mut year = None;
            let mut header: Vec<Range<usize>> = Vec::new();
            let mut divider = false;
            let mut have_data = false;
            let mut base = 0;
            for raw in text.split_inclusive('\n') {
                let line = raw.trim_end();
                let start = base;
                base += raw.len();
                if line.as_bytes().first() != Some(&b'|') {
                    if !header.is_empty() && !have_data {
                        return Err("truncated table".into());
                    }
                    header.clear();
                    let marks = line.bytes().take_while(|b| *b == b'#').count();
                    if marks > 0 {
                        let title = line[marks..].trim();
                        year = if !title.is_empty() && title.bytes().all(|b| b.is_ascii_digit()) {
                            Some((
                                title.parse::<u64>().map_err(|_| "year overflow")?,
                                start + line.len() - title.len()..start + line.len(),
                            ))
                        } else {
                            None
                        };
                    }
                    continue;
                }
                let columns = cells(line, start)?;
                if header.is_empty() {
                    if columns.len() < 2 || columns.iter().any(Range::is_empty) {
                        return Err("unnamed field".into());
                    }
                    header = columns;
                    divider = true;
                    have_data = false;
                    continue;
                }
                if columns.len() != header.len() {
                    return Err("column count changed".into());
                }
                if divider {
                    if columns.iter().any(|r| {
                        let mark = text[r.clone()].as_bytes();
                        let inner = match mark {
                            [b':', s @ .., b':'] | [b':', s @ ..] | [s @ .., b':'] => s,
                            plain => plain,
                        };
                        inner.is_empty() || !inner.iter().all(|b| *b == b'-')
                    }) {
                        return Err("invalid header divider".into());
                    }
                    divider = false;
                    continue;
                }
                have_data = true;
                let (yyyy, heading) = year.as_ref().ok_or("table without dated scope")?;
                let written = &text[columns[0].clone()];
                let (month, day) = written.split_once(' ').ok_or("missing date field")?;
                let day = match day.split_once('[') {
                    Some((d, note))
                        if note.split_once("](#").is_some_and(|(label, id)| {
                            !label.is_empty() && matches!(id.as_bytes(), [_, .., b')'])
                        }) =>
                    {
                        d
                    }
                    Some(_) => return Err("unsupported date qualifier".into()),
                    None => day,
                };
                let date = valid_date(
                    *yyyy,
                    *calendar.months.get(month).ok_or("month outside calendar")?,
                    day.parse().map_err(|_| "invalid day")?,
                )?;
                for (field, value) in header.iter().zip(&columns).skip(1) {
                    let entry = Entry {
                        date,
                        header: cite(field.clone())?,
                        year: cite(heading.clone())?,
                        row: cite(start..start + line.len())?,
                        cell: cite(value.clone())?,
                    };
                    fields
                        .entry(text[field.clone()].to_owned())
                        .or_default()
                        .entry(date)
                        .or_default()
                        .push(entry);
                }
            }
            if !header.is_empty() && !have_data {
                return Err("truncated table".into());
            }
        }
        if fields.is_empty() {
            return Err("no dated tables".into());
        }
        Ok(Self { fields })
    }

    pub fn references(
        &self,
        source: &SourceText<'_>,
        span: &PassageText,
    ) -> Result<Vec<Reference<'_>>, String> {
        let raw = source.text_at(span).map_err(|e| e.to_string())?;
        let mut found = Vec::new();
        for (at, quote) in raw.char_indices() {
            let close = match quote {
                '“' => '”',
                '‘' => '’',
                '"' => '"',
                '«' => '»',
                _ => continue,
            };
            let start = at + quote.len_utf8();
            let Some((name, _)) = raw[start..].split_once(close) else {
                continue;
            };
            if let Some(entries) = self.fields.get(name) {
                let occurrence = source
                    .subpassage(span, start..start + name.len())
                    .map_err(|e| e.to_string())?;
                found.push(Reference {
                    occurrence,
                    entries,
                });
            }
        }
        Ok(found)
    }
}

impl Reference<'_> {
    pub fn latest_at(&self, day: u64) -> Result<&[Entry], String> {
        valid_date(day / 10000, day / 100 % 100, day % 100)?;
        let (_, entries) = self
            .entries
            .range(..=day)
            .next_back()
            .ok_or("before first dated observation")?;
        Ok(entries)
    }
}

impl Entry {
    /// Return the cited bounds. Which computation uses them belongs to the governing graph.
    pub fn endpoints(&self, table: &SourceText<'_>) -> Result<(Q, Q), String> {
        let text = table.text_at(&self.cell).map_err(|e| e.to_string())?;
        let mut parses = Vec::new();
        for (i, dash) in text
            .char_indices()
            .filter(|(_, c)| matches!(c, '-' | '–' | '‑'))
        {
            let (Some(a), Some(b)) = (
                quantity(text[..i].trim()),
                quantity(text[i + dash.len_utf8()..].trim()),
            ) else {
                continue;
            };
            if a.compare(&b) != Cmp::Greater {
                parses.push((a, b));
            }
        }
        let [(a, b)] = parses.as_slice() else {
            return Err("missing or ambiguous ordered cell".into());
        };
        Ok((a.clone(), b.clone()))
    }
}
