//! Read the inventory independently of successful numerical derivations.
//! Sites are learned from aligned source spans. Rows bind observations to
//! payment dates and markers to the footnotes that give them force.
use super::{Bindings, Forest, Terms};
use crate::{
    align::tokens, calendar::Calendar, combination::authority::Day, quantity::quantity,
    source_text::PassageText,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

#[derive(Clone)]
pub struct Review {
    pub observation: Day,
    pub payment: Day,
    pub callable: bool,
    pub evidence: PassageText,
}
#[derive(Clone, Default)]
pub struct Layout {
    pub dates: Vec<Review>,
    pub start: Option<Day>,
    pub names: BTreeSet<String>,
    /// Absolute amounts by field and subject. Never replace these with
    /// indicative percentages: each component may round differently.
    pub levels: BTreeMap<String, Bindings>,
    pub evidence: Vec<PassageText>,
    pub roles: BTreeSet<String>,
    pub covered: Vec<PassageText>,
}
struct Row<'s> {
    raw: &'s str,
    start: usize,
    end: usize,
    roles: BTreeMap<String, Vec<Range<usize>>>,
}
impl Row<'_> {
    fn has(&self, k: &str) -> bool {
        self.roles.contains_key(k)
    }
    fn first(&self, k: &str) -> bool {
        self.roles.get(k).is_some_and(|v| v[0].start == self.start)
    }
    fn after<'a>(&'a self, k: &str) -> impl Iterator<Item = &'a str> {
        self.roles
            .get(k)
            .into_iter()
            .flatten()
            .map(|r| self.raw[r.end - self.start..].trim_start())
    }
    fn days(&self, c: &Calendar) -> Result<Vec<Day>, String> {
        let mut days = vec![];
        for w in tokens(self.raw).windows(4) {
            let s = |i: usize| &self.raw[w[i].span.clone()];
            if let Some(&m) = c.months.get(s(0)) {
                if w[1].numeric && s(2) == "," && w[3].numeric {
                    days.push(Day::new(
                        s(3).parse().map_err(|_| "invalid year")?,
                        m,
                        s(1).parse().map_err(|_| "invalid day")?,
                    )?);
                }
            }
        }
        Ok(days)
    }
}
fn date_table(rows: &[Row<'_>], chart: &Forest<'_>, layout: &mut Layout) -> Result<(), String> {
    let c = Calendar::english();
    let marks = layout.roles.contains("observe") && layout.roles.contains("settle");
    let before = layout.roles.contains("until-final");
    if marks && before || !marks && !before && layout.roles.contains("redemption") {
        return Err("unresolved call-date convention".into());
    }
    let mut complete = false;
    for row in rows {
        let days = row.days(&c)?;
        if days.is_empty()
            && !row.raw.split_whitespace().any(|x| c.months.contains_key(x))
            && !row.raw.split('|').any(|v| v.trim() == "*")
        {
            continue;
        }
        let [observation, payment] = days.as_slice() else {
            return Err(format!("incomplete date row at {}", row.start));
        };
        let last = row.has("last");
        let obs = row.raw.split('|').any(|cell| cell.trim() == "*");
        let pay = row.raw.split('|').any(|cell| cell.trim() == "**");
        if obs != pay
            || (obs && !marks)
            || last != row.has("due")
            || observation > payment
            || layout
                .dates
                .last()
                .is_some_and(|d| d.observation >= *observation)
        {
            return Err(format!("inconsistent schedule at {}", row.start));
        }
        layout.dates.push(Review {
            observation: *observation,
            payment: *payment,
            callable: obs || before && !last,
            evidence: chart
                .source
                .cite(chart.page, row.start..row.end)
                .map_err(|e| e.to_string())?,
        });
        if last {
            complete = true;
            break;
        }
    }
    if !complete {
        return Err("no terminal date pair".into());
    }
    Ok(())
}
fn values(row: &Row<'_>) -> Result<Bindings, String> {
    let mut out = Bindings::new();
    let items = tokens(row.raw);
    for r in row.roles.get("for").into_iter().flatten() {
        if row.raw[..r.start - row.start].split_once('%').is_some() {
            break;
        }
        let at = items.partition_point(|t| t.span.start + row.start < r.start);
        let after = items.partition_point(|t| t.span.start + row.start < r.end);
        if at == 0 || after >= items.len() || !items[at - 1].numeric {
            return Err("unpaired subject".into());
        }
        let name = &row.raw[items[after].span.clone()];
        let v = quantity(&row.raw[items[at - 1].span.clone()]).ok_or("invalid fixing level")?;
        if out.insert(name.to_owned(), v).is_some() {
            return Err("duplicate subject".into());
        }
    }
    Ok(out)
}
fn columns(row: &Row<'_>, layout: &mut Layout) -> Result<(), String> {
    let cells = row.raw.split('|').map(str::trim).collect::<Vec<_>>();
    let [name, initial, threshold, shares] = cells.as_slice() else {
        return Err("column count changed".into());
    };
    if name.is_empty() {
        return Err("empty underlying".into());
    }
    layout.names.insert(name.to_string());
    for (k, v) in [
        ("initial", initial),
        ("loss", threshold),
        ("income", threshold),
        ("shares", shares),
    ] {
        let a: Vec<_> = tokens(v).into_iter().filter(|t| t.numeric).collect();
        if a.len() != 1 {
            return Err("ambiguous scalar in table".into());
        }
        let q = quantity(&v[a[0].span.clone()]).ok_or("invalid table scalar")?;
        layout
            .levels
            .entry(k.into())
            .or_default()
            .insert(name.to_string(), q);
    }
    Ok(())
}
impl Forest<'_> {
    pub(super) fn layout(&self, t: &Terms) -> Result<Layout, String> {
        let raw = self.source.page(self.page).ok_or("missing layer")?;
        let mut rows = vec![];
        let mut offset = 0;
        for line in raw.split_inclusive('\n') {
            let start = offset + line.len() - line.trim_start().len();
            offset += line.len();
            if !line.trim().is_empty() {
                rows.push(Row {
                    raw: line.trim(),
                    start,
                    end: start + line.trim().len(),
                    roles: BTreeMap::new(),
                });
            }
        }
        let mut layout = Layout::default();
        for (key, &id) in &self.index {
            let Some(("site", role)) = key.kind.split_once(':') else {
                continue;
            };
            let span = self.span(id);
            let i = rows.partition_point(|r| r.end <= span.start);
            let row = &mut rows[i];
            if span.end > row.end {
                continue;
            }
            layout.roles.insert(role.to_owned());
            row.roles.entry(role.to_owned()).or_default().push(span);
            layout.evidence.push(self.cite(id)?);
        }
        let cite = |row: &Row<'_>| {
            self.source
                .cite(self.page, row.start..row.end)
                .map_err(|e| e.to_string())
        };
        for (i, row) in rows.iter().enumerate() {
            if row.first("start") && layout.roles.contains("window") {
                let days = row.days(&Calendar::english())?;
                let [day] = days.as_slice() else {
                    return Err("no unique observation origin".into());
                };
                if layout
                    .start
                    .replace(*day)
                    .is_some_and(|previous| previous != *day)
                {
                    return Err("conflicting observation origins".into());
                }
                layout.evidence.push(cite(row)?);
            }
            if row.first("population") {
                for text in row.after("symbol") {
                    let name = text.split_once(')').ok_or("unclosed reference")?.0.trim();
                    if name.is_empty() || !layout.names.insert(name.to_owned()) {
                        return Err("ambiguous population".into());
                    }
                }
                layout.evidence.push(cite(row)?);
            }
            if row.has("initial-column") && row.has("shared-column") && row.has("shares-column") {
                let data = rows.get(i + 1).ok_or("empty delivery table")?;
                columns(data, &mut layout)?;
                layout.evidence.push(cite(data)?);
            }
            for k in ["initial", "call", "income", "loss"] {
                if !layout.names.is_empty() && row.first(k) && row.has("for") {
                    let levels = values(row)?;
                    if layout
                        .levels
                        .insert(k.into(), levels.clone())
                        .is_some_and(|old| old != levels)
                    {
                        return Err(format!("conflicting {k} rows"));
                    }
                    layout.evidence.push(cite(row)?);
                }
            }
            if row.has("calendar") {
                if !layout.dates.is_empty() {
                    return Err("separate calendars need explicit scopes".into());
                }
                date_table(&rows[i + 1..], self, &mut layout)?;
            }
        }
        for (k, v) in &layout.levels {
            if v.keys().ne(layout.names.iter()) {
                return Err(format!("{k} does not cover underlying population"));
            }
        }
        // Independently walk the actual list, including antecedents that
        // yielded no parse. A complete real line of amounts alone is useless.
        for (i, row) in rows.iter().enumerate() {
            if !row.first("maturity")
                || !rows
                    .get(i + 1)
                    .is_some_and(|r| r.first("survival") || r.has("payment-heading"))
            {
                continue;
            }
            let sites = |kind: &str, at: usize| {
                t.sites.iter().any(|s| {
                    s.page == self.page && s.kind == kind && s.span.start <= at && s.span.end > at
                })
            };
            if !sites("heading", rows[i + 1].start) {
                return Err("unread enclosing condition".into());
            }
            let mut end = rows[i + 1].end;
            let mut children = 0;
            for r in &rows[i + 2..] {
                if r.has("calendar")
                    || r.first("initial")
                    || r.first("maturity")
                    || r.raw.split_once(':').is_some_and(|(name, _)| {
                        !r.has("conditional")
                            && name
                                .split_whitespace()
                                .all(|v| v.chars().all(char::is_alphabetic))
                    })
                {
                    break;
                }
                if r.first("bullet")
                    || r.first("conditional")
                        && r.raw
                            .rsplit_once(':')
                            .is_some_and(|(_, tail)| tail.is_empty())
                {
                    let clause = r
                        .roles
                        .get("conditional")
                        .and_then(|a| a.first())
                        .ok_or("unread list member")?;
                    if !["award", "exception", "scope", "delivery"]
                        .iter()
                        .any(|k| sites(k, clause.start))
                    {
                        return Err(format!("unconsumed branch at {}", clause.start));
                    }
                    children += 1;
                }
                for token in tokens(r.raw)
                    .iter()
                    .filter(|t| &r.raw[t.span.clone()] == "$")
                {
                    if !["award", "exception", "delivery", "supplement", "floor"]
                        .iter()
                        .any(|k| sites(k, r.start + token.span.start))
                    {
                        return Err(format!(
                            "unassigned amount at {}",
                            r.start + token.span.start
                        ));
                    }
                }
                end = r.end;
            }
            if children == 0 {
                return Err("empty obligation cover".into());
            }
            layout.covered.push(
                self.source
                    .cite(self.page, row.start..end)
                    .map_err(|e| e.to_string())?,
            );
        }
        Ok(layout)
    }
}
