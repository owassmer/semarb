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
    pub parameters: Bindings,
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
impl Layout {
    /// A repeated table corroborates one obligation. Independent
    /// calendars require an explicit attachment; never zip by position.
    pub(super) fn join(&mut self, other: Self) -> Result<(), String> {
        if !self.dates.is_empty() && !other.dates.is_empty() {
            if self.dates.len() != other.dates.len()
                || self.dates.iter().zip(&other.dates).any(|(a, b)| {
                    a.observation != b.observation
                        || a.payment != b.payment
                        || a.callable != b.callable
                        || a.parameters != b.parameters
                })
            {
                return Err("competing review schedules".into());
            }
        } else if self.dates.is_empty() {
            self.dates = other.dates;
        }
        if let Some(start) = other.start {
            if self.start.replace(start).is_some_and(|x| x != start) {
                return Err("conflicting observation origins".into());
            }
        }
        if !other.names.is_empty() {
            if !self.names.is_empty() && self.names != other.names {
                return Err("competing reference populations".into());
            }
            self.names = other.names;
        }
        for (role, values) in other.levels {
            if self
                .levels
                .insert(role.clone(), values.clone())
                .is_some_and(|v| v != values)
            {
                return Err(format!("conflicting {role} rows"));
            }
        }
        self.evidence.extend(other.evidence);
        self.covered.extend(other.covered);
        self.roles.extend(other.roles);
        Ok(())
    }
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
fn single_day(rows: &[Row<'_>], role: &str, c: &Calendar) -> Result<Day, String> {
    let mut dates = BTreeSet::new();
    for row in rows.iter().filter(|r| r.first(role)) {
        dates.extend(row.days(c)?);
    }
    if dates.len() != 1 {
        return Err(format!("no unique {role}"));
    }
    dates.pop_first().ok_or_else(|| "empty date".into())
}
fn date_table(
    all: &[Row<'_>],
    index: usize,
    chart: &Forest<'_>,
    layout: &mut Layout,
) -> Result<(), String> {
    let rows = &all[index + 1..];
    let c = Calendar::english();
    let marks = layout.roles.contains("observe") && layout.roles.contains("settle");
    let before = layout.roles.contains("except-final");
    let dated = all[index].has("call-column");
    let mechanisms = [marks, before, dated].into_iter().filter(|x| *x).count();
    if mechanisms > 1 || mechanisms == 0 && layout.roles.contains("redemption") {
        return Err("unresolved call-date convention".into());
    }
    let mut lower = None;
    for row in all.iter().filter(|r| r.has("except-final")) {
        if row.has("inclusive") && row.has("ordinal-end") {
            let ds = row.days(&c)?;
            let [first] = ds.as_slice() else {
                return Err("ambiguous first call date".into());
            };
            let word = row
                .after("inclusive")
                .next()
                .and_then(|s| s.split_whitespace().next())
                .ok_or("no ordinal")?;
            if lower.replace((*first, word)).is_some() {
                return Err("multiple first call dates".into());
            }
            layout.evidence.push(
                chart
                    .source
                    .cite(chart.page, row.start..row.end)
                    .map_err(|e| e.to_string())?,
            );
        } else if !row.has("until-final") {
            return Err("unconsumed call schedule qualification".into());
        }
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
        let mut parameters = Bindings::new();
        let due_only = dated && row.first("inapplicable") && layout.roles.contains("payment-only");
        let last_observation = dated
            && row.roles.get("inapplicable").is_some_and(|spans| {
                spans.iter().any(|r| {
                    r.end == row.end
                        && row.raw[..r.start - row.start]
                            .rsplit_once('|')
                            .is_some_and(|(_, space)| space.trim().is_empty())
                })
            })
            && days.len() == 2
            && days[0] == single_day(all, "valuation", &c)?
            && days[1] == single_day(all, "redemption-date", &c)?;
        let skip = due_only || last_observation;
        let (observation, payment) = match days.as_slice() {
            [a, b] if !due_only => (*a, *b),
            [due]
                if due_only
                    && row.roles["inapplicable"].len() == 2
                    && *due == single_day(all, "redemption-date", &c)? =>
            {
                (single_day(all, "valuation", &c)?, *due)
            }
            _ => return Err(format!("incomplete date row at {}", row.start)),
        };
        if dated && !skip {
            let field = row
                .raw
                .rsplit_once('|')
                .ok_or("missing dated column")?
                .1
                .trim();
            let (value, "") = field
                .split_once('%')
                .ok_or("non-percentage call threshold")?
            else {
                return Err("ambiguous threshold unit".into());
            };
            let ratio = quantity(value)
                .ok_or("non-numeric threshold")?
                .mul(&quantity("0.01").expect("percent"));
            parameters.insert("call-level".into(), ratio);
        }
        let last = row.has("last") || skip;
        let obs = row.raw.split('|').any(|cell| cell.trim() == "*");
        let pay = row.raw.split('|').any(|cell| cell.trim() == "**");
        if obs != pay
            || (obs && !marks)
            || last != (row.has("due") || skip)
            || observation > payment
            || layout
                .dates
                .last()
                .is_some_and(|d| d.observation >= observation)
        {
            return Err(format!("inconsistent schedule at {}", row.start));
        }
        layout.dates.push(Review {
            observation,
            payment,
            parameters,
            callable: obs
                || (before || dated) && !last && lower.is_none_or(|(from, _)| observation >= from),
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
    if let Some((day, word)) = lower {
        let idx = layout
            .dates
            .iter()
            .position(|r| r.observation == day && r.callable)
            .ok_or("first call absent from schedule")?;
        let n = super::ordinal::english(word).ok_or("unbound call ordinal")?;
        if idx + 1 != n {
            return Err("ordinal and calendar date disagree".into());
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
                let values = if row.after("population").all(str::is_empty) {
                    rows.get(i + 1).ok_or("empty reference declaration")?
                } else {
                    row
                };
                if values.start != row.start {
                    layout.evidence.push(cite(values)?);
                }
                for text in values.after("symbol") {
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
                if row.first(k) && row.has("for") {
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
            if row.has("calendar") || row.has("call-column") {
                if !layout.dates.is_empty() {
                    return Err("separate calendars need explicit scopes".into());
                }
                date_table(&rows, i, self, &mut layout)?;
            }
        }
        for (k, v) in &layout.levels {
            if !layout.names.is_empty() && v.keys().ne(layout.names.iter()) {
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
