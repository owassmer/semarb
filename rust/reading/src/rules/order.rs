//! A narrow textual cross-check on an independently declared order. Each
//! production has verbatim source witnesses, not whole clause graphs. These
//! observations neither label absent spans nor constrain the neural reader.
use super::{Clause, Comparison};
use crate::{align::tokens, quantity::quantity};
use exact::num::{Cmp, Q};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    sync::OnceLock,
};

#[derive(Default)]
struct Orders {
    frames: BTreeSet<(String, String)>,
    infixes: BTreeMap<Vec<String>, Comparison>,
    intervals: BTreeSet<Vec<String>>,
    before: BTreeSet<String>,
    postfix: BTreeMap<Vec<String>, Comparison>,
    separators: BTreeSet<String>,
    units: BTreeSet<String>,
    joints: BTreeSet<String>,
    // Gaps flanking the slots of a repeated measurement. A new series,
    // publisher or instant can instantiate the same production.
    repeats: BTreeSet<(String, String, String, String, String)>,
    differences: BTreeSet<String>,
}
fn words(s: &str) -> Vec<String> {
    tokens(s)
        .iter()
        .map(|t| s[t.span.clone()].to_lowercase())
        .collect()
}
fn orders() -> &'static Orders {
    static ORDERS: OnceLock<Orders> = OnceLock::new();
    ORDERS.get_or_init(|| {
        Orders::read(include_str!("ordinal.jsonl")).expect("published order witnesses")
    })
}
impl Orders {
    fn read(witnesses: &str) -> Result<Self, String> {
        let mut table = Self::default();
        for line in witnesses.lines() {
            let r: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
            let sites: Vec<(usize, String)> =
                serde_json::from_value(r["sites"].clone()).map_err(|e| e.to_string())?;
            let mut end = 0;
            for (at, quote) in &sites {
                if *at < end {
                    return Err("overlapping order witnesses".into());
                }
                end = at
                    .checked_add(quote.len())
                    .ok_or("overflowing witness address")?;
            }
            match (r["production"].as_str(), sites.as_slice()) {
                (Some("infix" | "postfix"), [(_, operator)]) => {
                    // Truth on the ordered domain: below / equal / above.
                    let comparison = match r["cells"].as_str() {
                        Some("001") => Comparison::Greater,
                        Some("011") => Comparison::AtLeast,
                        Some("100") => Comparison::Less,
                        Some("110") => Comparison::AtMost,
                        _ => return Err("not a ray".into()),
                    };
                    let index = if r["production"] == "infix" {
                        &mut table.infixes
                    } else {
                        &mut table.postfix
                    };
                    let key = words(operator);
                    if key.is_empty()
                        || index
                            .insert(key, comparison)
                            .is_some_and(|prior| prior != comparison)
                    {
                        return Err("empty or conflicting comparison".into());
                    }
                }
                (Some("range"), [(_, op)]) => {
                    table.intervals.insert(words(op));
                }
                (Some("endpoints"), [(_, range)]) => {
                    let numbers: Vec<_> = tokens(range).into_iter().filter(|t| t.numeric).collect();
                    let [a, b] = numbers.as_slice() else {
                        return Err("ambiguous endpoint witness".into());
                    };
                    table
                        .separators
                        .insert(range[a.span.end..b.span.start].trim().to_owned());
                }
                (Some("unit"), [(_, unit)]) => {
                    table.units.insert(unit.trim().to_owned());
                }
                (Some("conditional"), [(_, head), (_, tail)]) => {
                    table.frames.insert((head.clone(), tail.clone()));
                }
                (Some("prefix"), [(_, prefix)]) => {
                    table.before.insert(prefix.clone());
                }
                (Some("conjunction"), [(_, op)]) => {
                    table.joints.insert(op.clone());
                }
                (Some("difference"), [(_, op)]) => {
                    table.differences.insert(op.clone());
                }
                (Some("paired"), [(_, start), (_, a), (_, b), (_, c), (_, end)]) => {
                    table.repeats.insert((
                        start.clone(),
                        a.clone(),
                        b.clone(),
                        c.clone(),
                        end.clone(),
                    ));
                }
                _ => return Err("malformed order witness".into()),
            }
        }
        // Align punctuation independently of the consequence. A connective
        // can carry the boundary without a comma only where another attested
        // frame shares the entire consequence after that connective.
        let attested = std::mem::take(&mut table.frames);
        for (head, tail) in &attested {
            let mut endings = vec![tail.as_str()];
            if let Some(("", rest)) = tail.split_once(',') {
                if let Some((_, clause)) = rest.trim_start().split_once(char::is_whitespace) {
                    if attested.contains(&(head.clone(), format!(", {clause}"))) {
                        endings.push(rest);
                    }
                }
            }
            for opening in [head.clone(), format!("{head},")] {
                for ending in &endings {
                    table.frames.insert((opening.clone(), (*ending).to_owned()));
                    if let Some((body, "")) = ending.rsplit_once('.') {
                        table.frames.insert((opening.clone(), body.to_owned()));
                    }
                }
            }
        }
        if table.frames.is_empty() {
            return Err("no conditional frame".into());
        }
        Ok(table)
    }
}

pub(crate) struct Limit {
    pub value: Q,
    pub span: Range<usize>,
    pub order: Option<Comparison>,
}
pub(crate) struct Reading<'a> {
    pub predicate: Range<usize>,
    pub subject: &'a str,
    pub unit: &'a str,
    pub suffix: &'a str,
    pub limits: Vec<Limit>,
    pub relative: Option<(Comparison, &'a str)>,
}
/// A production with a single free constituent between two verbatim gaps.
/// All three spans must tile the whole parent on character boundaries.
pub(crate) fn slot<'a>(parent: &'a str, left: &str, right: &str) -> Option<&'a str> {
    let stop = parent.len().checked_sub(right.len())?;
    if parent.get(..left.len())? != left || parent.get(stop..)? != right {
        return None;
    }
    parent.get(left.len()..stop)
}
impl Reading<'_> {
    pub fn difference(&self) -> Option<(&str, &str)> {
        orders()
            .differences
            .iter()
            .filter_map(|op| {
                let name = slot(self.subject, "", op)?;
                let subject = name.trim_end();
                if name == subject {
                    return None;
                }
                (!subject.is_empty()).then_some((subject, op.as_str()))
            })
            .max_by_key(|(_, op)| op.len())
    }
}

pub(crate) fn read_inside(text: &str, range: Range<usize>) -> Option<Reading<'_>> {
    let model = orders();
    let q = &text[range.clone()];
    let ts = tokens(q);
    let forms: Vec<_> = ts
        .iter()
        .map(|t| q[t.span.clone()].to_lowercase())
        .collect();
    let mut limits: Vec<Limit> = vec![];
    let mut subject = "";
    let mut unit = "";
    let mut end = 0;
    for (i, t) in ts.iter().enumerate().skip(1) {
        if t.numeric && t.span.start >= end {
            if let Some((op, cmp)) = model
                .postfix
                .iter()
                .filter(|(op, _)| forms.get(i + 1..i + 1 + op.len()) == Some(op.as_slice()))
                .max_by_key(|(op, _)| op.len())
            {
                if !limits.is_empty() {
                    return None;
                }
                subject = q[..t.span.start].trim_end();
                end = ts[i + op.len()].span.end;
                limits.push(Limit {
                    value: quantity(&q[t.span.clone()])?,
                    span: range.start + t.span.start..range.start + t.span.end,
                    order: Some(*cmp),
                });
                continue;
            }
        }
        let op = model
            .infixes
            .iter()
            .map(|(s, c)| (s, Some(*c)))
            .chain(model.intervals.iter().map(|s| (s, None)))
            .filter(|(s, _)| forms.get(i..i + s.len()) == Some(s.as_slice()))
            .max_by_key(|(s, _)| s.len());
        let Some((op, cmp)) = op else { continue };
        let after = ts[i + op.len() - 1].span.end;
        let rest = &q[after..];
        let Some(k) = ts[i + op.len()..]
            .iter()
            .position(|x| x.numeric)
            .map(|j| i + op.len() + j)
        else {
            continue;
        };
        let prefix = q[after..ts[k].span.start].trim();
        if !model.units.contains(prefix) {
            if let Some(c) = cmp {
                for (head, wp, ps, sd, join) in &model.repeats {
                    let Some(left) = slot(&q[..t.span.start], "", join) else {
                        continue;
                    };
                    let right = rest.trim_start();
                    let recognized = |s: &str| -> Option<()> {
                        let (w, p) = slot(s, head, "")?.split_once(wp)?;
                        let (p, s) = p.split_once(ps)?;
                        let (s, d) = s.split_once(sd)?;
                        [w, p, s, d]
                            .iter()
                            .all(|v| !v.trim().is_empty())
                            .then_some(())
                    };
                    if recognized(left).is_some()
                        && recognized(right).is_some()
                        && limits.is_empty()
                    {
                        return Some(Reading {
                            predicate: range,
                            subject: left,
                            unit: "",
                            suffix: "",
                            limits,
                            relative: Some((c, right)),
                        });
                    }
                }
            }
            continue;
        }
        if t.span.start < end {
            continue;
        }
        if limits.is_empty() {
            subject = q[..t.span.start].trim_end();
            unit = prefix;
        } else if !model.joints.contains(q[end..t.span.start].trim())
            || unit != prefix
            || cmp.is_none()
            || limits[0].order.is_none()
        {
            return None;
        }
        let mut capture = |j: usize, order| -> Option<()> {
            let span = ts.get(j)?.span.clone();
            let value = quantity(&q[span.clone()])?;
            end = span.end;
            limits.push(Limit {
                value,
                span: range.start + span.start..range.start + span.end,
                order,
            });
            Some(())
        };
        capture(k, cmp)?;
        // A scalar comparator cannot consume a proper prefix of a range.
        // The separator is learned from the operand, not from its parent.
        let next = ts[k + 1..]
            .iter()
            .position(|x| x.numeric)
            .map(|j| k + 1 + j);
        let upper = next.filter(|&j| {
            model
                .separators
                .contains(q[ts[k].span.end..ts[j].span.start].trim())
        });
        if let Some(j) = upper {
            if matches!(cmp, Some(Comparison::Less | Comparison::AtMost)) {
                return None;
            }
            capture(j, None)?;
            if limits.len() != 2 || limits[0].value.compare(&limits[1].value) == Cmp::Greater {
                return None;
            }
            if let Some(next) = ts[j + 1..].iter().find(|w| w.numeric) {
                if model
                    .separators
                    .contains(q[ts[j].span.end..next.span.start].trim())
                {
                    return None;
                }
            }
        } else if cmp.is_none() {
            return None;
        }
    }
    if limits.is_empty() || subject.is_empty() {
        return None;
    }
    Some(Reading {
        predicate: range,
        subject,
        unit,
        suffix: &q[end..],
        limits,
        relative: None,
    })
}
// Both numerical orders and event propositions require the complete
// consequence learned from aligned issuer text. A matching prefix alone
// does not license a free-standing assertion.
fn frames(text: &str) -> impl Iterator<Item = Range<usize>> + '_ {
    orders()
        .frames
        .iter()
        .filter_map(move |(head, tail)| {
            let (first, rest) = text.split_once(char::is_whitespace)?;
            if first != head {
                return None;
            }
            let start = text.len() - rest.len();
            let body = slot(text, "", tail)?;
            if tail.as_bytes().first() == Some(&b' ') && body.as_bytes().last() == Some(&b',') {
                return None;
            }
            let stop = body.len();
            (stop > start).then_some(start..stop)
        })
        .chain(orders().before.iter().filter_map(move |prefix| {
            let body = slot(text, prefix, "")?;
            (!body.trim().is_empty()).then_some(prefix.len()..text.len())
        }))
}
pub(crate) fn single_frame(text: &str) -> bool {
    frames(text).next().is_some()
}
pub(crate) fn predicate(text: &str) -> Option<Range<usize>> {
    let mut spans = frames(text);
    let one = spans.next()?;
    (spans.all(|s| s == one) && !text[one.clone()].trim().is_empty()).then_some(one)
}
pub(crate) fn parse(text: &str) -> Option<Reading<'_>> {
    let mut hits = frames(text).filter_map(|span| read_inside(text, span));
    let only = hits.next()?;
    hits.next().is_none().then_some(only)
}
/// The old single-strike validation instrument is a projection of the same parse.
pub(super) fn clause(text: &str) -> Option<Clause<'_>> {
    let r = parse(text)?;
    if r.predicate.end == text.len() {
        return None;
    }
    let [k] = r.limits.as_slice() else {
        return None;
    };
    Some(Clause {
        subject: r.subject,
        before_number: r.unit,
        after_number: r.suffix,
        comparison: k.order?,
        strike: k.value.clone(),
        predicate: r.predicate,
        operand: k.span.clone(),
    })
}
