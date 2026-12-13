//! Induce the frame, comparison, operand shape and measurement attachment
//! separately. No settlement label, declared strike or ticker enters the fit.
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
fn fit() -> &'static Orders {
    static MODEL: OnceLock<Orders> = OnceLock::new();
    MODEL.get_or_init(Orders::fit)
}
impl Orders {
    fn fit() -> Self {
        let mut table = Self::default();
        for data in [
            include_str!("../../training/train.jsonl"),
            include_str!("../../training/multi-train.jsonl"),
            include_str!("../../training/attachments.jsonl"),
        ] {
            for row in data.lines() {
                let r: Value = serde_json::from_str(row).expect("embedded alignment");
                let text = r["text"].as_str().expect("text");
                let mut offsets: Vec<_> = text.char_indices().map(|(k, _)| k).collect();
                offsets.push(text.len());
                let nodes: Vec<(String, usize, usize)> =
                    serde_json::from_value(r["nodes"].clone()).expect("addressed nodes");
                let edges: Vec<(usize, String, usize)> =
                    serde_json::from_value(r["edges"].clone()).expect("addressed edges");
                let span = |i: usize| offsets[nodes[i].1]..offsets[nodes[i].2];
                let binding = |i: usize, k: &str| {
                    edges
                        .iter()
                        .find(|(x, y, _)| *x == i && y == k)
                        .map(|e| e.2)
                };
                let gap = |i: usize, j: usize| text[span(i).end..span(j).start].to_owned();
                for (i, (role, _, _)) in nodes.iter().enumerate() {
                    let name = &text[span(i)];
                    if role == "difference" {
                        table.differences.insert(name.to_owned());
                    }
                    if role == "and" {
                        table.joints.insert(name.to_owned());
                    }
                    let (Some(left), Some(right)) = (binding(i, "left"), binding(i, "right"))
                    else {
                        continue;
                    };
                    if let Some((root, _, _)) = edges.iter().find(|(j, role, n)| {
                        role == "when"
                            && *n == i
                            && nodes[*j].0 == "resolution"
                            && &text[span(*j)] == "Yes"
                            && span(*j).end < span(left).start
                    }) {
                        if span(*root).end <= span(left).start {
                            table.before.insert(text[..span(left).start].into());
                        }
                    }
                    let infix = words(name);
                    if span(left).end <= span(right).start
                        && span(right).end <= span(i).start
                        && nodes[right].0 == "literal"
                        && !infix.is_empty()
                    {
                        let op = match role.as_str() {
                            "lt" => Comparison::Less,
                            "le" => Comparison::AtMost,
                            "ge" => Comparison::AtLeast,
                            "gt" => Comparison::Greater,
                            _ => continue,
                        };
                        table.postfix.insert(infix, op);
                        continue;
                    }
                    if span(left).end > span(i).start || span(i).end > span(right).start {
                        continue;
                    }
                    if infix.is_empty() {
                        continue;
                    }
                    if role == "interval" && nodes[right].0 == "bounds" {
                        let body = &text[span(right)];
                        let numbers: Vec<_> =
                            tokens(body).into_iter().filter(|t| t.numeric).collect();
                        let [a, b] = numbers.as_slice() else { continue };
                        table
                            .separators
                            .insert(body[a.span.end..b.span.start].trim().to_owned());
                        table.intervals.insert(infix);
                    } else {
                        let cmp = match role.as_str() {
                            "lt" => Comparison::Less,
                            "le" => Comparison::AtMost,
                            "ge" => Comparison::AtLeast,
                            "gt" => Comparison::Greater,
                            _ => continue,
                        };
                        if let Some(old) = table.infixes.insert(infix, cmp) {
                            assert_eq!(old, cmp, "inconsistent operator");
                        }
                        if nodes[left].0 == nodes[right].0 {
                            if let (Some(w), Some(p), Some(s), Some(d)) = (
                                binding(left, "window"),
                                binding(left, "source"),
                                binding(left, "series"),
                                binding(left, "instant"),
                            ) {
                                if span(left).start < span(w).start
                                    && span(w).end < span(p).start
                                    && span(p).end < span(s).start
                                    && span(s).end < span(d).start
                                    && span(d).end == span(left).end
                                {
                                    table.repeats.insert((
                                        text[span(left).start..span(w).start].into(),
                                        gap(w, p),
                                        gap(p, s),
                                        gap(s, d),
                                        gap(left, i),
                                    ));
                                }
                            }
                        }
                    }
                    if matches!(nodes[right].0.as_str(), "literal" | "bounds" | "parameter") {
                        let unit = gap(i, right);
                        if !tokens(&unit).iter().any(|t| t.numeric) {
                            table.units.insert(unit.trim().to_owned());
                        }
                    }
                    let Some((root, _, _)) = edges.iter().find(|(j, role, n)| {
                        role == "when"
                            && *n == i
                            && nodes[*j].0 == "resolution"
                            && &text[span(*j)] == "Yes"
                    }) else {
                        continue;
                    };
                    let Some((before, _)) = text[..span(*root).start].rsplit_once(',') else {
                        continue;
                    };
                    if before.len() < span(right).end {
                        continue;
                    }
                    if let Some((first, _)) = text.split_once(char::is_whitespace) {
                        table
                            .frames
                            .insert((first.into(), text[before.len()..].into()));
                    }
                }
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
        assert!(!table.frames.is_empty());
        table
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
        fit()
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
    let model = fit();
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
    fit()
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
        .chain(fit().before.iter().filter_map(move |prefix| {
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
