//! Learn the two cuts around an order question independently: the outer
//! conditional/consequence and the infix operator/literal binding. Only a
//! complete occurrence with exactly one comparison can enter a scalar group.
use super::{Clause, Comparison};
use crate::{align::tokens, quantity::quantity};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::OnceLock,
};

#[derive(Default)]
struct Orders {
    frames: BTreeSet<(String, String)>,
    infixes: BTreeMap<Vec<String>, Comparison>,
    units: BTreeSet<String>,
}
fn words(s: &str) -> Vec<String> {
    tokens(s)
        .iter()
        .map(|t| s[t.span.clone()].to_lowercase())
        .collect()
}
impl Orders {
    fn fit() -> Self {
        let mut table = Self::default();
        for data in [
            include_str!("../../training/train.jsonl"),
            include_str!("../../training/multi-train.jsonl"),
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
                for (i, (role, _, _)) in nodes.iter().enumerate() {
                    let cmp = match role.as_str() {
                        "lt" => Comparison::Less,
                        "le" => Comparison::AtMost,
                        "ge" => Comparison::AtLeast,
                        "gt" => Comparison::Greater,
                        _ => continue,
                    };
                    let (Some(left), Some(right)) = (binding(i, "left"), binding(i, "right"))
                    else {
                        continue;
                    };
                    if span(left).end > span(i).start || span(i).end > span(right).start {
                        continue;
                    }
                    if !matches!(nodes[right].0.as_str(), "literal" | "parameter") {
                        continue;
                    }
                    let infix = words(&text[span(i)]);
                    if infix.is_empty() {
                        continue;
                    }
                    if let Some(old) = table.infixes.insert(infix, cmp) {
                        assert!(old == cmp, "inconsistent embedded operators");
                    }
                    if nodes[right].0 != "literal" {
                        continue;
                    }
                    let unit = &text[span(i).end..span(right).start];
                    if tokens(unit).iter().any(|t| t.numeric) {
                        continue;
                    }
                    table.units.insert(unit.trim().to_owned());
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
                    let Some((first, _)) = text.split_once(char::is_whitespace) else {
                        continue;
                    };
                    table
                        .frames
                        .insert((first.to_owned(), text[before.len()..].to_owned()));
                }
            }
        }
        assert!(!table.frames.is_empty());
        table
    }
    fn read<'a>(&self, text: &'a str) -> Option<Clause<'a>> {
        let (first, body) = text.split_once(char::is_whitespace)?;
        let start = text.len() - body.len();
        let mut results = Vec::new();
        for (head, tail) in &self.frames {
            if first != head {
                continue;
            }
            let Some(stop) = text.len().checked_sub(tail.len()) else {
                continue;
            };
            if text.get(stop..) != Some(tail.as_str()) || stop <= start {
                continue;
            }
            let question = &text[start..stop];
            let ts = tokens(question);
            let forms: Vec<_> = ts
                .iter()
                .map(|t| question[t.span.clone()].to_lowercase())
                .collect();
            for (i, t) in ts.iter().enumerate().filter(|(_, t)| t.numeric) {
                let Some(strike) = quantity(&question[t.span.clone()]) else {
                    continue;
                };
                for (infix, &comparison) in &self.infixes {
                    for unit in &self.units {
                        let Some(at) = t.span.start.checked_sub(unit.len()) else {
                            continue;
                        };
                        if question.get(at..t.span.start) != Some(unit) {
                            continue;
                        }
                        let end = ts[..i].partition_point(|token| token.span.end <= at);
                        let Some(begin) = end.checked_sub(infix.len()) else {
                            continue;
                        };
                        if begin == 0
                            || &forms[begin..end] != infix
                            || !question[ts[end - 1].span.end..at].trim().is_empty()
                        {
                            continue;
                        }
                        let subject = question[..ts[begin].span.start].trim_end();
                        if subject.is_empty() {
                            continue;
                        }
                        let after_number = &question[t.span.end..];
                        let before_number = &question[at..t.span.start];
                        let operand = start + t.span.start..start + t.span.end;
                        results.push((
                            infix.len(),
                            Clause {
                                subject,
                                before_number,
                                after_number,
                                comparison,
                                strike: strike.clone(),
                                predicate: start..stop,
                                operand,
                            },
                        ));
                    }
                }
            }
        }
        // A nested spelling of a longer operator is not another attachment.
        // A second *operand* always is, even if it agrees with metadata.
        let (_, first) = results.first()?;
        if results.iter().any(|(_, r)| r.operand != first.operand) {
            return None;
        }
        results.into_iter().max_by_key(|(n, _)| *n).map(|(_, x)| x)
    }
}
pub(super) fn clause(text: &str) -> Option<Clause<'_>> {
    static ORDERS: OnceLock<Orders> = OnceLock::new();
    ORDERS.get_or_init(Orders::fit).read(text)
}
