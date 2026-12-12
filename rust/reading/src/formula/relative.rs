//! In a relative-change definition R=(F-I)/I, re-use R,F,I as terms in
//! the remainder of this *same* layer. The reader's one-dimensional probes
//! take R as the free variable: conditional on I>0, I/I=1, F/I=1+R.
//! Both occurrences of the divisor have to match as whole token sequences.
//! A flattened fraction is an interpretation hypothesis, never a grant of
//! authority. Keep the declaration plus all mentions as separate evidence.
use super::{symbol, Grammar, Symbol};
use crate::align::Token;
use exact::num::Q;
use std::collections::BTreeMap;
use std::ops::Range;

#[derive(Clone)]
pub(super) struct Relative {
    pub site: Range<usize>,
    pub label: Range<usize>,
    pub code: Vec<String>,
    pub literal: Option<Q>,
    pub axis: Option<String>,
}

pub(super) fn changes(
    raw: &str,
    ts: &[Token],
    grammar: &Grammar,
    page: usize,
) -> BTreeMap<usize, Vec<(usize, String, Relative)>> {
    let mut found = BTreeMap::<usize, Vec<_>>::new();
    // An indicative percentage is a level only if its base co-refers
    // to the denominator in a local relative-change declaration.
    let mut bases = std::collections::BTreeSet::new();
    let mut axes = std::collections::BTreeSet::new();
    let mut needed = BTreeMap::new();
    let word = |i: usize| &raw[ts[i].span.clone()];
    let mut lines = Vec::<Range<usize>>::new();
    let mut start = 0;
    for i in 1..ts.len() {
        if raw[ts[i - 1].span.end..ts[i].span.start]
            .split_once('\n')
            .is_some()
        {
            lines.push(start..i);
            start = i;
        }
    }
    if start < ts.len() {
        lines.push(start..ts.len());
    }
    let names = |s: Range<usize>| s.map(|i| symbol(word(i))).collect::<Vec<_>>();
    let mut occurrences = BTreeMap::<Symbol, Vec<usize>>::new();
    for i in 0..ts.len() {
        occurrences.entry(symbol(word(i))).or_default().push(i);
    }
    for (j, line) in lines.iter().enumerate() {
        // A bare heading followed by a scalar establishes an open local
        // vocabulary. No magnitude is learned as part of its spelling.
        // A bound, a range and a number modified by a following unit are
        // not a bare scalar declaration. Retain competing declarations.
        if let Some(split) = line.clone().find(|&i| matches!(word(i), ":" | "|")) {
            let mut at = split;
            while at < line.end && matches!(word(at), ":" | "|") {
                at += 1;
            }
            if at == line.end && j + 1 < lines.len() {
                at = lines[j + 1].start;
            }
            let extent = if at < line.end {
                line.end
            } else {
                lines
                    .get(j + 1)
                    .map(|l| l.end)
                    .into_iter()
                    .fold(at, usize::max)
            };
            if at < extent
                && ts[at].numeric
                && split > line.start
                && (line.start..split).all(|i| word(i).chars().all(char::is_alphabetic))
            {
                let pct = at + 1 < extent && word(at + 1) == "%";
                let stop = at + 1 + usize::from(pct);
                let standalone = stop == extent || matches!(word(stop), "(" | "," | ".");
                let level = pct && stop < extent && word(stop).eq_ignore_ascii_case("of");
                if standalone || level {
                    let kind = if level { "level" } else { "rate" };
                    let pattern = names(line.start..split);
                    let declared = grammar
                        .productions
                        .iter()
                        .any(|r| r.parts == pattern && r.output == kind);
                    if !declared {
                        if let Some(x) = super::quantity(word(at)) {
                            let site = ts[line.start].span.start..ts[extent - 1].span.end;
                            let label = ts[at].span.start..ts[stop - 1].span.end;
                            if level {
                                let mut left = stop + 1;
                                if left < extent
                                    && (word(left).eq_ignore_ascii_case("the")
                                        || word(left).eq_ignore_ascii_case("its"))
                                {
                                    left += 1;
                                }
                                let finish = (left..extent)
                                    .take_while(|&k| word(k).chars().all(char::is_alphabetic))
                                    .count()
                                    + left;
                                if finish == left {
                                    continue;
                                }
                                needed.insert(site.start, names(left..finish));
                            }
                            for &i in &occurrences[&pattern[0]] {
                                let end = i + pattern.len();
                                if end > ts.len() || names(i..end) != pattern || i == line.start {
                                    continue;
                                }
                                let mut code = vec!["arg:0".into()];
                                if pct {
                                    code.push("percent".into());
                                }
                                found.entry(i).or_default().push((
                                    end,
                                    kind.into(),
                                    Relative {
                                        site: site.clone(),
                                        label: label.clone(),
                                        code,
                                        literal: Some(x.clone()),
                                        axis: None,
                                    },
                                ));
                            }
                        }
                    }
                }
            }
        }
        let mut ops = line.clone().filter(|&i| matches!(word(i), "–" | "−" | "-"));
        let Some(minus) = ops.next() else {
            continue;
        };
        if ops.next().is_some() || minus == line.start || minus + 1 == line.end {
            continue;
        }
        let header = line.clone().find(|&i| word(i) == ":" && i < minus);
        let mut beginning = match header {
            Some(i) => i + 1,
            None => line.start,
        };
        while beginning < minus && word(beginning) == "|" {
            beginning += 1;
        }
        if beginning >= minus {
            continue;
        }
        let first = beginning + usize::from(word(beginning) == "(");
        // A dangling parenthesis is not positive evidence for a quotient.
        if first == minus || !(first..minus).all(|i| word(i).chars().all(char::is_alphabetic)) {
            continue;
        }
        let mut denominator = None;
        for until in minus + 2..=line.end {
            if !word(until - 1).chars().all(char::is_alphabetic) {
                break;
            }
            let mut second = until;
            if first != beginning {
                if second >= line.end || word(second) != ")" {
                    continue;
                }
                second += 1;
            }
            if second < line.end && word(second) == "/" {
                second += 1;
            }
            // The lower row is either a separate line or the tail of this
            // cell. Do not absorb a third, unrelated row.
            let stop = if second == line.end {
                let Some(next) = lines.get(j + 1) else {
                    continue;
                };
                next.end
            } else {
                line.end
            };
            if stop - second != until - minus - 1 || names(minus + 1..until) != names(second..stop)
            {
                continue;
            }
            denominator = Some((until, stop));
            break;
        }
        let Some((until, stop)) = denominator else {
            continue;
        };
        let mut lhs = header
            .filter(|&c| {
                c > line.start && (line.start..c).all(|i| word(i).chars().all(char::is_alphabetic))
            })
            .map(|c| line.start..c);
        for l in lines[..j].iter().rev() {
            if lhs.is_some() {
                break;
            }
            if let Some(colon) = l.clone().find(|&i| word(i) == ":") {
                if colon > l.start
                    && (l.start..colon).all(|i| word(i).chars().all(char::is_alphabetic))
                {
                    lhs = Some(l.start..colon);
                    break;
                }
            }
            if l.clone().any(|i| matches!(word(i), "." | ";" | "=")) {
                break;
            }
        }
        let Some(lhs) = lhs else {
            continue;
        };
        bases.insert(names(minus + 1..until));
        let site = ts[lhs.start].span.start..ts[stop - 1].span.end;
        let label = ts[lhs.start].span.start..ts[lhs.end - 1].span.end;
        // The identity includes both operands. A shared spelling with a
        // different base is an ambiguity, not an equation.
        let surface = |span: Range<usize>| span.map(|i| word(i).to_lowercase()).collect::<Vec<_>>();
        let axis = serde_json::json!([
            page,
            surface(lhs.clone()),
            surface(first..minus),
            surface(minus + 1..until)
        ])
        .to_string();
        axes.insert(axis.clone());
        for (scope, kind, action) in [
            (lhs, "rate", "input:return"),
            (first..minus, "level", "one input:return add"),
            (minus + 1..until, "level", "one"),
        ] {
            let pattern = names(scope);
            let code = action
                .split_whitespace()
                .map(String::from)
                .collect::<Vec<_>>();
            for &i in &occurrences[&pattern[0]] {
                let end = i + pattern.len();
                if end > ts.len() || names(i..end) != pattern {
                    continue;
                }
                found.entry(i).or_default().push((
                    end,
                    kind.to_owned(),
                    Relative {
                        site: site.clone(),
                        label: label.clone(),
                        code: code.clone(),
                        literal: None,
                        axis: Some(axis.clone()),
                    },
                ));
            }
        }
    }
    for aliases in found.values_mut() {
        // A single quotient can use the scalar diagnostic port. Once a
        // second appears, each declaration owns a distinct coordinate.
        if axes.len() > 1 {
            for (_, _, r) in aliases.iter_mut() {
                if let Some(axis) = &r.axis {
                    for op in &mut r.code {
                        if op == "input:return" {
                            *op = format!("input:{axis}");
                        }
                    }
                }
            }
        }
        aliases.retain(|(_, _, r)| needed.get(&r.site.start).is_none_or(|k| bases.contains(k)));
    }
    found
}
