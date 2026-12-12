//! Learn compact infix notation from source-linked predicate graphs. A definition is
//! usable only if the operator and its two arguments account for the entire expression.
//! No symbol list, product identifiers or venue dispatch. Rebind at the new addresses;
//! retain every definition of a symbol. This layer interprets table entries, not prose.
use crate::program::{compile, numeral, Binding, Kind, Program};
use crate::source_text::{PassageText, SourceText};
use exact::num::{Cmp, Q};
use icu_properties::{props::GeneralCategory, CodePointMapData};

use std::collections::BTreeMap;
use std::ops::Range;

fn mathematical(c: char) -> bool {
    CodePointMapData::<GeneralCategory>::new().get(c) == GeneralCategory::MathSymbol
}

/// A quoted table subject can contain nested qualifiers (delivery month, unit,
/// series identifier). A cut through an open qualifier isn't a complete name.
pub(crate) fn whole_subject(raw: &str) -> bool {
    let mut stack = Vec::new();
    for c in raw.chars() {
        match c {
            '(' => stack.push(')'),
            '[' => stack.push(']'),
            '{' => stack.push('}'),
            ')' | ']' | '}' if stack.pop() != Some(c) => return false,
            _ => {}
        }
    }
    stack.is_empty() && !raw.trim().is_empty()
}

#[derive(Clone, Debug, Ord, PartialOrd, Eq, PartialEq)]
struct Syntax {
    symbol: String,
    suffix: String,
    enclosure: Option<(char, char)>,
}

pub struct Definition {
    pub witnesses: Vec<(PassageText, [u8; 32])>,
    pub cells: [bool; 3],
}

#[derive(Default)]
pub struct Notation(BTreeMap<Syntax, Vec<Definition>>);

pub struct Instance<'a> {
    pub subject: Range<usize>,
    pub symbol: Range<usize>,
    pub threshold: Range<usize>,
    pub qualifier: Option<Range<usize>>,
    pub parameter: Q,
    pub definitions: &'a [Definition],
}

impl Definition {
    pub fn holds(&self, measurement: &Q, parameter: &Q) -> bool {
        let cell = match measurement.compare(parameter) {
            Cmp::Less => 0,
            Cmp::Equal => 1,
            Cmp::Greater => 2,
        };
        self.cells[cell]
    }

    fn probe(executable: &Program, measurement: &Q, parameter: &Q) -> Result<bool, String> {
        let slots = executable.inputs();
        let [x, k] = slots else {
            return Err("not a scalar predicate".into());
        };
        let outcomes = executable
            .evaluate([
                (x, Binding::Measurement(measurement.clone())),
                (k, Binding::Parameter(parameter.clone())),
            ])
            .map_err(|e| format!("{e:?}"))?;
        let [(_, holds)] = outcomes.as_slice() else {
            return Err("compound consequence".into());
        };
        Ok(*holds)
    }
}

fn trimmed(body: &str, range: Range<usize>) -> Range<usize> {
    let piece = &body[range.clone()];
    let start = range.start + piece.len() - piece.trim_start().len();
    start..start + piece.trim().len()
}

impl Notation {
    /// Specialize only standalone numeric propositions, never a clause embedded in an
    /// exception, definition or payment branch. The operator is learned on the seed.
    pub fn learn(
        &mut self,
        text: &SourceText<'_>,
        program: &Program,
        reading: [u8; 32],
    ) -> Result<(), String> {
        let site = program.proposition().ok_or("expected a proposition")?;
        let arg = |role: &str| {
            site.arguments
                .get(role)
                .and_then(|i| program.nodes().get(i))
                .ok_or("missing operand")
        };
        let left = arg("left")?;
        let right = arg("right")?;
        if site.arguments.len() != 2
            || right.kind != "literal"
            || !matches!(left.kind.as_str(), "observation" | "observed_at")
        {
            return Err("not an atomic measurement comparison".into());
        }
        let clause = program.clause();
        let range = |span| text.relative_range(clause, span).map_err(|e| e.to_string());
        let raw = text.text_at(clause).map_err(|e| e.to_string())?;
        let a = range(&left.span)?;
        let b = range(&right.span)?;
        let op = range(&site.span)?;
        if a.start != 0
            || a.end > op.start
            || op.end > b.start
            || !raw[a.end..op.start].trim().is_empty()
            || !raw[op.end..b.start].trim().is_empty()
        {
            return Err("other syntax between predicate operands".into());
        }
        let symbol = raw[op].to_owned();
        if symbol.is_empty() || !symbol.chars().all(mathematical) {
            return Err("expected a symbolic operator".into());
        }
        let mut end = raw.len();
        let enclosure = if let Some(k) = left.arguments.get("clock") {
            let tail = range(&program.nodes()[k].span)?;
            if tail.start < b.end || tail.end != end {
                return Err("nonterminal qualifier".into());
            }
            let mut chars = raw[tail.clone()].chars();
            let pair = (
                chars.next().ok_or("empty qualifier")?,
                chars.next_back().ok_or("no close")?,
            );
            end = tail.start;
            Some(pair)
        } else {
            None
        };
        let suffix = raw[b.end..end].trim_end().to_owned();
        if suffix
            .chars()
            .any(|c| c.is_alphanumeric() || c.is_whitespace())
        {
            return Err("unbound trailing term".into());
        }
        let syntax = Syntax {
            symbol,
            suffix,
            enclosure,
        };
        let mut graph = program.nodes().clone();
        graph
            .get_mut(&site.arguments["right"])
            .ok_or("lost literal")?
            .kind = "parameter".to_owned();
        let executable = compile(text, clause.clone(), graph).map_err(|e| format!("{e:?}"))?;
        if !matches!(executable.inputs(),[a,b] if matches!(a.kind,Kind::Measurement) && matches!(b.kind,Kind::Parameter))
        {
            return Err("unbound term".into());
        }
        // With just a pure comparison of two scalar leaves, the three ordering
        // cells exhaust its domain. Intern by extension, never by a historical fix.
        if !matches!(site.kind.as_str(), "ge" | "le" | "gt" | "lt" | "eq") {
            return Err("not a comparison".into());
        }
        let cells = [
            Definition::probe(&executable, &Q::zero(), &Q::one())?,
            Definition::probe(&executable, &Q::one(), &Q::one())?,
            Definition::probe(&executable, &Q::one(), &Q::zero())?,
        ];
        let entries = self.0.entry(syntax).or_default();
        let evidence = (site.span.clone(), reading);
        match entries.binary_search_by_key(&cells, |e| e.cells) {
            Ok(i) => {
                if !entries[i].witnesses.contains(&evidence) {
                    entries[i].witnesses.push(evidence);
                }
            }
            Err(i) => entries.insert(
                i,
                Definition {
                    cells,
                    witnesses: vec![evidence],
                },
            ),
        }
        Ok(())
    }

    pub fn parse<'a>(&'a self, body: &str) -> Result<Option<Instance<'a>>, String> {
        let mut tokens = body.char_indices().peekable();
        let mut op = None;
        while let Some((start, c)) = tokens.next() {
            if mathematical(c) {
                let mut end = start + c.len_utf8();
                while let Some((j, next)) = tokens.next_if(|(_, x)| mathematical(*x)) {
                    end = j + next.len_utf8();
                }
                if op.replace(start..end).is_some() {
                    return Err("compound symbolic expression".into());
                }
            }
        }
        let Some(range) = op else { return Ok(None) };
        let mut found = None;
        for (syntax, definitions) in &self.0 {
            let symbol = range.clone();
            if body[symbol.clone()] != syntax.symbol {
                continue;
            }
            let subject = trimmed(body, 0..symbol.start);
            if !whole_subject(&body[subject.clone()]) {
                continue;
            }
            let tail = trimmed(body, symbol.end..body.len());
            let mut end = tail.end;
            let qualifier = if let Some((l, r)) = syntax.enclosure {
                let Some((head, _)) = body[tail.clone()].split_once(l) else {
                    continue;
                };
                let position = tail.start + head.len();
                let raw = &body[position..end];
                let Some((inner, rest)) = raw.split_once(r) else {
                    continue;
                };
                if !rest.is_empty()
                    || inner.len() <= l.len_utf8()
                    || inner.chars().skip(1).any(|c| c == l)
                {
                    continue;
                }
                let range = position..end;
                end = position;
                Some(range)
            } else {
                None
            };
            let part = trimmed(body, tail.start..end);
            let Some(stop) = part.end.checked_sub(syntax.suffix.len()) else {
                continue;
            };
            if stop <= part.start || body.get(stop..part.end) != Some(&syntax.suffix) {
                continue;
            }
            let threshold = part.start..stop;
            let Some(parameter) = numeral(&body.as_bytes()[threshold.clone()]) else {
                continue;
            };
            let instance = Instance {
                subject,
                symbol,
                threshold,
                qualifier,
                parameter,
                definitions,
            };
            if found.replace(instance).is_some() {
                return Err("competing segmentations".into());
            }
        }
        Ok(found)
    }
}
