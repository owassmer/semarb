//! Joint max-sum inference for a parameterized order question. A parameter must
//! name a complete slot, not one of the digits inside it. Conditional on an
//! operator anchor, each dependent contributes its span and both attachment
//! factors. No local sign can remove an operand. Keep the best derivations of
//! each relation in *both* orientations, even when the best score is negative.
use super::{compile, signature, Fault, Node, Program, Sort};
use crate::induction::{Chart, Role};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Extent(usize, usize);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Derivation {
    root: Extent,
    relation: Extent,
    measurement: Extent,
    parameter: Extent,
}

#[derive(Default)]
struct Best<T> {
    hits: Vec<T>,
    score: f64,
}

impl<T: PartialEq> Best<T> {
    fn compete(&mut self, score: f64, item: T) {
        if self.hits.is_empty() || score > self.score {
            self.hits.clear();
            self.score = score;
        }
        if score == self.score && !self.hits.contains(&item) {
            self.hits.push(item);
        }
    }
}

pub struct Reading {
    pub score: f64,
    pub terminal_agrees: bool,
    pub program: Program,
}

/// All ranges use inclusive word endpoints. Score every observation inside
/// each interval once. This is max-plus elimination of the observation span,
/// not a greedy choice of which mention to attach to the operator.
fn envelope(n: usize, score: impl Fn(usize, usize) -> Option<f64>) -> Vec<Best<Extent>> {
    let mut best: Vec<_> = (0..n * n)
        .map(|_| Best {
            hits: vec![],
            score: 0.0,
        })
        .collect();
    for i in (0..n).rev() {
        for j in i..n {
            let mut cell = Best {
                hits: vec![],
                score: 0.0,
            };
            if let Some(v) = score(i, j) {
                cell.compete(v, Extent(i, j));
            }
            if j > i {
                for k in [(i + 1) * n + j, i * n + j - 1] {
                    let sub = &best[k];
                    for &span in &sub.hits {
                        cell.compete(sub.score, span);
                    }
                }
            }
            best[i * n + j] = cell;
        }
    }
    best
}

impl Chart<'_> {
    fn channel(&self, role: Role) -> Result<usize, Fault> {
        self.roles()
            .iter()
            .position(|r| *r == role)
            .ok_or_else(|| Fault::Signature(0, format!("{role:?}")))
    }

    /// This intersection is for a whole interrogative with variable syntax.
    /// Embedded conditional consequences and compound predicates cannot be
    /// dropped to fit this schema. The unabridged chart remains the evidence.
    pub fn order_questions(&self) -> Result<Option<Vec<Reading>>, Fault> {
        let text = self
            .source()
            .text_at(self.clause())
            .map_err(|e| Fault::Citation(e.to_string()))?;
        if text.trim_end().as_bytes().last() != Some(&b'?') {
            return Ok(None);
        }
        let words = self.words();
        let n = words.len();
        let mut spans = Vec::new();
        let mut depth = Vec::new();
        let mut stack = Vec::new();
        let mut last = None;
        for (i, w) in words.iter().enumerate() {
            depth.push(stack.len());
            if w.bytes.is_empty() {
                continue;
            }
            match &text[w.bytes.clone()] {
                "[" => stack.push(i),
                "]" => {
                    let Some(start) = stack.pop() else {
                        return Ok(None);
                    };
                    if stack.is_empty() && i > start + 1 {
                        spans.push(Extent(start, i));
                    }
                }
                "?" => {
                    if last.replace(i).is_some() {
                        return Ok(None);
                    }
                }
                _ => {}
            }
        }
        let Some(stop) = last else { return Ok(None) };
        if !stack.is_empty() || spans.is_empty() || words[0].bytes.is_empty() {
            return Ok(None);
        }
        depth.push(0);
        // The opening interrogative is the root. A candidate clause with
        // another structural effect is not a standalone order question.
        let mut root = false;
        for f in self.factors() {
            if let Role::Span(k) = f.role {
                if k == "question" && f.first == 0 && f.logit > 0.0 {
                    root = true;
                }
                if f.logit > 0.0
                    && matches!(
                        k.as_str(),
                        "not" | "and" | "or" | "resolution" | "allocation" | "suspend" | "interval"
                    )
                {
                    return Ok(None);
                }
            }
        }
        if !root {
            return Ok(None);
        }
        let terminals = super::terminal::read(text).map_err(Fault::Citation)?;
        let score = |c, i, j| f64::from(self.logits()[(c * n + i) * n + j]);
        let start = self.channel(Role::Span("question".into()))?;
        let mut opening = Best {
            hits: Vec::new(),
            score: 0.0,
        };
        for j in 0..stop {
            if depth[j + 1] == 0 {
                opening.compete(score(start, 0, j), Extent(0, j));
            }
        }
        let when = self.channel(Role::Arc("when".into()))?;
        let when_end = self.channel(Role::End("when".into()))?;
        let measurement = self.channel(Role::Span("observation".into()))?;
        let parameter = self.channel(Role::Span("parameter".into()))?;
        let mut out = Vec::new();
        let operators = self
            .roles()
            .iter()
            .enumerate()
            .filter_map(|(channel, role)| {
                let Role::Span(kind) = role else { return None };
                let (result, inputs) = signature(kind)?;
                (result == Sort::Truth
                    && inputs == [("left", Sort::Amount), ("right", Sort::Amount)])
                .then_some((channel, kind))
            })
            .collect::<Vec<_>>();
        for root in opening.hits {
            let first = root.1 + 1;
            for (measure_role, parameter_role) in [("left", "right"), ("right", "left")] {
                let m_start = self.channel(Role::Arc(measure_role.into()))?;
                let m_end = self.channel(Role::End(measure_role.into()))?;
                let p_start = self.channel(Role::Arc(parameter_role.into()))?;
                let p_end = self.channel(Role::End(parameter_role.into()))?;
                let mut winners = operators
                    .iter()
                    .map(|_| Best {
                        hits: Vec::new(),
                        score: 0.0,
                    })
                    .collect::<Vec<_>>();
                for h in first..stop {
                    if depth[h] != 0 || words[h].bytes.is_empty() {
                        continue;
                    }
                    for end in h..stop {
                        if depth[end + 1] != 0 || words[end].bytes.is_empty() {
                            continue;
                        }
                        let start_byte = words[h].bytes.start;
                        let end_byte = words[end].bytes.end;
                        // No operator is implied by a list of possible values of
                        // an unbound variable. Each lexical occurrence must be
                        // an operator or part of a nested measurement argument.
                        // The tag marks the terminal. A contextual span can
                        // additionally consume its prefix (e.g. a postpositive
                        // quantifier), but not another slot or another operator.
                        if !terminals
                            .iter()
                            .any(|&(a, b, _)| start_byte <= a && b == end_byte)
                            || spans.iter().any(|s| s.0 <= end && s.1 >= h)
                        {
                            continue;
                        }
                        // Apply coverage before maximizing. An unattached qualifier
                        // must not win the interval and suppress a complete subject.
                        let table = envelope(stop, |i, j| {
                            (i >= first
                                && depth[i] == 0
                                && depth[j + 1] == 0
                                && !words[i].bytes.is_empty()
                                && !words[j].bytes.is_empty()
                                && terminals.iter().all(|&(a, b, _)| {
                                    (start_byte <= a && b == end_byte)
                                        || (words[i].bytes.start <= a && b <= words[j].bytes.end)
                                }))
                            .then(|| {
                                score(measurement, i, j) + score(m_start, h, i) + score(m_end, h, j)
                            })
                        });
                        for &slot in &spans {
                            if slot.0 < first || slot.1 >= stop || (slot.0 <= end && slot.1 >= h) {
                                continue;
                            }
                            let relation = Extent(h, end);
                            let (a, b) = if h < slot.0 {
                                (relation, slot)
                            } else {
                                (slot, relation)
                            };
                            let fixed = opening.score
                                + score(when, 0, h)
                                + score(when_end, 0, end)
                                + score(parameter, slot.0, slot.1)
                                + score(p_start, h, slot.0)
                                + score(p_end, h, slot.1);
                            for (lo, after) in [(first, a.0), (a.1 + 1, b.0), (b.1 + 1, stop)] {
                                if lo >= after {
                                    continue;
                                }
                                let obs = &table[lo * stop + after - 1];
                                for (winner, &(op, _)) in winners.iter_mut().zip(&operators) {
                                    let total = fixed + score(op, h, end) + obs.score;
                                    for &measurement in &obs.hits {
                                        winner.compete(
                                            total,
                                            Derivation {
                                                root,
                                                relation,
                                                measurement,
                                                parameter: slot,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
                for (group, &(_, op)) in winners.into_iter().zip(&operators) {
                    for d in group.hits {
                        let mut nodes = BTreeMap::new();
                        let mut put = |span: Extent,
                                       kind: &str,
                                       arguments: BTreeMap<String, usize>|
                         -> Result<(), Fault> {
                            let site = self.quote(span.0..span.1 + 1).map_err(Fault::Citation)?;
                            nodes.insert(
                                span.0,
                                Node {
                                    span: site,
                                    kind: kind.to_owned(),
                                    arguments,
                                },
                            );
                            Ok(())
                        };
                        put(
                            d.root,
                            "question",
                            BTreeMap::from([("when".into(), d.relation.0)]),
                        )?;
                        put(
                            d.relation,
                            op,
                            BTreeMap::from([
                                (measure_role.into(), d.measurement.0),
                                (parameter_role.into(), d.parameter.0),
                            ]),
                        )?;
                        // If the neural boundary cut off a quantity qualifier,
                        // conserve the whole intervening text. Only the learned
                        // connector may separate this occurrence from its neighbor.
                        let next = d.relation.0.min(d.parameter.0);
                        let mut subject = d.measurement;
                        if subject.1 < next {
                            let neighbor = if next == d.parameter.0 {
                                "parameter"
                            } else {
                                op
                            };
                            for end in subject.1..next {
                                let gap = text[words[end].bytes.end..words[next].bytes.start]
                                    .split_whitespace()
                                    .collect::<Vec<_>>()
                                    .join(" ");
                                subject.1 = end;
                                if gap.is_empty()
                                    || self.adjacencies.iter().any(
                                        |(parent, role, child, adjacent, join)| {
                                            parent == op
                                                && role == measure_role
                                                && child == "observation"
                                                && adjacent == neighbor
                                                && join == &gap
                                        },
                                    )
                                {
                                    break;
                                }
                            }
                        }
                        put(subject, "observation", BTreeMap::new())?;
                        put(d.parameter, "parameter", BTreeMap::new())?;
                        let terminal_agrees = terminals.iter().any(|&(a, b, k)| {
                            words[d.relation.0].bytes.start <= a
                                && words[d.relation.1].bytes.end == b
                                && k == op
                        });
                        out.push(Reading {
                            score: group.score,
                            terminal_agrees,
                            program: compile(self.source(), self.clause().clone(), nodes)?,
                        });
                    }
                }
            }
        }
        out.sort_by(|a, b| b.score.total_cmp(&a.score));
        Ok(Some(out))
    }
}
