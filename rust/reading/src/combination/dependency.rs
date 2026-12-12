//! Supervise an ordered dependency, not the word 'day'. A training arc
//! labels predicate, reference, and the removable interval between them.
//! Learn two orthogonal substitutions: attach any observed clock to a
//! predicate frame, and insert a duration (including the empty duration).
//! Raw endpoint margins are scored *together* before either endpoint is
//! discarded. An unsupported modifier is a failed parse, not zero days.
use super::induction::{Anchor, TAGS};
use super::terms::{Clock, Temporal, Timing};
use crate::align::{tokens, Token};
use crate::source_text::SourceText;
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Example = (usize, usize, usize, usize, u64, u64, bool);
type Frame = (Vec<String>, Vec<String>);
#[derive(Default)]
pub(super) struct Links {
    heads: BTreeSet<(String, usize)>,
    // The duration is an operand, not a feature of the modified obligation.
    // Learn subject attachment from the left constituent alone.
    subjects: BTreeMap<(String, usize), BTreeSet<Vec<String>>>,
    bases: BTreeSet<(String, usize)>,
    frames: BTreeSet<Frame>,
    periods: BTreeMap<Vec<String>, (u64, u64, bool)>,
}
fn words(text: &str) -> Vec<String> {
    tokens(text)
        .into_iter()
        .map(|t| text[t.span].to_lowercase())
        .collect()
}
fn clock(role: &str) -> Result<Clock, String> {
    match role {
        "due" => Ok(Clock::Settlement),
        "expiration" | "expire_by" => Ok(Clock::Expiration),
        "last_settlement" => Ok(Clock::LastComponentSettlement),
        "latest_resolution" => Ok(Clock::LatestPossibleResolution),
        "latest_expiry" => Ok(Clock::LatestComponentExpiration),
        _ => Err(format!("not a clock: {role}")),
    }
}
impl Links {
    pub fn learn(
        &mut self,
        body: &str,
        marks: &[(std::ops::Range<usize>, usize)],
        edges: &[Example],
    ) -> Result<(), String> {
        let anchor = |pos| {
            let (s, c) = marks
                .iter()
                .find(|(r, _)| r.start == pos)
                .ok_or("deadline endpoint not annotated")?;
            clock(TAGS[*c - 1])?;
            Ok::<_, String>((body[s.clone()].to_lowercase(), *c, s.end))
        };
        for &(start, end, a, b, count, scale, business) in edges {
            let (left, i, after) = anchor(start)?;
            let (right, j, _) = anchor(end)?;
            let slice = |s, e| body.get(s..e).map(words).ok_or("invalid duration offsets");
            let span = slice(a, b)?;
            let lag = count.checked_mul(scale).ok_or("duration overflow")?;
            if span.is_empty()
                || scale == 0
                || self
                    .periods
                    .insert(span, (lag, scale, business))
                    .is_some_and(|x| x != (lag, scale, business))
            {
                return Err("inconsistent duration supervision".into());
            }
            let context = words(&body[..start])
                .into_iter()
                .rev()
                .take_while(|w| !matches!(w.as_str(), "." | ";" | "?" | "!"))
                .collect();
            self.subjects
                .entry((left.clone(), i))
                .or_default()
                .insert(context);
            self.heads.insert((left, i));
            self.bases.insert((right, j));
            self.frames.insert((slice(after, a)?, slice(b, end)?));
        }
        Ok(())
    }
    fn lags(&self, gap: &[String]) -> Result<BTreeSet<(u64, bool)>, String> {
        let mut matches = BTreeSet::new();
        for (left, right) in &self.frames {
            let Some((prefix, remaining)) = gap.split_at_checked(left.len()) else {
                continue;
            };
            let Some(at) = remaining.len().checked_sub(right.len()) else {
                continue;
            };
            let (span, suffix) = remaining.split_at(at);
            if prefix != left || suffix != right {
                continue;
            }
            if span.is_empty() {
                matches.insert((0, false));
            }
            if let Some(&(n, _, biz)) = self.periods.get(span) {
                matches.insert((n, biz));
            }
            // Substitute a new literal into an observed counted interval.
            for (example, &(_, scale, business)) in &self.periods {
                let [_, unit, tail @ ..] = example.as_slice() else {
                    continue;
                };
                let [n, rest @ ..] = span else { continue };
                let Some(end) = rest.len().checked_sub(tail.len()) else {
                    continue;
                };
                let (rest, connector) = rest.split_at(end);
                if connector != tail || !n.bytes().all(|b| b.is_ascii_digit()) {
                    continue;
                }
                let (cal, units) = match rest {
                    [modifier, u] if modifier == "business" => (true, u),
                    [u] => (business, u),
                    _ => continue,
                };
                if units != unit && *units != format!("{unit}s") && *unit != format!("{units}s") {
                    continue;
                }
                if cal && scale != 1 {
                    return Err("business period needs an explicit calendar unit".into());
                }
                let lag = n
                    .parse::<u64>()
                    .map_err(|_| "invalid period")?
                    .checked_mul(scale)
                    .ok_or("duration overflow")?;
                matches.insert((lag, cal));
            }
        }
        Ok(matches)
    }
    pub fn read(
        &self,
        source: &SourceText<'_>,
        page: usize,
        raw: &str,
        tokens: &[Token],
        anchors: &[(usize, Anchor)],
    ) -> Result<Vec<Timing>, String> {
        let mut out = Vec::new();
        let mut assigned = BTreeSet::new();
        let forms: Vec<_> = tokens
            .iter()
            .map(|t| raw[t.span.clone()].to_lowercase())
            .collect();
        let strong = |a: &Anchor, c: usize| {
            a.scores[c] > a.scores[0] && a.scores.iter().all(|s| *s <= a.scores[c])
        };
        for (idx, (i, x)) in anchors.iter().enumerate() {
            let mut options = Vec::new();
            // Longest distinguishing constituent. Replacing the offset or
            // the referenced event cannot change a positively bound subject.
            let contexts = self
                .subjects
                .iter()
                .filter(|((word, _), _)| word == &forms[*i])
                .map(|((_, h), phrases)| {
                    let n = phrases
                        .iter()
                        .map(|ctx| {
                            ctx.iter()
                                .zip(forms[..*i].iter().rev())
                                .take_while(|(a, b)| a == b)
                                .count()
                        })
                        .fold(0, usize::max);
                    (*h, n)
                })
                .collect::<Vec<_>>();
            let Some(longest) = contexts.iter().map(|p| p.1).max() else {
                continue;
            };
            let bound = contexts.iter().any(|&(_, n)| n < longest);
            for (h, n) in &contexts {
                if *n < longest {
                    continue;
                }
                for (j, y) in &anchors[idx + 1..] {
                    if matches!(forms[*j].as_str(), "." | ";" | "?" | "!") {
                        break;
                    }
                    for (base, b) in &self.bases {
                        if base != &forms[*j] {
                            continue;
                        }
                        let score = x.scores[*h] - x.scores[0] + y.scores[*b] - y.scores[0];
                        if !bound && score <= 0 && !strong(x, *h) && !strong(y, *b) {
                            continue;
                        }
                        for (days, business) in self.lags(&forms[i + 1..*j])? {
                            let from = clock(TAGS[*b - 1])?;
                            let to = clock(TAGS[*h - 1])?;
                            if from == to {
                                continue;
                            }
                            let site = source
                                .cite(page, tokens[*i].span.start..tokens[*j].span.end)
                                .map_err(|e| e.to_string())?;
                            options.push((
                                score,
                                *j,
                                Timing {
                                    site,
                                    from,
                                    to,
                                    relation: Temporal::Deadline { days, business },
                                },
                            ));
                        }
                    }
                }
            }
            if let Some(best) = options.iter().map(|x| x.0).max() {
                let mut winners = options.into_iter().filter(|x| x.0 == best);
                let (_, j, edge) = winners.next().ok_or("no link")?;
                if winners.any(|x| x.2 != edge) || !assigned.insert(j) {
                    return Err("competing clock attachments".into());
                }
                assigned.insert(*i);
                out.push(edge);
            } else if bound {
                return Err(format!(
                    "unattached deadline at page {page}, byte {}",
                    tokens[*i].span.start
                ));
            }
        }
        for (i, x) in anchors {
            if !assigned.contains(i)
                && self
                    .heads
                    .iter()
                    .chain(&self.bases)
                    .any(|(form, k)| form == &forms[*i] && strong(x, *k))
            {
                return Err(format!(
                    "unbound temporal operand at page {page}, byte {}",
                    tokens[*i].span.start
                ));
            }
        }
        Ok(out)
    }
}
