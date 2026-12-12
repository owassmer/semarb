//! Cross-document measurement dependencies. Rank cited reductions in the governing
//! scope separately from argument sites in the publication. The source chart keeps
//! every score, including null and negative scores; the preferred binding is a
//! prediction. Only the enclosing governing graph can establish authority.
use super::align::{Example, Head};
use crate::program::{numeral, Binding, Kind, Program};
use crate::source_text::{PassageText, SourceText};
use exact::num::{Cmp, Mag, PosMag, Sign, Q};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub fn quantity(raw: &str) -> Option<Q> {
    let (unsigned, sign) = match raw.as_bytes().first() {
        Some(b'-') => (&raw[1..], Sign::Neg),
        Some(b'+') => (&raw[1..], Sign::Pos),
        _ => (raw, Sign::Pos),
    };
    let Some((numerator, denominator)) = unsigned.split_once('/') else {
        return numeral(raw.as_bytes());
    };
    let (whole, part) = match numerator.split_once(['-', '‑', '‐']) {
        Some(pair) => pair,
        None => ("0", numerator),
    };
    let magnitude = |s: &str| -> Option<Mag> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        Some(s.bytes().fold(Mag::zero(), |x, b| {
            x.mul(&Mag::from_u64(10))
                .add(&Mag::from_u64(u64::from(b - b'0')))
        }))
    };
    let divisor = magnitude(denominator)?;
    Some(Q::from_ratio(
        sign,
        magnitude(whole)?.mul(&divisor).add(&magnitude(part)?),
        PosMag::from_mag(divisor)?,
    ))
}

pub struct Aligner {
    operation: Head<4>,
    argument: Head<5>,
    connections: BTreeSet<String>,
    digest: [u8; 32],
}

/// Word-addressed operation and numeric argument charts. The respective
/// columns are null/min/mean/max and null/positive/negative/first/last.
pub struct Site<const N: usize> {
    pub cite: PassageText,
    pub scores: [i64; N],
}

impl<const N: usize> Site<N> {
    pub fn winners(&self) -> impl Iterator<Item = usize> + '_ {
        let best = self.scores.iter().max().copied();
        self.scores
            .iter()
            .enumerate()
            .filter(move |(_, s)| Some(**s) == best)
            .map(|(i, _)| i)
    }
}

pub struct Definition {
    pub scope: Vec<Site<4>>,
    pub(super) question: PassageText,
    query: String,
    version: [u8; 32],
}

pub struct Publication {
    pub sites: Vec<(Site<5>, Q)>,
    pub pairs: Vec<(usize, usize)>,
    question: PassageText,
    version: [u8; 32],
}

fn example(row: &Value) -> Result<Example<'_>, String> {
    let body = row["text"].as_str().ok_or("text")?;
    let question = row["query"].as_str().ok_or("query")?;
    let mut marks = Vec::new();
    for mark in row["marks"].as_array().ok_or("marks")? {
        let [a, b, k]: [usize; 3] =
            serde_json::from_value(mark.clone()).map_err(|e| e.to_string())?;
        marks.push((a..b, k));
    }
    Ok(Example {
        question,
        body,
        marks,
    })
}

impl Aligner {
    /// The complete training evidence participates in reader identity. A request
    /// carries no selector label or venue metadata. Canonicalize before fitting.
    pub fn fit(parser: [u8; 32], evidence: &str, epochs: usize) -> Result<Self, String> {
        let rows: BTreeSet<_> = evidence.lines().collect();
        let mut hash = Sha256::new()
            .chain_update(b"SemArb:alignment:v1\0")
            .chain_update(parser);
        for content in [
            include_str!("align.rs"),
            include_str!("link.rs"),
            include_str!("separation.rs"),
            include_str!("column.rs"),
            include_str!("../decision.rs"),
            include_str!("projection.rs"),
            include_str!("../factor.rs"),
        ] {
            hash.update(Sha256::digest(content.as_bytes()));
        }
        let records = rows
            .into_iter()
            .map(|line| {
                hash.update(Sha256::digest(line.as_bytes()));
                serde_json::from_str::<Value>(line).map_err(|e| e.to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut operations = Vec::new();
        let mut arguments = Vec::new();
        for x in &records {
            match x["task"].as_str() {
                Some("operation") => operations.push(example(x)?),
                Some("argument") => arguments.push(example(x)?),
                _ => return Err("unknown alignment task".into()),
            }
        }
        let mut connections = BTreeSet::new();
        for e in &arguments {
            for pair in e.marks.windows(2) {
                if pair[0].1 == 3 && pair[1].1 == 4 {
                    let raw = e
                        .body
                        .get(pair[0].0.end..pair[1].0.start)
                        .ok_or("invalid ordered operands")?;
                    connections.insert(raw.split_whitespace().collect::<Vec<_>>().join(" "));
                }
            }
        }
        if connections.is_empty() {
            return Err("no ordered links".into());
        }
        Ok(Self {
            connections,
            operation: Head::fit(&operations, false, epochs)?,
            argument: Head::fit(&arguments, true, epochs)?,
            digest: hash.finalize().into(),
        })
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    /// A declaration and its supporting provisions may come from different
    /// source versions. Preserve duplicates by provenance, not as extra votes.
    pub fn define<'a>(
        &self,
        text: &SourceText<'_>,
        question: &PassageText,
        governing: impl IntoIterator<Item = (&'a SourceText<'a>, &'a PassageText)>,
    ) -> Result<Definition, String> {
        let query = text
            .text_at(question)
            .map_err(|e| e.to_string())?
            .to_owned();
        if query.trim().is_empty() {
            return Err("empty occurrence".into());
        }
        let mut scope = BTreeMap::new();
        let mut index = |source: &SourceText<'_>, span: &PassageText| -> Result<(), String> {
            let raw = source.text_at(span).map_err(|e| e.to_string())?;
            let chart = self.operation.read("", raw);
            for (i, scores) in chart.sites {
                let cite = source
                    .subpassage(span, chart.tokens[i].span.clone())
                    .map_err(|e| e.to_string())?;
                let key = crate::prefill::address(&cite)
                    .map_err(|e| e.to_string())?
                    .to_string();
                scope.entry((key, scores)).or_insert(Site { cite, scores });
            }
            Ok(())
        };
        index(text, question)?;
        for (source, span) in governing {
            index(source, span)?;
        }
        Ok(Definition {
            scope: scope.into_values().collect(),
            question: question.clone(),
            query,
            version: self.digest,
        })
    }

    /// Score the full cited publication independently of any contract parameter
    /// or settlement. Multiple publications of a fixing can be inspected together.
    pub fn read(
        &self,
        definition: &Definition,
        source: &SourceText<'_>,
        span: &PassageText,
    ) -> Result<Publication, String> {
        if self.digest != definition.version {
            return Err("mixed reader versions".into());
        }
        let body = source.text_at(span).map_err(|e| e.to_string())?;
        let chart = self.argument.read(&definition.query, body);
        let mut sites = Vec::new();
        let mut pairs = Vec::new();
        // A range is one constituent. Learn its separator from addressed spans.
        // Never combine a decision's lower endpoint with a dissenter's upper one.
        for (i, w) in chart.sites.windows(2).enumerate() {
            let gap = &body[chart.tokens[w[0].0].span.end..chart.tokens[w[1].0].span.start];
            if self
                .connections
                .contains(&gap.split_whitespace().collect::<Vec<_>>().join(" "))
            {
                pairs.push((i, i + 1));
            }
        }
        for (i, scores) in chart.sites {
            let range = chart.tokens[i].span.clone();
            let value = quantity(&body[range.clone()])
                .ok_or_else(|| format!("invalid numeric token {}", &body[range.clone()]))?;
            let cite = source.subpassage(span, range).map_err(|e| e.to_string())?;
            sites.push((Site { cite, scores }, value));
        }
        Ok(Publication {
            sites,
            pairs,
            question: definition.question.clone(),
            version: self.digest,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Ord, PartialOrd)]
pub enum Reduction {
    Least,
    Mean,
    Greatest,
}

impl Reduction {
    pub fn apply(self, a: &Q, b: &Q) -> Q {
        match self {
            Self::Least => a.min(b),
            Self::Mean => a.add(b).mul(&half()),
            Self::Greatest => a.max(b),
        }
    }
}

pub(super) fn half() -> Q {
    Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).expect("two"))
}

pub struct Fixing<'a> {
    pub value: Q,
    pub score: i64,
    pub direction: Sign,
    pub evidence: Vec<&'a PassageText>,
    pub operation: Option<Reduction>,
    pub interval: Option<(&'a Q, &'a Q)>,
    pub(super) occurrence: &'a PassageText,
}

impl Definition {
    pub fn operations(&self) -> BTreeMap<Reduction, Vec<&PassageText>> {
        let mut ops = BTreeMap::<_, Vec<_>>::new();
        for site in &self.scope {
            for winner in site.winners().filter(|&i| i != 0) {
                let op = [Reduction::Least, Reduction::Mean, Reduction::Greatest][winner - 1];
                ops.entry(op).or_default().push(&site.cite);
            }
        }
        ops
    }

    /// Enumerate the joint field bindings, including sites scoring below null.
    /// Score an entire assignment by its change in the structured linear energy
    /// against every site null. The two range ports must belong to the same edge.
    /// Changing a word outside that edge can still change its attribution score.
    pub fn candidates<'a>(
        &'a self,
        publication: &'a Publication,
    ) -> Result<Vec<Fixing<'a>>, String> {
        if self.version != publication.version || self.question != publication.question {
            return Err("unrelated publication chart".into());
        }
        let ops = self.operations();
        let mut points = Vec::new();
        if ops.is_empty() {
            for (site, value) in &publication.sites {
                for k in [1, 2] {
                    points.push(Fixing {
                        value: if k == 1 { value.clone() } else { value.neg() },
                        score: site.scores[k] - site.scores[0],
                        direction: if k == 1 { Sign::Pos } else { Sign::Neg },
                        evidence: vec![&site.cite],
                        interval: None,
                        operation: None,
                        occurrence: &self.question,
                    });
                }
            }
        } else {
            for &(i, j) in &publication.pairs {
                let (first, x) = &publication.sites[i];
                let (last, y) = &publication.sites[j];
                if x.compare(y) == Cmp::Greater {
                    continue;
                }
                let score = (first.scores[3] - first.scores[0]) + (last.scores[4] - last.scores[0]);
                for (&op, citations) in &ops {
                    let mut evidence = citations.clone();
                    evidence.extend([&first.cite, &last.cite]);
                    points.push(Fixing {
                        value: op.apply(x, y),
                        score,
                        evidence,
                        direction: Sign::Pos,
                        operation: Some(op),
                        interval: Some((x, y)),
                        occurrence: &self.question,
                    });
                }
            }
        }
        Ok(points)
    }

    /// A single prequential prediction for scoring one observation. Preserve ties.
    /// The prediction is not the support of a law over the candidates.
    pub fn predictions<'a>(
        &'a self,
        publication: &'a Publication,
    ) -> Result<Vec<Fixing<'a>>, String> {
        let mut candidates = self.candidates(publication)?;
        let best = candidates
            .iter()
            .map(|f| f.score)
            .max()
            .ok_or("no compatible assignment")?;
        if best <= 0 {
            return Err(format!("null not separated: {best}"));
        }
        candidates.retain(|f| f.score == best);
        Ok(candidates)
    }
}

impl Fixing<'_> {
    pub fn evaluate(&self, p: &Program, strike: &Q) -> Result<bool, String> {
        if p.clause() != self.occurrence {
            return Err("wrong declaration".into());
        }
        exercise(p, &self.value, strike)
    }
}

pub fn exercise(p: &Program, x: &Q, k: &Q) -> Result<bool, String> {
    if !p.proposition().is_some_and(|node| node.kind == "question") {
        return Err("expected a complete interrogative".into());
    }
    let [left, right] = p.inputs() else {
        return Err("not a two-input predicate".into());
    };
    let (measurement, parameter) = match (&left.kind, &right.kind) {
        (Kind::Measurement, Kind::Parameter) => (left, right),
        (Kind::Parameter, Kind::Measurement) => (right, left),
        _ => return Err("not a measurement/parameter pair".into()),
    };
    let result = p
        .evaluate([
            (measurement, Binding::Measurement(x.clone())),
            (parameter, Binding::Parameter(k.clone())),
        ])
        .map_err(|e| format!("{e:?}"))?;
    Ok(result[0].1)
}
