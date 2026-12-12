//! Learn the lexical extent of an operator independently of the distances to
//! its arguments. A long or unusual subject should not reverse a known relation.
//! Training inputs are the same source annotations and interventions as the
//! contextual scorer. No challenge questions, answer labels or vendor keys.
use crate::measurement::align::{tokens, Example, Head};
use serde_json::Value;
use std::{collections::BTreeMap, sync::OnceLock};

const RELATIONS: [&str; 5] = ["lt", "le", "eq", "ge", "gt"];
type Tagger = Head<7>;
fn train() -> Result<Tagger, String> {
    let mut examples = BTreeMap::new();
    let policies: Value = serde_json::from_str(include_str!("../../training/interventions.json"))
        .map_err(|e| e.to_string())?;
    for row in include_str!("../../training/multi-train.jsonl").lines() {
        let r: Value = serde_json::from_str(row).map_err(|e| e.to_string())?;
        let nodes = r["nodes"].as_array().ok_or("invalid graph")?;
        if !nodes.iter().any(|n| n[0] == "question") {
            continue;
        }
        let text = r["text"].as_str().ok_or("missing question")?;
        let mut positions: Vec<_> = text.char_indices().map(|(i, _)| i).collect();
        positions.push(text.len());
        for (at, node) in nodes.iter().enumerate() {
            let Some(label) = RELATIONS.iter().position(|k| node[0] == *k) else {
                continue;
            };
            let offset = |v: &Value| {
                let index = usize::try_from(v.as_u64().ok_or("missing annotation offset")?)
                    .map_err(|_| "annotation overflow")?;
                positions
                    .get(index)
                    .copied()
                    .ok_or("invalid annotation offset")
            };
            let start = offset(&node[1])?;
            let end = offset(&node[2])?;
            if examples
                .insert(text.to_owned(), (start..end, label))
                .is_some()
            {
                return Err("expected one annotated order question".into());
            }
            for policy in policies.as_array().ok_or("invalid intervention set")? {
                let applies = policy["sites"]
                    .as_array()
                    .ok_or("no sites")?
                    .iter()
                    .any(|s| {
                        s["sha256"] == r["packed_sha256"]
                            && s["page"] == r["page"]
                            && s["node"] == at
                    });
                if !applies {
                    continue;
                }
                for sub in policy["substitutions"]
                    .as_array()
                    .ok_or("no substitutions")?
                {
                    let label = RELATIONS
                        .iter()
                        .position(|k| sub[0] == *k)
                        .ok_or("unknown operator type")?;
                    let phrase = sub[1].as_str().ok_or("operator occurrence")?;
                    let mut variant = text.to_owned();
                    variant.replace_range(start..end, phrase);
                    let target = (start..start + phrase.len(), label);
                    if examples
                        .insert(variant, target.clone())
                        .is_some_and(|prev| prev != target)
                    {
                        return Err("inconsistent role supervision".into());
                    }
                }
            }
        }
    }
    let mut rows = Vec::new();
    for (text, (range, label)) in &examples {
        let mut marks = Vec::new();
        for token in tokens(text) {
            if range.contains(&token.span.start) {
                let role = if token.span.end == range.end {
                    label + 2
                } else {
                    1
                };
                marks.push((token.span, role));
            }
        }
        if !marks.iter().any(|(_, role)| *role > 1) {
            return Err("incomplete operator span".into());
        }
        rows.push(Example {
            question: "",
            body: text,
            marks,
        });
    }
    Tagger::fit(&rows, false, 200)
}

pub(crate) fn model() -> Result<&'static Tagger, String> {
    static MODEL: OnceLock<Result<Tagger, String>> = OnceLock::new();
    MODEL.get_or_init(train).as_ref().map_err(Clone::clone)
}

pub(super) fn read(text: &str) -> Result<Vec<(usize, usize, &'static str)>, String> {
    let chart = model()?.read("", text);
    let mut hits = Vec::new();
    let mut start = None;
    let mut depth = 0;
    for (t, scores) in chart.sites {
        let span = &chart.tokens[t].span;
        let name = &text[span.clone()];
        if name == "[" {
            depth += 1;
        }
        if depth > 0 {
            if name == "]" {
                depth -= 1;
            }
            start = None;
            continue;
        }
        let best = scores
            .iter()
            .copied()
            .max()
            .ok_or("missing terminal scores")?;
        let first = match start {
            Some(prefix) => prefix,
            None => span.start,
        };
        for (i, op) in RELATIONS.iter().enumerate() {
            if scores[i + 2] == best && best > scores[0] {
                hits.push((first, span.end, *op));
            }
        }
        if scores[1] == best && best > scores[0] {
            start.get_or_insert(span.start);
        } else {
            start = None;
        }
    }
    Ok(hits)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn changing_the_subject_does_not_reverse_operator_polarity() {
        // Complete contrast set; do not infer a guard from a disjunction
        // embedded in the subject or from an unfilled variable slot.
        for (page, op, relation) in [
            ("CP", "more than", "gt"),
            ("SPI", "more than", "gt"),
            ("H", "exceed", "gt"),
            ("A", "exceed", "gt"),
        ] {
            let record = include_str!("../../training/ordering.jsonl")
                .lines()
                .map(|s| serde_json::from_str::<Value>(s).unwrap())
                .find(|r| r["file"] == format!("{page}TermsandConditions.pdf.gz"))
                .unwrap();
            let text = record["text"].as_str().unwrap();
            for (word, kind) in [
                (op, relation),
                ("fall below", "lt"),
                ("meet or exceed", "ge"),
                ("equal", "eq"),
            ] {
                let (prefix, _) = text.rsplit_once(op).unwrap();
                let pos = prefix.len();
                let mut edited = text.to_owned();
                edited.replace_range(pos..pos + op.len(), word);
                let sites = read(&edited).unwrap();
                assert!(
                    sites
                        .iter()
                        .any(|&(i, j, k)| j == pos + word.len() && i <= pos && k == kind),
                    "{edited}: {sites:?}"
                );
            }
        }
    }
}
