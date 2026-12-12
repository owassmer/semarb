//! Offline attachment calibration. Supply a public text-only evidence bundle, not a
//! listing row: no strike fields, candidate pairs, labels or settlement enter this path.
//! This local experiment conditions on exactly the supplied passages, not a certification
//! of transitive legal closure. The teacher receives no credentials or non-public data
//! in the question state. A dry run emits the exact requests without calling the endpoint.
use reading::corpus::{Corpus, Document};
use reading::induction::Parser;
use reading::joint::{dependency, Joint, Row};
use reading::prefill::{Deployment, Premises};
use reading::program::{numeral, Binding};
use reading::safetensors::hex;
use reading::source_text::SourceText;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [checkpoint, head, bundle, alias, model, version, mode] = args.as_slice() else {
        return Err(
            "joint_teacher CHECKPOINT HEAD_DIR TEXT_BUNDLE ALIAS MODEL VERSION dry|MEMO_DIR".into(),
        );
    };
    let parser = Parser::local(
        Path::new(checkpoint),
        &Path::new(head).join("clause.safetensors"),
    )?;
    let deployment = Deployment {
        requested: alias.clone(),
        model: model.clone(),
        version: version.clone(),
    };
    for line in std::fs::read_to_string(bundle)?.lines() {
        let item: Value = serde_json::from_str(line)?;
        let mut corpus = Corpus::default();
        let mut roots = Vec::new();
        let mut passages = Vec::new();
        for field in item["documents"].as_array().ok_or("documents")? {
            let raw = field["text"].as_str().ok_or("text")?;
            let doc = Document::field(
                field["registry"].as_str().ok_or("registry")?.as_bytes(),
                field["code"].as_str().ok_or("code")?.as_bytes(),
                Arc::from(raw.as_bytes()),
            )?;
            if roots.contains(&doc.version().source) {
                return Err("competing text versions".into());
            }
            roots.push(doc.version().source.clone());
            passages.push(SourceText::read(&doc)?.cite(1, 0..raw.len())?);
            corpus.file(doc, vec![])?;
        }
        let scope = corpus.close(&roots);
        let (clause, governing) = passages.split_first().ok_or("no operative text")?;
        let source = SourceText::read(scope.document(&clause.original().version)?)?;
        let read = parser.compile(&source, clause)?;
        let premises = Premises {
            cut: item["cut"].as_u64().ok_or("cut")?,
            when: &[],
            bindings: &[],
            governing,
        };
        for program in &read.programs {
            let graph = read
                .chart
                .attachments(program)
                .map_err(|e| format!("{e:?}"))?;
            let joint = graph.question(&deployment, &scope, &premises)?;
            let mut requests = Vec::new();
            if let Some(q) = joint.question() {
                let mut row = json!({"digest":hex(&q.digest()),"request":q.request()});
                if mode != "dry" {
                    let reply = judge::comparison_reply(q, Path::new(mode))?;
                    row["law"] = json!(q.read(&reply)?);
                    // Only after the response: run each graph under each declared
                    // observation hypothesis. No one field is assumed to outrank another.
                    if let Some(facts) = item.get("publications") {
                        let facts = facts.as_array().ok_or("invalid publications")?;
                        let support = joint.project(Some(&reply), |p| {
                            let mut inputs = Joint::default();
                            let mut hits = std::collections::BTreeSet::new();
                            for input in p.inputs() {
                                let frame = p.frame(input)?;
                                let mut rows = Vec::new();
                                for (i, fact) in facts.iter().enumerate() {
                                    let attributes = fact["attributes"]
                                        .as_object()
                                        .filter(|attrs| !attrs.is_empty())
                                        .ok_or("uncited publication")?;
                                    let mut same = true;
                                    for (role, value) in attributes {
                                        same &= frame.argument(&source, role)?
                                            == value.as_str().ok_or("attribute")?;
                                    }
                                    if !same {
                                        continue;
                                    }
                                    if !hits.insert(i) {
                                        return Err("publication matches multiple operands".into());
                                    }
                                    let key = dependency(&input.cite, "publication")?;
                                    let amount = numeral(
                                        fact["value"].as_str().ok_or("decimal text")?.as_bytes(),
                                    )
                                    .ok_or("decimal")?;
                                    rows.push(Row {
                                        choices: BTreeMap::from([(
                                            key,
                                            fact["address"].as_str().ok_or("address")?.to_owned(),
                                        )]),
                                        inputs: vec![(input, Binding::Measurement(amount))],
                                    });
                                }
                                inputs.factor(rows)?;
                            }
                            if hits.len() != facts.len() {
                                return Err("unused publication".into());
                            }
                            Ok(inputs)
                        })?;
                        let mut outcomes = Vec::new();
                        for (assignment, effects) in support.effects {
                            let choices: BTreeMap<_, _> =
                                assignment.iter().map(|(k, v)| (hex(k), v)).collect();
                            let mut active = Vec::new();
                            for (node, fired) in effects {
                                if fired {
                                    active.push(source.text_at(&node.span)?);
                                }
                            }
                            outcomes.push(json!({"assignment":choices,"active":active}));
                        }
                        row["effects"] = json!(outcomes);
                    }
                }
                requests.push(row);
            }
            for site in program.interval_questions(&deployment, &scope, &premises)? {
                let q = site.question;
                let mut row = json!({"digest":hex(&q.digest()),"request":q.request()});
                if mode != "dry" {
                    let law = judge::comparison(&q, Path::new(mode))?;
                    row["law"] = json!(law
                        .iter()
                        .map(|(atom, p)| (atom.lower, atom.upper, p))
                        .collect::<Vec<_>>());
                }
                requests.push(row);
            }
            println!(
                "{}",
                json!({"reader":hex(parser.digest()),"bindings":joint.programs().len(),"requests":requests})
            );
        }
    }
    Ok(())
}
