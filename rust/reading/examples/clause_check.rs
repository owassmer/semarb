//! Compare native clause induction to the published-encoder training runtime and the held-out
//! graph annotations. Only the verbatim source, not the reference edges, reaches the parser.
//! Usage: clause_check CHECKPOINT_DIR HEAD_DIR

use burn::prelude::Device;
use exact::name::{Scoped, Source};
use exact::schema::{Digest, SourceVersion};
use reading::corpus::Document;
use reading::induction::{Parser, Role};
use reading::program::Program;
use reading::safetensors::{file_digest, hex, Tensors};
use reading::source_text::SourceText;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;

const ANNOTATIONS: &str = concat!(
    include_str!("../training/test.jsonl"),
    include_str!("../training/multi-test.jsonl")
);

type Edge = (Role, usize, usize);

/// Compare all cited spans and all directed attachments, not just the resulting payout.
fn graph(
    program: &Program,
    chart: &reading::induction::Chart<'_>,
) -> Result<BTreeSet<Edge>, String> {
    let mut graph = BTreeSet::new();
    let mut terminals = BTreeMap::new();
    for (&anchor, node) in program.nodes() {
        let mut last = None;
        for end in anchor + 1..=chart.word_count() {
            if chart.quote(anchor..end)? == node.span {
                last = Some(end - 1);
                break;
            }
        }
        let last = last.ok_or("node has no exact span in the chart")?;
        terminals.insert(anchor, last);
        graph.insert((Role::Span(node.kind.clone()), anchor, last));
    }
    for (&anchor, node) in program.nodes() {
        for (name, &target) in &node.arguments {
            graph.insert((Role::End(name.clone()), anchor, terminals[&target]));
            graph.insert((Role::Arc(name.clone()), anchor, target));
        }
    }
    Ok(graph)
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, head] = args.as_slice() else {
        return Err("usage: clause_check CHECKPOINT_DIR HEAD_DIR".to_owned());
    };
    let head = Path::new(head);
    let schema = Path::new(env!("CARGO_MANIFEST_DIR")).join("spans.json");
    let parser = Parser::load(
        Path::new(checkpoint),
        &schema,
        &head.join("clause.safetensors"),
        Device::default(),
    )?;
    let reference =
        Tensors::open(&head.join("clause-check.safetensors")).map_err(|e| e.to_string())?;
    if reference.metadata().get("test")
        != Some(&hex(&Sha256::digest(ANNOTATIONS.as_bytes()).into()))
    {
        return Err("test annotations differ from the reference's".to_owned());
    }
    if reference.metadata().get("head")
        != Some(&hex(
            &file_digest(&head.join("clause.safetensors")).map_err(|e| e.to_string())?
        ))
    {
        return Err("the reference was produced by a different clause head".to_owned());
    }
    let mut typed_exact = 0;
    let mut maximum = 0.0_f32;
    let mut graphs = 0;
    let mut exact = 0;
    let mut correct = 0;
    let mut missed = 0;
    let mut extra = 0;
    let mut values = 0;
    let mut documents = Vec::new();
    for line in ANNOTATIONS.lines() {
        let example: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        let original = example["text"].as_str().ok_or("record has no text")?;
        let digest = Digest::from_bytes(&Sha256::digest(original.as_bytes())).ok_or("digest")?;
        let source = Source::of(Scoped::of(b"test passage", &digest.lower_hex()));
        let doc = Document::of(
            SourceVersion { source, digest },
            Arc::from(original.as_bytes()),
        )
        .map_err(|e| e.to_string())?;
        documents.push(doc);
    }
    let texts = documents
        .iter()
        .map(|doc| SourceText::read(doc).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let passages = texts
        .iter()
        .zip(&documents)
        .map(|(text, doc)| {
            text.cite(1, 0..doc.bytes().len())
                .map_err(|e| e.to_string())
        })
        .collect::<Result<Vec<_>, _>>()?;
    let rows: Vec<_> = texts.iter().zip(&passages).collect();
    let batch = parser.read_batch(&rows)?;
    let reverse = parser.read_batch(&rows.iter().copied().rev().collect::<Vec<_>>())?;
    if batch.len() != rows.len() || reverse.len() != rows.len() {
        return Err("incomplete clause batch".to_owned());
    }
    let mut max_batch_error = 0_f32;
    for (k, (text, passage)) in rows.into_iter().enumerate() {
        let chart = parser.read(text, passage)?;
        let batched = &batch[k];
        let reversed = &reverse[reverse.len() - 1 - k];
        if batched.logits().len() != chart.logits().len()
            || !batched
                .logits()
                .iter()
                .map(|x| x.to_bits())
                .eq(reversed.logits().iter().map(|x| x.to_bits()))
        {
            return Err(format!("case {k}: permuting the batch changed a score"));
        }
        for (batched, single) in batched.logits().iter().zip(chart.logits()) {
            max_batch_error = max_batch_error.max((batched - single).abs());
            if (*batched > 0.0) != (*single > 0.0) {
                return Err(format!("case {k}: batching changed the graph"));
            }
        }
        let n = chart.word_count();
        let mut compiled = Vec::new();
        let mut refusals = Vec::new();
        if let Err(reason) = chart.visit_programs(|interpretation| match interpretation {
            Ok(p) => compiled.push(p),
            Err(reason) => refusals.push(format!("{reason:?}")),
        }) {
            refusals.push(format!("{reason:?}"));
        }
        let mut target = BTreeSet::new();
        let (ids, _) = reference
            .i64(&format!("ids.{k}"))
            .map_err(|e| e.to_string())?;
        if !ids
            .iter()
            .copied()
            .eq(chart.ids().iter().copied().map(i64::from))
        {
            return Err(format!("case {k}: mismatched tokenization"));
        }
        let (expected, shape) = reference
            .f32_any(&format!("logits.{k}"))
            .map_err(|e| e.to_string())?;
        if shape != [chart.roles().len(), n, n] || expected.len() != chart.logits().len() {
            return Err(format!("case {k}: chart shape"));
        }
        for (actual, expected) in chart.logits().iter().zip(&expected) {
            let delta = (actual - expected).abs();
            if !delta.is_finite() {
                return Err("nonfinite discrepancy".to_owned());
            }
            maximum = maximum.max(delta);
        }
        values += expected.len();
        let truth = reference
            .f32(&format!("truth.{k}"), &shape)
            .map_err(|e| e.to_string())?;
        let mut errors = Vec::new();
        for edge in chart.factors() {
            let role = chart
                .roles()
                .iter()
                .position(|r| r == edge.role)
                .ok_or("role")?;
            let actual = edge.logit > 0.0;
            let expected = truth[(role * n + edge.first) * n + edge.second] > 0.0;
            if expected {
                target.insert((edge.role.clone(), edge.first, edge.second));
            }
            match (actual, expected) {
                (true, true) => correct += 1,
                (false, false) => continue,
                (true, false) => extra += 1,
                (false, true) => missed += 1,
            }
            if actual != expected {
                let quote = |start, end| {
                    let cite = chart.quote(start..end)?;
                    text.text_at(&cite)
                        .map(str::to_owned)
                        .map_err(|e| e.to_string())
                };
                let evidence = match edge.role {
                    Role::Span(_) => vec![quote(edge.first, edge.second + 1)?],
                    Role::Arc(_) | Role::End(_) => vec![
                        quote(edge.first, edge.first + 1)?,
                        quote(edge.second, edge.second + 1)?,
                    ],
                };
                errors.push(json!({"role":format!("{:?}",edge.role),"quote":evidence,"expected":expected,"logit":edge.logit}));
            }
        }
        let complete = compiled.len() == 1 && graph(&compiled[0], &chart)? == target;
        typed_exact += usize::from(complete);
        println!(
            "{}",
            json!({"case":k,"errors":errors,"typed_exact":complete,"programs":compiled.len(),"invalid_candidates":refusals})
        );
        graphs += 1;
        if errors.is_empty() {
            exact += 1;
        }
    }
    println!(
        "{}",
        json!({"reader":hex(parser.digest()),"graphs":graphs,"exact_graphs":exact,"exact_typed_programs":typed_exact,"correct_factors":correct,"missing":missed,"extra":extra,"logits":values,"max_absolute_error":maximum})
    );
    println!(
        "batch reversal bit-identical; maximum batch versus singleton error {max_batch_error:.3e}"
    );
    if graphs == 0 || maximum > 1e-3 || max_batch_error > 1e-3 {
        return Err("native head parity failure".to_owned());
    }
    if typed_exact != graphs {
        return Err("typed graph annotation disagreement".to_owned());
    }
    if exact != graphs {
        return Err("raw model graph annotation disagreement".to_owned());
    }
    Ok(())
}
