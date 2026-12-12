//! Bind a source-declared roster to cited subjects, without observing the outcome or
//! an unsigned margin. Compare against a publication of the same unit in the
//! supplied event scope. Period and source alignment are separate evidence.
use reading::corpus::Document;
use reading::induction::Parser;
use reading::joint::Joint;
use reading::program::{numeral, Binding};
use reading::source_text::SourceText;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;

fn field<'a>(obj: &'a Value, k: &str) -> Result<&'a str, String> {
    obj[k]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("missing {k}"))
}
fn check(parser: &Parser, row: &Value) -> Result<Value, String> {
    let raw = field(row, "text")?;
    let code = field(row, "code")?;
    let doc = Document::field(
        b"kalshi rules_primary",
        code.as_bytes(),
        Arc::from(raw.as_bytes()),
    )
    .map_err(|e| e.to_string())?;
    let text = SourceText::read(&doc).map_err(|e| e.to_string())?;
    let clause = text.cite(1, 0..raw.len()).map_err(|e| e.to_string())?;
    let mut facts = BTreeMap::new();
    for entry in row["publication"]["entries"]
        .as_array()
        .ok_or("no observations")?
    {
        if facts.insert(field(entry, "name")?, entry).is_some() {
            return Err("ambiguous subject".to_owned());
        }
    }
    let parsed = parser.with_roster(&text, &clause, &facts.keys().copied().collect())?;
    let mut alternatives = BTreeSet::new();
    let mut bindings = Vec::new();
    for program in &parsed.programs {
        let mut joint = Joint::default();
        let mut seen = BTreeSet::new();
        for input in program.inputs() {
            let frame = program.frame(input)?;
            if frame.argument(&text, "unit")? != field(&row["publication"], "unit")? {
                return Err("different publication unit".to_owned());
            }
            let name = frame.argument(&text, "subject")?;
            let fact = facts
                .get(name)
                .ok_or_else(|| format!("unbound name {name}"))?;
            let id = field(fact, "identifier")?;
            if !seen.insert(id) {
                return Err("one observation bound to two subjects".to_owned());
            }
            let amount = numeral(field(fact, "value")?.as_bytes()).ok_or("invalid measurement")?;
            joint.bind(input, Binding::Measurement(amount))?;
            bindings.push(json!([
                name,
                id,
                fact["value"],
                frame.argument(&text, "scope")?
            ]));
        }
        if seen.len() != facts.len() {
            return Err("incomplete assignment".to_owned());
        }
        let mut error = None;
        joint.visit(&[program], |_, effects| {
            let mut labels = Vec::new();
            for (node, active) in &effects[0] {
                if *active {
                    if node.kind != "resolution" {
                        error = Some("not a resolution".to_owned());
                    }
                    match text.text_at(&node.span) {
                        Ok(label) => labels.push(label.to_lowercase()),
                        Err(e) => error = Some(e.to_string()),
                    }
                }
            }
            alternatives.insert(labels);
        })?;
        if let Some(e) = error {
            return Err(e);
        }
    }
    if alternatives.len() != 1 {
        return Err("competing activations".to_owned());
    }
    let labels = alternatives.pop_first().ok_or("no support")?;
    if row["status"] != "finalized" {
        return Err("not final".to_owned());
    }
    let recorded = field(row, "recorded")?;
    let verdict = match labels.as_slice() {
        [] => "inactive",
        [label] if label == recorded => "consistent",
        [_] => "refuted",
        _ => "overlap",
    };
    Ok(json!({"verdict":verdict,"bindings":bindings,"recorded":recorded,"effects":labels}))
}
fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, head, records] = args.as_slice() else {
        return Err("subject_check CHECKPOINT HEAD SUBJECTS_JSONL".to_owned());
    };
    let parser = Parser::local(
        Path::new(checkpoint),
        &Path::new(head).join("clause.safetensors"),
    )?;
    let mut counts = BTreeMap::<String, usize>::new();
    let mut seen = BTreeSet::new();
    for line in std::fs::read_to_string(records)
        .map_err(|e| e.to_string())?
        .lines()
    {
        let row: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        let id = field(&row, "code")?;
        if !seen.insert(id.to_owned()) {
            return Err("repeated listing".to_owned());
        }
        let result = match check(&parser, &row) {
            Ok(v) => v,
            Err(e) => json!({"verdict":"failure","reason":e}),
        };
        *counts
            .entry(field(&result, "verdict")?.to_owned())
            .or_default() += 1;
        println!(
            "{}",
            json!({"listing":id,"page":row["page"],"row":row["row"],"board":row["board"],"publisher":row["publication"]["publisher"],"event":row["publication"]["event_id"],"reading":result})
        );
    }
    println!(
        "{}",
        json!({"counts":counts,"reader":reading::safetensors::hex(parser.digest())})
    );
    if seen.is_empty()
        || counts
            .keys()
            .any(|v| !matches!(v.as_str(), "consistent" | "inactive"))
    {
        return Err("incomplete or refuted".to_owned());
    }
    Ok(())
}
