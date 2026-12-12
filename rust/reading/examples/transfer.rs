//! Independent documents supply meaning, declaration parameters and realized
//! measurements. Freeze the readers before opening the observation file. Run with
//! transfer CHECKPOINT HEAD_DIR DECLARATIONS OBSERVATIONS VERDICTS.
use reading::{
    corpus::Document,
    induction::Parser,
    program::{numeral, Binding, Kind, Program},
    safetensors::hex,
    source_text::SourceText,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{BufRead, BufReader, BufWriter, Write},
    path::Path,
    sync::Arc,
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn field<'a>(obj: &'a Value, name: &str) -> Result<&'a str> {
    obj[name]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("empty {name}").into())
}
struct Reading {
    programs: Vec<Program>,
    doc: Document,
}
fn compile(parser: &Parser, row: &Value) -> Result<Reading> {
    let raw = field(row, "text")?;
    let doc = Document::field(
        field(row, "issuer")?.as_bytes(),
        field(row, "key")?.as_bytes(),
        Arc::from(raw.as_bytes()),
    )?;
    let text = SourceText::read(&doc)?;
    let passage = text.cite(1, 0..raw.len())?;
    let compiled = parser.compile(&text, &passage)?;
    let programs = compiled.programs;
    Ok(Reading { programs, doc })
}
fn exercise(reading: &Reading, row: &Value) -> Result<BTreeSet<bool>> {
    let text = SourceText::read(&reading.doc)?;
    let measured = numeral(field(row, "measurement")?.as_bytes()).ok_or("invalid measurement")?;
    let strike = numeral(field(row, "strike")?.as_bytes()).ok_or("invalid strike")?;
    let mut results = BTreeSet::new();
    for p in &reading.programs {
        let mut measurements = 0;
        let mut parameters = 0;
        let mut bindings = Vec::new();
        for input in p.inputs() {
            let v = match input.kind {
                Kind::Measurement => {
                    measurements += 1;
                    Binding::Measurement(measured.clone())
                }
                Kind::Parameter => {
                    parameters += 1;
                    Binding::Parameter(strike.clone())
                }
                Kind::Boundary { .. }
                | Kind::Midpoint { .. }
                | Kind::Samples { .. }
                | Kind::Proposition => return Err("other dependencies".into()),
            };
            bindings.push((input, v));
        }
        for node in p.nodes().values().filter(|n| n.kind == "literal") {
            if numeral(text.text_at(&node.span)?.as_bytes()).as_ref() != Some(&strike) {
                return Err("literal disagrees with declaration".into());
            }
            parameters += 1;
        }
        if (measurements, parameters) != (1, 1) {
            return Err("not one fixing and one strike".into());
        }
        let effects = p.evaluate(bindings).map_err(|e| format!("{e:?}"))?;
        if p.proposition().is_some() {
            results.insert(effects[0].1);
        } else {
            let mut active = Vec::new();
            for (node, holds) in effects {
                if node.kind != "resolution" {
                    return Err("non-resolution effect".into());
                }
                if holds {
                    active.push(text.text_at(&node.span)?);
                }
            }
            let [label] = active.as_slice() else {
                return Err("not a unique resolution".into());
            };
            if *label == field(row, "true_label")? {
                results.insert(true);
            } else if *label == field(row, "false_label")? {
                results.insert(false);
            } else {
                return Err("unknown side identity".into());
            }
        }
    }
    Ok(results)
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, head, declarations, observations, out] = args.as_slice() else {
        return Err("transfer CHECKPOINT HEAD DECLARATIONS OBSERVATIONS OUT".into());
    };
    let parser = Parser::local(
        Path::new(checkpoint),
        &Path::new(head).join("clause.safetensors"),
    )?;
    let mut programs = BTreeMap::new();
    let mut sink = BufWriter::new(File::create_new(out)?);
    for line in BufReader::new(File::open(declarations)?).lines() {
        let record: Value = serde_json::from_str(&line?)?;
        let key = field(&record, "key")?;
        let read = compile(&parser, &record).map_err(|e| e.to_string());
        if let Err(e) = &read {
            writeln!(sink, "{}", json!({"key":key,"failure":e}))?;
        }
        let identity = (field(&record, "issuer")?.to_owned(), key.to_owned());
        if programs.insert(identity, read).is_some() {
            return Err("duplicate declaration".into());
        }
    }
    let reader = hex(parser.digest());
    drop(parser);
    let mut counts = BTreeMap::<String, usize>::new();
    let mut errors = 0;
    let mut seen = BTreeSet::new();
    for line in BufReader::new(File::open(observations)?).lines() {
        let record: Value = serde_json::from_str(&line?)?;
        let key = field(&record, "key")?;
        let id = field(&record, "id")?;
        let issuer = field(&record, "issuer")?;
        if !seen.insert((issuer.to_owned(), id.to_owned())) {
            return Err("repeated observation identity".into());
        }
        let identity = (issuer.to_owned(), key.to_owned());
        let verdict = match programs.get(&identity) {
            _ if record.get("reason").is_some() => field(&record, "reason")?,
            None => "no_text",
            Some(Err(_)) => "compiler_failure",
            Some(Ok(p)) => match exercise(p, &record) {
                Err(e) => {
                    writeln!(sink, "{}", json!({"id":id,"binding_error":e.to_string()}))?;
                    "binding_failure"
                }
                Ok(s) if s.len() != 1 => "competing",
                Ok(s) => {
                    let positive = record["affirmative"]
                        .as_bool()
                        .ok_or("missing named side")?;
                    let observed = record["observed"]
                        .as_bool()
                        .ok_or("no binary observation")?;
                    let truth = *s.first().ok_or("missing program")?;
                    if (truth == positive) == observed {
                        "agreement"
                    } else {
                        "contradiction"
                    }
                }
            },
        };
        let bucket = format!("{}/{verdict}", field(&record, "issuer")?);
        *counts.entry(bucket).or_default() += 1;
        if verdict != "agreement" {
            errors += 1;
        }
        writeln!(
            sink,
            "{}",
            json!({"issuer":issuer,"id":id,"key":key,"verdict":verdict,"source":record["sha256"],"row":record["row"]})
        )?;
    }
    sink.flush()?;
    println!(
        "{}",
        json!({"reader":reader,"declarations":programs.len(),"counts":counts,"observations":seen.len()})
    );
    if errors > 0 || seen.is_empty() || programs.values().any(|p| p.is_err()) {
        return Err("unreproduced observations".into());
    }
    Ok(())
}
