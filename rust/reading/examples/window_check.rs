//! Audit conditional semantics of price windows. Only the description goes to the parser.
//! Join published figures by the induced measurement method, not by which side won. Report
//! direct and cross-publication readings separately, retaining every witness for each join.
//! Usage: window_check CHECKPOINT HEAD_DIR WINDOWS_JSONL

use burn::prelude::Device;
use exact::decimal::{self, Exponents};
use exact::name::{Scoped, Source};
use exact::num::Q;
use exact::schema::{Digest, SourceVersion};
use reading::corpus::Document;
use reading::induction::Parser;
use reading::measurement::{Coordinate, Evidence};
use reading::program::{Binding, Kind, Program};
use reading::safetensors::hex;
use reading::source_text::SourceText;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::sync::Arc;

type Witness = (String, u64, String, usize, String);
struct Reading {
    program: Program,
    coordinates: Vec<Coordinate>,
    values: Vec<Option<(Q, Witness)>>,
    outcomes: BTreeMap<usize, String>,
}

fn field<'a>(record: &'a Value, key: &str) -> Result<&'a str, String> {
    record[key]
        .as_str()
        .filter(|x| !x.is_empty())
        .ok_or_else(|| format!("missing {key}"))
}

fn index(program: Program, text: &SourceText<'_>, record: &Value) -> Result<Reading, String> {
    let observations = record["observations"]
        .as_array()
        .ok_or("missing observations")?;
    let mut coordinates = Vec::new();
    let mut assigned = BTreeSet::new();
    let published = program
        .at_published_values(text)
        .map_err(|e| format!("{e:?}"))?;
    let mut outcomes = BTreeMap::new();
    let mut precision = BTreeSet::new();
    for (&anchor, node) in program.nodes() {
        let quote = text.text_at(&node.span).map_err(|e| e.to_string())?;
        if node.kind == "places" {
            precision.insert(quote.parse::<u64>().map_err(|e| e.to_string())?);
        }
        if node.kind == "resolution" {
            outcomes.insert(anchor, quote.to_owned());
        }
    }
    if precision.len() != 1 || precision.first().copied() != record["places"].as_u64() {
        return Err("precision disagrees with published metadata".to_owned());
    }
    let denominations: BTreeSet<_> = observations
        .iter()
        .filter_map(|o| o["currency"].as_str())
        .collect();
    if denominations.len() != 1 {
        return Err("the observed prices do not establish one denomination".to_owned());
    }
    let unit = denominations.first().ok_or("missing currency")?;
    for input in published.inputs() {
        if !matches!(input.kind, Kind::Measurement) {
            return Err("additional semantic input required".to_owned());
        }
        let range = text
            .relative_range(program.clause(), &input.cite)
            .map_err(|e| e.to_string())?;
        let mut matched = None;
        for (index, observation) in observations.iter().enumerate() {
            let at = |k: usize| {
                usize::try_from(
                    observation["bytes"][k]
                        .as_u64()
                        .ok_or("missing timestamp address")?,
                )
                .map_err(|e| e.to_string())
            };
            let start = at(0)?;
            let end = at(1)?;
            if start >= end {
                return Err("invalid timestamp address".to_owned());
            }
            if range.start <= start && end <= range.end && matched.replace(index).is_some() {
                return Err("multiple timestamps in operand".to_owned());
            }
        }
        let at = matched.ok_or("operand does not identify an observed time")?;
        if !assigned.insert(at) {
            return Err("two operands name the same instant".to_owned());
        }
        coordinates.push((
            at,
            Coordinate {
                publisher: "polymarket-us".to_owned(),
                series: field(record, "index")?.to_owned(),
                valid_at: field(&observations[at], "at")?.to_owned(),
                unit: (*unit).to_owned(),
                method: program.method(text, &input.cite)?,
            },
        ));
    }
    if assigned.len() != observations.len() {
        return Err("declared observation absent from graph".to_owned());
    }
    // Keep the program's slot order and reorder only the evidence, using the cited addresses.
    let coordinates = coordinates
        .into_iter()
        .map(|(index, key)| {
            let raw = &observations[index];
            let value = match raw.get("value").ok_or("missing value field")? {
                Value::Null => None,
                Value::String(value) => Some((
                    decimal::read(value.as_bytes(), Exponents::None).ok_or("invalid decimal")?,
                    (
                        field(record, "sha256")?.to_owned(),
                        record["row"].as_u64().ok_or("page row")?,
                        field(record, "slug")?.to_owned(),
                        index,
                        value.clone(),
                    ),
                )),
                Value::Number(_) | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {
                    return Err("unexpected observation encoding".to_owned())
                }
            };
            Ok((key, value))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let (keys, values) = coordinates.into_iter().unzip();
    Ok(Reading {
        program: published,
        coordinates: keys,
        outcomes,
        values,
    })
}

fn compile(parser: &Parser, record: &Value) -> Result<Vec<Reading>, String> {
    let raw = field(record, "text")?;
    let digest = Digest::from_bytes(&Sha256::digest(raw.as_bytes())).ok_or("digest")?;
    let source = Source::of(Scoped::of(
        b"public description",
        field(record, "slug")?.as_bytes(),
    ));
    let document = Document::of(SourceVersion { source, digest }, Arc::from(raw.as_bytes()))
        .map_err(|e| e.to_string())?;
    let text = SourceText::read(&document).map_err(|e| e.to_string())?;
    let passage = text.cite(1, 0..raw.len()).map_err(|e| e.to_string())?;
    let compiled = parser.compile(&text, &passage)?;
    compiled
        .programs
        .into_iter()
        .map(|program| index(program, &text, record))
        .collect()
}

fn check(
    readings: &[Reading],
    evidence: &Evidence<Witness>,
) -> Result<(String, BTreeSet<Witness>), String> {
    let mut outcomes = BTreeSet::new();
    let mut inferred = BTreeSet::new();
    for reading in readings {
        let mut bindings = Vec::new();
        for ((input, coordinate), direct) in reading
            .program
            .inputs()
            .iter()
            .zip(&reading.coordinates)
            .zip(&reading.values)
        {
            let observed = match evidence.observations(coordinate) {
                [unique] => unique,
                [] => return Err("issuer value absent".to_owned()),
                [_, _, ..] => {
                    return Err("conflicting publications on common coordinate".to_owned())
                }
            };
            if direct.is_none() {
                inferred.extend(observed.witnesses.iter().cloned());
            }
            bindings.push((input, Binding::Measurement(observed.value.clone())));
        }
        let mut labels = Vec::new();
        for (node, active) in reading
            .program
            .evaluate(bindings)
            .map_err(|e| format!("{e:?}"))?
        {
            if active {
                let (&at, _) = reading
                    .program
                    .nodes()
                    .iter()
                    .find(|(_, choice)| std::ptr::eq(node, *choice))
                    .ok_or("missing node identity")?;
                labels.push(
                    reading
                        .outcomes
                        .get(&at)
                        .ok_or("active effect is not a resolution")?
                        .clone(),
                );
            }
        }
        let [label] = labels.as_slice() else {
            return Err("expected one active resolution".to_owned());
        };
        outcomes.insert(label.clone());
    }
    if outcomes.len() != 1 {
        return Err("programs disagree on the observation".to_owned());
    }
    Ok((outcomes.pop_first().ok_or("no active outcome")?, inferred))
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, head, windows] = args.as_slice() else {
        return Err("usage: window_check CHECKPOINT HEAD_DIR WINDOWS_JSONL".to_owned());
    };
    let schema = Path::new(env!("CARGO_MANIFEST_DIR")).join("spans.json");
    let parser = Parser::load(
        Path::new(checkpoint),
        &schema,
        &Path::new(head).join("clause.safetensors"),
        Device::default(),
    )?;
    let mut counts = BTreeMap::<String, usize>::new();
    let mut failures = 0;
    let mut evidence = Evidence::default();
    let mut targets = Vec::new();
    let mut compiled = 0;
    for line in BufReader::new(File::open(windows).map_err(|e| e.to_string())?).lines() {
        let record: Value =
            serde_json::from_str(&line.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        let target = record["target"].as_bool().ok_or("target role")?;
        let result = compile(&parser, &record).and_then(|readings| {
            let first = readings.first().ok_or("no interpretation")?;
            if readings.iter().any(|r| r.coordinates != first.coordinates) {
                return Err("coordinate interpretation differs".to_owned());
            }
            for (coordinate, value) in first.coordinates.iter().zip(&first.values) {
                if let Some((price, witness)) = value {
                    evidence.observe(coordinate.clone(), price.clone(), witness.clone());
                }
            }
            compiled += 1;
            Ok(readings)
        });
        if target {
            targets.push((record, result));
        } else if let Err(error) = result {
            failures += 1;
            println!("{}", json!({"witness":record["slug"],"failure":error}));
        }
    }
    for (record, result) in targets {
        let status = match result.and_then(|readings| check(&readings, &evidence)) {
            Ok((label, witnesses)) => {
                let route = if witnesses.is_empty() {
                    "direct"
                } else {
                    println!("{}", json!({"slug":record["slug"],"witnesses":witnesses}));
                    "inferred"
                };
                let expected = field(&record, "expected_resolution")?;
                if label != expected {
                    failures += 1;
                    println!(
                        "{}",
                        json!({"target":record["slug"],"failure":"resolution differs from named settlement", "activated":label,"expected":expected,"receipt":record["receipt"]})
                    );
                }
                format!("{route} | {label} | {}", field(&record, "winner")?)
            }
            Err(error) => {
                failures += 1;
                println!("{}", json!({"target":record["slug"],"failure":error}));
                error
            }
        };
        *counts.entry(status).or_default() += 1;
    }
    println!(
        "{}",
        json!({"reader":hex(parser.digest()),"compiled_records":compiled,"route | resolution | recorded side":counts,"failures":failures})
    );
    if failures != 0 || counts.is_empty() {
        return Err("window audit is incomplete".to_owned());
    }
    Ok(())
}
