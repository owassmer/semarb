//! Blind replay of an induced conditional on the venue's stated figure. No rule, bound,
//! operator, argument pair, settlement or training graph is supplied to the parser. The
//! diagnostic checks implications, not converses or full cash law. It never assigns a
//! numeric observation to several distinct measurement coordinates.
//!
//! clause_replay CHECKPOINT HEAD_DIR OUT_JSONL PAGE.json.gz ...

mod support;
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::Instant;

use burn::prelude::Device;
use codec::{decode_frame, gzip::decode_gzip};
use exact::schema::ParamValue;
use reading::corpus::Document;
use reading::induction::Parser;
use reading::safetensors::hex;
use reading::source_text::SourceText;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use view::{Event, Stamp, View};

#[derive(Default)]
struct Stats {
    pages: usize,
    raw: usize,
    compiled: usize,
    candidates: usize,
    invalid: usize,
    timings: Vec<u128>,
    counts: BTreeMap<&'static str, usize>,
}

fn run_page(
    parser: &Parser,
    path: &Path,
    out: &mut impl Write,
    stats: &mut Stats,
) -> Result<(), String> {
    let packed = fs::read(path).map_err(|e| e.to_string())?;
    let digest = hex(&Sha256::digest(&packed).into());
    let bytes = decode_gzip(&packed).map_err(|e| e.to_string())?;
    let page: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    let markets = page["markets"].as_array().ok_or("missing markets")?;
    let calendar = support::calendar();
    let mut observations = View::new();
    let mut declarations = Vec::new();
    for (seq, event) in decode_frame("kalshi", "rest/markets", "", 0, &bytes)
        .map_err(|e| e.to_string())?
        .into_iter()
        .enumerate()
    {
        if matches!(event, Event::ListingDeclared { .. }) {
            declarations.push(event);
        } else {
            let cut = u64::try_from(seq).map_err(|e| e.to_string())?;
            observations.apply(
                cut,
                Stamp {
                    wall_ns: 0,
                    monotonic_ns: 0,
                },
                &event,
            );
        }
    }
    if declarations.len() != markets.len() {
        return Err("decoded declaration count differs from source".to_owned());
    }
    for (row, (raw, event)) in markets.iter().zip(declarations).enumerate() {
        let Event::ListingDeclared {
            listing, params, ..
        } = event
        else {
            return Err("expected declaration".to_owned());
        };
        let id = std::str::from_utf8(listing.id().code()).map_err(|e| e.to_string())?;
        if raw["ticker"] != id {
            return Err("declaration identity differs from source".to_owned());
        }
        let mut documents = params.iter().filter_map(|param| {
            let ParamValue::Inline { source, .. } = &param.value else {
                return None;
            };
            (source.id().registry() == b"kalshi rules_primary")
                .then(|| Document::inline(&param.value).expect("inline value"))
        });
        let mut trace = json!({"reader":hex(parser.digest()),"page_sha256":digest,"page":path,"row":row,"listing":id});
        let mut compile = || -> Result<&'static str, String> {
            let doc = documents.next().ok_or("primary text missing")?;
            if documents.next().is_some() {
                return Err("competing declarations".to_owned());
            }
            let text = SourceText::read(&doc).map_err(|e| e.to_string())?;
            let passage = text
                .cite(1, 0..doc.bytes().len())
                .map_err(|e| e.to_string())?;
            let start = Instant::now();
            let parsed = parser.compile(&text, &passage);
            stats.timings.push(start.elapsed().as_micros());
            let parsed = parsed?;
            let programs = parsed.programs;
            stats.candidates += programs.len();
            stats.invalid += parsed.rejected.len();
            trace["invalid_candidates"] = json!(parsed
                .rejected
                .iter()
                .map(|error| format!("{error:?}"))
                .collect::<Vec<_>>());
            let mut graphs = Vec::new();
            for program in &programs {
                let mut nodes = Vec::new();
                for (at, node) in program.nodes() {
                    let span = text
                        .relative_range(&passage, &node.span)
                        .map_err(|e| e.to_string())?;
                    nodes.push(json!({"anchor":at,"kind":node.kind,"bytes":[span.start,span.end],"args":node.arguments}));
                }
                graphs.push(nodes);
            }
            trace["graphs"] = json!(graphs);
            stats.compiled += 1;
            // Outcomes are first consulted here, after the reader and graph checks.
            let Some(fix) = observations.payout_fix(&listing) else {
                return Ok("no_payout_fix");
            };
            if fix.disputed || fix.preliminary {
                return Ok("nonfinal_or_disputed");
            }
            support::check(&programs, &text, &params, fix, &calendar, &mut trace)
        };
        let status = match compile() {
            Ok(status) => status,
            Err(error) => {
                trace["failure"] = json!(error);
                "compiler_failure"
            }
        };
        *stats.counts.entry(status).or_default() += 1;
        stats.raw += 1;
        trace["status"] = json!(status);
        writeln!(out, "{trace}").map_err(|e| e.to_string())?;
    }
    stats.pages += 1;
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, head, output, files @ ..] = args.as_slice() else {
        return Err("usage: clause_replay CHECKPOINT HEAD_DIR OUT_JSONL PAGE ...".to_owned());
    };
    if files.is_empty() {
        return Err("no input pages".to_owned());
    }
    let schema = Path::new(env!("CARGO_MANIFEST_DIR")).join("spans.json");
    let parser = Parser::load(
        Path::new(checkpoint),
        &schema,
        &Path::new(head).join("clause.safetensors"),
        Device::default(),
    )?;
    let mut out = BufWriter::new(fs::File::create_new(output).map_err(|e| e.to_string())?);
    let mut stats = Stats::default();
    for file in files {
        run_page(&parser, Path::new(file), &mut out, &mut stats)?;
        out.flush().map_err(|e| e.to_string())?;
    }
    if stats.raw == 0 || stats.counts.values().sum::<usize>() != stats.raw {
        return Err("raw record accounting failed".to_owned());
    }
    stats.timings.sort_unstable();
    let quantile = |q: usize| {
        stats
            .timings
            .len()
            .checked_mul(q)
            .and_then(|v| v.div_ceil(1000).checked_sub(1))
            .and_then(|at| stats.timings.get(at))
    };
    println!(
        "{}",
        json!({"reader":hex(parser.digest()),"pages":stats.pages,"raw":stats.raw,"typed":stats.compiled,"valid_candidates":stats.candidates,"invalid_candidates":stats.invalid,"counts":stats.counts,"timed":stats.timings.len(),"p50_us":quantile(500),"p999_us":quantile(999)})
    );
    if stats.compiled != stats.raw
        || stats
            .counts
            .keys()
            .any(|k| !matches!(*k, "fired_label_agrees" | "guard_false"))
    {
        return Err("incomplete or contradicted conditional replay".to_owned());
    }
    Ok(())
}
