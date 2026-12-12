//! Full pass over a frozen declaration inventory. This measures the reusable part of the
//! induced compiler. The residual is a lossless set of source addresses for further induction,
//! not a sample, a default program or a priceable world. Never reports admission to live use.
//! archive_replay CHECKPOINT HEAD_DIR SEED_JSONL MANIFEST_JSONL OUT_DIR
mod support;
use burn::prelude::Device;
use codec::{decode_frame, gzip::decode_gzip};
use exact::name::{Scoped, Source};
use exact::schema::{Digest, SourceVersion};
use reading::corpus::Document;
use reading::induction::Parser;
use reading::safetensors::hex;
use reading::source_text::SourceText;
use reading::structure::Index;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;
use view::{Event, Stamp, View};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn field<'a>(v: &'a Value, k: &str) -> Result<&'a str> {
    v[k].as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("missing {k}").into())
}
fn document(registry: &str, id: &str, raw: &str) -> Result<Document> {
    let digest = Digest::from_bytes(&Sha256::digest(raw.as_bytes())).ok_or("digest")?;
    let source = Source::of(Scoped::of(registry.as_bytes(), id.as_bytes()));
    Ok(
        Document::of(SourceVersion { source, digest }, Arc::from(raw.as_bytes()))
            .map_err(|e| e.to_string())?,
    )
}

fn distil(parser: &Parser, path: &Path) -> Result<Index> {
    let mut index = Index::new(*parser.digest(), support::calendar());
    // Read only the text. No supervision labels, attachment edges or outcomes reach inference.
    for (i, line) in BufReader::new(File::open(path)?).lines().enumerate() {
        let record: Value = serde_json::from_str(&line?)?;
        let raw = field(&record, "text")?;
        let doc = document(
            "distillation input",
            &hex(&Sha256::digest(raw.as_bytes()).into()),
            raw,
        )?;
        let text = SourceText::read(&doc)?;
        let passage = text.cite(1, 0..raw.len()).map_err(|e| e.to_string())?;
        let reading = parser
            .compile(&text, &passage)
            .map_err(|e| format!("seed {i}: {e}"))?;
        index
            .learn(&text, &reading)
            .map_err(|e| format!("seed {i}: {e}"))?;
    }
    Ok(index)
}

#[derive(Default)]
struct Stats {
    rows: BTreeMap<String, usize>,
    counts: BTreeMap<String, BTreeMap<String, usize>>,
    timings: BTreeMap<u128, usize>,
    pages: usize,
}

fn page(index: &Index, meta: &Value, stats: &mut Stats) -> Result<Value> {
    let stream = field(meta, "stream")?;
    let path = field(meta, "path")?;
    let packed = fs::read(path)?;
    let sha = hex(&Sha256::digest(&packed).into());
    if meta["packed_sha256"] != sha {
        return Err("page digest changed".into());
    }
    let bytes = decode_gzip(&packed).map_err(|e| e.0)?;
    let raw: Value = serde_json::from_slice(&bytes)?;
    let markets = raw["markets"].as_array().ok_or("no markets")?;
    if meta["count"] != markets.len() {
        return Err("page count changed".into());
    }
    let registry = field(meta, "registry")?;
    let key = field(meta, "key")?;
    let body = field(meta, "field")?;
    let mut decisions = BTreeMap::<String, Vec<usize>>::new();
    let mut findings = Vec::new();
    let mut compiled = Vec::new();
    // Strict separation: finalize structures and bind fresh citations for every row on
    // the page before the observation fold, which cannot feed the transducer.
    for (i, row) in markets.iter().enumerate() {
        let id = field(row, key)?;
        let Some(s) = row[body].as_str().filter(|s| !s.is_empty()) else {
            decisions
                .entry("missing_declaration".into())
                .or_default()
                .push(i);
            continue;
        };
        let now = Instant::now();
        let signature = index.signature(s);
        if !index.candidates(&signature) {
            decisions
                .entry("novel_structure".into())
                .or_default()
                .push(i);
            continue;
        }
        let doc = document(registry, id, s)?;
        let text = SourceText::read(&doc)?;
        let passage = text.cite(1, 0..s.len()).map_err(|e| e.to_string())?;
        match index.instantiate(&text, &passage) {
            Ok(readings) if !readings.is_empty() => {
                *stats.timings.entry(now.elapsed().as_micros()).or_default() += 1;
                compiled.push((i, doc, readings));
            }
            Ok(_) => decisions
                .entry("changed_fixed_text".into())
                .or_default()
                .push(i),
            Err(e) => {
                decisions
                    .entry("invalid_substitution".into())
                    .or_default()
                    .push(i);
                findings.push(json!([i, e]));
            }
        }
    }
    if !compiled.is_empty() {
        let mut view = View::new();
        let mut declared = BTreeMap::new();
        let events = decode_frame(
            field(meta, "origin")?,
            field(meta, "channel")?,
            "",
            0,
            &bytes,
        )
        .map_err(|e| e.to_string())?;
        for (seq, event) in events.into_iter().enumerate() {
            if let Event::ListingDeclared {
                listing, params, ..
            } = event
            {
                if declared
                    .insert(listing.id().code().to_vec(), (listing, params))
                    .is_some()
                {
                    return Err("repeated declaration".into());
                }
            } else {
                view.apply(
                    u64::try_from(seq)?,
                    Stamp {
                        wall_ns: 0,
                        monotonic_ns: 0,
                    },
                    &event,
                );
            }
        }
        let calendar = support::calendar();
        for (i, doc, readings) in compiled {
            let id = field(&markets[i], key)?;
            let (listing, params) = declared
                .get(id.as_bytes())
                .ok_or("missing decoded declaration")?;
            if !params
                .iter()
                .filter_map(|p| Document::inline(&p.value))
                .any(|d| d.version() == doc.version() && d.bytes() == doc.bytes())
            {
                return Err("decoded text differs".into());
            }
            let text = SourceText::read(&doc)?;
            let programs: Vec<_> = readings.into_iter().map(|r| r.program).collect();
            let mut trace = json!({});
            let status = match view.payout_fix(listing) {
                Some(fix) if fix.disputed || fix.preliminary => "nonfinal_or_disputed",
                Some(fix) => support::check(&programs, &text, params, fix, &calendar, &mut trace)?,
                None => "no_payout_fix",
            };
            if !matches!(status, "fired_label_agrees" | "guard_false")
                || trace["target_conflict"] == true
            {
                findings.push(json!([i, trace]));
            }
            let verdict = match trace.get("route") {
                Some(route) => format!("{}/{status}", route.as_str().ok_or("invalid route")?),
                None => format!("typed/{status}"),
            };
            decisions.entry(verdict).or_default().push(i);
        }
    }
    // Each outcome (including compiler defects) is addressable by page digest and row.
    let mut rows = Vec::new();
    let mut runs = Vec::new();
    for (decision, positions) in &decisions {
        let mut spans = Vec::<[usize; 2]>::new();
        for &i in positions {
            rows.push(i);
            match spans.last_mut() {
                Some(pair) if pair[1] == i => pair[1] += 1,
                _ => spans.push([i, i + 1]),
            }
        }
        runs.push(json!([decision, spans]));
        *stats
            .counts
            .entry(stream.into())
            .or_default()
            .entry(decision.clone())
            .or_default() += positions.len();
    }
    rows.sort_unstable();
    if !rows.into_iter().eq(0..markets.len()) {
        return Err("incomplete page accounting".into());
    }
    *stats.rows.entry(stream.into()).or_default() += markets.len();
    stats.pages += 1;
    Ok(json!({"stream":stream,"page":meta["page"],"sha256":sha,"rows":runs,"findings":findings}))
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, head, seeds, manifest, output] = args.as_slice() else {
        return Err("archive_replay CHECKPOINT HEAD_DIR SEED_JSONL MANIFEST_JSONL OUT_DIR".into());
    };
    let output = Path::new(output);
    fs::create_dir(output)?;
    let schema = Path::new(env!("CARGO_MANIFEST_DIR")).join("spans.json");
    let parser = Parser::load(
        Path::new(checkpoint),
        &schema,
        &Path::new(head).join("clause.safetensors"),
        Device::default(),
    )?;
    let index = distil(&parser, Path::new(seeds))?;
    drop(parser);
    let version = hex(&index.digest());
    println!("index {version}");
    let mut out = BufWriter::new(File::create_new(output.join("rows.jsonl"))?);
    let mut stats = Stats::default();
    let mut closed = false;
    let mut pages = BTreeMap::<String, usize>::new();
    let start = Instant::now();
    for line in BufReader::new(File::open(manifest)?).lines() {
        let meta: Value = serde_json::from_str(&line?)?;
        if closed {
            return Err("records after terminal inventory".into());
        }
        if let Some(totals) = meta.get("totals") {
            if json!(stats.rows) != *totals || stats.pages == 0 {
                return Err("inventory mismatch".into());
            }
            closed = true;
            continue;
        }
        let next = pages.entry(field(&meta, "stream")?.into()).or_default();
        if meta["page"] != *next {
            return Err("noncontiguous pages".into());
        }
        *next += 1;
        let result =
            page(&index, &meta, &mut stats).map_err(|e| format!("{}: {e}", meta["path"]))?;
        writeln!(out, "{result}")?;
        if stats.pages.is_multiple_of(100) {
            out.flush()?;
            println!(
                "{} {} {:.1}s",
                stats.pages,
                json!(stats.rows),
                start.elapsed().as_secs_f64()
            );
        }
    }
    out.flush()?;
    if !closed {
        return Err("truncated inventory".into());
    }
    let timed: usize = stats.timings.values().sum();
    let quantile = |n: usize| {
        let mut count = 0usize;
        stats.timings.iter().find_map(|(t, k)| {
            count += k;
            (count >= (timed * n).div_ceil(1000)).then_some(t)
        })
    };
    let summary = json!({"index":version,"pages":stats.pages,"total":stats.rows,"counts":stats.counts,"instantiated":timed,"transport_p50_us":quantile(500usize),"transport_p999_us":quantile(999usize),"elapsed_s":start.elapsed().as_secs_f64()});
    fs::write(
        output.join("summary.json"),
        serde_json::to_vec_pretty(&summary)?,
    )?;
    println!("{summary}");
    if stats.counts.values().any(|counts| {
        counts.keys().any(|s| {
            !matches!(
                s.as_str(),
                "timestamp_hypothesis/fired_label_agrees" | "timestamp_hypothesis/guard_false"
            )
        })
    }) {
        return Err("residual obligations in archive".into());
    }
    Ok(())
}
