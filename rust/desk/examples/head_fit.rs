//! The compositional heads fitted on a frozen reader, scored on constructions they never saw.
//!
//! Reads every reading lesson of a set (`--rows`), at most `--cap` of a construction, and holds out
//! whole constructions: in the order of a digest of the seed and each construction's name, until
//! the held-out lessons reach `--held-percent` of all. It reads every distinct page and descriptor the lessons cite once, with the reader
//! (`--reader`) frozen on `--device`, and fits the heads alone for `--epochs` passes of `--batch`
//! lessons at the Adam rate `--rate`. After each pass (pass 0 is the heads as initialized) it
//! states each task's loss, its uniform reference ln(n/k) and its spreads, over the training and
//! the held-out lessons, one JSON line a pass, and writes them all to `--report`. With `--census`
//! it states what the lessons cite and stops before reading.
//!
//! cargo run --release -p desk --features cuda --example head_fit -- --rows <set> \
//!     --reader <dir> --device cuda:0 --held-percent 20 --cap 200 --epochs 8 --batch 16 --rate 3e-4 \
//!     --seed 1 --chunk 32 --report <json>

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use latent::world::dataset::Reader as Rows;
use latent::world::{device, Lesson, Target};
use reading::governance::Reader;
use reading::processor::Processor;
use reading::semantic::fitting::{fit, Case, Epoch, Figures, Fit};
use reading::semantic::graph::GraphChoice;
use reading::semantic::model::{count_f64, Bodies, Frozen, SemanticHeads};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

struct Options {
    rows: PathBuf,
    reader: PathBuf,
    device: String,
    held_percent: usize,
    cap: usize,
    epochs: usize,
    batch: usize,
    rate: f64,
    seed: u64,
    chunk: usize,
    report: PathBuf,
    census: bool,
}

/// Every option is stated on the command line: a run's report says what it ran with.
fn options() -> Result<Options, String> {
    let mut args = std::env::args().skip(1);
    let mut named = BTreeMap::<String, String>::new();
    let mut census = false;
    while let Some(arg) = args.next() {
        if arg == "--census" {
            census = true;
            continue;
        }
        let value = args.next().ok_or_else(|| format!("{arg} with no value"))?;
        named.insert(arg, value);
    }
    let get = |name: &str| {
        named
            .get(name)
            .cloned()
            .ok_or_else(|| format!("{name} is required"))
    };
    Ok(Options {
        rows: PathBuf::from(get("--rows")?),
        reader: PathBuf::from(get("--reader")?),
        device: get("--device")?,
        held_percent: get("--held-percent")?
            .parse()
            .map_err(|_| "invalid --held-percent")?,
        cap: get("--cap")?.parse().map_err(|_| "invalid --cap")?,
        epochs: get("--epochs")?.parse().map_err(|_| "invalid --epochs")?,
        batch: get("--batch")?.parse().map_err(|_| "invalid --batch")?,
        rate: get("--rate")?.parse().map_err(|_| "invalid --rate")?,
        seed: get("--seed")?.parse().map_err(|_| "invalid --seed")?,
        chunk: get("--chunk")?.parse().map_err(|_| "invalid --chunk")?,
        report: PathBuf::from(get("--report")?),
        census,
    })
}

/// A construction's place in the held-out order: the digest of the seed and its name.
fn rank(seed: u64, construction: &str) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(seed.to_le_bytes());
    h.update(construction.as_bytes());
    h.finalize().into()
}

/// The element at `num/den` of the way through a sorted list.
fn quantile(sorted: &[f32], num: usize, den: usize) -> Option<f32> {
    let last = sorted.len().checked_sub(1)?;
    sorted.get(last.checked_mul(num)? / den).copied()
}

fn stated(figures: &BTreeMap<String, Figures>) -> Result<Value, String> {
    let mut out = serde_json::Map::new();
    for (task, f) in figures {
        let mut spreads = f.spreads.clone();
        spreads.sort_by(f32::total_cmp);
        let flat = spreads.iter().filter(|s| **s < 1e-3).count();
        let n = count_f64(f.choices)?;
        out.insert(
            task.clone(),
            json!({
                "choices": f.choices,
                "nll": f.nll,
                "uniform": f.uniform,
                "nll_per_choice": f.nll / n,
                "uniform_per_choice": f.uniform / n,
                "nll_over_uniform": f.nll / f.uniform,
                "spread_p10": quantile(&spreads, 1, 10),
                "spread_median": quantile(&spreads, 1, 2),
                "spread_p90": quantile(&spreads, 9, 10),
                "spreads_below_1e-3": flat,
            }),
        );
    }
    Ok(Value::Object(out))
}

fn cases<'a>(lessons: &[&'a Arc<Lesson>]) -> Vec<Case<'a>> {
    lessons
        .iter()
        .map(|l| Case {
            bodies: &l.bodies,
            choice: &l.choice,
        })
        .collect()
}

fn main() -> Result<(), String> {
    let o = options()?;
    let started = Instant::now();
    let rows = Rows::open(&o.rows)?;
    let mut read: Vec<Arc<Lesson>> = Vec::new();
    for segment in 0..rows.extent().segments {
        for row in rows.segment(segment)? {
            if let Target::Reading(lesson) = row.example.target {
                read.push(lesson);
            }
        }
    }
    // At most `cap` lessons of a construction, the first in the order of a digest of the seed and
    // the lesson's choice, so no sentence form outweighs the rest by how many listings it has.
    let mut ordered: Vec<([u8; 32], Arc<Lesson>)> = read
        .into_iter()
        .map(|l| {
            let mut h = Sha256::new();
            h.update(o.seed.to_le_bytes());
            h.update(l.choice.id.as_bytes());
            (h.finalize().into(), l)
        })
        .collect();
    ordered.sort_by_key(|a| a.0);
    let mut kept = BTreeMap::<String, usize>::new();
    let mut capped = 0usize;
    let mut lessons: Vec<Arc<Lesson>> = Vec::new();
    for (_, lesson) in ordered {
        let n = kept.entry(lesson.construction.clone()).or_default();
        if *n >= o.cap {
            capped += 1;
            continue;
        }
        *n += 1;
        lessons.push(lesson);
    }
    // Whole constructions held out, in the order of their digest, until they hold `held` of all.
    let mut by_construction = BTreeMap::<&str, usize>::new();
    for lesson in &lessons {
        *by_construction.entry(lesson.construction.as_str()).or_default() += 1;
    }
    let mut ranked: Vec<(&str, usize)> = by_construction.iter().map(|(c, n)| (*c, *n)).collect();
    ranked.sort_by_key(|(c, _)| rank(o.seed, c));
    let want = lessons
        .len()
        .checked_mul(o.held_percent)
        .ok_or("too many lessons to hold out a share of")?
        .div_ceil(100);
    let mut held_out = BTreeSet::<&str>::new();
    let mut taken = 0usize;
    for (construction, n) in &ranked {
        if taken >= want {
            break;
        }
        held_out.insert(construction);
        taken += n;
    }
    let (held, train): (Vec<&Arc<Lesson>>, Vec<&Arc<Lesson>>) = lessons
        .iter()
        .partition(|l| held_out.contains(l.construction.as_str()));
    let train_cases = cases(&train);
    let held_cases = cases(&held);
    let mut texts = BTreeSet::<[u8; 32]>::new();
    let mut text_bytes = 0usize;
    let mut cited_bytes = 0usize;
    for lesson in &lessons {
        for text in lesson.bodies.values() {
            cited_bytes += text.len();
            if texts.insert(Sha256::digest(text.as_bytes()).into()) {
                text_bytes += text.len();
            }
        }
    }
    let census = json!({
        "set": o.rows,
        "lessons": lessons.len(),
        "capped": capped,
        "cap": o.cap,
        "constructions": by_construction.len(),
        "lessons_by_construction": by_construction,
        "held_out_constructions": held_out,
        "train_lessons": train.len(),
        "held_lessons": held.len(),
        "distinct_texts": texts.len(),
        "distinct_text_bytes": text_bytes,
        "cited_text_bytes": cited_bytes,
        "read_seconds": started.elapsed().as_secs_f64(),
    });
    println!("{census}");
    if o.census {
        std::fs::write(&o.report, serde_json::to_vec_pretty(&census).map_err(|e| e.to_string())?)
            .map_err(|e| format!("{}: {e}", o.report.display()))?;
        return Ok(());
    }
    if train.is_empty() || held.is_empty() {
        return Err("a fit needs lessons both to train on and to hold out".into());
    }
    let dev = device(&o.device)?;
    let processor = Processor::load(&o.reader).map_err(|e| e.to_string())?;
    let (reader, initial) = Reader::open(&o.reader, dev.clone().inner())?;
    let reading = Instant::now();
    let frozen = Frozen::read(
        &reader,
        &processor,
        lessons
            .iter()
            .map(|l| -> (&dyn Bodies, &GraphChoice) { (&l.bodies, &l.choice) }),
        o.chunk,
    )?;
    let frozen_seconds = reading.elapsed().as_secs_f64();
    drop(reader);
    let c = &frozen.census;
    let frozen_json = json!({
        "texts": c.texts,
        "text_bytes": c.text_bytes,
        "spans": c.spans,
        "span_rows": c.span_rows,
        "descriptors": c.descriptors,
        "descriptor_rows": c.descriptor_rows,
        "seconds": frozen_seconds,
        "reader": o.reader,
        "reader_sha256": initial.iter().map(|b| format!("{b:02x}")).collect::<String>(),
    });
    println!("{}", json!({ "frozen": frozen_json }));
    let heads = SemanticHeads::new(&dev);
    let mut epochs: Vec<Value> = Vec::new();
    let settings = Fit {
        epochs: o.epochs,
        batch: o.batch,
        rate: o.rate,
        seed: o.seed,
    };
    let report = |epochs: &[Value]| -> Result<(), String> {
        let whole = json!({
            "census": census,
            "frozen": frozen_json,
            "fit": {
                "epochs": o.epochs,
                "batch": o.batch,
                "rate": o.rate,
                "seed": o.seed,
                "device": o.device,
                "held_percent": o.held_percent,
                "cap": o.cap,
            },
            "passes": epochs,
        });
        std::fs::write(&o.report, serde_json::to_vec_pretty(&whole).map_err(|e| e.to_string())?)
            .map_err(|e| format!("{}: {e}", o.report.display()))
    };
    fit(
        heads,
        &frozen,
        &processor,
        &train_cases,
        &held_cases,
        settings,
        |e: &Epoch| {
            let line = json!({
                "pass": e.epoch,
                "steps": e.steps,
                "train_loss": e.loss,
                "seconds": e.seconds,
                "train": stated(&e.train)?,
                "held": stated(&e.held)?,
            });
            println!("{line}");
            epochs.push(line);
            report(&epochs)
        },
    )?;
    Ok(())
}
