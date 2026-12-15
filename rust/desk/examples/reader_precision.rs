//! The reader's throughput and its states at one floating-point precision, for choosing the
//! precision a label pass reads at (alkaid #3059): the distinct texts of a set's reading lessons,
//! read in batches as a label pass reads them, on a device whose default float dtype is
//! `--dtype` with every weight cast to it. States the tokens read per second and writes the
//! first `--keep` texts' states as little-endian f32, for comparing precisions text by text.
//!
//! cargo run --release -p desk --features cuda --example reader_precision -- --rows <set> \
//!     --reader <dir> --device cuda:0 --dtype bf16 --texts 2000 --keep 50 --chunk 32 \
//!     --report <json> --states <file>

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use std::time::Instant;

use latent::world::dataset::Reader as Rows;
use latent::world::{device, Target};
use reading::governance::{precision_digest, FloatDType, Reader};
use reading::processor::Processor;
use serde_json::json;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mut named = BTreeMap::<String, String>::new();
    while let Some(arg) = args.next() {
        let value = args.next().ok_or_else(|| format!("{arg} with no value"))?;
        named.insert(arg, value);
    }
    let get = |name: &str| named.get(name).cloned().ok_or_else(|| format!("{name} is required"));
    let rows = PathBuf::from(get("--rows")?);
    let checkpoint = PathBuf::from(get("--reader")?);
    let dtype = match get("--dtype")?.as_str() {
        "f32" => FloatDType::F32,
        "flex32" => FloatDType::Flex32,
        "f16" => FloatDType::F16,
        "bf16" => FloatDType::BF16,
        other => return Err(format!("no float dtype named {other}")),
    };
    let texts: usize = get("--texts")?.parse().map_err(|_| "invalid --texts")?;
    let keep: usize = get("--keep")?.parse().map_err(|_| "invalid --keep")?;
    let chunk: usize = get("--chunk")?.parse().map_err(|_| "invalid --chunk")?;
    let report = PathBuf::from(get("--report")?);
    let states_path = PathBuf::from(get("--states")?);

    // The distinct texts of the set's reading lessons, in the set's order.
    let set = Rows::open(&rows)?;
    let mut seen = BTreeSet::<String>::new();
    let mut bodies: Vec<String> = Vec::new();
    'segments: for segment in 0..set.extent().segments {
        for row in set.segment(segment)? {
            if let Target::Reading(lesson) = row.example.target {
                for text in lesson.bodies.values() {
                    if seen.insert(text.clone()) {
                        bodies.push(text.clone());
                        if bodies.len() == texts {
                            break 'segments;
                        }
                    }
                }
            }
        }
    }
    let mut dev = device(&get("--device")?)?.inner();
    if !dev.supports_dtype(dtype) {
        return Err(format!("{dtype:?} is not supported on this device"));
    }
    dev.configure(dtype).map_err(|e| format!("{e:?}"))?;
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let (reader, initial) = Reader::open(&checkpoint, dev.clone())?;
    let reader = reader.at(dtype);
    let identity = precision_digest(initial, dtype);
    let ids: Vec<Vec<u32>> = bodies
        .iter()
        .map(|t| processor.raw_ids(t))
        .collect::<Result<_, _>>()?;
    let tokens: usize = ids.iter().map(Vec::len).sum();
    let mut states_out = std::fs::File::create(&states_path).map_err(|e| e.to_string())?;
    let started = Instant::now();
    let mut kept = 0usize;
    for group in ids.chunks(chunk) {
        let slices: Vec<&[u32]> = group.iter().map(Vec::as_slice).collect();
        let states = reader.states_batch(&slices)?;
        for state in states {
            let values = state
                .cast(FloatDType::F32)
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("{e:?}"))?;
            if kept < keep {
                for v in &values {
                    states_out.write_all(&v.to_le_bytes()).map_err(|e| e.to_string())?;
                }
                kept += 1;
            }
        }
    }
    let seconds = started.elapsed().as_secs_f64();
    let line = json!({
        "dtype": format!("{dtype:?}"),
        "texts": bodies.len(),
        "tokens": tokens,
        "seconds": seconds,
        "tokens_per_second": reading::semantic::model::count_f64(tokens)? / seconds,
        "kept": kept,
        "reader_sha256": initial.iter().map(|b| format!("{b:02x}")).collect::<String>(),
        "reading_identity": identity.iter().map(|b| format!("{b:02x}")).collect::<String>(),
    });
    println!("{line}");
    std::fs::write(&report, serde_json::to_vec_pretty(&line).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())
}
