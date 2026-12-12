//! GLiNER2.5's span head on recorded Kalshi rule texts: the time one clause takes on this device,
//! and the spans it marks.
//!
//! Usage: `spans_kalshi CHECKPOINT_DIR PAGE_FILE COUNT`
//!
//! Reads the first COUNT markets' `rules_primary` from one recorded `GET /markets` page, scores
//! every span of the clause, every word range, against every label of
//! the reader's label file (`spans.json`). For display only it prints positive logits. These
//! are model scores, not a joint distribution or calibrated probabilities of a reading.

use std::path::PathBuf;
use std::time::Instant;

use burn::prelude::Device;
use codec::gzip::decode_gzip;
use reading::boundary::Head;
use reading::encoder::Encoder;
use reading::processor::{Labels, Processor};
use serde_json::Value;

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [checkpoint, page, count] = args.as_slice() else {
        return Err("usage: spans_kalshi CHECKPOINT_DIR PAGE_FILE COUNT".to_owned());
    };
    let checkpoint = PathBuf::from(checkpoint);
    let count: usize = count.parse().map_err(|e| format!("COUNT: {e}"))?;
    let device = Device::default();
    println!("device {device:?}");
    let loading = Instant::now();
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let encoder = Encoder::load(&checkpoint, device.clone()).map_err(|e| e.to_string())?;
    let head = Head::load(&checkpoint, device).map_err(|e| e.to_string())?;
    let labels = Labels::read(&PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("spans.json"))
        .map_err(|e| e.to_string())?;
    println!("loaded in {:.1} s", loading.elapsed().as_secs_f64());
    let packed = std::fs::read(page).map_err(|e| e.to_string())?;
    let served: Value = serde_json::from_slice(&decode_gzip(&packed).map_err(|e| e.0)?)
        .map_err(|e| e.to_string())?;
    let markets = served["markets"].as_array().ok_or("no markets array")?;
    let mut total = 0.0f64;
    let mut read = 0usize;
    for market in markets.iter().take(count) {
        let Some(text) = market["rules_primary"].as_str() else {
            continue;
        };
        let started = Instant::now();
        let prepared = processor
            .entities(text, &labels)
            .map_err(|e| e.to_string())?;
        let words = prepared.words.len();
        let spans: Vec<_> = (0..words)
            .flat_map(|start| (start + 1..=words).map(move |end| start..end))
            .collect();
        let logits = head
            .read(&encoder, &prepared, &spans)
            .map_err(|e| e.to_string())?;
        let seconds = started.elapsed().as_secs_f64();
        total += seconds;
        read += 1;
        println!(
            "\n{} ({} words, {} spans, {:.0} ms)\n  {}",
            market["ticker"],
            words,
            spans.len(),
            seconds * 1e3,
            text
        );
        let labels = prepared.labels.len();
        for (row, span) in spans.iter().enumerate() {
            for (column, label) in prepared.labels.iter().enumerate() {
                let logit = logits[row * labels + column];
                if logit > 0.0 {
                    let from = prepared.words[span.start].bytes.start;
                    let to = prepared.words[span.end - 1].bytes.end;
                    println!("    {:<13} {logit:+.3}  {:?}", label.name, &text[from..to]);
                }
            }
        }
    }
    if read > 0 {
        println!(
            "\n{read} clauses, {:.1} ms per clause",
            total * 1e3 / f64::from(u32::try_from(read).map_err(|e| e.to_string())?)
        );
    }
    Ok(())
}
