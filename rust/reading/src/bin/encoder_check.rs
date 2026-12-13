//! The processor and encoder checked against the published reference implementation on the same
//! inputs (`docs/SYSTEM_ONE.md` section 7).
//!
//! Usage: `encoder_check CHECKPOINT_DIR REFERENCE_FILE SOURCES_DIR [--tokens-only | --spans FILE]`
//!
//! REFERENCE_FILE is what `reference/encoder.py` writes: for each chunk k drawn from the archive,
//! the reference processor's input ids (`ids.k`) and the reference encoder's last hidden state
//! (`hidden.k`), and the reference's relative position buckets (`buckets`). This program
//! - holds the bucket function to the reference's table at every relative position, exactly;
//! - reconstructs every draw from the archive and checks the processor's ids exactly;
//! - encodes the first chunk twice and holds the two outputs to the same bits;
//! - encodes every chunk and states, per chunk, the largest absolute difference from the
//!   reference's state, that difference relative to the chunk's largest reference value, and the
//!   least cosine between a token's two states; and holds them to the bounds below.
//!
//! It exits with failure where any check fails, and says which.

use std::path::Path;
use std::process::ExitCode;

use burn::prelude::*;
use reading::boundary::Head;
use reading::encoder::{bucket, Encoder, HIDDEN, MAX_LEN};
use reading::processor::{Labels, Prepared, Processor};
use reading::safetensors::{hex, Tensors};
use serde_json::Value;
use sha2::{Digest as _, Sha256};

/// The largest absolute difference allowed between a state and the reference's.
// classified(measured_machine): float32 reference encoder parity tolerance
const MAX_ABSOLUTE: f64 = 1e-3;
/// The least cosine allowed between a token's state and the reference's.
// classified(measured_machine): float32 reference encoder cosine parity tolerance
const MIN_COSINE: f64 = 0.999_99;

enum Check<'a> {
    Encoder,
    Tokens,
    Spans(&'a Path),
    Batch,
}

struct Chunk {
    tokens: usize,
    absolute: f64,
    relative: f64,
    cosine: f64,
}

fn compare(ours: &[f32], theirs: &[f32]) -> Chunk {
    let tokens = theirs.len() / HIDDEN;
    let mut absolute = 0.0f64;
    let mut largest = 0.0f64;
    let mut cosine = 1.0f64;
    for t in 0..tokens {
        let (mut dot, mut a2, mut b2) = (0.0f64, 0.0f64, 0.0f64);
        for i in t * HIDDEN..(t + 1) * HIDDEN {
            let a = f64::from(ours[i]);
            let b = f64::from(theirs[i]);
            absolute = absolute.max((a - b).abs());
            largest = largest.max(b.abs());
            dot += a * b;
            a2 += a * a;
            b2 += b * b;
        }
        cosine = cosine.min(dot / (a2.sqrt() * b2.sqrt()));
    }
    Chunk {
        tokens,
        absolute,
        relative: absolute / largest,
        cosine,
    }
}

/// Reassemble the window as the fixture's sampler drew it, from the exact archived bytes.
fn drawn_text(sources: &Path, draw: &Value) -> Result<String, String> {
    let file = draw["file"].as_str().ok_or("the draw has no file")?;
    let path = Path::new(file);
    if path.file_name() != Some(path.as_os_str()) {
        return Err(format!("source {file} is outside the archive root"));
    }
    let bytes = std::fs::read(sources.join(path)).map_err(|e| format!("{file}: {e}"))?;
    if draw["sha256"].as_str() != Some(hex(&Sha256::digest(&bytes).into()).as_str()) {
        return Err(format!(
            "{file} differs from the source drawn by the reference"
        ));
    }
    let text = std::str::from_utf8(&bytes).map_err(|e| e.to_string())?;
    let word = |i| {
        let at = draw["words"][i]
            .as_u64()
            .ok_or("the draw has no word offset")?;
        usize::try_from(at).map_err(|_| "the word offset exceeds usize")
    };
    let words: Vec<&str> = text.split_whitespace().collect();
    Ok(words
        .get(word(0usize)?..word(1usize)?)
        .ok_or("the draw falls outside the source")?
        .join(" "))
}

fn compare_spans(
    checkpoint: &Path,
    encoded: &Tensors,
    reference: &Path,
    manifest: &Value,
    inputs: &[Prepared],
) -> Result<bool, String> {
    let spans = Tensors::open(reference).map_err(|e| e.to_string())?;
    if spans.metadata().get("weights").map(String::as_str) != manifest["weights_sha256"].as_str() {
        return Err("the span reference used different weights".to_owned());
    }
    let head = Head::load(checkpoint, Device::flex()).map_err(|e| e.to_string())?;
    let mut worst = 0.0f32;
    let mut total = 0;
    let mut groups = std::collections::BTreeMap::<usize, Vec<_>>::new();
    for (k, input) in inputs.iter().enumerate() {
        let (hidden, hidden_shape) = encoded
            .f32_any(&format!("hidden.{k}"))
            .map_err(|e| e.to_string())?;
        let (keys, shape) = spans
            .i64(&format!("spans.{k}"))
            .map_err(|e| e.to_string())?;
        let (expected, logits_shape) = spans
            .f32_any(&format!("logits.{k}"))
            .map_err(|e| e.to_string())?;
        let count = keys.len() / 2;
        if shape != [count, 2]
            || logits_shape != [count, input.labels.len()]
            || hidden_shape != [input.ids.len(), HIDDEN]
        {
            return Err(format!("chunk {k} gives inconsistent reference shapes"));
        }
        let positions = keys
            .as_chunks::<2>()
            .0
            .iter()
            .map(|range| {
                let start = usize::try_from(range[0]).map_err(|e| e.to_string())?;
                let end = usize::try_from(range[1]).map_err(|e| e.to_string())?;
                Ok(start..end)
            })
            .collect::<Result<Vec<_>, String>>()?;
        let actual = head
            .read_encoded(hidden, input, &positions)
            .map_err(|e| e.to_string())?;
        if expected.len() != actual.len() {
            return Err(format!("chunk {k} gives a different number of logits"));
        }
        worst = worst.max(logit_error(&actual, &expected)?);
        total += expected.len();
        groups
            .entry(input.ids.len())
            .or_default()
            .push((input, positions, expected));
    }
    println!(
        "{} archived chunks, {total} span logits, largest absolute difference {worst:.3e}",
        inputs.len()
    );
    let encoder = Encoder::load(checkpoint, Device::flex()).map_err(|e| e.to_string())?;
    if manifest["weights_sha256"].as_str() != Some(hex(encoder.digest()).as_str()) {
        return Err("the reference used different encoder weights".to_owned());
    }
    let mut batch_rows = 0;
    let mut batch_worst = 0.0f32;
    for group in groups.values().filter(|group| group.len() > 1) {
        let rows: Vec<_> = group
            .iter()
            .map(|(input, positions, _)| (*input, positions.as_slice()))
            .collect();
        let batched = head
            .read_batch(&encoder, &rows)
            .map_err(|e| e.to_string())?;
        if batched.len() != group.len() {
            return Err("the batched span head returned the wrong number of rows".to_owned());
        }
        for (actual, (_, _, expected)) in batched.iter().zip(group) {
            batch_worst = batch_worst.max(logit_error(actual, expected)?);
            batch_rows += 1;
        }
    }
    println!("{batch_rows} batched span-head rows, largest absolute difference {batch_worst:.3e}");
    Ok(total != 0 && f64::from(worst.max(batch_worst)) <= MAX_ABSOLUTE)
}

fn logit_error(actual: &[f32], expected: &[f32]) -> Result<f32, String> {
    if actual.len() != expected.len() {
        return Err("the span head returned the wrong number of logits".to_owned());
    }
    let mut worst = 0.0f32;
    for (actual, expected) in actual.iter().zip(expected) {
        let error = (actual - expected).abs();
        if !error.is_finite() {
            return Err("the span head produced a non-finite difference".to_owned());
        }
        worst = worst.max(error);
    }
    Ok(worst)
}

fn compare_batch(encoder: &Encoder, file: &Tensors, inputs: &[Prepared]) -> Result<bool, String> {
    let mut by_length = std::collections::BTreeMap::<usize, Vec<usize>>::new();
    for (index, input) in inputs.iter().enumerate() {
        by_length.entry(input.ids.len()).or_default().push(index);
    }
    let mut rows = 0;
    let mut worst = 0.0f64;
    let mut cosine = 1.0f64;
    for (length, indices) in by_length.into_iter().filter(|(_, rows)| rows.len() > 1) {
        let batch: Vec<_> = indices
            .iter()
            .map(|&index| inputs[index].ids.as_slice())
            .collect();
        let actual = encoder.encode_batch(&batch).map_err(|e| e.to_string())?;
        let reversed: Vec<_> = batch.iter().copied().rev().collect();
        let reversed = encoder.encode_batch(&reversed).map_err(|e| e.to_string())?;
        let stride = length * HIDDEN;
        if actual.len() != stride * batch.len() || reversed.len() != actual.len() {
            return Err("batch returned the wrong number of states".to_owned());
        }
        for (row, index) in indices.into_iter().enumerate() {
            let (expected, _) = file
                .f32_any(&format!("hidden.{index}"))
                .map_err(|e| e.to_string())?;
            let forward = &actual[row * stride..(row + 1) * stride];
            let opposite = batch.len() - row - 1;
            let backward = &reversed[opposite * stride..(opposite + 1) * stride];
            if forward
                .iter()
                .zip(backward)
                .any(|(a, b)| a.to_bits() != b.to_bits())
            {
                return Err(format!(
                    "changing batch order changed the states of chunk {index}"
                ));
            }
            let measured = compare(forward, &expected);
            worst = worst.max(measured.absolute);
            cosine = cosine.min(measured.cosine);
            rows += 1;
        }
    }
    println!("{rows} batched archive chunks: largest absolute difference {worst:.3e}, least cosine {cosine:.9}; batch order bit-identical");
    Ok(rows > 0 && worst <= MAX_ABSOLUTE && cosine >= MIN_COSINE)
}

fn run(
    checkpoint: &Path,
    reference: &Path,
    sources: &Path,
    check: Check<'_>,
) -> Result<bool, String> {
    let processor = Processor::load(checkpoint).map_err(|e| e.to_string())?;
    println!("tokenizer sha256 {}", hex(processor.digest()));
    let file = Tensors::open(reference).map_err(|e| e.to_string())?;
    let manifest: Value = serde_json::from_str(
        file.metadata()
            .get("manifest")
            .ok_or("no reference manifest")?,
    )
    .map_err(|e| e.to_string())?;
    let draws = manifest["draw"]
        .as_array()
        .ok_or("the manifest gives no draws")?;
    // The reference states the labels it prompted with, in prompt order.
    let stated = manifest["labels"]
        .as_array()
        .ok_or("the manifest states no ordered labels")?;
    let names = stated
        .iter()
        .map(|label| {
            label
                .as_str()
                .map(str::to_owned)
                .ok_or("a label is not text")
        })
        .collect::<Result<Vec<String>, &str>>()?;
    let labels = Labels::of(
        names,
        Sha256::digest(manifest["labels"].to_string().as_bytes()).into(),
    )
    .map_err(|e| e.to_string())?;
    let mut sequences = Vec::with_capacity(draws.len());
    for (k, draw) in draws.iter().enumerate() {
        let (ids, _) = file.i64(&format!("ids.{k}")).map_err(|e| e.to_string())?;
        let ids = ids
            .into_iter()
            .map(|id| u32::try_from(id).map_err(|e| e.to_string()))
            .collect::<Result<Vec<u32>, String>>()?;
        let input = processor
            .entities(&drawn_text(sources, draw)?, &labels)
            .map_err(|e| e.to_string())?;
        if input.ids != ids {
            let first = ids.iter().zip(&input.ids).position(|(a, b)| a != b);
            return Err(format!(
                "chunk {k} tokenizer differs at {first:?} ({} reference ids, {} native ids)",
                ids.len(),
                input.ids.len()
            ));
        }
        sequences.push(input);
    }
    let tokens: usize = sequences.iter().map(|input| input.ids.len()).sum();
    println!(
        "{} archived chunks give {tokens} identical token ids",
        draws.len()
    );
    match check {
        Check::Tokens => return Ok(!sequences.is_empty()),
        Check::Spans(path) => return compare_spans(checkpoint, &file, path, &manifest, &sequences),
        Check::Encoder | Check::Batch => {}
    }
    let device = if matches!(check, Check::Batch) {
        Device::default()
    } else {
        Device::flex()
    };
    let encoder = Encoder::load(checkpoint, device).map_err(|e| e.to_string())?;
    println!("weights sha256 {}", hex(encoder.digest()));
    if manifest["weights_sha256"].as_str() != Some(hex(encoder.digest()).as_str()) {
        return Err("the reference used different weights".to_owned());
    }
    if matches!(check, Check::Batch) {
        return compare_batch(&encoder, &file, &sequences);
    }
    let mut passed = true;

    // The buckets, at every relative position the reference states.
    let (table, _) = file.i64("buckets").map_err(|e| e.to_string())?;
    let first = 1 - i32::try_from(MAX_LEN).map_err(|e| e.to_string())?;
    let mut differing = 0usize;
    for (at, theirs) in table.iter().enumerate() {
        let r = first + i32::try_from(at).map_err(|e| e.to_string())?;
        let ours = bucket(r).map_err(|e| e.to_string())?;
        if i64::from(ours) != *theirs {
            differing += 1;
            // classified(measured_machine): bound per-position diagnostic stdout printout
            if differing <= 5 {
                println!("bucket({r}): ours {ours}, the reference's {theirs}");
            }
        }
    }
    println!(
        "buckets: {} of {} relative positions differ",
        differing,
        table.len()
    );
    passed &= differing == 0;

    let mut worst_absolute = 0.0f64;
    let mut worst_cosine = 1.0f64;
    for (k, input) in sequences.iter().enumerate() {
        let ids = &input.ids;
        let (theirs, shape) = file
            .f32_any(&format!("hidden.{k}"))
            .map_err(|e| e.to_string())?;
        if shape != [ids.len(), HIDDEN] {
            return Err(format!("hidden.{k} has shape {shape:?}"));
        }
        let ours = encoder.encode(ids).map_err(|e| e.to_string())?;
        if k == 0 {
            let again = encoder.encode(ids).map_err(|e| e.to_string())?;
            let same = ours
                .iter()
                .zip(&again)
                .all(|(a, b)| a.to_bits() == b.to_bits());
            println!("repeat: the first chunk encoded twice gives the same bits: {same}");
            passed &= same;
        }
        let chunk = compare(&ours, &theirs);
        println!(
            "chunk {k}: {} tokens, largest absolute difference {:.3e}, relative {:.3e}, least cosine {:.9}",
            chunk.tokens, chunk.absolute, chunk.relative, chunk.cosine
        );
        worst_absolute = worst_absolute.max(chunk.absolute);
        worst_cosine = worst_cosine.min(chunk.cosine);
    }
    let within = worst_absolute <= MAX_ABSOLUTE && worst_cosine >= MIN_COSINE;
    let k = draws.len();
    println!(
        "{k} chunks: largest absolute difference {worst_absolute:.3e} (bound {MAX_ABSOLUTE:.0e}), least cosine {worst_cosine:.9} (bound {MIN_COSINE})"
    );
    passed &= within && k > 0;
    Ok(passed)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (checkpoint, reference, sources, check) = match args.as_slice() {
        [checkpoint, reference, sources] => (checkpoint, reference, sources, Check::Encoder),
        [checkpoint, reference, sources, flag] if flag == "--batch" => {
            (checkpoint, reference, sources, Check::Batch)
        }
        [checkpoint, reference, sources, flag] if flag == "--tokens-only" => {
            (checkpoint, reference, sources, Check::Tokens)
        }
        [checkpoint, reference, sources, flag, span_file] if flag == "--spans" => (
            checkpoint,
            reference,
            sources,
            Check::Spans(Path::new(span_file)),
        ),
        _ => {
            eprintln!("usage: encoder_check CHECKPOINT_DIR REFERENCE_FILE SOURCES_DIR [--tokens-only | --spans FILE | --batch]");
            return ExitCode::FAILURE;
        }
    };
    match run(
        Path::new(checkpoint),
        Path::new(reference),
        Path::new(sources),
        check,
    ) {
        Ok(true) => {
            println!("the selected native computations agree with the reference");
            ExitCode::SUCCESS
        }
        Ok(false) => {
            println!("the native computations differ from the reference");
            ExitCode::FAILURE
        }
        Err(why) => {
            eprintln!("encoder_check: {why}");
            ExitCode::FAILURE
        }
    }
}
