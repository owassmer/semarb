//! The encoder, checked against the published reference implementation's outputs on the same
//! inputs (`docs/SYSTEM_ONE.md` section 7).
//!
//! Usage: `encoder_check CHECKPOINT_DIR REFERENCE_FILE`
//!
//! REFERENCE_FILE is what `reference/encoder.py` writes: for each chunk k drawn from the archive,
//! the reference processor's input ids (`ids.k`) and the reference encoder's last hidden state
//! (`hidden.k`), and the reference's relative position buckets (`buckets`). This program
//! - holds the bucket function to the reference's table at every relative position, exactly;
//! - encodes the first chunk twice and holds the two outputs to the same bits;
//! - encodes every chunk and states, per chunk, the largest absolute difference from the
//!   reference's state, that difference relative to the chunk's largest reference value, and the
//!   least cosine between a token's two states; and holds them to the bounds below.
//!
//! It exits with failure where any check fails, and says which.

use std::path::Path;
use std::process::ExitCode;

use burn::prelude::*;
use reading::encoder::{bucket, Encoder, HIDDEN, MAX_LEN};
use reading::safetensors::{hex, Tensors};

/// The largest absolute difference allowed between a state and the reference's.
const MAX_ABSOLUTE: f64 = 1e-3;
/// The least cosine allowed between a token's state and the reference's.
const MIN_COSINE: f64 = 0.999_99;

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

fn run(checkpoint: &Path, reference: &Path) -> Result<bool, String> {
    let encoder = Encoder::load(checkpoint, Device::flex()).map_err(|e| e.to_string())?;
    println!("weights sha256 {}", hex(encoder.digest()));
    let file = Tensors::open(reference).map_err(|e| e.to_string())?;
    if let Some(manifest) = file.metadata().get("manifest") {
        println!("reference manifest {manifest}");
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

    let mut k = 0usize;
    let mut worst_absolute = 0.0f64;
    let mut worst_cosine = 1.0f64;
    loop {
        let name = format!("ids.{k}");
        if !file.entries().contains_key(&name) {
            break;
        }
        let (ids, _) = file.i64(&name).map_err(|e| e.to_string())?;
        let ids = ids
            .iter()
            .map(|id| u32::try_from(*id).map_err(|e| e.to_string()))
            .collect::<Result<Vec<u32>, String>>()?;
        let (theirs, shape) = file
            .f32_any(&format!("hidden.{k}"))
            .map_err(|e| e.to_string())?;
        if shape != [ids.len(), HIDDEN] {
            return Err(format!("hidden.{k} has shape {shape:?}"));
        }
        let ours = encoder.encode(&ids).map_err(|e| e.to_string())?;
        if k == 0 {
            let again = encoder.encode(&ids).map_err(|e| e.to_string())?;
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
        k += 1;
    }
    let within = worst_absolute <= MAX_ABSOLUTE && worst_cosine >= MIN_COSINE;
    println!(
        "{k} chunks: largest absolute difference {worst_absolute:.3e} (bound {MAX_ABSOLUTE:.0e}), least cosine {worst_cosine:.9} (bound {MIN_COSINE})"
    );
    passed &= within && k > 0;
    Ok(passed)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [checkpoint, reference] = args.as_slice() else {
        eprintln!("usage: encoder_check CHECKPOINT_DIR REFERENCE_FILE");
        return ExitCode::FAILURE;
    };
    match run(Path::new(checkpoint), Path::new(reference)) {
        Ok(true) => {
            println!("the encoder agrees with the reference");
            ExitCode::SUCCESS
        }
        Ok(false) => {
            println!("the encoder does not agree with the reference");
            ExitCode::FAILURE
        }
        Err(why) => {
            eprintln!("encoder_check: {why}");
            ExitCode::FAILURE
        }
    }
}
