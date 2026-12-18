//! Unlabeled domain corpus whitening (`zstar-state whiten`).
//!
//! Reads every unique Format-2 associative `PooledReading` stored in `--readings` for the
//! fresh step-0 reader (at the requested `--reader-dtype`), computes exact online `f64` Welford
//! `(mean, inv_std)` across the domain corpus (zero labels touched — 100% causal), injects those
//! moments into `World` via `Trainer::set_reading_moments`, and atomically writes a step-0
//! whitened Format-6 checkpoint (`steps = 0`, `through = None`).
//!
//! Running `zstar-state examples --resume <step0_whitened.ckpt>` then produces true isotropic
//! domain-whitened recall from row 0 across all live `Agreement`, `Reported`, and `Source` tracks.

use latent::world::{
    compute_store_whitening, device, parse_reader_dtype, Architecture, FloatDType, Trainer,
};
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf, time::Instant};

pub(super) struct WhitenOptions {
    pub reader: PathBuf,
    pub readings: PathBuf,
    pub checkpoint: PathBuf,
    pub report: PathBuf,
    pub device: String,
    pub reader_dtype: FloatDType,
    pub architecture: Architecture,
}

impl WhitenOptions {
    pub(super) fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        while let Some(flag) = args.next() {
            let value = args
                .next()
                .ok_or_else(|| format!("missing {flag} value"))?;
            if fields.insert(flag, value).is_some() {
                return Err("duplicate argument".into());
            }
        }
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let reader = path("--reader")?;
        let readings = path("--readings")?;
        let checkpoint = path("--checkpoint")?;
        let report = path("--report")?;
        let device = match fields.remove("--device") {
            Some(d) => d,
            None => "flex".into(),
        };
        let reader_dtype = match fields.remove("--reader-dtype") {
            Some(s) => parse_reader_dtype(&s)?,
            None => FloatDType::F32,
        };
        let architecture = super::parse_architecture(&mut fields, false)?;
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(Self {
            reader,
            readings,
            checkpoint,
            report,
            device,
            reader_dtype,
            architecture,
        })
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub(super) fn run(options: WhitenOptions) -> Result<(), String> {
    let started = Instant::now();
    let dev = device(&options.device)?;
    let mut trainer = Trainer::new(&options.reader, dev, options.architecture)?;
    if options.reader_dtype != FloatDType::F32 {
        trainer.set_reader_dtype(options.reader_dtype)?;
    }
    trainer.keep_readings(&options.readings);
    let coder_digest = trainer
        .learned()?
        .coder
        .kept_under()
        .ok_or("readings store missing coder digest")?;
    let stats = compute_store_whitening(&options.readings, coder_digest)?;
    // Restore F32 reader before persisting checkpoint so checkpoint parameters always save in F32
    // (compatible with both F32 and F16 serving/training downstream).
    let mut out_trainer = if options.reader_dtype != FloatDType::F32 {
        Trainer::new(
            &options.reader,
            device(&options.device)?,
            options.architecture,
        )?
    } else {
        trainer
    };
    out_trainer.set_reading_moments(stats.mean, stats.inv_std)?;
    let checkpoint_sha256 = out_trainer.save_untrained(&options.checkpoint)?;
    let payload = json!({
        "checkpoint": options.checkpoint.display().to_string(),
        "checkpoint_sha256": hex(&checkpoint_sha256),
        "coder_digest": hex(&coder_digest),
        "reader_dtype": format!("{:?}", options.reader_dtype),
        "steps": 0,
        "readings": stats.readings,
        "cosine_sample_size": stats.sample_size,
        "raw_mean_pairwise_cosine": stats.raw_mean_pairwise_cosine,
        "whitened_mean_pairwise_cosine": stats.whitened_mean_pairwise_cosine,
        "wall_ns": started.elapsed().as_nanos(),
    });
    let file = File::options()
        .write(true)
        .create_new(true)
        .open(&options.report)
        .map_err(|e| format!("{}: {e}", options.report.display()))?;
    serde_json::to_writer_pretty(file, &payload).map_err(|e| e.to_string())?;
    println!("{payload}");
    Ok(())
}
