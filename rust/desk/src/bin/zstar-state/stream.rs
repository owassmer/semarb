//! Unified step stream for `zstar-state examples` and `texts`.
//!
//! Uses either a compatible `ops` store (`intake::ops::Steps`, with `ops::resume_at` checkpoint
//! fast-start when `--from-cut` is specified and a checkpoint exists at or before it), or streams
//! directly from raw tape segments (`TapeReader` + multi-core `intake::predecode::Pool` +
//! `intake::bus::Publisher`, matching `ops_archive.rs`) with zero intermediate 500 GB `ops`
//! disk duplication and exact bit-identical `chain` provenance.

use intake::{
    bus::{Applied, Publisher, Replica, Step},
    ops::{self, Steps},
    predecode::{Pending, Pool},
    Fold, FoldOutcome,
};
use std::{
    collections::VecDeque,
    path::{Path, PathBuf},
    sync::Arc,
};
use tape::{
    blob::BlobStore,
    record::Envelope,
    store::TapeReader,
};
use view::{Folded, Op};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SourceMode {
    /// Prefer a compatible `ops` store if present; otherwise stream directly from `TapeReader`
    /// (`whole` if `tape/archive` exists, else `retained`).
    Auto,
    /// Require an existing compatible `ops` store.
    Ops,
    /// Stream directly from `TapeReader::open_with_archive` (rehydrating archived segments).
    Whole,
    /// Stream directly from `TapeReader::open` (retained segments only).
    Retained,
    /// Stream directly from `TapeReader::open_with_rolling_limit(..., 0)` (permanent ledger only).
    Ledger,
}

impl SourceMode {
    pub(super) fn parse(name: &str) -> Result<Self, String> {
        match name {
            "auto" => Ok(Self::Auto),
            "ops" => Ok(Self::Ops),
            "whole" => Ok(Self::Whole),
            "retained" => Ok(Self::Retained),
            "ledger" => Ok(Self::Ledger),
            other => Err(format!(
                "unsupported --source {other}; expected auto, ops, whole, retained, or ledger"
            )),
        }
    }
}

pub(super) struct OpenedStream {
    pub source: StepSource,
    pub blobs: BlobStore,
    /// The `ops` store directory when reading from an `ops` store (for `origin::Support` checks).
    pub ops_dir: Option<PathBuf>,
    /// Starting cut of the stream (`0` for fresh folds, `checkpoint_cut + 1` when resumed from an
    /// `ops` checkpoint via `ops::resume_at`).
    pub start_cut: u64,
    /// Initial chain digest before `start_cut` (`[0; 32]` at cut `0`).
    pub initial_chain: [u8; 32],
    /// Human-readable mode recorded in reports.
    pub mode_label: String,
}

pub(super) enum StepSource {
    Ops {
        steps: Box<Steps>,
        replica: Box<Replica>,
    },
    Direct {
        reader: Box<TapeReader>,
        pool: Pool,
        window: VecDeque<(Arc<Envelope>, Pending)>,
        ended: bool,
        publisher: Box<Publisher>,
    },
}

fn step_to_outcome(step: Step) -> FoldOutcome {
    let cut = step.transition.cut;
    let stamp = step.transition.stamp;
    let events = step.transition.events().cloned().collect();
    let observations = step
        .transition
        .ops
        .iter()
        .filter_map(|op| {
            if let Op::Observation(row) = op {
                Some(Arc::clone(row))
            } else {
                None
            }
        })
        .collect();
    FoldOutcome {
        trade: step.trade,
        reportable: step.reportable,
        cut,
        stamp,
        transition: step.transition,
        events,
        observations,
        bulletins: step.bulletins,
        decode_error: step.decode_error,
        forecast_receipt: step.forecast_receipt,
        latency: step.latency,
        routes: step.routes,
        requests: step.requests,
        stated_by: step.stated_by,
        public: step.public,
    }
}

pub(super) fn open_tape_reader(
    tape: &Path,
    blobs_override: Option<&Path>,
    mode: SourceMode,
) -> Result<TapeReader, String> {
    let reader = match mode {
        SourceMode::Whole => {
            TapeReader::open_with_archive(tape, &tape.join("archive")).map_err(|e| e.to_string())?
        }
        SourceMode::Retained => TapeReader::open(tape).map_err(|e| e.to_string())?,
        SourceMode::Ledger => {
            TapeReader::open_with_rolling_limit(tape, 0).map_err(|e| e.to_string())?
        }
        SourceMode::Auto => {
            let archive = tape.join("archive");
            if archive.is_dir() {
                TapeReader::open_with_archive(tape, &archive).map_err(|e| e.to_string())?
            } else {
                TapeReader::open(tape).map_err(|e| e.to_string())?
            }
        }
        SourceMode::Ops => return Err("open_tape_reader called with SourceMode::Ops".into()),
    };
    Ok(match blobs_override {
        Some(dir) => reader.with_blob_dir(dir.to_path_buf()),
        None => reader,
    })
}

impl StepSource {
    pub(super) fn open(
        tape: &Path,
        blobs_override: Option<&Path>,
        mode: SourceMode,
        from_cut: Option<u64>,
    ) -> Result<OpenedStream, String> {
        let try_ops = matches!(mode, SourceMode::Auto | SourceMode::Ops);
        if try_ops {
            let found = Steps::open(tape).map_err(|e| e.to_string())?;
            if let Some(steps) = found.steps {
                let ops_dir = steps.dir().to_path_buf();
                let blobs = match blobs_override {
                    Some(dir) => TapeReader::open(tape)
                        .map_err(|e| e.to_string())?
                        .with_blob_dir(dir.to_path_buf())
                        .blob_store(),
                    None => TapeReader::open(tape)
                        .map_err(|e| e.to_string())?
                        .blob_store(),
                };
                if let Some(target_cut) = from_cut.filter(|&c| c > 0) {
                    if let Some(resumed) = ops::resume_at(&ops_dir, Some(blobs.clone()), target_cut)
                        .map_err(|e| e.to_string())?
                    {
                        let start_cut = resumed.cut.checked_add(1).ok_or("checkpoint cut overflow")?;
                        let initial_chain = resumed.steps.chain();
                        let replica = Replica::at(
                            resumed.publisher.into_folded(),
                            Some(blobs.clone()),
                            start_cut,
                            initial_chain,
                        );
                        return Ok(OpenedStream {
                            source: StepSource::Ops {
                                steps: Box::new(resumed.steps),
                                replica: Box::new(replica),
                            },
                            blobs,
                            ops_dir: Some(ops_dir),
                            start_cut,
                            initial_chain,
                            mode_label: format!("ops_checkpoint@{start_cut}"),
                        });
                    }
                }
                let replica = Replica::new(Some(blobs.clone()));
                return Ok(OpenedStream {
                    source: StepSource::Ops {
                        steps: Box::new(steps),
                        replica: Box::new(replica),
                    },
                    blobs,
                    ops_dir: Some(ops_dir),
                    start_cut: 0,
                    initial_chain: [0; 32],
                    mode_label: "ops".into(),
                });
            }
            if mode == SourceMode::Ops {
                let passed: Vec<String> = found
                    .passed
                    .iter()
                    .map(|(dir, why)| format!("{}: {why}", dir.display()))
                    .collect();
                return Err(format!(
                    "{} has no ops store whose records this build reads ({}); use --source auto/whole/retained or ops_archive",
                    tape.display(),
                    passed.join("; ")
                ));
            }
        }
        let reader = open_tape_reader(tape, blobs_override, mode)?;
        let blobs = reader.blob_store();
        let publisher = Publisher::new(Fold::with_blob_store(blobs.clone()));
        let pool = Pool::new().map_err(|e| format!("predecode pool: {e}"))?;
        let mode_label = match mode {
            SourceMode::Auto => {
                if tape.join("archive").is_dir() {
                    "direct_whole".into()
                } else {
                    "direct_retained".into()
                }
            }
            SourceMode::Whole => "direct_whole".into(),
            SourceMode::Retained => "direct_retained".into(),
            SourceMode::Ledger => "direct_ledger".into(),
            SourceMode::Ops => "ops".into(),
        };
        Ok(OpenedStream {
            source: StepSource::Direct {
                reader: Box::new(reader),
                pool,
                window: VecDeque::new(),
                ended: false,
                publisher: Box::new(publisher),
            },
            blobs,
            ops_dir: None,
            start_cut: 0,
            initial_chain: [0; 32],
            mode_label,
        })
    }

    pub(super) fn folded(&self) -> &Folded {
        match self {
            StepSource::Ops { replica, .. } => replica.folded(),
            StepSource::Direct { publisher, .. } => publisher.folded(),
        }
    }

    pub(super) fn ended_reason(&self) -> Option<&str> {
        match self {
            StepSource::Ops { steps, .. } => steps.ended(),
            StepSource::Direct { .. } => None,
        }
    }

    pub(super) fn next_applied(&mut self) -> Result<Option<Applied>, String> {
        match self {
            StepSource::Ops { steps, replica } => {
                steps.next_applied(replica).map_err(|e| e.to_string())
            }
            StepSource::Direct {
                reader,
                pool,
                window,
                ended,
                publisher,
            } => {
                let width = pool.width().max(1);
                while window.len() < width && !*ended {
                    match reader.read_next().map_err(|e| e.to_string())? {
                        Some(env) => {
                            let env = Arc::new(env);
                            let pending = pool.submit(Arc::clone(&env), publisher.codecs());
                            window.push_back((env, pending));
                        }
                        None => *ended = true,
                    }
                }
                let Some((env, pending)) = window.pop_front() else {
                    return Ok(None);
                };
                let published = publisher
                    .take_predecoded(&env, pending.wait())
                    .map_err(|e| e.to_string())?;
                let chain = published.chain;
                let step = match Arc::try_unwrap(published) {
                    Ok(p) => p.step,
                    Err(arc) => arc.step.clone(),
                };
                let receipt = step.receipt.clone();
                let outcome = step_to_outcome(step);
                Ok(Some(Applied {
                    receipt,
                    outcome,
                    chain,
                }))
            }
        }
    }
}
