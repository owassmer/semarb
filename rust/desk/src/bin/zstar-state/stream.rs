//! Unified step stream for `zstar-state examples` and `texts`.
//!
//! Uses either a compatible `ops` store (`intake::ops::Steps`, with `ops::resume_at` checkpoint
//! fast-start when `--from-cut` is specified and a checkpoint exists at or before it), or streams
//! directly from raw tape segments via a 4-stage concurrent pipeline matching `capture/src/applier.rs`:
//! 1. `zstar-reader`: zstd decompression + tape framing (`TapeReader::read_next`),
//! 2. `zstar-session` + `intake::predecode::Pool`: parallel REST page predecoding + WebSocket
//!    `intake::Session::take` decoding off the fold thread,
//! 3. Main fold thread: `Publisher::take_sessioned_unpublished` (zero `Event` clones, zero
//!    synchronous `Step::encode` / SHA-256 blocking `Fold` + `History` + `Sampler`),
//! 4. `zstar-publish`: background `intake::bus::Publication` linking every step into the exact
//!    bit-identical publisher chain, queried synchronously via FIFO barrier only on segment seals,
//!    training boundaries, or live scored emissions.

use intake::{
    bus::{Publication, Publisher, Receipt, Replica},
    ops::{self, Steps},
    predecode::{Pending, Pool},
    Fold, FoldOutcome, Sessioned,
};
use std::{
    collections::VecDeque,
    path::{Path, PathBuf},
    sync::{mpsc, Arc},
    thread::{self, JoinHandle},
};
use tape::{blob::BlobStore, record::Envelope, store::TapeReader};
use view::Folded;

// classified(measured_machine): batch size per channel transfer eliminating per-record futex_wake syscalls across DirectPipeline stages
const CHANNEL_BATCH: usize = 64;
// classified(measured_machine): bounded batch queue keeping TapeReader zstd decompression ahead of predecode/session (~1024 envelopes)
const READER_QUEUE: usize = 16;
// classified(measured_machine): bounded batch queue keeping decoded Sessioned frames ahead of Fold/History (~1024 steps)
const SESSION_QUEUE: usize = 16;
// classified(measured_machine): bounded batch queue keeping background Publication SHA-256 chain off the main fold thread (~2048 steps)
const PUBLISH_QUEUE: usize = 32;
// classified(measured_machine): predecode lookahead multiple per worker core to keep REST catalog pages saturated
const PREDECODE_WINDOW_MULT: usize = 4;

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

/// One folded step yielded by [`StepSource::next_step`].
pub(super) struct Stepped {
    pub receipt: Receipt,
    pub outcome: FoldOutcome,
    /// Immediate chain digest when already computed (always `Some` in `Ops` mode or when
    /// `sync_chain` was requested; `None` in `Direct` mode until committed to `zstar-publish`).
    pub chain: Option<[u8; 32]>,
}

enum PublishCmd {
    Batch(Vec<(Receipt, FoldOutcome)>),
    Chain(mpsc::SyncSender<Result<[u8; 32], String>>),
}

type EnvBatch = Result<Vec<Arc<Envelope>>, String>;
type StagedBatch = Result<Vec<(Arc<Envelope>, Sessioned)>, String>;

pub(super) struct DirectPipeline {
    publisher: Box<Publisher>,
    staged_rx: Option<mpsc::Receiver<StagedBatch>>,
    staged_buf: VecDeque<(Arc<Envelope>, Sessioned)>,
    publish_tx: Option<mpsc::SyncSender<PublishCmd>>,
    publish_buf: Vec<(Receipt, FoldOutcome)>,
    reader_handle: Option<JoinHandle<()>>,
    session_handle: Option<JoinHandle<()>>,
    publish_handle: Option<JoinHandle<()>>,
    ended: bool,
}

impl DirectPipeline {
    fn start(mut reader: TapeReader, blobs: BlobStore) -> Result<Self, String> {
        let mut publisher = Publisher::new(Fold::with_blob_store(blobs));
        let mut session = publisher.take_session();
        let mut publication: Publication = publisher.publication();
        let pool = Pool::new().map_err(|e| format!("predecode pool: {e}"))?;
        let window_cap = pool.width().max(1) * PREDECODE_WINDOW_MULT;

        let (env_tx, env_rx) = mpsc::sync_channel::<EnvBatch>(READER_QUEUE);
        let (staged_tx, staged_rx) = mpsc::sync_channel::<StagedBatch>(SESSION_QUEUE);
        let (publish_tx, publish_rx) = mpsc::sync_channel::<PublishCmd>(PUBLISH_QUEUE);

        let reader_handle = thread::Builder::new()
            .name("zstar-reader".to_owned())
            .spawn(move || {
                let mut batch = Vec::with_capacity(CHANNEL_BATCH);
                loop {
                    match reader.read_next() {
                        Ok(Some(env)) => {
                            batch.push(Arc::new(env));
                            if batch.len() >= CHANNEL_BATCH {
                                let full = std::mem::replace(
                                    &mut batch,
                                    Vec::with_capacity(CHANNEL_BATCH),
                                );
                                if env_tx.send(Ok(full)).is_err() {
                                    break;
                                }
                            }
                        }
                        Ok(None) => {
                            if !batch.is_empty() {
                                let _ = env_tx.send(Ok(batch));
                            }
                            break;
                        }
                        Err(err) => {
                            if !batch.is_empty() && env_tx.send(Ok(batch)).is_err() {
                                break;
                            }
                            let _ = env_tx.send(Err(err.to_string()));
                            break;
                        }
                    }
                }
            })
            .map_err(|e| format!("spawn zstar-reader: {e}"))?;

        let session_handle = thread::Builder::new()
            .name("zstar-session".to_owned())
            .spawn(move || {
                let mut window: VecDeque<(Arc<Envelope>, Pending)> =
                    VecDeque::with_capacity(window_cap + CHANNEL_BATCH);
                let mut out_batch = Vec::with_capacity(CHANNEL_BATCH);
                let mut eof = false;
                let mut pending_err: Option<String> = None;
                loop {
                    while window.len() < window_cap && !eof {
                        match env_rx.recv() {
                            Ok(Ok(envs)) => {
                                for env in envs {
                                    let pending = pool.submit(Arc::clone(&env), session.codecs());
                                    window.push_back((env, pending));
                                }
                            }
                            Ok(Err(err)) => {
                                pending_err = Some(err);
                                eof = true;
                            }
                            Err(mpsc::RecvError) => eof = true,
                        }
                    }
                    let Some((env, pending)) = window.pop_front() else {
                        if !out_batch.is_empty() && staged_tx.send(Ok(out_batch)).is_err() {
                            break;
                        }
                        if let Some(err) = pending_err.take() {
                            let _ = staged_tx.send(Err(err));
                        }
                        break;
                    };
                    let sessioned = session.take(&env, false, pending.wait());
                    out_batch.push((env, sessioned));
                    if out_batch.len() >= CHANNEL_BATCH {
                        let full = std::mem::replace(
                            &mut out_batch,
                            Vec::with_capacity(CHANNEL_BATCH),
                        );
                        if staged_tx.send(Ok(full)).is_err() {
                            break;
                        }
                    }
                }
            })
            .map_err(|e| format!("spawn zstar-session: {e}"))?;

        let publish_handle = thread::Builder::new()
            .name("zstar-publish".to_owned())
            .spawn(move || {
                let mut pub_err: Option<String> = None;
                for cmd in publish_rx {
                    match cmd {
                        PublishCmd::Batch(items) => {
                            if pub_err.is_none() {
                                for (receipt, outcome) in items {
                                    if let Err(err) = publication.publish(receipt, outcome) {
                                        pub_err = Some(err.to_string());
                                        break;
                                    }
                                }
                            }
                        }
                        PublishCmd::Chain(reply) => {
                            let result = match &pub_err {
                                Some(err) => Err(err.clone()),
                                None => Ok(publication.chain()),
                            };
                            let _ = reply.send(result);
                        }
                    }
                }
            })
            .map_err(|e| format!("spawn zstar-publish: {e}"))?;

        Ok(Self {
            publisher: Box::new(publisher),
            staged_rx: Some(staged_rx),
            staged_buf: VecDeque::with_capacity(CHANNEL_BATCH),
            publish_tx: Some(publish_tx),
            publish_buf: Vec::with_capacity(CHANNEL_BATCH),
            reader_handle: Some(reader_handle),
            session_handle: Some(session_handle),
            publish_handle: Some(publish_handle),
            ended: false,
        })
    }

    fn flush_publish(&mut self) -> Result<(), String> {
        if self.publish_buf.is_empty() {
            return Ok(());
        }
        let batch = std::mem::replace(&mut self.publish_buf, Vec::with_capacity(CHANNEL_BATCH));
        let tx = self
            .publish_tx
            .as_ref()
            .ok_or("publish channel closed")?;
        tx.send(PublishCmd::Batch(batch))
            .map_err(|_| "zstar-publish thread exited".to_owned())
    }

    fn send_publish(&mut self, receipt: Receipt, outcome: FoldOutcome) -> Result<(), String> {
        self.publish_buf.push((receipt, outcome));
        if self.publish_buf.len() >= CHANNEL_BATCH {
            self.flush_publish()?;
        }
        Ok(())
    }

    fn chain(&mut self) -> Result<[u8; 32], String> {
        self.flush_publish()?;
        let tx = self
            .publish_tx
            .as_ref()
            .ok_or("publish channel closed")?;
        let (reply_tx, reply_rx) = mpsc::sync_channel(1);
        tx.send(PublishCmd::Chain(reply_tx))
            .map_err(|_| "zstar-publish thread exited".to_owned())?;
        reply_rx
            .recv()
            .map_err(|_| "zstar-publish thread stopped before answering chain".to_owned())?
    }
}

impl Drop for DirectPipeline {
    fn drop(&mut self) {
        // Close downstream channels first so reader -> session -> publish wind down cleanly
        // even on early `--end` exit or error.
        self.staged_rx.take();
        self.publish_tx.take();
        if let Some(h) = self.session_handle.take() {
            let _ = h.join();
        }
        if let Some(h) = self.reader_handle.take() {
            let _ = h.join();
        }
        if let Some(h) = self.publish_handle.take() {
            let _ = h.join();
        }
    }
}

/// Clone only the fields consumed by `Step::of` / `Publication::publish` on the rare scored steps
/// that require the step's chain digest before `commit()` (never called during `examples` or
/// training prefix).
fn clone_outcome_for_publish(outcome: &FoldOutcome) -> FoldOutcome {
    FoldOutcome {
        trade: outcome.trade,
        reportable: outcome.reportable,
        cut: outcome.cut,
        stamp: outcome.stamp,
        transition: outcome.transition.clone(),
        events: Vec::new(),
        observations: Vec::new(),
        bulletins: outcome.bulletins.clone(),
        decode_error: outcome.decode_error.clone(),
        forecast_receipt: outcome.forecast_receipt,
        latency: outcome.latency.clone(),
        routes: outcome.routes.clone(),
        requests: outcome.requests.clone(),
        stated_by: outcome.stated_by.clone(),
        public: outcome.public,
    }
}

pub(super) enum StepSource {
    Ops {
        steps: Box<Steps>,
        replica: Box<Replica>,
        last_chain: [u8; 32],
    },
    Direct(Box<DirectPipeline>),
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
                        let start_cut = resumed
                            .cut
                            .checked_add(1)
                            .ok_or("checkpoint cut overflow")?;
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
                                last_chain: initial_chain,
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
                        last_chain: [0; 32],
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
        let pipeline = DirectPipeline::start(reader, blobs.clone())?;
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
            source: StepSource::Direct(Box::new(pipeline)),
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
            StepSource::Direct(pipe) => pipe.publisher.folded(),
        }
    }

    pub(super) fn ended_reason(&self) -> Option<&str> {
        match self {
            StepSource::Ops { steps, .. } => steps.ended(),
            StepSource::Direct(_) => None,
        }
    }

    /// Read and fold the next step. In `Direct` mode, publishing and SHA-256 chain linking are
    /// deferred to [`Self::commit`] (or [`Self::ensure_chain`] when a step needs its chain digest
    /// before `commit`) with zero cloning of `Transition` or `Event`s on the hot path.
    pub(super) fn next_step(&mut self) -> Result<Option<Stepped>, String> {
        match self {
            StepSource::Ops {
                steps,
                replica,
                last_chain,
            } => match steps.next_applied(replica).map_err(|e| e.to_string())? {
                Some(applied) => {
                    *last_chain = applied.chain;
                    Ok(Some(Stepped {
                        receipt: applied.receipt,
                        outcome: applied.outcome,
                        chain: Some(applied.chain),
                    }))
                }
                None => Ok(None),
            },
            StepSource::Direct(pipe) => {
                if pipe.staged_buf.is_empty() {
                    if pipe.ended {
                        return Ok(None);
                    }
                    let rx = pipe
                        .staged_rx
                        .as_ref()
                        .ok_or("session stage receiver closed")?;
                    match rx.recv() {
                        Ok(Ok(batch)) => {
                            pipe.staged_buf.extend(batch);
                        }
                        Ok(Err(err)) => {
                            pipe.ended = true;
                            return Err(err);
                        }
                        Err(mpsc::RecvError) => {
                            pipe.ended = true;
                            return Ok(None);
                        }
                    }
                }
                let Some((env, sessioned)) = pipe.staged_buf.pop_front() else {
                    pipe.ended = true;
                    return Ok(None);
                };
                let (receipt, outcome) = pipe
                    .publisher
                    .take_sessioned_unpublished(&env, sessioned)
                    .map_err(|e| e.to_string())?;
                Ok(Some(Stepped {
                    receipt,
                    outcome,
                    chain: None,
                }))
            }
        }
    }

    /// Compute and cache the exact publisher chain through `stepped` immediately (used only on
    /// resume checks, training-cutoff boundaries, or live scored emissions).
    pub(super) fn ensure_chain(&mut self, stepped: &mut Stepped) -> Result<[u8; 32], String> {
        if let Some(chain) = stepped.chain {
            return Ok(chain);
        }
        match self {
            StepSource::Ops { last_chain, .. } => {
                stepped.chain = Some(*last_chain);
                Ok(*last_chain)
            }
            StepSource::Direct(pipe) => {
                pipe.send_publish(
                    stepped.receipt.clone(),
                    clone_outcome_for_publish(&stepped.outcome),
                )?;
                let chain = pipe.chain()?;
                stepped.chain = Some(chain);
                Ok(chain)
            }
        }
    }

    /// Hand a processed step to the background `Publication` stage (no-op if already published
    /// synchronously or in `Ops` mode).
    pub(super) fn commit(&mut self, stepped: Stepped) -> Result<(), String> {
        match self {
            StepSource::Ops { .. } => Ok(()),
            StepSource::Direct(pipe) => {
                if stepped.chain.is_some() {
                    return Ok(());
                }
                pipe.send_publish(stepped.receipt, stepped.outcome)
            }
        }
    }

    /// Exact publisher chain digest through the last committed step (FIFO barrier in `Direct` mode).
    pub(super) fn chain(&mut self) -> Result<[u8; 32], String> {
        match self {
            StepSource::Ops { last_chain, .. } => Ok(*last_chain),
            StepSource::Direct(pipe) => pipe.chain(),
        }
    }
}
