//! Unified direct step stream for `zstar-state examples`, `train`, `serve`, and `texts`.
//!
//! Streams directly from raw tape segments via a 4-stage concurrent pipeline over ONE
//! `intake::Fold` (zero `intake::bus`, zero `intake::ops`):
//! 1. `zstar-reader`: zstd decompression + tape framing (`TapeReader::read_next`),
//! 2. `zstar-session` + `intake::predecode::Pool`: parallel REST page predecoding + WebSocket
//!    `intake::Session::take` decoding off the fold thread,
//! 3. Main fold thread: `Fold::take_sessioned` (zero `Event` clones, zero synchronous SHA-256
//!    blocking `Fold` + `History` + `Sampler`),
//! 4. `zstar-chain`: background deterministic SHA-256 transition chain queried synchronously via
//!    FIFO barrier only on segment seals, training boundaries, or scored emissions.

use intake::{
    predecode::{Pending, Pool},
    Fold, FoldOutcome, Sessioned,
};
use sha2::{Digest, Sha256};
use std::{
    collections::VecDeque,
    path::Path,
    sync::{mpsc, Arc},
    thread::{self, JoinHandle},
};
use tape::{
    blob::BlobStore,
    record::{Envelope, Record},
    store::TapeReader,
};
use view::{encoding::Encoded, Folded, Transition};

// classified(measured_machine): batch size per channel transfer eliminating per-record futex_wake syscalls across DirectPipeline stages
const CHANNEL_BATCH: usize = 64;
// classified(measured_machine): bounded batch queue keeping TapeReader zstd decompression ahead of predecode/session (~1024 envelopes)
const READER_QUEUE: usize = 16;
// classified(measured_machine): bounded batch queue keeping decoded Sessioned frames ahead of Fold/History (~1024 steps)
const SESSION_QUEUE: usize = 16;
// classified(measured_machine): bounded batch queue keeping background SHA-256 chain hashing off the main fold thread (~2048 steps)
const CHAIN_QUEUE: usize = 32;
// classified(measured_machine): predecode lookahead multiple per worker core to keep REST catalog pages saturated
const PREDECODE_WINDOW_MULT: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SourceMode {
    /// Stream directly from `TapeReader` (`whole` if `tape/archive` exists, else `retained`).
    Auto,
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
            "whole" => Ok(Self::Whole),
            "retained" => Ok(Self::Retained),
            "ledger" => Ok(Self::Ledger),
            other => Err(format!(
                "unsupported --source {other}; expected auto, whole, retained, or ledger"
            )),
        }
    }
}

pub(super) struct OpenedStream {
    pub source: StepSource,
    pub blobs: BlobStore,
    /// Starting cut of the stream (`0` for fresh folds).
    pub start_cut: u64,
    /// Initial chain digest before `start_cut` (`[0; 32]` at cut `0`).
    pub initial_chain: [u8; 32],
    /// Human-readable mode recorded in reports.
    pub mode_label: String,
}

/// One folded step yielded by [`StepSource::next_step`].
pub(super) struct Stepped {
    pub record: Record,
    pub outcome: FoldOutcome,
    /// Immediate chain digest when already computed via [`StepSource::ensure_chain`].
    pub chain: Option<[u8; 32]>,
}

enum ChainCmd {
    Batch(Vec<Transition>),
    Digest(mpsc::SyncSender<[u8; 32]>),
}

type EnvBatch = Result<Vec<Arc<Envelope>>, String>;
type StagedBatch = Result<Vec<(Arc<Envelope>, Sessioned)>, String>;

/// Deterministic step chain commitment linking each folded transition in tape order.
pub(super) fn extend_chain(prev: [u8; 32], transition: &Transition, buf: &mut Vec<u8>) -> [u8; 32] {
    buf.clear();
    transition.encode(buf);
    Sha256::new()
        .chain_update(prev)
        .chain_update(transition.cut.to_le_bytes())
        .chain_update(transition.stamp.wall_ns.to_le_bytes())
        .chain_update(transition.stamp.monotonic_ns.to_le_bytes())
        .chain_update(&*buf)
        .finalize()
        .into()
}

pub(super) struct DirectPipeline {
    fold: Box<Fold>,
    staged_rx: Option<mpsc::Receiver<StagedBatch>>,
    staged_buf: VecDeque<(Arc<Envelope>, Sessioned)>,
    chain_tx: Option<mpsc::SyncSender<ChainCmd>>,
    chain_buf: Vec<Transition>,
    reader_handle: Option<JoinHandle<()>>,
    session_handle: Option<JoinHandle<()>>,
    chain_handle: Option<JoinHandle<()>>,
    ended: bool,
}

impl DirectPipeline {
    fn start(mut reader: TapeReader, blobs: BlobStore) -> Result<Self, String> {
        let mut fold = Fold::with_blob_store(blobs);
        let mut session = fold.take_session();
        let pool = Pool::new().map_err(|e| format!("predecode pool: {e}"))?;
        let window_cap = pool.width().max(1) * PREDECODE_WINDOW_MULT;

        let (env_tx, env_rx) = mpsc::sync_channel::<EnvBatch>(READER_QUEUE);
        let (staged_tx, staged_rx) = mpsc::sync_channel::<StagedBatch>(SESSION_QUEUE);
        let (chain_tx, chain_rx) = mpsc::sync_channel::<ChainCmd>(CHAIN_QUEUE);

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

        let chain_handle = thread::Builder::new()
            .name("zstar-chain".to_owned())
            .spawn(move || {
                let mut chain = [0u8; 32];
                let mut buf = Vec::new();
                for cmd in chain_rx {
                    match cmd {
                        ChainCmd::Batch(items) => {
                            for transition in items {
                                chain = extend_chain(chain, &transition, &mut buf);
                            }
                        }
                        ChainCmd::Digest(reply) => {
                            let _ = reply.send(chain);
                        }
                    }
                }
            })
            .map_err(|e| format!("spawn zstar-chain: {e}"))?;

        Ok(Self {
            fold: Box::new(fold),
            staged_rx: Some(staged_rx),
            staged_buf: VecDeque::with_capacity(CHANNEL_BATCH),
            chain_tx: Some(chain_tx),
            chain_buf: Vec::with_capacity(CHANNEL_BATCH),
            reader_handle: Some(reader_handle),
            session_handle: Some(session_handle),
            chain_handle: Some(chain_handle),
            ended: false,
        })
    }

    fn flush_chain(&mut self) -> Result<(), String> {
        if self.chain_buf.is_empty() {
            return Ok(());
        }
        let batch = std::mem::replace(&mut self.chain_buf, Vec::with_capacity(CHANNEL_BATCH));
        let tx = self.chain_tx.as_ref().ok_or("chain channel closed")?;
        tx.send(ChainCmd::Batch(batch))
            .map_err(|_| "zstar-chain thread exited".to_owned())
    }

    fn send_chain(&mut self, transition: Transition) -> Result<(), String> {
        self.chain_buf.push(transition);
        if self.chain_buf.len() >= CHANNEL_BATCH {
            self.flush_chain()?;
        }
        Ok(())
    }

    fn chain(&mut self) -> Result<[u8; 32], String> {
        self.flush_chain()?;
        let tx = self.chain_tx.as_ref().ok_or("chain channel closed")?;
        let (reply_tx, reply_rx) = mpsc::sync_channel(1);
        tx.send(ChainCmd::Digest(reply_tx))
            .map_err(|_| "zstar-chain thread exited".to_owned())?;
        reply_rx
            .recv()
            .map_err(|_| "zstar-chain thread stopped before answering digest".to_owned())
    }
}

impl Drop for DirectPipeline {
    fn drop(&mut self) {
        self.staged_rx.take();
        self.chain_tx.take();
        if let Some(h) = self.session_handle.take() {
            let _ = h.join();
        }
        if let Some(h) = self.reader_handle.take() {
            let _ = h.join();
        }
        if let Some(h) = self.chain_handle.take() {
            let _ = h.join();
        }
    }
}

pub(super) struct StepSource {
    pipe: Box<DirectPipeline>,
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
    ) -> Result<OpenedStream, String> {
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
        };
        Ok(OpenedStream {
            source: Self {
                pipe: Box::new(pipeline),
            },
            blobs,
            start_cut: 0,
            initial_chain: [0; 32],
            mode_label,
        })
    }

    pub(super) fn folded(&self) -> &Folded {
        self.pipe.fold.folded()
    }

    /// Read and fold the next step. SHA-256 chain linking is deferred to [`Self::commit`]
    /// (or [`Self::ensure_chain`] when a step needs its chain digest before `commit`).
    pub(super) fn next_step(&mut self) -> Result<Option<Stepped>, String> {
        if self.pipe.staged_buf.is_empty() {
            if self.pipe.ended {
                return Ok(None);
            }
            let rx = self
                .pipe
                .staged_rx
                .as_ref()
                .ok_or("session stage receiver closed")?;
            match rx.recv() {
                Ok(Ok(batch)) => {
                    self.pipe.staged_buf.extend(batch);
                }
                Ok(Err(err)) => {
                    self.pipe.ended = true;
                    return Err(err);
                }
                Err(mpsc::RecvError) => {
                    self.pipe.ended = true;
                    return Ok(None);
                }
            }
        }
        let Some((env, sessioned)) = self.pipe.staged_buf.pop_front() else {
            self.pipe.ended = true;
            return Ok(None);
        };
        let outcome = self.pipe.fold.take_sessioned(&env, sessioned)?;
        let record = match Arc::try_unwrap(env) {
            Ok(owned) => owned.record,
            Err(shared) => shared.record.clone(),
        };
        Ok(Some(Stepped {
            record,
            outcome,
            chain: None,
        }))
    }

    /// Compute and cache the exact chain through `stepped` immediately (used only on resume
    /// checks, training-cutoff boundaries, or live scored emissions).
    pub(super) fn ensure_chain(&mut self, stepped: &mut Stepped) -> Result<[u8; 32], String> {
        if let Some(chain) = stepped.chain {
            return Ok(chain);
        }
        self.pipe.send_chain(stepped.outcome.transition.clone())?;
        let chain = self.pipe.chain()?;
        stepped.chain = Some(chain);
        Ok(chain)
    }

    /// Hand a processed step to the background chain stage (no-op if already hashed).
    pub(super) fn commit(&mut self, stepped: Stepped) -> Result<(), String> {
        if stepped.chain.is_some() {
            return Ok(());
        }
        self.pipe.send_chain(stepped.outcome.transition)
    }

    /// Exact chain digest through the last committed step (FIFO barrier).
    pub(super) fn chain(&mut self) -> Result<[u8; 32], String> {
        self.pipe.chain()
    }
}
