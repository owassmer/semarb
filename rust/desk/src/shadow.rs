//! Shadow optimization owns an independent reader of the same canonical tape and fold.
//!
//! The live follower publishes only an exclusive evidence cut. One atomic mailbox retains the
//! newest pending request while the worker completes its frozen cut; coalescing requests never
//! omits a source record. The worker performs reconstruction, optimization, serialization and
//! persistence without borrowing, cloning or locking the live view. A late result remains a
//! result at its original cut, never an executable assertion about the newer live state.

use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};

use crate::Desk;

/// The same tape and optional verified archives supplied to the live reader.
#[derive(Clone)]
pub struct ShadowSource {
    pub tape_dir: PathBuf,
    pub archive_dir: Option<PathBuf>,
    pub blob_dir: Option<PathBuf>,
}

impl ShadowSource {
    fn open(&self) -> Result<Desk, String> {
        let mut desk = match &self.archive_dir {
            Some(archive) => Desk::open_view_only_with_archive(&self.tape_dir, archive),
            None => Desk::open_view_only(&self.tape_dir),
        }
        .map_err(|error| error.to_string())?;
        if let Some(directory) = &self.blob_dir {
            desk.set_blob_dir(directory.clone());
        }
        Ok(desk)
    }
}

#[derive(Default)]
struct Shared {
    observed_cut: AtomicU64,
    requested_cut: AtomicU64,
    active_cut: AtomicU64,
    completed_cut: AtomicU64,
    completed_decisions: AtomicU64,
    stopping: AtomicBool,
}

/// Nonblocking progress observations. These counters carry scheduling information only;
/// neither elapsed time nor a worker's arrival order changes the canonical economic payload.
#[derive(Clone)]
pub struct ShadowProgress(Arc<Shared>);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShadowStatus {
    pub observed_cut: u64,
    pub requested_cut: u64,
    pub active_cut: u64,
    pub completed_cut: u64,
    pub completed_decisions: u64,
}

impl ShadowProgress {
    pub fn status(&self) -> ShadowStatus {
        // Read requested last: a published active/completed cut was requested first. No
        // multiword atomic snapshot is claimed, and the original cut of each result is exact.
        let completed_cut = self.0.completed_cut.load(Ordering::Acquire);
        let active_cut = self.0.active_cut.load(Ordering::Acquire);
        let completed_decisions = self.0.completed_decisions.load(Ordering::Acquire);
        let requested_cut = self.0.requested_cut.load(Ordering::Acquire);
        let observed_cut = self.0.observed_cut.load(Ordering::Acquire);
        ShadowStatus {
            observed_cut,
            requested_cut,
            active_cut,
            completed_cut,
            completed_decisions,
        }
    }

    /// Tape records observed after the frozen decision cut, including derived records that
    /// do not request another global solve. This never confers authority
    /// to apply that decision at the newer cut.
    pub fn lag_after(&self, cut: u64) -> Result<u64, String> {
        self.0
            .observed_cut
            .load(Ordering::Acquire)
            .checked_sub(cut)
            .ok_or_else(|| format!("decision cut {cut} exceeds the observed tape cut"))
    }
}

/// One slow worker and one pending-cut mailbox. The processing callback is invoked with a
/// worker-owned view at exactly the requested cut, after complete-prefix and decode checks.
/// It may block on optimization or output; requesting another cut never waits for it.
pub struct ShadowWorker {
    progress: ShadowProgress,
    worker: Option<JoinHandle<Result<(), String>>>,
}

impl ShadowWorker {
    pub fn spawn<F>(source: ShadowSource, mut process: F) -> Result<Self, String>
    where
        F: FnMut(&Desk, &ShadowProgress) -> Result<(), String> + Send + 'static,
    {
        let progress = ShadowProgress(Arc::new(Shared::default()));
        let state = progress.clone();
        let worker = thread::Builder::new()
            .name("shadow-optimizer".to_owned())
            .spawn(move || {
                let mut desk = source.open()?;
                let mut completed = 0;
                loop {
                    if state.0.stopping.load(Ordering::Acquire) {
                        return Ok(());
                    }
                    let requested = state.0.requested_cut.load(Ordering::Acquire);
                    if requested <= completed {
                        // unpark retains a token if a request races with this park.
                        thread::park();
                        continue;
                    }
                    state.0.active_cut.store(requested, Ordering::Release);
                    desk.catch_up_to_cut(requested)
                        .map_err(|error| format!("shadow cut {requested}: {error}"))?;
                    if desk.counts().decode_errors != 0 {
                        return Err(format!(
                            "shadow cut {requested}: evidence contains {} decode errors",
                            desk.counts().decode_errors
                        ));
                    }
                    if state.0.stopping.load(Ordering::Acquire) {
                        return Ok(());
                    }
                    desk.fold_mut()
                        .prepare_source_texts()
                        .map_err(|error| format!("shadow cut {requested} source text: {error}"))?;
                    process(&desk, &state)
                        .map_err(|error| format!("shadow cut {requested}: {error}"))?;
                    completed = requested;
                    state.0.completed_cut.store(completed, Ordering::Release);
                    state.0.completed_decisions.fetch_add(1, Ordering::Release);
                }
            })
            .map_err(|error| format!("start shadow optimizer: {error}"))?;
        Ok(Self {
            progress,
            worker: Some(worker),
        })
    }

    /// Publish a monotonically increasing exclusive cut. A newer pending cut replaces the
    /// previous pending request, but the worker still folds their entire intervening history.
    /// Duplicate requests are idempotent; a regressing request is an explicit caller error.
    pub fn request(&self, cut: u64) -> Result<bool, String> {
        if self.progress.0.stopping.load(Ordering::Acquire) || self.worker.is_none() {
            return Err("shadow optimizer is stopped".to_owned());
        }
        self.observe(cut);
        let previous = self
            .progress
            .0
            .requested_cut
            .fetch_max(cut, Ordering::AcqRel);
        if cut < previous {
            return Err(format!(
                "requested evidence cut {cut} precedes pending cut {previous}"
            ));
        }
        if cut == previous {
            return Ok(false);
        }
        if let Some(worker) = &self.worker {
            worker.thread().unpark();
        }
        Ok(true)
    }

    /// Update the live reader's cut without scheduling work for a derived decision record.
    /// Source events call `request`, which also publishes this observation before its request.
    pub fn observe(&self, cut: u64) {
        self.progress
            .0
            .observed_cut
            .fetch_max(cut, Ordering::AcqRel);
    }

    pub fn progress(&self) -> ShadowProgress {
        self.progress.clone()
    }

    /// Observe a failed or panicked worker without waiting for an active solve or output write.
    pub fn check(&mut self) -> Result<(), String> {
        if self.worker.as_ref().is_some_and(JoinHandle::is_finished) {
            let worker = self.worker.take().expect("finished worker exists");
            join(worker)?;
            if !self.progress.0.stopping.load(Ordering::Acquire) {
                return Err("shadow optimizer stopped before shutdown".to_owned());
            }
        }
        Ok(())
    }

    /// Explicit orderly shutdown for a caller that can wait for its in-flight work. Dropping
    /// the handle only requests a stop, so an ingestion error cannot block on the slow worker.
    pub fn finish(mut self) -> Result<(), String> {
        self.stop();
        match self.worker.take() {
            Some(worker) => join(worker),
            None => Ok(()),
        }
    }

    fn stop(&self) {
        self.progress.0.stopping.store(true, Ordering::Release);
        if let Some(worker) = &self.worker {
            worker.thread().unpark();
        }
    }
}

impl Drop for ShadowWorker {
    fn drop(&mut self) {
        self.stop();
    }
}

fn join(worker: JoinHandle<Result<(), String>>) -> Result<(), String> {
    worker
        .join()
        .map_err(|_| "shadow optimizer panicked".to_owned())?
}
