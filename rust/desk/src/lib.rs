//! The desk: key-less tape follower, optional learned state stepper, rulebook reader, and decision
//! engine.
//!
//! Security boundary: `desk` never links `wire` or `capture` and holds no venue keys or sockets.
//! Live following and historical replay both execute `Desk::step_one`, running the identical
//! `intake::Fold` (+ optional `latent::Latent::step`) transition record by record. Inspection
//! commands (`count`, `streams`, `books`, `reconcile`, `rulebooks`) open in view-only mode via
//! [`Desk::open_view_only`] so zero neural steps are wasted when no latent read is requested.

pub mod decide;
pub mod economic;
pub mod persistence;
pub mod policy_entropy;
pub mod settlement;
pub mod shadow;

pub use proposer;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use exact::num::Mag;
use intake::Fold;
use latent::{Latent, LatentError, LatentState};
use serde_json::Value;
use tape::blob::BlobStore;
use tape::record::{Direction, Record};
use tape::store::TapeReader;
use view::{Stamp, View};

#[derive(Debug)]
pub enum DeskError {
    Tape(io::Error),
    Latent(LatentError),
}

impl fmt::Display for DeskError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeskError::Tape(err) => write!(f, "tape read error: {err}"),
            DeskError::Latent(err) => write!(f, "latent step error: {err}"),
        }
    }
}

impl std::error::Error for DeskError {}

/// One declared capture stream announced in `capture:runtime/streams`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredStream {
    pub origin: String,
    pub channel: String,
    pub kind: String,
    pub required: bool,
}

/// Live record and frame counts folded by the desk.
#[derive(Debug, Default, Clone)]
pub struct DeskCounts {
    pub records: u64,
    pub economic_decisions: u64,
    pub events: u64,
    pub decode_errors: u64,
    pub stepped: u64,
    pub by_origin: BTreeMap<String, u64>,
    pub by_channel: BTreeMap<(String, String), u64>,
    pub decode_error_counts: BTreeMap<(String, String, String), u64>,
    pub decode_error_samples: BTreeMap<(String, String, String), String>,
    pub declared_streams: BTreeMap<u64, DeclaredStream>,
    pub subscribed_streams: BTreeSet<u64>,
    pub answered_streams: BTreeSet<u64>,
}

impl DeskCounts {
    /// Count of declared streams required to answer before promotion.
    pub fn streams_declared(&self) -> usize {
        self.declared_streams
            .values()
            .filter(|d| d.required)
            .count()
    }

    /// Count of required declared streams that have answered cleanly after subscribing.
    pub fn streams_answered(&self) -> usize {
        self.declared_streams
            .iter()
            .filter(|(id, d)| d.required && self.answered_streams.contains(id))
            .count()
    }

    /// Every required declared stream that has not yet answered cleanly.
    pub fn pending_streams(&self) -> Vec<(u64, &DeclaredStream, bool)> {
        self.declared_streams
            .iter()
            .filter(|(id, d)| d.required && !self.answered_streams.contains(id))
            .map(|(id, d)| (*id, d, self.subscribed_streams.contains(id)))
            .collect()
    }
}

/// The desk following a tape through `intake::Fold` and optional `latent::Latent`.
pub struct Desk {
    reader: TapeReader,
    fold: Fold,
    latent: Option<(Latent, LatentState)>,
    counts: DeskCounts,
    stopped_reason: Option<String>,
}

impl Desk {
    /// Open a desk with both exact `View` folding and `Latent` stepping enabled.
    pub fn open(tape_dir: &Path, latent: Latent) -> Result<Self, DeskError> {
        let reader = TapeReader::open(tape_dir).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: Some((latent, LatentState::new())),
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Open a pure exact `View` desk without instantiating or stepping `Latent` weights.
    pub fn open_view_only(tape_dir: &Path) -> Result<Self, DeskError> {
        let reader = TapeReader::open(tape_dir).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: None,
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Reconstruct the full timeline using SHA-256-verified archived rolling segments.
    pub fn open_view_only_with_archive(
        tape_dir: &Path,
        archive_dir: &Path,
    ) -> Result<Self, DeskError> {
        let reader =
            TapeReader::open_with_archive(tape_dir, archive_dir).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: None,
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Open a pure exact `View` desk reading 100% of permanent `ledger_*` records to live EOF
    /// while capping rolling `seg_*` frames at `max_rolling` (for fast promotion readiness checks).
    pub fn open_view_only_with_rolling_limit(
        tape_dir: &Path,
        max_rolling: u64,
    ) -> Result<Self, DeskError> {
        let reader =
            TapeReader::open_with_rolling_limit(tape_dir, max_rolling).map_err(DeskError::Tape)?;
        let fold = Fold::with_blob_store(reader.blob_store());
        Ok(Self {
            reader,
            fold,
            latent: None,
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
    }

    /// Override the content-addressed blob directory checked during folding and lazy document loads.
    pub fn set_blob_dir(&mut self, blob_dir: PathBuf) {
        let store = BlobStore::new(blob_dir.clone());
        self.reader.set_blob_dir(blob_dir);
        self.fold.set_blob_store(store);
    }

    /// Content-addressed blob store bound to this desk.
    pub fn blob_store(&self) -> BlobStore {
        self.reader.blob_store()
    }

    /// Load venue term JSON files from `dir` directly into this desk's `View`.
    pub fn load_venue_terms_dir(&mut self, dir: &Path) -> Result<usize, String> {
        self.fold
            .load_venue_terms_dir(dir)
            .map_err(|err| err.to_string())
    }

    /// Fold (and optionally step `Latent` on) one tape record, returning `Ok(Some(seq))` or
    /// `Ok(None)` at current EOF.
    pub fn step_one(&mut self) -> Result<Option<u64>, DeskError> {
        let Some(env) = self.reader.read_next().map_err(DeskError::Tape)? else {
            return Ok(None);
        };
        let seq = env.seq.0;
        let stamp = Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        let flow = match &env.record {
            Record::Frame {
                stream_id,
                origin,
                channel,
                direction,
                payload,
                ..
            } => {
                if origin == "capture"
                    && channel == "runtime/streams"
                    && *direction == Direction::In
                {
                    if let Ok(v) = serde_json::from_slice::<Value>(payload) {
                        if let Some(arr) = v.get("streams").and_then(Value::as_array) {
                            for item in arr {
                                if let (Some(id), Some(orig), Some(ch), Some(kind)) = (
                                    item.get("stream_id").and_then(Value::as_u64),
                                    item.get("origin").and_then(Value::as_str),
                                    item.get("channel").and_then(Value::as_str),
                                    item.get("kind").and_then(Value::as_str),
                                ) {
                                    let req =
                                        item.get("required").and_then(Value::as_bool) == Some(true);
                                    self.counts.declared_streams.insert(
                                        id,
                                        DeclaredStream {
                                            origin: orig.to_owned(),
                                            channel: ch.to_owned(),
                                            kind: kind.to_owned(),
                                            required: req,
                                        },
                                    );
                                }
                            }
                        }
                    }
                } else {
                    if *direction == Direction::Out {
                        self.counts.subscribed_streams.insert(*stream_id);
                        if let Some(ds) = self.counts.declared_streams.get_mut(stream_id) {
                            ds.required = true;
                        }
                    }
                    *self.counts.by_origin.entry(origin.clone()).or_insert(0) += 1;
                    *self
                        .counts
                        .by_channel
                        .entry((origin.clone(), channel.clone()))
                        .or_insert(0) += 1;
                }
                Some(format!("{origin}:{channel}"))
            }
            Record::Stopped { reason } => {
                self.stopped_reason = Some(reason.clone());
                None
            }
            Record::EconomicDecision { .. } => {
                self.counts.economic_decisions += 1;
                None
            }
            Record::Began { .. }
            | Record::DecisionEntropy { .. }
            | Record::PolicyCommitment { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::Word { .. } => None,
        };

        let out = self.fold.take(&env);
        self.counts.records += 1;
        self.counts.events += u64::try_from(out.events.len()).expect("len fits u64");

        if out.decode_error.is_none() {
            if let Record::Frame {
                stream_id,
                origin,
                direction: Direction::In,
                ..
            } = &env.record
            {
                if origin != "capture" {
                    if let Some(ds) = self.counts.declared_streams.get(stream_id) {
                        let needs_sub = ds.kind == "ws" || ds.kind == "brokerage";
                        if !needs_sub || self.counts.subscribed_streams.contains(stream_id) {
                            self.counts.answered_streams.insert(*stream_id);
                        }
                    }
                }
            }
        }

        if let Some(ref err) = out.decode_error {
            self.counts.decode_errors += 1;
            let key = (err.origin.clone(), err.channel.clone(), err.detail.clone());
            *self
                .counts
                .decode_error_counts
                .entry(key.clone())
                .or_insert(0) += 1;
            if let std::collections::btree_map::Entry::Vacant(vac) =
                self.counts.decode_error_samples.entry(key)
            {
                if let Record::Frame { payload, .. } = &env.record {
                    let slice = if payload.len() > 240 {
                        &payload[..240]
                    } else {
                        payload.as_slice()
                    };
                    vac.insert(String::from_utf8_lossy(slice).into_owned());
                }
            }
            if let Some((latent, state)) = &mut self.latent {
                if let Some(ref f) = flow {
                    latent
                        .step_owed(state, self.fold.view(), f)
                        .map_err(DeskError::Latent)?;
                } else {
                    state.pass(self.fold.view());
                }
            }
        } else if !out.events.is_empty() {
            if let Some((latent, state)) = &mut self.latent {
                latent
                    .step(state, self.fold.view(), stamp, flow.as_deref(), &out.events)
                    .map_err(DeskError::Latent)?;
                self.counts.stepped += 1;
            }
        } else if let Some((_, state)) = &mut self.latent {
            state.pass(self.fold.view());
        }
        Ok(Some(seq))
    }

    /// Consume every record currently available on the tape, returning the count processed.
    pub fn catch_up(&mut self) -> Result<u64, DeskError> {
        let mut n = 0u64;
        while self.step_one()?.is_some() {
            n += 1;
        }
        Ok(n)
    }

    fn complete_prefix_cut(&self) -> Result<u64, DeskError> {
        let cut = self.view().cut_u64();
        if self.counts.records != cut {
            return Err(DeskError::Tape(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "reader cut {cut} has only {} recorded prefix entries",
                    self.counts.records
                ),
            )));
        }
        Ok(cut)
    }

    /// Fold the next record only as part of a complete prefix. Production decisions require
    /// this stronger boundary; an inspection reader may instead use retained-range jumps.
    pub fn step_one_contiguous(&mut self) -> Result<Option<u64>, DeskError> {
        let expected = self.complete_prefix_cut()?;
        let actual = self.step_one()?;
        if let Some(actual) = actual {
            if actual != expected {
                return Err(DeskError::Tape(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "evidence prefix missing at {expected}; next retained record is {actual}"
                    ),
                )));
            }
        }
        Ok(actual)
    }

    /// Reconstruct exactly an exclusive evidence cut, without reading a later record. A
    /// retained-range jump is useful for monitoring but cannot establish this prefix. Keeping
    /// the optimizer's reader here avoids copying or locking another desk's changing view.
    pub fn catch_up_to_cut(&mut self, target: u64) -> Result<u64, DeskError> {
        let starting_cut = self.complete_prefix_cut()?;
        if starting_cut > target {
            return Err(DeskError::Tape(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("evidence cut {target} precedes reader cut {starting_cut}"),
            )));
        }
        let mut expected = starting_cut;
        while expected < target {
            self.step_one_contiguous()?.ok_or_else(|| {
                DeskError::Tape(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    format!("evidence ends at {expected} before requested cut {target}"),
                ))
            })?;
            expected = expected.checked_add(1).ok_or_else(|| {
                DeskError::Tape(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "evidence sequence overflow",
                ))
            })?;
        }
        Ok(target - starting_cut)
    }

    /// Consume up to `max_records` currently available records on the tape, returning the count
    /// processed (used by bounded live cut checks on high-volume tapes).
    pub fn catch_up_limit(&mut self, max_records: u64) -> Result<u64, DeskError> {
        let mut n = 0u64;
        while n < max_records && self.step_one()?.is_some() {
            n += 1;
        }
        Ok(n)
    }

    pub fn view(&self) -> &View {
        self.fold.view()
    }

    pub fn fold_mut(&mut self) -> &mut Fold {
        &mut self.fold
    }

    pub fn state(&self) -> Option<&LatentState> {
        self.latent.as_ref().map(|(_, s)| s)
    }

    pub fn latent(&self) -> Option<&Latent> {
        self.latent.as_ref().map(|(l, _)| l)
    }

    pub fn counts(&self) -> &DeskCounts {
        &self.counts
    }

    pub fn stopped_reason(&self) -> Option<&str> {
        self.stopped_reason.as_deref()
    }

    pub fn cut(&self) -> Mag {
        self.fold.view().cut()
    }
}
