//! The desk: key-less tape follower, optional learned state stepper, rulebook reader, and decision
//! engine.
//!
//! Security boundary: `desk` never links `wire` or `capture` and holds no venue keys or sockets.
//! Live following and historical replay both execute `Desk::step_one`, running the identical
//! `intake::Fold` (+ optional `latent::Latent::step`) transition record by record. Inspection
//! commands (`count`, `streams`, `books`, `reconcile`, `rulebooks`) open in view-only mode via
//! [`Desk::open_view_only`] so zero neural steps are wasted when no latent read is requested.

pub mod decide;
pub mod settlement;

pub use proposer;

use std::collections::BTreeMap;
use std::fmt;
use std::io;
use std::path::Path;

use exact::num::Mag;
use intake::Fold;
use latent::{Latent, LatentError, LatentState};
use tape::record::Record;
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

/// Live record and frame counts folded by the desk.
#[derive(Debug, Default, Clone)]
pub struct DeskCounts {
    pub records: u64,
    pub events: u64,
    pub decode_errors: u64,
    pub stepped: u64,
    pub by_origin: BTreeMap<String, u64>,
    pub by_channel: BTreeMap<(String, String), u64>,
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
        let mut fold = Fold::new();
        let _ = fold.load_default_venue_terms();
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
        let mut fold = Fold::new();
        let _ = fold.load_default_venue_terms();
        Ok(Self {
            reader,
            fold,
            latent: None,
            counts: DeskCounts::default(),
            stopped_reason: None,
        })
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
                origin, channel, ..
            } => {
                *self.counts.by_origin.entry(origin.clone()).or_insert(0) += 1;
                *self
                    .counts
                    .by_channel
                    .entry((origin.clone(), channel.clone()))
                    .or_insert(0) += 1;
                Some(format!("{origin}:{channel}"))
            }
            Record::Stopped { reason } => {
                self.stopped_reason = Some(reason.clone());
                None
            }
            Record::Began { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::Word { .. } => None,
        };

        let out = self.fold.take(&env);
        self.counts.records += 1;
        self.counts.events += u64::try_from(out.events.len()).expect("len fits u64");

        if out.decode_error.is_some() {
            self.counts.decode_errors += 1;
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
                    .step(
                        state,
                        self.fold.view(),
                        stamp,
                        flow.as_deref(),
                        &out.events,
                    )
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
