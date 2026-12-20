//! Recorded conditional grants. Decision-side prepares canonical templates, authorization
//! commitments, and encoded `MarketRead` dependencies for `prepare_grant`; EXEC
//! (`capture::orders::reactor`) owns the live SHM guard watcher and in-process `GrantTrigger`
//! dispatch so armed policies survive `decide` restarts, OOMs, and warm handoffs.
use desk::hot_path::market::{Bindings, Dependency};
use serde_json::Value;
use std::{
    path::Path,
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc,
    },
    thread::JoinHandle,
};
use tape::{
    clock,
    shm::{cells::CellsReader, changes::ChangesReader},
    submission::{WriteFailure, Writing},
};
use view::{
    encoding::{Encoded, GrantTrigger},
    Exercise, MarketRead, OrderRequest,
};

#[path = "reaction/custody.rs"]
mod custody;

#[path = "reaction/wire.rs"]
mod wire;

#[path = "reaction/replay.rs"]
pub(super) mod replay;

#[path = "reaction/snapshot.rs"]
mod snapshot;
pub(super) use snapshot::{measurement, Snapshot};

#[cfg(test)]
#[path = "reaction/tests.rs"]
mod tests;

pub(super) struct Plan {
    cut: u64,
    grants: Vec<Value>,
    templates: Vec<Vec<u8>>,
    dependencies: Vec<Vec<u8>>,
}

fn template(request: &OrderRequest, reads: &[MarketRead]) -> Vec<u8> {
    let mut exercise = Exercise {
        request: request.clone(),
        reads: reads.to_vec(),
    };
    GrantTrigger::reset(&mut exercise);
    let mut bytes = Vec::new();
    exercise.encode(&mut bytes);
    bytes
}

impl Plan {
    /// The portfolio producer must jointly fund all subsets of this publication.
    /// Replacements with overlapping resources require a new custody cut.
    pub(super) fn prepare(
        snapshot: &mut Snapshot,
        requests: &[OrderRequest],
        inputs: &[Dependency],
        source: &mut intake::markets::Markets,
    ) -> Result<Self, String> {
        let decision = requests
            .first()
            .and_then(|r| r.decision.clone())
            .ok_or("missing decision")?;
        if snapshot.chain != Some(decision.chain) {
            return Err("conditional order cites another ledger chain".into());
        }
        let mut bindings = Bindings::new(inputs)?;
        let mut dependencies = Vec::with_capacity(inputs.len());
        for dep in inputs {
            let mut raw = Vec::new();
            dep.to_market_read().encode(&mut raw);
            dependencies.push(raw);
        }
        // Each native alternative is one act. Its legs share a predicate
        // and expiry, while custody still receives a witness per order.
        let mut templates = Vec::with_capacity(requests.len());
        let remaining = requests
            .iter()
            .filter(|r| !matches!(r.act, view::Act::Cancel { .. }))
            .count();
        let mut grants = Vec::with_capacity(remaining);
        for request in requests {
            let reference = request.decision.as_ref().ok_or("missing order decision")?;
            if reference.menu != decision.menu
                || reference.cut != decision.cut
                || reference.chain != decision.chain
            {
                return Err("conditional orders span different decisions".into());
            }
            if matches!(request.act, view::Act::Cancel { .. }) {
                templates.push(template(request, &[]));
                continue;
            }
            let _ = bindings.bind(request)?;
            let (grant, reads) = bindings.authorization(&request.client_order_id)?;
            grants.push(grant);
            templates.push(template(request, reads));
        }
        if source.run() != snapshot.run {
            return Err("market feed and cells from different writers".into());
        }
        Ok(Self {
            cut: decision.cut,
            grants,
            templates,
            dependencies,
        })
    }

    pub(super) fn authorizations(&self) -> &[Value] {
        &self.grants
    }
}

fn authorized(request: &OrderRequest, seq: u64, current: &AtomicU64) -> bool {
    seq != 0
        && seq == current.load(Ordering::Acquire)
        && clock::now().monotonic_ns < request.deadline_monotonic_ns
}

/// Give a started IPC frame one more nonblocking write. A completed frame
/// still owns its reply when a newer decision has superseded its grant.
fn advance_write(
    attempt: &mut Result<Writing, WriteFailure>,
    order: &OrderRequest,
    seq: u64,
    current: &AtomicU64,
) -> bool {
    let Ok(frame) = attempt else { return true };
    if frame.complete() {
        return true;
    }
    match frame.advance(|| authorized(order, seq, current)) {
        Ok(()) => frame.complete(),
        Err(error) => {
            *attempt = Err(error);
            true
        }
    }
}

/// Superseding a custody sequence disarms the former policy, including bytes awaiting IPC.
/// Guard dispatch runs in-process inside EXEC (`capture::orders::reactor`), leaving all
/// strategy cores free for `decide`.
pub(super) struct Handle {
    // The serial WAL writer advances the staged sequence. The reader
    // follows only durable activation or an explicit empty replacement.
    scope: String,
    staged: u64,
    current: Arc<AtomicU64>,
    feed: ChangesReader,
    tracker: wire::Tracker,
    audit: Option<JoinHandle<()>>,
}

impl Handle {
    pub(super) fn start(
        tape: &Path,
        ring: &Path,
        writer: u64,
        began_seq: u64,
    ) -> Result<Self, String> {
        let cells = CellsReader::open(&ring.with_extension("cells")).map_err(|e| e.to_string())?;
        let feed =
            ChangesReader::open(&ring.with_extension("changes")).map_err(|e| e.to_string())?;
        if cells.run() != writer || feed.run() != writer {
            return Err("ledger, feed and cell writers disagree".into());
        }
        let current = Arc::new(AtomicU64::new(0));
        let (tracker, audit) = wire::Tracker::start(feed.run(), began_seq, tape)?;
        Ok(Self {
            scope: String::new(),
            staged: 0,
            current,
            feed,
            tracker,
            audit: Some(audit),
        })
    }

    /// Fork an independent per-scope handle sharing the underlying `order-transport` audit
    /// thread while tracking this scope's own `staged`, `current`, and `PolicyBinding` scope key.
    pub(super) fn fork(&self, ring: &Path, scope: &str) -> Result<Self, String> {
        let feed =
            ChangesReader::open(&ring.with_extension("changes")).map_err(|e| e.to_string())?;
        if feed.run() != self.feed.run() {
            return Err("reaction fork and feed from different runs".into());
        }
        Ok(Self {
            scope: scope.to_owned(),
            staged: 0,
            current: Arc::new(AtomicU64::new(0)),
            feed,
            tracker: self.tracker.clone(),
            audit: None,
        })
    }

    pub(super) fn snapshot(&self, ring: &Path) -> Result<Snapshot, String> {
        let snapshot = Snapshot::open(ring, self.tracker.clone())?;
        if snapshot.run != self.feed.run() {
            return Err("snapshot and reaction feed from different runs".into());
        }
        Ok(snapshot)
    }

    /// Recording a successor reserves its place in the issuance chain.
    /// Its predecessor can still exercise while custody checks the templates.
    pub(super) fn recorded(
        &mut self,
        cut: u64,
        receipt: &intake::execution::IssuanceReceipt,
    ) -> Result<Publication, String> {
        let seq = receipt.seq;
        if seq < cut {
            return Err("receipt precedes the decision cut".into());
        }
        let policy = receipt.policy.ok_or("missing replacement policy")?;
        if seq <= self.staged {
            return Err("conditional issuance sequence did not advance".into());
        }
        self.staged = seq;
        Ok(Publication {
            cut,
            seq,
            policy,
            payload: receipt.digest,
        })
    }

    pub(super) fn activate(&self, publication: Publication) -> Result<(), String> {
        let seq = publication.seq;
        if self.staged != seq {
            return Err("superseded custody sequence".into());
        }
        self.current
            .try_update(Ordering::AcqRel, Ordering::Acquire, |previous| {
                (seq > previous).then_some(seq)
            })
            .map_err(|_| "conditional grant sequence did not advance")?;
        Ok(())
    }
}

pub(super) fn receipt_seq(cut: u64, receipt: &str) -> Result<u64, String> {
    let ("recorded", value) = receipt.split_once(':').ok_or("missing decision receipt")? else {
        return Err("unexpected decision receipt".into());
    };
    let seq = value.parse::<u64>().map_err(|_| "invalid decision sequence")?;
    if seq < cut {
        return Err("receipt precedes the decision cut".into());
    }
    Ok(seq)
}

/// The evidence prefix can be identical across successive custody grants.
#[derive(Clone, Copy)]
pub(super) struct Publication {
    policy: intake::execution::PolicyId,
    payload: [u8; 32],
    cut: u64,
    seq: u64,
}

impl Drop for Handle {
    fn drop(&mut self) {
        self.current.store(0, Ordering::Release);
        if let Some(worker) = self.audit.take() {
            self.tracker.stop();
            if worker.join().is_err() {
                eprintln!("order transport worker panicked");
            }
        }
    }
}
