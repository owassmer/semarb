//! Recorded conditional grants. The consumer never waits on the order socket, the
//! decision writer or a venue. Each authorized order owns one dispatch slot. Capture
//! rechecks the exact bytes and the observed market before committing any exposure.
use desk::hot_path::{
    market::{Bindings, Dependency, Live},
    Authorization, Region, Trigger,
};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    path::Path,
    sync::{
        atomic::{AtomicBool, AtomicU64, Ordering},
        mpsc::{channel, sync_channel, Receiver, Sender, SyncSender, TryRecvError},
        Arc,
    },
    thread::{self, JoinHandle},
};
use tape::{
    clock,
    shm::{cells::CellsReader, changes::ChangesReader},
    submission::{PendingReply, PreparedSubmission, Submitter, WriteFailure, Writing},
};
use view::{encoding::Encoded, Exercise, MarketRead, OrderRequest};

#[path = "reaction/wire.rs"]
mod wire;

#[path = "reaction/replay.rs"]
pub(super) mod replay;

#[path = "reaction/snapshot.rs"]
mod snapshot;
pub(super) use snapshot::{measurement, Clocks, Dirty, Snapshot};

#[cfg(target_os = "linux")]
#[path = "reaction/placement.rs"]
mod placement;

#[cfg(test)]
#[path = "reaction/tests.rs"]
mod tests;

#[derive(Default, serde::Serialize)]
struct Timing {
    newest_input_ns: u64,
    triggered_ns: u64,
    encoded_ns: u64,
    ipc_begin_ns: u64,
    ipc_written_ns: Option<u64>,
}

struct Dispatch {
    timing: Timing,
    exercise: Exercise,
    bytes: Vec<u8>,
}

impl Dispatch {
    fn prepare(request: OrderRequest, inputs: &[MarketRead]) -> Self {
        let mut exercise = Exercise {
            request,
            reads: inputs.to_vec(),
        };
        // Reserve even for a series whose first observation carried no valid time.
        for read in &mut exercise.reads {
            read.valid_ns = Some(0);
        }
        let mut bytes = Vec::new();
        exercise.encode(&mut bytes);
        Self {
            exercise,
            bytes,
            timing: Timing::default(),
        }
    }

    fn write(&mut self, deadline: u64, inputs: &[MarketRead]) {
        self.timing.triggered_ns = clock::now().monotonic_ns;
        self.exercise.request.deadline_monotonic_ns = deadline;
        for (read, latest) in self.exercise.reads.iter_mut().zip(inputs) {
            self.timing.newest_input_ns =
                self.timing.newest_input_ns.max(latest.stamp.monotonic_ns);
            read.cut = latest.cut;
            read.cell_sequence = latest.cell_sequence;
            read.stamp = latest.stamp;
            read.valid_ns = latest.valid_ns;
        }
        self.bytes.clear();
        self.exercise.encode(&mut self.bytes);
        self.timing.encoded_ns = clock::now().monotonic_ns;
    }
}

/// One grant belongs to one WAL record. The reader may track a pending
/// policy alongside the active one, but only this record's ACK can arm it.
struct Grant {
    cut: u64,
    boundary: AtomicU64,
    cancelled: AtomicBool,
}

pub(super) struct Plan {
    grant: Arc<Grant>,
    grants: Vec<Value>,
}

impl Drop for Plan {
    fn drop(&mut self) {
        if self.grant.boundary.load(Ordering::Acquire) == u64::MAX {
            self.grant.cancelled.store(true, Ordering::Release);
        }
    }
}

impl Plan {
    /// The portfolio producer must jointly fund all subsets of this publication.
    /// Replacements with overlapping resources require a new custody cut.
    pub(super) fn prepare(
        snapshot: &mut Snapshot,
        requests: Vec<OrderRequest>,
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
        // Each native alternative is one act. Its legs share a predicate
        // and expiry, while custody still receives a witness per order.
        let remaining = requests.len();
        let mut columns = BTreeMap::new();
        let mut regions = Vec::with_capacity(remaining);
        let mut grants = Vec::with_capacity(remaining);
        let mut dispatches = Vec::with_capacity(remaining);
        let mut last_expiry = 0;
        for request in requests {
            let reference = request.decision.as_ref().ok_or("missing order decision")?;
            if reference.menu != decision.menu
                || reference.cut != decision.cut
                || reference.chain != decision.chain
            {
                return Err("conditional orders span different decisions".into());
            }
            let expiry = request.deadline_monotonic_ns;
            let conditions = bindings.bind(&request)?;
            let (grant, reads) = bindings.authorization(&request.client_order_id)?;
            grants.push(grant);
            let authorization = Authorization::new(&request, expiry)?;
            let index = *columns.entry(reference.alternative).or_insert_with(|| {
                let index = regions.len();
                regions.push(Region {
                    orders: Vec::new(),
                    conditions: Vec::new(),
                    certificate: decision.menu,
                    valid_from_ns: 0,
                });
                dispatches.push(Vec::new());
                index
            });
            dispatches[index].push(Some(Dispatch::prepare(request.clone(), reads)));
            regions[index].conditions.extend(conditions);
            regions[index].orders.push((request, authorization));
            last_expiry = last_expiry.max(expiry);
        }
        let feed = ChangesReader::open(&snapshot.feed).map_err(|e| e.to_string())?;
        if feed.run() != snapshot.run || source.run() != snapshot.run {
            return Err("market feed and cells from different writers".into());
        }
        let cells = source.cells();
        let mut live = bindings.compile(regions)?.attach(cells, feed.position())?;
        live.prime(cells)?;
        let grant = Arc::new(Grant {
            cut: decision.cut,
            boundary: AtomicU64::new(u64::MAX),
            cancelled: AtomicBool::new(false),
        });
        let (tx, rx) = sync_channel(remaining);
        // Each crossing takes the next socket, regardless of region order.
        // A single tick can activate every funded entry before any reply.
        let (connections, ready) = (0..remaining).map(|_| sync_channel(1)).unzip();
        let work = Work {
            grant: grant.clone(),
            last_expiry,
            feed,
            live,
            enabled: false,
            offers: Offers {
                dispatches,
                ready,
                tx,
                failed: false,
            },
        };
        let batch = Batch { packets: rx };
        snapshot
            .prepare
            .send(Some((work, batch, connections)))
            .map_err(|_| "reaction reader stopped")?;
        Ok(Self { grant, grants })
    }

    pub(super) fn authorizations(&self) -> &[Value] {
        &self.grants
    }
}

/// All storage, including the IPC handoff, belongs to this publication.
/// Trigger.region indexes all legs of the same priced alternative.
struct Offers {
    dispatches: Vec<Vec<Option<Dispatch>>>,
    ready: Vec<Receiver<PreparedSubmission>>,
    tx: SyncSender<(Dispatch, Attempt)>,
    failed: bool,
}

struct Attempt {
    // Reclaim the preallocated mailbox off the reader thread, even when
    // the first write consumed its socket.
    connection: Receiver<PreparedSubmission>,
    started: Option<Result<Writing, WriteFailure>>,
}

fn authorized(request: &OrderRequest, current: &AtomicU64) -> bool {
    request
        .decision
        .as_ref()
        .is_some_and(|d| d.cut == current.load(Ordering::Acquire))
        && clock::now().monotonic_ns < request.deadline_monotonic_ns
}

impl Offers {
    fn send(&mut self, trigger: Trigger<'_>, mut reads: &[MarketRead], current: &AtomicU64) {
        let group = &mut self.dispatches[trigger.region];
        for slot in group {
            let (Some(mut packet), Some(ready)) = (slot.take(), self.ready.pop()) else {
                self.failed = true;
                return;
            };
            // Bindings::compile lays out the witnesses in region order,
            // concatenating the exact dependencies of each order.
            let (own, rest) = reads.split_at(packet.exercise.reads.len());
            reads = rest;
            packet.write(trigger.deadline_monotonic_ns, own);
            let attempt = packet.start(ready, current);
            self.failed |= self.tx.try_send((packet, attempt)).is_err();
        }
        debug_assert!(reads.is_empty());
    }
}

impl Dispatch {
    fn start(&mut self, ready: Receiver<PreparedSubmission>, current: &AtomicU64) -> Attempt {
        let started = match ready.try_recv() {
            Ok(socket) if !socket.expired() => {
                self.timing.ipc_begin_ns = clock::now().monotonic_ns;
                let result = socket
                    .start(std::mem::take(&mut self.bytes), || {
                        authorized(&self.exercise.request, current)
                    })
                    .inspect(|frame| {
                        if frame.complete() {
                            self.timing.ipc_written_ns = Some(clock::now().monotonic_ns);
                        }
                    });
                Some(result)
            }
            _ => None,
        };
        Attempt {
            connection: ready,
            started,
        }
    }
}

struct Work {
    grant: Arc<Grant>,
    last_expiry: u64,
    feed: ChangesReader,
    live: Live,
    enabled: bool,
    offers: Offers,
}

impl Work {
    /// At most one receipt per pass. A burst cannot keep a new authorization
    /// or a revocation from taking effect on the other policy.
    fn step(&mut self, generation: &AtomicU64) -> Result<bool, String> {
        let current = generation.load(Ordering::Acquire);
        if self.grant.cancelled.load(Ordering::Acquire)
            || self.grant.cut < current
            || clock::now().monotonic_ns >= self.last_expiry
        {
            return Ok(false);
        }
        let offers = &mut self.offers;
        let mut emit =
            |trigger: Trigger<'_>, reads: &[MarketRead]| offers.send(trigger, reads, generation);
        if !self.enabled
            && current == self.grant.cut
            && self.feed.position() >= self.grant.boundary.load(Ordering::Acquire)
        {
            self.live.authorize(&mut emit)?;
            self.enabled = true;
        }
        self.live
            .poll(&mut self.feed, emit)
            .map_err(|e| format!("market publication: {e:?}"))?;
        if offers.failed {
            return Err("reaction dispatch lost its receiver or unique slot".into());
        }
        Ok(!offers.ready.is_empty())
    }
}

type Connections = Vec<SyncSender<PreparedSubmission>>;
type Registration = Option<(Work, Batch, Connections)>;

fn consume(
    plans: Receiver<Registration>,
    current: Arc<AtomicU64>,
    dispatch: Sender<Batch>,
    warm: Sender<Connections>,
) {
    // The caller serializes WAL commits. Its active and pending policies
    // share this thread, each on its own cursor of the same mapped feed.
    let mut policies: Vec<Work> = Vec::with_capacity(2);
    loop {
        let next = if policies.is_empty() {
            match plans.recv() {
                Ok(plan) => Ok(plan),
                Err(_) => return,
            }
        } else {
            plans.try_recv()
        };
        match next {
            Ok(Some((work, batch, connections))) => {
                policies.push(work);
                if warm.send(connections).is_err() || dispatch.send(batch).is_err() {
                    eprintln!("decide reaction submitter stopped");
                    return;
                }
            }
            Ok(None) | Err(TryRecvError::Disconnected) => return,
            Err(TryRecvError::Empty) => std::hint::spin_loop(),
        }
        policies.retain_mut(|work| match work.step(&current) {
            Ok(keep) => keep,
            Err(reason) => {
                eprintln!("decide reaction at {}: {reason}", work.grant.cut);
                false
            }
        });
    }
}

/// The socket worker sleeps between crossings. It can finish a partial
/// frame but never starts a second frame for an order the reader attempted.
struct Batch {
    packets: Receiver<(Dispatch, Attempt)>,
}

impl Batch {
    fn submit(
        self,
        orders: &Submitter,
        current: &AtomicU64,
        replies: &Sender<(String, Timing, PendingReply)>,
        tracker: &wire::Tracker,
    ) -> Result<(), &'static str> {
        for (packet, attempt) in self.packets {
            let request = packet.exercise.request;
            let mut timing = packet.timing;
            let valid = || authorized(&request, current);
            let start = match attempt.started {
                Some(result) => result,
                None => {
                    timing.ipc_begin_ns = clock::now().monotonic_ns;
                    // Setup may have raced this tick. Only the worker can
                    // wait for the slot, so no second connection overtakes it.
                    let socket = match attempt.connection.recv() {
                        Ok(socket) if !socket.expired() => Ok(socket),
                        _ => orders.prepare(),
                    };
                    socket
                        .map_err(WriteFailure::Unsent)
                        .and_then(|socket| socket.start(packet.bytes, valid))
                }
            };
            let sent = start.and_then(|frame| frame.finish(valid));
            tracker.trigger(&request, &timing);
            let id = request.client_order_id;
            match sent {
                Ok(reply) => {
                    timing
                        .ipc_written_ns
                        .get_or_insert_with(|| clock::now().monotonic_ns);
                    if let Err(e) = replies.send((id, timing, reply)) {
                        let (id, timing, _) = e.0;
                        report(&id, &timing, Err("conditional reply reader stopped".into()));
                        return Err("conditional reply reader stopped");
                    }
                }
                Err(reason) => report(&id, &timing, Err(format!("{reason:?}"))),
            }
        }
        Ok(())
    }
}

/// Advancing the cut disarms the former policy, including bytes awaiting IPC.
/// The submitter connects off the reader core. A separate thread collects replies.
pub(super) struct Handle {
    current: Arc<AtomicU64>,
    feed: ChangesReader,
    prepare: Sender<Registration>,
    threads: Vec<JoinHandle<()>>,
    tracker: wire::Tracker,
    audit: Option<JoinHandle<()>>,
}

impl Handle {
    pub(super) fn start(tape: &Path, ring: &Path) -> Result<Self, String> {
        let cells = CellsReader::open(&ring.with_extension("cells")).map_err(|e| e.to_string())?;
        let feed =
            ChangesReader::open(&ring.with_extension("changes")).map_err(|e| e.to_string())?;
        if cells.run() != feed.run() {
            return Err("feed and cell writer disagree".into());
        }
        // The strategy, submitter and all their children inherit the reduced
        // mask. The reader acknowledges its own mask before the first plan.
        #[cfg(target_os = "linux")]
        let reader = placement::reserve_reader()?;
        // Waiting for a crossing on the active policy must never delay
        // connection setup for a replacement pending WAL acknowledgement.
        let (warm, pending_connections) = channel::<Connections>();
        let connector = Submitter::new(tape);
        let warmer = thread::Builder::new()
            .name("reaction-connect".into())
            .spawn(move || {
                for connections in pending_connections {
                    for ready in connections.into_iter().rev() {
                        match connector.prepare() {
                            Ok(socket) => {
                                // The reader may already have handed off a cold write.
                                drop(ready.try_send(socket));
                            }
                            Err(reason) => eprintln!("decide reaction IPC preparation: {reason}"),
                        }
                    }
                }
            })
            .map_err(|e| e.to_string())?;
        let orders = Submitter::new(tape);
        let current = Arc::new(AtomicU64::new(0));
        let (prepare, plans) = channel();
        let (dispatch, batches) = channel::<Batch>();
        let (replies, pending) = channel::<(String, Timing, PendingReply)>();
        let (tracker, audit) = wire::Tracker::start(feed.run(), tape)?;
        let transport = tracker.clone();
        let feedback = thread::Builder::new()
            .name("reaction-reply".into())
            .spawn(move || {
                for (id, timing, reply) in pending {
                    report(&id, &timing, reply.finish().map_err(|e| e.to_string()));
                    transport.read();
                }
            })
            .map_err(|e| e.to_string())?;
        let generation = current.clone();
        let attempts = tracker.clone();
        let submitter = thread::Builder::new()
            .name("reaction-submit".into())
            .spawn(move || {
                for batch in batches {
                    if let Err(reason) = batch.submit(&orders, &generation, &replies, &attempts) {
                        eprintln!("decide reaction: {reason}");
                        return;
                    }
                }
            })
            .map_err(|e| e.to_string())?;
        let generation = current.clone();
        let (started, ready) = sync_channel::<Result<(), String>>(1);
        let consumer = thread::Builder::new()
            .name("reaction".into())
            .spawn(move || {
                #[cfg(target_os = "linux")]
                if let Err(error) = placement::pin(&reader) {
                    let _ = started.send(Err(error));
                    return;
                }
                if started.send(Ok(())).is_ok() {
                    consume(plans, generation, dispatch, warm);
                }
            })
            .map_err(|e| e.to_string())?;
        ready.recv().map_err(|_| "reaction startup failed")??;
        Ok(Self {
            current,
            feed,
            prepare,
            threads: vec![consumer, warmer, submitter, feedback],
            tracker,
            audit: Some(audit),
        })
    }

    pub(super) fn snapshot(&self, ring: &Path) -> Result<Snapshot, String> {
        let snapshot = Snapshot::open(ring, self.prepare.clone(), self.tracker.clone())?;
        if snapshot.run != self.feed.run() {
            return Err("snapshot and reaction feed from different runs".into());
        }
        Ok(snapshot)
    }

    /// Called after capture has acknowledged the decision WAL, including a hold.
    pub(super) fn publish(&mut self, cut: u64, plan: Option<Plan>) -> Result<(), String> {
        if cut <= self.current.load(Ordering::Acquire) {
            return Err("conditional grant cut did not advance".into());
        }
        let boundary = self.feed.reserved();
        self.current.store(cut, Ordering::Release);
        if let Some(plan) = plan {
            if plan.grant.cut != cut {
                return Err("conditional grant refers to a different decision".into());
            }
            plan.grant.boundary.store(boundary, Ordering::Release);
        }
        Ok(())
    }
}

impl Drop for Handle {
    fn drop(&mut self) {
        self.current.store(0, Ordering::Release);
        let _ = self.prepare.send(None);
        for worker in self.threads.drain(..) {
            if worker.join().is_err() {
                eprintln!("decide reaction thread panicked");
            }
        }
        self.tracker.stop();
        if self
            .audit
            .take()
            .is_some_and(|worker| worker.join().is_err())
        {
            eprintln!("order transport worker panicked");
        }
    }
}

fn report(id: &str, timing: &Timing, reply: Result<String, String>) {
    eprintln!(
        "{}",
        json!({"conditional_order":id,"reply":reply, "monotonic":timing})
    );
}
