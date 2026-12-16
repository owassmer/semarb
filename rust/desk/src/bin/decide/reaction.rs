//! Recorded conditional grants. The consumer never waits on the order socket, the
//! decision writer or a venue. Each authorized order owns one dispatch slot. Capture
//! rechecks the exact bytes and the observed market before committing any exposure.
use desk::hot_path::{
    market::{Bindings, Dependency, Live},
    Authorization, Region, Trigger,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, VecDeque},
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
    submission::{PendingReply, PreparedSubmission, WriteFailure, Writing},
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

#[cfg(target_os = "linux")]
#[path = "reaction/placement.rs"]
mod placement;

#[cfg(test)]
#[path = "reaction/tests.rs"]
mod tests;

#[derive(Default, serde::Serialize)]
struct Timing {
    newest_input_ns: u64,
    crossing_ns: u64,
    crossing_wall_ns: u64,
    triggered_ns: u64,
    encoded_ns: u64,
    ipc_begin_ns: u64,
    ipc_written_ns: Option<u64>,
}

struct Dispatch {
    seq: u64,
    timing: Timing,
    request: OrderRequest,
    slot: usize,
    read_count: usize,
    bytes: Vec<u8>,
}

impl Dispatch {
    fn write(&mut self, seq: u64, deadline: u64, inputs: &[MarketRead]) {
        self.seq = seq;
        self.timing.triggered_ns = clock::now().monotonic_ns;
        self.request.deadline_monotonic_ns = deadline;
        self.timing.newest_input_ns = GrantTrigger::bind(&mut self.bytes, seq, deadline, inputs);
        self.timing.encoded_ns = clock::now().monotonic_ns;
    }
}

struct Activation {
    seq: u64,
    boundary: u64,
    sockets: Vec<Option<PreparedSubmission>>,
    remaining: usize,
    withdrawn: Vec<usize>,
}

pub(super) struct Plan {
    cut: u64,
    grants: Vec<Value>,
    templates: Vec<Vec<u8>>,
    columns: Vec<u64>,
    activate: SyncSender<Activation>,
    retired: Arc<AtomicBool>,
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
        // Each native alternative is one act. Its legs share a predicate
        // and expiry, while custody still receives a witness per order.
        let mut templates = Vec::with_capacity(requests.len());
        let mut alternatives = Vec::new();
        let remaining = requests
            .iter()
            .filter(|r| !matches!(r.act, view::Act::Cancel { .. }))
            .count();
        let mut columns = BTreeMap::new();
        let mut regions = Vec::with_capacity(remaining);
        let mut grants = Vec::with_capacity(remaining);
        let mut dispatches = Vec::with_capacity(remaining);
        let mut last_expiry = 0;
        for (slot, request) in requests.iter().enumerate() {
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
            let expiry = request.deadline_monotonic_ns;
            let conditions = bindings.bind(request)?;
            let (grant, reads) = bindings.authorization(&request.client_order_id)?;
            grants.push(grant);
            let authorization = Authorization::new(request, expiry)?;
            let index = *columns.entry(reference.alternative).or_insert_with(|| {
                let index = regions.len();
                regions.push(Region {
                    orders: Vec::new(),
                    conditions: Vec::new(),
                    certificate: decision.menu,
                    valid_from_ns: 0,
                });
                alternatives.push(reference.alternative);
                dispatches.push(Vec::new());
                index
            });
            templates.push(template(request, reads));
            let mut bytes = Vec::new();
            GrantTrigger::prepare(&mut bytes, slot, reads.len());
            dispatches[index].push(Some(Dispatch {
                seq: 0,
                request: request.clone(),
                slot,
                read_count: reads.len(),
                timing: Timing::default(),
                bytes,
            }));
            regions[index].conditions.extend(conditions);
            regions[index].orders.push((request.clone(), authorization));
            last_expiry = last_expiry.max(expiry);
        }
        let feed = ChangesReader::open(&snapshot.feed).map_err(|e| e.to_string())?;
        if feed.run() != snapshot.run || source.run() != snapshot.run {
            return Err("market feed and cells from different writers".into());
        }
        let cells = source.cells();
        let mut live = bindings.compile(regions)?.attach(cells, feed.position())?;
        live.prime(cells)?;
        let (activate, activation) = sync_channel(1);
        let (tx, rx) = sync_channel(remaining);
        let (retire, retired) = sync_channel(1);
        let inactive = Arc::new(AtomicBool::new(false));
        let work = Box::new(Work {
            retired: inactive.clone(),
            cut: decision.cut,
            activation,
            armed: None,
            last_expiry,
            feed,
            live,
            enabled: false,
            offers: Offers {
                dispatches,
                failed: false,
            },
        });
        let policy = Policy { work, tx, retire };
        let batch = Batch {
            packets: rx,
            retired,
        };
        snapshot
            .prepare
            .send(Some((policy, batch)))
            .map_err(|_| "reaction reader stopped")?;
        Ok(Self {
            cut: decision.cut,
            grants,
            templates,
            columns: alternatives,
            retired: inactive,
            activate,
        })
    }

    pub(super) fn authorizations(&self) -> &[Value] {
        &self.grants
    }
}

/// All storage, including the IPC handoff, belongs to this publication.
/// Trigger.region indexes all legs of the same priced alternative.
struct Offers {
    dispatches: Vec<Vec<Option<Dispatch>>>,
    failed: bool,
}

fn authorized(request: &OrderRequest, seq: u64, current: &AtomicU64) -> bool {
    seq != 0 && seq == current.load(Ordering::Acquire)
        && clock::now().monotonic_ns < request.deadline_monotonic_ns
}

impl Offers {
    fn send(
        &mut self,
        trigger: Trigger<'_>,
        mut reads: &[MarketRead],
        current: &AtomicU64,
        activation: &mut Activation,
        tx: &SyncSender<Attempt>,
    ) {
        let group = &mut self.dispatches[trigger.region];
        for slot in group {
            let Some(mut packet) = slot.take() else {
                self.failed = true;
                return;
            };
            let Some(socket) = activation.sockets[packet.slot].take() else {
                self.failed = true;
                return;
            };
            activation.remaining -= 1;
            let (own, rest) = reads.split_at(packet.read_count);
            reads = rest;
            packet.timing.crossing_ns = trigger.crossing_ns;
            packet.timing.crossing_wall_ns = trigger.crossing_wall_ns;
            packet.write(activation.seq, trigger.deadline_monotonic_ns, own);
            packet.timing.ipc_begin_ns = clock::now().monotonic_ns;
            let started = socket.start(std::mem::take(&mut packet.bytes), || {
                authorized(&packet.request, packet.seq, current)
            });
            if matches!(&started, Ok(frame) if frame.complete()) {
                packet.timing.ipc_written_ns = Some(clock::now().monotonic_ns);
            }
            self.failed |= tx.try_send((packet, started)).is_err();
        }
        debug_assert!(reads.is_empty());
    }
}

struct Work {
    retired: Arc<AtomicBool>,
    cut: u64,
    activation: Receiver<Activation>,
    armed: Option<Activation>,
    last_expiry: u64,
    feed: ChangesReader,
    live: Live,
    enabled: bool,
    offers: Offers,
}

impl Work {
    fn step(&mut self, generation: &AtomicU64, tx: &SyncSender<Attempt>) -> Result<bool, String> {
        if clock::now().monotonic_ns >= self.last_expiry {
            return Ok(false);
        }
        if self.armed.is_none() {
            match self.activation.try_recv() {
                Ok(activation) => self.armed = Some(activation),
                Err(TryRecvError::Disconnected) => return Ok(false),
                Err(TryRecvError::Empty) => {}
            }
        }
        // Receive activation before reading its fence. The submitter may
        // publish and send between any two instructions on this reader.
        if self.armed.as_ref().is_some_and(|grant| grant.seq != generation.load(Ordering::Acquire)) {
            return Ok(false);
        }
        let offers = &mut self.offers;
        let activate = !self.enabled
            && self
                .armed
                .as_ref()
                .is_some_and(|grant| self.feed.position() >= grant.boundary);
        if activate {
            let grant = self.armed.as_ref().ok_or("missing custody readiness")?;
            for &region in &grant.withdrawn {
                self.live.withdraw_region(region)?;
            }
        }
        let mut emit = |trigger: Trigger<'_>, reads: &[MarketRead]| {
            if let Some(grant) = &mut self.armed {
                offers.send(trigger, reads, generation, grant, tx);
            } else {
                offers.failed = true;
            }
        };
        if activate {
            self.live.authorize(&mut emit)?;
            self.enabled = true;
        }
        self.live
            .poll(&mut self.feed, emit)
            .map_err(|e| format!("market publication: {e:?}"))?;
        if offers.failed {
            return Err("reaction dispatch lost its receiver or unique slot".into());
        }
        Ok(self.armed.as_ref().is_none_or(|grant| grant.remaining != 0))
    }
}

type Attempt = (Dispatch, Result<Writing, WriteFailure>);

// The reader transfers the entire mapping, unused sockets and order storage
// to the submitter in one preallocated slot. Dropping tx ends the packet loop.
struct Policy {
    work: Box<Work>,
    tx: SyncSender<Attempt>,
    retire: SyncSender<Box<Work>>,
}

type Registration = Option<(Policy, Batch)>;

fn consume(plans: Receiver<Registration>, current: Arc<AtomicU64>, dispatch: Sender<Batch>) {
    // The caller serializes WAL commits. Its active and pending policies
    // share this thread, each on its own cursor of the same mapped feed.
    let mut policies: Vec<Policy> = Vec::with_capacity(2);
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
            Ok(Some((work, batch))) => {
                policies.push(work);
                if dispatch.send(batch).is_err() {
                    eprintln!("decide reaction submitter stopped");
                    return;
                }
            }
            Ok(None) | Err(TryRecvError::Disconnected) => return,
            Err(TryRecvError::Empty) => std::hint::spin_loop(),
        }
        let mut index = 0;
        while index < policies.len() {
            let policy = &mut policies[index];
            match policy.work.step(&current, &policy.tx) {
                Ok(true) => {
                    index += 1;
                    continue;
                }
                Ok(false) => {}
                Err(reason) => eprintln!("decide reaction at {}: {reason}", policy.work.cut),
            }
            let Policy { work, tx, retire } = policies.remove(index);
            // The batch may retain this box behind the serving grant.
            // Signal withdrawal before moving it off the reader thread.
            work.retired.store(true, Ordering::Release);
            if retire.try_send(work).is_err() {
                eprintln!("decide reaction retirement receiver stopped");
                return;
            }
            drop(tx);
        }
    }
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

/// Admit one new attempt each turn while rotating partial frames. Only sleep
/// when no socket has outstanding bytes.
fn next_write(
    packets: &Receiver<Attempt>,
    partial: &mut VecDeque<Attempt>,
    current: &AtomicU64,
) -> Option<Attempt> {
    loop {
        let (packet, mut write) = if partial.is_empty() {
            let Ok(packet) = packets.recv() else {
                return None;
            };
            packet
        } else {
            if let Ok(packet) = packets.try_recv() {
                partial.push_back(packet);
            }
            partial.pop_front()?
        };
        if advance_write(&mut write, &packet.request, packet.seq, current) {
            return Some((packet, write));
        }
        partial.push_back((packet, write));
    }
}

/// The socket worker sleeps between crossings. It can finish a partial
/// frame but never starts a second frame for an order the reader attempted.
struct Batch {
    packets: Receiver<Attempt>,
    retired: Receiver<Box<Work>>,
}

impl Batch {
    fn submit(
        self,
        current: &AtomicU64,
        replies: &Sender<(String, Timing, PendingReply)>,
        tracker: &wire::Tracker,
    ) -> Result<(), &'static str> {
        let mut partial = VecDeque::new();
        while let Some((packet, start)) = next_write(&self.packets, &mut partial, current) {
            let request = packet.request;
            let mut timing = packet.timing;
            let valid = || authorized(&request, packet.seq, current);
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
        drop(self.retired.recv());
        Ok(())
    }
}

/// Superseding a custody sequence disarms the former policy, including bytes awaiting IPC.
/// The submitter connects off the reader core. A separate thread collects replies.
pub(super) struct Handle {
    // The serial WAL writer advances the staged sequence. The reader
    // follows only durable activation or an explicit empty replacement.
    staged: u64,
    current: Arc<AtomicU64>,
    feed: ChangesReader,
    prepare: Sender<Registration>,
    threads: Vec<JoinHandle<()>>,
    tracker: wire::Tracker,
    audit: Option<JoinHandle<()>>,
}

impl Handle {
    pub(super) fn start(tape: &Path, ring: &Path, writer: u64) -> Result<Self, String> {
        let cells = CellsReader::open(&ring.with_extension("cells")).map_err(|e| e.to_string())?;
        let feed =
            ChangesReader::open(&ring.with_extension("changes")).map_err(|e| e.to_string())?;
        if cells.run() != writer || feed.run() != writer {
            return Err("ledger, feed and cell writers disagree".into());
        }
        // The strategy, submitter and all their children inherit the reduced
        // mask. The reader acknowledges its own mask before the first plan.
        #[cfg(target_os = "linux")]
        let reader = placement::reserve_reader()?;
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
                    if let Err(reason) = batch.submit(&generation, &replies, &attempts) {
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
                    consume(plans, generation, dispatch);
                }
            })
            .map_err(|e| e.to_string())?;
        ready.recv().map_err(|_| "reaction startup failed")??;
        Ok(Self {
            staged: 0,
            current,
            feed,
            prepare,
            threads: vec![consumer, submitter, feedback],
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

    /// Recording a successor reserves its place in the issuance chain.
    /// Its predecessor can still exercise while custody checks the templates.
    pub(super) fn recorded(&mut self, cut: u64, receipt: &intake::execution::IssuanceReceipt) -> Result<Publication, String> {
        let seq = receipt.seq;
        if seq < cut {
            return Err("receipt precedes the decision cut".into());
        }
        let policy = receipt.policy.ok_or("missing replacement policy")?;
        if seq <= self.staged {
            return Err("conditional issuance sequence did not advance".into());
        }
        self.staged = seq;
        Ok(Publication { cut, seq, policy, payload: receipt.digest })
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
