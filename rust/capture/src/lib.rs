//! The custodian (`capture`): stateless, bounded-memory live market & custody recorder plus the
//! isolated money-moving order boundary.
//!
//! Architecture:
//! - Writes raw exchange and primary-source frames directly to [`tape::store::TapeWriter`] on
//!   dedicated per-feed threads (no `desk record` IPC round-trip).
//! - Allocates a fresh monotonic `stream_id` on every WebSocket/TWS connect and reconnect so book
//!   sequence continuity never collides across sockets or reconnects.
//! - Uses [`wire::poll::WakeablePoll`] so REST market discovery wakes WebSocket workers in
//!   microseconds (eliminating startup stalls and supporting market rollovers).
//! - Shares one [`StopSignal`] holding an `AtomicBool`, every live socket's
//!   [`wire::tls::ShutdownHandle`], and every worker's [`wire::poll::WakeHandle`]. When
//!   `--stop-file` appears, volume free space falls below `--floor`, or a tape write fails, every
//!   active socket and poll wait aborts immediately.
//! - Without `--word`, zero order submission socket is opened and zero mutating venue requests can
//!   be sent. With `--word PATH`, every order must pass exact buying-power from its pool's
//!   venue-reported cash, the endpoint allowlist, a unique `client_order_id`, the pre-write
//!   monotonic deadline, and `F_FULLFSYNC` `Record::OrderIntent` write-ahead logging before
//!   touching the wire.
//! - Local disk is a cache of the tape. A closed market segment is removed once the recorder's
//!   receipt names the exact bytes this writer sealed and no local reader still needs the file.

mod accounts;
pub mod applier;
pub mod decisions;
pub mod feeds;
pub mod governing;
pub mod governor;
pub mod latency;
pub use intake::liquidity;
pub mod orders;
pub mod pinning;
pub mod pins;
pub mod pools;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use rustix::fs::statvfs;
use rustix::process::{getrlimit, setrlimit, Resource, Rlimit};
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter, DEFAULT_ROLLING_SEGMENT_BYTES, DEFAULT_SEGMENT_BYTES};
use view::{FeedManifestSpec, VenueTermRule, WsAuthMode};
use wire::credentials::Credentials;
use wire::poll::{WakeHandle, WakeablePoll};
use wire::sign::sha256;
use wire::tls::{ShutdownHandle, TrustStore};

/// Shared cancellation signal and registry of active socket shutdown and poll wake handles.
#[derive(Clone)]
pub struct StopSignal {
    inner: Arc<StopInner>,
}

struct StopInner {
    stopped: AtomicBool,
    reason: Mutex<Option<String>>,
    stopped_event: std::sync::Condvar,
    listeners: Mutex<Vec<Box<dyn FnOnce() + Send>>>,
    next_id: AtomicU64,
    handles: Mutex<BTreeMap<u64, ShutdownHandle>>,
    wakes: Mutex<BTreeMap<u64, WakeHandle>>,
}

/// RAII registration guard that unregisters a socket handle when its connection closes.
pub struct HandleGuard {
    signal: StopSignal,
    id: u64,
}

impl Drop for HandleGuard {
    fn drop(&mut self) {
        let mut guard = self.signal.inner.handles.lock().expect("handles lock");
        guard.remove(&self.id);
    }
}

/// RAII registration guard that unregisters a poll wake handle when a worker exits.
pub struct WakeGuard {
    signal: StopSignal,
    id: u64,
}

impl Drop for WakeGuard {
    fn drop(&mut self) {
        let mut guard = self.signal.inner.wakes.lock().expect("wakes lock");
        guard.remove(&self.id);
    }
}

impl StopSignal {
    pub fn new() -> Self {
        Self {
            inner: Arc::new(StopInner {
                stopped: AtomicBool::new(false),
                reason: Mutex::new(None),
                stopped_event: std::sync::Condvar::new(),
                listeners: Mutex::default(),
                next_id: AtomicU64::new(1),
                handles: Mutex::new(BTreeMap::new()),
                wakes: Mutex::new(BTreeMap::new()),
            }),
        }
    }

    pub fn flag(&self) -> &AtomicBool {
        &self.inner.stopped
    }

    pub fn is_stopped(&self) -> bool {
        self.inner.stopped.load(Ordering::Acquire)
    }

    pub fn reason(&self) -> Option<String> {
        self.inner.reason.lock().expect("reason lock").clone()
    }

    /// Register an active socket so `trigger()` aborts any blocked read/handshake immediately.
    pub fn register(&self, handle: ShutdownHandle) -> HandleGuard {
        let id = self.inner.next_id.fetch_add(1, Ordering::Relaxed);
        if self.is_stopped() {
            let _ = handle.shut();
        } else {
            let mut guard = self.inner.handles.lock().expect("handles lock");
            guard.insert(id, handle);
            if self.is_stopped() {
                if let Some(h) = guard.remove(&id) {
                    let _ = h.shut();
                }
            }
        }
        HandleGuard {
            signal: self.clone(),
            id,
        }
    }

    /// Register a [`WakeHandle`] so `trigger()` wakes any blocked [`WakeablePoll`] immediately.
    pub fn register_wake(&self, wake: WakeHandle) -> WakeGuard {
        let id = self.inner.next_id.fetch_add(1, Ordering::Relaxed);
        if self.is_stopped() {
            let _ = wake.wake();
        } else {
            let mut guard = self.inner.wakes.lock().expect("wakes lock");
            guard.insert(id, wake);
            if self.is_stopped() {
                if let Some(w) = guard.remove(&id) {
                    let _ = w.wake();
                }
            }
        }
        WakeGuard {
            signal: self.clone(),
            id,
        }
    }

    /// Register one wakeup per long-lived queue, never one per poll. A caller
    /// racing a stop either joins the drain below or wakes itself.
    fn on_stop(&self, wake: impl FnOnce() + Send + 'static) {
        let mut listeners = self.inner.listeners.lock().expect("stop listeners");
        if self.is_stopped() {
            drop(listeners);
            wake();
        } else {
            listeners.push(Box::new(wake));
        }
    }

    /// Signal stop and immediately call `shut()` on every live socket and `wake()` on every poll.
    pub fn trigger(&self, reason: &str) {
        {
            let mut r = self.inner.reason.lock().expect("reason lock");
            if r.is_some() {
                return;
            }
            *r = Some(reason.to_owned());
            self.inner.stopped.store(true, Ordering::Release);
        }
        self.inner.stopped_event.notify_all();
        let handles: Vec<ShutdownHandle> = {
            let mut guard = self.inner.handles.lock().expect("handles lock");
            std::mem::take(&mut *guard).into_values().collect()
        };
        for h in handles {
            let _ = h.shut();
        }
        let wakes: Vec<WakeHandle> = {
            let mut guard = self.inner.wakes.lock().expect("wakes lock");
            std::mem::take(&mut *guard).into_values().collect()
        };
        for w in wakes {
            let _ = w.wake();
        }
        let listeners = std::mem::take(&mut *self.inner.listeners.lock().expect("stop listeners"));
        for wake in listeners {
            wake();
        }
    }

    /// Wait for this external deadline or the first stop, whichever occurs first.
    pub fn sleep_interruptible(&self, duration: Duration) {
        let reason = self.inner.reason.lock().expect("reason lock");
        let _wait = self.inner.stopped_event
            .wait_timeout_while(reason, duration, |reason| reason.is_none())
            .expect("stop wait");
    }
}

impl Default for StopSignal {
    fn default() -> Self {
        Self::new()
    }
}

/// IBKR TWS API session parameters.
#[derive(Debug, Clone)]
pub struct TwsConfig {
    pub excluded_publishers: std::collections::BTreeSet<String>,
    pub demand: Option<std::path::PathBuf>,
    pub addr: String,
    pub versions: String,
    pub minimum: u32,
    pub client_id: u32,
}

/// Complete runtime configuration for one custodian capture run.
pub struct CaptureConfig {
    pub directory: PathBuf,
    pub public_origins: Vec<String>,
    pub credentials: Arc<Credentials>,
    pub host_overrides: BTreeMap<String, String>,
    pub server_overrides: BTreeMap<String, Vec<String>>,
    pub tws: Option<TwsConfig>,
    pub stop_file: Option<PathBuf>,
    pub disk_floor_bytes: u64,
    pub blob_dir: Option<PathBuf>,
    /// The source declarations this run loads, declares and records at the head of its tape.
    /// `None` is the directory found from the environment, the working directory or the binary
    /// ([`codec::terms::locate_sources_dir`]).
    pub sources_dir: Option<PathBuf>,
    pub word_path: Option<PathBuf>,
    /// Where this run's one fold publishes its steps for other processes. The fold runs with
    /// or without it.
    pub bus: Option<applier::Bus>,
    /// Keep the ops store beside the tape ([`intake::ops`]), a carried checkpoint taken every
    /// this many receipts and at the run's end: the fold starts from the newest full checkpoint
    /// a checkpointer built from the store (`capture checkpoint`). `None` keeps no store, and
    /// every start folds the tape from its first record.
    pub ops: Option<std::num::NonZeroU64>,
    pub trust: Arc<TrustStore>,
    /// Whether to launch background venue/NTP network workers (`true` in production; `false` in
    /// isolated loopback order-boundary drills so unit tests never dial the public internet).
    pub enable_feeds: bool,
}

/// Query available unprivileged bytes on the filesystem containing `dir`.
pub fn available_bytes(dir: &Path) -> Result<u64, String> {
    let stat = statvfs(dir).map_err(|err| format!("statvfs({}): {err}", dir.display()))?;
    let frsize = stat.f_frsize;
    let avail = stat.f_bavail;
    frsize
        .checked_mul(avail)
        .ok_or_else(|| "statvfs free-byte multiplication overflow".to_owned())
}

/// Build the next full checkpoints of an ops store this build keeps beside the tape `tape`, from
/// the store alone ([`intake::ops::advance`]), reading governing bodies from `blob_dir` or the
/// tape's own blob store as capture does: the store of the whole fold, or with `plane` the store
/// of that plane's fold ([`intake::ops::plane_dir`]). The store is the one in this build's forms
/// ([`intake::ops::identity`]), which the capture of the same release writes.
pub fn checkpoint(
    tape: &Path,
    plane: Option<codec::Plane>,
    blob_dir: Option<PathBuf>,
    every: std::num::NonZeroU64,
    keep: intake::ops::Keep,
    each: &mut dyn FnMut(&intake::ops::Advanced),
) -> Result<Vec<intake::ops::Advanced>, String> {
    let forms = intake::ops::identity();
    let dir = match plane {
        Some(plane) => intake::ops::plane_dir(tape, &forms, plane),
        None => intake::ops::store_dir(tape, &forms),
    };
    let blobs = match blob_dir {
        Some(dir) => tape::blob::BlobStore::new(dir),
        None => tape::blob::BlobStore::for_tape_dir(tape),
    };
    intake::ops::advance(&dir, Some(blobs), every, keep, each).map_err(|err| format!("{}: {err}", dir.display()))
}

/// What an independent fold of a tape found of the ops store beside it ([`verify_store`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verified {
    /// One past the last receipt the store's restart stands at, and the cold fold was taken to.
    pub through: u64,
    /// The publisher's chain there as this binary folds the tape from its first record.
    pub cold_chain: [u8; 32],
    /// The publisher's chain there as a restart from the store holds it.
    pub stored_chain: [u8; 32],
    /// Whether the two publishers' snapshots are the same bytes.
    pub same_state: bool,
}

impl Verified {
    /// Whether this binary, restarted from the store, holds what it holds folding the tape.
    pub fn holds(&self) -> bool {
        self.cold_chain == self.stored_chain && self.same_state
    }
}

/// Hold the ops store beside `tape` to this binary's own fold of the tape: restart a publisher
/// from the store as capture's start does ([`intake::ops::restore_dir`]), fold the tape from its
/// first record to the same receipt with nothing from the store, and compare the publishers'
/// chains and snapshots. A store is continued by its forms, so the release before this one may
/// have written it with another fold of the same forms: where that fold read the tape as this
/// one does, the two agree, and a restart from the store is this binary's own state. Where they
/// differ, this binary reads the recorded tape differently from the one that stored it, and the
/// tape, not the store, is what it starts from. The whole fold's store, or with `plane` the
/// custody plane's.
pub fn verify_store(tape: &Path, plane: Option<codec::Plane>, blob_dir: Option<PathBuf>) -> Result<Verified, String> {
    let forms = intake::ops::identity();
    let blobs = match blob_dir {
        Some(dir) => tape::blob::BlobStore::new(dir),
        None => tape::blob::BlobStore::for_tape_dir(tape),
    };
    let (dir, fold) = match plane {
        None => (intake::ops::store_dir(tape, &forms), intake::Fold::exact_with_blob_store(blobs.clone())),
        Some(codec::Plane::Custody) => (
            intake::ops::plane_dir(tape, &forms, codec::Plane::Custody),
            intake::Fold::custody_with_blob_store(blobs.clone()).for_plane(codec::Plane::Custody),
        ),
        Some(codec::Plane::Catalog) => (
            intake::ops::plane_dir(tape, &forms, codec::Plane::Catalog),
            intake::Fold::exact_with_blob_store(blobs.clone()).for_plane(codec::Plane::Catalog),
        ),
        Some(other) => {
            return Err(format!("capture folds no {} plane of its own", intake::ops::plane_name(other)));
        }
    };
    let restored = intake::ops::restore_dir(&dir, Some(blobs), u64::MAX, |cut| intake::ops::begins_run(tape, cut))
        .map_err(|err| format!("{}: {err}", dir.display()))?
        .ok_or_else(|| format!("{} holds no checkpoint to restart from", dir.display()))?;
    let through = restored.publisher.taken();
    let mut cold = intake::bus::Publisher::new(fold);
    let mut reader =
        tape::store::TapeReader::open(tape).map_err(|err| format!("open the tape {}: {err}", tape.display()))?;
    while reader.next_seq().0 < through {
        let at = reader.next_seq();
        let env = reader
            .read_next()
            .map_err(|err| format!("read the tape at {at:?}: {err}"))?
            .ok_or_else(|| format!("the tape ends at {at:?}, before the store's {through}"))?;
        cold.take(&env).map_err(|err| format!("fold the tape at {at:?}: {err}"))?;
    }
    let same_state = match (cold.snapshot(), restored.publisher.snapshot()) {
        (Ok(folded), Ok(stored)) => folded == stored,
        _ => return Err("a publisher's session is held elsewhere".to_owned()),
    };
    Ok(Verified {
        through,
        cold_chain: cold.chain(),
        stored_chain: restored.publisher.chain(),
        same_state,
    })
}

/// This build: the SHA-256 of the running binary, which a run records in its `Began`. A binary
/// that cannot read itself has no build to state, and records no run.
pub fn build() -> Result<[u8; 32], String> {
    let exe = std::env::current_exe().map_err(|err| format!("this build's binary: {err}"))?;
    let bytes = fs::read(&exe).map_err(|err| format!("read this build's binary {}: {err}", exe.display()))?;
    Ok(sha256(&bytes))
}

/// One kernel receive can contain several frames. Sampling the offset between
/// clocks again for each frame can date the end of a report before its rows.
/// Reuse the first projection on this connection only while the kernel reports
/// that same instant. Each frame still measures its own wait to be drained.
#[derive(Default)]
struct ArrivalClock {
    last: Option<clock::Stamp>,
}

impl ArrivalClock {
    fn project(&mut self, drained: clock::Stamp, arrived: Option<u64>) -> (clock::Stamp, Option<u64>) {
        let (stamp, waited) = receipt_stamp(drained, arrived);
        if let Some(previous) = self.last {
            if arrived == Some(previous.wall_ns) {
                return (previous, waited);
            }
        }
        self.last = arrived.map(|_| stamp);
        (stamp, waited)
    }
}

/// The stamp of a receipt drained at `drained` whose last byte the kernel received at
/// `arrived_wall_ns`, and how long it waited between the two where that can be stated.
///
/// Where the kernel said when, that is the receipt's time: its wall reading is the kernel's, and
/// its monotonic reading is the drain's less the wait, the same instant on the other clock.
/// Where it did not, the receipt's time is the drain's. Were the wall clock stepped back between
/// the two readings there is no wait to state; the kernel's reading still stands as the arrival,
/// beside the drain's monotonic reading.
fn receipt_stamp(drained: clock::Stamp, arrived_wall_ns: Option<u64>) -> (clock::Stamp, Option<u64>) {
    let Some(arrived) = arrived_wall_ns else {
        return (drained, None);
    };
    let stepped = clock::Stamp {
        wall_ns: arrived,
        monotonic_ns: drained.monotonic_ns,
    };
    let Some(waited) = drained.wall_ns.checked_sub(arrived) else {
        return (stepped, None);
    };
    match drained.monotonic_ns.checked_sub(waited) {
        Some(monotonic_ns) => (
            clock::Stamp {
                wall_ns: arrived,
                monotonic_ns,
            },
            Some(waited),
        ),
        // A wait longer than the host has been up is not one this host could have measured.
        None => (stepped, None),
    }
}

/// Publish directly into the one sequence shared by the hot stream and
/// archive. No disk-worker dequeue or compression precedes live publication.
/// Each socket applies its own market frames directly to shared-memory book cells
/// from frame 1 — no global recovery queue, spool, or ready gate.
pub(crate) struct MarketSocket(intake::book_cells::SocketCells);

impl MarketSocket {
    fn open(
        sink: &AsyncTapeSink,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
    ) -> Option<Self> {
        let cells = sink.cells()?;
        let socket = intake::book_cells::SocketCells::of(
            Arc::clone(cells),
            Arc::clone(sink.codecs()),
            Arc::clone(sink.guards()),
            origin,
            channel,
            account,
            stream_id,
        )?;
        Some(Self(socket))
    }

    pub(crate) fn deliver(&mut self, env: &tape::record::Envelope) -> Vec<(u64, view::Event)> {
        let Record::Frame { direction, payload, .. } = &env.record else {
            unreachable!("socket delivery must be a frame")
        };
        match direction {
            Direction::In => self.0.frame(payload, env.seq.0, env.stamp),
            Direction::Out => self.0.outbound(payload, env.seq.0, env.stamp),
        }
        self.0.take_stated()
    }

    pub(crate) fn unsubscribed(&mut self, symbols: &std::collections::BTreeSet<String>) {
        self.0.unsubscribed(symbols);
    }
}

pub struct AsyncTapeSink {
    writer: Arc<TapeWriter>,
    latency: Arc<latency::LatencyRegistry>,
    /// The market's cells, which the sockets write, where this run publishes them.
    cells: Option<Arc<tape::shm::cells::Cells>>,
    /// The guards the sockets check each frame against.
    guards: Arc<intake::guards::GuardBook>,
    /// What each catalog endpoint has recorded in this run ([`Self::page_is_news`]).
    recorded: Arc<Mutex<Recorded>>,
    /// The reader bindings of the source bundle this run loaded and records onto its tape: how
    /// every frame this sink takes is read.
    codecs: Arc<codec::Codecs>,
    stop: StopSignal,
    /// The market writer of each stream and channel whose frames reach the market's cells through
    /// this sink (REST polls, the brokerage's session): every one but a WebSocket's, whose thread
    /// writes its own ([`Self::sequence_with_own_cells`]).
    market: Mutex<MarketWriters>,
}
/// The entity kind byte of a listing's declaration in [`view::Event::declares`].
const LISTING: u8 = b'L';

/// What acquisition has recorded in this run: for each catalog endpoint (origin, channel,
/// account) the digest of the last declaration of each entity on the pages it recorded, and every
/// listing some endpoint has recorded a declaration of. Acquisition keeps it from what it records,
/// so what it records never depends on how far a fold has got. It starts empty with the run, so a
/// run's first walk of each endpoint is recorded whole.
#[derive(Default)]
pub(crate) struct Recorded {
    endpoints: std::collections::HashMap<Endpoint, std::collections::HashMap<Vec<u8>, [u8; 32]>>,
    listings: std::collections::HashSet<Vec<u8>>,
    // Only for invitation discovery. Never suppress the first walk of a new process.
    restored: std::collections::HashSet<Vec<u8>>,
}

/// A catalog endpoint: origin, channel, account.
type Endpoint = (String, String, String);

impl Recorded {
    /// Build membership off the acquisition lock. A live page can arrive before,
    /// during or after restoration without losing its new declarations.
    fn seed(recorded: &Mutex<Self>, view: &view::View) {
        let restored = view.listed_entities().collect();
        recorded.lock().expect("recorded declarations poisoned").restored = restored;
    }

    /// Whether a page `endpoint` is about to record states anything it has not recorded: an entity
    /// it has not declared, or a declaration that differs from the last it recorded. If so, what
    /// the page states becomes what the endpoint last recorded.
    fn note(&mut self, endpoint: Endpoint, declared: Vec<(Vec<u8>, [u8; 32])>) -> bool {
        let recorded = self.endpoints.entry(endpoint).or_default();
        if declared.iter().all(|(entity, digest)| recorded.get(entity) == Some(digest)) {
            return false;
        }
        for (entity, digest) in declared {
            if entity.first() == Some(&LISTING) && !self.restored.contains(&entity) {
                self.listings.insert(entity.clone());
            }
            recorded.insert(entity, digest);
        }
        true
    }

    /// Whether the restored catalog or a page captured since then declares this listing.
    pub(crate) fn holds_listing(&self, listing: &exact::name::Agreement) -> bool {
        use view::encoding::Encoded as _;
        let mut entity = vec![LISTING];
        listing.id().encode(&mut entity);
        self.listings.contains(&entity) || self.restored.contains(&entity)
    }
}
type MarketWriters = std::collections::HashMap<
    (String, u64, String),
    Arc<Mutex<MarketSocket>>,
>;

impl AsyncTapeSink {
    pub fn attach(
        writer: Arc<TapeWriter>,
        latency: Arc<latency::LatencyRegistry>,
        cells: Option<Arc<tape::shm::cells::Cells>>,
        guards: Arc<intake::guards::GuardBook>,
        codecs: Arc<codec::Codecs>,
        stop: StopSignal,
    ) -> Result<Arc<Self>, String> {
        let stopping = stop.clone();
        writer.on_live_failure(move || stopping.trigger("tape_write_error"))
            .map_err(|error| format!("archive stop signal: {error}"))?;
        Ok(Arc::new(Self {
            writer,
            latency,
            cells,
            guards,
            recorded: Arc::new(Mutex::new(Recorded::default())),
            codecs,
            stop,
            market: Mutex::new(std::collections::HashMap::new()),
        }))
    }
    /// This run's reader bindings, shared with every decoder of its frames.
    pub fn codecs(&self) -> &Arc<codec::Codecs> {
        &self.codecs
    }
    /// Whether a page of a catalog endpoint states anything that endpoint has not recorded in this
    /// run: a declaration of an entity it has not recorded, or one that differs from the last it
    /// recorded. A page that does is news, and what it states becomes what the endpoint last
    /// recorded, so the caller records every page this calls news or stops. A page that cannot be
    /// judged (it is not all standing declarations) is news and changes nothing here. The answer
    /// depends only on what this run has recorded, never on how far a fold has got: a fold that
    /// is behind used to make every page news, and so made the tape it was behind on longer.
    pub(crate) fn page_is_news(&self, origin: &str, channel: &str, account: &str, stream_id: u64, body: &[u8]) -> bool {
        let Some(declared) = feeds::page_declarations(&self.codecs, origin, channel, account, stream_id, body) else {
            return true;
        };
        let endpoint = (origin.to_owned(), channel.to_owned(), account.to_owned());
        self.recorded.lock().expect("recorded declarations poisoned").note(endpoint, declared)
    }

    /// What acquisition has recorded in this run, for a reader that must not wait on a fold.
    pub(crate) fn recorded(&self) -> Arc<Mutex<Recorded>> {
        Arc::clone(&self.recorded)
    }
    /// The registry capture's latency report is drawn from.
    pub(crate) fn latency(&self)->&Arc<latency::LatencyRegistry>{&self.latency}
    /// The stamp of a receipt read from a connection: when the kernel received its last byte,
    /// where the kernel said (`arrived_wall_ns`), and otherwise `drained`, when this thread got
    /// to it. How long the bytes waited between the two is recorded as the origin's
    /// `receive_to_drain` series, so a reader's backlog is a measured quantity beside the
    /// stamp and no longer inside it.
    fn arrived(
        &self,
        origin: &str,
        drained: clock::Stamp,
        arrived_wall_ns: Option<u64>,
        arrivals: &mut ArrivalClock,
    ) -> clock::Stamp {
        let (stamp, waited) = arrivals.project(drained, arrived_wall_ns);
        if let Some(waited)=waited {
            self.latency.record_ns(origin,"receive_to_drain",waited);
        }
        stamp
    }
    pub fn enqueue(&self, stamp:clock::Stamp,record:Record,class:StorageClass)->bool {
        self.sequence(stamp,record,class).is_some()
    }
    /// Sequence one record and hand back its receipt, as the tape holds it, and give a frame the
    /// declarations place on the market to its stream's writer of the market's cells, on this
    /// thread. A record the sequencer refuses stops the run, and there is no receipt.
    pub(crate) fn sequence(&self, stamp:clock::Stamp,record:Record,class:StorageClass)->Option<Arc<tape::record::Envelope>> {
        let receipt=self.sequence_with_own_cells(stamp,record,class)?;
        self.market_frame(&receipt);
        Some(receipt)
    }
    fn socket_cells(
        &self, origin: &str, channel: &str, account: &str, stream_id: u64,
    ) -> Option<MarketSocket> {
        MarketSocket::open(self, origin, channel, account, stream_id)
    }

    /// The market's cells of a frame this sink sequenced: its stream's writer reads it
    /// ([`intake::book_cells::SocketCells::frame`]), made the first time the stream and channel
    /// are seen.
    fn market_frame(&self, receipt: &Arc<tape::record::Envelope>) {
        let Record::Frame { origin, channel, account, stream_id, .. } = &receipt.record else {
            return;
        };
        if self.cells.is_none() || self.codecs.capture_record(origin, channel).is_some() {
            return;
        }
        let socket = {
            use std::collections::hash_map::Entry;
            let mut writers = self.market.lock().expect("market writers poisoned");
            match writers.entry((origin.clone(), *stream_id, channel.clone())) {
                Entry::Occupied(entry) => Arc::clone(entry.get()),
                Entry::Vacant(entry) => {
                    let Some(socket) = self.socket_cells(origin, channel, account, *stream_id) else {
                        return;
                    };
                    Arc::clone(entry.insert(Arc::new(Mutex::new(socket))))
                }
            }
        };
        // Decode outside the registry lock. A large REST page may not stall
        // another connection or race the broker's request/session bindings.
        let stated = {
            let mut writer = socket.lock().expect("market socket poisoned");
            writer.deliver(receipt)
        };
        for (source, event) in stated {
            let record = intake::lifecycle::encode_record(*stream_id, source, &event);
            if self.sequence_with_own_cells(clock::now(), record, StorageClass::Custody).is_none() {
                return;
            }
        }
    }

    fn close_market(&self, origin: &str, stream_id: u64) {
        self.market.lock().expect("market writers poisoned")
            .retain(|(name, id, _), _| name != origin || *id != stream_id);
    }
    /// Sequence one record whose thread writes its market cells itself (a WebSocket's, which
    /// holds its socket's writer): [`Self::sequence`] without the sink's writer.
    pub(crate) fn sequence_with_own_cells(&self, stamp:clock::Stamp,record:Record,class:StorageClass)->Option<Arc<tape::record::Envelope>> {
        let series=if let Record::Frame{origin,direction:Direction::In,..}=&record {
            Some(self.latency.series(origin,"stamp_to_sequence"))
        } else {None};
        let receipt=match self.writer.ingest(stamp,record,class) {
            Ok(receipt)=>receipt,
            Err(err)=>{
                eprintln!("capture: failed to sequence receipt: {err}");
                self.stop.trigger("tape_write_error");
                return None;
            }
        };
        if let Some(series)=series {
            if let Some(ns)=clock::now().monotonic_ns.checked_sub(stamp.monotonic_ns){series.record_ns(ns);}
        }
        Some(receipt)
    }
    /// The books' cells in shared memory, which each socket that holds a book writes.
    pub(crate) fn cells(&self) -> Option<&Arc<tape::shm::cells::Cells>> {
        self.cells.as_ref()
    }
    /// The resting orders' guards, checked where each guarded book is written.
    pub(crate) fn guards(&self) -> &Arc<intake::guards::GuardBook> {
        &self.guards
    }
}

/// Elevate process soft `RLIMIT_NOFILE` from legacy OS defaults (e.g. macOS 256) to physical OS
/// capacity (`16_384`, falling back to macOS `OPEN_MAX = 10_240` or the kernel hard limit) so
/// open-universe multi-venue WebSocket pools and DNS resolvers never hit `EMFILE`.
pub fn raise_nofile_limit() -> u64 {
    let cur = getrlimit(Resource::Nofile);
    let mut current = u64::MAX;
    if let Some(v) = cur.current {
        current = v;
    }
    let hard = cur.maximum;
    for target in [16_384u64, 10_240u64, 4_096u64] {
        let desired = match hard {
            Some(h) => target.min(h),
            None => target,
        };
        if desired <= current {
            return current;
        }
        if setrlimit(
            Resource::Nofile,
            Rlimit {
                current: Some(desired),
                maximum: hard,
            },
        )
        .is_ok()
        {
            return desired;
        }
    }
    current
}

fn cleanup_on_startup_error(
    handles: Vec<JoinHandle<()>>,
    stop: &StopSignal,
    tape_sink: Arc<AsyncTapeSink>,
    writer: &TapeWriter,
    err: String,
) -> String {
    stop.trigger("startup_error");
    for h in handles {
        let _ = h.join();
    }
    drop(tape_sink);
    let _ = writer.close("startup_error");
    err
}

/// Run the custodian until `--stop-file`, `--floor`, a write error, or an external `StopSignal`
/// triggers.
pub fn run(config: CaptureConfig, stop: StopSignal) -> Result<String, String> {
    run_with(config, stop, |_, _| {})
}

fn run_with(
    config: CaptureConfig,
    stop: StopSignal,
    start: impl FnOnce(&AsyncTapeSink, &AtomicU64),
) -> Result<String, String> {
    let _ = raise_nofile_limit();

    fs::create_dir_all(&config.directory)
        .map_err(|err| format!("create tape dir {}: {err}", config.directory.display()))?;
    let free = available_bytes(&config.directory)?;
    if free < config.disk_floor_bytes {
        return Err(format!(
            "disk floor refused startup: free {free} < floor {}",
            config.disk_floor_bytes
        ));
    }
    // The build this run records in its `Began`.
    let build = build()?;

    let tape_cfg = TapeConfig {
        max_segment_bytes: DEFAULT_SEGMENT_BYTES,
        rolling_segment_bytes: if config.enable_feeds {
            Some(DEFAULT_ROLLING_SEGMENT_BYTES)
        } else {
            None
        },
        compact_rolling: config.enable_feeds,
        blob_dir: config.blob_dir.clone(),
    };
    let writer = Arc::new(
        TapeWriter::open_live(&config.directory, tape_cfg)
            .map_err(|err| format!("open tape {}: {err}", config.directory.display()))?,
    );
    writer
        .activate_custody_lane()
        .map_err(|err| format!("activate custody lane {}: {err}", config.directory.display()))?;

    let run_id = clock::now().wall_ns;
    let ops = config.ops.map(|carry_every| applier::Ops { forms: intake::ops::identity(), carry_every });
    let latency_registry = Arc::new(latency::LatencyRegistry::new());
    let started = applier::spawn_run(
        &writer, config.bus.as_ref(), ops.as_ref(), run_id, &latency_registry, &stop,
    );
    let applier::Running { catalog: (catalog_thread, catalog_ledger), custody: (custody_thread, custody_ledger) } = match started {
        Ok(pair) => pair,
        Err(reason) => {
            let _ = writer.close("applier_start_error");
            return Err(reason);
        }
    };

    // Record the run boundary with executable digest and monotonic clock identity.
    let began = match writer.append_durable(Record::Began {
        run_id,
        monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
        binary_sha256: build,
    }) {
        Ok(env) => env,
        Err(err) => {
            let _ = writer.close("began_write_error");
            return Err(format!("append Record::Began: {err}"));
        }
    };
    // What a mandate for this tape names: whoever deploys reads it here.
    let tape = match orders::tape_identity(&writer) {
        Ok((_, digest)) => {
            println!(
                "capture: tape {} first envelope sha256 {}",
                config.directory.display(),
                digest.iter().map(|b| format!("{b:02x}")).collect::<String>()
            );
            digest
        }
        Err(reason) => {
            let _ = writer.close("tape_identity_error");
            return Err(reason);
        }
    };
    let owner = intake::execution::PolicyOwner { tape, epoch: began.seq.0, run: run_id };
    // The taps spill to disk during replay. Only a reader requesting a
    // particular cut waits for it, so recording can start immediately.
    // The source bundle is loaded before anything can take a frame: its declarations bind the
    // reader of every frame this run records, and the run writes them onto its tape first.
    let located = match &config.sources_dir {
        Some(stated) => Some(stated.clone()),
        None => codec::terms::locate_sources_dir(),
    };
    let bundle = match located {
        Some(sources_dir) => {
            let loaded = codec::provenance::load_scoped_bundle(&sources_dir, |origin| {
                config.credentials.get(origin).is_some()
            })
            .map_err(|error| format!("capture source bundle: {error}"))
            .and_then(|bundle| {
                let codecs = codec::Codecs::from_bundle(&bundle)
                    .map_err(|error| format!("capture reader bindings: {error}"))?;
                Ok((bundle, codecs))
            });
            match loaded {
                Ok((bundle, codecs)) => Some((bundle, Arc::new(codecs))),
                Err(error) => {
                    stop.trigger("startup_error");
                    let _ = writer.close("startup_error");
                    return Err(error);
                }
            }
        }
        None => None,
    };
    // A run with no source bundle declares nothing, so it binds no reader.
    let codecs = match &bundle {
        Some((_, codecs)) => Arc::clone(codecs),
        None => Arc::new(codec::Codecs::default()),
    };
    let mut handles: Vec<JoinHandle<()>> = Vec::new();
    let tape_sink = AsyncTapeSink::attach(
        Arc::clone(&writer),
        Arc::clone(&latency_registry),
        catalog_ledger.cells().cloned(),
        Arc::clone(catalog_ledger.guards()),
        codecs,
        stop.clone(),
    )?;
    if began.seq.0 != 0 && config.enable_feeds {
        // Register before any feed can start. No live socket waits on restoration.
        // The ledger calls the read even after we drop its reply receiver.
        let recorded = tape_sink.recorded();
        if catalog_ledger.ask_view(began.seq, move |view| Recorded::seed(&recorded, view)).is_err() {
            return Err(cleanup_on_startup_error(
                handles, &stop, tape_sink, &writer, "catalog stopped before restart seeding".into(),
            ));
        }
    }
    let stream_alloc = Arc::new(AtomicU64::new(writer.stream_id_base()));
    let rate_governor = Arc::new(governor::RateGovernor::new());
    let mut manifests: BTreeMap<String, FeedManifestSpec> = BTreeMap::new();
    // Every capital-environment term this run declares, by origin.
    let mut capital_laws: BTreeMap<String, Vec<(String, view::CapitalEnvironmentSpec)>> =
        BTreeMap::new();
    let mut cycles=BTreeMap::new();
    if let Some((bundle, _)) = bundle {
        let _ = rate_governor.configure_from_term_events(&bundle.declarations);
        for event in &bundle.declarations {
            if let view::Event::VenueTermDeclared(term) = event {
                if let VenueTermRule::FeedManifest(manifest) = &term.rule {
                    manifests.insert(term.origin.clone(), manifest.clone());
                }
                if let VenueTermRule::CapitalEnvironment(law) = &term.rule {
                    capital_laws
                        .entry(term.origin.clone())
                        .or_default()
                        .push((term.id.clone(), law.clone()));
                }
                if let VenueTermRule::CashHistoryStreams(history)=&term.rule {
                    if let Some(anchor)=&history.balance_stream {
                        let mut order=vec![anchor.clone()];
                        for ch in history.position_inventory_stream.iter().chain(&history.history_streams){
                            if !order.contains(ch){order.push(ch.clone());}
                        }
                        cycles.insert(term.origin.clone(),order);
                    }
                }
            }
        }
        let terms_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
        for source in bundle.frames {
            if let Err(error) = writer.append_with_class(
                Record::Frame {
                    stream_id: terms_stream,
                    origin: source.origin,
                    channel: source.channel,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: source.payload,
                },
                StorageClass::Custody,
            ) {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    &writer,
                    format!("record source bundle: {error}"),
                ));
            }
        }
        if let Err(error) = writer.flush() {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                &writer,
                format!("flush source bundle: {error}"),
            ));
        }
    }

    if let Err(reason)=accounts::record(&writer,&stream_alloc,&manifests) {
        return Err(cleanup_on_startup_error(handles,&stop,tape_sink,&writer,reason.to_owned()));
    }
    // Dedicated immediate governing-artifact acquisition worker (isolated from L2/order hot paths).
    let (gov_poll, gov_wake) = match WakeablePoll::new() {
        Ok(pair) => pair,
        Err(err) => {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                &writer,
                format!("governing wake pipe: {err}"),
            ))
        }
    };
    let governing_queue = Arc::new(governing::GoverningQueue::new(gov_wake.clone()));
    let governing_cache = Arc::new(governing::GoverningUrlCache::load(&writer.blob_store()));
    let gov_stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
    if config.enable_feeds {
        let q = Arc::clone(&governing_queue);
        let w = Arc::clone(&writer);
        let g = Arc::clone(&rate_governor);
        let t = Arc::clone(&config.trust);
        let uc = Arc::clone(&governing_cache);
        let s = stop.clone();
        match thread::Builder::new()
            .name("governing-fetcher".to_owned())
            .spawn(move || {
                governing::run_governing_fetcher(
                    gov_stream_id,
                    q,
                    w,
                    g,
                    t,
                    uc,
                    gov_poll,
                    gov_wake,
                    s,
                );
            }) {
            Ok(h) => handles.push(h),
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    &writer,
                    format!("spawn governing-fetcher: {err}"),
                ))
            }
        }
    }

    start(&tape_sink, &stream_alloc);

    // Derived decisions use a separate read-only local lane. Slow witness persistence never
    // occupies the money-moving order admission queue and needs no order authorization.
    let decision_submissions =
        match tape::submission::Submissions::bind_decisions(&config.directory) {
            Ok(listener) => listener,
            Err(error) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    &writer,
                    format!("bind decision socket: {error}"),
                ))
            }
        };
    let publication = decisions::grants::Publication::new(config.bus.as_ref().map(|bus| bus.ring.clone()), owner);
    let grants = Arc::clone(&publication.grants);
    let mut order_hosts = config.host_overrides.clone();
    if let Some(ref tws) = config.tws {
        for (origin, mf) in &manifests {
            if mf.brokerage_session.is_some() {
                order_hosts
                    .entry(origin.clone())
                    .or_insert_with(|| tws.addr.clone());
            }
        }
    }
    let warmup = Arc::new(orders::Warmup::default());
    let (exec_reactor, exec_inbox) = if config.word_path.is_some() {
        match orders::reactor::spawn(stop.clone()) {
            Ok((handle, inbox)) => (
                Some(Arc::new(handle)),
                Some(Arc::new(std::sync::Mutex::new(Some(inbox)))),
            ),
            Err(error) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    &writer,
                    error,
                ))
            }
        }
    } else {
        (None, None)
    };
    let preparation = config.word_path.as_ref().map(|_| orders::prepare::Context {
        warmup: warmup.clone(),
        hosts: order_hosts.clone(),
        sources: orders::exercise::Sources::new(applier::cells_path(&config.directory, config.bus.as_ref()), run_id),
        ledger: custody_ledger.clone(),
        credentials: Arc::clone(&config.credentials),
        catalog: orders::PinSource::Local(catalog_ledger.clone()),
        stop: stop.clone(),
        reactor: exec_reactor,
    });
    let decision_writer = Arc::clone(&writer);
    let decision_stop = stop.clone();
    match thread::Builder::new()
        .name("decision-records".to_owned())
        .spawn(move || {
            decisions::serve(decision_submissions, decision_writer, decision_stop, publication, preparation);
        }) {
        Ok(handle) => handles.push(handle),
        Err(error) => {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                &writer,
                format!("spawn decision recorder: {error}"),
            ))
        }
    }

    // The catalog's re-pins take a lane of their own: a pin never occupies order admission, and
    // an order never waits behind a pin.
    let pin_submissions = match tape::submission::Submissions::bind_pins(&config.directory) {
        Ok(listener) => listener,
        Err(error) => {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                &writer,
                format!("bind pin socket: {error}"),
            ))
        }
    };
    let pin_writer = Arc::clone(&writer);
    let pin_stop = stop.clone();
    match thread::Builder::new()
        .name("pin-records".to_owned())
        .spawn(move || {
            pins::serve(pin_submissions, pin_writer, pin_stop);
        }) {
        Ok(handle) => handles.push(handle),
        Err(error) => {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                &writer,
                format!("spawn pin recorder: {error}"),
            ))
        }
    }

    // Optional money-moving `--word` order boundary (strictly disabled when word_path is None).
    if let Some(word_path) = &config.word_path {
        let order_ledger = custody_ledger.clone();
        let word = match orders::load_word(word_path) {
            Ok(w) => w,
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    &writer,
                    err,
                ))
            }
        };
        // The account feeds this run reads for the origins the word acts on, each at the host
        // its poller will use: the deployment's pinned host, else the one its manifest declares.
        let mut acting_feeds = BTreeMap::new();
        for origin in &word.acting {
            let feeds_account = config.enable_feeds && config.credentials.get(origin).is_some();
            let host = match config.host_overrides.get(origin) {
                Some(pinned) if !pinned.is_empty() => Some(pinned.clone()),
                Some(_) | None => manifests.get(origin).and_then(|m| m.rest_host.clone()),
            };
            if let (true, Some(host)) = (feeds_account, host) {
                acting_feeds.insert(origin.clone(), host);
            }
        }
        if let Err(err) = orders::check_acting_feeds(&word, &acting_feeds, &capital_laws)
            .and_then(|()| orders::record_word(&writer, &word, run_id))
        {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                &writer,
                err,
            ));
        }
        let submissions = match tape::submission::Submissions::bind(&config.directory) {
            Ok(s) => s,
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    &writer,
                    format!("bind submissions socket: {err}"),
                ))
            }
        };
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        let host_overrides = order_hosts;
        let tws_cfg = config.tws.clone();
        let gov = Arc::clone(&rate_governor);
        let order_codecs = Arc::clone(tape_sink.codecs());
        let planes = orders::PlaneBoundaryConfig {
            warmup,
            grants,
            catalog_socket: None,
            catalog_ledger: Some(catalog_ledger.clone()),
            cells_path: Some(applier::cells_path(&config.directory, config.bus.as_ref())),
            local_orders: exec_inbox,
        };
        match thread::Builder::new()
            .name("order-boundary".to_owned())
            .spawn(move || {
                orders::serve_order_boundary_with_planes(
                    submissions,
                    w,
                    order_ledger,
                    c,
                    t,
                    host_overrides,
                    tws_cfg,
                    gov,
                    s,
                    run_id,
                    None,
                    planes,
                    order_codecs,
                );
            }) {
            Ok(h) => handles.push(h),
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    &writer,
                    format!("spawn order-boundary: {err}"),
                ))
            }
        }
    }

    let enabled = |origin: &str, has_brokerage: bool| {
        config.enable_feeds
            && (config.credentials.get(origin).is_some()
                || config.public_origins.iter().any(|o| o == origin)
                || (has_brokerage && config.tws.is_some()))
    };

    let host_overrides = config.host_overrides.clone();
    let server_overrides = config.server_overrides.clone();

    enum PlannedWorker {
        DynamicWs {
            origin: String,
            spec: view::WsStreamSpec,
            host: String,
            ws_idx: usize,
            h_idx: usize,
            primary_stream_id: u64,
            symbol_bus: Arc<feeds::SymbolBus>,
        },
        ShardedWs {
            origin: String,
            spec: view::WsStreamSpec,
            host: String,
            ws_idx: usize,
            h_idx: usize,
            shard_idx: usize,
            shards: usize,
            primary_stream_id: u64,
            symbol_bus: Arc<feeds::SymbolBus>,
        },
        RestLane {
            origin: String,
            lane_name: &'static str,
            stream_id: u64,
            manifest: FeedManifestSpec,
            symbol_bus: Arc<feeds::SymbolBus>,
            bootstrap_prerequisites: usize,
            keeper_lane: bool,
        },
        Brokerage {
            origin: String,
            spec: view::BrokerageSessionSpec,
            primary_stream_id: u64,
            tws: TwsConfig,
        },
        GoverningRoot {
            origin: String,
            spec: view::GoverningRootSpec,
            poll_interval_secs: u64,
            stream_id: u64,
        },
        Ntp {
            origin: String,
            server: view::NtpServerSpec,
            poll_interval_secs: u64,
            stream_id: u64,
        },
    }

    let mut book_buses = BTreeMap::new();
    let mut planned: Vec<PlannedWorker> = Vec::new();
    let mut declared_streams: Vec<serde_json::Value> = Vec::new();

    // Plan every enabled origin declaratively from its loaded `FeedManifestSpec` (ZERO venue-named
    // spawn blocks!) so `runtime/streams` is recorded durably BEFORE any worker connects.
    for (origin, mut manifest) in manifests {
        if !enabled(&origin, manifest.brokerage_session.is_some()) {
            continue;
        }
        let has_creds = config.credentials.get(&origin).is_some();
        manifest.rest_endpoints.retain(|ep| ep.every_n_cycles > 0 && (has_creds || !ep.auth_only));
        manifest.ws_streams.retain(|ws| ws.shards > 0);
        let symbol_bus = Arc::new(feeds::SymbolBus::for_manifest(&manifest));
        symbol_bus.wake_on_stop(&stop);
        if manifest.ws_streams.iter().any(|ws| ws.uses_discovered_symbols && ws.symbol_source.is_none()) {
            book_buses.insert(origin.clone(), Arc::clone(&symbol_bus));
        }

        // 1. Plan declared WebSocket streams (fixed or dynamically capacity-scaled pools).
        for (ws_idx, ws_spec) in manifest.ws_streams.iter().enumerate() {
            let symbol_bus = symbol_bus.for_stream(ws_idx);
            if !has_creds
                && matches!(
                    ws_spec.auth_mode,
                    WsAuthMode::RequiredHeader | WsAuthMode::RequiredPerMessageJwt
                )
            {
                continue;
            }
            // A connect message declared for an authenticated connection alone is not sent
            // without credentials, and a message per fixed topic is not sent where there are none.
            let has_init = ws_spec.subscribe.connect.iter().any(|message| {
                // A message that is not JSON is refused where it is sent, on the connection.
                let Ok(message) = serde_json::from_str::<serde_json::Value>(message) else {
                    return true;
                };
                let for_authed = message.get("$authed").is_some();
                let per_topic = feeds::holds(&message, "$topics");
                (has_creds || !for_authed) && (!per_topic || !ws_spec.subscribe.fixed_topics.is_empty())
            });
            let has_sym = ws_spec.uses_discovered_symbols
                && !ws_spec.subscribe.symbols.is_empty()
                && (!ws_spec.subscribe.symbols_need_auth || has_creds);
            if !has_init && !has_sym {
                continue;
            }
            let hosts: Vec<String> = match ws_spec
                .server_override_key
                .as_deref()
                .and_then(|k| server_overrides.get(k))
            {
                Some(override_hosts) if !override_hosts.is_empty() => override_hosts.clone(),
                _ => ws_spec.default_hosts.clone(),
            };
            for (h_idx, ws_host) in hosts.into_iter().enumerate() {
                if ws_spec.uses_discovered_symbols && ws_spec.max_symbols_per_connection.is_some() {
                    let primary_stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
                    declared_streams.push(serde_json::json!({
                        "stream_id": primary_stream_id,
                        "origin": origin,
                        "channel": ws_spec.channel,
                        "kind": "ws",
                        "required": true
                    }));
                    planned.push(PlannedWorker::DynamicWs {
                        origin: origin.clone(),
                        spec: ws_spec.clone(),
                        host: ws_host,
                        ws_idx,
                        h_idx,
                        primary_stream_id,
                        symbol_bus: Arc::clone(&symbol_bus),
                    });
                    continue;
                }

                let shards = ws_spec.shards.max(1);
                for shard_idx in 0..shards {
                    let primary_stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
                    declared_streams.push(serde_json::json!({
                        "stream_id": primary_stream_id,
                        "origin": origin,
                        "channel": ws_spec.channel,
                        "kind": "ws",
                        "required": true
                    }));
                    planned.push(PlannedWorker::ShardedWs {
                        origin: origin.clone(),
                        spec: ws_spec.clone(),
                        host: ws_host.clone(),
                        ws_idx,
                        h_idx,
                        shard_idx,
                        shards,
                        primary_stream_id,
                        symbol_bus: Arc::clone(&symbol_bus),
                    });
                }
            }
        }

        // The snapshot, position roster and all dependent walks must
        // share one ordered cycle. A refresh on another lane can otherwise
        // supersede the snapshot before its last page arrives. Other live
        // requests, market data and archive walks stay independent.
        let cycle=cycles.get(&origin);
        let mut keeper_eps=Vec::new();
        let mut lifecycle_eps = Vec::new();
        let mut live_eps = Vec::new();
        let mut backfill_eps = Vec::new();
        for ep in &manifest.rest_endpoints {
            if feeds::linked(ep) {
                continue;
            }
            if let Some(i)=cycle.and_then(|v|v.iter().position(|ch|ch==&ep.channel)) {
                keeper_eps.push((i,ep.clone()));
                continue;
            }
            if ep.key_query.as_ref().is_some_and(|q| q.lifecycle.is_some()) {
                lifecycle_eps.push(ep.clone());
                continue;
            }
            match ep.priority {
                view::FeedPriority::LiveDiscovery => live_eps.push(ep.clone()),
                view::FeedPriority::HistoryBackfill => backfill_eps.push(ep.clone()),
            }
        }
        keeper_eps.sort_by_key(|(i,_)|*i);
        let ordered=keeper_eps.into_iter().map(|(_,ep)|ep).collect();
        // Leading single-shot metadata/fee/account-tier endpoints on the `live` lane complete
        // before sibling WS book streams and child market lookups start so books never enter
        // `decide` ahead of their governing fee schedules or account tiers.
        let live_prerequisites = feeds::leading_prerequisite_count(&live_eps);
        if live_prerequisites > 0 {
            symbol_bus.arm_bootstrap();
        }
        for (lane_name, lane_eps, bootstrap_prerequisites, keeper_lane) in [
            ("live", live_eps, live_prerequisites, false),
            ("backfill", backfill_eps, 0, false),
            ("keeper", ordered, 0, true),
            ("lifecycle", lifecycle_eps, 0, false),
            ("linked", symbol_bus.linked_endpoints().to_vec(), 0, false),
        ] {
            if lane_eps.is_empty() {
                continue;
            }
            let rest_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
            let mut lane_mf = manifest.clone();
            lane_mf.rest_endpoints = lane_eps;
            declared_streams.push(serde_json::json!({
                "stream_id": rest_stream,
                "origin": origin,
                "channel": format!("rest/{lane_name}"),
                "kind": "rest",
                // A declaration-driven worker has no request before its first nomination.
                "required": lane_mf.rest_endpoints.iter().any(|ep| ep.key_query.is_none())
            }));
            planned.push(PlannedWorker::RestLane {
                origin: origin.clone(),
                lane_name,
                stream_id: rest_stream,
                manifest: lane_mf,
                symbol_bus: Arc::clone(&symbol_bus),
                bootstrap_prerequisites,
                keeper_lane,
            });
        }

        // 3. Plan declared stateful brokerage session worker when configured (required once
        //    connected so live TWS sessions are verified without deadlocking when local gateway
        //    is offline).
        if let (Some(bs_spec), Some(tws)) = (manifest.brokerage_session.clone(), config.tws.clone())
        {
            let primary_stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
            declared_streams.push(serde_json::json!({
                "stream_id": primary_stream_id,
                "origin": origin,
                "channel": bs_spec.channel,
                "kind": "brokerage",
                "required": false
            }));
            planned.push(PlannedWorker::Brokerage {
                origin: origin.clone(),
                spec: bs_spec,
                primary_stream_id,
                tws,
            });
        }

        // 4. Plan declared external governing-document archive roots (`s3_list_v2` / `html_index`).
        for root_spec in &manifest.governing_roots {
            let root_stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
            declared_streams.push(serde_json::json!({
                "stream_id": root_stream_id,
                "origin": origin,
                "channel": codec::sources::GOVERNING_ROOT_CHANNEL,
                "kind": "governing_root",
                "required": true
            }));
            planned.push(PlannedWorker::GoverningRoot {
                origin: origin.clone(),
                spec: root_spec.clone(),
                poll_interval_secs: manifest.poll_interval_secs,
                stream_id: root_stream_id,
            });
        }

        // 5. Plan declared NTP servers: the run's clock grounding.
        for server in &manifest.ntp_servers {
            let ntp_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
            declared_streams.push(serde_json::json!({
                "stream_id": ntp_stream,
                "origin": origin,
                "channel": server.channel,
                "kind": "ntp",
                "required": true
            }));
            planned.push(PlannedWorker::Ntp {
                origin: origin.clone(),
                server: server.clone(),
                poll_interval_secs: manifest.poll_interval_secs,
                stream_id: ntp_stream,
            });
        }
    }


    if !declared_streams.is_empty() {
        let payload = serde_json::json!({ "streams": declared_streams })
            .to_string()
            .into_bytes();
        if let Err(err) = writer.append_with_class(
            Record::Frame {
                stream_id: 0,
                origin: "capture".to_owned(),
                channel: "runtime/streams".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 0,
                payload,
            },
            StorageClass::Custody,
        ) {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                &writer,
                format!("append runtime/streams declaration: {err}"),
            ));
        }
    }

    if !book_buses.is_empty() {
        let (send, receive) = std::sync::mpsc::channel();
        let stopping = stop.clone();
        let finish = send.clone();
        stop.on_stop(move || { let _ = finish.send(None); });
        let feed = feeds::DemandFeed { tx: send, recorded: tape_sink.recorded() };
        if custody_ledger.demand.set(feed).is_err() {
            return Err(cleanup_on_startup_error(
                handles, &stop, tape_sink, &writer, "a second RFQ demand reader".to_owned(),
            ));
        }
        match thread::Builder::new().name("rfq-books".to_owned())
            .spawn(move || feeds::Demand::run(receive, book_buses, stopping))
        {
            Ok(handle) => handles.push(handle),
            Err(error) => return Err(cleanup_on_startup_error(
                handles, &stop, tape_sink, &writer, format!("start RFQ discovery: {error}"),
            )),
        }
    }

    let catalog = Arc::new(feeds::details::Catalog::default());
    for worker in planned {
        match worker {
            PlannedWorker::DynamicWs {
                origin,
                spec,
                host,
                ws_idx,
                h_idx,
                primary_stream_id,
                symbol_bus,
            } => {
                let (poll, wake) = match WakeablePoll::new() {
                    Ok(pair) => pair,
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("{origin} ws pool wake pipe: {err}"),
                        ))
                    }
                };
                symbol_bus.register_wake(wake.clone());
                let orig = origin.clone();
                let alloc = Arc::clone(&stream_alloc);
                let sink = Arc::clone(&tape_sink);
                let c = Arc::clone(&config.credentials);
                let t = Arc::clone(&config.trust);
                let gq = Arc::clone(&governing_queue);
                let gov = Arc::clone(&rate_governor);
                let s = stop.clone();
                match thread::Builder::new()
                    .name(format!("{origin}-wspool-{ws_idx}-{h_idx}"))
                    .spawn(move || {
                        feeds::run_dynamic_ws_pool(
                            orig,
                            spec,
                            host,
                            Some(primary_stream_id),
                            alloc,
                            sink,
                            c,
                            t,
                            symbol_bus,
                            gq,
                            gov,
                            poll,
                            wake,
                            s,
                        )
                    }) {
                    Ok(jh) => handles.push(jh),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("spawn {origin}-wspool-{ws_idx}-{h_idx}: {err}"),
                        ))
                    }
                }
            }
            PlannedWorker::ShardedWs {
                origin,
                spec,
                host,
                ws_idx,
                h_idx,
                shard_idx,
                shards,
                primary_stream_id,
                symbol_bus,
            } => {
                let (poll, wake) = match WakeablePoll::new() {
                    Ok(pair) => pair,
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("{origin} ws wake pipe: {err}"),
                        ))
                    }
                };
                if spec.uses_discovered_symbols {
                    symbol_bus.register_wake(wake.clone());
                }
                let orig = origin.clone();
                let alloc = Arc::clone(&stream_alloc);
                let sink = Arc::clone(&tape_sink);
                let c = Arc::clone(&config.credentials);
                let t = Arc::clone(&config.trust);
                let gq = Arc::clone(&governing_queue);
                let gov = Arc::clone(&rate_governor);
                let s = stop.clone();
                match thread::Builder::new()
                    .name(format!("{origin}-ws-{ws_idx}-{h_idx}-{shard_idx}"))
                    .spawn(move || {
                        feeds::run_sharded_ws_worker(
                            orig,
                            spec,
                            host,
                            feeds::WsSlotAssignment::HashShard {
                                shard_idx,
                                shard_count: shards,
                            },
                            Some(primary_stream_id),
                            alloc,
                            sink,
                            c,
                            t,
                            symbol_bus,
                            gq,
                            gov,
                            poll,
                            wake,
                            s,
                        )
                    }) {
                    Ok(jh) => handles.push(jh),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("spawn {origin}-ws-{ws_idx}-{h_idx}-{shard_idx}: {err}"),
                        ))
                    }
                }
            }
            PlannedWorker::RestLane {
                origin,
                lane_name,
                stream_id,
                manifest,
                symbol_bus,
                bootstrap_prerequisites,
                keeper_lane,
            } => {
                let orig = origin.clone();
                let host_ov = host_overrides.get(&origin).cloned();
                let details = Arc::clone(&catalog);
                let sink = Arc::clone(&tape_sink);
                let c = Arc::clone(&config.credentials);
                let t = Arc::clone(&config.trust);
                let gov = Arc::clone(&rate_governor);
                let gq = Arc::clone(&governing_queue);
                let s = stop.clone();
                match thread::Builder::new()
                    .name(format!("{origin}-rest-{lane_name}"))
                    .spawn(move || {
                        feeds::run_rest_manifest_poller(
                            orig, stream_id, manifest, host_ov, sink, c, t, symbol_bus,
                            bootstrap_prerequisites, keeper_lane, gov, gq, details, s,
                        )
                    }) {
                    Ok(jh) => handles.push(jh),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("spawn {origin}-rest-{lane_name}: {err}"),
                        ))
                    }
                }
            }
            PlannedWorker::Brokerage {
                origin,
                spec,
                primary_stream_id,
                tws,
            } => {
                let orig = origin.clone();
                let alloc = Arc::clone(&stream_alloc);
                let sink = Arc::clone(&tape_sink);
                let gov = Arc::clone(&rate_governor);
                let details = Arc::clone(&catalog);
                let s = stop.clone();
                match thread::Builder::new()
                    .name(format!("{origin}-session"))
                    .spawn(move || {
                        feeds::run_brokerage_session_worker(
                            orig,
                            spec,
                            Some(primary_stream_id),
                            alloc,
                            details,
                            tws,
                            sink,
                            gov,
                            s,
                        )
                    }) {
                    Ok(jh) => handles.push(jh),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("spawn {origin}-session: {err}"),
                        ))
                    }
                }
                if origin == "ibkr" {
                    if let (Ok(tok), Ok(qid)) = (
                        std::env::var("IBKR_FLEX_TOKEN"),
                        std::env::var("IBKR_FLEX_QUERY_ID"),
                    ) {
                        if !tok.trim().is_empty() && !qid.trim().is_empty() {
                            let flex_sid = stream_alloc.fetch_add(1, Ordering::Relaxed);
                            let orig_flex = origin.clone();
                            let sink_flex = Arc::clone(&tape_sink);
                            let trust_flex = Arc::clone(&config.trust);
                            let gov_flex = Arc::clone(&rate_governor);
                            let stop_flex = stop.clone();
                            if let Ok(jh) = thread::Builder::new()
                                .name("ibkr-flex".to_owned())
                                .spawn(move || {
                                    feeds::run_ibkr_flex_worker(
                                        orig_flex,
                                        flex_sid,
                                        tok.trim().to_owned(),
                                        qid.trim().to_owned(),
                                        sink_flex,
                                        trust_flex,
                                        gov_flex,
                                        stop_flex,
                                    )
                                })
                            {
                                handles.push(jh);
                            }
                        }
                    }
                }
            }
            PlannedWorker::GoverningRoot {
                origin,
                spec,
                poll_interval_secs,
                stream_id,
            } => {
                let thread_name = format!("{origin}-govroot-{}", spec.name);
                let orig = origin.clone();
                let q = Arc::clone(&governing_queue);
                let w = Arc::clone(&writer);
                let gov = Arc::clone(&rate_governor);
                let t = Arc::clone(&config.trust);
                let uc = Arc::clone(&governing_cache);
                let s = stop.clone();
                match thread::Builder::new().name(thread_name.clone()).spawn(move || {
                    governing::run_governing_root_worker(
                        orig,
                        stream_id,
                        gov_stream_id,
                        spec,
                        poll_interval_secs,
                        q,
                        w,
                        gov,
                        t,
                        uc,
                        s,
                    );
                }) {
                    Ok(h) => handles.push(h),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("spawn {thread_name}: {err}"),
                        ))
                    }
                }
            }
            PlannedWorker::Ntp {
                origin,
                server,
                poll_interval_secs,
                stream_id,
            } => {
                let sink = Arc::clone(&tape_sink);
                let s = stop.clone();
                match thread::Builder::new()
                    .name("ntp".to_owned())
                    .spawn(move || {
                        feeds::run_ntp(origin, server, poll_interval_secs, stream_id, sink, s)
                    })
                {
                    Ok(h) => handles.push(h),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            &writer,
                            format!("spawn ntp: {err}"),
                        ))
                    }
                }
            }
        }
    }

    // Watchdog loop on main thread: checks stop file every 25ms, disk floor every 2s, and emits
    // permanent `B3` lock-free latency histograms immediately as each origin's first socket states
    // a kernel `tcp_rtt` (coalesced across rapid startup connections), plus periodic reports at
    // 10s, 20s, and every 60s thereafter. This eliminates the cold-start latency blindfold so
    // `decide` has live measured `tcp_rtt` within milliseconds of feed startup.
    let mut last_disk_check: Option<Instant> = None;
    // classified(measured_machine): coalesce rapid initial socket handshakes into one early latency frame
    const INITIAL_ROUTE_COALESCE_MS: u64 = 200;
    let mut initial_route_seen_at: Option<Instant> = None;
    // classified(measured_machine): first periodic latency report 10 s after startup, then 20 s and every 60 s
    let mut next_latency_emit = Instant::now() + Duration::from_secs(10);
    let mut latency_reports: u32 = 0;
    let mut statvfs_errors: u32 = 0;
    while !stop.is_stopped() {
        if let Some(path) = &config.stop_file {
            if path.exists() {
                stop.trigger("stop_file");
                break;
            }
        }
        // How far the disk is behind the sequencer, in the time between the stamps of the last
        // receipt sequenced and the last written: sampled here on each pass, reported with the
        // other series. A slow disk shows as this series growing, never as a refused receipt.
        if let Some(lag) = writer.archive_lag() {
            latency_registry.record_ns("tape", "sequence_to_archive", lag.ns);
        }
        let now = Instant::now();
        let periodic_due = now >= next_latency_emit;
        let initial_due = if latency_registry.has_pending_initial_route() {
            let first = *initial_route_seen_at.get_or_insert(now);
            now.checked_duration_since(first)
                .is_some_and(|d| d >= Duration::from_millis(INITIAL_ROUTE_COALESCE_MS))
        } else {
            initial_route_seen_at = None;
            false
        };
        if periodic_due || initial_due {
            if periodic_due {
                latency_reports = latency_reports.wrapping_add(1);
                // classified(measured_machine): two reports 10 s apart at a start, then one a minute as before
                let early = latency_reports < 2;
                // classified(measured_machine): 10 s between the early reports, 60 s after them
                next_latency_emit = now + Duration::from_secs(if early { 10 } else { 60 });
            }
            if initial_due {
                initial_route_seen_at = None;
            }
            if let Some(payload) = latency_registry.drain_report_json() {
                let _ = tape_sink.enqueue(
                    clock::now(),
                    Record::Frame {
                        stream_id: 0,
                        origin: "capture".to_owned(),
                        channel: "runtime/latency".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload,
                    },
                    StorageClass::Custody,
                );
            }
        }
        let check_disk = match last_disk_check {
            None => true,
            Some(prev) => prev.elapsed() >= Duration::from_secs(2),
        };
        if check_disk {
            last_disk_check = Some(Instant::now());
            // No segment is pruned here yet. A restarted capture rebuilds its one fold from
            // the tape's first record (`applier::follow`), so every local file is still read.
            // `TapeWriter::prune_archived` removes receipted segments below a floor; the floor
            // is the cut a restart resumes from, once a restart resumes from anything later.
            match available_bytes(&config.directory) {
                Ok(free) => {
                    statvfs_errors = 0;
                    if free < config.disk_floor_bytes {
                        stop.trigger("disk_floor");
                        break;
                    }
                }
                Err(err) => {
                    statvfs_errors += 1;
                    eprintln!("capture: disk space check error ({statvfs_errors}/3): {err}");
                    if statvfs_errors >= 3 {
                        stop.trigger("statvfs_error");
                        break;
                    }
                }
            }
        }
        stop.sleep_interruptible(Duration::from_millis(25));
    }

    // What the close waits on, phase by phase, so a close that takes long says where: each
    // thread as it is joined, the disk taking what the feeds left, the tape's close, and the fold
    // finishing its last staged receipt. Every time is since the stop was seen.
    let stopping = Instant::now();
    let mut joined = Vec::with_capacity(handles.len());
    for h in handles {
        let name = match h.thread().name() {
            Some(name) => name.to_owned(),
            None => format!("{:?}", h.thread().id()),
        };
        let _ = h.join();
        joined.push((stopping.elapsed(), name));
    }
    joined.sort_by_key(|(at, _)| std::cmp::Reverse(*at));
    eprintln!(
        "capture: closing: threads joined at {}",
        joined
            .iter()
            .map(|(at, name)| format!("{name} {}ms", at.as_millis()))
            .collect::<Vec<_>>()
            .join(", ")
    );
    // With acquisition stopped, the writer's close orders the archive drain.
    drop(tape_sink);
    if let Some(payload) = latency_registry.drain_report_json() {
        let _ = writer.append_with_class(
            Record::Frame {
                stream_id: 0,
                origin: "capture".to_owned(),
                channel: "runtime/latency".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload,
            },
            StorageClass::Custody,
        );
    }

    let reason = match stop.reason() {
        Some(r) => r,
        None => "stopped".to_owned(),
    };
    writer
        .close(&reason)
        .map_err(|err| format!("close tape: {err}"))?;
    eprintln!(
        "capture: closing: tape closed at {}ms",
        stopping.elapsed().as_millis()
    );
    // Closing wakes any tap still waiting for a live receipt.
    custody_thread.join().map_err(|_| "custody fold panicked".to_owned())?;
    catalog_thread.join().map_err(|_| "catalog fold panicked".to_owned())?;
    eprintln!(
        "capture: closing: folds stopped at {}ms",
        stopping.elapsed().as_millis()
    );
    Ok(reason)
}

#[cfg(test)]
mod receipt_stamp_tests {
    use super::*;

    #[test]
    fn frames_from_one_kernel_arrival_share_time_but_each_measures_its_wait() {
        // 0757Z IBKR stream 21, Position 331 and PositionEnd 333.
        let wall_ns = 1_797_321_426_667_370_733;
        let row = clock::Stamp { wall_ns, monotonic_ns: 26_260_036_373_422 };
        let end = clock::Stamp { wall_ns, monotonic_ns: 26_260_036_373_359 };
        let drain = |s: clock::Stamp, delay| clock::Stamp {
            wall_ns: s.wall_ns + delay,
            monotonic_ns: s.monotonic_ns + delay,
        };
        let mut stream = ArrivalClock::default();
        assert_eq!(stream.project(drain(row, 100), Some(wall_ns)), (row, Some(100)));
        assert_eq!(stream.project(drain(end, 800), Some(wall_ns)), (row, Some(800)));
        let mut other = ArrivalClock::default();
        assert_eq!(other.project(drain(end, 800), Some(wall_ns)), (end, Some(800)));
        // A different kernel reading can genuinely precede the row.
        let earlier = stream.project(drain(end, 800), Some(wall_ns - 1)).0;
        assert!(earlier.monotonic_ns < row.monotonic_ns);
        assert_eq!(stream.project(end, None), (end, None));
        assert_eq!(stream.project(drain(end, 800), Some(wall_ns)), (end, Some(800)));
    }

    #[test]
    fn a_receipt_is_stamped_when_the_kernel_received_it_and_its_wait_is_stated_beside() {
        let drained = clock::Stamp {
            wall_ns: 1_797_000_000_030_000_000,
            monotonic_ns: 5_000_000_000,
        };
        // The kernel received the bytes 30 ms before this thread drained them.
        let arrived = drained.wall_ns - 30_000_000;
        assert_eq!(
            receipt_stamp(drained, Some(arrived)),
            (
                clock::Stamp {
                    wall_ns: arrived,
                    monotonic_ns: 4_970_000_000,
                },
                Some(30_000_000)
            )
        );
        // No kernel time: the drain's reading is all there is, and no wait is claimed.
        assert_eq!(receipt_stamp(drained, None), (drained, None));
        // A wall clock stepped back after the kernel's reading: the kernel's reading stands,
        // and no wait is made up from two readings that do not bracket one.
        let later = drained.wall_ns + 1;
        assert_eq!(
            receipt_stamp(drained, Some(later)),
            (
                clock::Stamp {
                    wall_ns: later,
                    monotonic_ns: drained.monotonic_ns,
                },
                None
            )
        );
    }
}

#[cfg(test)]
mod nofile_tests {
    use super::raise_nofile_limit;

    #[test]
    fn raise_nofile_limit_exceeds_legacy_256_floor() {
        let soft = raise_nofile_limit();
        assert!(
            soft >= 1024,
            "expected RLIMIT_NOFILE soft limit >= 1024 for multi-venue capture, got {soft}"
        );
    }
}

#[cfg(test)]
mod page_news_tests {
    use super::*;
    use tape::store::TapeConfig;

    fn scratch(label: &str) -> PathBuf {
        std::env::temp_dir().join(format!("sa-cap-page-news-{label}-{}", std::process::id()))
    }

    /// A Kalshi REST markets page as the venue sent it, and the same page with one market's
    /// declaration changed.
    fn pages() -> (Vec<u8>, Vec<u8>) {
        let fixture: serde_json::Value =
            serde_json::from_str(include_str!("../../../rows/evidence/fixtures/kalshi/rest_market_catalog.json")).unwrap();
        let page = fixture["payload"].clone();
        let mut changed = page.clone();
        let title = changed["markets"][0]["title"].as_str().unwrap().to_owned();
        changed["markets"][0]["title"] = serde_json::Value::String(format!("{title} (amended)"));
        (serde_json::to_vec(&page).unwrap(), serde_json::to_vec(&changed).unwrap())
    }

    #[test]
    fn restored_listing_knowledge_does_not_suppress_a_new_walk_or_race_new_pages() {
        let codecs = codec::declared().unwrap();
        let (page, _) = pages();
        let events = codecs.decode("kalshi", "rest/markets", "", 1, &page).unwrap();
        let mut catalog = view::Folded::default();
        let mut listings = Vec::new();
        for event in &events {
            let view::Event::ListingDeclared { listing, .. } = event else { continue };
            listings.push(listing.clone());
            if listings.len() == 1 {
                catalog.apply(0, view::Stamp { wall_ns: 0, monotonic_ns: 0 }, event);
            }
        }
        let first = listings.first().expect("recorded listing");
        let mut pending = Recorded::default();
        let endpoint: Endpoint = ("kalshi".into(), "rest/markets".into(), String::new());
        let declarations = feeds::page_declarations(&codecs, "kalshi", "rest/markets", "", 1, &page).unwrap();
        let others: Vec<_> = declarations.iter().filter(|(key, _)| catalog.last_declared(key).is_none())
            .cloned().collect();
        assert!(listings.len() > 1, "the later page adds a second native contract");
        assert!(pending.note(endpoint.clone(), others));
        assert!(!pending.holds_listing(first));
        let recorded = Mutex::new(pending);
        Recorded::seed(&recorded, &catalog);
        let mut acquired = recorded.lock().unwrap();
        assert!(listings.iter().all(|listing| acquired.holds_listing(listing)));
        assert!(acquired.note(endpoint.clone(), declarations.clone()));
        assert!(!acquired.note(endpoint, declarations));
    }

    /// What a catalog endpoint records depends only on what this run has recorded from it: no
    /// fold exists here. A page is news the first time, not when restated, news again when one
    /// declaration differs from what the endpoint last recorded (including a change back), and
    /// always news where it cannot be judged. Each endpoint keeps its own record.
    #[test]
    fn a_page_is_news_exactly_when_it_differs_from_what_its_endpoint_last_recorded() {
        let dir = scratch("dedup");
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).unwrap());
        let codecs = codec::declared().unwrap();
        let stop = StopSignal::new();
        let sink = AsyncTapeSink::attach(
            Arc::clone(&writer),
            Arc::new(latency::LatencyRegistry::new()),
            None,
            intake::guards::GuardBook::new().0,
            Arc::clone(&codecs),
            stop.clone(),
        )
        .unwrap();
        let (page, changed) = pages();
        let judged = feeds::page_declarations(&codecs, "kalshi", "rest/markets", "", 1, &page).unwrap();
        assert!(!judged.is_empty(), "the page states declarations, so the rule is exercised");
        let news = |body: &[u8], account: &str| sink.page_is_news("kalshi", "rest/markets", account, 1, body);

        assert!(news(&page, ""), "first time this endpoint records these declarations");
        assert!(!news(&page, ""), "a restatement of what the endpoint last recorded");
        assert!(news(&changed, ""), "one declaration differs");
        assert!(!news(&changed, ""), "the changed page restated");
        assert!(news(&page, ""), "a change back differs from what the endpoint last recorded");
        assert!(news(&page, "another"), "another endpoint keeps its own record");
        assert!(news(b"not a page", ""), "a page that cannot be judged is recorded");
        assert!(!news(&page, ""), "an unjudgeable page changes nothing recorded");

        // Every listing the recorded page declares is one acquisition holds, by the same entity
        // `view::Event::declares` states; one it never recorded is not.
        let listings: Vec<exact::name::Agreement> = codecs
            .decode("kalshi", "rest/markets", "", 1, &page)
            .unwrap()
            .into_iter()
            .filter_map(|event| {
                let view::Event::ListingDeclared { listing, .. } = event else { return None };
                Some(listing)
            })
            .collect();
        assert!(!listings.is_empty(), "the page declares listings");
        let recorded = sink.recorded();
        let recorded = recorded.lock().unwrap();
        assert!(listings.iter().all(|listing| recorded.holds_listing(listing)));
        let elsewhere = exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi", b"NOT-RECORDED"));
        assert!(!recorded.holds_listing(&elsewhere));
        drop(recorded);

        stop.trigger("test done");
        let _ = writer.close("test done");
        let _ = fs::remove_dir_all(&dir);
    }
}
