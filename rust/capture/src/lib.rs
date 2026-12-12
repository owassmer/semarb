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
//!   be sent. With `--word PATH`, `--retain-segments` is strictly refused so cumulative exposure
//!   history is never discarded, and every order must pass tape-replayed exact buying-power,
//!   worst-case loss room, endpoint allowlist, unique `client_order_id`, pre-write monotonic
//!   deadline, and `F_FULLFSYNC` `Record::OrderIntent` write-ahead logging before touching the wire.

pub mod decisions;
pub mod feeds;
pub mod governing;
pub mod governor;
pub mod latency;
pub mod liquidity;
pub mod orders;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{self, SyncSender};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use rustix::fs::statvfs;
use rustix::process::{getrlimit, setrlimit, Resource, Rlimit};
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter, DEFAULT_ROLLING_SEGMENT_BYTES, DEFAULT_SEGMENT_BYTES};
use view::{FeedManifestSpec, VenueTermRule, WsAuthMode, WsSubscribeGrammar};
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

    /// Signal stop and immediately call `shut()` on every live socket and `wake()` on every poll.
    pub fn trigger(&self, reason: &str) {
        {
            let mut r = self.inner.reason.lock().expect("reason lock");
            if r.is_none() {
                *r = Some(reason.to_owned());
            }
        }
        self.inner.stopped.store(true, Ordering::Release);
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
    }

    /// Sleep up to `duration`, waking within 50ms if `trigger()` is called.
    pub fn sleep_interruptible(&self, duration: Duration) {
        let deadline = Instant::now() + duration;
        while !self.is_stopped() {
            let now = Instant::now();
            if now >= deadline {
                break;
            }
            let step = match deadline.checked_duration_since(now) {
                Some(rem) => rem.min(Duration::from_millis(50)),
                None => break,
            };
            thread::sleep(step);
        }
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
    pub retain_closed_segments: Option<usize>,
    pub archive_dir: Option<PathBuf>,
    pub blob_dir: Option<PathBuf>,
    pub word_path: Option<PathBuf>,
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

fn current_exe_sha256() -> [u8; 32] {
    match std::env::current_exe().and_then(fs::read) {
        Ok(bytes) => sha256(&bytes),
        Err(_) => [0u8; 32],
    }
}

/// Bounded non-blocking-hot-path asynchronous tape sink decoupling socket readers from zstd
/// compression, disk I/O, segment rotation, archival, and `fsync` (`B3` / Foundation `0/A`).
///
/// Feed threads stamp `clock::now()` immediately upon wire receipt and enqueue into a `65,536`-slot
/// bounded channel; one dedicated `tape-writer` thread drains up to `512` frames per batch into
/// [`TapeWriter::append_batch_stamped`]. On clean stop, all feed workers join before the sender
/// drops, guaranteeing 100% flush of buffered records with zero drops.
pub struct AsyncTapeSink {
    /// `(stamp, enqueue_monotonic_ns, record, fixed_class_or_none_to_classify_on_writer)`.
    tx: SyncSender<(clock::Stamp, u64, Record, Option<StorageClass>)>,
    latency: Arc<latency::LatencyRegistry>,
}

const ASYNC_TAPE_CAPACITY: usize = 262_144;
const ASYNC_TAPE_MAX_BATCH: usize = 2048;

fn resolve_storage_class(record: &Record, fixed: Option<StorageClass>) -> StorageClass {
    if let Some(class) = fixed {
        return class;
    }
    match record {
        Record::Frame {
            origin,
            channel,
            account,
            direction: Direction::In,
            kind,
            payload,
            ..
        } if codec::frame_is_rolling_market_data(origin, channel, account, *kind, payload) => {
            StorageClass::Rolling
        }
        Record::Began { .. }
        | Record::Stopped { .. }
        | Record::Word { .. }
        | Record::OrderIntent { .. }
        | Record::OrderOutcome { .. }
        | Record::Forecast { .. }
        | Record::EconomicDecision { .. }
        | Record::Frame { .. } => StorageClass::Permanent,
    }
}

impl AsyncTapeSink {
    pub fn spawn(
        writer: Arc<TapeWriter>,
        latency: Arc<latency::LatencyRegistry>,
        stop: StopSignal,
    ) -> Result<(Arc<Self>, JoinHandle<()>), String> {
        let (tx, rx) = mpsc::sync_channel::<(clock::Stamp, u64, Record, Option<StorageClass>)>(
            ASYNC_TAPE_CAPACITY,
        );
        let writer_latency = Arc::clone(&latency);
        let jh = thread::Builder::new()
            .name("tape-writer".to_owned())
            .spawn(move || {
                let mut batch: Vec<(clock::Stamp, Record, StorageClass)> =
                    Vec::with_capacity(ASYNC_TAPE_MAX_BATCH);
                let mut queue_marks: Vec<(String, u64)> =
                    Vec::with_capacity(ASYNC_TAPE_MAX_BATCH);
                let mut market_unflushed = false;
                loop {
                    let first = if market_unflushed {
                        match rx.recv_timeout(Duration::from_millis(250)) {
                            Ok(item) => item,
                            Err(mpsc::RecvTimeoutError::Timeout) => {
                                let t_flush = clock::now().monotonic_ns;
                                if let Err(err) = writer.flush() {
                                    eprintln!("capture: fatal tape flush error: {err}");
                                    stop.trigger("tape_write_error");
                                    break;
                                }
                                if let Some(dt) = clock::now().monotonic_ns.checked_sub(t_flush) {
                                    writer_latency.record_ns("tape", "flush_rotate", dt);
                                }
                                market_unflushed = false;
                                continue;
                            }
                            Err(mpsc::RecvTimeoutError::Disconnected) => break,
                        }
                    } else {
                        match rx.recv() {
                            Ok(item) => item,
                            Err(mpsc::RecvError) => break,
                        }
                    };
                    queue_marks.clear();
                    let push_item = |item: (clock::Stamp, u64, Record, Option<StorageClass>),
                                     batch: &mut Vec<(clock::Stamp, Record, StorageClass)>,
                                     queue_marks: &mut Vec<(String, u64)>,
                                     market_unflushed: &mut bool| {
                        let (stamp, enq_mono, rec, fixed_class) = item;
                        let class = resolve_storage_class(&rec, fixed_class);
                        if class == StorageClass::Rolling {
                            *market_unflushed = true;
                        }
                        if let Record::Frame {
                            ref origin,
                            direction: Direction::In,
                            ..
                        } = rec
                        {
                            if origin != "capture" {
                                queue_marks.push((origin.clone(), enq_mono));
                            }
                        }
                        batch.push((stamp, rec, class));
                    };
                    push_item(first, &mut batch, &mut queue_marks, &mut market_unflushed);
                    while batch.len() < ASYNC_TAPE_MAX_BATCH {
                        match rx.try_recv() {
                            Ok(item) => {
                                push_item(
                                    item,
                                    &mut batch,
                                    &mut queue_marks,
                                    &mut market_unflushed,
                                );
                            }
                            Err(mpsc::TryRecvError::Empty | mpsc::TryRecvError::Disconnected) => {
                                break;
                            }
                        }
                    }
                    let dequeued_mono = clock::now().monotonic_ns;
                    for (origin, enq_mono) in queue_marks.drain(..) {
                        if let Some(q_ns) = dequeued_mono.checked_sub(enq_mono) {
                            writer_latency.record_ns(&origin, "enqueue_to_dequeue", q_ns);
                        }
                    }
                    let drained = std::mem::take(&mut batch);
                    if let Err(err) = writer.append_batch_stamped(drained) {
                        eprintln!("capture: fatal tape write error: {err}");
                        stop.trigger("tape_write_error");
                        break;
                    }
                    if let Some(svc_ns) = clock::now().monotonic_ns.checked_sub(dequeued_mono) {
                        writer_latency.record_ns("tape", "writer_service", svc_ns);
                    }
                    batch.reserve(ASYNC_TAPE_MAX_BATCH);
                }
            })
            .map_err(|err| format!("spawn tape-writer: {err}"))?;
        Ok((Arc::new(Self { tx, latency }), jh))
    }

    /// Enqueue a pre-stamped record with an explicit [`StorageClass`] onto `tape-writer`,
    /// recording exact pre-queue `wire_to_enqueue` latency separately from queueing and disk I/O.
    pub fn enqueue(&self, stamp: clock::Stamp, record: Record, class: StorageClass) -> bool {
        self.enqueue_opt(stamp, record, Some(class))
    }

    /// Enqueue a pre-stamped inbound record and offload `frame_is_rolling_market_data` storage
    /// classification onto the `tape-writer` thread so socket readers stay in the single-digit
    /// microsecond `wire_to_enqueue` regime (`B3`). Pass `allow_rolling = false` to pin permanent.
    pub fn enqueue_classify(
        &self,
        stamp: clock::Stamp,
        record: Record,
        allow_rolling: bool,
    ) -> bool {
        let fixed = if allow_rolling {
            None
        } else {
            Some(StorageClass::Permanent)
        };
        self.enqueue_opt(stamp, record, fixed)
    }

    fn enqueue_opt(
        &self,
        stamp: clock::Stamp,
        record: Record,
        class: Option<StorageClass>,
    ) -> bool {
        let enq_mono = clock::now().monotonic_ns;
        if let Record::Frame {
            ref origin,
            direction: Direction::In,
            ..
        } = record
        {
            if origin != "capture" {
                if let Some(dt) = enq_mono.checked_sub(stamp.monotonic_ns) {
                    self.latency.record_ns(origin, "wire_to_enqueue", dt);
                }
            }
        }
        self.tx.send((stamp, enq_mono, record, class)).is_ok()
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
    sink_handle: JoinHandle<()>,
    writer: &TapeWriter,
    err: String,
) -> String {
    stop.trigger("startup_error");
    for h in handles {
        let _ = h.join();
    }
    drop(tape_sink);
    let _ = sink_handle.join();
    let _ = writer.close("startup_error");
    err
}

/// Run the custodian until `--stop-file`, `--floor`, a write error, or an external `StopSignal`
/// triggers.
pub fn run(config: CaptureConfig, stop: StopSignal) -> Result<String, String> {
    let _ = raise_nofile_limit();

    // Hard custody invariant: a `--word` trading tape MUST retain every segment so cumulative
    // worst-case loss reserves can never be pruned away across restarts.
    if config.word_path.is_some() && config.retain_closed_segments.is_some() {
        return Err(
            "cannot combine --word with --retain-segments: trading tapes must retain full exposure history"
                .to_owned(),
        );
    }

    fs::create_dir_all(&config.directory)
        .map_err(|err| format!("create tape dir {}: {err}", config.directory.display()))?;
    let free = available_bytes(&config.directory)?;
    if free < config.disk_floor_bytes {
        return Err(format!(
            "disk floor refused startup: free {free} < floor {}",
            config.disk_floor_bytes
        ));
    }

    let tape_cfg = TapeConfig {
        max_segment_bytes: DEFAULT_SEGMENT_BYTES,
        rolling_segment_bytes: if config.enable_feeds {
            Some(DEFAULT_ROLLING_SEGMENT_BYTES)
        } else {
            None
        },
        compact_rolling: config.enable_feeds,
        retain_closed_segments: config.retain_closed_segments,
        archive_dir: config.archive_dir.clone(),
        blob_dir: config.blob_dir.clone(),
    };
    let writer = Arc::new(
        TapeWriter::open(&config.directory, tape_cfg)
            .map_err(|err| format!("open tape {}: {err}", config.directory.display()))?,
    );

    // Record the run boundary with executable digest and monotonic clock identity.
    if let Err(err) = writer.append_durable(Record::Began {
        run_id: clock::now().wall_ns,
        monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
        binary_sha256: current_exe_sha256(),
    }) {
        let _ = writer.close("began_write_error");
        return Err(format!("append Record::Began: {err}"));
    }

    let mut handles: Vec<JoinHandle<()>> = Vec::new();
    let latency_registry = Arc::new(latency::LatencyRegistry::new());
    let (tape_sink, sink_handle) = AsyncTapeSink::spawn(
        Arc::clone(&writer),
        Arc::clone(&latency_registry),
        stop.clone(),
    )?;
    let stream_alloc = Arc::new(AtomicU64::new(writer.stream_id_base()));
    let rate_governor = Arc::new(governor::RateGovernor::new());
    let mut manifests: BTreeMap<String, FeedManifestSpec> = BTreeMap::new();
    if let Some(sources_dir) = codec::terms::locate_sources_dir() {
        let bundle = match codec::provenance::load_source_bundle(&sources_dir) {
            Ok(bundle) => bundle,
            Err(error) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    sink_handle,
                    &writer,
                    format!("capture source bundle: {error}"),
                ))
            }
        };
        let _ = rate_governor.configure_from_term_events(&bundle.declarations);
        for event in &bundle.declarations {
            if let view::Event::VenueTermDeclared(term) = event {
                if let VenueTermRule::FeedManifest(manifest) = &term.rule {
                    manifests.insert(term.origin.clone(), manifest.clone());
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
                StorageClass::Permanent,
            ) {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    sink_handle,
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
                sink_handle,
                &writer,
                format!("flush source bundle: {error}"),
            ));
        }
    }

    // Dedicated immediate governing-artifact acquisition worker (isolated from L2/order hot paths).
    let (gov_poll, gov_wake) = match WakeablePoll::new() {
        Ok(pair) => pair,
        Err(err) => {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                sink_handle,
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
                    sink_handle,
                    &writer,
                    format!("spawn governing-fetcher: {err}"),
                ))
            }
        }
    }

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
                    sink_handle,
                    &writer,
                    format!("bind decision socket: {error}"),
                ))
            }
        };
    let decision_writer = Arc::clone(&writer);
    let decision_stop = stop.clone();
    match thread::Builder::new()
        .name("decision-records".to_owned())
        .spawn(move || {
            decisions::serve(decision_submissions, decision_writer, decision_stop);
        }) {
        Ok(handle) => handles.push(handle),
        Err(error) => {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                sink_handle,
                &writer,
                format!("spawn decision recorder: {error}"),
            ))
        }
    }

    // Optional money-moving `--word` order boundary (strictly disabled when word_path is None).
    if let Some(word_path) = &config.word_path {
        let word = match orders::load_word(word_path) {
            Ok(w) => w,
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    sink_handle,
                    &writer,
                    err,
                ))
            }
        };
        if let Err(err) = orders::record_word(&writer, &word) {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                sink_handle,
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
                    sink_handle,
                    &writer,
                    format!("bind submissions socket: {err}"),
                ))
            }
        };
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        let mut host_overrides = config.host_overrides.clone();
        if let Some(ref tws) = config.tws {
            for (origin, mf) in &manifests {
                if mf.brokerage_session.is_some() {
                    host_overrides
                        .entry(origin.clone())
                        .or_insert_with(|| tws.addr.clone());
                }
            }
        }
        let tws_cfg = config.tws.clone();
        let gov = Arc::clone(&rate_governor);
        match thread::Builder::new()
            .name("order-boundary".to_owned())
            .spawn(move || {
                orders::serve_order_boundary(submissions, w, c, t, host_overrides, tws_cfg, gov, s);
            }) {
            Ok(h) => handles.push(h),
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    tape_sink,
                    sink_handle,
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
            wallet_bus: Arc<feeds::WalletBus>,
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
            stream_id: u64,
        },
    }

    let mut planned: Vec<PlannedWorker> = Vec::new();
    let mut declared_streams: Vec<serde_json::Value> = Vec::new();

    // Plan every enabled origin declaratively from its loaded `FeedManifestSpec` (ZERO venue-named
    // spawn blocks!) so `runtime/streams` is recorded durably BEFORE any worker connects.
    for (origin, manifest) in manifests {
        if !enabled(&origin, manifest.brokerage_session.is_some()) {
            continue;
        }
        let symbol_bus = Arc::new(feeds::SymbolBus::new());
        let wallet_bus = Arc::new(feeds::WalletBus::new());
        let has_creds = config.credentials.get(&origin).is_some();

        // 1. Plan declared WebSocket streams (fixed or dynamically capacity-scaled pools).
        for (ws_idx, ws_spec) in manifest.ws_streams.iter().enumerate() {
            if !has_creds
                && matches!(
                    ws_spec.auth_mode,
                    WsAuthMode::RequiredHeader | WsAuthMode::RequiredPerMessageJwt
                )
            {
                continue;
            }
            let has_init = !ws_spec.global_channels.is_empty()
                || (has_creds && !ws_spec.authed_channels.is_empty());
            let has_sym = ws_spec.uses_discovered_symbols
                && match &ws_spec.grammar {
                    WsSubscribeGrammar::JsonCmdParams {
                        symbol_channels,
                        symbol_requires_auth,
                        ..
                    } => !symbol_channels.is_empty() && (!*symbol_requires_auth || has_creds),
                    WsSubscribeGrammar::NestedSubscribeObject {
                        symbol_channels, ..
                    }
                    | WsSubscribeGrammar::TypedChannelEnvelope {
                        symbol_channels, ..
                    } => !symbol_channels.is_empty(),
                };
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

        // 2. Plan dual isolated REST lanes (`LiveDiscovery` vs `HistoryBackfill`) with persistent
        //    keep-alive connections so long historical/catalog walks NEVER head-of-line block live
        //    balances, orders, series, or active market discovery.
        let mut live_eps = Vec::new();
        let mut backfill_eps = Vec::new();
        for ep in &manifest.rest_endpoints {
            if ep.auth_only && !has_creds {
                continue;
            }
            match ep.priority {
                view::FeedPriority::LiveDiscovery => live_eps.push(ep.clone()),
                view::FeedPriority::HistoryBackfill => backfill_eps.push(ep.clone()),
            }
        }
        for (lane_name, lane_eps) in [("live", live_eps), ("backfill", backfill_eps)] {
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
                "required": true
            }));
            planned.push(PlannedWorker::RestLane {
                origin: origin.clone(),
                lane_name,
                stream_id: rest_stream,
                manifest: lane_mf,
                symbol_bus: Arc::clone(&symbol_bus),
                wallet_bus: Arc::clone(&wallet_bus),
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
                "channel": "http/governing_root",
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
    }

    // Cloudflare NTPv4 clock grounding
    if enabled("cloudflare_ntp", false) {
        let ntp_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
        declared_streams.push(serde_json::json!({
            "stream_id": ntp_stream,
            "origin": "cloudflare_ntp",
            "channel": "ntp/v4",
            "kind": "ntp",
            "required": true
        }));
        planned.push(PlannedWorker::Ntp {
            stream_id: ntp_stream,
        });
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
            StorageClass::Permanent,
        ) {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                tape_sink,
                sink_handle,
                &writer,
                format!("append runtime/streams declaration: {err}"),
            ));
        }
    }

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
                            sink_handle,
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
                            sink_handle,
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
                            sink_handle,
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
                            sink_handle,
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
                wallet_bus,
            } => {
                let orig = origin.clone();
                let host_ov = host_overrides.get(&origin).cloned();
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
                            orig, stream_id, manifest, host_ov, sink, c, t, symbol_bus, wallet_bus,
                            gov, gq, s,
                        )
                    }) {
                    Ok(jh) => handles.push(jh),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            sink_handle,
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
                let s = stop.clone();
                match thread::Builder::new()
                    .name(format!("{origin}-session"))
                    .spawn(move || {
                        feeds::run_brokerage_session_worker(
                            orig,
                            spec,
                            Some(primary_stream_id),
                            alloc,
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
                            sink_handle,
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
                            sink_handle,
                            &writer,
                            format!("spawn {thread_name}: {err}"),
                        ))
                    }
                }
            }
            PlannedWorker::Ntp { stream_id } => {
                let sink = Arc::clone(&tape_sink);
                let s = stop.clone();
                match thread::Builder::new()
                    .name("cloudflare-ntp".to_owned())
                    .spawn(move || feeds::run_cloudflare_ntp(stream_id, sink, s))
                {
                    Ok(h) => handles.push(h),
                    Err(err) => {
                        return Err(cleanup_on_startup_error(
                            handles,
                            &stop,
                            tape_sink,
                            sink_handle,
                            &writer,
                            format!("spawn cloudflare-ntp: {err}"),
                        ))
                    }
                }
            }
        }
    }

    // Watchdog loop on main thread: checks stop file every 25ms, disk floor every 2s, and emits
    // permanent `B3` lock-free latency histograms every 60s.
    let mut last_disk_check: Option<Instant> = None;
    let mut last_latency_emit = Instant::now();
    let mut statvfs_errors: u32 = 0;
    while !stop.is_stopped() {
        if let Some(path) = &config.stop_file {
            if path.exists() {
                stop.trigger("stop_file");
                break;
            }
        }
        if last_latency_emit.elapsed() >= Duration::from_secs(60) {
            last_latency_emit = Instant::now();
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
                    StorageClass::Permanent,
                );
            }
        }
        let check_disk = match last_disk_check {
            None => true,
            Some(prev) => prev.elapsed() >= Duration::from_secs(2),
        };
        if check_disk {
            last_disk_check = Some(Instant::now());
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
        thread::sleep(Duration::from_millis(25));
    }

    for h in handles {
        let _ = h.join();
    }
    // Drop our sender handle AFTER every feed worker has exited so the dedicated `tape-writer`
    // thread drains 100% of remaining buffered frames cleanly before closing the tape.
    drop(tape_sink);
    let _ = sink_handle.join();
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
            StorageClass::Permanent,
        );
    }

    let reason = match stop.reason() {
        Some(r) => r,
        None => "stopped".to_owned(),
    };
    writer
        .close(&reason)
        .map_err(|err| format!("close tape: {err}"))?;
    Ok(reason)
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
