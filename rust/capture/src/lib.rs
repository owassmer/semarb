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

pub mod feeds;
pub mod governing;
pub mod governor;
pub mod orders;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use rustix::fs::statvfs;
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter};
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

fn cleanup_on_startup_error(
    handles: Vec<JoinHandle<()>>,
    stop: &StopSignal,
    writer: &TapeWriter,
    err: String,
) -> String {
    stop.trigger("startup_error");
    for h in handles {
        let _ = h.join();
    }
    let _ = writer.close("startup_error");
    err
}

/// Run the custodian until `--stop-file`, `--floor`, a write error, or an external `StopSignal`
/// triggers.
pub fn run(config: CaptureConfig, stop: StopSignal) -> Result<String, String> {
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
        max_segment_bytes: 64 * 1024 * 1024,
        retain_closed_segments: config.retain_closed_segments,
        archive_dir: config.archive_dir.clone(),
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
    let stream_alloc = Arc::new(AtomicU64::new(1));
    let rate_governor = Arc::new(governor::RateGovernor::new());
    let mut manifests: BTreeMap<String, FeedManifestSpec> = BTreeMap::new();
    if let Some(sources_dir) = codec::terms::locate_sources_dir() {
        if let Ok(entries) = fs::read_dir(&sources_dir) {
            let mut paths: Vec<PathBuf> = entries
                .filter_map(|e| match e {
                    Ok(ent) => Some(ent.path()),
                    Err(_) => None,
                })
                .filter(|p| p.extension().is_some_and(|ext| ext == "json"))
                .collect();
            paths.sort();
            let terms_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
            for path in paths {
                if let Ok(raw_bytes) = fs::read(&path) {
                    match codec::terms::decode_venue_terms(&raw_bytes) {
                        Ok(term_events) => {
                            let _ = rate_governor.configure_from_term_events(&term_events);
                            let mut file_origin: Option<String> = None;
                            for ev in &term_events {
                                if let view::Event::VenueTermDeclared(rec) = ev {
                                    if file_origin.is_none() {
                                        file_origin = Some(rec.origin.clone());
                                    }
                                    if let VenueTermRule::FeedManifest(mf) = &rec.rule {
                                        manifests.insert(rec.origin.clone(), mf.clone());
                                    }
                                }
                            }
                            if let Some(origin) = file_origin {
                                let _ = writer.append_with_class(
                                    Record::Frame {
                                        stream_id: terms_stream,
                                        origin,
                                        channel: "venue/terms".to_owned(),
                                        account: String::new(),
                                        direction: Direction::In,
                                        kind: 200,
                                        payload: raw_bytes,
                                    },
                                    StorageClass::Permanent,
                                );
                            }
                        }
                        Err(err) => {
                            eprintln!(
                                "capture: venue terms load warning ({}): {err}",
                                path.display()
                            );
                        }
                    }
                }
            }
        }
    }

    // Dedicated immediate governing-artifact acquisition worker (isolated from L2/order hot paths).
    let (gov_poll, gov_wake) = match WakeablePoll::new() {
        Ok(pair) => pair,
        Err(err) => {
            return Err(cleanup_on_startup_error(
                handles,
                &stop,
                &writer,
                format!("governing wake pipe: {err}"),
            ))
        }
    };
    let governing_queue = Arc::new(governing::GoverningQueue::new(gov_wake.clone()));
    if config.enable_feeds {
        let gov_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
        let q = Arc::clone(&governing_queue);
        let w = Arc::clone(&writer);
        let g = Arc::clone(&rate_governor);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        match thread::Builder::new()
            .name("governing-fetcher".to_owned())
            .spawn(move || {
                governing::run_governing_fetcher(gov_stream, q, w, g, t, gov_poll, gov_wake, s);
            }) {
            Ok(h) => handles.push(h),
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    &writer,
                    format!("spawn governing-fetcher: {err}"),
                ))
            }
        }
    }

    // Optional money-moving `--word` order boundary (strictly disabled when word_path is None).
    if let Some(word_path) = &config.word_path {
        let word = match orders::load_word(word_path) {
            Ok(w) => w,
            Err(err) => return Err(cleanup_on_startup_error(handles, &stop, &writer, err)),
        };
        if let Err(err) = orders::record_word(&writer, &word) {
            return Err(cleanup_on_startup_error(handles, &stop, &writer, err));
        }
        let submissions = match tape::submission::Submissions::bind(&config.directory) {
            Ok(s) => s,
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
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
                orders::serve_order_boundary(
                    submissions,
                    w,
                    c,
                    t,
                    host_overrides,
                    tws_cfg,
                    gov,
                    s,
                );
            }) {
            Ok(h) => handles.push(h),
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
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

    // Spawn every enabled origin declaratively from its loaded `FeedManifestSpec` (ZERO venue-named
    // spawn blocks!).
    for (origin, manifest) in manifests {
        if !enabled(&origin, manifest.brokerage_session.is_some()) {
            continue;
        }
        let discovered_symbols: Arc<RwLock<Vec<String>>> = Arc::new(RwLock::new(Vec::new()));
        let mut rest_ws_wakes: Vec<WakeHandle> = Vec::new();
        let has_creds = config.credentials.get(&origin).is_some();

        // 1. Spawn declared WebSocket streams (creating wake pipes first so REST wakes them).
        for ws_spec in &manifest.ws_streams {
            if !has_creds
                && matches!(
                    ws_spec.auth_mode,
                    WsAuthMode::RequiredHeader | WsAuthMode::RequiredPerMessageJwt
                )
            {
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
            let shards = ws_spec.shards.max(1);
            for (h_idx, ws_host) in hosts.into_iter().enumerate() {
                for shard_idx in 0..shards {
                    let (poll, wake) = match WakeablePoll::new() {
                        Ok(pair) => pair,
                        Err(err) => {
                            return Err(cleanup_on_startup_error(
                                handles,
                                &stop,
                                &writer,
                                format!("{origin} ws wake pipe: {err}"),
                            ))
                        }
                    };
                    if ws_spec.uses_discovered_symbols {
                        rest_ws_wakes.push(wake.clone());
                    }
                    let orig = origin.clone();
                    let sp = ws_spec.clone();
                    let h = ws_host.clone();
                    let alloc = Arc::clone(&stream_alloc);
                    let w = Arc::clone(&writer);
                    let c = Arc::clone(&config.credentials);
                    let t = Arc::clone(&config.trust);
                    let syms = Arc::clone(&discovered_symbols);
                    let s = stop.clone();
                    match thread::Builder::new()
                        .name(format!("{origin}-ws-{h_idx}-{shard_idx}"))
                        .spawn(move || {
                            feeds::run_sharded_ws_worker(
                                orig, sp, h, shard_idx, alloc, w, c, t, syms, poll, wake, s,
                            )
                        }) {
                        Ok(jh) => handles.push(jh),
                        Err(err) => {
                            return Err(cleanup_on_startup_error(
                                handles,
                                &stop,
                                &writer,
                                format!("spawn {origin}-ws-{h_idx}-{shard_idx}: {err}"),
                            ))
                        }
                    }
                }
            }
        }

        // 2. Spawn declared REST poller (waking all symbol-driven WS shards immediately).
        if !manifest.rest_endpoints.is_empty() {
            let rest_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
            let orig = origin.clone();
            let mf = manifest.clone();
            let host_ov = host_overrides.get(&origin).cloned();
            let w = Arc::clone(&writer);
            let c = Arc::clone(&config.credentials);
            let t = Arc::clone(&config.trust);
            let syms = Arc::clone(&discovered_symbols);
            let gov = Arc::clone(&rate_governor);
            let gq = Arc::clone(&governing_queue);
            let s = stop.clone();
            match thread::Builder::new()
                .name(format!("{origin}-rest"))
                .spawn(move || {
                    feeds::run_rest_manifest_poller(
                        orig,
                        rest_stream,
                        mf,
                        host_ov,
                        w,
                        c,
                        t,
                        syms,
                        rest_ws_wakes,
                        gov,
                        gq,
                        s,
                    )
                }) {
                Ok(jh) => handles.push(jh),
                Err(err) => {
                    return Err(cleanup_on_startup_error(
                        handles,
                        &stop,
                        &writer,
                        format!("spawn {origin}-rest: {err}"),
                    ))
                }
            }
        }

        // 3. Spawn declared stateful brokerage session worker when configured.
        if let (Some(bs_spec), Some(tws)) = (manifest.brokerage_session.clone(), config.tws.clone())
        {
            let orig = origin.clone();
            let alloc = Arc::clone(&stream_alloc);
            let w = Arc::clone(&writer);
            let gov = Arc::clone(&rate_governor);
            let s = stop.clone();
            match thread::Builder::new()
                .name(format!("{origin}-session"))
                .spawn(move || {
                    feeds::run_brokerage_session_worker(orig, bs_spec, alloc, tws, w, gov, s)
                }) {
                Ok(jh) => handles.push(jh),
                Err(err) => {
                    return Err(cleanup_on_startup_error(
                        handles,
                        &stop,
                        &writer,
                        format!("spawn {origin}-session: {err}"),
                    ))
                }
            }
        }
    }

    // Cloudflare NTPv4 clock grounding
    if enabled("cloudflare_ntp", false) {
        let ntp_stream = stream_alloc.fetch_add(1, Ordering::Relaxed);
        let w = Arc::clone(&writer);
        let s = stop.clone();
        match thread::Builder::new()
            .name("cloudflare-ntp".to_owned())
            .spawn(move || feeds::run_cloudflare_ntp(ntp_stream, w, s))
        {
            Ok(h) => handles.push(h),
            Err(err) => {
                return Err(cleanup_on_startup_error(
                    handles,
                    &stop,
                    &writer,
                    format!("spawn cloudflare-ntp: {err}"),
                ))
            }
        }
    }

    // Watchdog loop on main thread: checks stop file every 100ms, disk floor every 2s.
    let mut last_disk_check: Option<Instant> = None;
    let mut statvfs_errors: u32 = 0;
    while !stop.is_stopped() {
        if let Some(path) = &config.stop_file {
            if path.exists() {
                stop.trigger("stop_file");
                break;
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
        thread::sleep(Duration::from_millis(100));
    }

    for h in handles {
        let _ = h.join();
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
