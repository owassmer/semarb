//! The custodian (`capture`): stateless, bounded-memory live market & custody recorder plus the
//! isolated money-moving order boundary.
//!
//! Architecture:
//! - Writes raw exchange and primary-source frames directly to [`tape::store::TapeWriter`] on
//!   dedicated per-feed threads (no `desk record` IPC round-trip).
//! - Shares one [`StopSignal`] holding an `AtomicBool` and every live socket's
//!   [`wire::tls::ShutdownHandle`]. When `--stop-file` appears or volume free space falls below
//!   `--floor`, every active TCP/TLS/WS/TWS read is aborted immediately via `shutdown(SHUT_RDWR)`
//!   so shutdown completes in well under two seconds even under active streaming traffic.
//! - Without `--word`, zero order submission socket is opened and zero mutating venue requests can
//!   be sent. With `--word PATH`, orders arriving over the mode-0600 Unix submission socket must
//!   pass exact buying-power (`exact::funding::funded`), worst-case loss room (`check_loss_room`),
//!   monotonic deadline, and `F_FULLFSYNC` `Record::OrderIntent` write-ahead logging before
//!   touching the wire.

pub mod feeds;
pub mod orders;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;
use std::time::{Duration, Instant};

use rustix::fs::statvfs;
use tape::store::{TapeConfig, TapeWriter};
use wire::credentials::Credentials;
use wire::tls::{ShutdownHandle, TrustStore};

/// Shared cancellation signal and registry of active socket shutdown handles.
#[derive(Clone)]
pub struct StopSignal {
    inner: Arc<StopInner>,
}

struct StopInner {
    stopped: AtomicBool,
    reason: Mutex<Option<String>>,
    next_id: AtomicU64,
    handles: Mutex<BTreeMap<u64, ShutdownHandle>>,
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

impl StopSignal {
    pub fn new() -> Self {
        Self {
            inner: Arc::new(StopInner {
                stopped: AtomicBool::new(false),
                reason: Mutex::new(None),
                next_id: AtomicU64::new(1),
                handles: Mutex::new(BTreeMap::new()),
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

    /// Register an active socket so `trigger()` aborts any blocked read immediately.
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

    /// Signal stop and immediately call `shut()` on every registered live socket handle.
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
    }

    /// Sleep up to `duration`, waking within 50ms if `trigger()` is called.
    pub fn sleep_interruptible(&self, duration: Duration) {
        let deadline = Instant::now() + duration;
        while !self.is_stopped() {
            let now = Instant::now();
            if now >= deadline {
                break;
            }
            let step = (deadline - now).min(Duration::from_millis(50));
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
    pub kalshi_rest_host: String,
    pub kalshi_ws_hosts: Vec<String>,
    pub tws: Option<TwsConfig>,
    pub stop_file: Option<PathBuf>,
    pub disk_floor_bytes: u64,
    pub retain_closed_segments: Option<usize>,
    pub word_path: Option<PathBuf>,
    pub trust: Arc<TrustStore>,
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

/// Run the custodian until `--stop-file`, `--floor`, or an external `StopSignal` triggers.
pub fn run(config: CaptureConfig, stop: StopSignal) -> Result<String, String> {
    let tape_cfg = TapeConfig {
        max_segment_bytes: 64 * 1024 * 1024,
        retain_closed_segments: config.retain_closed_segments,
    };
    let writer = Arc::new(
        TapeWriter::open(&config.directory, tape_cfg)
            .map_err(|err| format!("open tape {}: {err}", config.directory.display()))?,
    );

    let mut handles = Vec::new();
    let mut next_stream_id: u64 = 1;
    let mut alloc_stream = || {
        let id = next_stream_id;
        next_stream_id += 1;
        id
    };

    // Optional money-moving `--word` order boundary (strictly disabled when word_path is None).
    if let Some(word_path) = &config.word_path {
        let word = orders::load_word(word_path)?;
        orders::record_word(&writer, &word)?;
        let submissions = tape::submission::Submissions::bind(&config.directory)
            .map_err(|err| format!("bind submissions socket: {err}"))?;
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        let rest_host = config.kalshi_rest_host.clone();
        handles.push(
            thread::Builder::new()
                .name("order-boundary".to_owned())
                .spawn(move || {
                    orders::serve_order_boundary(submissions, w, c, t, rest_host, word, s);
                })
                .map_err(|err| format!("spawn order-boundary: {err}"))?,
        );
    }

    let enabled = |origin: &str| {
        config.credentials.get(origin).is_some()
            || config.public_origins.iter().any(|o| o == origin)
    };

    // Kalshi REST + dual WebSocket feeds
    if enabled("kalshi") {
        let tickers: Arc<RwLock<Vec<String>>> = Arc::new(RwLock::new(Vec::new()));
        let rest_stream = alloc_stream();
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        let host = config.kalshi_rest_host.clone();
        let tk = Arc::clone(&tickers);
        handles.push(
            thread::Builder::new()
                .name("kalshi-rest".to_owned())
                .spawn(move || feeds::run_kalshi_rest(rest_stream, host, w, c, t, tk, s))
                .map_err(|err| format!("spawn kalshi-rest: {err}"))?,
        );

        let ws_hosts = if config.kalshi_ws_hosts.is_empty() {
            vec![
                "external-api-ws.kalshi.com".to_owned(),
                "api.elections.kalshi.com".to_owned(),
            ]
        } else {
            config.kalshi_ws_hosts.clone()
        };
        for (idx, ws_host) in ws_hosts.into_iter().enumerate() {
            let ws_stream = alloc_stream();
            let w = Arc::clone(&writer);
            let c = Arc::clone(&config.credentials);
            let t = Arc::clone(&config.trust);
            let s = stop.clone();
            let tk = Arc::clone(&tickers);
            handles.push(
                thread::Builder::new()
                    .name(format!("kalshi-ws-{idx}"))
                    .spawn(move || feeds::run_kalshi_ws(ws_stream, ws_host, w, c, t, tk, s))
                    .map_err(|err| format!("spawn kalshi-ws-{idx}: {err}"))?,
            );
        }
    }

    // Polymarket US REST + WebSocket feeds
    if enabled("polymarket-us") {
        let slugs: Arc<RwLock<Vec<String>>> = Arc::new(RwLock::new(Vec::new()));
        let rest_stream = alloc_stream();
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        let sl = Arc::clone(&slugs);
        handles.push(
            thread::Builder::new()
                .name("pmus-rest".to_owned())
                .spawn(move || feeds::run_pmus_rest(rest_stream, w, c, t, sl, s))
                .map_err(|err| format!("spawn pmus-rest: {err}"))?,
        );

        let ws_stream = alloc_stream();
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        let sl = Arc::clone(&slugs);
        handles.push(
            thread::Builder::new()
                .name("pmus-ws".to_owned())
                .spawn(move || feeds::run_pmus_ws(ws_stream, w, c, t, sl, s))
                .map_err(|err| format!("spawn pmus-ws: {err}"))?,
        );
    }

    // IBKR TWS v228 feed
    if let Some(tws) = config.tws.clone() {
        let tws_stream = alloc_stream();
        let w = Arc::clone(&writer);
        let s = stop.clone();
        handles.push(
            thread::Builder::new()
                .name("ibkr-tws".to_owned())
                .spawn(move || feeds::run_ibkr_tws(tws_stream, tws, w, s))
                .map_err(|err| format!("spawn ibkr-tws: {err}"))?,
        );
    }

    // Coinbase REST + WebSocket feeds
    if enabled("coinbase") {
        let rest_stream = alloc_stream();
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        handles.push(
            thread::Builder::new()
                .name("coinbase-rest".to_owned())
                .spawn(move || feeds::run_coinbase_rest(rest_stream, w, c, t, s))
                .map_err(|err| format!("spawn coinbase-rest: {err}"))?,
        );

        let ws_stream = alloc_stream();
        let w = Arc::clone(&writer);
        let c = Arc::clone(&config.credentials);
        let t = Arc::clone(&config.trust);
        let s = stop.clone();
        handles.push(
            thread::Builder::new()
                .name("coinbase-ws".to_owned())
                .spawn(move || feeds::run_coinbase_ws(ws_stream, w, c, t, s))
                .map_err(|err| format!("spawn coinbase-ws: {err}"))?,
        );
    }

    // Cloudflare NTPv4 clock grounding
    if enabled("cloudflare_ntp") {
        let ntp_stream = alloc_stream();
        let w = Arc::clone(&writer);
        let s = stop.clone();
        handles.push(
            thread::Builder::new()
                .name("cloudflare-ntp".to_owned())
                .spawn(move || feeds::run_cloudflare_ntp(ntp_stream, w, s))
                .map_err(|err| format!("spawn cloudflare-ntp: {err}"))?,
        );
    }

    // Watchdog loop on main thread: checks stop file every 100ms, disk floor every 2s.
    let mut last_disk_check = Instant::now() - Duration::from_secs(10);
    while !stop.is_stopped() {
        if let Some(path) = &config.stop_file {
            if path.exists() {
                stop.trigger("stop_file");
                break;
            }
        }
        if last_disk_check.elapsed() >= Duration::from_secs(2) {
            last_disk_check = Instant::now();
            if let Ok(free) = available_bytes(&config.directory) {
                if free < config.disk_floor_bytes {
                    stop.trigger("disk_floor");
                    break;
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
