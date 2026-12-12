//! Venue-agnostic protocol acquisition engines driven strictly by declarative [`FeedManifestSpec`]
//! data loaded from `rows/sources/<origin>.json`.
//!
//! Three generic protocol engines cover every connected venue without venue- or symbol-hardcoded
//! Rust loops:
//! 1. [`run_rest_manifest_poller`]: generic REST pagination engine (`Single`, cycle-safe `Cursor`,
//!    `Offset`, `PageToken`, and `PerAccountWallet`), dynamic symbol discovery waking WS workers
//!    immediately, governing-URL enqueuing onto [`GoverningQueue`], live rate-limit override
//!    adaptation on [`RateGovernor`], and unbroken genesis `FRAME_KIND_HISTORY_COMPLETE` stamping.
//! 2. [`run_sharded_ws_worker`]: generic diff-only chunked sharded WebSocket engine with FNV-1a
//!    deterministic symbol partitioning, [`WakeablePoll`] instant startup/rollover wakeup,
//!    handshake or per-message JWT authentication, Ping liveness, and idle reconnect.
//! 3. [`run_brokerage_session_worker`]: generic request-scoped brokerage session engine (TWS
//!    protobuf) driven by declarative [`BrokerageSessionSpec`] discovery queries, full L2 depth +
//!    L1 RTVolume subscriptions, read-only `whatIfOrder` funding/margin previews (single & atomic
//!    multi-leg `BAG`), and permanent `Direction::Out` subscription recording for exact replay
//!    equivalence.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io;
use std::os::fd::BorrowedFd;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::time::{Duration, Instant};

use codec::FRAME_KIND_HISTORY_COMPLETE;
use serde_json::{json, Value};
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use view::{
    BrokerageSessionSpec, ContractDiscoveryQuery, FeedManifestSpec, FeedPriority, PaginationSpec,
    RestHostKind, SymbolExtractSpec, WsAuthMode, WsStreamSpec, WsSubscribeGrammar,
};
use wire::credentials::Credentials;
use wire::http1::{HttpConnection, Response};
use wire::ntp;
use wire::poll::{WakeHandle, WakeablePoll};
use wire::sign::{sha256, Header};
use wire::tls::{ShutdownHandle, TrustStore};
use wire::tws::TwsConnection;
use wire::ws::{WsConnection, WsMessage};

use crate::governing::GoverningQueue;
use crate::governor::{Priority, RateGovernor};
use crate::{AsyncTapeSink, HandleGuard, StopSignal, TwsConfig};

const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
const HTTP_READ_TIMEOUT: Duration = Duration::from_secs(15);
const WS_POLL_SLICE: Duration = Duration::from_secs(5);
const WS_PING_INTERVAL: Duration = Duration::from_secs(15);
const WS_IDLE_RECONNECT: Duration = Duration::from_secs(45);
const WS_SUB_ACK_TIMEOUT: Duration = Duration::from_millis(500);
const HTTP_OK_FRAME_KIND: u16 = 200;

fn map_priority(p: FeedPriority) -> Priority {
    match p {
        FeedPriority::LiveDiscovery => Priority::LiveDiscovery,
        FeedPriority::HistoryBackfill => Priority::HistoryBackfill,
    }
}

fn percent_encode_query(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for &b in raw.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

fn append_query_param(base: &str, key: &str, value: &str) -> String {
    let sep = if base.bytes().any(|b| b == b'?') {
        '&'
    } else {
        '?'
    };
    format!("{base}{sep}{key}={value}")
}

/// Deterministic FNV-1a 64-bit shard selector partitioning symbols cleanly across parallel WS
/// connections with zero overlap.
fn shard_of_symbol(symbol: &str, shard_count: usize) -> usize {
    if shard_count <= 1 {
        return 0;
    }
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in symbol.as_bytes() {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    let sc = u64::try_from(shard_count).expect("shard_count fits u64");
    usize::try_from(hash % sc).expect("remainder fits usize")
}

fn ends_with_bytes(haystack: &str, suffix: &str) -> bool {
    let h = haystack.as_bytes();
    let s = suffix.as_bytes();
    h.len() >= s.len() && &h[h.len() - s.len()..] == s
}

fn next_backoff(cur: Duration) -> Duration {
    match cur.checked_mul(2) {
        Some(d) => d.min(Duration::from_secs(30)),
        None => Duration::from_secs(30),
    }
}

fn gunzip_strict(resp: Response) -> Result<(u16, Vec<u8>), String> {
    let status = resp.status;
    let is_gzip = resp
        .header("content-encoding")
        .is_some_and(|v| v.eq_ignore_ascii_case("gzip"));
    if is_gzip {
        let plain = codec::gzip::decode_gzip(&resp.body)
            .map_err(|err| format!("corrupt gzip response body: {err}"))?;
        Ok((status, plain))
    } else {
        Ok((status, resp.body))
    }
}

/// Thread-safe, `O(1)` version-stamped symbol discovery bus connecting REST discovery to both
/// fixed-shard and dynamically capacity-scaled WebSocket connection pools.
///
/// Hot WebSocket read loops check [`SymbolBus::version`] (one atomic load) instead of cloning
/// tens of thousands of symbol strings on every incoming tick, eliminating hot-path CPU spikes
/// and server-side subscription buffer overflows.
pub struct SymbolBus {
    symbols: RwLock<Vec<String>>,
    index: RwLock<BTreeSet<String>>,
    sources: Mutex<BTreeMap<String, BTreeSet<String>>>,
    /// Live WS-declared symbols mapped to optional `close_ts` (Unix seconds) so ephemeral
    /// contracts (including MVE combinations) enter L2 immediately and retire cleanly on close or
    /// settlement without arbitrary exclusions or unbounded set growth.
    live_declared: Mutex<BTreeMap<String, Option<u64>>>,
    version: AtomicU64,
    /// Incremented ONLY when symbols are removed/compacted (invalidating slot index positions);
    /// append-only additions leave `rewrite_epoch` unchanged so already-filled RangeSlots skip
    /// sync in O(1) without locking or cloning.
    rewrite_epoch: AtomicU64,
    sym_len: AtomicUsize,
    wakes: Mutex<Vec<WakeHandle>>,
}

impl Default for SymbolBus {
    fn default() -> Self {
        Self::new()
    }
}

impl SymbolBus {
    pub fn new() -> Self {
        Self {
            symbols: RwLock::new(Vec::new()),
            index: RwLock::new(BTreeSet::new()),
            sources: Mutex::new(BTreeMap::new()),
            live_declared: Mutex::new(BTreeMap::new()),
            version: AtomicU64::new(0),
            rewrite_epoch: AtomicU64::new(0),
            sym_len: AtomicUsize::new(0),
            wakes: Mutex::new(Vec::new()),
        }
    }

    pub fn version(&self) -> u64 {
        self.version.load(Ordering::Acquire)
    }

    /// Lock-free `(version, rewrite_epoch, len)` snapshot for O(1) per-slot sync filtering.
    pub fn state_stamps(&self) -> (u64, u64, usize) {
        let ver = self.version.load(Ordering::Acquire);
        let rewrite = self.rewrite_epoch.load(Ordering::Acquire);
        let len = self.sym_len.load(Ordering::Acquire);
        (ver, rewrite, len)
    }

    pub fn len(&self) -> usize {
        self.sym_len.load(Ordering::Acquire)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn register_wake(&self, wake: WakeHandle) {
        if let Ok(mut w) = self.wakes.lock() {
            w.push(wake);
        }
    }

    fn wake_all(&self) {
        if let Ok(w) = self.wakes.lock() {
            for h in w.iter() {
                let _ = h.wake();
            }
        }
    }

    /// Monotonically merge newly discovered symbols mid-walk without removing any live symbol
    /// (preventing mid-pagination unsubscribe/resubscribe thrashing).
    pub fn publish_merge(&self, partial: &[String]) {
        if partial.is_empty() {
            return;
        }
        let mut changed = false;
        if let (Ok(mut syms), Ok(mut idx)) = (self.symbols.write(), self.index.write()) {
            for s in partial {
                if !s.is_empty() && idx.insert(s.clone()) {
                    syms.push(s.clone());
                    changed = true;
                }
            }
            if changed {
                self.sym_len.store(syms.len(), Ordering::Release);
            }
        }
        if changed {
            self.version.fetch_add(1, Ordering::Release);
            self.wake_all();
        }
    }

    /// Atomically reconcile one named REST discovery source (e.g., `rest/events_open` vs
    /// `rest/events_unopened`) after an unbroken walk to EOF. The active symbol list is the exact
    /// union across ALL declared REST sources plus any live WS-announced symbols, preserving
    /// stable slot indices for surviving symbols and pruning only symbols absent everywhere.
    pub fn publish_source_complete(&self, source_key: &str, complete: &[String]) {
        let mut union: BTreeSet<String> = BTreeSet::new();
        let src_set: BTreeSet<String> = complete
            .iter()
            .filter(|s| !s.is_empty())
            .cloned()
            .collect();
        if let Ok(mut sources) = self.sources.lock() {
            sources.insert(source_key.to_owned(), src_set);
            for s in sources.values() {
                union.extend(s.iter().cloned());
            }
        }
        if let Ok(mut live) = self.live_declared.lock() {
            let now_secs = clock::now().wall_ns / 1_000_000_000;
            // Once a REST source adopts a live-declared symbol, or once its declared `close_ts`
            // has elapsed, retire it from `live_declared` cleanly without unbounded growth.
            live.retain(|sym, close_ts| {
                if union.contains(sym) {
                    return false;
                }
                !matches!(*close_ts, Some(exp) if now_secs > exp)
            });
            union.extend(live.keys().cloned());
        }
        if union.is_empty() {
            return;
        }
        let mut changed = false;
        let mut rewrote = false;
        if let (Ok(mut syms), Ok(mut idx)) = (self.symbols.write(), self.index.write()) {
            let old_len = syms.len();
            syms.retain(|s| union.contains(s.as_str()));
            if syms.len() != old_len {
                idx.clear();
                for s in syms.iter() {
                    idx.insert(s.clone());
                }
                changed = true;
                rewrote = true;
            }
            for s in complete {
                if !s.is_empty() && idx.insert(s.clone()) {
                    syms.push(s.clone());
                    changed = true;
                }
            }
            for s in &union {
                if idx.insert(s.clone()) {
                    syms.push(s.clone());
                    changed = true;
                }
            }
            if changed {
                if rewrote {
                    self.rewrite_epoch.fetch_add(1, Ordering::Release);
                }
                self.sym_len.store(syms.len(), Ordering::Release);
            }
        }
        if changed {
            self.version.fetch_add(1, Ordering::Release);
            self.wake_all();
        }
    }

    /// Immediately admit a newly declared/activated symbol arriving on a live WebSocket lifecycle
    /// stream (optionally carrying its declared `close_ts` Unix epoch seconds for expiry cleanup)
    /// and wake every dynamic/sharded WS worker in sub-millisecond time.
    pub fn publish_live_declared_with_expiry(&self, symbol: &str, close_ts_secs: Option<u64>) {
        if symbol.is_empty() {
            return;
        }
        if let Ok(mut live) = self.live_declared.lock() {
            match live.get_mut(symbol) {
                Some(existing) => {
                    if close_ts_secs.is_some() {
                        *existing = close_ts_secs;
                    }
                }
                None => {
                    live.insert(symbol.to_owned(), close_ts_secs);
                }
            }
        }
        let mut changed = false;
        if let (Ok(mut syms), Ok(mut idx)) = (self.symbols.write(), self.index.write()) {
            if idx.insert(symbol.to_owned()) {
                syms.push(symbol.to_owned());
                changed = true;
                self.sym_len.store(syms.len(), Ordering::Release);
            }
        }
        if changed {
            self.version.fetch_add(1, Ordering::Release);
            self.wake_all();
        }
    }

    /// Immediately admit a newly declared/activated symbol arriving on a live WebSocket lifecycle
    /// stream and wake every dynamic/sharded WS worker in sub-millisecond time.
    pub fn publish_live_declared(&self, symbol: &str) {
        self.publish_live_declared_with_expiry(symbol, None);
    }

    /// Retire every live-declared symbol whose declared `close_ts` has strictly passed
    /// `now_secs` (and is not held by an active REST discovery source).
    pub fn prune_expired_live_declared(&self, now_secs: u64) -> usize {
        let expired: Vec<String> = match self.live_declared.lock() {
            Ok(mut live) => {
                let mut out = Vec::new();
                live.retain(|sym, close_ts| match *close_ts {
                    Some(exp) if now_secs > exp => {
                        out.push(sym.clone());
                        false
                    }
                    _ => true,
                });
                out
            }
            Err(_) => return 0,
        };
        if expired.is_empty() {
            return 0;
        }
        let rest_held: BTreeSet<String> = match self.sources.lock() {
            Ok(sources) => sources
                .values()
                .flat_map(|s| s.iter().cloned())
                .collect(),
            Err(_) => BTreeSet::new(),
        };
        let to_remove: BTreeSet<String> = expired
            .into_iter()
            .filter(|s| !rest_held.contains(s))
            .collect();
        if to_remove.is_empty() {
            return 0;
        }
        let mut removed = 0usize;
        if let (Ok(mut syms), Ok(mut idx)) = (self.symbols.write(), self.index.write()) {
            let before = syms.len();
            syms.retain(|s| !to_remove.contains(s));
            removed = before - syms.len();
            if removed > 0 {
                for s in &to_remove {
                    idx.remove(s);
                }
                self.rewrite_epoch.fetch_add(1, Ordering::Release);
                self.sym_len.store(syms.len(), Ordering::Release);
            }
        }
        if removed > 0 {
            self.version.fetch_add(1, Ordering::Release);
            self.wake_all();
        }
        removed
    }

    /// Retire a closed/finalized symbol from `live_declared` (if no active REST source holds it).
    pub fn retire_live_declared(&self, symbol: &str) {
        if symbol.is_empty() {
            return;
        }
        let removed_live = match self.live_declared.lock() {
            Ok(mut live) => live.remove(symbol).is_some(),
            Err(_) => false,
        };
        if !removed_live {
            return;
        }
        let held_by_rest = match self.sources.lock() {
            Ok(sources) => sources.values().any(|s| s.contains(symbol)),
            Err(_) => false,
        };
        if held_by_rest {
            return;
        }
        let mut changed = false;
        if let (Ok(mut syms), Ok(mut idx)) = (self.symbols.write(), self.index.write()) {
            if idx.remove(symbol) {
                syms.retain(|s| s != symbol);
                changed = true;
                self.rewrite_epoch.fetch_add(1, Ordering::Release);
                self.sym_len.store(syms.len(), Ordering::Release);
            }
        }
        if changed {
            self.version.fetch_add(1, Ordering::Release);
            self.wake_all();
        }
    }

    /// Atomically reconcile the active symbol list after an unbroken full walk to EOF, preserving
    /// stable slot indices for surviving symbols and pruning only genuinely delisted/closed ones.
    pub fn publish_complete(&self, complete: &[String]) {
        self.publish_source_complete("default", complete);
    }

    /// Copy only the subset of symbols owned by `assignment` into a `BTreeSet`, returning the
    /// linearizable `(version, rewrite_epoch, len)` stamps observed under the read lock.
    pub fn snapshot_for_stamped(&self, assignment: WsSlotAssignment) -> (BTreeSet<String>, u64, u64, usize) {
        let Ok(g) = self.symbols.read() else {
            return (BTreeSet::new(), 0, 0, 0);
        };
        let ver = self.version.load(Ordering::Acquire);
        let rewrite = self.rewrite_epoch.load(Ordering::Acquire);
        let len = g.len();
        let set = match assignment {
            WsSlotAssignment::HashShard {
                shard_idx,
                shard_count,
            } => g
                .iter()
                .filter(|s| shard_of_symbol(s, shard_count) == shard_idx)
                .cloned()
                .collect(),
            WsSlotAssignment::RangeSlot { slot_idx, capacity } => {
                let Some(start) = slot_idx.checked_mul(capacity) else {
                    return (BTreeSet::new(), ver, rewrite, len);
                };
                if start >= len {
                    return (BTreeSet::new(), ver, rewrite, len);
                }
                let end = match start.checked_add(capacity) {
                    Some(e) => e.min(len),
                    None => len,
                };
                g[start..end].iter().cloned().collect()
            }
        };
        (set, ver, rewrite, len)
    }

    /// Copy only the subset of symbols owned by `assignment` into a `BTreeSet`.
    pub fn snapshot_for(&self, assignment: WsSlotAssignment) -> BTreeSet<String> {
        self.snapshot_for_stamped(assignment).0
    }

    pub fn has_any_for(&self, assignment: WsSlotAssignment) -> bool {
        let Ok(g) = self.symbols.read() else {
            return false;
        };
        match assignment {
            WsSlotAssignment::HashShard {
                shard_idx,
                shard_count,
            } => g
                .iter()
                .any(|s| shard_of_symbol(s, shard_count) == shard_idx),
            WsSlotAssignment::RangeSlot { slot_idx, capacity } => {
                match slot_idx.checked_mul(capacity) {
                    Some(start) => start < g.len(),
                    None => false,
                }
            }
        }
    }
}

/// Shared wallet UUID bus connecting `LiveDiscovery` account listings (`rest/accounts`) to the
/// isolated `HistoryBackfill` per-wallet transaction traversal (`PerAccountWallet`).
pub struct WalletBus {
    uuids: RwLock<Vec<String>>,
    seen: RwLock<BTreeSet<String>>,
}

impl Default for WalletBus {
    fn default() -> Self {
        Self::new()
    }
}

impl WalletBus {
    pub fn new() -> Self {
        Self {
            uuids: RwLock::new(Vec::new()),
            seen: RwLock::new(BTreeSet::new()),
        }
    }

    pub fn add_uuid(&self, uuid: &str) {
        if uuid.is_empty() {
            return;
        }
        if let (Ok(mut list), Ok(mut seen)) = (self.uuids.write(), self.seen.write()) {
            if seen.insert(uuid.to_owned()) {
                list.push(uuid.to_owned());
            }
        }
    }

    pub fn snapshot(&self) -> Vec<String> {
        match self.uuids.read() {
            Ok(g) => g.clone(),
            Err(_) => Vec::new(),
        }
    }
}

/// Deterministic symbol ownership assignment for a WebSocket worker connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WsSlotAssignment {
    HashShard {
        shard_idx: usize,
        shard_count: usize,
    },
    RangeSlot {
        slot_idx: usize,
        capacity: usize,
    },
}

impl WsSlotAssignment {
    fn label_index(self) -> usize {
        match self {
            WsSlotAssignment::HashShard { shard_idx, .. } => shard_idx,
            WsSlotAssignment::RangeSlot { slot_idx, .. } => slot_idx,
        }
    }
}

/// Per-lane persistent HTTP/1.1 keep-alive connection pool eliminating repeated cold TCP+TLS
/// handshakes across paginated REST walks (`B3`).
struct KeepAlivePool {
    conns: BTreeMap<String, (HttpConnection, crate::HandleGuard)>,
}

impl KeepAlivePool {
    fn new() -> Self {
        Self {
            conns: BTreeMap::new(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn get(
        &mut self,
        origin: &str,
        priority: Priority,
        governor: &RateGovernor,
        host: &str,
        port: u16,
        target: &str,
        headers: &[Header],
        trust: &TrustStore,
        stop: &StopSignal,
    ) -> io::Result<Response> {
        if let Err(err) = governor.acquire(origin, priority, stop, None) {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                format!("rate governor aborted ({err:?})"),
            ));
        }
        if let Some((mut conn, guard)) = self.conns.remove(host) {
            if conn.check_idle_alive() {
                match conn.request("GET", target, headers, None, stop.flag()) {
                    Ok(resp) => {
                        governor.observe_response(origin, &resp);
                        if conn.is_reusable() {
                            self.conns.insert(host.to_owned(), (conn, guard));
                        }
                        return Ok(resp);
                    }
                    Err(_) if !stop.is_stopped() => {
                        drop(guard);
                        // Peer closed keep-alive socket concurrently: reconnect once below.
                    }
                    Err(err) => return Err(err),
                }
            } else {
                drop(guard);
            }
        }
        let mut guard = None;
        let mut conn = HttpConnection::connect_interruptible(
            host,
            port,
            trust,
            CONNECT_TIMEOUT,
            Some(HTTP_READ_TIMEOUT),
            stop.flag(),
            |sock| {
                guard = Some(stop.register(ShutdownHandle::of(sock)?));
                Ok(())
            },
        )?;
        let resp = conn.request("GET", target, headers, None, stop.flag())?;
        governor.observe_response(origin, &resp);
        if conn.is_reusable() {
            if let Some(g) = guard {
                self.conns.insert(host.to_owned(), (conn, g));
            }
        }
        Ok(resp)
    }
}

fn extract_nested_u64(val: &Value, path: &[String]) -> Option<u64> {
    let mut cur = val;
    for key in path {
        cur = cur.get(key.as_str())?;
    }
    cur.as_u64()
}

fn sign_headers(
    creds: &Credentials,
    origin: &str,
    method: &str,
    host: &str,
    target: &str,
    require_auth: bool,
) -> Result<Vec<Header>, String> {
    let path_only = match target.split_once('?') {
        Some((p, _)) => p,
        None => target,
    };
    match creds.get(origin) {
        Some(signer) => signer
            .sign_request(method, host, path_only)
            .map_err(|err| format!("sign {origin} {method} {path_only}: {err}")),
        None if require_auth => Err(format!("missing credentials for {origin}")),
        None => Ok(vec![Header::plain("User-Agent", "SemArb/1.0")]),
    }
}

fn append_with_known_class(
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stamp: clock::Stamp,
    record: Record,
    class: StorageClass,
) -> bool {
    if sink.enqueue(stamp, record, class) {
        true
    } else {
        stop.trigger("tape_write_error");
        false
    }
}

fn append_or_stop(sink: &AsyncTapeSink, stop: &StopSignal, record: Record) -> bool {
    let stamp = clock::now();
    let class = match &record {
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
    };
    append_with_known_class(sink, stop, stamp, record, class)
}

#[allow(clippy::too_many_arguments)]
fn record_session_environment(
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stream_id: u64,
    origin: &str,
    account: &str,
    host: &str,
    tls_verified: bool,
    channel: &str,
) {
    let payload = json!({
        "schema": 1,
        "origin": origin,
        "account": account,
        "host": host,
        "tls_verified": tls_verified,
        "authenticated": true,
        "channel": channel,
    })
    .to_string()
    .into_bytes();
    let _ = append_with_known_class(
        sink,
        stop,
        clock::now(),
        Record::Frame {
            stream_id,
            origin: "capture".to_owned(),
            channel: "session/environment".to_owned(),
            account: account.to_owned(),
            direction: Direction::In,
            kind: 1,
            payload,
        },
        StorageClass::Permanent,
    );
}

fn record_stream_closed(
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stream_id: u64,
    origin: &str,
    reason: &str,
) {
    let payload = json!({
        "schema": 1,
        "origin": origin,
        "stream_id": stream_id,
        "reason": reason,
    })
    .to_string()
    .into_bytes();
    let _ = append_with_known_class(
        sink,
        stop,
        clock::now(),
        Record::Frame {
            stream_id,
            origin: "capture".to_owned(),
            channel: "stream/closed".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload,
        },
        StorageClass::Permanent,
    );
}

#[allow(clippy::too_many_arguments)]
fn record_http_body(
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stream_id: u64,
    origin: &str,
    channel: &str,
    account: &str,
    kind: u16,
    payload: Vec<u8>,
) -> bool {
    append_or_stop(
        sink,
        stop,
        Record::Frame {
            stream_id,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: account.to_owned(),
            direction: Direction::In,
            kind,
            payload,
        },
    )
}

fn extract_nested_str<'a>(val: &'a Value, path: &[String]) -> Option<&'a str> {
    let mut cur = val;
    for key in path {
        cur = cur.get(key.as_str())?;
    }
    cur.as_str().filter(|s| !s.is_empty())
}

fn extract_symbols_from_page(
    spec: &SymbolExtractSpec,
    val: &Value,
    out: &mut Vec<String>,
    seen: &mut BTreeSet<String>,
) {
    match spec {
        SymbolExtractSpec::NestedEventMarkets {
            events_field,
            markets_field,
            symbol_field,
        } => {
            if let Some(evs) = val.get(events_field.as_str()).and_then(Value::as_array) {
                for ev in evs {
                    if let Some(mkts) = ev.get(markets_field.as_str()).and_then(Value::as_array) {
                        for m in mkts {
                            if let Some(s) = m.get(symbol_field.as_str()).and_then(Value::as_str) {
                                if !s.is_empty() && seen.insert(s.to_owned()) {
                                    out.push(s.to_owned());
                                }
                            }
                        }
                    }
                }
            }
        }
        SymbolExtractSpec::OnlineProducts {
            array_field,
            symbol_field,
            status_field,
            online_value,
            disabled_field,
            allowed_quotes,
        } => {
            if let Some(arr) = val.get(array_field.as_str()).and_then(Value::as_array) {
                for p in arr {
                    let is_online = p.get(status_field.as_str()).and_then(Value::as_str)
                        == Some(online_value.as_str());
                    let is_disabled = match disabled_field.as_deref() {
                        Some(df) => p.get(df).and_then(Value::as_bool) == Some(true),
                        None => false,
                    };
                    if !is_online || is_disabled {
                        continue;
                    }
                    let quote_ok = if allowed_quotes.is_empty() {
                        true
                    } else {
                        match p.get("quote_currency_id").and_then(Value::as_str) {
                            Some(q) => allowed_quotes.iter().any(|aq| aq == q),
                            None => false,
                        }
                    };
                    if quote_ok {
                        if let Some(s) = p.get(symbol_field.as_str()).and_then(Value::as_str) {
                            if !s.is_empty() && seen.insert(s.to_owned()) {
                                out.push(s.to_owned());
                            }
                        }
                    }
                }
            }
        }
    }
}

fn status_accepted(status: u16, extra: &[u16]) -> bool {
    status == HTTP_OK_FRAME_KIND || extra.contains(&status)
}

fn substitute_uuid_template(template: &str, uuid: &str) -> String {
    let mut out = String::with_capacity(template.len() + uuid.len());
    let mut rest = template;
    while let Some((before, after)) = rest.split_once("{uuid}") {
        out.push_str(before);
        out.push_str(uuid);
        rest = after;
    }
    out.push_str(rest);
    out
}

fn log_http_status_once(
    seen: &mut BTreeSet<(String, u16)>,
    origin: &str,
    channel: &str,
    status: u16,
    target: &str,
) {
    if seen.insert((channel.to_owned(), status)) {
        eprintln!("capture: {origin} {channel} unexpected HTTP {status} on {target}");
    }
}

const MAX_PAGE_HASH_ENTRIES: usize = 4_096;
const MAX_DECL_HASH_ENTRIES: usize = 1_200_000;

/// Venue-agnostic declaration-level semantic deduplicator for `dedup_unchanged` REST catalog pages.
///
/// Prevents volatile live quotes, volumes, open interest, cursors, and `updated_time` timestamps
/// from forcing redundant multi-megabyte full-catalog re-dumps onto permanent `ledger_*.zst`,
/// while strictly preserving 100% of raw wire frames whenever ANY listing, agreement, rule text,
/// determination, lifecycle signal, or non-catalog event is new or changed. Strictly bounded in
/// memory (zero unbounded cursor-URL growth).
#[derive(Default)]
struct SemanticPageDedup {
    page_hashes: BTreeMap<String, [u8; 32]>,
    decl_hashes: BTreeMap<Vec<u8>, [u8; 32]>,
}

fn feed_bytes_len(h: &mut tape::sha256::Sha256, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).expect("len fits u64");
    h.update(&len.to_le_bytes());
    h.update(bytes);
}

fn feed_scoped(h: &mut tape::sha256::Sha256, scoped: &exact::name::Scoped) {
    feed_bytes_len(h, scoped.registry());
    feed_bytes_len(h, scoped.code());
}

fn feed_mag(h: &mut tape::sha256::Sha256, m: &exact::num::Mag) {
    let n = m.limb_len();
    let n_u64 = u64::try_from(n).expect("limbs fit u64");
    h.update(&n_u64.to_le_bytes());
    for i in 0..n {
        h.update(&m.limb_at(i).to_le_bytes());
    }
}

fn feed_sign(h: &mut tape::sha256::Sha256, s: exact::num::Sign) {
    h.update(&[match s {
        exact::num::Sign::Pos => 1u8,
        exact::num::Sign::Neg => 2u8,
    }]);
}

fn feed_pos_q(h: &mut tape::sha256::Sha256, pq: &exact::num::PosQ) {
    feed_mag(h, pq.numer().as_mag());
    feed_mag(h, pq.denom().as_mag());
}

fn feed_q(h: &mut tape::sha256::Sha256, q: &exact::num::Q) {
    match q {
        exact::num::Q::Zero => h.update(&[0u8]),
        exact::num::Q::Of { sign, size } => {
            h.update(&[1u8]);
            feed_sign(h, *sign);
            feed_pos_q(h, size);
        }
    }
}

fn feed_int(h: &mut tape::sha256::Sha256, v: &exact::num::Int) {
    match v {
        exact::num::Int::Zero => h.update(&[0u8]),
        exact::num::Int::Of { sign, mag } => {
            h.update(&[1u8]);
            feed_sign(h, *sign);
            feed_mag(h, mag.as_mag());
        }
    }
}

fn feed_instant(h: &mut tape::sha256::Sha256, inst: &exact::instant::UtcInstant) {
    feed_scoped(h, inst.clock().id());
    feed_int(h, inst.ticks_ns());
    feed_mag(h, inst.precision().step_ns().as_mag());
}

fn feed_dim(h: &mut tape::sha256::Sha256, d: &exact::unit::Dimension) {
    match d {
        exact::unit::Dimension::Asset { asset } => {
            h.update(&[1u8]);
            feed_scoped(h, asset.id());
        }
        exact::unit::Dimension::Nanoseconds => h.update(&[2u8]),
        exact::unit::Dimension::Ratio => h.update(&[3u8]),
        exact::unit::Dimension::Probability => h.update(&[4u8]),
        exact::unit::Dimension::Count => h.update(&[5u8]),
    }
}

fn feed_unit(h: &mut tape::sha256::Sha256, u: &exact::unit::UnitSpec) {
    feed_dim(h, u.numerator());
    match u.denominator() {
        exact::unit::Denominator::One => h.update(&[0u8]),
        exact::unit::Denominator::Of { dimension } => {
            h.update(&[1u8]);
            feed_dim(h, dimension);
        }
    }
    feed_pos_q(h, u.scale());
}

fn feed_leg(h: &mut tape::sha256::Sha256, leg: &exact::schema::Leg) {
    feed_scoped(h, leg.instrument.id());
    feed_sign(h, leg.sign);
    feed_pos_q(h, &leg.ratio);
}

fn feed_params(h: &mut tape::sha256::Sha256, params: &[exact::schema::Param]) {
    let n = u64::try_from(params.len()).expect("params len fits u64");
    h.update(&n.to_le_bytes());
    for p in params {
        feed_scoped(h, p.quantity.id());
        match &p.value {
            exact::schema::ParamValue::Scalar { value } => {
                h.update(&[1u8]);
                feed_q(h, value);
            }
            exact::schema::ParamValue::Instant { value } => {
                h.update(&[2u8]);
                feed_instant(h, value);
            }
            exact::schema::ParamValue::Asset { asset } => {
                h.update(&[3u8]);
                feed_scoped(h, asset.id());
            }
            exact::schema::ParamValue::Quantity { quantity } => {
                h.update(&[4u8]);
                feed_scoped(h, quantity.id());
            }
            exact::schema::ParamValue::Flag { value } => {
                h.update(&[5u8, if *value { 1u8 } else { 0u8 }]);
            }
            exact::schema::ParamValue::Legs { items } => {
                h.update(&[6u8]);
                let ln = u64::try_from(items.len()).expect("legs len fits u64");
                h.update(&ln.to_le_bytes());
                for leg in items {
                    feed_leg(h, leg);
                }
            }
            exact::schema::ParamValue::Agreement { agreement } => {
                h.update(&[7u8]);
                feed_scoped(h, agreement.id());
            }
            exact::schema::ParamValue::Source { source } => {
                h.update(&[8u8]);
                feed_scoped(h, source.id());
            }
            exact::schema::ParamValue::Inline { source, text } => {
                h.update(&[9u8]);
                feed_scoped(h, source.id());
                feed_bytes_len(h, text.bytes());
            }
        }
    }
}

fn entity_key(tag: u8, scoped: &exact::name::Scoped) -> Vec<u8> {
    let r = scoped.registry();
    let c = scoped.code();
    let mut out = Vec::with_capacity(2 + r.len() + c.len());
    out.push(tag);
    out.extend_from_slice(r);
    out.push(0);
    out.extend_from_slice(c);
    out
}

/// Extract canonical `(entity_key, content_sha256)` for idempotent catalog/declaration events.
/// Returns `None` for any financial, order, fill, book, trade, RFQ, or clock event so such pages
/// are ALWAYS recorded verbatim.
fn semantic_catalog_event_hash(ev: &view::Event) -> Option<(Vec<u8>, [u8; 32])> {
    match ev {
        view::Event::ListingDeclared {
            listing,
            constituting_source,
            params,
            legs,
        } => {
            let mut h = tape::sha256::Sha256::new();
            h.update(b"LD");
            feed_scoped(&mut h, constituting_source.id());
            feed_params(&mut h, params);
            let ln = u64::try_from(legs.len()).expect("legs len fits u64");
            h.update(&ln.to_le_bytes());
            for leg in legs {
                feed_leg(&mut h, leg);
            }
            Some((entity_key(b'L', listing.id()), h.finalize()))
        }
        view::Event::AgreementTerms { agreement, params } => {
            let mut h = tape::sha256::Sha256::new();
            h.update(b"AT");
            feed_params(&mut h, params);
            Some((entity_key(b'A', agreement.id()), h.finalize()))
        }
        view::Event::Determination {
            listing,
            value,
            unit,
            basis,
            label,
            preliminary,
            stated_underlying,
        } => {
            let mut h = tape::sha256::Sha256::new();
            h.update(b"DT");
            feed_q(&mut h, value);
            feed_unit(&mut h, unit);
            h.update(&[match basis {
                None => 0u8,
                Some(exact::schema::FixBasis::Nominal) => 1u8,
                Some(exact::schema::FixBasis::Fallback) => 2u8,
                Some(exact::schema::FixBasis::Review) => 3u8,
            }]);
            feed_bytes_len(&mut h, label.as_bytes());
            h.update(&[if *preliminary { 1u8 } else { 0u8 }]);
            match stated_underlying {
                None => h.update(&[0u8]),
                Some(sv) => {
                    h.update(&[1u8]);
                    feed_bytes_len(&mut h, sv.text.as_bytes());
                    match &sv.value {
                        None => h.update(&[0u8]),
                        Some(q) => {
                            h.update(&[1u8]);
                            feed_q(&mut h, q);
                        }
                    }
                }
            }
            Some((entity_key(b'D', listing.id()), h.finalize()))
        }
        view::Event::LifecycleSignal {
            origin,
            target,
            kind,
            detail,
            effective_at,
        } => {
            let mut h = tape::sha256::Sha256::new();
            h.update(b"LS");
            feed_bytes_len(&mut h, origin.as_bytes());
            h.update(&[match kind {
                view::LifecycleKind::Created => 1u8,
                view::LifecycleKind::Activated => 2u8,
                view::LifecycleKind::Halted => 3u8,
                view::LifecycleKind::Resumed => 4u8,
                view::LifecycleKind::Closed => 5u8,
                view::LifecycleKind::Finalized => 6u8,
                view::LifecycleKind::CorporateAction => 7u8,
            }]);
            feed_bytes_len(&mut h, detail.as_bytes());
            match effective_at {
                None => h.update(&[0u8]),
                Some(inst) => {
                    h.update(&[1u8]);
                    feed_instant(&mut h, inst);
                }
            }
            Some((entity_key(b'S', target.id()), h.finalize()))
        }
        view::Event::VenueTermDeclared(_)
        | view::Event::AccountTerms { .. }
        | view::Event::AccountLifecycle { .. }
        | view::Event::BookSnapshot { .. }
        | view::Event::BookUpdates { .. }
        | view::Event::TradePrint { .. }
        | view::Event::RfqSignal { .. }
        | view::Event::SettlementFinalized { .. }
        | view::Event::StreamTick { .. }
        | view::Event::OfficialRelease { .. }
        | view::Event::ClockReading { .. }
        | view::Event::BalanceAttested { .. }
        | view::Event::PositionAttested { .. }
        | view::Event::CashPosting { .. }
        | view::Event::HistoryWindow { .. }
        | view::Event::OrderState { .. }
        | view::Event::Fill { .. }
        | view::Event::SourceServed { .. }
        | view::Event::AccountSourceServed { .. }
        | view::Event::SourceUnavailable { .. }
        | view::Event::Maintenance { .. }
        | view::Event::WordStated { .. }
        | view::Event::OrderSubmitted { .. }
        | view::Event::OrderDispatched { .. }
        | view::Event::AccountEvidence { .. }
        | view::Event::PositionEvidence { .. }
        | view::Event::ForecastIssued { .. } => None,
    }
}

impl SemanticPageDedup {
    fn new() -> Self {
        Self::default()
    }

    #[allow(clippy::too_many_arguments)]
    fn should_record_page(
        &mut self,
        dedup_unchanged: bool,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
        page_key: String,
        body: &[u8],
    ) -> bool {
        if !dedup_unchanged {
            return true;
        }
        let raw_hash = sha256(body);
        if self.page_hashes.get(&page_key) == Some(&raw_hash) {
            return false;
        }

        // Semantic declaration-level dedup: decode canonical domain events and skip writing raw
        // pages whose declarations, determinations, and lifecycle states are 100% unchanged even
        // when volatile quotes, volumes, open interest, updated_time, or cursors mutated.
        let must_record = match codec::decode_frame(origin, channel, account, stream_id, body) {
            Ok(events) if !events.is_empty() => {
                let mut novel_or_changed = false;
                let mut has_non_catalog = false;
                let mut updates: Vec<(Vec<u8>, [u8; 32])> = Vec::with_capacity(events.len());
                for ev in &events {
                    match semantic_catalog_event_hash(ev) {
                        Some((key, digest)) => {
                            if self.decl_hashes.get(&key) != Some(&digest) {
                                novel_or_changed = true;
                                updates.push((key, digest));
                            }
                        }
                        None => {
                            has_non_catalog = true;
                            break;
                        }
                    }
                }
                if has_non_catalog {
                    true
                } else {
                    if self.decl_hashes.len() + updates.len() > MAX_DECL_HASH_ENTRIES {
                        self.decl_hashes.clear();
                    }
                    for (k, d) in updates {
                        self.decl_hashes.insert(k, d);
                    }
                    novel_or_changed
                }
            }
            Ok(_) | Err(_) => true,
        };

        if self.page_hashes.len() >= MAX_PAGE_HASH_ENTRIES {
            self.page_hashes.clear();
        }
        self.page_hashes.insert(page_key, raw_hash);
        must_record
    }
}

fn enqueue_governing_from_frame(
    governing: &GoverningQueue,
    origin: &str,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    val: Option<&Value>,
) {
    if let Ok(events) = codec::decode_frame(origin, channel, account, stream_id, payload) {
        let _ = governing.enqueue_from_events(&events);
    }
    if let Some(v) = val {
        let _ = governing.extract_and_enqueue_from_json(v);
    }
}

// ================================================================================================
// Engine 1: Generic Declarative REST Manifest Poller (Persistent Keep-Alive, ZERO venue names!)
// ================================================================================================

/// Generic REST acquisition poller driven strictly by [`FeedManifestSpec`] data loaded from
/// `rows/sources/<origin>.json`. Reuses persistent HTTP/1.1 keep-alive connections, runs in
/// isolated `LiveDiscovery` vs `HistoryBackfill` lanes, walks cycle-safe cursor/offset/page-token
/// and per-wallet endpoints to venue EOF, feeds canonical governing URLs from decoded events,
/// deduplicates unchanged catalog pages, and publishes versioned symbol updates with zero thrash.
#[allow(clippy::too_many_arguments)]
pub fn run_rest_manifest_poller(
    origin: String,
    stream_id: u64,
    manifest: FeedManifestSpec,
    host_override: Option<String>,
    writer: Arc<AsyncTapeSink>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    symbol_bus: Arc<SymbolBus>,
    wallet_bus: Arc<WalletBus>,
    governor: Arc<RateGovernor>,
    governing: Arc<GoverningQueue>,
    stop: StopSignal,
) {
    let account = creds.account_id(&origin).to_owned();
    let authed = creds.get(&origin).is_some();
    let primary_host = match host_override {
        Some(h) if !h.is_empty() => Some(h),
        _ => manifest.rest_host.clone(),
    };
    let public_host = manifest
        .public_rest_host
        .clone()
        .or_else(|| primary_host.clone());

    let mut pool = KeepAlivePool::new();
    for ep in &manifest.rest_endpoints {
        if let Some(dq) = ep.dedicated_quota {
            let bucket_key = format!("{origin}:ep:{}", ep.channel);
            governor.configure_origin(
                &bucket_key,
                crate::governor::OriginQuota {
                    permits_per_sec: dq.permits_per_sec,
                    burst: dq.burst,
                    cancel_reserve: dq.cancel_reserve,
                },
            );
        }
    }
    let mut genesis_done: Vec<bool> = vec![false; manifest.rest_endpoints.len()];
    let mut wallet_genesis_done: BTreeSet<String> = BTreeSet::new();
    let mut fetched_historical_tickers: BTreeSet<String> = BTreeSet::new();
    let mut page_dedup = SemanticPageDedup::new();
    let mut err_log_seen: BTreeSet<(String, u16)> = BTreeSet::new();
    let mut env_recorded_hosts: BTreeSet<String> = BTreeSet::new();
    let mut cycle: u64 = 0;

    while !stop.is_stopped() {
        for (ep_idx, ep) in manifest.rest_endpoints.iter().enumerate() {
            if stop.is_stopped() {
                return;
            }
            if ep.auth_only && !authed {
                continue;
            }
            let n = u64::from(ep.every_n_cycles.max(1));
            let phase = u64::from(ep.phase_offset);
            let force_initial_symbols = ep.extract_symbols.is_some() && symbol_bus.is_empty();
            if !force_initial_symbols && cycle % n != phase % n {
                continue;
            }

            let Some(host) = (match ep.host_kind {
                RestHostKind::Primary => primary_host.as_deref(),
                RestHostKind::Public => public_host.as_deref(),
            }) else {
                continue;
            };
            let priority = map_priority(ep.priority);
            let rate_key = if ep.dedicated_quota.is_some() {
                format!("{origin}:ep:{}", ep.channel)
            } else {
                origin.clone()
            };

            let mut ep_symbols: Vec<String> = Vec::new();
            let mut ep_seen_symbols: BTreeSet<String> = BTreeSet::new();
            let mut ep_walk_completed = false;
            let mut ep_historical_tickers: Vec<String> = Vec::new();
            let collect_hist_tickers = origin == "kalshi"
                && matches!(
                    ep.channel.as_str(),
                    "rest/historical_fills" | "rest/historical_positions"
                );

            let mut handle_page = |body: &[u8], val: &Value, page_num: usize| {
                if ep.extract_governing_urls {
                    enqueue_governing_from_frame(
                        &governing,
                        &origin,
                        &ep.channel,
                        &account,
                        stream_id,
                        body,
                        Some(val),
                    );
                }
                if let Some(ref sym_spec) = ep.extract_symbols {
                    let prev_len = ep_symbols.len();
                    extract_symbols_from_page(
                        sym_spec,
                        val,
                        &mut ep_symbols,
                        &mut ep_seen_symbols,
                    );
                    if ep_symbols.len() > prev_len
                        && (page_num == 1 || page_num % 10 == 0)
                    {
                        symbol_bus.publish_merge(&ep_symbols);
                    }
                }
                if collect_hist_tickers {
                    for arr_key in ["fills", "market_positions", "positions"] {
                        if let Some(arr) = val.get(arr_key).and_then(Value::as_array) {
                            for item in arr {
                                if let Some(t) = item
                                    .get("ticker")
                                    .or_else(|| item.get("market_ticker"))
                                    .and_then(Value::as_str)
                                    .filter(|s| !s.is_empty())
                                {
                                    if !fetched_historical_tickers.contains(t) {
                                        ep_historical_tickers.push(t.to_owned());
                                    }
                                }
                            }
                        }
                    }
                }
                if ep.extract_wallet_uuids {
                    if let Some(arr) = val.get("accounts").and_then(Value::as_array) {
                        for acc in arr {
                            if let Some(uuid) = acc.get("uuid").and_then(Value::as_str) {
                                wallet_bus.add_uuid(uuid);
                            }
                        }
                    }
                }
                if let Some(ref rl_path) = ep.live_rate_limit_path {
                    if let Some(rl) = extract_nested_u64(val, rl_path) {
                        let div = u64::from(ep.live_rate_limit_divisor.max(1));
                        let scaled = rl / div;
                        if let Ok(pps) = u32::try_from(scaled) {
                            if pps > 0 {
                                governor.update_live_permits_per_sec(&origin, pps);
                            }
                        }
                    }
                }
            };

            match &ep.pagination {
                PaginationSpec::Single => {
                    let Ok(hdrs) =
                        sign_headers(&creds, &origin, "GET", host, &ep.path, ep.require_auth)
                    else {
                        continue;
                    };
                    let Ok(resp) = pool.get(
                        &rate_key, priority, &governor, host, 443, &ep.path, &hdrs, &trust, &stop,
                    ) else {
                        continue;
                    };
                    let status = resp.status;
                    if !status_accepted(status, &ep.accept_statuses) {
                        log_http_status_once(
                            &mut err_log_seen,
                            &origin,
                            &ep.channel,
                            status,
                            &ep.path,
                        );
                        continue;
                    }
                    let Ok((_, body)) = gunzip_strict(resp) else {
                        continue;
                    };
                    if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                        handle_page(&body, &val, 1);
                        ep_walk_completed = true;
                    }
                    if ep.require_auth
                        && !account.is_empty()
                        && env_recorded_hosts.insert(host.to_owned())
                    {
                        record_session_environment(
                            &writer,
                            &stop,
                            stream_id,
                            &origin,
                            &account,
                            host,
                            true,
                            &ep.channel,
                        );
                    }
                    let pk = format!("{ep_idx}:single");
                    if page_dedup.should_record_page(
                        ep.dedup_unchanged,
                        &origin,
                        &ep.channel,
                        &account,
                        stream_id,
                        pk,
                        &body,
                    ) && !record_http_body(
                            &writer,
                            &stop,
                            stream_id,
                            &origin,
                            &ep.channel,
                            &account,
                            status,
                            body,
                        )
                    {
                        return;
                    }
                }
                PaginationSpec::Cursor {
                    cursor_param,
                    cursor_field,
                    limit,
                    eof_field,
                    has_next_field,
                    full_walk_once,
                    stamp_genesis,
                } => {
                    let full_walk = *stamp_genesis || !*full_walk_once || !genesis_done[ep_idx];
                    let history_walk_id =
                        format!("{origin}:{stream_id}:{ep_idx}:{}", clock::now().wall_ns);
                    let mut cursor: Option<String> = None;
                    let mut seen_cursors: BTreeSet<String> = BTreeSet::new();
                    let mut page_num: usize = 0;
                    let mut walk_completed_cleanly = false;
                    loop {
                        if stop.is_stopped() {
                            return;
                        }
                        let with_limit = append_query_param(&ep.path, "limit", &limit.to_string());
                        let target = match &cursor {
                            Some(c) => append_query_param(
                                &with_limit,
                                cursor_param,
                                &percent_encode_query(c),
                            ),
                            None => with_limit,
                        };
                        let Ok(hdrs) =
                            sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                        else {
                            break;
                        };
                        if *stamp_genesis
                            && !append_or_stop(
                                &writer,
                                &stop,
                                Record::Frame {
                                    stream_id,
                                    origin: "capture".to_owned(),
                                    channel: "history/request".to_owned(),
                                    account: account.clone(),
                                    direction: Direction::Out,
                                    kind: 1,
                                    payload: serde_json::to_vec(
                                        &json!({ "schema": 1, "origin": origin,
                                "channel": ep.channel, "target": target, "base_path": ep.path,
                                "cursor": cursor, "cursor_param": cursor_param, "limit": limit,
                                "walk_id": history_walk_id, "page": page_num + 1 }),
                                    )
                                    .expect("history request JSON"),
                                },
                            )
                        {
                            return;
                        }
                        let Ok(resp) = pool.get(
                            &rate_key, priority, &governor, host, 443, &target, &hdrs, &trust,
                            &stop,
                        ) else {
                            break;
                        };
                        let status = resp.status;
                        if !status_accepted(status, &ep.accept_statuses) {
                            log_http_status_once(
                                &mut err_log_seen,
                                &origin,
                                &ep.channel,
                                status,
                                &target,
                            );
                            break;
                        }
                        let Ok((_, body)) = gunzip_strict(resp) else {
                            break;
                        };
                        let val = match serde_json::from_slice::<Value>(&body) {
                            Ok(v) => v,
                            Err(_) => break,
                        };
                        page_num += 1;
                        handle_page(&body, &val, page_num);
                        let eof_flag = match eof_field.as_deref() {
                            Some(ef) => val.get(ef).and_then(Value::as_bool) == Some(true),
                            None => false,
                        };
                        let has_next_ok = match has_next_field.as_deref() {
                            Some(hf) => val.get(hf).and_then(Value::as_bool) == Some(true),
                            None => true,
                        };
                        let next_cursor = if eof_flag || !has_next_ok {
                            None
                        } else {
                            val.get(cursor_field.as_str())
                                .or_else(|| val.get("cursor"))
                                .and_then(Value::as_str)
                                .filter(|s| !s.is_empty())
                                .map(str::to_owned)
                        };
                        let page_eof = eof_flag || next_cursor.is_none();
                        let reached_genesis = *stamp_genesis && full_walk && page_eof;
                        let kind = if reached_genesis {
                            FRAME_KIND_HISTORY_COMPLETE
                        } else {
                            status
                        };
                        let pk = format!("{ep_idx}:p{page_num}");
                        let must_record = *stamp_genesis
                            || reached_genesis
                            || page_dedup.should_record_page(
                                ep.dedup_unchanged,
                                &origin,
                                &ep.channel,
                                &account,
                                stream_id,
                                pk,
                                &body,
                            );
                        if must_record
                            && !record_http_body(
                                &writer,
                                &stop,
                                stream_id,
                                &origin,
                                &ep.channel,
                                &account,
                                kind,
                                body,
                            )
                        {
                            return;
                        }
                        if page_eof {
                            walk_completed_cleanly = true;
                            if full_walk {
                                genesis_done[ep_idx] = true;
                            }
                            break;
                        }
                        if !full_walk {
                            break;
                        }
                        match next_cursor {
                            Some(c) if seen_cursors.insert(c.clone()) => cursor = Some(c),
                            _ => break,
                        }
                    }
                    ep_walk_completed = walk_completed_cleanly;
                }
                PaginationSpec::Offset {
                    limit,
                    array_field,
                    full_walk_once,
                } => {
                    let full_walk = !*full_walk_once || !genesis_done[ep_idx];
                    let mut offset: usize = 0;
                    let mut page_num: usize = 0;
                    let mut walk_completed_cleanly = false;
                    loop {
                        if stop.is_stopped() {
                            return;
                        }
                        let with_limit = append_query_param(&ep.path, "limit", &limit.to_string());
                        let target = append_query_param(&with_limit, "offset", &offset.to_string());
                        let Ok(hdrs) =
                            sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                        else {
                            break;
                        };
                        let Ok(resp) = pool.get(
                            &rate_key, priority, &governor, host, 443, &target, &hdrs, &trust,
                            &stop,
                        ) else {
                            break;
                        };
                        let status = resp.status;
                        if !status_accepted(status, &ep.accept_statuses) {
                            log_http_status_once(
                                &mut err_log_seen,
                                &origin,
                                &ep.channel,
                                status,
                                &target,
                            );
                            break;
                        }
                        let Ok((_, body)) = gunzip_strict(resp) else {
                            break;
                        };
                        let mut page_len: usize = 0;
                        if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                            let arr_opt = if array_field.is_empty() {
                                val.as_array()
                            } else {
                                val.get(array_field.as_str()).and_then(Value::as_array)
                            };
                            if let Some(arr) = arr_opt {
                                page_len = arr.len();
                            }
                            page_num += 1;
                            handle_page(&body, &val, page_num);
                        }
                        let pk = format!("{ep_idx}:off{offset}");
                        if page_dedup.should_record_page(
                            ep.dedup_unchanged,
                            &origin,
                            &ep.channel,
                            &account,
                            stream_id,
                            pk,
                            &body,
                        ) && !record_http_body(
                                &writer,
                                &stop,
                                stream_id,
                                &origin,
                                &ep.channel,
                                &account,
                                status,
                                body,
                            )
                        {
                            return;
                        }
                        if page_len < *limit {
                            walk_completed_cleanly = true;
                            if full_walk {
                                genesis_done[ep_idx] = true;
                            }
                            break;
                        }
                        if !full_walk {
                            break;
                        }
                        let Some(next_off) = offset.checked_add(page_len) else {
                            break;
                        };
                        offset = next_off;
                    }
                    ep_walk_completed = walk_completed_cleanly;
                }
                PaginationSpec::PageToken {
                    token_param,
                    token_field,
                } => {
                    let mut token: Option<String> = None;
                    let mut seen_tokens: BTreeSet<String> = BTreeSet::new();
                    let mut page_num: usize = 0;
                    loop {
                        if stop.is_stopped() {
                            return;
                        }
                        let target = match &token {
                            Some(tok) => append_query_param(
                                &ep.path,
                                token_param,
                                &percent_encode_query(tok),
                            ),
                            None => ep.path.clone(),
                        };
                        let Ok(hdrs) =
                            sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                        else {
                            break;
                        };
                        let Ok(resp) = pool.get(
                            &rate_key, priority, &governor, host, 443, &target, &hdrs, &trust,
                            &stop,
                        ) else {
                            break;
                        };
                        let status = resp.status;
                        if !status_accepted(status, &ep.accept_statuses) {
                            log_http_status_once(
                                &mut err_log_seen,
                                &origin,
                                &ep.channel,
                                status,
                                &target,
                            );
                            break;
                        }
                        let Ok((_, body)) = gunzip_strict(resp) else {
                            break;
                        };
                        let next_tok = match serde_json::from_slice::<Value>(&body) {
                            Ok(val) => {
                                page_num += 1;
                                handle_page(&body, &val, page_num);
                                val.get(token_field.as_str())
                                    .and_then(Value::as_str)
                                    .filter(|s| !s.is_empty())
                                    .map(str::to_owned)
                            }
                            Err(_) => None,
                        };
                        let pk = format!("{ep_idx}:tok{page_num}");
                        if page_dedup.should_record_page(
                            ep.dedup_unchanged,
                            &origin,
                            &ep.channel,
                            &account,
                            stream_id,
                            pk,
                            &body,
                        ) && !record_http_body(
                                &writer,
                                &stop,
                                stream_id,
                                &origin,
                                &ep.channel,
                                &account,
                                status,
                                body,
                            )
                        {
                            return;
                        }
                        match next_tok {
                            Some(tok) if seen_tokens.insert(tok.clone()) => token = Some(tok),
                            _ => break,
                        }
                    }
                }
                PaginationSpec::PerAccountWallet {
                    path_template,
                    cursor_param,
                    cursor_path,
                    limit,
                    stamp_genesis,
                } => {
                    // Wait briefly on cycle 0 for `LiveDiscovery` lane's `rest/accounts` to publish
                    // wallet UUIDs rather than sleeping a full poll interval.
                    let mut wallets = wallet_bus.snapshot();
                    if wallets.is_empty() && cycle == 0 {
                        for _ in 0..20 {
                            if stop.is_stopped() {
                                return;
                            }
                            stop.sleep_interruptible(Duration::from_millis(250));
                            wallets = wallet_bus.snapshot();
                            if !wallets.is_empty() {
                                break;
                            }
                        }
                    }
                    if wallets.is_empty() {
                        continue;
                    }
                    let any_needs_genesis =
                        wallets.iter().any(|u| !wallet_genesis_done.contains(u));
                    let mut all_wallets_eof = true;
                    for (w_idx, uuid) in wallets.iter().enumerate() {
                        let is_last_wallet = w_idx + 1 == wallets.len();
                        let full_walk = !wallet_genesis_done.contains(uuid);
                        let base_path = substitute_uuid_template(path_template, uuid);
                        let mut cursor: Option<String> = None;
                        let mut seen_cursors: BTreeSet<String> = BTreeSet::new();
                        let mut wallet_eof = false;
                        loop {
                            if stop.is_stopped() {
                                return;
                            }
                            let with_limit =
                                append_query_param(&base_path, "limit", &limit.to_string());
                            let target = match &cursor {
                                Some(c) => append_query_param(
                                    &with_limit,
                                    cursor_param,
                                    &percent_encode_query(c),
                                ),
                                None => with_limit,
                            };
                            let Ok(hdrs) = sign_headers(
                                &creds,
                                &origin,
                                "GET",
                                host,
                                &target,
                                ep.require_auth,
                            ) else {
                                break;
                            };
                            let Ok(resp) = pool.get(
                                &rate_key, priority, &governor, host, 443, &target, &hdrs, &trust,
                                &stop,
                            ) else {
                                break;
                            };
                            let status = resp.status;
                            if !status_accepted(status, &ep.accept_statuses) {
                                log_http_status_once(
                                    &mut err_log_seen,
                                    &origin,
                                    &ep.channel,
                                    status,
                                    &target,
                                );
                                break;
                            }
                            let Ok((_, body)) = gunzip_strict(resp) else {
                                break;
                            };
                            let val = match serde_json::from_slice::<Value>(&body) {
                                Ok(v) => v,
                                Err(_) => break,
                            };
                            let next_cursor =
                                extract_nested_str(&val, cursor_path).map(str::to_owned);
                            let page_eof = next_cursor.is_none();
                            // Stamp `FRAME_KIND_HISTORY_COMPLETE` strictly once ALL wallets in this
                            // pass reach EOF cleanly (fail-closed if any wallet failed mid-walk!).
                            let stamp_complete = *stamp_genesis
                                && any_needs_genesis
                                && is_last_wallet
                                && page_eof
                                && all_wallets_eof;
                            let kind = if stamp_complete {
                                FRAME_KIND_HISTORY_COMPLETE
                            } else {
                                status
                            };
                            if !record_http_body(
                                &writer,
                                &stop,
                                stream_id,
                                &origin,
                                &ep.channel,
                                &account,
                                kind,
                                body,
                            ) {
                                return;
                            }
                            if page_eof {
                                wallet_eof = true;
                                if full_walk {
                                    wallet_genesis_done.insert(uuid.clone());
                                }
                                break;
                            }
                            if !full_walk {
                                break;
                            }
                            match next_cursor {
                                Some(c) if seen_cursors.insert(c.clone()) => cursor = Some(c),
                                _ => break,
                            }
                        }
                        if !wallet_eof {
                            all_wallets_eof = false;
                        }
                    }
                    if any_needs_genesis && all_wallets_eof {
                        genesis_done[ep_idx] = true;
                    }
                }
            }

            if ep.extract_symbols.is_some() {
                if ep_walk_completed {
                    symbol_bus.publish_source_complete(&ep.channel, &ep_symbols);
                } else if !ep_symbols.is_empty() {
                    symbol_bus.publish_merge(&ep_symbols);
                }
            }

            // Close pre-cutoff historical market settlement results (`B2` Kalshi inception):
            // batch-fetch `/trade-api/v2/historical/markets?tickers=...` for every newly seen
            // pre-cutoff ticker from `rest/historical_fills` / `rest/historical_positions`.
            if !ep_historical_tickers.is_empty() {
                let mut novel: Vec<String> = Vec::new();
                for t in ep_historical_tickers {
                    if fetched_historical_tickers.insert(t.clone()) {
                        novel.push(t);
                    }
                }
                for chunk in novel.chunks(50) {
                    if stop.is_stopped() {
                        return;
                    }
                    let csv = chunk.join(",");
                    let path = format!(
                        "/trade-api/v2/historical/markets?tickers={}",
                        percent_encode_query(&csv)
                    );
                    let Ok(hdrs) = sign_headers(&creds, &origin, "GET", host, &path, false) else {
                        continue;
                    };
                    let Ok(resp) = pool.get(
                        &rate_key, priority, &governor, host, 443, &path, &hdrs, &trust, &stop,
                    ) else {
                        continue;
                    };
                    if resp.status != 200 {
                        for t in chunk {
                            fetched_historical_tickers.remove(t);
                        }
                        continue;
                    }
                    let Ok((_, body)) = gunzip_strict(resp) else {
                        continue;
                    };
                    if !record_http_body(
                        &writer,
                        &stop,
                        stream_id,
                        &origin,
                        "rest/historical_markets",
                        &account,
                        200,
                        body,
                    ) {
                        return;
                    }
                }
            }
        }

        if let Some(n) = cycle.checked_add(1) {
            cycle = n;
        } else {
            cycle = 1;
        }
        stop.sleep_interruptible(Duration::from_secs(manifest.poll_interval_secs.max(1)));
    }
}

// ================================================================================================
// Engine 2: Generic Diff-Chunked Sharded WebSocket Worker (ZERO venue names!)
// ================================================================================================

fn sign_ws_jwt(creds: &Credentials, origin: &str) -> Result<Option<String>, String> {
    match creds.get(origin) {
        Some(signer) => signer
            .sign_coinbase_ws_jwt()
            .map_err(|err| format!("jwt sign error: {err}")),
        None => Ok(None),
    }
}

#[allow(clippy::too_many_arguments)]
fn record_ws_out(
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stream_id: u64,
    origin: &str,
    channel: &str,
    account: &str,
    payload: Vec<u8>,
) {
    let _ = append_with_known_class(
        sink,
        stop,
        clock::now(),
        Record::Frame {
            stream_id,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: account.to_owned(),
            direction: Direction::Out,
            kind: 1,
            payload,
        },
        StorageClass::Permanent,
    );
}

#[allow(clippy::too_many_arguments)]
fn send_ws_init(
    ws: &mut WsConnection,
    spec: &WsStreamSpec,
    origin: &str,
    account: &str,
    stream_id: u64,
    shard_info: Option<(usize, usize)>,
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    creds: &Credentials,
    authed: bool,
    cmd_id: &mut u64,
) -> Result<(), String> {
    let mut channels: Vec<&str> = spec.global_channels.iter().map(String::as_str).collect();
    if authed {
        for ch in &spec.authed_channels {
            channels.push(ch.as_str());
        }
    }
    if channels.is_empty() {
        return Ok(());
    }
    match &spec.grammar {
        WsSubscribeGrammar::JsonCmdParams {
            extra_params,
            server_shard,
            ..
        } => {
            let mut params = serde_json::Map::new();
            params.insert("channels".to_owned(), json!(channels));
            for (k, v) in extra_params {
                params.insert(k.clone(), json!(v));
            }
            if *server_shard {
                if let Some((shard_idx, shard_count)) = shard_info {
                    if shard_count > 1 {
                        params.insert("shard_factor".to_owned(), json!(shard_count));
                        params.insert("shard_key".to_owned(), json!(shard_idx));
                    }
                }
            }
            let msg = json!({
                "id": *cmd_id,
                "cmd": "subscribe",
                "params": Value::Object(params)
            });
            *cmd_id += 1;
            let text = msg.to_string();
            ws.send_text_nonblocking_safe(&text)
                .map_err(|e| format!("ws send init: {e}"))?;
            record_ws_out(
                sink,
                stop,
                stream_id,
                origin,
                &spec.channel,
                account,
                text.into_bytes(),
            );
            Ok(())
        }
        WsSubscribeGrammar::NestedSubscribeObject {
            type_field,
            symbol_field,
            empty_symbol_channels,
            ..
        } => {
            for ch in channels {
                let mut inner = serde_json::Map::new();
                inner.insert("requestId".to_owned(), json!(format!("init-{}", *cmd_id)));
                inner.insert(type_field.clone(), json!(ch));
                if empty_symbol_channels.iter().any(|c| c == ch) {
                    inner.insert(symbol_field.clone(), json!([]));
                }
                let sub = json!({ "subscribe": Value::Object(inner) });
                *cmd_id += 1;
                let text = sub.to_string();
                ws.send_text_nonblocking_safe(&text)
                    .map_err(|e| format!("ws send init: {e}"))?;
                record_ws_out(
                    sink,
                    stop,
                    stream_id,
                    origin,
                    &spec.channel,
                    account,
                    text.into_bytes(),
                );
            }
            Ok(())
        }
        WsSubscribeGrammar::TypedChannelEnvelope { .. } => {
            let need_jwt = matches!(
                spec.auth_mode,
                WsAuthMode::PerMessageJwt | WsAuthMode::RequiredPerMessageJwt
            );
            for ch in channels {
                let redacted = json!({ "type": "subscribe", "channel": ch });
                let mut sub = redacted.clone();
                if need_jwt {
                    if let Some(tok) = sign_ws_jwt(creds, origin)? {
                        sub["jwt"] = json!(tok);
                    }
                }
                ws.send_text_nonblocking_safe(&sub.to_string())
                    .map_err(|e| format!("ws send init: {e}"))?;
                record_ws_out(
                    sink,
                    stop,
                    stream_id,
                    origin,
                    &spec.channel,
                    account,
                    redacted.to_string().into_bytes(),
                );
            }
            Ok(())
        }
    }
}

/// Assign WebSocket upgrade dial priority strictly from declarative [`WsStreamSpec`] properties:
/// private authenticated account/order/margin streams (`OrderSubmit`) may draw from emergency
/// `cancel_reserve` so dynamic public L2 book pools (`HistoryBackfill`) can never 429-starve them.
fn ws_dial_priority(spec: &WsStreamSpec) -> Priority {
    let is_private_auth = matches!(
        spec.auth_mode,
        WsAuthMode::RequiredHeader | WsAuthMode::RequiredPerMessageJwt
    );
    if !spec.uses_discovered_symbols && is_private_auth {
        Priority::OrderSubmit
    } else if !spec.uses_discovered_symbols {
        Priority::LiveDiscovery
    } else {
        Priority::HistoryBackfill
    }
}

/// Lock-free O(1) check whether a slot needs to snapshot `SymbolBus` and sync diffs.
#[allow(clippy::too_many_arguments)]
fn slot_needs_sync(
    assignment: WsSlotAssignment,
    cur_ver: u64,
    cur_rewrite_epoch: u64,
    cur_len: usize,
    last_synced_ver: u64,
    last_synced_rewrite_epoch: u64,
    last_synced_len: usize,
    sync_pending: bool,
) -> bool {
    if sync_pending {
        return true;
    }
    if last_synced_ver == cur_ver {
        return false;
    }
    if last_synced_rewrite_epoch != cur_rewrite_epoch {
        return true;
    }
    match assignment {
        WsSlotAssignment::HashShard { .. } => true,
        WsSlotAssignment::RangeSlot { slot_idx, capacity } => {
            let Some(start) = slot_idx.checked_mul(capacity) else {
                return false;
            };
            let end = match start.checked_add(capacity) {
                Some(e) => e.min(cur_len),
                None => cur_len,
            };
            cur_len > start && last_synced_len < end
        }
    }
}

/// Returns `true` if an inbound WS frame clears an in-flight subscription window for `grammar`.
fn payload_acks_subscription(grammar: &WsSubscribeGrammar, frame_kind: u16, payload: &[u8]) -> bool {
    match grammar {
        WsSubscribeGrammar::JsonCmdParams { .. } => {
            frame_kind == 1
                && (payload.windows(12).any(|w| w == b"\"subscribed\"")
                    || payload.windows(4).any(|w| w == b"\"ok\"")
                    || payload.windows(7).any(|w| w == b"\"error\""))
        }
        WsSubscribeGrammar::NestedSubscribeObject { .. }
        | WsSubscribeGrammar::TypedChannelEnvelope { .. } => frame_kind == 1 || frame_kind == 2,
    }
}

/// Send at most ONE chunk of subscription additions or removals so the caller returns immediately
/// to the `poll(2)` reactor to drain server acks and initial snapshots (eliminating Kalshi
/// `code: 25` subscription buffer overflows without multiplying TCP sockets).
///
/// Returns `Ok(true)` if a chunk was transmitted (caller sets `in_flight_sub_since` and keeps
/// `sync_pending = true`), or `Ok(false)` when `subscribed` matches `live_set`.
#[allow(clippy::too_many_arguments)]
fn sync_ws_symbol_diff(
    ws: &mut WsConnection,
    spec: &WsStreamSpec,
    origin: &str,
    account: &str,
    stream_id: u64,
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    creds: &Credentials,
    authed: bool,
    shard_idx: usize,
    live_set: &BTreeSet<String>,
    subscribed: &mut BTreeSet<String>,
    ob_sid: Option<u64>,
    cmd_id: &mut u64,
    subs_sent: &mut usize,
) -> Result<bool, String> {
    if !spec.uses_discovered_symbols || live_set.is_empty() {
        return Ok(false);
    }
    let to_add: Vec<String> = live_set.difference(subscribed).cloned().collect();
    let chunk_size = spec.chunk_size.max(1);
    if !to_add.is_empty() {
        let channels_per_chunk = match &spec.grammar {
            WsSubscribeGrammar::JsonCmdParams { .. } => 1usize,
            WsSubscribeGrammar::NestedSubscribeObject {
                symbol_channels, ..
            }
            | WsSubscribeGrammar::TypedChannelEnvelope {
                symbol_channels, ..
            } => symbol_channels.len(),
        };
        let msgs_needed = to_add.len().div_ceil(chunk_size) * channels_per_chunk;
        if let Some(max_subs) = spec.max_subs_per_connection {
            if *subs_sent + msgs_needed > max_subs {
                return Err("ws subscription budget requires consolidated reconnect".to_owned());
            }
        }
    }

    match &spec.grammar {
        WsSubscribeGrammar::JsonCmdParams {
            symbol_field,
            symbol_channels,
            symbol_requires_auth,
            delete_action,
            ..
        } => {
            if (*symbol_requires_auth && !authed) || symbol_channels.is_empty() {
                return Ok(false);
            }
            if let Some(chunk) = to_add.chunks(chunk_size).next() {
                let mut params = serde_json::Map::new();
                params.insert("channels".to_owned(), json!(symbol_channels));
                params.insert(symbol_field.clone(), json!(chunk));
                let msg = json!({
                    "id": *cmd_id,
                    "cmd": "subscribe",
                    "params": Value::Object(params)
                });
                *cmd_id += 1;
                *subs_sent += 1;
                let text = msg.to_string();
                ws.send_text_nonblocking_safe(&text)
                    .map_err(|e| format!("ws send add: {e}"))?;
                record_ws_out(
                    sink,
                    stop,
                    stream_id,
                    origin,
                    &spec.channel,
                    account,
                    text.into_bytes(),
                );
                for s in chunk {
                    subscribed.insert(s.clone());
                }
                return Ok(true);
            }
            if let (Some(sid), Some(del_act)) = (ob_sid, delete_action.as_deref()) {
                let to_remove: Vec<String> = subscribed.difference(live_set).cloned().collect();
                if let Some(chunk) = to_remove.chunks(chunk_size).next() {
                    let mut params = serde_json::Map::new();
                    params.insert("sid".to_owned(), json!(sid));
                    params.insert("action".to_owned(), json!(del_act));
                    params.insert(symbol_field.clone(), json!(chunk));
                    let msg = json!({
                        "id": *cmd_id,
                        "cmd": "update_subscription",
                        "params": Value::Object(params)
                    });
                    *cmd_id += 1;
                    let text = msg.to_string();
                    ws.send_text_nonblocking_safe(&text)
                        .map_err(|e| format!("ws send del: {e}"))?;
                    record_ws_out(
                        sink,
                        stop,
                        stream_id,
                        origin,
                        &spec.channel,
                        account,
                        text.into_bytes(),
                    );
                    for s in chunk {
                        subscribed.remove(s);
                    }
                    return Ok(true);
                }
            }
            Ok(false)
        }
        WsSubscribeGrammar::NestedSubscribeObject {
            type_field,
            symbol_field,
            symbol_channels,
            ..
        } => {
            if symbol_channels.is_empty() {
                return Ok(false);
            }
            if let Some(chunk) = to_add.chunks(chunk_size).next() {
                for ch in symbol_channels {
                    let mut inner = serde_json::Map::new();
                    inner.insert(
                        "requestId".to_owned(),
                        json!(format!("s{shard_idx}-{}", *cmd_id)),
                    );
                    inner.insert(type_field.clone(), json!(ch));
                    inner.insert(symbol_field.clone(), json!(chunk));
                    let msg = json!({ "subscribe": Value::Object(inner) });
                    *cmd_id += 1;
                    *subs_sent += 1;
                    let text = msg.to_string();
                    ws.send_text_nonblocking_safe(&text)
                        .map_err(|e| format!("ws send add: {e}"))?;
                    record_ws_out(
                        sink,
                        stop,
                        stream_id,
                        origin,
                        &spec.channel,
                        account,
                        text.into_bytes(),
                    );
                }
                for s in chunk {
                    subscribed.insert(s.clone());
                }
                return Ok(true);
            }
            Ok(false)
        }
        WsSubscribeGrammar::TypedChannelEnvelope {
            symbol_field,
            symbol_channels,
        } => {
            if symbol_channels.is_empty() {
                return Ok(false);
            }
            let need_jwt = matches!(
                spec.auth_mode,
                WsAuthMode::PerMessageJwt | WsAuthMode::RequiredPerMessageJwt
            );
            if let Some(chunk) = to_add.chunks(chunk_size).next() {
                for ch in symbol_channels {
                    let mut redacted = serde_json::Map::new();
                    redacted.insert("type".to_owned(), json!("subscribe"));
                    redacted.insert(symbol_field.clone(), json!(chunk));
                    redacted.insert("channel".to_owned(), json!(ch));
                    let mut sub = redacted.clone();
                    if need_jwt {
                        if let Some(tok) = sign_ws_jwt(creds, origin)? {
                            sub.insert("jwt".to_owned(), json!(tok));
                        }
                    }
                    *subs_sent += 1;
                    ws.send_text_nonblocking_safe(&Value::Object(sub).to_string())
                        .map_err(|e| format!("ws send add: {e}"))?;
                    record_ws_out(
                        sink,
                        stop,
                        stream_id,
                        origin,
                        &spec.channel,
                        account,
                        Value::Object(redacted).to_string().into_bytes(),
                    );
                }
                for s in chunk {
                    subscribed.insert(s.clone());
                }
                return Ok(true);
            }
            Ok(false)
        }
    }
}

struct LiveWsConn {
    ws: WsConnection,
    _guard: Option<HandleGuard>,
    stream_id: u64,
    subscribed: BTreeSet<String>,
    last_synced_version: u64,
    last_synced_rewrite_epoch: u64,
    last_synced_bus_len: usize,
    sync_pending: bool,
    in_flight_sub_since: Option<Instant>,
    subs_sent: usize,
    cmd_id: u64,
    ob_sid: Option<u64>,
    seen_first_in: bool,
    last_activity: Instant,
    last_ping: Instant,
}

struct ReactorSlot {
    slot_idx: usize,
    conn: Option<LiveWsConn>,
    next_dial_at: Instant,
    backoff: Duration,
}

#[allow(clippy::too_many_arguments)]
fn dial_nonblocking_ws(
    origin: &str,
    account: &str,
    spec: &WsStreamSpec,
    host: &str,
    shard_info: Option<(usize, usize)>,
    creds: &Credentials,
    trust: &TrustStore,
    governor: &RateGovernor,
    authed: bool,
    primary_stream_id: &mut Option<u64>,
    stream_alloc: &AtomicU64,
    sink: &AsyncTapeSink,
    stop: &StopSignal,
) -> Result<LiveWsConn, String> {
    let ws_dial_key = RateGovernor::ws_dial_bucket_key(origin);
    let mut hdrs = match spec.auth_mode {
        WsAuthMode::RequiredHeader => sign_headers(creds, origin, "GET", host, &spec.path, true)?,
        WsAuthMode::OptionalHeader => sign_headers(creds, origin, "GET", host, &spec.path, false)?,
        WsAuthMode::None | WsAuthMode::PerMessageJwt | WsAuthMode::RequiredPerMessageJwt => {
            Vec::new()
        }
    };
    if let Some(ref proto) = spec.subprotocol {
        hdrs.push(Header::plain("Sec-WebSocket-Protocol", proto));
    }
    let mut handle_guard = None;
    let mut ws = match WsConnection::connect_interruptible(
        host,
        443,
        &spec.path,
        &hdrs,
        trust,
        CONNECT_TIMEOUT,
        Some(WS_POLL_SLICE),
        stop.flag(),
        |sock| {
            handle_guard = Some(stop.register(ShutdownHandle::of(sock)?));
            Ok(())
        },
    ) {
        Ok(ws) => {
            governor.observe_status_and_headers(&ws_dial_key, 200, None, None, None);
            ws
        }
        Err(err) => {
            if let Some(rej) = err
                .get_ref()
                .and_then(|inner| inner.downcast_ref::<wire::ws::WsUpgradeRejected>())
            {
                if rej.status == Some(429) {
                    governor.observe_status_and_headers(
                        &ws_dial_key,
                        429,
                        rej.retry_after_secs,
                        Some(0),
                        None,
                    );
                }
            }
            return Err(format!("connect {host}: {err}"));
        }
    };
    ws.set_nonblocking(true)
        .map_err(|err| format!("set_nonblocking: {err}"))?;
    let stream_id = match primary_stream_id.take() {
        Some(id) => id,
        None => stream_alloc.fetch_add(1, Ordering::Relaxed),
    };
    let mut cmd_id: u64 = 1;
    send_ws_init(
        &mut ws,
        spec,
        origin,
        account,
        stream_id,
        shard_info,
        sink,
        stop,
        creds,
        authed,
        &mut cmd_id,
    )?;
    let now = Instant::now();
    Ok(LiveWsConn {
        ws,
        _guard: handle_guard,
        stream_id,
        subscribed: BTreeSet::new(),
        last_synced_version: u64::MAX,
        last_synced_rewrite_epoch: u64::MAX,
        last_synced_bus_len: 0,
        sync_pending: spec.uses_discovered_symbols,
        in_flight_sub_since: None,
        subs_sent: 0,
        cmd_id,
        ob_sid: None,
        seen_first_in: false,
        last_activity: now,
        last_ping: now,
    })
}

enum WsFrameAction {
    Continue,
    Reconnect,
    Stop,
}

struct WsFrameOutcome {
    action: WsFrameAction,
    sub_acked: bool,
}

/// Extract a Unix epoch second close timestamp (`close time`) from listing declaration params.
fn extract_close_ts_secs(params: &[exact::schema::Param]) -> Option<u64> {
    let bill = exact::num::PosMag::from_u64(1_000_000_000).expect("1e9 != 0");
    for p in params {
        if p.quantity.id().code() == b"close time" {
            if let exact::schema::ParamValue::Instant { value } = &p.value {
                match value.ticks_ns() {
                    exact::num::Int::Zero => return Some(0),
                    exact::num::Int::Of {
                        sign: exact::num::Sign::Pos,
                        mag,
                    } => {
                        let secs = mag.as_mag().div_rem(&bill).quot;
                        if let exact::num::Mag::Small { value: s } = secs {
                            return Some(s);
                        }
                    }
                    exact::num::Int::Of {
                        sign: exact::num::Sign::Neg,
                        ..
                    } => return None,
                }
            }
        }
    }
    None
}

/// Feed EVERY newly declared or activated listing directly from live non-rolling WebSocket
/// lifecycle frames (including multi-leg `multivariate_market_lifecycle` combinations, which carry
/// live SBE L2 orderbook snapshots and deltas) into the origin's [`SymbolBus`] so dynamic/sharded
/// orderbook pools subscribe in sub-millisecond time and retire cleanly on close/settlement/expiry.
fn publish_ws_lifecycle_symbols(
    origin: &str,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    symbol_bus: &SymbolBus,
) {
    let Ok(events) = codec::decode_frame(origin, channel, account, stream_id, payload) else {
        return;
    };
    for ev in &events {
        match ev {
            view::Event::ListingDeclared {
                listing, params, ..
            } => {
                if let Ok(code) = std::str::from_utf8(listing.id().code()) {
                    let close_ts = extract_close_ts_secs(params);
                    symbol_bus.publish_live_declared_with_expiry(code, close_ts);
                }
            }
            view::Event::LifecycleSignal { target, kind, .. } => {
                if let Ok(code) = std::str::from_utf8(target.id().code()) {
                    match kind {
                        view::LifecycleKind::Created
                        | view::LifecycleKind::Activated
                        | view::LifecycleKind::Resumed => {
                            symbol_bus.publish_live_declared(code);
                        }
                        view::LifecycleKind::Closed | view::LifecycleKind::Finalized => {
                            symbol_bus.retire_live_declared(code);
                        }
                        view::LifecycleKind::Halted | view::LifecycleKind::CorporateAction => {}
                    }
                }
            }
            view::Event::SettlementFinalized { listing } => {
                if let Ok(code) = std::str::from_utf8(listing.id().code()) {
                    symbol_bus.retire_live_declared(code);
                }
            }
            view::Event::AgreementTerms { .. }
            | view::Event::AccountTerms { .. }
            | view::Event::AccountLifecycle { .. }
            | view::Event::VenueTermDeclared(_)
            | view::Event::BookSnapshot { .. }
            | view::Event::BookUpdates { .. }
            | view::Event::TradePrint { .. }
            | view::Event::RfqSignal { .. }
            | view::Event::Determination { .. }
            | view::Event::StreamTick { .. }
            | view::Event::OfficialRelease { .. }
            | view::Event::ClockReading { .. }
            | view::Event::BalanceAttested { .. }
            | view::Event::PositionAttested { .. }
            | view::Event::CashPosting { .. }
            | view::Event::HistoryWindow { .. }
            | view::Event::AccountEvidence { .. }
            | view::Event::PositionEvidence { .. }
            | view::Event::Fill { .. }
            | view::Event::OrderState { .. }
            | view::Event::SourceServed { .. }
            | view::Event::AccountSourceServed { .. }
            | view::Event::SourceUnavailable { .. }
            | view::Event::Maintenance { .. }
            | view::Event::WordStated { .. }
            | view::Event::OrderSubmitted { .. }
            | view::Event::OrderDispatched { .. }
            | view::Event::ForecastIssued { .. } => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn process_ws_payload(
    origin: &str,
    spec: &WsStreamSpec,
    account: &str,
    stream_id: u64,
    frame_kind: u16,
    stamp: tape::clock::Stamp,
    ob_sid: &mut Option<u64>,
    seen_first_in: &mut bool,
    sink: &AsyncTapeSink,
    symbol_bus: &SymbolBus,
    governing: &GoverningQueue,
    stop: &StopSignal,
    payload: Vec<u8>,
) -> WsFrameOutcome {
    let sub_acked = payload_acks_subscription(&spec.grammar, frame_kind, &payload);
    let mut should_reconnect = false;
    if frame_kind == 1 {
        if ob_sid.is_none() {
            if let WsSubscribeGrammar::JsonCmdParams {
                symbol_channels, ..
            } = &spec.grammar
            {
                if !symbol_channels.is_empty() {
                    if let Ok(v) = serde_json::from_slice::<Value>(&payload) {
                        if v.get("type").and_then(Value::as_str) == Some("subscribed") {
                            if let Some(m) = v.get("msg") {
                                if let Some(ch) = m.get("channel").and_then(Value::as_str) {
                                    if symbol_channels.iter().any(|sc| sc == ch) {
                                        *ob_sid = m.get("sid").and_then(Value::as_u64);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Server-initiated unsubscribe or Kalshi subscription buffer overflow (code 25): record
        // the frame verbatim first, then signal a clean reconnect so the stream never sits zombied.
        if payload.windows(14).any(|w| w == b"\"unsubscribed\"")
            || (payload.windows(7).any(|w| w == b"\"error\"")
                && payload.windows(9).any(|w| w == b"\"code\":25"))
        {
            should_reconnect = true;
        }
    }
    let first_frame = !*seen_first_in;
    *seen_first_in = true;
    // Classify in parallel on socket-reader threads (`~50 ns` zero-alloc fast path) so the single
    // serial `tape-writer` thread never blocks compressing `30k+/s` bursts on JSON parsing, while
    // deferring governing URL / lifecycle symbol scans until strictly AFTER `sink.enqueue`!
    let is_rolling = !first_frame
        && codec::frame_is_rolling_market_data(
            origin,
            &spec.channel,
            account,
            frame_kind,
            &payload,
        );
    let post_enqueue_scan = if !is_rolling && frame_kind == 1 {
        Some(payload.clone())
    } else {
        None
    };
    let storage_class = if is_rolling {
        StorageClass::Rolling
    } else {
        StorageClass::Permanent
    };
    if !append_with_known_class(
        sink,
        stop,
        stamp,
        Record::Frame {
            stream_id,
            origin: origin.to_owned(),
            channel: spec.channel.clone(),
            account: account.to_owned(),
            direction: Direction::In,
            kind: frame_kind,
            payload,
        },
        storage_class,
    ) {
        return WsFrameOutcome {
            action: WsFrameAction::Stop,
            sub_acked,
        };
    }
    if let Some(scan_payload) = post_enqueue_scan {
        if scan_payload.windows(4).any(|w| w == b"http") {
            enqueue_governing_from_frame(
                governing,
                origin,
                &spec.channel,
                account,
                stream_id,
                &scan_payload,
                None,
            );
        }
        publish_ws_lifecycle_symbols(
            origin,
            &spec.channel,
            account,
            stream_id,
            &scan_payload,
            symbol_bus,
        );
    }
    WsFrameOutcome {
        action: if should_reconnect {
            WsFrameAction::Reconnect
        } else {
            WsFrameAction::Continue
        },
        sub_acked,
    }
}

/// True `poll(2)`-multiplexed, single-thread, non-blocking WebSocket connection pool reactor.
///
/// Manages an unbounded dynamically scaled pool of `N` non-blocking WebSocket connections on
/// **ONE OS thread** with **ONE shared `WakeablePoll` pipe (2 pipe FDs total)** instead of `N`
/// threads and `2N` pipe FDs, using stable contiguous [`WsSlotAssignment::RangeSlot`] ownership,
/// lock-free `O(1)` per-slot `SymbolBus` sync checks, ack-paced 1-chunk-in-flight subscription
/// flow control, priority-tiered non-blocking [`RateGovernor`] dial pacing, burst
/// `drain_available`, and zero-stall [`AsyncTapeSink`] enqueueing.
#[allow(clippy::too_many_arguments)]
pub fn run_dynamic_ws_pool(
    origin: String,
    spec: WsStreamSpec,
    host: String,
    mut primary_stream_id: Option<u64>,
    stream_alloc: Arc<AtomicU64>,
    sink: Arc<AsyncTapeSink>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    symbol_bus: Arc<SymbolBus>,
    governing: Arc<GoverningQueue>,
    governor: Arc<RateGovernor>,
    poll: WakeablePoll,
    wake: WakeHandle,
    stop: StopSignal,
) {
    let _wake_guard = stop.register_wake(wake);
    let account = creds.account_id(&origin).to_owned();
    let authed = creds.get(&origin).is_some();
    let ws_dial_key = RateGovernor::ws_dial_bucket_key(&origin);
    let dial_priority = ws_dial_priority(&spec);
    let cap = match spec.max_symbols_per_connection {
        Some(c) if c > 0 => c,
        _ => 100,
    };
    let min_slots = spec.shards.max(1);
    let mut slots: Vec<ReactorSlot> = Vec::new();
    let mut last_pool_ver = u64::MAX;
    let mut msg_buf: Vec<WsMessage> = Vec::with_capacity(256);
    let mut dial_err_logged = false;

    while !stop.is_stopped() {
        // 1. Scale slot count monotonically as REST/WS discovers more symbols.
        let (cur_ver, _cur_rewrite_epoch, cur_len) = symbol_bus.state_stamps();
        if cur_ver != last_pool_ver || slots.is_empty() {
            last_pool_ver = cur_ver;
            let needed = if cur_len == 0 {
                if spec.wait_for_symbols {
                    0
                } else {
                    min_slots
                }
            } else {
                cur_len.div_ceil(cap).max(min_slots)
            };
            while slots.len() < needed {
                let idx = slots.len();
                slots.push(ReactorSlot {
                    slot_idx: idx,
                    conn: None,
                    next_dial_at: Instant::now(),
                    backoff: Duration::from_secs(2),
                });
            }
        }

        // 2. Dial up to 2 disconnected slots per tick via non-blocking `RateGovernor::try_acquire`
        //    so active sockets keep draining with zero HOL blocking and private WS never starves.
        let now = Instant::now();
        let mut dials_this_tick: usize = 0;
        let mut any_pending_dial = false;
        for slot in &mut slots {
            if stop.is_stopped() {
                return;
            }
            if slot.conn.is_some() {
                continue;
            }
            let assignment = WsSlotAssignment::RangeSlot {
                slot_idx: slot.slot_idx,
                capacity: cap,
            };
            if spec.wait_for_symbols && !symbol_bus.has_any_for(assignment) {
                continue;
            }
            if now < slot.next_dial_at {
                any_pending_dial = true;
                continue;
            }
            if dials_this_tick >= 2 {
                any_pending_dial = true;
                break;
            }
            if let Some(wait_dur) = governor.try_acquire(&ws_dial_key, dial_priority) {
                slot.next_dial_at = Instant::now() + wait_dur;
                any_pending_dial = true;
                break;
            }
            dials_this_tick += 1;
            let mut slot_primary = if slot.slot_idx == 0 {
                primary_stream_id.take()
            } else {
                None
            };
            match dial_nonblocking_ws(
                &origin,
                &account,
                &spec,
                &host,
                None,
                &creds,
                &trust,
                &governor,
                authed,
                &mut slot_primary,
                &stream_alloc,
                &sink,
                &stop,
            ) {
                Ok(conn) => {
                    slot.conn = Some(conn);
                    slot.backoff = Duration::from_secs(2);
                }
                Err(err) => {
                    if !dial_err_logged && !stop.is_stopped() {
                        dial_err_logged = true;
                        eprintln!(
                            "capture: {origin} {} ws pool dial {host}: {err}",
                            spec.channel
                        );
                    }
                    if slot.slot_idx == 0 && primary_stream_id.is_none() {
                        primary_stream_id = slot_primary;
                    }
                    slot.next_dial_at = Instant::now() + slot.backoff;
                    slot.backoff = next_backoff(slot.backoff);
                }
            }
        }

        // 3. O(1) per-slot sync check + ack-paced 1-chunk-in-flight subscription flow control.
        let (sync_ver, sync_rewrite, sync_len) = symbol_bus.state_stamps();
        let sync_now = Instant::now();
        let mut any_in_flight_sub = false;
        let mut any_ready_pending_sub = false;
        for slot in &mut slots {
            let assignment = WsSlotAssignment::RangeSlot {
                slot_idx: slot.slot_idx,
                capacity: cap,
            };
            let mut drop_conn = false;
            if let Some(ref mut c) = slot.conn {
                if let Some(sent_at) = c.in_flight_sub_since {
                    if sync_now.duration_since(sent_at) >= WS_SUB_ACK_TIMEOUT {
                        c.in_flight_sub_since = None;
                    }
                }
                let needs = slot_needs_sync(
                    assignment,
                    sync_ver,
                    sync_rewrite,
                    sync_len,
                    c.last_synced_version,
                    c.last_synced_rewrite_epoch,
                    c.last_synced_bus_len,
                    c.sync_pending,
                );
                if needs {
                    if c.in_flight_sub_since.is_some() {
                        any_in_flight_sub = true;
                    } else {
                        let (live_set, s_ver, s_rewrite, s_len) =
                            symbol_bus.snapshot_for_stamped(assignment);
                        match sync_ws_symbol_diff(
                            &mut c.ws,
                            &spec,
                            &origin,
                            &account,
                            c.stream_id,
                            &sink,
                            &stop,
                            &creds,
                            authed,
                            slot.slot_idx,
                            &live_set,
                            &mut c.subscribed,
                            c.ob_sid,
                            &mut c.cmd_id,
                            &mut c.subs_sent,
                        ) {
                            Ok(true) => {
                                c.in_flight_sub_since = Some(Instant::now());
                                c.sync_pending = true;
                                any_in_flight_sub = true;
                            }
                            Ok(false) => {
                                c.sync_pending = false;
                                c.last_synced_version = s_ver;
                                c.last_synced_rewrite_epoch = s_rewrite;
                                c.last_synced_bus_len = s_len;
                            }
                            Err(_) => {
                                drop_conn = true;
                            }
                        }
                    }
                } else {
                    // Advance version cursor in O(1) for unchanged filled slots.
                    c.last_synced_version = sync_ver;
                }
            }
            if drop_conn {
                if let Some(old) = slot.conn.take() {
                    record_stream_closed(&sink, &stop, old.stream_id, &origin, "symbol_sync_error");
                }
                slot.next_dial_at = Instant::now() + Duration::from_millis(250);
            }
        }

        // 4. Single multiplexed `poll(2)` across ALL connected slots + the shared wake pipe.
        let ready_slots: Vec<usize> = {
            let mut active_indices: Vec<usize> = Vec::with_capacity(slots.len());
            let mut fds: Vec<BorrowedFd<'_>> = Vec::with_capacity(slots.len());
            for (i, slot) in slots.iter().enumerate() {
                if let Some(ref c) = slot.conn {
                    active_indices.push(i);
                    fds.push(c.ws.socket_fd());
                }
            }
            if fds.is_empty() {
                let wait_dur = if any_pending_dial {
                    Duration::from_millis(100)
                } else {
                    Duration::from_secs(1)
                };
                let _ = poll.wait_wake_only(wait_dur);
                continue;
            }
            let wait_dur = if any_pending_dial || any_in_flight_sub {
                Duration::from_millis(50)
            } else {
                Duration::from_millis(500)
            };
            match poll.wait_many(&fds, wait_dur) {
                Ok((ready_pos, _)) => ready_pos.into_iter().map(|p| active_indices[p]).collect(),
                Err(_) => continue,
            }
        };

        // 5. Burst-drain every ready socket via `drain_available` straight into `AsyncTapeSink`.
        for idx in ready_slots {
            msg_buf.clear();
            let mut drop_conn = false;
            if let Some(ref mut c) = slots[idx].conn {
                match c.ws.drain_available(&mut msg_buf) {
                    Ok(()) => {
                        if !msg_buf.is_empty() {
                            c.last_activity = Instant::now();
                            let batch_stamp = clock::now();
                            for msg in msg_buf.drain(..) {
                                match msg {
                                    WsMessage::Text(payload) => {
                                        let out = process_ws_payload(
                                            &origin,
                                            &spec,
                                            &account,
                                            c.stream_id,
                                            1,
                                            batch_stamp,
                                            &mut c.ob_sid,
                                            &mut c.seen_first_in,
                                            &sink,
                                            &symbol_bus,
                                            &governing,
                                            &stop,
                                            payload,
                                        );
                                        if out.sub_acked {
                                            c.in_flight_sub_since = None;
                                            if c.sync_pending {
                                                any_ready_pending_sub = true;
                                            }
                                        }
                                        match out.action {
                                            WsFrameAction::Continue => {}
                                            WsFrameAction::Reconnect => {
                                                drop_conn = true;
                                                break;
                                            }
                                            WsFrameAction::Stop => return,
                                        }
                                    }
                                    WsMessage::Binary(payload) => {
                                        let out = process_ws_payload(
                                            &origin,
                                            &spec,
                                            &account,
                                            c.stream_id,
                                            2,
                                            batch_stamp,
                                            &mut c.ob_sid,
                                            &mut c.seen_first_in,
                                            &sink,
                                            &symbol_bus,
                                            &governing,
                                            &stop,
                                            payload,
                                        );
                                        if out.sub_acked {
                                            c.in_flight_sub_since = None;
                                            if c.sync_pending {
                                                any_ready_pending_sub = true;
                                            }
                                        }
                                        match out.action {
                                            WsFrameAction::Continue => {}
                                            WsFrameAction::Reconnect => {
                                                drop_conn = true;
                                                break;
                                            }
                                            WsFrameAction::Stop => return,
                                        }
                                    }
                                    WsMessage::Close(_) => {
                                        drop_conn = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    Err(_) => {
                        drop_conn = true;
                    }
                }
            }
            if drop_conn {
                if let Some(old) = slots[idx].conn.take() {
                    record_stream_closed(&sink, &stop, old.stream_id, &origin, "ws_disconnect");
                }
                slots[idx].next_dial_at = Instant::now() + slots[idx].backoff;
                slots[idx].backoff = next_backoff(slots[idx].backoff);
            }
        }
        let _ = any_ready_pending_sub;

        // 6. Keepalive pings & idle reconnect checks across all connected slots.
        let now_liveness = Instant::now();
        for slot in &mut slots {
            let mut drop_conn = false;
            if let Some(ref mut c) = slot.conn {
                if now_liveness.duration_since(c.last_activity) >= WS_IDLE_RECONNECT {
                    drop_conn = true;
                } else if now_liveness.duration_since(c.last_ping) >= WS_PING_INTERVAL {
                    if c.ws.send_ping_nonblocking_safe(&[]).is_err() {
                        drop_conn = true;
                    } else {
                        c.last_ping = now_liveness;
                    }
                }
            }
            if drop_conn {
                if let Some(old) = slot.conn.take() {
                    record_stream_closed(&sink, &stop, old.stream_id, &origin, "ws_idle_or_ping");
                }
                slot.next_dial_at = Instant::now() + slot.backoff;
                slot.backoff = next_backoff(slot.backoff);
            }
        }
    }
}

/// Generic diff-only, ack-paced, burst-draining WebSocket worker serving any fixed-shard or global
/// [`WsStreamSpec`] declared in `rows/sources/<origin>.json`, acquiring priority-tiered dial
/// permits through [`RateGovernor`] and draining every buffered frame per wakeup straight into
/// [`AsyncTapeSink`] so high-rate streams never trigger server-side buffer overflows or 429s.
#[allow(clippy::too_many_arguments)]
pub fn run_sharded_ws_worker(
    origin: String,
    spec: WsStreamSpec,
    host: String,
    assignment: WsSlotAssignment,
    mut primary_stream_id: Option<u64>,
    stream_alloc: Arc<AtomicU64>,
    sink: Arc<AsyncTapeSink>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    symbol_bus: Arc<SymbolBus>,
    governing: Arc<GoverningQueue>,
    governor: Arc<RateGovernor>,
    poll: WakeablePoll,
    wake: WakeHandle,
    stop: StopSignal,
) {
    let _wake_guard = stop.register_wake(wake);
    let account = creds.account_id(&origin).to_owned();
    let authed = creds.get(&origin).is_some();
    let ws_dial_key = RateGovernor::ws_dial_bucket_key(&origin);
    let dial_priority = ws_dial_priority(&spec);
    let slot_label = assignment.label_index();
    let shard_info = match assignment {
        WsSlotAssignment::HashShard {
            shard_idx,
            shard_count,
        } => Some((shard_idx, shard_count)),
        WsSlotAssignment::RangeSlot { .. } => None,
    };
    let mut backoff = Duration::from_secs(2);
    let mut msg_buf: Vec<WsMessage> = Vec::with_capacity(256);
    let mut dial_err_logged = false;

    while !stop.is_stopped() {
        if spec.wait_for_symbols && !symbol_bus.has_any_for(assignment) {
            let _ = poll.wait_wake_only(Duration::from_secs(2));
            if stop.is_stopped() || !symbol_bus.has_any_for(assignment) {
                continue;
            }
        }

        if governor
            .acquire(
                &ws_dial_key,
                dial_priority,
                &stop,
                Some(Instant::now() + CONNECT_TIMEOUT),
            )
            .is_err()
        {
            if stop.is_stopped() {
                return;
            }
            continue;
        }

        let mut conn = match dial_nonblocking_ws(
            &origin,
            &account,
            &spec,
            &host,
            shard_info,
            &creds,
            &trust,
            &governor,
            authed,
            &mut primary_stream_id,
            &stream_alloc,
            &sink,
            &stop,
        ) {
            Ok(c) => {
                backoff = Duration::from_secs(2);
                c
            }
            Err(err) => {
                if !dial_err_logged && !stop.is_stopped() {
                    dial_err_logged = true;
                    eprintln!("capture: {origin} {} ws dial {host}: {err}", spec.channel);
                }
                stop.sleep_interruptible(backoff);
                backoff = next_backoff(backoff);
                continue;
            }
        };

        while !stop.is_stopped() {
            if spec.uses_discovered_symbols {
                if let Some(sent_at) = conn.in_flight_sub_since {
                    if sent_at.elapsed() >= WS_SUB_ACK_TIMEOUT {
                        conn.in_flight_sub_since = None;
                    }
                }
                let (cur_ver, cur_rewrite, cur_len) = symbol_bus.state_stamps();
                let needs = slot_needs_sync(
                    assignment,
                    cur_ver,
                    cur_rewrite,
                    cur_len,
                    conn.last_synced_version,
                    conn.last_synced_rewrite_epoch,
                    conn.last_synced_bus_len,
                    conn.sync_pending,
                );
                if needs && conn.in_flight_sub_since.is_none() {
                    let (live_set, s_ver, s_rewrite, s_len) =
                        symbol_bus.snapshot_for_stamped(assignment);
                    match sync_ws_symbol_diff(
                        &mut conn.ws,
                        &spec,
                        &origin,
                        &account,
                        conn.stream_id,
                        &sink,
                        &stop,
                        &creds,
                        authed,
                        slot_label,
                        &live_set,
                        &mut conn.subscribed,
                        conn.ob_sid,
                        &mut conn.cmd_id,
                        &mut conn.subs_sent,
                    ) {
                        Ok(true) => {
                            conn.in_flight_sub_since = Some(Instant::now());
                            conn.sync_pending = true;
                        }
                        Ok(false) => {
                            conn.sync_pending = false;
                            conn.last_synced_version = s_ver;
                            conn.last_synced_rewrite_epoch = s_rewrite;
                            conn.last_synced_bus_len = s_len;
                        }
                        Err(_) => break,
                    }
                }
            }

            let fd = conn.ws.socket_fd();
            let poll_wait = if conn.in_flight_sub_since.is_some() {
                Duration::from_millis(50)
            } else {
                Duration::from_secs(1)
            };
            let ready = match poll.wait_many(&[fd], poll_wait) {
                Ok((r, _)) => r,
                Err(_) => break,
            };
            if !ready.is_empty() {
                msg_buf.clear();
                match conn.ws.drain_available(&mut msg_buf) {
                    Ok(()) => {
                        let mut closed = false;
                        if !msg_buf.is_empty() {
                            conn.last_activity = Instant::now();
                            let batch_stamp = clock::now();
                            for msg in msg_buf.drain(..) {
                                match msg {
                                    WsMessage::Text(payload) => {
                                        let out = process_ws_payload(
                                            &origin,
                                            &spec,
                                            &account,
                                            conn.stream_id,
                                            1,
                                            batch_stamp,
                                            &mut conn.ob_sid,
                                            &mut conn.seen_first_in,
                                            &sink,
                                            &symbol_bus,
                                            &governing,
                                            &stop,
                                            payload,
                                        );
                                        if out.sub_acked {
                                            conn.in_flight_sub_since = None;
                                        }
                                        match out.action {
                                            WsFrameAction::Continue => {}
                                            WsFrameAction::Reconnect => {
                                                closed = true;
                                                break;
                                            }
                                            WsFrameAction::Stop => return,
                                        }
                                    }
                                    WsMessage::Binary(payload) => {
                                        let out = process_ws_payload(
                                            &origin,
                                            &spec,
                                            &account,
                                            conn.stream_id,
                                            2,
                                            batch_stamp,
                                            &mut conn.ob_sid,
                                            &mut conn.seen_first_in,
                                            &sink,
                                            &symbol_bus,
                                            &governing,
                                            &stop,
                                            payload,
                                        );
                                        if out.sub_acked {
                                            conn.in_flight_sub_since = None;
                                        }
                                        match out.action {
                                            WsFrameAction::Continue => {}
                                            WsFrameAction::Reconnect => {
                                                closed = true;
                                                break;
                                            }
                                            WsFrameAction::Stop => return,
                                        }
                                    }
                                    WsMessage::Close(_) => {
                                        closed = true;
                                        break;
                                    }
                                }
                            }
                        }
                        if closed {
                            break;
                        }
                    }
                    Err(_) => break,
                }
            } else {
                if conn.last_activity.elapsed() >= WS_IDLE_RECONNECT {
                    break;
                }
                if conn.last_ping.elapsed() >= WS_PING_INTERVAL {
                    if conn.ws.send_ping_nonblocking_safe(&[]).is_err() {
                        break;
                    }
                    conn.last_ping = Instant::now();
                }
            }
        }
        record_stream_closed(&sink, &stop, conn.stream_id, &origin, "ws_disconnect");
        drop(conn);
        if !stop.is_stopped() {
            stop.sleep_interruptible(backoff);
            backoff = next_backoff(backoff);
        }
    }
}

// ================================================================================================
// Engine 3: Generic Declarative Request-Scoped Brokerage Session Worker (ZERO symbol hardcoding!)
// ================================================================================================

#[allow(clippy::too_many_arguments)]
fn brokerage_send_recorded(
    tws: &mut TwsConnection,
    writer: &AsyncTapeSink,
    governor: &RateGovernor,
    stop: &StopSignal,
    origin: &str,
    channel: &str,
    stream_id: u64,
    priority: Priority,
    req: &codec::ibkr::Request,
) -> bool {
    if governor.acquire(origin, priority, stop, None).is_err() {
        return false;
    }
    let Ok(payload) = req.to_v228_payload() else {
        return false;
    };
    if !append_or_stop(
        writer,
        stop,
        Record::Frame {
            stream_id,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: String::new(),
            direction: Direction::Out,
            kind: 228,
            payload: payload.clone(),
        },
    ) {
        return false;
    }
    tws.send_frame(&payload).is_ok()
}

/// Generic request-scoped brokerage session worker (TWS v228 protobuf) driven strictly by
/// [`BrokerageSessionSpec`] data loaded from `rows/sources/<origin>.json`.
///
/// Zero exchange names or ticker symbols are hardcoded in Rust: every discovery query, option-chain
/// expansion, L2 depth / L1 RTVolume subscription policy, and read-only `whatIfOrder` preview
/// (including atomic multi-leg `BAG` verticals) enters declaratively from `spec.discovery_queries`.
#[allow(clippy::too_many_arguments)]
pub fn run_brokerage_session_worker(
    origin: String,
    spec: BrokerageSessionSpec,
    mut primary_stream_id: Option<u64>,
    stream_alloc: Arc<AtomicU64>,
    cfg: TwsConfig,
    writer: Arc<AsyncTapeSink>,
    governor: Arc<RateGovernor>,
    stop: StopSignal,
) {
    let mut backoff = Duration::from_secs(3);
    let mdt = match codec::ibkr::MarketDataType::from_i32(i32::from(spec.market_data_type)) {
        Ok(m) => m,
        Err(_) => codec::ibkr::MarketDataType::Delayed,
    };
    let refresh_every = Duration::from_secs(spec.refresh_interval_secs.max(10));

    while !stop.is_stopped() {
        let mut handle_guard = None;
        let Ok(mut tws) = TwsConnection::connect_interruptible(
            &cfg.addr,
            &cfg.versions,
            cfg.minimum,
            cfg.client_id,
            CONNECT_TIMEOUT,
            Some(HTTP_READ_TIMEOUT),
            stop.flag(),
            |sock| {
                handle_guard = Some(stop.register(ShutdownHandle::of(sock)?));
                Ok(())
            },
        ) else {
            stop.sleep_interruptible(backoff);
            backoff = next_backoff(backoff);
            continue;
        };
        backoff = Duration::from_secs(3);
        let stream_id = match primary_stream_id.take() {
            Some(id) => id,
            None => stream_alloc.fetch_add(1, Ordering::Relaxed),
        };
        let mut ready = false;
        let mut summary_req_id: i32 = 1;
        let mut next_req_id: i32 = 100;
        let mut next_whatif_oid: i32 = 1;
        let mut last_poll = Instant::now();
        let mut depth_subs_active: usize = 0;
        let mut top_subs_active: usize = 0;
        let mut depth_keys: BTreeSet<(String, String)> = BTreeSet::new();
        let mut subscribed_con_ids: BTreeSet<i32> = BTreeSet::new();
        let mut whatif_done_groups: BTreeSet<(String, String)> = BTreeSet::new();
        let mut expanded_underlyings: BTreeSet<i32> = BTreeSet::new();
        let mut req_to_query: BTreeMap<i32, ContractDiscoveryQuery> = BTreeMap::new();
        let mut opt_param_reqs: BTreeMap<i32, (String, ContractDiscoveryQuery)> = BTreeMap::new();
        let mut expanded_expiries: BTreeSet<String> = BTreeSet::new();
        let mut bag_candidates: BTreeMap<String, Vec<codec::ibkr::ContractSpec>> = BTreeMap::new();
        let mut bag_sent: BTreeSet<String> = BTreeSet::new();

        while !stop.is_stopped() {
            if ready && last_poll.elapsed() >= refresh_every {
                let cancel_req = codec::ibkr::Request::CancelAccountSummary {
                    req_id: summary_req_id,
                };
                if !brokerage_send_recorded(
                    &mut tws,
                    &writer,
                    &governor,
                    &stop,
                    &origin,
                    &spec.channel,
                    stream_id,
                    Priority::LiveDiscovery,
                    &cancel_req,
                ) {
                    break;
                }
                let Some(next_sum) = summary_req_id.checked_add(1) else {
                    break;
                };
                summary_req_id = next_sum;
                let exec_rid = next_req_id;
                next_req_id = match next_req_id.checked_add(1) {
                    Some(n) => n,
                    None => break,
                };
                let refresh_reqs = [
                    (
                        Priority::LiveDiscovery,
                        codec::ibkr::Request::ReqAccountSummary {
                            req_id: summary_req_id,
                            group: "All".to_owned(),
                            tags: spec.account_summary_tags.clone(),
                        },
                    ),
                    (Priority::LiveDiscovery, codec::ibkr::Request::ReqPositions),
                    (
                        Priority::LiveDiscovery,
                        codec::ibkr::Request::ReqCurrentTimeInMillis,
                    ),
                    (
                        Priority::HistoryBackfill,
                        codec::ibkr::Request::ReqExecutions {
                            req_id: exec_rid,
                            acct_code: None,
                            symbol: None,
                            sec_type: None,
                            exchange: None,
                            last_n_days: Some(spec.execution_lookback_days),
                        },
                    ),
                ];
                let mut ok = true;
                for (prio, r) in &refresh_reqs {
                    if !brokerage_send_recorded(
                        &mut tws,
                        &writer,
                        &governor,
                        &stop,
                        &origin,
                        &spec.channel,
                        stream_id,
                        *prio,
                        r,
                    ) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
                last_poll = Instant::now();
            }

            match tws.read_frame(stop.flag()) {
                Ok(frame) => {
                    if !append_or_stop(
                        &writer,
                        &stop,
                        Record::Frame {
                            stream_id,
                            origin: origin.clone(),
                            channel: spec.channel.clone(),
                            account: String::new(),
                            direction: Direction::In,
                            kind: 228,
                            payload: frame.clone(),
                        },
                    ) {
                        return;
                    }
                    if !ready {
                        if let Ok(codec::ibkr::TwsControl::NextValidId(oid)) =
                            codec::ibkr::inspect_control(&frame)
                        {
                            ready = true;
                            if let Ok(i) = i32::try_from(oid) {
                                next_whatif_oid = i.max(1);
                            }
                            let exec_id = next_req_id;
                            next_req_id += 1;
                            let init_reqs = [
                                (
                                    Priority::LiveDiscovery,
                                    codec::ibkr::Request::ReqMarketDataType {
                                        market_data_type: mdt,
                                    },
                                ),
                                (
                                    Priority::LiveDiscovery,
                                    codec::ibkr::Request::ReqCurrentTimeInMillis,
                                ),
                                (
                                    Priority::LiveDiscovery,
                                    codec::ibkr::Request::ReqAccountSummary {
                                        req_id: summary_req_id,
                                        group: "All".to_owned(),
                                        tags: spec.account_summary_tags.clone(),
                                    },
                                ),
                                (Priority::LiveDiscovery, codec::ibkr::Request::ReqPositions),
                                (
                                    Priority::LiveDiscovery,
                                    codec::ibkr::Request::ReqAllOpenOrders,
                                ),
                                (
                                    Priority::HistoryBackfill,
                                    codec::ibkr::Request::ReqCompletedOrders { api_only: false },
                                ),
                                (
                                    Priority::HistoryBackfill,
                                    codec::ibkr::Request::ReqExecutions {
                                        req_id: exec_id,
                                        acct_code: None,
                                        symbol: None,
                                        sec_type: None,
                                        exchange: None,
                                        last_n_days: Some(spec.execution_lookback_days),
                                    },
                                ),
                            ];
                            let mut init_ok = true;
                            for (prio, r) in &init_reqs {
                                if !brokerage_send_recorded(
                                    &mut tws,
                                    &writer,
                                    &governor,
                                    &stop,
                                    &origin,
                                    &spec.channel,
                                    stream_id,
                                    *prio,
                                    r,
                                ) {
                                    init_ok = false;
                                    break;
                                }
                            }
                            if !init_ok {
                                break;
                            }

                            for q in &spec.discovery_queries {
                                let rid = next_req_id;
                                next_req_id += 1;
                                req_to_query.insert(rid, q.clone());
                                let c = codec::ibkr::ContractSpec {
                                    symbol: Some(q.symbol.clone()),
                                    sec_type: Some(q.sec_type.clone()),
                                    exchange: Some(q.exchange.clone()),
                                    currency: Some(q.currency.clone()),
                                    right: q.right.clone(),
                                    ..codec::ibkr::ContractSpec::default()
                                };
                                let _ = brokerage_send_recorded(
                                    &mut tws,
                                    &writer,
                                    &governor,
                                    &stop,
                                    &origin,
                                    &spec.channel,
                                    stream_id,
                                    Priority::LiveDiscovery,
                                    &codec::ibkr::Request::ReqContractData {
                                        req_id: rid,
                                        contract: c,
                                    },
                                );
                            }
                            last_poll = Instant::now();
                        }
                        continue;
                    }

                    // React generically to discovered `ContractData` according to the triggering
                    // declarative `ContractDiscoveryQuery`!
                    if let Ok(codec::ibkr::TwsMessage::ContractData {
                        req_id, contract, ..
                    }) = codec::ibkr::decode_v228(&frame)
                    {
                        let Some(query) = req_to_query.get(&req_id).cloned() else {
                            continue;
                        };
                        let Some(con_id) = contract.con_id else {
                            continue;
                        };
                        let exch = match contract.exchange.as_deref() {
                            Some(e) if !e.is_empty() => e.to_owned(),
                            _ => query.exchange.clone(),
                        };
                        let sym = match contract.symbol.as_deref() {
                            Some(s) if !s.is_empty() => s.to_owned(),
                            _ => query.symbol.clone(),
                        };
                        let sec_type = match contract.sec_type.as_deref() {
                            Some(st) if !st.is_empty() => st.to_owned(),
                            _ => query.sec_type.clone(),
                        };

                        // Declarative option-chain expansion: request `SecDefOptParams` first so
                        // we query the exact nearest active expiration rather than flooding the
                        // security-definition farm with an unbounded all-expiries wildcard.
                        if query.expand_options && expanded_underlyings.insert(con_id) {
                            let param_rid = next_req_id;
                            next_req_id += 1;
                            opt_param_reqs.insert(param_rid, (sym.clone(), query.clone()));
                            let _ = brokerage_send_recorded(
                                &mut tws,
                                &writer,
                                &governor,
                                &stop,
                                &origin,
                                &spec.channel,
                                stream_id,
                                Priority::LiveDiscovery,
                                &codec::ibkr::Request::ReqSecDefOptParams {
                                    req_id: param_rid,
                                    underlying_symbol: sym,
                                    fut_fop_exchange: String::new(),
                                    underlying_sec_type: sec_type,
                                    underlying_con_id: con_id,
                                },
                            );
                            continue;
                        }

                        if !subscribed_con_ids.insert(con_id) {
                            continue;
                        }

                        // Skip already-expired contracts when choosing live market-data / `whatIf`
                        // subscriptions (the full `ContractData` frame was still recorded onto tape).
                        if let Some(ref exp_raw) = contract.last_trade_date_or_contract_month {
                            let exp_digits: String =
                                exp_raw.chars().take_while(|c| c.is_ascii_digit()).collect();
                            let today = utc_yyyymmdd_now();
                            let is_expired = if exp_digits.len() >= 8 {
                                exp_digits.as_str()[..8] < today.as_str()[..8]
                            } else if exp_digits.len() >= 6 {
                                exp_digits.as_str()[..6] < today.as_str()[..6]
                            } else {
                                false
                            };
                            if is_expired {
                                continue;
                            }
                        }

                        let suffix_ok = match query.canonical_suffix_filter.as_deref() {
                            Some(suf) => contract
                                .local_symbol
                                .as_deref()
                                .is_some_and(|ls| ends_with_bytes(ls, suf)),
                            None => true,
                        };

                        if query.subscribe_depth
                            && suffix_ok
                            && depth_subs_active < spec.max_depth_subs
                            && depth_keys.insert((exch.clone(), sym.clone()))
                        {
                            let d_rid = next_req_id;
                            next_req_id += 1;
                            let depth_contract = codec::ibkr::ContractSpec {
                                con_id: Some(con_id),
                                exchange: Some(exch.clone()),
                                local_symbol: contract.local_symbol.clone(),
                                symbol: contract.symbol.clone(),
                                sec_type: contract.sec_type.clone(),
                                currency: contract.currency.clone(),
                                ..codec::ibkr::ContractSpec::default()
                            };
                            if brokerage_send_recorded(
                                &mut tws,
                                &writer,
                                &governor,
                                &stop,
                                &origin,
                                &spec.channel,
                                stream_id,
                                Priority::LiveDiscovery,
                                &codec::ibkr::Request::ReqMktDepth {
                                    req_id: d_rid,
                                    contract: depth_contract,
                                    num_rows: 10,
                                    is_smart_depth: false,
                                },
                            ) {
                                depth_subs_active += 1;
                            }
                        }

                        if query.subscribe_top && suffix_ok && top_subs_active < spec.max_top_subs {
                            let m_rid = next_req_id;
                            next_req_id += 1;
                            let md_contract = codec::ibkr::ContractSpec {
                                con_id: Some(con_id),
                                exchange: Some(exch.clone()),
                                local_symbol: contract.local_symbol.clone(),
                                symbol: contract.symbol.clone(),
                                sec_type: contract.sec_type.clone(),
                                currency: contract.currency.clone(),
                                ..codec::ibkr::ContractSpec::default()
                            };
                            if brokerage_send_recorded(
                                &mut tws,
                                &writer,
                                &governor,
                                &stop,
                                &origin,
                                &spec.channel,
                                stream_id,
                                Priority::LiveDiscovery,
                                &codec::ibkr::Request::ReqMktData {
                                    req_id: m_rid,
                                    contract: md_contract,
                                    generic_tick_list: "233".to_owned(),
                                    snapshot: false,
                                },
                            ) {
                                top_subs_active += 1;
                            }
                        }

                        if query.whatif_preview
                            && suffix_ok
                            && whatif_done_groups.insert((exch.clone(), sec_type.clone()))
                        {
                            let oid = next_whatif_oid;
                            next_whatif_oid += 1;
                            let wi_contract = codec::ibkr::ContractSpec {
                                con_id: Some(con_id),
                                exchange: Some(exch.clone()),
                                currency: Some(query.currency.clone()),
                                ..codec::ibkr::ContractSpec::default()
                            };
                            let _ = brokerage_send_recorded(
                                &mut tws,
                                &writer,
                                &governor,
                                &stop,
                                &origin,
                                &spec.channel,
                                stream_id,
                                Priority::HistoryBackfill,
                                &codec::ibkr::Request::PlaceOrder {
                                    order_id: oid,
                                    contract: wi_contract,
                                    action: codec::ibkr::OrderAction::Buy,
                                    order_type: "LMT".to_owned(),
                                    total_quantity_decimal: "1".to_owned(),
                                    limit_price_decimal: Some("0.50".to_owned()),
                                    tif: "DAY".to_owned(),
                                    account: None,
                                    order_ref: Some(format!("whatif-{exch}-{con_id}")),
                                    what_if: true,
                                },
                            );
                        }

                        if query.whatif_bag_spread && !bag_sent.contains(&sym) {
                            let legs = bag_candidates.entry(sym.clone()).or_default();
                            if legs.len() < 2 {
                                let compatible = match legs.first() {
                                    None => true,
                                    Some(first) => {
                                        first.last_trade_date_or_contract_month
                                            == contract.last_trade_date_or_contract_month
                                            && first.strike != contract.strike
                                    }
                                };
                                if compatible {
                                    legs.push(contract);
                                }
                            }
                            if legs.len() == 2 {
                                bag_sent.insert(sym.clone());
                                if let (Some(c1), Some(c2)) = (legs[0].con_id, legs[1].con_id) {
                                    let oid = next_whatif_oid;
                                    next_whatif_oid += 1;
                                    let bag = codec::ibkr::ContractSpec {
                                        symbol: Some(sym.clone()),
                                        sec_type: Some("BAG".to_owned()),
                                        exchange: Some("SMART".to_owned()),
                                        currency: Some(query.currency.clone()),
                                        local_symbol: Some(format!("{sym}_BAG_{c1}_{c2}")),
                                        combo_legs: vec![
                                            codec::ibkr::ComboLegSpec {
                                                con_id: c1,
                                                ratio: 1,
                                                action: "BUY".to_owned(),
                                                exchange: "SMART".to_owned(),
                                                open_close: 0,
                                            },
                                            codec::ibkr::ComboLegSpec {
                                                con_id: c2,
                                                ratio: 1,
                                                action: "SELL".to_owned(),
                                                exchange: "SMART".to_owned(),
                                                open_close: 0,
                                            },
                                        ],
                                        ..codec::ibkr::ContractSpec::default()
                                    };
                                    let _ = brokerage_send_recorded(
                                        &mut tws,
                                        &writer,
                                        &governor,
                                        &stop,
                                        &origin,
                                        &spec.channel,
                                        stream_id,
                                        Priority::HistoryBackfill,
                                        &codec::ibkr::Request::PlaceOrder {
                                            order_id: oid,
                                            contract: bag,
                                            action: codec::ibkr::OrderAction::Buy,
                                            order_type: "LMT".to_owned(),
                                            total_quantity_decimal: "1".to_owned(),
                                            limit_price_decimal: Some("0.50".to_owned()),
                                            tif: "DAY".to_owned(),
                                            account: None,
                                            order_ref: Some(format!("whatif-bag-{c1}-{c2}")),
                                            what_if: true,
                                        },
                                    );
                                }
                            }
                        }
                    } else if let Ok(codec::ibkr::TwsMessage::SecDefOptParameter {
                        req_id,
                        expirations,
                        ..
                    }) = codec::ibkr::decode_v228(&frame)
                    {
                        if let Some((sym, query)) = opt_param_reqs.get(&req_id).cloned() {
                            let today = utc_yyyymmdd_now();
                            let nearest_exp = expirations
                                .into_iter()
                                .filter(|e| e.len() >= 8 && e.as_str()[..8] >= today.as_str()[..8])
                                .min();
                            if let Some(exp) = nearest_exp {
                                if expanded_expiries.insert(format!("{sym}:{exp}")) {
                                    let opt_rid = next_req_id;
                                    next_req_id += 1;
                                    let mut child_query = query.clone();
                                    child_query.sec_type = "OPT".to_owned();
                                    child_query.exchange = "SMART".to_owned();
                                    child_query.expand_options = false;
                                    req_to_query.insert(opt_rid, child_query);
                                    let _ = brokerage_send_recorded(
                                        &mut tws,
                                        &writer,
                                        &governor,
                                        &stop,
                                        &origin,
                                        &spec.channel,
                                        stream_id,
                                        Priority::LiveDiscovery,
                                        &codec::ibkr::Request::ReqContractData {
                                            req_id: opt_rid,
                                            contract: codec::ibkr::ContractSpec {
                                                symbol: Some(sym),
                                                sec_type: Some("OPT".to_owned()),
                                                exchange: Some("SMART".to_owned()),
                                                currency: Some(query.currency),
                                                last_trade_date_or_contract_month: Some(exp),
                                                right: query.right.or_else(|| Some("C".to_owned())),
                                                ..codec::ibkr::ContractSpec::default()
                                            },
                                        },
                                    );
                                }
                            }
                        }
                    } else if let Ok(msg) = codec::ibkr::decode_v228(&frame) {
                        // Auto-subscribe active contracts exposed via live `Position` or
                        // `OpenOrder` messages (beyond static seed queries).
                        let active_contract = match msg {
                            codec::ibkr::TwsMessage::Position { contract, .. } => Some(contract),
                            codec::ibkr::TwsMessage::OpenOrder(oo) if !oo.order.what_if => {
                                Some(oo.contract)
                            }
                            codec::ibkr::TwsMessage::ManagedAccounts { .. }
                            | codec::ibkr::TwsMessage::NextValidId { .. }
                            | codec::ibkr::TwsMessage::ErrorMessage { .. }
                            | codec::ibkr::TwsMessage::TickPrice { .. }
                            | codec::ibkr::TwsMessage::TickSize { .. }
                            | codec::ibkr::TwsMessage::TickString { .. }
                            | codec::ibkr::TwsMessage::TickGeneric { .. }
                            | codec::ibkr::TwsMessage::TickSnapshotEnd { .. }
                            | codec::ibkr::TwsMessage::MarketDataType { .. }
                            | codec::ibkr::TwsMessage::MarketDepth { .. }
                            | codec::ibkr::TwsMessage::OrderStatus { .. }
                            | codec::ibkr::TwsMessage::OpenOrder(_)
                            | codec::ibkr::TwsMessage::AccountValue { .. }
                            | codec::ibkr::TwsMessage::PortfolioValue { .. }
                            | codec::ibkr::TwsMessage::AccountUpdateTime { .. }
                            | codec::ibkr::TwsMessage::AccountDataEnd { .. }
                            | codec::ibkr::TwsMessage::ContractData { .. }
                            | codec::ibkr::TwsMessage::ContractDataEnd { .. }
                            | codec::ibkr::TwsMessage::ExecutionDetails(_)
                            | codec::ibkr::TwsMessage::ExecutionDetailsEnd { .. }
                            | codec::ibkr::TwsMessage::CommissionReport { .. }
                            | codec::ibkr::TwsMessage::PositionEnd
                            | codec::ibkr::TwsMessage::OpenOrdersEnd
                            | codec::ibkr::TwsMessage::CompletedOrdersEnd
                            | codec::ibkr::TwsMessage::AccountSummary { .. }
                            | codec::ibkr::TwsMessage::AccountSummaryEnd { .. }
                            | codec::ibkr::TwsMessage::SecDefOptParameter { .. }
                            | codec::ibkr::TwsMessage::SecDefOptParameterEnd { .. }
                            | codec::ibkr::TwsMessage::CurrentTime { .. }
                            | codec::ibkr::TwsMessage::CurrentTimeInMillis { .. }
                            | codec::ibkr::TwsMessage::ConfigResponse { .. }
                            | codec::ibkr::TwsMessage::OtherDocumented { .. } => None,
                        };
                        if let Some(c) = active_contract {
                            if let Some(cid) = c.con_id {
                                let not_expired =
                                    match c.last_trade_date_or_contract_month.as_deref() {
                                        Some(exp_raw) => {
                                            let exp_digits: String = exp_raw
                                                .chars()
                                                .take_while(|ch| ch.is_ascii_digit())
                                                .collect();
                                            let today = utc_yyyymmdd_now();
                                            if exp_digits.len() >= 8 {
                                                exp_digits.as_str()[..8] >= today.as_str()[..8]
                                            } else if exp_digits.len() >= 6 {
                                                exp_digits.as_str()[..6] >= today.as_str()[..6]
                                            } else {
                                                true
                                            }
                                        }
                                        None => true,
                                    };
                                if not_expired
                                    && top_subs_active < spec.max_top_subs
                                    && subscribed_con_ids.insert(cid)
                                {
                                    let m_rid = next_req_id;
                                    next_req_id += 1;
                                    let md_contract = codec::ibkr::ContractSpec {
                                        con_id: Some(cid),
                                        exchange: c.exchange.or_else(|| Some("SMART".to_owned())),
                                        local_symbol: c.local_symbol,
                                        symbol: c.symbol,
                                        sec_type: c.sec_type,
                                        currency: c.currency,
                                        ..codec::ibkr::ContractSpec::default()
                                    };
                                    if brokerage_send_recorded(
                                        &mut tws,
                                        &writer,
                                        &governor,
                                        &stop,
                                        &origin,
                                        &spec.channel,
                                        stream_id,
                                        Priority::LiveDiscovery,
                                        &codec::ibkr::Request::ReqMktData {
                                            req_id: m_rid,
                                            contract: md_contract,
                                            generic_tick_list: "233".to_owned(),
                                            snapshot: false,
                                        },
                                    ) {
                                        top_subs_active += 1;
                                    }
                                }
                            }
                        }
                    }
                }
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
                    ) =>
                {
                    continue;
                }
                Err(_) => break,
            }
        }
        drop(handle_guard);
        if !stop.is_stopped() {
            stop.sleep_interruptible(backoff);
            backoff = next_backoff(backoff);
        }
    }
}

/// Convert Unix UTC nanoseconds to `"YYYYMMDD"` using exact integer arithmetic (Howard Hinnant's
/// proleptic Gregorian civil-date algorithm).
fn utc_yyyymmdd_from_wall_ns(wall_ns: u64) -> String {
    let mut days = 0i64;
    if let Ok(d) = i64::try_from(wall_ns / 86_400_000_000_000) {
        days = d;
    }
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };
    format!("{year:04}{m:02}{d:02}")
}

fn utc_yyyymmdd_now() -> String {
    utc_yyyymmdd_from_wall_ns(tape::clock::now().wall_ns)
}

/// Cloudflare NTPv4 UDP clock grounding worker.
pub fn run_cloudflare_ntp(stream_id: u64, writer: Arc<AsyncTapeSink>, stop: StopSignal) {
    while !stop.is_stopped() {
        if let Ok(reading) = ntp::query("time.cloudflare.com:123", Duration::from_secs(3)) {
            if !append_or_stop(
                &writer,
                &stop,
                Record::Frame {
                    stream_id,
                    origin: "cloudflare_ntp".to_owned(),
                    channel: "ntp/v4".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 4,
                    payload: reading.to_wire_payload(),
                },
            ) {
                return;
            }
        }
        stop.sleep_interruptible(Duration::from_secs(30));
    }
}

fn extract_xml_tag_text<'a>(xml: &'a str, tag: &str) -> Option<&'a str> {
    let open = format!("<{tag}>");
    let close = format!("</{tag}>");
    let xml_bytes = xml.as_bytes();
    let open_bytes = open.as_bytes();
    let close_bytes = close.as_bytes();
    let start = xml_bytes
        .windows(open_bytes.len())
        .position(|w| w == open_bytes)?
        + open_bytes.len();
    let rel_end = xml_bytes[start..]
        .windows(close_bytes.len())
        .position(|w| w == close_bytes)?;
    let val = xml[start..start + rel_end].trim();
    if val.is_empty() {
        None
    } else {
        Some(val)
    }
}

fn flex_error_is_retryable(code: &str) -> bool {
    matches!(code, "1018" | "1019" | "1021")
}

/// Dedicated isolated IBKR Flex Web Service statement poller (`SendRequest` -> `GetStatement`),
/// recording raw Activity Flex XML statements verbatim onto permanent `ledger_*` as
/// `channel = "flex/statement"` whenever `IBKR_FLEX_TOKEN` and `IBKR_FLEX_QUERY_ID` are set.
///
/// Honors IBKR Flex Web Service error codes (`1019` statement generation in progress, `1021` retry,
/// `1018` rate limit) by polling the same `ReferenceCode` up to 10 bounded attempts under the
/// shared rate governor and retrying in 60s (not 3600s) if the initial startup fetch is deferred.
#[allow(clippy::too_many_arguments)]
pub fn run_ibkr_flex_worker(
    origin: String,
    stream_id: u64,
    token: String,
    query_id: String,
    writer: Arc<AsyncTapeSink>,
    trust: Arc<TrustStore>,
    governor: Arc<RateGovernor>,
    stop: StopSignal,
) {
    let mut pool = KeepAlivePool::new();
    let headers = vec![Header::plain("User-Agent", "SemArb/1.0")];
    let mut last_sha256: Option<[u8; 32]> = None;

    while !stop.is_stopped() {
        let mut fetched_ok = false;
        let send_path = format!(
            "/AccountManagement/FlexWebService/SendRequest?t={}&q={}&v=3",
            percent_encode_query(&token),
            percent_encode_query(&query_id),
        );
        if let Ok(resp1) = pool.get(
            &origin,
            Priority::HistoryBackfill,
            &governor,
            "ndcdyn.interactivebrokers.com",
            443,
            &send_path,
            &headers,
            &trust,
            &stop,
        ) {
            if resp1.status == 200 {
                if let Ok((_, body1)) = gunzip_strict(resp1) {
                    if let Ok(xml1) = std::str::from_utf8(&body1) {
                        if extract_xml_tag_text(xml1, "Status") == Some("Success") {
                            if let Some(ref_code) = extract_xml_tag_text(xml1, "ReferenceCode") {
                                // IBKR Flex Web Service v3 SendRequest can return legacy `gdcdyn`
                                // in `<Url>` (which fails DNS with NXDOMAIN). Per IBKR Flex v3
                                // docs, always retrieve directly from `ndcdyn.interactivebrokers.com`.
                                let (get_host, get_base) = match extract_xml_tag_text(xml1, "Url")
                                    .and_then(|u| u.split_once("://"))
                                    .filter(|(scheme, _)| *scheme == "https")
                                    .and_then(|(_, rest)| rest.split_once('/'))
                                {
                                    Some((h, p))
                                        if h.eq_ignore_ascii_case(
                                            "ndcdyn.interactivebrokers.com",
                                        ) =>
                                    {
                                        (h.to_owned(), format!("/{p}"))
                                    }
                                    _ => (
                                        "ndcdyn.interactivebrokers.com".to_owned(),
                                        "/AccountManagement/FlexWebService/GetStatement".to_owned(),
                                    ),
                                };
                                let get_path = format!(
                                    "{get_base}?q={}&t={}&v=3",
                                    percent_encode_query(ref_code),
                                    percent_encode_query(&token),
                                );
                                for attempt in 0..10u64 {
                                    stop.sleep_interruptible(Duration::from_secs(2 + attempt));
                                    if stop.is_stopped() {
                                        return;
                                    }
                                    let Ok(resp2) = pool.get(
                                        &origin,
                                        Priority::HistoryBackfill,
                                        &governor,
                                        &get_host,
                                        443,
                                        &get_path,
                                        &headers,
                                        &trust,
                                        &stop,
                                    ) else {
                                        break;
                                    };
                                    if resp2.status != 200 {
                                        eprintln!(
                                            "capture: ibkr flex GetStatement HTTP {} (attempt {})",
                                            resp2.status,
                                            attempt + 1
                                        );
                                        continue;
                                    }
                                    let Ok((_, body2)) = gunzip_strict(resp2) else {
                                        break;
                                    };
                                    if codec::ibkr::decode("flex/statement", "", &body2).is_ok() {
                                        let digest = sha256(&body2);
                                        if last_sha256 != Some(digest) {
                                            if !record_http_body(
                                                &writer,
                                                &stop,
                                                stream_id,
                                                &origin,
                                                "flex/statement",
                                                "",
                                                200,
                                                body2,
                                            ) {
                                                return;
                                            }
                                            last_sha256 = Some(digest);
                                        }
                                        fetched_ok = true;
                                        break;
                                    }
                                    if let Ok(xml2) = std::str::from_utf8(&body2) {
                                        if let Some(code) = extract_xml_tag_text(xml2, "ErrorCode")
                                        {
                                            if flex_error_is_retryable(code) {
                                                continue;
                                            }
                                            eprintln!(
                                                "capture: ibkr flex GetStatement error code={code}"
                                            );
                                        }
                                    }
                                    break;
                                }
                            }
                        } else if let Some(code) = extract_xml_tag_text(xml1, "ErrorCode") {
                            eprintln!("capture: ibkr flex SendRequest error code={code}");
                        }
                    }
                }
            }
        }
        let sleep_secs = if fetched_ok {
            3600
        } else if last_sha256.is_none() {
            60
        } else {
            300
        };
        stop.sleep_interruptible(Duration::from_secs(sleep_secs));
    }
}

#[cfg(test)]
mod tests {
    use super::{
        append_query_param, ends_with_bytes, flex_error_is_retryable, shard_of_symbol,
        substitute_uuid_template,
    };

    #[test]
    fn flex_error_retry_policy_handles_documented_transient_codes_only() {
        assert!(flex_error_is_retryable("1018"));
        assert!(flex_error_is_retryable("1019"));
        assert!(flex_error_is_retryable("1021"));
        assert!(!flex_error_is_retryable("1012"));
        assert!(!flex_error_is_retryable("1015"));
    }

    #[test]
    fn append_query_param_handles_bare_and_existing_query_paths() {
        assert_eq!(
            append_query_param("/trade-api/v2/portfolio/fills", "limit", "200"),
            "/trade-api/v2/portfolio/fills?limit=200"
        );
        assert_eq!(
            append_query_param("/trade-api/v2/events?status=open", "limit", "200"),
            "/trade-api/v2/events?status=open&limit=200"
        );
    }

    #[test]
    fn shard_of_symbol_partitions_deterministically_without_overlap() {
        let mut counts = [0usize; 4];
        for i in 0..200 {
            let sym = format!("market-slug-{i}");
            let s1 = shard_of_symbol(&sym, 4);
            let s2 = shard_of_symbol(&sym, 4);
            assert_eq!(s1, s2);
            assert!(s1 < 4);
            counts[s1] += 1;
        }
        assert!(counts.iter().all(|&c| c > 20));
        assert_eq!(shard_of_symbol("any-slug", 1), 0);
    }

    #[test]
    fn template_and_suffix_helpers_are_exact() {
        assert_eq!(
            substitute_uuid_template("/v2/accounts/{uuid}/transactions", "abc-123"),
            "/v2/accounts/abc-123/transactions"
        );
        assert!(ends_with_bytes("CFBTC_12102616_46000_YES", "_YES"));
        assert!(!ends_with_bytes("CFBTC_12102616_46000_NO", "_YES"));
        assert_eq!(
            super::utc_yyyymmdd_from_wall_ns(1_796_947_200_000_000_000),
            "20261211"
        );
    }

    #[test]
    fn symbol_bus_range_slots_stay_stable_and_version_monotonic() {
        let bus = super::SymbolBus::new();
        assert_eq!(bus.version(), 0);
        bus.publish_merge(&["A".to_owned(), "B".to_owned(), "C".to_owned()]);
        assert_eq!(bus.version(), 1);
        let s0_before = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 2,
        });
        assert_eq!(s0_before.len(), 2);
        assert!(s0_before.contains("A") && s0_before.contains("B"));

        bus.publish_merge(&["D".to_owned(), "E".to_owned()]);
        assert_eq!(bus.version(), 2);
        let s0_after = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 2,
        });
        assert_eq!(s0_before, s0_after);
        let s1 = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 1,
            capacity: 2,
        });
        assert_eq!(s1.len(), 2);
        assert!(s1.contains("C") && s1.contains("D"));
        let s2 = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 2,
            capacity: 2,
        });
        assert_eq!(s2.len(), 1);
        assert!(s2.contains("E"));

        bus.publish_complete(&[
            "A".to_owned(),
            "C".to_owned(),
            "D".to_owned(),
            "E".to_owned(),
        ]);
        assert_eq!(bus.version(), 3);
        assert_eq!(bus.len(), 4);
    }

    #[test]
    fn semantic_declaration_dedup_skips_volatile_quotes_and_records_novel_or_amended_or_settled_pages()
    {
        let mut dedup = super::SemanticPageDedup::new();
        let base_page = serde_json::json!({
            "cursor": "cur-1",
            "events": [{
                "event_ticker": "KXBTC15M-26DEC111900",
                "series_ticker": "KXBTC15M",
                "title": "BTC 15m",
                "mutually_exclusive": false,
                "markets": [{
                    "ticker": "KXBTC15M-26DEC111900-00",
                    "event_ticker": "KXBTC15M-26DEC111900",
                    "title": "BTC up?",
                    "rules_primary": "If avg >= $90,000 then YES.",
                    "status": "active",
                    "yes_bid_dollars": "0.4900",
                    "yes_ask_dollars": "0.5100",
                    "volume_fp": "100.00",
                    "open_interest_fp": "50.00",
                    "updated_time": "2026-12-11T19:00:01Z"
                }]
            }]
        });

        // 1. First observation of listing MUST be recorded.
        assert!(dedup.should_record_page(
            true,
            "kalshi",
            "rest/events_open",
            "",
            1,
            "0:p1".to_owned(),
            base_page.to_string().as_bytes(),
        ));

        // 2. Volatile quote/volume/OI/updated_time/cursor mutations MUST NOT re-dump to ledger_*!
        let mut volatile = base_page.clone();
        volatile["cursor"] = serde_json::json!("cur-999-different");
        volatile["events"][0]["markets"][0]["yes_bid_dollars"] = serde_json::json!("0.6100");
        volatile["events"][0]["markets"][0]["volume_fp"] = serde_json::json!("99999.00");
        volatile["events"][0]["markets"][0]["open_interest_fp"] = serde_json::json!("42000.00");
        volatile["events"][0]["markets"][0]["updated_time"] =
            serde_json::json!("2026-12-11T19:01:05Z");
        assert!(
            !dedup.should_record_page(
                true,
                "kalshi",
                "rest/events_open",
                "",
                1,
                "0:p2".to_owned(),
                volatile.to_string().as_bytes(),
            ),
            "volatile quote/volume/cursor mutations must not trigger redundant permanent ledger dumps"
        );

        // 3. Amending rule text MUST immediately record!
        let mut amended = volatile.clone();
        amended["events"][0]["markets"][0]["rules_primary"] =
            serde_json::json!("AMENDED: If avg >= $90,000 then YES.");
        assert!(
            dedup.should_record_page(
                true,
                "kalshi",
                "rest/events_open",
                "",
                1,
                "0:p3".to_owned(),
                amended.to_string().as_bytes(),
            ),
            "rule text amendment must immediately record"
        );

        // 4. Market finalizing (even with null settlement_value_dollars!) MUST immediately record!
        let mut finalized = amended.clone();
        finalized["events"][0]["markets"][0]["status"] = serde_json::json!("finalized");
        finalized["events"][0]["markets"][0]["result"] = serde_json::json!("no");
        finalized["events"][0]["markets"][0]["settlement_value_dollars"] = serde_json::Value::Null;
        assert!(
            dedup.should_record_page(
                true,
                "kalshi",
                "rest/events_settled",
                "",
                1,
                "1:p1".to_owned(),
                finalized.to_string().as_bytes(),
            ),
            "market finalization lifecycle transition must immediately record"
        );

        // 5. Financial / non-catalog frame (balance attestation) MUST NEVER be semantically dropped!
        let bal1 = br#"{"balance": 2269, "portfolio_value": 0}"#;
        let bal2 = br#"{"balance": 2269, "portfolio_value": 0, "ts": 2}"#;
        assert!(dedup.should_record_page(
            true,
            "kalshi",
            "rest/balance",
            "acct",
            1,
            "2:single".to_owned(),
            bal1,
        ));
        assert!(dedup.should_record_page(
            true,
            "kalshi",
            "rest/balance",
            "acct",
            1,
            "2:single-b".to_owned(),
            bal2,
        ));

        // 6. PMUS `assetPriceTerms.priceToBeat` moving from null -> concrete target MUST
        //    immediately defeat `SemanticPageDedup` and record onto the permanent ledger (`delta` #97).
        let pmus_null_target = br#"{"events":[{"markets":[{"slug":"cpc-btc-updown-5m-test","description":"BTC 5m","assetPriceTerms":{"indexSymbol":"BRTI","horizon":"5m","windowStart":"2026-12-12T01:00:00Z","windowEnd":"2026-12-12T01:05:00Z","priceToBeat":null,"priceDecimals":2}}]}]}"#;
        let pmus_set_target = br#"{"events":[{"markets":[{"slug":"cpc-btc-updown-5m-test","description":"BTC 5m","assetPriceTerms":{"indexSymbol":"BRTI","horizon":"5m","windowStart":"2026-12-12T01:00:00Z","windowEnd":"2026-12-12T01:05:00Z","priceToBeat":{"value":"91234.56","currency":"USD"},"priceDecimals":2}}]}]}"#;
        assert!(dedup.should_record_page(
            true,
            "polymarket-us",
            "rest/events_open",
            "",
            1,
            "p0".to_owned(),
            pmus_null_target,
        ));
        assert!(
            !dedup.should_record_page(
                true,
                "polymarket-us",
                "rest/events_open",
                "",
                1,
                "p1".to_owned(),
                pmus_null_target,
            ),
            "unchanged null priceToBeat page deduplicates cleanly"
        );
        assert!(
            dedup.should_record_page(
                true,
                "polymarket-us",
                "rest/events_open",
                "",
                1,
                "p2".to_owned(),
                pmus_set_target,
            ),
            "priceToBeat null -> value transition must immediately record on permanent ledger"
        );
    }

    #[test]
    fn symbol_bus_multi_source_union_and_ws_lifecycle_tick_zero_push() {
        let bus = super::SymbolBus::new();
        // 1. Pre-open source discovers upcoming 15m contracts BEFORE open.
        bus.publish_source_complete(
            "rest/events_unopened",
            &[
                "KXBTC15M-26DEC111430-30".to_owned(),
                "KXETH15M-26DEC111430-30".to_owned(),
            ],
        );
        // 2. Open source completes WITHOUT wiping the pre-open source's tickers!
        bus.publish_source_complete("rest/events_open", &["KXOPEN-1".to_owned()]);
        let all = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 100,
        });
        assert!(all.contains("KXBTC15M-26DEC111430-30"));
        assert!(all.contains("KXETH15M-26DEC111430-30"));
        assert!(all.contains("KXOPEN-1"));

        // 3. Live WS `market_lifecycle_v2` `created` pushes immediately into SymbolBus.
        let created_frame = br#"{"type":"market_lifecycle_v2","sid":1,"seq":1,"msg":{"market_ticker":"KXBTC15M-LIVE-NEW","event_type":"created","open_ts":1797028800,"close_ts":1797029700}}"#;
        super::publish_ws_lifecycle_symbols("kalshi", "ws/v2", "", 1, created_frame, &bus);
        let after_ws = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 100,
        });
        assert!(after_ws.contains("KXBTC15M-LIVE-NEW"));

        // 4. Positive control: multi-leg `multivariate_market_lifecycle` combinations carry live
        //    SBE L2 depth and MUST be admitted immediately with clean `close_ts` expiry retirement.
        let mve_frame = br#"{"type":"multivariate_market_lifecycle","sid":2,"seq":14,"msg":{"market_ticker":"KXMVECROSSCATEGORY-LIVE-1","event_type":"created","open_ts":1797016334,"close_ts":1797020000}}"#;
        super::publish_ws_lifecycle_symbols("kalshi", "ws/v2", "", 2, mve_frame, &bus);
        let after_mve = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 100,
        });
        assert!(after_mve.contains("KXMVECROSSCATEGORY-LIVE-1"));

        // Passing `close_ts` retires the expired MVE combo without retiring non-expired live symbols.
        assert_eq!(bus.prune_expired_live_declared(1_797_020_000), 0);
        assert_eq!(bus.prune_expired_live_declared(1_797_020_001), 1);
        let after_expire = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 100,
        });
        assert!(!after_expire.contains("KXMVECROSSCATEGORY-LIVE-1"));
        assert!(after_expire.contains("KXBTC15M-LIVE-NEW"));

        // 5. Settlement/finalization retires a live-only symbol cleanly.
        let settled_frame = br#"{"type":"market_lifecycle_v2","sid":1,"seq":2,"msg":{"market_ticker":"KXBTC15M-LIVE-NEW","event_type":"settled"}}"#;
        super::publish_ws_lifecycle_symbols("kalshi", "ws/v2", "", 1, settled_frame, &bus);
        let after_settle = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 100,
        });
        assert!(!after_settle.contains("KXBTC15M-LIVE-NEW"));
        assert!(after_settle.contains("KXOPEN-1"));
    }

    #[test]
    fn range_slot_sync_skips_filled_slots_on_append_and_resyncs_on_rewrite() {
        let bus = super::SymbolBus::new();
        let cap = 2usize;
        bus.publish_merge(&["A0".to_owned(), "A1".to_owned()]);
        let (v0, r0, l0) = bus.state_stamps();
        let slot0 = super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: cap,
        };
        let slot1 = super::WsSlotAssignment::RangeSlot {
            slot_idx: 1,
            capacity: cap,
        };
        // Initial connection (u64::MAX) requires sync on slot0.
        assert!(super::slot_needs_sync(slot0, v0, r0, l0, u64::MAX, u64::MAX, 0, false));
        // After slot0 synced at (v0, r0, l0), appending a symbol into slot1 MUST NOT wake slot0!
        bus.publish_live_declared("A2");
        let (v1, r1, l1) = bus.state_stamps();
        assert_eq!(r1, r0, "append-only update must not bump rewrite_epoch");
        assert!(
            !super::slot_needs_sync(slot0, v1, r1, l1, v0, r0, l0, false),
            "filled slot 0 must skip sync in O(1) when tail slot 1 receives an appended symbol"
        );
        assert!(
            super::slot_needs_sync(slot1, v1, r1, l1, v0, r0, l0, false),
            "tail slot 1 must wake immediately for its new symbol"
        );
        // Retiring a symbol bumps rewrite_epoch and forces every slot to resync cleanly.
        bus.retire_live_declared("A2");
        let (v2, r2, l2) = bus.state_stamps();
        assert!(r2 > r1, "removal must bump rewrite_epoch");
        assert!(
            super::slot_needs_sync(slot0, v2, r2, l2, v1, r1, l1, false),
            "rewrite_epoch bump must trigger clean resync"
        );
        // Pending multi-chunk ack pacing always stays true until caught up.
        assert!(super::slot_needs_sync(slot0, v2, r2, l2, v2, r2, l2, true));
    }

    #[test]
    fn ws_dial_priority_and_subscription_ack_detection_are_protocol_general() {
        let json_grammar = view::WsSubscribeGrammar::JsonCmdParams {
            symbol_field: "market_tickers".to_owned(),
            symbol_channels: vec!["orderbook_delta".to_owned()],
            symbol_requires_auth: true,
            delete_action: Some("delete_markets".to_owned()),
            extra_params: std::collections::BTreeMap::new(),
            server_shard: false,
        };
        let private_spec = view::WsStreamSpec {
            channel: "ws/v2".to_owned(),
            default_hosts: vec!["user-ws.example".to_owned()],
            server_override_key: None,
            path: "/ws".to_owned(),
            subprotocol: None,
            auth_mode: view::WsAuthMode::RequiredHeader,
            shards: 1,
            chunk_size: 250,
            max_subs_per_connection: None,
            max_symbols_per_connection: None,
            grammar: json_grammar.clone(),
            global_channels: vec![],
            authed_channels: vec!["fill".to_owned()],
            uses_discovered_symbols: false,
            wait_for_symbols: false,
        };
        let mut public_book_spec = private_spec.clone();
        public_book_spec.uses_discovered_symbols = true;
        public_book_spec.max_symbols_per_connection = Some(5000);
        let mut public_global_spec = private_spec.clone();
        public_global_spec.auth_mode = view::WsAuthMode::OptionalHeader;

        assert_eq!(super::ws_dial_priority(&private_spec), crate::governor::Priority::OrderSubmit);
        assert_eq!(super::ws_dial_priority(&public_global_spec), crate::governor::Priority::LiveDiscovery);
        assert_eq!(super::ws_dial_priority(&public_book_spec), crate::governor::Priority::HistoryBackfill);

        assert!(super::payload_acks_subscription(
            &json_grammar,
            1,
            br#"{"id":1,"type":"subscribed","msg":{"channel":"orderbook_delta","sid":4}}"#
        ));
        assert!(super::payload_acks_subscription(
            &json_grammar,
            1,
            br#"{"id":2,"type":"ok","msg":{}}"#
        ));
        assert!(!super::payload_acks_subscription(&json_grammar, 2, &[1, 2, 3, 4]));
    }
}
