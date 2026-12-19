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

pub(crate) mod details;
pub mod ibkr_public;
mod lines;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io;
use std::os::fd::BorrowedFd;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use codec::FRAME_KIND_HISTORY_COMPLETE;
use serde_json::{json, Value};
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use view::{
    BrokerageSessionSpec, ContractDiscoveryQuery, FeedManifestSpec, FeedPriority, PaginationSpec,
    RestHostKind, SymbolExtractSpec, WsAuthMode, WsStreamSpec, WsSubscribe,
};
use wire::credentials::Credentials;
use wire::http1::{HttpConnection, Response};
use wire::ntp;
use wire::poll::{WakeHandle, WakeablePoll};
use wire::sign::{sha256, Header};
use wire::tls::{ShutdownHandle, TrustStore};

use crate::latency::{LatencyRegistry, RouteWatch};
use wire::tws::TwsConnection;
use wire::ws::{WsConnection, WsMessage};

use crate::governing::GoverningQueue;
use crate::governor::{Priority, RateGovernor};
use crate::{ArrivalClock, AsyncTapeSink, HandleGuard, StopSignal, TwsConfig};

const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
const HTTP_READ_TIMEOUT: Duration = Duration::from_secs(15);
const WS_POLL_SLICE: Duration = Duration::from_secs(5);
const WS_PING_INTERVAL: Duration = Duration::from_secs(15);
const WS_IDLE_RECONNECT: Duration = Duration::from_secs(45);
const WS_UNCORRELATED_SEND_INTERVAL: Duration = Duration::from_millis(500);

// A correlated reply shares the socket with an entire snapshot burst.
// Keep its command outstanding for the connection's liveness window, even
// when the peer continues to send data without acknowledging the command.
fn subscription_wait(subscribe: &WsSubscribe) -> Duration {
    match subscribe.numbered {
        Some(_) => WS_IDLE_RECONNECT,
        None => WS_UNCORRELATED_SEND_INTERVAL,
    }
}

/// What capture fills a declared message's places with ([`WsSubscribe`]).
struct Filling<'a> {
    id: u64,
    topics: &'a [Value],
    symbols: &'a [String],
    sid: Option<u64>,
    /// The connection's shard, and how many the stream has where it is divided by a count.
    shard: Option<usize>,
    shards: Option<usize>,
    authed: bool,
    jwt: Option<&'a str>,
}

/// Whether a declared value holds `token` as a whole string anywhere in it.
pub(crate) fn holds(value: &Value, token: &str) -> bool {
    match value {
        Value::String(text) => text == token,
        Value::Array(items) => items.iter().any(|item| holds(item, token)),
        Value::Object(members) => members.values().any(|member| holds(member, token)),
        Value::Null | Value::Bool(_) | Value::Number(_) => false,
    }
}

/// A declared value with its places filled, or none where its declaration makes it absent.
fn filled(value: Value, with: &Filling<'_>) -> Result<Option<Value>, String> {
    match value {
        Value::String(text) => Ok(match text.as_str() {
            "$id" => Some(json!(with.id)),
            "$topics" => Some(Value::Array(with.topics.to_vec())),
            "$symbols" => Some(json!(with.symbols)),
            "$sid" => Some(json!(with.sid.ok_or("a message names a subscription the venue has not numbered")?)),
            "$shard" => Some(json!(with.shard.ok_or("a message names a shard on a connection that has none")?)),
            "$shards" => Some(json!(with.shards.ok_or("a message names the shard count of a stream that states none")?)),
            "$jwt" => with.jwt.map(|token| json!(token)),
            _ => Some(Value::String(text)),
        }),
        Value::Object(mut members) => {
            if let Some(inner) = members.remove("$authed") {
                return if with.authed { filled(inner, with) } else { Ok(None) };
            }
            if let Some(inner) = members.remove("$sharded") {
                return if with.shards.is_some_and(|count| count > 1) { filled(inner, with) } else { Ok(None) };
            }
            if let Some(separator) = members.remove("$join") {
                let separator = separator.as_str().ok_or("a $join names its separator")?.to_owned();
                let Some(Value::Array(parts)) = members.remove("parts") else {
                    return Err("a $join lists its parts".into());
                };
                let mut pieces = Vec::with_capacity(parts.len());
                for part in parts {
                    match filled(part, with)? {
                        Some(Value::String(piece)) => pieces.push(piece),
                        Some(Value::Number(number)) => pieces.push(number.to_string()),
                        Some(Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_)) | None => {
                            return Err("a $join joins strings and numbers".into())
                        }
                    }
                }
                return Ok(Some(json!(pieces.join(&separator))));
            }
            let mut out = serde_json::Map::new();
            for (key, member) in members {
                if let Some(member) = filled(member, with)? {
                    out.insert(key, member);
                }
            }
            Ok(Some(Value::Object(out)))
        }
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                if let Some(item) = filled(item, with)? {
                    out.push(item);
                }
            }
            Ok(Some(Value::Array(out)))
        }
        leaf @ (Value::Null | Value::Bool(_) | Value::Number(_)) => Ok(Some(leaf)),
    }
}

/// A declared message as it is sent and as it is recorded, or none where its declaration makes
/// it absent on this connection. The two differ only by the signed token, which is sent and
/// never recorded.
fn declared_message(message: &Value, with: &Filling<'_>) -> Result<Option<(String, String)>, String> {
    let Some(sent) = filled(message.clone(), with)? else {
        return Ok(None);
    };
    let recorded = match with.jwt {
        None => sent.to_string(),
        Some(_) => filled(message.clone(), &Filling { jwt: None, ..*with })?
            .ok_or("a message is absent without its token")?
            .to_string(),
    };
    Ok(Some((sent.to_string(), recorded)))
}

/// A declared message, parsed.
fn declared(message: &str) -> Result<Value, String> {
    serde_json::from_str(message).map_err(|e| format!("ws subscribe message: {e}"))
}

/// A fresh signed token for a message that holds one, on a stream whose venue signs each message.
fn message_jwt(spec: &WsStreamSpec, message: &Value, creds: &Credentials, origin: &str) -> Result<Option<String>, String> {
    let signs = matches!(spec.auth_mode, WsAuthMode::PerMessageJwt | WsAuthMode::RequiredPerMessageJwt);
    if signs && holds(message, "$jwt") {
        sign_ws_jwt(creds, origin)
    } else {
        Ok(None)
    }
}

/// A declared topic: a symbol topic with its symbol filled in where it holds the whole string
/// `"$symbol"`, and each `{"$join": separator, "parts": [...]}` it holds as its parts joined by
/// the separator; a fixed topic as declared.
fn template_topic(topic: &str, symbol: Option<&str>) -> Result<Value, String> {
    fn fill(value: Value, symbol: Option<&str>) -> Result<Value, String> {
        match value {
            Value::String(text) if text == "$symbol" => symbol.map(|s| json!(s)).ok_or_else(|| "a fixed topic names $symbol".to_owned()),
            Value::Object(members) if members.contains_key("$join") => {
                let separator = members.get("$join").and_then(Value::as_str).ok_or("a $join names its separator")?.to_owned();
                let parts = members.get("parts").and_then(Value::as_array).ok_or("a $join lists its parts")?;
                let mut pieces = Vec::with_capacity(parts.len());
                for part in parts {
                    let Value::String(piece) = fill(part.clone(), symbol)? else {
                        return Err("a $join joins strings".into());
                    };
                    pieces.push(piece);
                }
                Ok(json!(pieces.join(&separator)))
            }
            Value::Array(items) => items.into_iter().map(|item| fill(item, symbol)).collect::<Result<Vec<_>, _>>().map(Value::Array),
            Value::Object(members) => members
                .into_iter()
                .map(|(key, member)| fill(member, symbol).map(|filled| (key, filled)))
                .collect::<Result<serde_json::Map<_, _>, _>>()
                .map(Value::Object),
            leaf @ (Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_)) => Ok(leaf),
        }
    }
    let template: Value = serde_json::from_str(topic).map_err(|e| format!("ws template topic: {e}"))?;
    fill(template, symbol)
}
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

/// Append a declarative cursor-anchored lookback query parameter to a REST path:
/// starts at `now_unix_s - initial_lookback_s` on the first completed poll of a run, and on every
/// subsequent poll anchors `from` to `last_ok_unix_s - lookback_s` (clamped at
/// `now_unix_s - max_back` so a prolonged stall respects the venue's candle cap while returning
/// `gap_exceeded = true` so the gap is logged explicitly). A late or failed poll does not advance
/// `last_ok_unix_s`, so the next successful poll automatically recovers the missed interval.
fn apply_time_window(
    path: &str,
    window: &view::TimeWindowQuery,
    now_unix_s: u64,
    last_ok_unix_s: Option<u64>,
) -> Option<(String, bool)> {
    let max_back = match window.initial_lookback_s {
        Some(initial) if initial > window.lookback_s => initial,
        Some(_) | None => window.lookback_s,
    };
    let earliest_s = now_unix_s.checked_sub(max_back)?;
    let (start_s, gap_exceeded) = match last_ok_unix_s {
        None => (earliest_s, false),
        Some(prev) => match prev.checked_sub(window.lookback_s) {
            Some(desired) if desired >= earliest_s => (desired, false),
            Some(_) | None => (earliest_s, true),
        },
    };
    Some((
        append_query_param(path, &window.parameter, &start_s.to_string()),
        gap_exceeded,
    ))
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

/// How many times a walk asks for one page before it gives the walk up. A walk the state rests on
/// counts only once its last page is in: a walk of an endpoint that states a whole set
/// (`states_whole_set`) closes what it does not list only then (intake's `close_absent`), and an
/// account's history stream, or a walk to genesis, is stated only then. One lost page loses the
/// whole walk, and Kalshi's open RFQs are about 6,400 pages to a walk. Such a walk asks for a
/// page again, each attempt waiting only on the rate governor, which
/// holds it to what the venue states (its limits, a throttle's `Retry-After`); any other walk asks
/// once, as before.
fn whole_set_attempts(whole_set: bool) -> u32 {
    if whole_set {
        8
    } else {
        1
    }
}

/// What one request for a page came to ([`ask_page`]).
#[derive(Debug, PartialEq, Eq)]
enum Attempt<T> {
    /// The page, answered.
    Page(T),
    /// Lost to something a later attempt can clear: the connection, the venue's throttle or its
    /// server failing, a body cut off.
    Retry,
    /// Refused for a reason asking again does not change.
    GiveUp,
    /// The run is stopping.
    Stopped,
}

/// What a reply refusing a page says of asking again: the venue's throttle (429) or its server
/// failing (5xx) may answer a later attempt; any other refusal is the request's.
fn refused<T>(status: u16) -> Attempt<T> {
    if status == 429 || (500..600).contains(&status) {
        Attempt::Retry
    } else {
        Attempt::GiveUp
    }
}

/// Ask for one page with `once`, up to `attempts` times: again after a [`Attempt::Retry`], with no
/// wait of its own (each attempt waits on the rate governor, which holds it to the venue's stated
/// limits and throttles). The page, or why there is none: a refusal, a stop, or every attempt lost
/// (as [`Attempt::GiveUp`]).
fn ask_page<T>(attempts: u32, stop: &StopSignal, mut once: impl FnMut() -> Attempt<T>) -> Attempt<T> {
    for _ in 0..attempts {
        if stop.is_stopped() {
            return Attempt::Stopped;
        }
        match once() {
            Attempt::Retry => {}
            Attempt::Page(page) => return Attempt::Page(page),
            Attempt::GiveUp => return Attempt::GiveUp,
            Attempt::Stopped => return Attempt::Stopped,
        }
    }
    Attempt::GiveUp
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

mod dial;
mod discovery;
mod symbols;
use discovery::Discovery;
pub use symbols::SymbolBus;
pub(crate) use symbols::{Demand, DemandFeed};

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
    conns: BTreeMap<String, (HttpConnection, crate::HandleGuard, RouteWatch)>,
    routes: Arc<LatencyRegistry>,
    /// When the kernel received the last byte of the last response this pool returned.
    arrived_wall_ns: Option<u64>,
}

impl KeepAlivePool {
    fn new(routes: &Arc<LatencyRegistry>) -> Self {
        Self {
            conns: BTreeMap::new(),
            routes: Arc::clone(routes),
            arrived_wall_ns: None,
        }
    }

    /// When the kernel received the last byte of the response `get` last returned.
    fn arrived(&self) -> Option<u64> {
        self.arrived_wall_ns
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
        if let Some((mut conn, guard, route)) = self.conns.remove(host) {
            if conn.check_idle_alive() {
                match conn.request("GET", target, headers, None, stop.flag()) {
                    Ok(resp) => {
                        governor.observe_response(origin, &resp);
                        self.arrived_wall_ns = conn.arrived_wall_ns();
                        if conn.is_reusable() {
                            self.conns.insert(host.to_owned(), (conn, guard, route));
                        }
                        return Ok(resp);
                    }
                    Err(_) if !stop.is_stopped() => {
                        drop((guard, route));
                        // Peer closed keep-alive socket concurrently: reconnect once below.
                    }
                    Err(err) => return Err(err),
                }
            } else {
                drop((guard, route));
            }
        }
        let mut guard = None;
        let routes = &self.routes;
        let mut conn = HttpConnection::connect_interruptible(
            host,
            port,
            trust,
            CONNECT_TIMEOUT,
            Some(HTTP_READ_TIMEOUT),
            stop.flag(),
            |sock| {
                let socket = ShutdownHandle::of(sock)?;
                let route =
                    routes.watch(origin, host, None, wire::tcp::KERNEL_STAMPS, socket.clone());
                guard = Some((stop.register(socket), route));
                Ok(())
            },
        )?;
        let resp = conn.request("GET", target, headers, None, stop.flag())?;
        self.arrived_wall_ns = conn.arrived_wall_ns();
        governor.observe_response(origin, &resp);
        if conn.is_reusable() {
            if let Some((g, route)) = guard {
                self.conns.insert(host.to_owned(), (conn, g, route));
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
    append_stamped(sink, stop, clock::now(), record)
}

fn storage_class_of(class: codec::FrameStorage) -> StorageClass {
    match class {
        codec::FrameStorage::Custody => StorageClass::Custody,
        codec::FrameStorage::Permanent => StorageClass::Permanent,
        codec::FrameStorage::Rolling => StorageClass::Rolling,
    }
}

fn append_stamped(
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stamp: clock::Stamp,
    record: Record,
) -> bool {
    let class = match &record {
        Record::Frame {
            origin,
            channel,
            direction,
            kind,
            payload,
            ..
        } => storage_class_of(codec::frame_storage_class(
            sink.codecs(),
            origin,
            channel,
            *direction == Direction::In,
            *kind,
            payload,
            *direction == Direction::In,
        )),
        Record::Began { .. }
        | Record::Stopped { .. }
        | Record::Word { .. }
        | Record::OrderIntent { .. }
        | Record::OrderOutcome { .. }
        | Record::Forecast { .. }
        | Record::EconomicDecision { .. } => StorageClass::Custody,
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
        StorageClass::Custody,
    );
}

fn record_stream_closed(
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stream_id: u64,
    origin: &str,
    reason: &str,
) {
    sink.close_market(origin, stream_id);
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
        StorageClass::Custody,
    );
}

#[allow(clippy::too_many_arguments)]
fn record_http_body(
    arrived_wall_ns: Option<u64>,
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    stream_id: u64,
    origin: &str,
    channel: &str,
    account: &str,
    kind: u16,
    payload: Vec<u8>,
) -> bool {
    // HTTP issues the next request only after consuming this entire response.
    let stamp = sink.arrived(origin, clock::now(), arrived_wall_ns, &mut ArrivalClock::default());
    append_stamped(
        sink,
        stop,
        stamp,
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

// Distinct selectors on one channel (spot, futures, different event
// populations) have independent walks and therefore independent withdrawals.
fn catalogue_source(host: &str, endpoint: &view::RestEndpointSpec) -> String {
    format!("{host}{}", endpoint.path)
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
            expiry: _,
        } => {
            if let Some(arr) = val.get(array_field.as_str()).and_then(Value::as_array) {
                for p in arr {
                    let status = if status_field.as_bytes().first() == Some(&b'/') {
                        p.pointer(status_field)
                    } else {
                        p.get(status_field.as_str())
                    };
                    let is_online = match status {
                        Some(Value::Bool(true)) => online_value == "true",
                        Some(Value::Bool(false)) => online_value == "false",
                        Some(Value::String(text)) => text == online_value,
                        _ => false,
                    };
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

/// When each product of a page expires, in seconds since the Unix epoch, where the endpoint's
/// declaration names the member that states it.
fn extract_ends_from_page(spec: &SymbolExtractSpec, val: &Value) -> Vec<(String, u64)> {
    let SymbolExtractSpec::OnlineProducts { array_field, symbol_field, expiry: Some((field, per_second)), .. } = spec else {
        return Vec::new();
    };
    let Some(products) = val.get(array_field.as_str()).and_then(Value::as_array) else {
        return Vec::new();
    };
    products
        .iter()
        .filter_map(|product| {
            let symbol = product.get(symbol_field.as_str()).and_then(Value::as_str)?;
            let stated = product.get(field.as_str()).and_then(Value::as_u64)?;
            Some((symbol.to_owned(), stated / per_second))
        })
        .collect()
}

/// The wall clock in whole seconds since the Unix epoch.
fn wall_secs() -> u64 {
    clock::now().wall_ns / 1_000_000_000
}

/// The symbols a stream subscribes of those discovered for its slot: all of them, or where the
/// stream declares a window, those whose stated expiry falls inside it. With them, the second
/// at which the next symbol comes inside the window: time brings one in with no change to the
/// discovered set, so the stream reads the clock again then.
fn stream_symbols(
    spec: &WsStreamSpec,
    symbol_bus: &SymbolBus,
    discovered: BTreeSet<String>,
) -> (BTreeSet<String>, Option<u64>) {
    match spec.symbols_expiring_within_secs {
        None => (discovered, None),
        Some(within) => {
            let (inside, next_end) = symbol_bus.ending_by(discovered, wall_secs() + within);
            (inside, next_end.map(|end| end - within))
        }
    }
}

fn status_accepted(status: u16, extra: &[u16]) -> bool {
    status == HTTP_OK_FRAME_KIND || extra.contains(&status)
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

/// What a page of a catalog endpoint declares, entity by entity. `None` where the page cannot
/// be read, is empty, or holds anything that is not a standing declaration (a balance, a fill,
/// a book): such a page is always recorded.
pub(crate) fn page_declarations(
    codecs: &codec::Codecs,
    origin: &str,
    channel: &str,
    account: &str,
    stream_id: u64,
    body: &[u8],
) -> Option<Vec<(Vec<u8>, [u8; 32])>> {
    let events = match codecs.decode(origin, channel, account, stream_id, body) {
        Ok(events) => events,
        Err(_) => return None,
    };
    if events.is_empty() {
        return None;
    }
    events.iter().map(view::Event::declares).collect()
}

/// Queue the governing sources the events of one frame cite, read as the run's declarations
/// bind it.
fn enqueue_governing_from_frame(
    codecs: &codec::Codecs,
    governing: &GoverningQueue,
    origin: &str,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) {
    if let Ok(events) = codecs.decode(origin, channel, account, stream_id, payload) {
        let _ = governing.enqueue_from_events(&events);
    }
}

// ================================================================================================
// Engine 1: Generic Declarative REST Manifest Poller (Persistent Keep-Alive, ZERO venue names!)
// ================================================================================================

pub(crate) fn linked(endpoint: &view::RestEndpointSpec) -> bool {
    endpoint.key_query.as_ref().is_some_and(|query| !query.inputs.is_empty())
}

/// True for a leading single-shot or once-walked metadata/fee/account-tier endpoint on an
/// origin's `live` lane that should complete on cycle 0 before sibling book streams and child
/// market lookups start.
pub(crate) fn is_bootstrap_prerequisite(ep: &view::RestEndpointSpec) -> bool {
    ep.every_n_cycles > 0
        && ep.phase_offset == 0
        && matches!(ep.priority, view::FeedPriority::LiveDiscovery)
        && ep.key_query.is_none()
        && ep.extract_symbols.is_none()
        && ep.states_whole_set.is_none()
        && !ep.extract_wallet_uuids
        && matches!(
            ep.pagination,
            PaginationSpec::Single
                | PaginationSpec::Cursor {
                    full_walk_once: true,
                    ..
                }
        )
}

/// Count of leading prerequisite endpoints at the front of an origin's `live` REST lane.
pub(crate) fn leading_prerequisite_count(eps: &[view::RestEndpointSpec]) -> usize {
    if eps.iter().any(|ep| ep.channel == ibkr_public::CATALOG) {
        return 0;
    }
    eps.iter()
        .take_while(|ep| is_bootstrap_prerequisite(ep))
        .count()
}

/// Linked lookups drain the keys nominated since the previous drain. The poller
/// refreshes them on the next parent walk, including after a failed request,
/// a partial response or a correction to an already archived result.
#[derive(Default)]
struct PageKeys(BTreeMap<usize, BTreeSet<String>>);

fn extract_pair_key(row: &Value, pair: &view::terms::KeyPair) -> Option<String> {
    let mut cur = row;
    for segment in &pair.object_path {
        cur = cur.get(segment)?;
    }
    let raw_prefix = cur.get(&pair.prefix_field).and_then(Value::as_str)?;
    let raw_bytes = raw_prefix.as_bytes();
    let strip_bytes = pair.strip_prefix.as_bytes();
    if raw_bytes.len() <= strip_bytes.len() || &raw_bytes[..strip_bytes.len()] != strip_bytes {
        return None;
    }
    let stripped = raw_prefix[strip_bytes.len()..].to_ascii_lowercase();
    if pair.exclude_prefixes.iter().any(|ex| ex == &stripped) {
        return None;
    }
    let val = cur
        .get(&pair.value_field)
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())?;
    Some(format!("{stripped}{}{val}", pair.separator))
}

impl PageKeys {
    fn observe(&mut self, endpoints: &[view::RestEndpointSpec], channel: &str, page: &Value, cycle: u64) {
        for (index, endpoint) in endpoints.iter().enumerate() {
            if cycle % u64::from(endpoint.every_n_cycles.max(1)) != u64::from(endpoint.phase_offset) {
                continue;
            }
            let Some(query) = &endpoint.key_query else { continue };
            for input in query.inputs.iter().filter(|input| input.channel == channel) {
                let Some(rows) = page.get(&input.array).and_then(Value::as_array) else {
                    continue;
                };
                for row in rows {
                    for field in &input.fields {
                        if let Some(key) = row.get(field).and_then(Value::as_str).filter(|k| !k.is_empty()) {
                            self.0.entry(index).or_default().insert(key.to_owned());
                        }
                    }
                    if let Some(pair) = &input.pair {
                        if let Some(nested) = &pair.nested_array {
                            if let Some(children) = row.get(nested).and_then(Value::as_array) {
                                for child in children {
                                    if let Some(key) = extract_pair_key(child, pair) {
                                        self.0.entry(index).or_default().insert(key);
                                    }
                                }
                            }
                        } else if let Some(key) = extract_pair_key(row, pair) {
                            self.0.entry(index).or_default().insert(key);
                        }
                    }
                }
            }
        }
    }

    fn paths(&mut self, index: usize, endpoint: &view::RestEndpointSpec) -> Vec<String> {
        let Some(query) = &endpoint.key_query else {
            return vec![endpoint.path.clone()];
        };
        let keys: Vec<_> = self.0.remove(&index).into_iter().flatten().collect();
        if query.repeat_parameter {
            return keys
                .chunks(query.batch_size.get())
                .map(|batch| {
                    let mut out = endpoint.path.clone();
                    for key in batch {
                        out = append_query_param(&out, &query.parameter, &percent_encode_query(key));
                    }
                    out
                })
                .collect();
        }
        if matches!(endpoint.pagination, PaginationSpec::Single) {
            let (base, _) = endpoint
                .path
                .rsplit_once('/')
                .expect("validated path parameter");
            return keys
                .iter()
                .map(|key| format!("{base}/{}", percent_encode_query(key)))
                .collect();
        }
        keys.chunks(query.batch_size.get())
            .map(|batch| {
                append_query_param(
                    &endpoint.path,
                    &query.parameter,
                    &percent_encode_query(&batch.join(",")),
                )
            })
            .collect()
    }
}

/// Child -> requested parent. One event may contain several children.
/// A response for one child cannot discharge another, and a failed or
/// incomplete walk leaves the absent children eligible for the next pass.
#[derive(Default)]
struct LifecycleKeys {
    targets: BTreeMap<String, symbols::LifecycleTarget>,
    advanced: bool,
    /// For each listing asked for the underlying its determination rests on: when it was
    /// nominated and how many requests have been made.
    asked: BTreeMap<String, (Instant, usize)>,
    /// Listings every allowed request for which was answered without the value, the market
    /// still not final: the venue states none for them, or not within the schedule.
    exhausted: u64,
    /// Listings the reply showed final with no value: the venue states none for them.
    finalized_unstated: u64,
    /// The two counts as last reported.
    reported: (u64, u64),
}

// classified(venue_cited): Kalshi GET /markets, "Responses are cached for a short time, so prices, sizes and status can lag the exchange by several seconds"
/// When each request for a determination's stated underlying is due, after its nomination. The
/// venue's listings are served from a cache that can lag the exchange by several seconds, so the
/// first request waits past that lag, which also gathers a boundary's determinations into full
/// batches; past the last request the replies stand as stated.
const STATED_AFTER_SECS: [u64; 3] = [3, 10, 30];

/// Whether an endpoint runs on this pass. A pass the poll interval timed runs every endpoint on
/// its cycle schedule; one a nomination or a due lookup woke early runs only the lifecycle
/// lookups, so a burst of determinations never multiplies the scheduled polls.
fn runs_this_pass(
    ep: &view::RestEndpointSpec,
    linked_lane: bool,
    timed: bool,
    force_initial_symbols: bool,
    cycle: u64,
) -> bool {
    if ep.every_n_cycles == 0 {
        return false;
    }
    if linked_lane {
        return true;
    }
    if !timed {
        return ep.key_query.as_ref().is_some_and(|q| q.lifecycle.is_some());
    }
    let n = u64::from(ep.every_n_cycles);
    force_initial_symbols || cycle % n == u64::from(ep.phase_offset) % n
}

impl LifecycleKeys {
    /// Put the requests due on `ep` at `now` in `keys`. A listing asked for a stated underlying
    /// whose every allowed request was answered without it ends here, counted.
    fn prepare(
        &mut self,
        bus: &SymbolBus,
        index: usize,
        ep: &view::RestEndpointSpec,
        keys: &mut PageKeys,
        now: Instant,
    ) {
        bus.take_nominations(&mut self.targets);
        let mut due = Vec::new();
        let mut exhausted = 0;
        let asked = &mut self.asked;
        self.targets.retain(|key, target| {
            if target.channel != ep.channel {
                return true;
            }
            if target.need == symbols::Need::Declaration {
                due.push(target.key.clone());
                return true;
            }
            let (nominated, made) = asked.entry(key.clone()).or_insert((now, 0));
            let Some(after) = STATED_AFTER_SECS.get(*made) else {
                exhausted += 1;
                asked.remove(key);
                return false;
            };
            if nominated.checked_add(Duration::from_secs(*after)).is_none_or(|at| at <= now) {
                due.push(target.key.clone());
                *made += 1;
            }
            true
        });
        keys.0.entry(index).or_default().extend(due);
        // A request replaced by one for the declaration keeps no schedule.
        let targets = &self.targets;
        self.asked.retain(|key, _| {
            targets.get(key).is_some_and(|t| t.need == symbols::Need::StatedUnderlying)
        });
        self.exhausted += exhausted;
    }

    /// Both counts of determined listings whose lookup stated no underlying, where they changed
    /// since last reported: (still without one after every request, finalized without one).
    fn report(&mut self) -> Option<(u64, u64)> {
        let now = (self.exhausted, self.finalized_unstated);
        (now != self.reported).then(|| {
            self.reported = now;
            now
        })
    }

    /// When the next request for a stated underlying falls due: none once every allowed request
    /// is made, so the listing ends at the next pass without waking the lane early.
    fn next_due(&self) -> Option<Instant> {
        self.targets
            .iter()
            .filter(|(_, target)| target.need == symbols::Need::StatedUnderlying)
            .filter_map(|(key, _)| {
                let (nominated, made) = self.asked.get(key)?;
                let after = STATED_AFTER_SECS.get(*made)?;
                nominated.checked_add(Duration::from_secs(*after))
            })
            .min()
    }

    fn delivered(&mut self, bus: &SymbolBus, channel: &str, events: &[view::Event]) {
        for event in events {
            // The value stated, or the market final without one: either answers the request.
            if let view::Event::Determination { listing, stated_underlying, preliminary, .. } = event {
                let Ok(child) = std::str::from_utf8(listing.id().code()) else {
                    continue;
                };
                let asked = self.targets.get(child).is_some_and(|requested| {
                    requested.channel == channel && requested.need == symbols::Need::StatedUnderlying
                });
                if asked && (stated_underlying.is_some() || !preliminary) {
                    self.targets.remove(child);
                    self.asked.remove(child);
                    if stated_underlying.is_none() {
                        self.finalized_unstated += 1;
                    }
                }
                continue;
            }
            let view::Event::ListingDeclared {
                listing, params, ..
            } = event
            else {
                continue;
            };
            let Ok(child) = std::str::from_utf8(listing.id().code()) else {
                continue;
            };
            let Some(requested) = self.targets.get_mut(child) else {
                continue;
            };
            // A declaration answers a request for the declaration, not for a stated value.
            if requested.channel != channel || requested.need != symbols::Need::Declaration {
                continue;
            }
            if let Some(parent) = &requested.follow {
                if let Some(next) = bus.parent_target(parent, params) {
                    *requested = next;
                    self.advanced = true;
                }
                continue;
            }
            if bus.matches_target(requested, child, params) {
                self.targets.remove(child);
            }
        }
    }
}

/// Decide `(full_walk, incremental_history)` for a cursor-paginated endpoint.
///
/// Whole-set endpoints (`full_walk_once = false`, e.g. `rest/positions`, `rest/accounts`)
/// always walk to EOF on every cycle. Append-only history endpoints (`full_walk_once = true`,
/// `stamp_complete = true`, e.g. PMUS `rest/activities`, Coinbase `rest/fills`) walk to genesis
/// EOF once on cycle 0 (stamping `FRAME_KIND_HISTORY_COMPLETE`) and then refresh incrementally
/// on subsequent cycles until overlapping already-recorded head items — eliminating 20-page
/// genesis re-walks while preserving gap-free coverage across >100-item bursts.
fn cursor_walk_mode(
    full_walk_once: bool,
    stamp_complete: bool,
    walked_whole: bool,
) -> (bool, bool) {
    let full_walk = !full_walk_once || !walked_whole;
    let incremental_history = stamp_complete && full_walk_once && walked_whole;
    (full_walk, incremental_history)
}

/// Content digests of each element in the primary (largest) top-level JSON array of a cursor history page.
fn cursor_page_item_digests(val: &Value) -> Vec<[u8; 32]> {
    let Some(obj) = val.as_object() else {
        return Vec::new();
    };
    let Some(items) = obj
        .values()
        .filter_map(Value::as_array)
        .max_by_key(|arr| arr.len())
    else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if let Ok(bytes) = serde_json::to_vec(item) {
            out.push(sha256(&bytes));
        }
    }
    out
}

/// Generic REST acquisition poller driven strictly by [`FeedManifestSpec`] data loaded from
/// `rows/sources/<origin>.json`. Reuses persistent HTTP/1.1 keep-alive connections, runs in
/// isolated `LiveDiscovery` vs `HistoryBackfill` lanes, walks cycle-safe cursor/offset/page-token
/// and per-wallet endpoints to venue EOF, feeds canonical governing URLs from decoded events,
/// deduplicates unchanged catalog pages, and publishes versioned symbol updates with zero thrash.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_rest_manifest_poller(
    origin: String,
    stream_id: u64,
    manifest: FeedManifestSpec,
    host_override: Option<String>,
    writer: Arc<AsyncTapeSink>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    symbol_bus: Arc<SymbolBus>,
    bootstrap_prerequisites: usize,
    keeper_lane: bool,
    governor: Arc<RateGovernor>,
    governing: Arc<GoverningQueue>,
    catalog: Arc<details::Catalog>,
    stop: StopSignal,
) {
    let mut bootstrap_guard =
        (bootstrap_prerequisites > 0).then(|| symbol_bus.bootstrap_guard());
    if manifest.rest_endpoints.iter().any(|ep| ep.channel == ibkr_public::CATALOG) {
        bootstrap_guard.take();
        return ibkr_public::run(origin, stream_id, manifest, writer, trust, governor, catalog, stop);
    }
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

    let mut pool = KeepAlivePool::new(writer.latency());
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
    let mut walked_whole: Vec<bool> = vec![false; manifest.rest_endpoints.len()];
    let mut history_head_items: Vec<BTreeMap<String, BTreeSet<[u8; 32]>>> =
        vec![BTreeMap::new(); manifest.rest_endpoints.len()];
    let mut last_time_window_unix_s: Vec<Option<u64>> = vec![None; manifest.rest_endpoints.len()];
    let linked_lane = manifest.rest_endpoints.iter().all(linked);
    let mut live_keys = LifecycleKeys::default();
    let listens = manifest.rest_endpoints.iter().any(|ep| {
        ep.key_query.as_ref().is_some_and(|q| q.lifecycle.is_some())
    });
    if linked_lane || listens {
        symbol_bus.wait_bootstrap(&stop);
    }
    let mut err_log_seen: BTreeSet<(String, u16)> = BTreeSet::new();
    let mut env_recorded_hosts: BTreeSet<String> = BTreeSet::new();
    let mut cycle: u64 = 0;
    let interval = Duration::from_secs(manifest.poll_interval_secs.max(1));
    // When the last pass the poll interval timed began.
    let mut timed_at: Option<Instant> = None;
    let mut keeper_gen = symbol_bus.keeper_generation();
    let mut keeper_woken = false;
    let mut last_keeper_wake: Option<Instant> = None;

    while !stop.is_stopped() {
        let started = Instant::now();
        let early_keeper = std::mem::take(&mut keeper_woken);
        let timed = linked_lane
            || early_keeper
            || timed_at.is_none_or(|at| started.checked_duration_since(at).is_some_and(|d| d >= interval));
        if timed {
            timed_at = Some(started);
        }
        // A roster belongs to this cycle only; no page can nominate
        // wallets before the complete parent list has closed.
        // The parent lane determines cadence. Only this consumer waits for
        // network replies, so a market lookup cannot stall cash or order polls.
        let mut page_keys = if linked_lane {
            symbol_bus.take_pages(&stop)
        } else {
            PageKeys::default()
        };
        let mut roster:Option<(String,intake::wallets::Roster)>=None;
        for (ep_idx, ep) in manifest.rest_endpoints.iter().enumerate() {
            if stop.is_stopped() {
                return;
            }
            if ep.auth_only && !authed {
                continue;
            }
            let mut walks = symbol_bus.walks(&manifest, ep);
            let force_initial_symbols = walks.iter().any(|walk| walk.bus.is_empty());
            if !runs_this_pass(ep, linked_lane, timed, force_initial_symbols, cycle) {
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

            let catalogue = catalogue_source(host, ep);
            let mut ep_walk_completed = false;
            let live_query = ep.key_query.as_ref().and_then(|query| query.lifecycle.as_ref());
            if live_query.is_some() {
                live_keys.prepare(&symbol_bus, ep_idx, ep, &mut page_keys, Instant::now());
                if let Some((exhausted, finalized)) = live_keys.report() {
                    eprintln!(
                        "capture: {origin} {}: determined listings whose lookup stated no underlying: {finalized} finalized without one, {exhausted} still without one after {} requests",
                        ep.channel,
                        STATED_AFTER_SECS.len(),
                    );
                }
            }
            let paths = page_keys.paths(ep_idx, ep);
            let mut time_window_poll_s = None;
            let paths = match &ep.time_window {
                Some(window) => {
                    // classified(wire_fact): nanoseconds in a second
                    let now_unix_s = clock::now().wall_ns / 1_000_000_000;
                    time_window_poll_s = Some(now_unix_s);
                    let mut warned = false;
                    paths
                        .into_iter()
                        .filter_map(|p| {
                            let (url, gap_exceeded) =
                                apply_time_window(&p, window, now_unix_s, last_time_window_unix_s[ep_idx])?;
                            if gap_exceeded && !warned {
                                warned = true;
                                if let Some(prev) = last_time_window_unix_s[ep_idx] {
                                    if let Some(gap_s) = now_unix_s.checked_sub(prev) {
                                        eprintln!(
                                            "capture: {origin} {}: time_window gap exceeded max lookback ({gap_s}s since last ok poll)",
                                            ep.channel,
                                        );
                                    }
                                }
                            }
                            Some(url)
                        })
                        .collect()
                }
                None => paths,
            };
            let single_batch_count = paths.len();
            let mut single_batch_ok: usize = 0;
            let mut handle_page = |body: &[u8], val: &Value, _page_num: usize| {
                if ep.extract_governing_urls {
                    enqueue_governing_from_frame(
                        writer.codecs(),
                        &governing,
                        &origin,
                        &ep.channel,
                        &account,
                        stream_id,
                        body,
                    );
                    let _ = governing.extract_and_enqueue_from_json(val);
                }
                for walk in &mut walks {
                    walk.page(&catalogue, val);
                }
                if live_query.is_some() {
                    if let Ok(events) = writer.codecs().decode(&origin, &ep.channel, &account, stream_id, body) {
                        live_keys.delivered(&symbol_bus, &ep.channel, &events);
                    }
                }
                symbol_bus.observe_page(&ep.channel, val, cycle);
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
                    // One reply of an endpoint that states a whole set is a complete walk of it:
                    // its request is recorded as a walk's first, and its reply stamped complete.
                    let whole_set = ep.states_whole_set.is_some();
                    for target in paths {
                        let Ok(hdrs) =
                            sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                        else {
                            continue;
                        };
                        if whole_set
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
                                    payload: serde_json::to_vec(&json!({ "schema": 1, "origin": origin,
                                        "channel": ep.channel, "target": target, "base_path": target,
                                        "cursor": null, "walk_id": format!("{origin}:{stream_id}:{ep_idx}:{}", clock::now().wall_ns),
                                        "page": 1 }))
                                    .expect("history request JSON"),
                                },
                            )
                        {
                            return;
                        }
                        let Ok(resp) = pool.get(
                            &rate_key, priority, &governor, host, 443, &target, &hdrs, &trust, &stop,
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
                                &target,
                            );
                            continue;
                        }
                        let Ok((_, body)) = gunzip_strict(resp) else {
                            continue;
                        };
                        if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                            handle_page(&body, &val, 1);
                            single_batch_ok += 1;
                            if single_batch_ok == single_batch_count {
                                ep_walk_completed = true;
                            }
                        }
                        if ep.require_auth && status==200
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
                        let kind = if whole_set { FRAME_KIND_HISTORY_COMPLETE } else { status };
                        // A page of a dedup endpoint is judged even when it is recorded anyway (a
                        // whole set), so what the endpoint last recorded is what it recorded.
                        let news = !ep.dedup_unchanged
                            || writer.page_is_news(&origin, &ep.channel, &account, stream_id, &body);
                        if (whole_set || news) && !record_http_body(pool.arrived(),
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
                    }
                }
                PaginationSpec::Cursor {
                    cursor_param,
                    cursor_field,
                    limit,
                    eof_field,
                    has_next_field,
                    end_cursor,
                    full_walk_once,
                    stamp_complete,
                } => {
                    for base_path in paths {
                        let (full_walk, incremental_history) = cursor_walk_mode(
                            *full_walk_once,
                            *stamp_complete,
                            walked_whole[ep_idx],
                        );
                        // A walk whose endpoint states a whole set is recorded request by request,
                        // as a full stamped walk or incremental history refresh is, so the fold
                        // knows where each walk began and never drops new history pages.
                        let whole_set = ep.states_whole_set.is_some();
                        let record_walk = (*stamp_complete && (full_walk || incremental_history))
                            || (whole_set && full_walk)
                            || (ep.require_auth && (full_walk || incremental_history));
                        let history_walk_id =
                            format!("{origin}:{stream_id}:{ep_idx}:{}", clock::now().wall_ns);
                        let mut cursor: Option<String> = None;
                        let mut seen_cursors: BTreeSet<String> = BTreeSet::new();
                        let mut page_num: usize = 0;
                        let mut walk_completed_cleanly = false;
                        let mut first_page_digests: Vec<[u8; 32]> = Vec::new();
                        let mut wallets=intake::wallets::Roster::new();
                        loop {
                            if stop.is_stopped() {
                                return;
                            }
                            let with_limit = append_query_param(&base_path, "limit", &limit.to_string());
                            let target = match &cursor {
                                Some(c) => append_query_param(
                                    &with_limit,
                                    cursor_param,
                                    &percent_encode_query(c),
                                ),
                                None => with_limit,
                            };
                            // A recorded walk (a whole set, an account's history, a walk to
                            // genesis) counts only once its last page is in, so a page lost to
                            // something a later attempt can clear is asked again at the same
                            // cursor, held to the venue's limit by the rate governor
                            // ([`whole_set_attempts`]).
                            let asked = ask_page(whole_set_attempts(record_walk), &stop, || {
                                let Ok(hdrs) =
                                    sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                                else {
                                    return Attempt::GiveUp;
                                };
                                if record_walk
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
                                        "channel": ep.channel, "target": target, "base_path": base_path,
                                        "cursor": cursor, "cursor_param": cursor_param, "limit": limit,
                                        "walk_id": history_walk_id, "page": page_num + 1 }),
                                            )
                                            .expect("history request JSON"),
                                        },
                                    )
                                {
                                    return Attempt::Stopped;
                                }
                                let Ok(resp) = pool.get(
                                    &rate_key, priority, &governor, host, 443, &target, &hdrs, &trust,
                                    &stop,
                                ) else {
                                    return Attempt::Retry;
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
                                    return refused(status);
                                }
                                let Ok((_, body)) = gunzip_strict(resp) else {
                                    return Attempt::Retry;
                                };
                                let Ok(val) = serde_json::from_slice::<Value>(&body) else {
                                    return Attempt::Retry;
                                };
                                Attempt::Page((status, body, val))
                            });
                            let (status, body, val) = match asked {
                                Attempt::Page(page) => page,
                                Attempt::Stopped => return,
                                Attempt::Retry | Attempt::GiveUp => break,
                            };
                            if ep.require_auth && status==200 && !account.is_empty() && env_recorded_hosts.insert(host.to_owned()) {
                                record_session_environment(&writer,&stop,stream_id,&origin,&account,host,true,&ep.channel);
                            }
                            page_num += 1;
                            handle_page(&body, &val, page_num);
                            let page_digests = if *stamp_complete && *full_walk_once {
                                cursor_page_item_digests(&val)
                            } else {
                                Vec::new()
                            };
                            if page_num == 1 && !page_digests.is_empty() {
                                first_page_digests = page_digests.clone();
                            }
                            let overlapped_prior = incremental_history
                                && history_head_items[ep_idx]
                                    .get(&base_path)
                                    .is_some_and(|prior| {
                                        !prior.is_empty()
                                            && page_digests.iter().any(|d| prior.contains(d))
                                    });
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
                                    .filter(|s| !s.is_empty() && end_cursor.as_deref() != Some(*s))
                                    .map(str::to_owned)
                            };
                            let page_eof = eof_flag || next_cursor.is_none();
                            // The last page of a full walk that reached genesis, or of one whose
                            // endpoint states a whole set, is stamped complete.
                            let reached_genesis =
                                (*stamp_complete || whole_set) && full_walk && page_eof;
                            let kind = if reached_genesis {
                                FRAME_KIND_HISTORY_COMPLETE
                            } else {
                                status
                            };
                            // Judged even when the walk is recorded whole, so what the endpoint
                            // last recorded is what it recorded.
                            let news = !ep.dedup_unchanged
                                || writer.page_is_news(&origin, &ep.channel, &account, stream_id, &body);
                            let must_record = record_walk || news;
                            if must_record
                                && !record_http_body(pool.arrived(),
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
                            if ep.extract_wallet_uuids && intake::wallets::add_page(&mut wallets,&val).is_err(){break;}
                            if page_eof {
                                walk_completed_cleanly = true;
                                if full_walk {
                                    walked_whole[ep_idx] = true;
                                }
                                break;
                            }
                            if overlapped_prior {
                                walk_completed_cleanly = true;
                                break;
                            }
                            if !full_walk && !incremental_history {
                                break;
                            }
                            match next_cursor {
                                Some(c) if seen_cursors.insert(c.clone()) => cursor = Some(c),
                                _ => break,
                            }
                        }
                        if walk_completed_cleanly
                            && *stamp_complete
                            && *full_walk_once
                            && !first_page_digests.is_empty()
                        {
                            history_head_items[ep_idx].insert(
                                base_path.clone(),
                                first_page_digests.into_iter().collect(),
                            );
                        }
                        ep_walk_completed = walk_completed_cleanly;
                        if ep.extract_wallet_uuids && full_walk && ep_walk_completed && !wallets.is_empty(){roster=Some((history_walk_id,wallets));}
                    }
                }
                PaginationSpec::Offset {
                    limit,
                    array_field,
                    full_walk_once,
                } => {
                    let full_walk = !*full_walk_once || !walked_whole[ep_idx];
                    // A full walk of an endpoint that states a whole set is recorded request by
                    // request, as a cursor walk is, so the fold knows where it began; every page
                    // is recorded, and the short page that ends it is stamped complete.
                    let whole_set = ep.states_whole_set.is_some() && full_walk;
                    let history_walk_id = format!("{origin}:{stream_id}:{ep_idx}:{}", clock::now().wall_ns);
                    let mut offset: usize = 0;
                    let mut page_num: usize = 0;
                    let mut walk_completed_cleanly = false;
                    loop {
                        if stop.is_stopped() {
                            return;
                        }
                        let with_limit = append_query_param(&ep.path, "limit", &limit.to_string());
                        let target = append_query_param(&with_limit, "offset", &offset.to_string());
                        // As a cursor walk of a whole set: a page lost to something a later
                        // attempt can clear is asked again at the same offset.
                        let asked = ask_page(whole_set_attempts(whole_set), &stop, || {
                            let Ok(hdrs) =
                                sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                            else {
                                return Attempt::GiveUp;
                            };
                            if whole_set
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
                                        payload: serde_json::to_vec(&json!({ "schema": 1, "origin": origin,
                                            "channel": ep.channel, "target": target, "base_path": ep.path,
                                            "cursor": null, "limit": limit, "walk_id": history_walk_id,
                                            "page": page_num + 1 }))
                                        .expect("history request JSON"),
                                    },
                                )
                            {
                                return Attempt::Stopped;
                            }
                            let Ok(resp) = pool.get(
                                &rate_key, priority, &governor, host, 443, &target, &hdrs, &trust,
                                &stop,
                            ) else {
                                return Attempt::Retry;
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
                                return refused(status);
                            }
                            let Ok((_, body)) = gunzip_strict(resp) else {
                                return Attempt::Retry;
                            };
                            Attempt::Page((status, body))
                        });
                        let (status, body) = match asked {
                            Attempt::Page(page) => page,
                            Attempt::Stopped => return,
                            Attempt::Retry | Attempt::GiveUp => break,
                        };
                        let mut page_len = None;
                        if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                            let arr_opt = if array_field.is_empty() {
                                val.as_array()
                            } else {
                                val.get(array_field.as_str()).and_then(Value::as_array)
                            };
                            if let Some(arr) = arr_opt {
                                page_len = Some(arr.len());
                            }
                            page_num += 1;
                            handle_page(&body, &val, page_num);
                        }
                        let kind = if whole_set && page_len.is_some_and(|len| len < *limit) {
                            FRAME_KIND_HISTORY_COMPLETE
                        } else {
                            status
                        };
                        let news = !ep.dedup_unchanged
                            || writer.page_is_news(&origin, &ep.channel, &account, stream_id, &body);
                        if (whole_set || news) && !record_http_body(pool.arrived(),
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
                        // A malformed page cannot withdraw the remainder of a catalogue.
                        let Some(page_len) = page_len else { break };
                        if page_len < *limit {
                            walk_completed_cleanly = true;
                            if full_walk {
                                walked_whole[ep_idx] = true;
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
                        if (!ep.dedup_unchanged
                            || writer.page_is_news(&origin, &ep.channel, &account, stream_id, &body)) && !record_http_body(pool.arrived(),
                            &writer,
                            &stop,
                            stream_id,
                            &origin,
                            &ep.channel,
                            &account,
                            status,
                            body,
                        ) {
                            return;
                        }
                        match next_tok {
                            Some(tok) if seen_tokens.insert(tok.clone()) => token = Some(tok),
                            _ => break,
                        }
                    }
                }
                PaginationSpec::PerAccountWallet {path_template,cursor_param,cursor_path,limit,stamp_complete} => {
                    let Some((parent,wallets))=&roster else{continue};
                    let walk_id=format!("{origin}:{stream_id}:{ep_idx}:{}",clock::now().wall_ns);
                    let mut page=0usize;
                    'wallet: for (i,(uuid,unit)) in wallets.iter().enumerate(){
                        let Ok(base_path)=intake::wallets::target(path_template,uuid) else{break};
                        let mut cursor:Option<String>=None;
                        let mut seen=BTreeSet::new();
                        loop {
                            if stop.is_stopped(){return;}
                            page+=1;
                            let with_limit=append_query_param(&base_path,"limit",&limit.to_string());
                            let target=match &cursor {
                                Some(c)=>append_query_param(&with_limit,cursor_param,&percent_encode_query(c)),
                                None=>with_limit,
                            };
                            let Ok(headers)=sign_headers(&creds,&origin,"GET",host,&target,ep.require_auth) else {break 'wallet};
                            let request=json!({"schema":1,"origin":origin,"channel":ep.channel,"target":target,"base_path":path_template,"cursor":cursor,"cursor_param":cursor_param,"limit":limit,"walk_id":walk_id,"page":page,"wallet":uuid,"roster":parent});
                            if !append_or_stop(&writer,&stop,Record::Frame{stream_id,origin:"capture".to_owned(),channel:"history/request".to_owned(),account:account.clone(),direction:Direction::Out,kind:1,payload:request.to_string().into_bytes()}){return;}
                            let Ok(resp)=pool.get(&rate_key,priority,&governor,host,443,&target,&headers,&trust,&stop) else {break 'wallet};
                            let status=resp.status;
                            if status!=200 {log_http_status_once(&mut err_log_seen,&origin,&ep.channel,status,path_template);break 'wallet;}
                            let Ok((_,body))=gunzip_strict(resp) else{break 'wallet};
                            let continuation=serde_json::from_slice::<Value>(&body).map_err(|_|"invalid wallet response").and_then(|val|intake::wallets::next(&val,cursor_path,cursor.as_deref(),*limit,unit));
                            let kind=if *stamp_complete && i+1==wallets.len() && matches!(continuation,Ok(None)){FRAME_KIND_HISTORY_COMPLETE}else{status};
                            if !record_http_body(pool.arrived(), &writer,&stop,stream_id,&origin,&ep.channel,&account,kind,body){return;}
                            match continuation {
                                Ok(Some(c)) if seen.insert(c.clone())=>cursor=Some(c),
                                Ok(None)=>break,
                                Ok(Some(_))|Err(_)=>break 'wallet,
                            }
                        }
                    }
                }
            }

            if ep_walk_completed {
                if let Some(poll_s) = time_window_poll_s {
                    last_time_window_unix_s[ep_idx] = Some(poll_s);
                }
                for walk in walks {
                    walk.complete(&catalogue);
                }
            }
            symbol_bus.prune_expired_live_declared(clock::now().wall_ns / 1_000_000_000);
            if cycle == 0 && ep_idx + 1 >= bootstrap_prerequisites {
                bootstrap_guard.take();
            }
        }
        if cycle == 0 {
            bootstrap_guard.take();
        }

        // Only a timed pass advances the schedule: an early one ran the lookups alone.
        if timed {
            if let Some(n) = cycle.checked_add(1) {
                cycle = n;
            } else {
                cycle = 1;
            }
        }
        if linked_lane || std::mem::take(&mut live_keys.advanced) {
            continue;
        }
        if keeper_lane {
            // classified(measured_machine): minimum cooldown between WS-triggered keeper refreshes prevents REST bursts
            const KEEPER_WAKE_COOLDOWN: Duration = Duration::from_secs(1);
            // classified(measured_machine): 150 ms coalesce window batches simultaneous multi-order WS fills into one keeper pass
            const KEEPER_WAKE_COALESCE: Duration = Duration::from_millis(150);
            if symbol_bus.wait_keeper(&stop, &mut keeper_gen, interval) {
                if let Some(prev) = last_keeper_wake {
                    if let Some(left) = KEEPER_WAKE_COOLDOWN.checked_sub(prev.elapsed()) {
                        stop.sleep_interruptible(left);
                    }
                }
                stop.sleep_interruptible(KEEPER_WAKE_COALESCE);
                keeper_gen = symbol_bus.keeper_generation();
                last_keeper_wake = Some(Instant::now());
                keeper_woken = true;
            }
        } else if !listens {
            stop.sleep_interruptible(interval);
        } else {
            // Wake for the next timed pass, a nomination, or a lookup due on its own schedule.
            let next_timed = timed_at.and_then(|at| at.checked_add(interval));
            let wait = match [next_timed, live_keys.next_due()].into_iter().flatten().min() {
                Some(due) => match due.checked_duration_since(Instant::now()) {
                    Some(left) => left,
                    None => Duration::ZERO,
                },
                None => interval,
            };
            symbol_bus.wait_for_nominations(&stop, wait);
        }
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
    cells: &mut Option<crate::MarketSocket>,
    stream_id: u64,
    origin: &str,
    channel: &str,
    account: &str,
    payload: Vec<u8>,
) -> Result<(), String> {
    let class = storage_class_of(codec::frame_storage_class(
        sink.codecs(),
        origin,
        channel,
        false,
        1,
        &payload,
        false,
    ));
    let frame = Record::Frame {
        stream_id,
        origin: origin.to_owned(),
        channel: channel.to_owned(),
        account: account.to_owned(),
        direction: Direction::Out,
        kind: 1,
        payload,
    };
    let env = sink.sequence_with_own_cells(clock::now(), frame, class)
        .ok_or("sequence outgoing websocket frame")?;
    if let Some(cells) = cells {
        cells.deliver(&env);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn send_ws_init(
    ws: &mut WsConnection,
    cells: &mut Option<crate::MarketSocket>,
    spec: &WsStreamSpec,
    origin: &str,
    account: &str,
    stream_id: u64,
    shard_info: Option<(usize, usize)>,
    sink: &AsyncTapeSink,
    stop: &StopSignal,
    creds: &Credentials,
    authed: bool,
    governor: &RateGovernor,
    budget: &Messages,
    cmd_id: &mut u64,
) -> Result<(), String> {
    let fixed = spec
        .subscribe
        .fixed_topics
        .iter()
        .map(|topic| template_topic(topic, None))
        .collect::<Result<Vec<_>, _>>()?;
    let (shard, shards) = (shard_info.map(|(idx, _)| idx), shard_info.map(|(_, count)| count));
    for message in &spec.subscribe.connect {
        let message = declared(message)?;
        // A message that holds its topics goes out once for every chunk of them, any other once.
        let none: &[Value] = &[];
        let chunks: Vec<&[Value]> = if holds(&message, "$topics") {
            fixed.chunks(spec.chunk_size.max(1)).collect()
        } else {
            vec![none]
        };
        for topics in chunks {
            let jwt = message_jwt(spec, &message, creds, origin)?;
            let with = Filling { id: *cmd_id, topics, symbols: &[], sid: None, shard, shards, authed, jwt: jwt.as_deref() };
            let Some((sent, recorded)) = declared_message(&message, &with)? else {
                continue;
            };
            if let Some(key) = &budget.key {
                governor
                    .acquire(key, Priority::LiveDiscovery, stop, Some(Instant::now() + CONNECT_TIMEOUT))
                    .map_err(|e| format!("ws init quota: {e:?}"))?;
            }
            *cmd_id += 1;
            ws.send_text_nonblocking_safe(&sent).map_err(|e| format!("ws send init: {e}"))?;
            record_ws_out(sink, cells, stream_id, origin, &spec.channel, account, recorded.into_bytes())?;
        }
    }
    Ok(())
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

/// Whether a payload holds `word` as a whole JSON string.
fn names_quoted(payload: &[u8], word: &str) -> bool {
    let word = word.as_bytes();
    payload
        .windows(word.len() + 2)
        .any(|w| w.first() == Some(&b'"') && w.last() == Some(&b'"') && w.get(1..=word.len()) == Some(word))
}

/// What a frame says of the command in flight: `Ok(true)` that the venue took it, `Ok(false)`
/// nothing, `Err` that the connection must start again.
///
/// A numbered subscription is one per socket, not per chunk: the first command returns its
/// number, and each later one amends that number and returns the entire roster. Never treat a
/// nested message or a refusal as acceptance.
fn subscription_reply(
    subscribe: &WsSubscribe,
    kind: u16,
    payload: &[u8],
    pending: Option<u64>,
    sid: &mut Option<u64>,
    subscribed: &BTreeSet<String>,
) -> Result<bool, ()> {
    let at = |v: &Value, path: &[String]| -> Option<Value> {
        let mut here = v;
        for step in path {
            here = here.get(step)?;
        }
        Some(here.clone())
    };
    let refusal = subscribe.refused.as_ref().filter(|(_, kinds)| kind == 1 && kinds.iter().any(|word| names_quoted(payload, word)));
    if subscribe.numbered.is_none() && refusal.is_none() {
        return Ok(kind == 1 || kind == 2);
    }
    if kind != 1 || (pending.is_none() && refusal.is_none()) {
        return Ok(false);
    }
    let v: Value = serde_json::from_slice(payload).map_err(|_| ())?;
    if let Some((path, kinds)) = refusal {
        let stated = at(&v, path);
        if stated.as_ref().and_then(Value::as_str).is_some_and(|ty| kinds.iter().any(|word| word == ty)) {
            return Err(());
        }
    }
    let Some(numbered) = &subscribe.numbered else {
        return Ok(true);
    };
    if pending.is_none() || pending != at(&v, &numbered.id).and_then(|id| id.as_u64()) {
        return Ok(false);
    }
    let ty = at(&v, &numbered.kind);
    let ty = ty.as_ref().and_then(Value::as_str);
    let opened = ty == Some(numbered.opened.as_str());
    let amended = ty == Some(numbered.amended.as_str());
    match (opened, amended, *sid) {
        (true, _, None) => {
            let (channel_at, channel) = &numbered.opened_channel;
            if at(&v, channel_at).as_ref().and_then(Value::as_str) != Some(channel.as_str()) {
                return Err(());
            }
            *sid = Some(at(&v, &numbered.opened_number).and_then(|n| n.as_u64()).filter(|s| *s != 0).ok_or(())?);
            Ok(true)
        }
        (false, true, Some(id)) => {
            if at(&v, &numbered.amended_number).and_then(|n| n.as_u64()) != Some(id) {
                return Err(());
            }
            let roster = at(&v, &numbered.roster);
            let symbols = roster.as_ref().and_then(Value::as_array).ok_or(())?;
            if symbols.len() != subscribed.len() {
                return Err(());
            }
            let mut seen = BTreeSet::new();
            for value in symbols {
                let symbol = value.as_str().ok_or(())?;
                if !subscribed.contains(symbol) || !seen.insert(symbol) {
                    return Err(());
                }
            }
            Ok(true)
        }
        (true, _, Some(_)) | (false, true, None) => Err(()),
        (false, false, _) => Ok(false),
    }
}

#[derive(Default)]
struct Messages {
    key: Option<String>,
    sent: usize,
    chunk: Vec<String>,
    retry: Option<Instant>,
}
impl Messages {
    fn delay(&self, governor: &RateGovernor) -> Option<Duration> {
        self.key
            .as_ref()
            .and_then(|key| governor.try_acquire(key, Priority::HistoryBackfill))
    }
}
enum SyncStep {
    Current,
    Sent,
    Wait(Duration),
    Reconnect(&'static str),
}

/// Choose the next incremental symbol-removal chunk for a numbered subscription.
/// Returns `None` when removing the chunk would leave zero symbols on the subscription (`sid`),
/// because servers close an empty numbered subscription immediately and reject the subsequent
/// `add_markets` on that `sid` with `Unknown subscription ID` (code 7).
fn removal_chunk(
    subscribed: &BTreeSet<String>,
    live_set: &BTreeSet<String>,
    chunk_size: usize,
) -> Option<Vec<String>> {
    let remove: Vec<String> = subscribed.difference(live_set).take(chunk_size).cloned().collect();
    if remove.len() == subscribed.len() {
        None
    } else {
        Some(remove)
    }
}

/// Send at most ONE chunk of subscription additions or removals so the caller returns immediately
/// to the `poll(2)` reactor to drain server acks and initial snapshots (eliminating Kalshi
/// `code: 25` subscription buffer overflows without multiplying TCP sockets).
///
/// A delayed grant is not an acknowledgement. Preserve partial multi-channel sends.
#[allow(clippy::too_many_arguments)]
fn sync_ws_symbol_diff(
    ws: &mut WsConnection,
    spec: &WsStreamSpec,
    origin: &str,
    account: &str,
    stream_id: u64,
    sink: &AsyncTapeSink,
    cells: &mut Option<crate::MarketSocket>,
    creds: &Credentials,
    authed: bool,
    shard_idx: usize,
    live_set: &BTreeSet<String>,
    subscribed: &mut BTreeSet<String>,
    ob_sid: Option<u64>,
    cmd_id: &mut u64,
    subs_sent: &mut usize,
    governor: &RateGovernor,
    budget: &mut Messages,
) -> Result<SyncStep, String> {
    if !spec.uses_discovered_symbols {
        return Ok(SyncStep::Current);
    }
    let subscribe = &spec.subscribe;
    let chunk_size = spec.chunk_size.max(1);
    // Never exceed the active subscription quota while recycling a slot.
    // An endpoint lacking incremental delete must retire its old connection.
    if !subscribed.is_subset(live_set) {
        let (Some(sid), Some(message)) = (ob_sid, &subscribe.remove) else {
            return Ok(SyncStep::Reconnect("subscription_removal"));
        };
        let Some(remove) = removal_chunk(subscribed, live_set, chunk_size) else {
            return Ok(SyncStep::Reconnect("subscription_empty"));
        };
        if let Some(wait) = budget.delay(governor) {
            return Ok(SyncStep::Wait(wait));
        }
        let message = declared(message)?;
        let jwt = message_jwt(spec, &message, creds, origin)?;
        let with = Filling {
            id: *cmd_id,
            topics: &[],
            symbols: &remove,
            sid: Some(sid),
            shard: Some(shard_idx),
            shards: None,
            authed,
            jwt: jwt.as_deref(),
        };
        let (sent, recorded) = declared_message(&message, &with)?.ok_or("the removal message is absent")?;
        *cmd_id += 1;
        ws.send_text_nonblocking_safe(&sent).map_err(|e| format!("ws send del: {e}"))?;
        record_ws_out(sink, cells, stream_id, origin, &spec.channel, account, recorded.into_bytes())?;
        for s in remove {
            subscribed.remove(&s);
        }
        return Ok(SyncStep::Sent);
    }
    if subscribe.symbols.is_empty() || (subscribe.symbols_need_auth && !authed) {
        return Ok(SyncStep::Current);
    }
    let to_add: Vec<String> = live_set.difference(subscribed).cloned().collect();
    if budget.sent > 0 && to_add.chunks(chunk_size).next() != Some(budget.chunk.as_slice()) {
        return Ok(SyncStep::Reconnect("subscription_changed"));
    }
    let Some(chunk) = to_add.chunks(chunk_size).next() else {
        return Ok(SyncStep::Current);
    };
    let msgs_needed = (to_add.len().div_ceil(chunk_size) * subscribe.symbols.len())
        .checked_sub(budget.sent)
        .ok_or("invalid channel progress")?;
    if let Some(max_subs) = spec.max_subs_per_connection {
        if *subs_sent + msgs_needed > max_subs {
            return Ok(SyncStep::Reconnect("subscription_budget"));
        }
    }
    // Every symbol topic for every symbol of the chunk, for the messages that hold topics.
    let mut topics = Vec::with_capacity(chunk.len() * subscribe.symbol_topics.len());
    for symbol in chunk {
        for topic in &subscribe.symbol_topics {
            topics.push(template_topic(topic, Some(symbol))?);
        }
    }
    // One message at a time, so that a delayed grant resumes at the message it stopped before.
    for message in subscribe.symbols.iter().skip(budget.sent) {
        if let Some(wait) = budget.delay(governor) {
            return Ok(SyncStep::Wait(wait));
        }
        let message = declared(message)?;
        let jwt = message_jwt(spec, &message, creds, origin)?;
        let with = Filling {
            id: *cmd_id,
            topics: &topics,
            symbols: chunk,
            sid: ob_sid,
            shard: Some(shard_idx),
            shards: None,
            authed,
            jwt: jwt.as_deref(),
        };
        if budget.sent == 0 {
            budget.chunk = chunk.to_vec();
        }
        budget.sent += 1;
        let Some((sent, recorded)) = declared_message(&message, &with)? else {
            continue;
        };
        *cmd_id += 1;
        *subs_sent += 1;
        ws.send_text_nonblocking_safe(&sent).map_err(|e| format!("ws send add: {e}"))?;
        record_ws_out(sink, cells, stream_id, origin, &spec.channel, account, recorded.into_bytes())?;
    }
    budget.sent = 0;
    budget.chunk.clear();
    for s in chunk {
        subscribed.insert(s.clone());
    }
    Ok(SyncStep::Sent)
}

struct LiveWsConn {
    messages: Messages,
    ws: WsConnection,
    arrivals: ArrivalClock,
    _guard: Option<HandleGuard>,
    _route: Option<RouteWatch>,
    stream_id: u64,
    subscribed: BTreeSet<String>,
    last_synced_version: u64,
    sync_pending: bool,
    in_flight_sub_since: Option<Instant>,
    subs_sent: usize,
    cmd_id: u64,
    ob_sid: Option<u64>,
    seen_first_in: bool,
    last_activity: Instant,
    last_ping: Instant,
    /// When the application keepalive a template declares was last sent.
    last_keepalive: Instant,
    /// The second at which the next symbol comes inside the stream's expiry window, where it
    /// declares one and a symbol is still outside it.
    window_due_at: Option<u64>,
    /// The books this socket holds, written to their cells in shared memory as each frame is
    /// read; `None` where the socket's channel states no book or the run publishes no cells.
    cells: Option<crate::MarketSocket>,
}

impl LiveWsConn {
    /// After a subscription sync: the books of the symbols this socket no longer subscribes are
    /// no longer held.
    fn unsubscribed(&mut self, before: Option<BTreeSet<String>>) {
        if let (Some(before), Some(cells)) = (before, self.cells.as_mut()) {
            let gone: BTreeSet<String> = before.difference(&self.subscribed).cloned().collect();
            if !gone.is_empty() {
                cells.unsubscribed(&gone);
            }
        }
    }

    /// What a subscription sync compares against, where the socket holds books.
    fn subscribed_before(&self) -> Option<BTreeSet<String>> {
        self.cells.as_ref().map(|_| self.subscribed.clone())
    }
}

/// Send the application keepalive a stream's template declares, once its interval has passed.
fn send_keepalive(conn: &mut LiveWsConn, spec: &WsStreamSpec, now: Instant) -> Result<(), ()> {
    let Some((text, every)) = &spec.subscribe.keepalive else {
        return Ok(());
    };
    if now.duration_since(conn.last_keepalive) < Duration::from_secs(*every) {
        return Ok(());
    }
    conn.ws.send_text_nonblocking_safe(text).map_err(|_| ())?;
    conn.last_keepalive = now;
    Ok(())
}

struct ReactorSlot {
    slot_idx: usize,
    revision: Arc<AtomicU64>,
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
    let mut socket = None;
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
            let handle = ShutdownHandle::of(sock)?;
            socket = Some(handle.clone());
            handle_guard = Some(stop.register(handle));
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
    let route = socket.map(|socket| {
        sink.latency()
            .watch(origin, host, Some(stream_id), wire::tcp::KERNEL_STAMPS, socket)
    });
    let mut cmd_id: u64 = 1;
    let messages = Messages {
        key: governor.ws_message_bucket(
            origin,
            authed && !matches!(spec.auth_mode, WsAuthMode::None),
        ),
        ..Messages::default()
    };
    let mut cells = sink.socket_cells(origin, &spec.channel, account, stream_id);
    send_ws_init(
        &mut ws,
        &mut cells,
        spec,
        origin,
        account,
        stream_id,
        shard_info,
        sink,
        stop,
        creds,
        authed,
        governor,
        &messages,
        &mut cmd_id,
    )?;
    let now = Instant::now();
    Ok(LiveWsConn {
        messages,
        ws,
        arrivals: ArrivalClock::default(),
        _guard: handle_guard,
        _route: route,
        stream_id,
        subscribed: BTreeSet::new(),
        last_synced_version: u64::MAX,
        sync_pending: spec.uses_discovered_symbols,
        in_flight_sub_since: None,
        subs_sent: 0,
        cmd_id,
        ob_sid: None,
        seen_first_in: false,
        last_activity: now,
        last_ping: now,
        last_keepalive: now,
        window_due_at: None,
        cells,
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
    codecs: &codec::Codecs,
    origin: &str,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    symbol_bus: &SymbolBus,
) {
    let Ok(events) = codecs.decode(origin, channel, account, stream_id, payload) else {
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
                    symbol_bus.nominate(payload, code, params);
                }
            }
            view::Event::LifecycleSignal { target, kind, .. } => {
                if let Ok(code) = std::str::from_utf8(target.id().code()) {
                    match kind {
                        view::LifecycleKind::Created
                        | view::LifecycleKind::Activated
                        | view::LifecycleKind::Resumed => {
                            symbol_bus.publish_live_declared(code);
                            symbol_bus.nominate(payload, code, &[]);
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
            // The venue's live determination withholds the value it rests on: its listing
            // lookup states it.
            view::Event::Determination { listing, stated_underlying: None, .. } => {
                if let Ok(code) = std::str::from_utf8(listing.id().code()) {
                    symbol_bus.nominate_stated(code);
                }
            }
            view::Event::Fill { .. } | view::Event::CashPosting { .. } => {
                symbol_bus.wake_keeper();
            }
            view::Event::BalanceAttested {
                origin,
                account,
                asset,
                total_cash,
                available,
                hold,
                net_liquidation,
                ..
            } => {
                symbol_bus.observe_ws_balance(
                    origin,
                    account,
                    asset,
                    (
                        total_cash.clone(),
                        available.clone(),
                        hold.clone(),
                        net_liquidation.clone(),
                    ),
                );
            }
            view::Event::PositionAttested {
                origin,
                account,
                listing,
                qty,
                ..
            } => {
                symbol_bus.observe_ws_position(origin, account, listing, qty);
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
            | view::Event::AccountEvidence { .. }
            | view::Event::PositionEvidence { .. }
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
    conn: &mut LiveWsConn,
    sink: &AsyncTapeSink,
    discovery: &Discovery,
    stop: &StopSignal,
    payload: Vec<u8>,
) -> WsFrameOutcome {
    let pending = conn
        .in_flight_sub_since
        .and_then(|_| conn.cmd_id.checked_sub(1));
    let reply = subscription_reply(
        &spec.subscribe,
        frame_kind,
        &payload,
        pending,
        &mut conn.ob_sid,
        &conn.subscribed,
    );
    let sub_acked = reply == Ok(true);
    let should_reconnect = reply.is_err();
    let seen_first_in = &mut conn.seen_first_in;
    let first_frame = !*seen_first_in;
    *seen_first_in = true;
    // Classify in parallel on socket-reader threads (`~50 ns` zero-alloc fast path) so the single
    // serial `tape-writer` thread never blocks compressing `30k+/s` bursts on JSON parsing, while
    // deferring governing URL / lifecycle symbol scans until strictly AFTER `sink.enqueue`!
    let storage_class = storage_class_of(codec::frame_storage_class(
        sink.codecs(),
        origin,
        &spec.channel,
        true,
        frame_kind,
        &payload,
        !first_frame,
    ));
    let is_rolling = storage_class == StorageClass::Rolling;
    let post_enqueue_scan = if !is_rolling && frame_kind == 1 {
        Some(payload.clone())
    } else {
        None
    };
    // The socket's thread writes its own market cells below, from the receipt.
    let Some(receipt) = sink.sequence_with_own_cells(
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
    ) else {
        stop.trigger("tape_write_error");
        return WsFrameOutcome {
            action: WsFrameAction::Stop,
            sub_acked,
        };
    };
    // The socket's books, read from the frame as sequenced and written to their cells here, on
    // the socket's own thread, with no fold between the wire and the cell.
    if let Some(cells) = conn.cells.as_mut() {
        // Each listing lifecycle the frame stated that differs from what this socket stated
        // before: recorded for the catalog, after the frame that stated it.
        for (source, event) in cells.deliver(&receipt) {
            if sink
                .sequence_with_own_cells(clock::now(), intake::lifecycle::encode_record(stream_id, source, &event), StorageClass::Custody)
                .is_none()
            {
                stop.trigger("tape_write_error");
                return WsFrameOutcome {
                    action: WsFrameAction::Stop,
                    sub_acked,
                };
            }
        }
    }
    if let Some(bytes) = post_enqueue_scan {
        if !discovery.submit(stream_id, stamp, bytes) {
            return WsFrameOutcome {
                action: WsFrameAction::Stop,
                sub_acked,
            };
        }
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
/// flow control, dial pacing, and one timestamped TLS read per ready slot per turn.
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
    let mut dialers = [
        dial::Dialer::new(wake.clone(), &stop),
        dial::Dialer::new(wake.clone(), &stop),
    ];
    let _wake_guard = stop.register_wake(wake);
    symbol_bus.wait_bootstrap(&stop);
    if stop.is_stopped() {
        return;
    }
    let account = creds.account_id(&origin).to_owned();
    let authed = creds.get(&origin).is_some();
    let ws_dial_key = RateGovernor::ws_dial_bucket_key(&origin);
    let dial_priority = ws_dial_priority(&spec);
    let Some(cap) = spec.max_symbols_per_connection.filter(|n| *n > 0) else {
        stop.trigger("missing_pool_capacity");
        return;
    };
    let min_slots = spec.shards.max(1);
    let mut slots: Vec<ReactorSlot> = Vec::new();
    let mut last_pool_ver = u64::MAX;
    let mut msg_buf: Vec<WsMessage> = Vec::with_capacity(256);
    let mut dial_err_logged = false;
    let discovery = Discovery::start(
        &origin,
        &spec.channel,
        &account,
        Arc::clone(&symbol_bus),
        Arc::clone(&governing),
        &sink,
        &stop,
    );

    while !stop.is_stopped() {
        // 1. Scale slot count monotonically as REST/WS discovers more symbols.
        let cur_ver = symbol_bus.version();
        if cur_ver != last_pool_ver || slots.is_empty() {
            last_pool_ver = cur_ver;
            let cur_len = symbol_bus.span();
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
                    revision: symbol_bus.revision(cap, idx),
                    conn: None,
                    next_dial_at: Instant::now(),
                    backoff: Duration::from_secs(2),
                });
            }
        }

        // Each handshake owns a distinct vacant slot through completion.
        // The wake pipe publishes ready connections without a timeout poll.
        for worker in &mut dialers {
            let Some((idx, slot_primary, result)) = worker.completed() else {
                continue;
            };
            let slot = &mut slots[idx];
            match result {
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
        let now = Instant::now();
        let mut any_pending_dial = false;
        for slot in &mut slots {
            if stop.is_stopped() {
                return;
            }
            if slot.conn.is_some() || dialers.iter().any(|d| d.slot() == Some(slot.slot_idx)) {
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
            let Some(dialer) = dialers.iter_mut().find(|d| d.slot().is_none()) else {
                any_pending_dial = true;
                break;
            };
            if let Some(wait_dur) = governor.try_acquire(&ws_dial_key, dial_priority) {
                slot.next_dial_at = Instant::now() + wait_dur;
                any_pending_dial = true;
                break;
            }
            let mut slot_primary = if slot.slot_idx == 0 {
                primary_stream_id.take()
            } else {
                None
            };
            let idx = slot.slot_idx;
            let (origin, account, host, spec) =
                (origin.clone(), account.clone(), host.clone(), spec.clone());
            let (creds, trust, governor) = (
                Arc::clone(&creds),
                Arc::clone(&trust),
                Arc::clone(&governor),
            );
            let (sink, stop, alloc) = (Arc::clone(&sink), stop.clone(), Arc::clone(&stream_alloc));
            dialer.start(
                idx,
                Box::new(move || {
                    let result = dial_nonblocking_ws(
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
                        &alloc,
                        &sink,
                        &stop,
                    );
                    (idx, slot_primary, result)
                }),
            );
        }

        // Only slots whose actual membership changed need to snapshot and diff.
        let sync_now = Instant::now();
        let mut any_in_flight_sub = false;
        let mut next_permit = Duration::MAX;
        for slot in &mut slots {
            let assignment = WsSlotAssignment::RangeSlot {
                slot_idx: slot.slot_idx,
                capacity: cap,
            };
            let mut failure = None;
            if let Some(ref mut c) = slot.conn {
                if let Some(sent_at) = c.in_flight_sub_since {
                    if sync_now.duration_since(sent_at) >= subscription_wait(&spec.subscribe) {
                        if spec.subscribe.numbered.is_some() {
                            failure = Some("subscription_ack_timeout");
                        } else {
                            c.in_flight_sub_since = None;
                        }
                    }
                }
                let window_due = c.window_due_at.is_some_and(|at| wall_secs() >= at);
                if failure.is_none()
                    && (c.sync_pending
                        || window_due
                        || c.last_synced_version != slot.revision.load(Ordering::Acquire))
                {
                    if let Some(wait) = c
                        .messages
                        .retry
                        .and_then(|at| at.checked_duration_since(sync_now))
                    {
                        next_permit = next_permit.min(wait);
                        continue;
                    }
                    c.messages.retry = None;
                    if c.in_flight_sub_since.is_some() {
                        any_in_flight_sub = true;
                    } else {
                        let (discovered, s_ver) = symbol_bus.snapshot(assignment, &slot.revision);
                        let (live_set, window_due_at) = stream_symbols(&spec, &symbol_bus, discovered);
                        c.window_due_at = window_due_at;
                        let before = c.subscribed_before();
                        match sync_ws_symbol_diff(
                            &mut c.ws,
                            &spec,
                            &origin,
                            &account,
                            c.stream_id,
                            &sink,
                            &mut c.cells,
                            &creds,
                            authed,
                            slot.slot_idx,
                            &live_set,
                            &mut c.subscribed,
                            c.ob_sid,
                            &mut c.cmd_id,
                            &mut c.subs_sent,
                            &governor,
                            &mut c.messages,
                        ) {
                            Ok(SyncStep::Wait(wait)) => {
                                c.messages.retry = Some(Instant::now() + wait);
                                c.sync_pending = true;
                                next_permit = next_permit.min(wait);
                            }
                            Ok(SyncStep::Sent) => {
                                c.in_flight_sub_since = Some(Instant::now());
                                c.sync_pending = true;
                                any_in_flight_sub = true;
                            }
                            Ok(SyncStep::Current) => {
                                c.sync_pending = false;
                                c.last_synced_version = s_ver;
                            }
                            Ok(SyncStep::Reconnect(reason)) => failure = Some(reason),
                            Err(_) => failure = Some("symbol_sync_error"),
                        }
                        c.unsubscribed(before);
                    }
                }
            }
            if let Some(reason) = failure {
                if let Some(old) = slot.conn.take() {
                    record_stream_closed(&sink, &stop, old.stream_id, &origin, reason);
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
            // A successful TLS read may leave plaintext inside rustls.
            // Revisit even without POLLIN, but give new arrivals a turn too.
            let pending = |i: usize| {
                slots[i]
                    .conn
                    .as_ref()
                    .is_some_and(|c| c.ws.wants_read_turn())
            };
            let wait_dur = if active_indices.iter().copied().any(pending) {
                Duration::ZERO
            } else if any_pending_dial || any_in_flight_sub {
                Duration::from_millis(50)
            } else {
                Duration::from_millis(500)
            };
            match poll.wait_many(&fds, wait_dur.min(next_permit)) {
                Ok((ready_pos, _)) => {
                    let mut ready = vec![false; active_indices.len()];
                    for p in ready_pos {
                        ready[p] = true;
                    }
                    active_indices
                        .into_iter()
                        .enumerate()
                        .filter_map(|(p, i)| (ready[p] || pending(i)).then_some(i))
                        .collect()
                }
                Err(_) => continue,
            }
        };

        // 5. A hot socket cannot monopolize the reactor until WouldBlock.
        for idx in ready_slots {
            msg_buf.clear();
            let mut drop_conn = false;
            if let Some(ref mut c) = slots[idx].conn {
                match c.ws.read_turn(&mut msg_buf, clock::now) {
                    Ok(batch_stamp) => {
                        let batch_stamp = sink.arrived(
                            &origin, batch_stamp, c.ws.arrived_wall_ns(), &mut c.arrivals,
                        );
                        if c.ws.received_peer_frame() {
                            c.last_activity = Instant::now();
                        }
                        if !msg_buf.is_empty() {
                            c.last_activity = Instant::now();
                            for msg in msg_buf.drain(..) {
                                let (kind, payload) = match msg {
                                    WsMessage::Text(bytes) => (1, bytes),
                                    WsMessage::Binary(bytes) => (2, bytes),
                                    WsMessage::Close(_) => {
                                        drop_conn = true;
                                        continue;
                                    }
                                };
                                let out = process_ws_payload(
                                    &origin,
                                    &spec,
                                    &account,
                                    c.stream_id,
                                    kind,
                                    batch_stamp,
                                    c,
                                    &sink,
                                    &discovery,
                                    &stop,
                                    payload,
                                );
                                if out.sub_acked {
                                    c.in_flight_sub_since = None;
                                }
                                // A refusal ends this connection, but does not erase
                                // later receipts already returned by this drain.
                                match out.action {
                                    WsFrameAction::Continue => {}
                                    WsFrameAction::Reconnect => drop_conn = true,
                                    WsFrameAction::Stop => return,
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

        // 6. Keepalive pings & idle reconnect checks across all connected slots.
        let now_liveness = Instant::now();
        for slot in &mut slots {
            let mut drop_conn = false;
            if let Some(ref mut c) = slot.conn {
                if now_liveness.duration_since(c.last_activity) >= WS_IDLE_RECONNECT
                    || send_keepalive(c, &spec, now_liveness).is_err()
                {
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
    symbol_bus.wait_bootstrap(&stop);
    if stop.is_stopped() {
        return;
    }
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
    let discovery = Discovery::start(
        &origin,
        &spec.channel,
        &account,
        Arc::clone(&symbol_bus),
        Arc::clone(&governing),
        &sink,
        &stop,
    );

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
                    if sent_at.elapsed() >= subscription_wait(&spec.subscribe) {
                        if spec.subscribe.numbered.is_some() {
                            break;
                        }
                        conn.in_flight_sub_since = None;
                    }
                }
                let window_due = conn.window_due_at.is_some_and(|at| wall_secs() >= at);
                if (conn.sync_pending || window_due || conn.last_synced_version != symbol_bus.version())
                    && conn.in_flight_sub_since.is_none()
                    && conn.messages.retry.is_none_or(|at| Instant::now() >= at)
                {
                    conn.messages.retry = None;
                    let (discovered, s_ver) = symbol_bus.global_snapshot(assignment);
                    let (live_set, window_due_at) = stream_symbols(&spec, &symbol_bus, discovered);
                    conn.window_due_at = window_due_at;
                    let before = conn.subscribed_before();
                    match sync_ws_symbol_diff(
                        &mut conn.ws,
                        &spec,
                        &origin,
                        &account,
                        conn.stream_id,
                        &sink,
                        &mut conn.cells,
                        &creds,
                        authed,
                        slot_label,
                        &live_set,
                        &mut conn.subscribed,
                        conn.ob_sid,
                        &mut conn.cmd_id,
                        &mut conn.subs_sent,
                        &governor,
                        &mut conn.messages,
                    ) {
                        Ok(SyncStep::Wait(wait)) => {
                            conn.messages.retry = Some(Instant::now() + wait);
                            conn.sync_pending = true;
                        }
                        Ok(SyncStep::Sent) => {
                            conn.in_flight_sub_since = Some(Instant::now());
                            conn.sync_pending = true;
                        }
                        Ok(SyncStep::Current) => {
                            conn.sync_pending = false;
                            conn.last_synced_version = s_ver;
                        }
                        Ok(SyncStep::Reconnect(_)) | Err(_) => break,
                    }
                    conn.unsubscribed(before);
                }
            }

            let fd = conn.ws.socket_fd();
            let pending = conn.ws.wants_read_turn();
            let poll_wait = if pending {
                Duration::ZERO
            } else if conn.in_flight_sub_since.is_some() {
                Duration::from_millis(50)
            } else {
                Duration::from_secs(1)
            };
            let poll_wait = match conn.messages.retry {
                Some(t) => poll_wait.min(t.duration_since(Instant::now())),
                None => poll_wait,
            };
            let ready = match poll.wait_many(&[fd], poll_wait) {
                Ok((r, _)) => r,
                Err(_) => break,
            };
            if pending || !ready.is_empty() {
                msg_buf.clear();
                match conn.ws.read_turn(&mut msg_buf, clock::now) {
                    Ok(batch_stamp) => {
                        let batch_stamp = sink.arrived(
                            &origin, batch_stamp, conn.ws.arrived_wall_ns(), &mut conn.arrivals,
                        );
                        let mut closed = false;
                        if conn.ws.received_peer_frame() {
                            conn.last_activity = Instant::now();
                        }
                        if !msg_buf.is_empty() {
                            conn.last_activity = Instant::now();
                            for msg in msg_buf.drain(..) {
                                let (kind, payload) = match msg {
                                    WsMessage::Text(bytes) => (1, bytes),
                                    WsMessage::Binary(bytes) => (2, bytes),
                                    WsMessage::Close(_) => {
                                        closed = true;
                                        continue;
                                    }
                                };
                                let out = process_ws_payload(
                                    &origin,
                                    &spec,
                                    &account,
                                    conn.stream_id,
                                    kind,
                                    batch_stamp,
                                    &mut conn,
                                    &sink,
                                    &discovery,
                                    &stop,
                                    payload,
                                );
                                if out.sub_acked {
                                    conn.in_flight_sub_since = None;
                                }
                                // A refusal ends this connection, but does not erase
                                // later receipts already returned by this drain.
                                match out.action {
                                    WsFrameAction::Continue => {}
                                    WsFrameAction::Reconnect => closed = true,
                                    WsFrameAction::Stop => return,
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
                if conn.last_activity.elapsed() >= WS_IDLE_RECONNECT
                    || send_keepalive(&mut conn, &spec, Instant::now()).is_err()
                {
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
    brokerage_write(tws, writer, stop, origin, channel, stream_id, req)
}

/// Caller has acquired exactly one shared origin permit.
fn brokerage_write(
    tws: &mut TwsConnection, writer: &AsyncTapeSink, stop: &StopSignal,
    origin: &str, channel: &str, stream_id: u64, req: &codec::ibkr::Request,
) -> bool {
    let Ok(payload) = req.to_v228_payload() else {
        eprintln!("capture: invalid broker request on {channel}");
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

// classified(wire_fact): rotate IBKR feed client IDs inside [base, base + 500) on pre-ready disconnects so a wedged CLOSE-WAIT slot on IB Gateway never blocks recovery or overlaps the +1000 order channel
const TWS_CLIENT_ID_SPAN: u32 = 500;

fn next_broker_client_id(base: u32, offset: &mut u32, ready: bool) -> u32 {
    if !ready {
        *offset = (*offset + 1) % TWS_CLIENT_ID_SPAN;
    }
    base.wrapping_add(*offset)
}

/// Generic request-scoped brokerage session worker (TWS v228 protobuf) driven strictly by
/// [`BrokerageSessionSpec`] data loaded from `rows/sources/<origin>.json`.
///
/// Zero exchange names or ticker symbols are hardcoded in Rust: every discovery query, option-chain
/// expansion, L2 depth / L1 RTVolume subscription policy, and read-only `whatIfOrder` preview
/// (including atomic multi-leg `BAG` verticals) enters declaratively from `spec.discovery_queries`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_brokerage_session_worker(
    origin: String,
    spec: BrokerageSessionSpec,
    mut primary_stream_id: Option<u64>,
    stream_alloc: Arc<AtomicU64>,
    catalog: Arc<details::Catalog>,
    cfg: TwsConfig,
    writer: Arc<AsyncTapeSink>,
    governor: Arc<RateGovernor>,
    stop: StopSignal,
) {
    let mut backoff = Duration::from_secs(3);
    let mut client_offset: u32 = 0;
    let mdt = match codec::ibkr::MarketDataType::from_i32(i32::from(spec.market_data_type)) {
        Ok(m) => m,
        Err(e) => {eprintln!("capture: {e}"); stop.trigger("invalid market data type");return;}
    };
    let demand=match cfg.demand.clone(){
        None=>None,
        Some(path)=>match lines::Allocation::watch(path,cfg.excluded_publishers.clone(),&spec,stop.clone()){
            Ok(a)=>Some(a),
            Err(e)=>{eprintln!("capture: {e}");stop.trigger("invalid broker demand");return;}
        },
    };
    let refresh_every = Duration::from_secs(spec.refresh_interval_secs.max(10));

    while !stop.is_stopped() {
        let active_client_id = cfg.client_id.wrapping_add(client_offset);
        let mut handle_guard = None;
        let mut socket = None;
        let Ok(mut tws) = TwsConnection::connect_interruptible(
            &cfg.addr,
            &cfg.versions,
            cfg.minimum,
            active_client_id,
            CONNECT_TIMEOUT,
            Some(Duration::from_millis(25)),
            stop.flag(),
            |sock| {
                let handle = ShutdownHandle::of(sock)?;
                socket = Some(handle.clone());
                handle_guard = Some(stop.register(handle));
                Ok(())
            },
        ) else {
            stop.sleep_interruptible(backoff);
            backoff = next_backoff(backoff);
            continue;
        };
        let _route = socket.map(|socket| {
            writer
                .latency()
                .watch(&origin, &cfg.addr, None, tws.kernel_stamps(), socket)
        });
        backoff = Duration::from_secs(3);
        let stream_id = match primary_stream_id.take() {
            Some(id) => id,
            None => stream_alloc.fetch_add(1, Ordering::Relaxed),
        };
        let mut ready = false;
        let mut arrivals = ArrivalClock::default();
        let mut summary_req_id: i32 = 1;
        let mut next_req_id: i32 = 100;
        let mut next_whatif_oid: i32 = 1;
        let mut last_poll = Instant::now();
        let mut lines=lines::Lines::default();
        let mut definitions = details::Session::default();
        catalog.reconnect();
        let mut line_requests = std::collections::VecDeque::new();
        let mut whatif_done_groups: BTreeSet<(String, String)> = BTreeSet::new();
        let mut expanded_underlyings: BTreeSet<i32> = BTreeSet::new();
        let mut req_to_query: BTreeMap<i32, ContractDiscoveryQuery> = BTreeMap::new();
        let mut options = details::Options::default();
        let mut options_turn = false;
        let mut bag_candidates: BTreeMap<String, Vec<codec::ibkr::ContractSpec>> = BTreeMap::new();
        let mut bag_sent: BTreeSet<String> = BTreeSet::new();

        while !stop.is_stopped() {
            let refresh = ready && last_poll.elapsed() >= refresh_every;
            if ready {
                match lines.update(demand.as_ref(), &spec, refresh, &mut next_req_id) {
                    Ok(changes) => line_requests.extend(changes),
                    Err(e) => { eprintln!("capture: broker subscriptions: {e}"); break; }
                }
                // Preserve cancellation-before-replacement order without
                // waiting for market-data permits on the socket reader.
                if !line_requests.is_empty()
                    && governor.try_acquire(&origin, Priority::LiveDiscovery).is_none()
                {
                    let request = line_requests.pop_front().expect("queued line request");
                    if !brokerage_write(&mut tws, &writer, &stop, &origin, &spec.channel, stream_id, &request) {
                        break;
                    }
                }
            }
            if refresh {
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
                summary_req_id = next_req_id;
                let Some(next) = next_req_id.checked_add(1) else {break;};
                next_req_id = next;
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

            if ready {
                // Rotate first access to the shared discovery allowance. A
                // busy calendar cannot hold up line changes or account reads.
                let permit = || governor.try_acquire(&origin, Priority::HistoryBackfill).is_none();
                let mut next = |chain| {
                    if chain {
                        options.next(&mut next_req_id, &mut req_to_query, permit)
                    } else {
                        definitions.next(&catalog, &cfg.excluded_publishers, &mut next_req_id,
                            Instant::now(), refresh_every, permit)
                    }
                };
                let request = match next(options_turn) {
                    Ok(None) => next(!options_turn),
                    result => result,
                };
                if matches!(request, Ok(Some(_))) {
                    options_turn = !options_turn;
                }
                match request {
                    Ok(Some(req)) => {
                        if !brokerage_write(&mut tws, &writer, &stop, &origin, &spec.channel, stream_id, &req) { break; }
                    }
                    Ok(None) => {}
                    Err(e) => { eprintln!("capture: broker details: {e}"); break; }
                }
            }
            match tws.read_frame(stop.flag()) {
                Ok(frame) => {
                    let stamp = writer.arrived(
                        &origin, clock::now(), tws.arrived_wall_ns(), &mut arrivals,
                    );
                    if !append_stamped(
                        &writer,
                        &stop,
                        stamp,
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
                                if cfg.excluded_publishers.contains(&q.exchange) { continue; }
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
                    let decoded = codec::ibkr::decode_v228(&frame);
                    if let Ok(msg) = &decoded { definitions.observe(msg, Instant::now(), refresh_every); }
                    if let Ok(codec::ibkr::TwsMessage::ContractData {
                        req_id, contract, ..
                    }) = decoded
                    {
                        match lines.resolved(req_id,&contract,&mut next_req_id){
                            Ok(None)=>{},
                            Ok(Some(changes)) => { line_requests.extend(changes); continue; }
                            Err(e)=>{eprintln!("capture: {e}");break;}
                        }
                        let Some(con_id) = contract.con_id else { continue };
                        if lines::expired(&contract, tape::clock::now().wall_ns) { continue; }
                        let Some(query) = req_to_query.get(&req_id).cloned() else {
                            // Catalog lookups have a native id rather than a seed query.
                            if definitions.matches(req_id, con_id)
                                && contract.exchange.as_ref().is_some_and(|e| !e.is_empty() && !cfg.excluded_publishers.contains(e))
                            {
                                match lines.discovered(contract, true, false, &spec, &mut next_req_id) {
                                    Ok(changes) => line_requests.extend(changes),
                                    Err(e) => { eprintln!("capture: catalog subscription: {e}"); break; }
                                }
                            }
                            continue;
                        };
                        let exch = match contract.exchange.as_deref() {
                            Some(e) if !e.is_empty() => e.to_owned(),
                            _ => query.exchange.clone(),
                        };
                        if cfg.excluded_publishers.contains(&exch) { continue; }
                        let sym = match contract.symbol.as_deref() {
                            Some(s) if !s.is_empty() => s.to_owned(),
                            _ => query.symbol.clone(),
                        };
                        let sec_type = match contract.sec_type.as_deref() {
                            Some(st) if !st.is_empty() => st.to_owned(),
                            _ => query.sec_type.clone(),
                        };

                        // Ask the broker for the underlier's current option families.
                        if query.expand_options && expanded_underlyings.insert(con_id) {
                            let param_rid = next_req_id;
                            next_req_id += 1;
                            let mut seed = query.clone();
                            seed.symbol = sym.clone();
                            options.seeds.insert(param_rid, (con_id, seed));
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

                        let suffix_ok = match query.canonical_suffix_filter.as_deref() {
                            Some(suf) => contract
                                .local_symbol
                                .as_deref()
                                .is_some_and(|ls| ends_with_bytes(ls, suf)),
                            None => true,
                        };

                        let depth = suffix_ok && query.subscribe_depth;
                        if query.subscribe_top || depth {
                            let mut md_contract = contract.clone();
                            md_contract.exchange = Some(exch.clone());
                            match lines.discovered(md_contract, query.subscribe_top, depth, &spec, &mut next_req_id) {
                                Ok(changes) => line_requests.extend(changes),
                                Err(e) => { eprintln!("capture: broker discovery: {e}"); break; }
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
                                            && first.right == contract.right
                                            && first.trading_class == contract.trading_class
                                            && first.multiplier == contract.multiplier
                                            && first.exchange == contract.exchange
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
                    } else if let Ok(msg) = decoded {
                        lines.observe(&msg, &mut line_requests);
                        options.observe(&msg, &cfg.excluded_publishers);
                        // Auto-subscribe active contracts exposed via live `Position` or
                        // `OpenOrder` messages (beyond static seed queries).
                        if let codec::ibkr::TwsMessage::ContractDataEnd{req_id}= &msg {
                            if lines.unresolved(*req_id){ eprintln!("capture: unresolved broker contract request {req_id}"); }
                        }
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
                            if c.con_id.is_some()
                                && c.exchange.as_ref().is_some_and(|e| !e.is_empty() && !cfg.excluded_publishers.contains(e))
                                && !lines::expired(&c, tape::clock::now().wall_ns)
                            {
                                match lines.discovered(c, true, false, &spec, &mut next_req_id) {
                                    Ok(changes) => line_requests.extend(changes),
                                    Err(e) => { eprintln!("capture: active contract: {e}"); break; }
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
        record_stream_closed(&writer,&stop,stream_id,&origin,"broker_disconnect");
        drop(handle_guard);
        if !stop.is_stopped() {
            if !ready {
                let next_id = next_broker_client_id(cfg.client_id, &mut client_offset, false);
                eprintln!(
                    "capture: broker {origin} disconnected before ready on client_id={active_client_id}; rotating to {next_id}"
                );
            }
            stop.sleep_interruptible(backoff);
            backoff = next_backoff(backoff);
        }
    }
}

/// Convert Unix UTC nanoseconds to `"YYYYMMDD"` using exact integer arithmetic (Howard Hinnant's
/// proleptic Gregorian civil-date algorithm).
pub(crate) fn utc_yyyymmdd_from_wall_ns(wall_ns: u64) -> String {
    let days = i64::try_from(wall_ns / 86_400_000_000_000).expect("u64 nanoseconds fit i64 days");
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

/// NTPv4 clock grounding worker for one declared server of `origin`'s feed manifest.
pub fn run_ntp(
    origin: String,
    server: view::NtpServerSpec,
    poll_interval_secs: u64,
    stream_id: u64,
    writer: Arc<AsyncTapeSink>,
    stop: StopSignal,
) {
    let address = format!("{}:{}", server.host, ntp::PORT);
    while !stop.is_stopped() {
        if let Ok(reading) = ntp::query(&address, Duration::from_secs(3)) {
            if !append_or_stop(
                &writer,
                &stop,
                Record::Frame {
                    stream_id,
                    origin: origin.clone(),
                    channel: server.channel.clone(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 4,
                    payload: reading.to_wire_payload(),
                },
            ) {
                return;
            }
        }
        stop.sleep_interruptible(Duration::from_secs(poll_interval_secs));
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
    let mut pool = KeepAlivePool::new(writer.latency());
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
                                    if writer.codecs().decode(&origin, "flex/statement", "", stream_id, &body2).is_ok() {
                                        let digest = sha256(&body2);
                                        if last_sha256 != Some(digest) {
                                            if !record_http_body(pool.arrived(),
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
        append_query_param, ask_page, ends_with_bytes, flex_error_is_retryable, refused, shard_of_symbol,
        template_topic, whole_set_attempts, Attempt, Filling,
    };

    /// A declared message filled with a command number and topics, as an unauthenticated
    /// connection of a one-shard stream sends it.
    fn template_message(message: &str, id: u64, topics: &[serde_json::Value]) -> Result<String, String> {
        let with = Filling { id, topics, symbols: &[], sid: None, shard: None, shards: None, authed: false, jwt: None };
        super::declared_message(&super::declared(message)?, &with)?
            .map(|(sent, _)| sent)
            .ok_or_else(|| "the message is absent".to_owned())
    }

    /// Deribit's declared template (rows/sources/deribit.json) makes the request Deribit accepted on
    /// its public socket: expanded with the recorded request's number and topics it is that request,
    /// and the book topic it makes for a symbol, with each declared BTC topic, is one Deribit's
    /// recorded reply confirms it subscribed (rows/evidence/fixtures/deribit).
    #[test]
    fn deribits_declared_template_makes_the_request_deribit_accepted() {
        use serde_json::Value;
        let fixture = |name: &str| -> Value {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../rows/evidence/fixtures/deribit")
                .join(format!("{name}.json"));
            let mut frame: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
            frame["payload"].take()
        };
        let declarations =
            codec::terms::decode_venue_terms(include_bytes!("../../../rows/sources/deribit.json")).unwrap();
        let manifest = declarations
            .iter()
            .find_map(|event| {
                let view::Event::VenueTermDeclared(term) = event else {
                    return None;
                };
                let view::VenueTermRule::FeedManifest(manifest) = &term.rule else {
                    return None;
                };
                Some(manifest)
            })
            .unwrap();
        let [stream, _ticker, _indices] = manifest.ws_streams.as_slice() else {
            panic!("Deribit's book, ticker and index streams");
        };
        let view::WsSubscribe { connect, fixed_topics, symbol_topics, .. } = &stream.subscribe;
        let [message] = connect.as_slice() else {
            panic!("Deribit subscribes its fixed topics by one declared message");
        };
        let request = fixture("ws_subscribe_request");
        let topics = request["params"]["channels"].as_array().unwrap().clone();
        let made: Value =
            serde_json::from_str(&template_message(message, request["id"].as_u64().unwrap(), &topics).unwrap()).unwrap();
        assert_eq!(made, request);
        let accepted: Vec<Value> = fixture("ws_subscribe_reply")["result"].as_array().unwrap().clone();
        let [book] = symbol_topics.as_slice() else {
            panic!("one topic per instrument");
        };
        assert!(accepted.contains(&template_topic(book, Some("BTC-PERPETUAL")).unwrap()));
        let btc = ["deribit_price_index.btc_usd", "deribit_volatility_index.btc_usd", "trades.future.BTC.100ms", "trades.option.BTC.100ms"];
        for topic in fixed_topics {
            let topic = template_topic(topic, None).unwrap();
            if btc.iter().any(|name| topic == *name) {
                assert!(accepted.contains(&topic), "{topic} is a topic Deribit accepted");
            }
        }
    }

    #[test]
    fn catalog_indices_are_subscribed_once_across_strikes_and_separately_from_books() {
        use std::collections::BTreeSet;
        use std::sync::Arc;
        let evidence: serde_json::Value = serde_json::from_str(include_str!(
            "../tests/fixtures/option_indices.json"
        )).unwrap();
        let terms = codec::terms::decode_venue_terms(include_bytes!("../../../rows/sources/deribit.json")).unwrap();
        let manifest = terms.iter().find_map(|event| {
            let view::Event::VenueTermDeclared(term) = event else { return None };
            let view::VenueTermRule::FeedManifest(manifest) = &term.rule else { return None };
            Some(manifest)
        }).unwrap();
        let bus = Arc::new(super::SymbolBus::for_manifest(manifest));
        let (index, stream) = manifest.ws_streams.iter().enumerate()
            .find(|(_, stream)| stream.symbol_source.is_some()).unwrap();
        let indices = bus.for_stream(index);
        let mut expected = BTreeSet::new();
        for (channel, page) in evidence["pages"].as_object().unwrap() {
            let ep = manifest.rest_endpoints.iter().find(|ep| &ep.channel == channel).unwrap();
            for mut walk in bus.walks(manifest, ep) {
                walk.page(channel, page);
                walk.complete(channel);
            }
            for option in page["result"].as_array().unwrap().iter().filter(|v| v["kind"] == "option") {
                expected.insert(option["price_index"].as_str().unwrap().to_owned());
            }
        }
        let all = super::WsSlotAssignment::HashShard { shard_idx: 0, shard_count: 1 };
        assert_eq!(indices.snapshot_for(all), expected);
        assert!(expected.contains("sol_usdc") && expected.contains("btc_usd"));
        assert!(bus.snapshot_for(all).is_disjoint(&expected));
        let [topic] = stream.subscribe.symbol_topics.as_slice() else { panic!("one topic per index") };
        for name in &expected {
            assert_eq!(super::template_topic(topic, Some(name)).unwrap(), format!("markprice.options.{name}"));
        }
        let ep = manifest.rest_endpoints.iter().find(|ep| ep.channel == "rest/instruments_usdc").unwrap();
        drop(bus.walks(manifest, ep));
        assert_eq!(indices.snapshot_for(all), expected);
        for walk in bus.walks(manifest, ep) {
            walk.complete(&ep.channel);
        }
        assert_eq!(indices.snapshot_for(all), BTreeSet::from(["btc_usd".to_owned(), "eth_usd".to_owned()]));
    }

    /// A declared subscribe template's parts.
    struct DeclaredTemplate {
        message: String,
        fixed_topics: Vec<String>,
        symbol_topics: Vec<String>,
        keepalive: Option<(String, u64)>,
    }

    /// The one socket a source's declaration states, with its subscribe template's parts.
    fn declared_template(source: &[u8]) -> DeclaredTemplate {
        let declarations = codec::terms::decode_venue_terms(source).unwrap();
        let manifest = declarations
            .iter()
            .find_map(|event| {
                let view::Event::VenueTermDeclared(term) = event else {
                    return None;
                };
                let view::VenueTermRule::FeedManifest(manifest) = &term.rule else {
                    return None;
                };
                Some(manifest)
            })
            .unwrap();
        let [stream] = manifest.ws_streams.as_slice() else {
            panic!("one socket");
        };
        let view::WsSubscribe { symbols, fixed_topics, symbol_topics, keepalive, .. } = &stream.subscribe;
        let [message] = symbols.as_slice() else {
            panic!("the socket subscribes its symbols by one declared message");
        };
        DeclaredTemplate {
            message: message.clone(),
            fixed_topics: fixed_topics.clone(),
            symbol_topics: symbol_topics.clone(),
            keepalive: keepalive.clone(),
        }
    }

    fn recorded_payload(venue: &str, name: &str) -> serde_json::Value {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures")
            .join(venue)
            .join(format!("{name}.json"));
        let mut frame: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        frame["payload"].take()
    }

    /// OKX's declared template makes the subscribe message OKX accepted when recorded: the same
    /// envelope around the recorded topics, each declared topic of the recorded swap among them,
    /// and its documented "ping" as the keepalive.
    #[test]
    fn okx_template_reproduces_its_recorded_subscribe_request() {
        let DeclaredTemplate { message, fixed_topics, symbol_topics, keepalive } =
            declared_template(include_bytes!("../../../rows/sources/okx.json"));
        let request = recorded_payload("okx", "ws_subscribe_request");
        let topics = request["args"].as_array().unwrap().clone();
        let made: serde_json::Value = serde_json::from_str(&template_message(&message, 0, &topics).unwrap()).unwrap();
        assert_eq!(made, request);
        assert!(!symbol_topics.is_empty());
        for topic in &symbol_topics {
            let topic = template_topic(topic, Some("BTC-USDT-SWAP")).unwrap();
            assert!(topics.contains(&topic), "{topic} is a topic OKX accepted");
        }
        let fixed: Vec<serde_json::Value> = fixed_topics.iter().map(|topic| template_topic(topic, None).unwrap()).collect();
        assert!(fixed.iter().any(|topic| topics.contains(topic)), "a fixed topic is one OKX accepted");
        assert!(keepalive.is_some_and(|(text, every)| text == "ping" && every < 30));
    }

    /// Polymarket's declared template makes the recorded subscribe message exactly: its type and
    /// the asset ids, each a bare token id, with its documented "PING" every ten seconds.
    #[test]
    fn polymarket_template_reproduces_its_recorded_subscribe_request() {
        let DeclaredTemplate { message, fixed_topics, symbol_topics, keepalive } =
            declared_template(include_bytes!("../../../rows/sources/polymarket-intl.json"));
        let request = recorded_payload("polymarket-intl", "ws_subscribe_request");
        let tokens: Vec<String> =
            request["assets_ids"].as_array().unwrap().iter().map(|id| id.as_str().unwrap().to_owned()).collect();
        let [topic] = symbol_topics.as_slice() else {
            panic!("one topic per token");
        };
        let topics: Vec<serde_json::Value> = tokens.iter().map(|id| template_topic(topic, Some(id)).unwrap()).collect();
        let made: serde_json::Value = serde_json::from_str(&template_message(&message, 0, &topics).unwrap()).unwrap();
        assert_eq!(made, request);
        assert!(fixed_topics.is_empty());
        assert!(keepalive.is_some_and(|(text, every)| text == "PING" && every == 10));
    }

    /// A declared subscribe template fills its whole-string placeholders and nothing else, for the
    /// topic shapes the venues take: Deribit's channel names joined with dots, OKX's objects of a
    /// channel and an instrument, Polymarket's bare asset ids. A fixed topic names no symbol.
    #[test]
    fn a_subscribe_template_fills_its_placeholders_whole() {
        use serde_json::{json, Value};
        let deribit = template_topic(r#"{"$join":".","parts":["book","$symbol","100ms"]}"#, Some("BTC-PERPETUAL")).unwrap();
        assert_eq!(deribit, json!("book.BTC-PERPETUAL.100ms"));
        let okx = template_topic(r#"{"channel":"books","instId":"$symbol"}"#, Some("BTC-USDT-SWAP")).unwrap();
        assert_eq!(okx, json!({"channel":"books","instId":"BTC-USDT-SWAP"}));
        let polymarket = template_topic(r#""$symbol""#, Some("71342451366688283247716639261306854450946257631229180124192467578996080703008")).unwrap();
        assert_eq!(polymarket, json!("71342451366688283247716639261306854450946257631229180124192467578996080703008"));
        assert_eq!(template_topic(r#""deribit_price_index.btc_usd""#, None).unwrap(), json!("deribit_price_index.btc_usd"));
        assert!(template_topic(r#""$symbol""#, None).is_err());
        let message = template_message(
            r#"{"jsonrpc":"2.0","id":"$id","method":"public/subscribe","params":{"channels":"$topics"}}"#,
            7,
            &[deribit],
        )
        .unwrap();
        let sent: Value = serde_json::from_str(&message).unwrap();
        assert_eq!(
            sent,
            json!({"jsonrpc":"2.0","id":7,"method":"public/subscribe","params":{"channels":["book.BTC-PERPETUAL.100ms"]}})
        );
        // A string that merely holds a placeholder is the venue's text and is left as it is.
        let kept = template_message(r#"{"note":"$topics are filled","args":"$topics"}"#, 1, &[okx]).unwrap();
        let kept: Value = serde_json::from_str(&kept).unwrap();
        assert_eq!(kept["note"], json!("$topics are filled"));
    }

    /// Every message tape 0536Z's recorder sent on a Kalshi, Kalshi margin, Polymarket US or
    /// Coinbase socket (rows/evidence/fixtures/capture/ws_sent_0536Z.json) is, byte for byte, a
    /// message its stream declares today, filled with that message's own command number, symbols,
    /// subscription number and shard. That recorder wrote them from the envelope grammars the
    /// declared messages replace.
    #[test]
    fn the_declared_subscriptions_make_the_messages_the_recorder_sent() {
        use serde_json::Value;
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures/capture/ws_sent_0536Z.json");
        let fixture: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let streams = |origin: &str, channel: &str| -> Vec<view::WsStreamSpec> {
            let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../rows/sources/{origin}.json"));
            codec::terms::decode_venue_terms(&std::fs::read(source).unwrap())
                .unwrap()
                .iter()
                .filter_map(|event| {
                    let view::Event::VenueTermDeclared(term) = event else {
                        return None;
                    };
                    let view::VenueTermRule::FeedManifest(manifest) = &term.rule else {
                        return None;
                    };
                    Some(manifest.ws_streams.clone())
                })
                .flatten()
                .filter(|stream| stream.channel == channel)
                .collect()
        };
        // The lists of strings a recorded message holds, each a candidate for its symbols.
        fn lists(value: &Value, into: &mut Vec<Vec<String>>) {
            match value {
                Value::Array(items) => {
                    if let Some(names) = items.iter().map(|item| item.as_str().map(str::to_owned)).collect::<Option<Vec<_>>>() {
                        into.push(names);
                    }
                    for item in items {
                        lists(item, into);
                    }
                }
                Value::Object(members) => {
                    for member in members.values() {
                        lists(member, into);
                    }
                }
                Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
            }
        }
        let recorded = fixture["sent"].as_array().unwrap();
        assert_eq!(recorded.len(), 27);
        for frame in recorded {
            let (origin, channel, sent) = (frame["origin"].as_str().unwrap(), frame["channel"].as_str().unwrap(), frame["sent"].as_str().unwrap());
            let stated: Value = serde_json::from_str(sent).unwrap();
            // The command number and shard the message itself states: Kalshi's `id`, or the
            // `requestId` Polymarket US writes as "init-<id>" or "s<shard>-<id>".
            let request = stated["subscribe"]["requestId"]
                .as_str()
                .map(|text| text.rsplit_once('-').unwrap().1.parse::<u64>().unwrap());
            let id = match (stated["id"].as_u64(), request) {
                (Some(id), _) | (None, Some(id)) => id,
                (None, None) => 0,
            };
            let shards = stated["params"]["shard_factor"].as_u64().map(|n| usize::try_from(n).unwrap());
            let mut candidates = vec![Vec::new()];
            lists(&stated, &mut candidates);
            let declared_streams = streams(origin, channel);
            assert!(!declared_streams.is_empty(), "{origin} {channel} is declared");
            let made = declared_streams.iter().any(|stream| {
                let subscribe = &stream.subscribe;
                subscribe.connect.iter().chain(&subscribe.symbols).chain(&subscribe.remove).any(|message| {
                    // Whichever shard the recording connection was: a message names it in its text.
                    (0..64).any(|shard| {
                        candidates.iter().any(|symbols| {
                            let with = Filling {
                                id,
                                topics: &[],
                                symbols,
                                sid: stated["params"]["sid"].as_u64(),
                                shard: Some(shard),
                                shards,
                                authed: true,
                                jwt: None,
                            };
                            let made = super::declared(message).and_then(|message| super::declared_message(&message, &with));
                            matches!(made, Ok(Some((_, recorded))) if recorded == sent)
                        })
                    })
                })
            });
            assert!(made, "{origin} {channel}: no declared message makes {sent}");
        }
    }

    /// Deribit's instrument list states when each instrument expires, and a stream that declares
    /// a window subscribes only those expiring inside it: of the recorded BTC futures, a window
    /// that ends before the nearest expiry holds none, one that ends at it holds that future, and
    /// the perpetual (which the list gives the year 3000) is in none a desk would declare. A
    /// symbol whose expiry nothing states is never in a window.
    #[test]
    fn a_stream_with_an_expiry_window_subscribes_only_what_expires_inside_it() {
        let listed = recorded_payload("deribit", "rest_instruments_btc_future");
        let declarations = codec::terms::decode_venue_terms(include_bytes!("../../../rows/sources/deribit.json")).unwrap();
        let manifest = declarations
            .iter()
            .find_map(|event| {
                let view::Event::VenueTermDeclared(term) = event else {
                    return None;
                };
                let view::VenueTermRule::FeedManifest(manifest) = &term.rule else {
                    return None;
                };
                Some(manifest)
            })
            .unwrap();
        let extract = manifest.rest_endpoints.iter().find_map(|endpoint| endpoint.extract_symbols.as_ref()).unwrap();
        let ends = super::extract_ends_from_page(extract, &listed);
        let stated = listed["result"].as_array().unwrap();
        assert_eq!(ends.len(), stated.len());
        for (symbol, end) in &ends {
            let instrument = stated.iter().find(|i| i["instrument_name"] == symbol.as_str()).unwrap();
            assert_eq!(*end, instrument["expiration_timestamp"].as_u64().unwrap() / 1000);
        }
        let nearest = ends.iter().map(|(_, end)| *end).min().unwrap();
        let bus = super::SymbolBus::new();
        bus.note_ends(&ends);
        let mut all: std::collections::BTreeSet<String> = ends.iter().map(|(symbol, _)| symbol.clone()).collect();
        all.insert("an instrument no list states".to_owned());
        // Before the nearest expiry nothing is inside, and the nearest is the next to come in.
        assert_eq!(bus.ending_by(all.clone(), nearest - 1), (std::collections::BTreeSet::new(), Some(nearest)));
        let (first, next) = bus.ending_by(all.clone(), nearest);
        assert!(!first.is_empty() && first.iter().all(|symbol| ends.contains(&(symbol.clone(), nearest))));
        assert!(next.is_some_and(|later| later > nearest));
        let (within_a_year, _) = bus.ending_by(all, nearest + 365 * 86_400);
        assert!(!within_a_year.contains("BTC-PERPETUAL"));
        assert!(!within_a_year.contains("an instrument no list states"));
        // The ticker stream declares its window, and the book stream none.
        let windows: Vec<Option<u64>> = manifest.ws_streams.iter().map(|stream| stream.symbols_expiring_within_secs).collect();
        assert_eq!(windows, [None, Some(7 * 86_400), None]);
    }

    /// A declared message's places: a member for an authenticated connection alone or for a
    /// stream of several shards alone is absent elsewhere, a signed token is sent and never
    /// recorded, and a message absent whole is not sent.
    #[test]
    fn a_declared_message_states_what_is_absent_and_what_is_never_recorded() {
        use serde_json::{json, Value};
        let message = super::declared(
            r#"{"id":"$id","params":{"channels":["ticker",{"$authed":"fill"}],"shard_factor":{"$sharded":"$shards"},"shard_key":{"$sharded":"$shard"}},"jwt":"$jwt"}"#,
        )
        .unwrap();
        let with = |authed, (shard, shards): (usize, usize), jwt| Filling {
            id: 3,
            topics: &[],
            symbols: &[],
            sid: None,
            shard: Some(shard),
            shards: Some(shards),
            authed,
            jwt,
        };
        let (sent, recorded) = super::declared_message(&message, &with(false, (0, 1), None)).unwrap().unwrap();
        assert_eq!(sent, recorded);
        assert_eq!(serde_json::from_str::<Value>(&sent).unwrap(), json!({"id":3,"params":{"channels":["ticker"]}}));
        let (sent, recorded) = super::declared_message(&message, &with(true, (2, 4), Some("token"))).unwrap().unwrap();
        assert_eq!(
            serde_json::from_str::<Value>(&sent).unwrap(),
            json!({"id":3,"params":{"channels":["ticker","fill"],"shard_factor":4,"shard_key":2},"jwt":"token"})
        );
        assert_eq!(
            serde_json::from_str::<Value>(&recorded).unwrap(),
            json!({"id":3,"params":{"channels":["ticker","fill"],"shard_factor":4,"shard_key":2}})
        );
        let private = super::declared(r#"{"$authed":{"type":"subscribe","channel":"user"}}"#).unwrap();
        assert!(super::declared_message(&private, &with(false, (0, 1), None)).unwrap().is_none());
        assert!(super::declared_message(&private, &with(true, (0, 1), None)).unwrap().is_some());
        // A removal names the subscription's number, and there is none before the venue gives one.
        let removal = super::declared(r#"{"sid":"$sid","market_tickers":"$symbols"}"#).unwrap();
        assert!(super::declared_message(&removal, &with(true, (0, 1), None)).is_err());
    }

    /// A live determination that states no underlying asks the venue's market lookup for it, in
    /// batches and on a bounded schedule. A reply that states it, or shows the market final
    /// without it, discharges the request; one that never does ends after the last request,
    /// counted, never a hang. A wake ahead of the poll runs the lookups alone.
    #[test]
    fn a_determination_without_its_underlying_asks_the_lookup_on_a_bounded_schedule() {
        use std::time::{Duration, Instant};
        let declarations =
            codec::terms::decode_venue_terms(include_bytes!("../../../rows/sources/kalshi.json"))
                .unwrap();
        let manifest = declarations
            .iter()
            .find_map(|event| {
                if let view::Event::VenueTermDeclared(term) = event {
                    if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                        return Some(manifest);
                    }
                }
                None
            })
            .unwrap();
        let bus = super::SymbolBus::for_manifest(manifest);
        let codecs = codec::declared().expect("checked-in declarations");
        let (idx, market) = manifest
            .rest_endpoints
            .iter()
            .enumerate()
            .find(|(_, ep)| ep.channel == "rest/markets")
            .unwrap();
        let ws: serde_json::Value = serde_json::from_str(include_str!(
            "../../../rows/evidence/fixtures/kalshi/lifecycle_determined_binary.json"
        ))
        .unwrap();
        let ticker = ws["payload"]["msg"]["market_ticker"].as_str().unwrap().to_owned();
        let frame = |ticker: &str| {
            let mut frame = ws["payload"].clone();
            frame["msg"]["market_ticker"] = ticker.into();
            serde_json::to_vec(&frame).unwrap()
        };
        let publish = |channel: &str, payload: &[u8]| {
            super::publish_ws_lifecycle_symbols(&codecs, "kalshi", channel, "", 1, payload, &bus)
        };
        // The venue's own reply for the same market, read after its determination: it states
        // the value. Without it, the same market still determined, or already final.
        let rest: serde_json::Value = serde_json::from_str(include_str!(
            "../../../rows/evidence/fixtures/kalshi/rest_markets_determined_binary.json"
        ))
        .unwrap();
        let reply = |payload: &serde_json::Value| {
            codec::declared_frame("kalshi", "rest/markets", "", 1, &serde_json::to_vec(payload).unwrap())
                .unwrap()
        };
        let determination = |events: &[view::Event]| {
            events.iter().find_map(|e| {
                if let view::Event::Determination { stated_underlying, preliminary, .. } = e {
                    return Some((stated_underlying.is_some(), *preliminary));
                }
                None
            })
        };
        let stated = reply(&rest["payload"]);
        let mut withheld = rest["payload"].clone();
        withheld["markets"][0].as_object_mut().unwrap().remove("expiration_value");
        let final_unstated = reply(&withheld);
        withheld["markets"][0]["status"] = "determined".into();
        let pending_unstated = reply(&withheld);
        let live = codec::declared_frame("kalshi", "ws/v2", "", 1, &frame(&ticker)).unwrap();
        assert_eq!(determination(&live).map(|d| d.0), Some(false));
        assert_eq!(determination(&stated), Some((true, false)));
        assert_eq!(determination(&final_unstated), Some((false, false)));
        assert_eq!(determination(&pending_unstated), Some((false, true)));
        let at = |t0: Instant, s: u64| t0.checked_add(Duration::from_secs(s)).unwrap();
        let one = vec![format!("{}?tickers={ticker}", market.path)];

        // Positive: asked once the venue's lag has passed, though a determined listing is no
        // longer live; a reply still without the value is asked again on schedule, and the reply
        // that states it ends the request.
        let t0 = Instant::now();
        publish("ws/v2", &frame(&ticker));
        let mut pending = super::LifecycleKeys::default();
        let mut pages = super::PageKeys::default();
        pending.prepare(&bus, idx, market, &mut pages, t0);
        assert!(pages.paths(idx, market).is_empty());
        assert_eq!(pending.next_due(), Some(at(t0, 3)));
        pending.prepare(&bus, idx, market, &mut pages, at(t0, 3));
        assert_eq!(pages.paths(idx, market), one);
        pending.delivered(&bus, &market.channel, &pending_unstated);
        assert_eq!(pending.next_due(), Some(at(t0, 10)));
        pending.prepare(&bus, idx, market, &mut pages, at(t0, 5));
        assert!(pages.paths(idx, market).is_empty());
        pending.prepare(&bus, idx, market, &mut pages, at(t0, 10));
        assert_eq!(pages.paths(idx, market), one);
        pending.delivered(&bus, &market.channel, &stated);
        assert!(pending.targets.is_empty() && pending.next_due().is_none());
        pending.prepare(&bus, idx, market, &mut pages, at(t0, 60));
        assert!(pages.paths(idx, market).is_empty());
        assert_eq!(pending.report(), None);

        // Adversarial: a determination that states its underlying asks nothing, and a
        // declaration of the asked listing does not answer a request for its value.
        publish("rest/markets", &serde_json::to_vec(&rest["payload"]).unwrap());
        pending.prepare(&bus, idx, market, &mut pages, at(t0, 100));
        assert!(pending.targets.is_empty() && pages.paths(idx, market).is_empty());
        publish("ws/v2", &frame(&ticker));
        pending.prepare(&bus, idx, market, &mut pages, at(t0, 100));
        pending.prepare(&bus, idx, market, &mut pages, at(t0, 103));
        assert_eq!(pages.paths(idx, market), one);
        let declared = reply(&serde_json::json!({"markets": [{"ticker": ticker, "event_ticker": "DECLARED"}]}));
        pending.delivered(&bus, &market.channel, &declared);
        assert!(pending.targets.contains_key(&ticker));
        // A reply showing the market final without a value answers at once, counted apart.
        pending.delivered(&bus, &market.channel, &final_unstated);
        assert!(pending.targets.is_empty() && pending.next_due().is_none());
        assert_eq!(pending.report(), Some((0, 1)));

        // Bounded: replies that never state the value, the market never final, end the request
        // after its last one, counted, with the lane never woken for it again.
        let t1 = at(t0, 200);
        publish("ws/v2", &frame(&ticker));
        let mut requests = 0;
        for s in [0, 1, 3, 5, 10, 20, 30, 31, 60, 600] {
            pending.prepare(&bus, idx, market, &mut pages, at(t1, s));
            let paths = pages.paths(idx, market);
            requests += paths.len();
            if !paths.is_empty() {
                pending.delivered(&bus, &market.channel, &pending_unstated);
            }
        }
        assert_eq!(requests, super::STATED_AFTER_SECS.len());
        assert_eq!(pending.report(), Some((1, 1)));
        assert!(pending.targets.is_empty() && pending.next_due().is_none());

        // Batched: a boundary's determinations, gathered over the first delay, are asked for in
        // requests of the lookup's batch.
        let t2 = at(t0, 1000);
        let burst: Vec<String> = (0..120).map(|n| format!("{ticker}-{n}")).collect();
        for t in &burst {
            publish("ws/v2", &frame(t));
        }
        pending.prepare(&bus, idx, market, &mut pages, t2);
        assert!(pages.paths(idx, market).is_empty());
        pending.prepare(&bus, idx, market, &mut pages, at(t2, 3));
        let paths = pages.paths(idx, market);
        let batch = market.key_query.as_ref().unwrap().batch_size.get();
        let sizes: Vec<usize> = paths.iter()
            .map(|path| {
                let (_, tickers) = path.rsplit_once("tickers=").expect("a batch");
                let tickers = tickers.replace("%2C", ",");
                burst.iter().filter(|t| tickers.split(',').any(|p| p == t.as_str())).count()
            })
            .collect();
        assert_eq!(sizes, vec![batch, batch, burst.len() - 2 * batch]);

        // Isolated: a pass woken ahead of the poll runs the lifecycle lookups alone; a timed pass
        // runs each endpoint on its cycle schedule.
        let lookup = |ep: &view::RestEndpointSpec| ep.key_query.as_ref().is_some_and(|q| q.lifecycle.is_some());
        let early: Vec<_> = manifest.rest_endpoints.iter()
            .filter(|ep| super::runs_this_pass(ep, false, false, false, 7)).collect();
        assert!(!early.is_empty() && early.iter().all(|ep| lookup(ep)));
        assert!(early.iter().any(|ep| ep.channel == "rest/markets"));
        for ep in &manifest.rest_endpoints {
            let expected = ep.every_n_cycles > 0
                && 7 % u64::from(ep.every_n_cycles) == u64::from(ep.phase_offset) % u64::from(ep.every_n_cycles);
            assert_eq!(super::runs_this_pass(ep, false, true, false, 7), expected);
        }
        assert!(manifest.rest_endpoints.iter().any(|ep| !lookup(ep) && super::runs_this_pass(ep, false, true, false, 7)));
    }

    #[test]
    fn lifecycle_parent_lookup_retries_missing_children_and_survives_inflight_corrections() {
        let declarations =
            codec::terms::decode_venue_terms(include_bytes!("../../../rows/sources/kalshi.json"))
                .unwrap();
        let manifest = declarations
            .iter()
            .find_map(|event| {
                if let view::Event::VenueTermDeclared(term) = event {
                    if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                        return Some(manifest);
                    }
                }
                None
            })
            .unwrap();
        let bus = super::SymbolBus::for_manifest(manifest);
        let lookup = |channel: &str| {
            manifest
                .rest_endpoints
                .iter()
                .enumerate()
                .find(|(_, ep)| ep.channel == channel)
                .unwrap()
        };
        let (market_idx, market) = lookup("rest/markets");
        for (raw, parent_channel) in [
            (
                include_str!("../../../rows/evidence/fixtures/kalshi/lifecycle_activated.json"),
                "rest/events",
            ),
            (
                include_str!(
                    "../../../rows/evidence/fixtures/kalshi/mve_lifecycle_close_date_updated.json"
                ),
                "rest/lifecycle_multivariate_events",
            ),
        ] {
            let frame: serde_json::Value = serde_json::from_str(raw).unwrap();
            let child = &frame["payload"]["msg"]["market_ticker"];
            let wire = serde_json::to_vec(&frame["payload"]).unwrap();
            super::publish_ws_lifecycle_symbols(&codec::declared().expect("checked-in declarations"), "kalshi", "ws/v2", "", 1, &wire, &bus);
            let mut pending = super::LifecycleKeys::default();
            let mut pages = super::PageKeys::default();
            pending.prepare(&bus, market_idx, market, &mut pages, std::time::Instant::now());
            let paths = pages.paths(market_idx, market);
            assert_eq!(
                paths,
                vec![format!(
                    "{}?tickers={}",
                    market.path,
                    child.as_str().unwrap()
                )]
            );

            // An incomplete market reply must not satisfy the parent request.
            let receipt = |market: serde_json::Value| {
                let body = serde_json::to_vec(&serde_json::json!({"markets":[market]})).unwrap();
                codec::declared_frame("kalshi", "rest/markets", "", 1, &body).unwrap()
            };
            let partial = receipt(serde_json::json!({"ticker":child}));
            pending.delivered(&bus, &market.channel, &partial);
            pending.prepare(&bus, market_idx, market, &mut pages, std::time::Instant::now());
            assert_eq!(pages.paths(market_idx, market), paths);
            let reply = receipt(serde_json::json!({"ticker":child,"event_ticker":"DECLARED"}));
            pending.delivered(&bus, &market.channel, &reply);
            assert!(pending.advanced);
            let (idx, parent) = lookup(parent_channel);
            pending.prepare(&bus, idx, parent, &mut pages, std::time::Instant::now());
            assert_eq!(
                pages.paths(idx, parent),
                vec![format!("{}&tickers=DECLARED", parent.path)]
            );
            pending.delivered(&bus, &market.channel, &reply);
            assert!(!pending.targets.is_empty());
            let nested = serde_json::json!({"events":[{"event_ticker":"DECLARED",
                "markets":[{"ticker":child}]}]});
            let response = codec::declared_frame(
                "kalshi",
                parent_channel,
                "",
                1,
                &serde_json::to_vec(&nested).unwrap(),
            )
            .unwrap();
            pending.delivered(&bus, parent_channel, &response);
            assert!(pending.targets.is_empty());
        }
        let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../rows/evidence/fixtures/kalshi/lifecycle_created.json"
        ))
        .unwrap();
        let wire = serde_json::to_vec(&fixture["payload"]).unwrap();
        let publish = || super::publish_ws_lifecycle_symbols(&codec::declared().expect("checked-in declarations"), "kalshi", "ws/v2", "", 1, &wire, &bus);
        let (idx, endpoint) = lookup("rest/events");
        let mut pending = super::LifecycleKeys::default();
        let mut pages = super::PageKeys::default();
        publish();
        pending.prepare(&bus, idx, endpoint, &mut pages, std::time::Instant::now());
        let paths = pages.paths(idx, endpoint);
        assert_eq!(paths,vec!["/trade-api/v2/events?with_nested_markets=true&tickers=KXNBATEAMTOTAL-26DEC07GSWNOP"]);
        let events = codec::declared_frame("kalshi", "ws/v2", "", 1, &wire).unwrap();
        let mut other = fixture["payload"].clone();
        other["msg"]["additional_metadata"]["event_ticker"] = "different".into();
        let wrong = codec::declared_frame(
            "kalshi",
            "ws/v2",
            "",
            1,
            &serde_json::to_vec(&other).unwrap(),
        )
        .unwrap();
        pending.delivered(&bus, &endpoint.channel, &wrong);
        pending.prepare(&bus, idx, endpoint, &mut pages, std::time::Instant::now());
        assert_eq!(pages.paths(idx, endpoint), paths);
        publish();
        pending.delivered(&bus, &endpoint.channel, &events);
        pending.prepare(&bus, idx, endpoint, &mut pages, std::time::Instant::now());
        assert_eq!(pages.paths(idx, endpoint), paths);
        pending.delivered(&bus, &endpoint.channel, &events);
        pending.prepare(&bus, idx, endpoint, &mut pages, std::time::Instant::now());
        assert!(pages.paths(idx, endpoint).is_empty());
    }

    #[test]
    fn every_native_open_order_nominates_its_market_even_before_the_event_walk() {
        let declarations = codec::terms::decode_venue_terms(include_bytes!(
            "../../../rows/sources/polymarket-us.json"
        )).expect("retained source");
        let manifest = declarations.iter().find_map(|event| {
            if let view::Event::VenueTermDeclared(term) = event {
                if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                    return Some(manifest);
                }
            }
            None
        }).expect("manifest");
        let bus = super::SymbolBus::for_manifest(manifest);
        let endpoints = bus.linked_endpoints();
        let (index, market) = endpoints.iter().enumerate()
            .find(|(_, ep)| ep.channel == "rest/markets").expect("market by slug");
        let bytes = evidence::read("tape-20261214T2137Z-pmus-open/records.bin");
        let mut remaining = bytes.as_slice();
        let page = loop {
            let (size, rest) = remaining.split_at(4);
            let length = u32::from_le_bytes(size.try_into().unwrap());
            let (body, tail) = rest.split_at(usize::try_from(length).unwrap());
            remaining = tail;
            if let tape::record::Record::Frame { channel, payload, .. } =
                tape::record::decode_body(body).unwrap().record
            {
                if channel == "rest/orders" {
                    break serde_json::from_slice::<serde_json::Value>(&payload).unwrap();
                }
            }
        };
        let orders = page["orders"].as_array().unwrap();
        assert_eq!(orders.len(), 30);
        let expected: std::collections::BTreeSet<_> = orders.iter()
            .map(|order| format!("/v1/market/slug/{}", order["marketSlug"].as_str().unwrap()))
            .collect();
        let stop = crate::StopSignal::new();
        stop.trigger("drain without waiting for missing keys");
        for cycle in 0..2 {
            bus.observe_page("rest/orders", &page, cycle);
            bus.observe_page("rest/orders", &page, cycle);
            let mut keys = bus.take_pages(&stop);
            assert_eq!(keys.paths(index, market), expected.iter().cloned().collect::<Vec<_>>());
            assert!(keys.paths(index, market).is_empty());
        }
    }

    #[test]
    fn archive_market_batches_refresh_from_the_native_walk() {
        let declarations = codec::terms::decode_venue_terms(include_bytes!(
            "../../../rows/sources/kalshi.json"
        )).expect("retained source");
        let manifest = declarations.iter().find_map(|event| {
            if let view::Event::VenueTermDeclared(term) = event {
                if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                    return Some(manifest);
                }
            }
            None
        }).expect("manifest");
        let bus = super::SymbolBus::for_manifest(manifest);
        let endpoints = bus.linked_endpoints();
        let lookup = |channel| endpoints.iter().enumerate()
            .find(|(_, ep)| ep.channel == channel).expect("linked market query");
        let (archive, historical) = lookup("rest/historical_markets");
        let (current, live) = lookup("rest/account_markets");
        let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json"
        )).expect("portfolio fills");
        let page = &fixture["payload"];
        let keys: std::collections::BTreeSet<_> = page["fills"].as_array().unwrap()
            .iter().map(|f| f["market_ticker"].as_str().unwrap()).collect();
        assert!(!keys.is_empty());
        let expected = keys.iter().copied().collect::<Vec<_>>().join("%2C");
        let stop = crate::StopSignal::new();
        stop.trigger("drain without waiting for missing keys");
        // The snapshot keeper and the archive worker both nominate keys.
        // Only the consuming lane holds these two query endpoints.
        bus.observe_page("rest/fills", page, 1);
        bus.observe_page("rest/historical_fills", page, 1);
        let mut first = bus.take_pages(&stop);
        assert!(first.paths(archive, historical).is_empty());
        assert_eq!(first.paths(current, live), [format!("{}?tickers={expected}", live.path)]);
        for cycle in [0, 20] {
            bus.observe_page("rest/historical_fills", page, cycle);
            bus.observe_page("rest/historical_fills", page, cycle);
            let mut observed = bus.take_pages(&stop);
            assert!(observed.paths(current, live).is_empty());
            assert_eq!(observed.paths(archive, historical), [format!("{}?tickers={expected}", historical.path)]);
        }
    }

    #[test]
    fn kalshi_parent_events_closes_orphaned_crypto_market_fee_chain_and_prerequisites_lead_live_lanes() {
        // 1. Verify Kalshi and Coinbase place fee/series/account-tier endpoints inside their
        // leading live-lane prerequisites ahead of paginated child discovery walks.
        let decode_manifest = |bytes: &[u8]| {
            let events = codec::terms::decode_venue_terms(bytes).expect("venue terms");
            let mut cash_streams: Vec<String> = Vec::new();
            let mut manifest = None;
            for ev in &events {
                if let view::Event::VenueTermDeclared(term) = ev {
                    match &term.rule {
                        view::VenueTermRule::CashHistoryStreams(spec) => {
                            if let Some(bal) = &spec.balance_stream {
                                cash_streams.push(bal.clone());
                            }
                            if let Some(pos) = &spec.position_inventory_stream {
                                cash_streams.push(pos.clone());
                            }
                            cash_streams.extend(spec.history_streams.iter().cloned());
                        }
                        view::VenueTermRule::FeedManifest(m) => {
                            manifest = Some(m.clone());
                        }
                        view::VenueTermRule::FeeFormula(_)
                        | view::VenueTermRule::Rebate(_)
                        | view::VenueTermRule::OrderFeeFold(_)
                        | view::VenueTermRule::BalancePrecision { .. }
                        | view::VenueTermRule::PriceTick { .. }
                        | view::VenueTermRule::LeastFill { .. }
                        | view::VenueTermRule::TradingClose { .. }
                        | view::VenueTermRule::ContractSpec(_)
                        | view::VenueTermRule::SharedBookMirror(_)
                        | view::VenueTermRule::OrderEndpoints(_)
                        | view::VenueTermRule::ConversionEndpoint(_)
                        | view::VenueTermRule::TransferEndpoint(_)
                        | view::VenueTermRule::RateQuota(_)
                        | view::VenueTermRule::PostingFormula(_)
                        | view::VenueTermRule::CapitalEnvironment(_)
                        | view::VenueTermRule::RestingReward(_) => {}
                    }
                }
            }
            let manifest = manifest.expect("manifest");
            let live_eps: Vec<_> = manifest
                .rest_endpoints
                .iter()
                .filter(|ep| {
                    ep.every_n_cycles > 0
                        && !super::linked(ep)
                        && !cash_streams.contains(&ep.channel)
                        && !ep.key_query.as_ref().is_some_and(|q| q.lifecycle.is_some())
                        && matches!(ep.priority, view::FeedPriority::LiveDiscovery)
                })
                .cloned()
                .collect();
            (events, manifest, live_eps)
        };

        let (kalshi_terms, kalshi_manifest, kalshi_live) =
            decode_manifest(include_bytes!("../../../rows/sources/kalshi.json"));
        let k_prereq = super::leading_prerequisite_count(&kalshi_live);
        let k_prereq_channels: Vec<&str> = kalshi_live[..k_prereq]
            .iter()
            .map(|ep| ep.channel.as_str())
            .collect();
        for required in ["rest/series", "rest/series_fee_changes", "rest/event_fee_changes"] {
            assert!(
                k_prereq_channels.contains(&required),
                "Kalshi prerequisite slice {k_prereq_channels:?} must include {required}"
            );
        }
        assert!(
            !k_prereq_channels.contains(&"rest/events_open"),
            "paginated events_open walk must not block prerequisite gate"
        );

        let (_, _, cb_live) =
            decode_manifest(include_bytes!("../../../rows/sources/coinbase.json"));
        let cb_prereq = super::leading_prerequisite_count(&cb_live);
        let cb_prereq_channels: Vec<&str> = cb_live[..cb_prereq]
            .iter()
            .map(|ep| ep.channel.as_str())
            .collect();
        for required in ["rest/transaction_summary", "rest/transaction_summary_fcm"] {
            assert!(
                cb_prereq_channels.contains(&required),
                "Coinbase prerequisite slice {cb_prereq_channels:?} must include {required}"
            );
        }
        assert!(
            !cb_prereq_channels.contains(&"rest/products"),
            "paginated products walk must not block prerequisite gate"
        );

        // 2. Real-data positive + adversarial control for Kalshi's orphaned ~2.8k crypto markets:
        // standalone `/markets?tickers=...` pages (`rest/program_markets`, `rest/markets`,
        // `rest/account_markets`, `rest/historical_markets`) carry `event_ticker` without the
        // parent Event object. Verify `rest/parent_events` closes `market -> event -> series`.
        let bus = super::SymbolBus::for_manifest(&kalshi_manifest);
        let endpoints = bus.linked_endpoints();
        let (pe_idx, pe_ep) = endpoints
            .iter()
            .enumerate()
            .find(|(_, ep)| ep.channel == "rest/parent_events")
            .expect("rest/parent_events linked endpoint");
        let market_page = serde_json::json!({
            "markets": [{
                "ticker": "KXSOLD-26DEC0306-T64.2499",
                "event_ticker": "KXSOLD-26DEC0306",
                "market_type": "binary",
                "title": "Solana price above 64.2499?",
                "yes_sub_title": "Above 64.2499",
                "status": "active",
                "notional_value_dollars": "1.0000",
                "fractional_trading_enabled": true,
                "price_ranges": [{"start": "0.0000", "end": "1.0000", "step": "0.0100"}]
            }]
        });
        let stop = crate::StopSignal::new();
        stop.trigger("drain linked keys synchronously");
        for source_ch in [
            "rest/program_markets",
            "rest/markets",
            "rest/account_markets",
            "rest/historical_markets",
        ] {
            bus.observe_page(source_ch, &market_page, 1);
            let mut keys = bus.take_pages(&stop);
            assert_eq!(
                keys.paths(pe_idx, pe_ep),
                vec!["/trade-api/v2/events?with_nested_markets=false&tickers=KXSOLD-26DEC0306"],
                "channel {source_ch} must nominate parent event lookup"
            );
        }

        // Fold `rest/series` + standalone `rest/program_markets` into `view::Folded`.
        let mut fold_view = view::Folded::default();
        let mut cut = 0u64;
        let mut apply = |v: &mut view::Folded, evs: Vec<view::Event>| {
            for ev in evs {
                cut += 1;
                let stamp = view::Stamp {
                    wall_ns: 1_797_484_800_000_000_000 + cut * 1_000_000,
                    monotonic_ns: cut * 1_000_000,
                };
                v.apply(cut, stamp, &ev);
            }
        };
        apply(&mut fold_view, kalshi_terms);
        let series_body = serde_json::to_vec(&serde_json::json!({
            "series": [{
                "ticker": "KXSOLD",
                "title": "Solana Hourly",
                "fee_type": "quadratic",
                "fee_multiplier": 1
            }]
        }))
        .expect("series json");
        apply(
            &mut fold_view,
            codec::declared_frame("kalshi", "rest/series", "", 1, &series_body)
                .expect("decode series"),
        );
        let market_body = serde_json::to_vec(&market_page).expect("market json");
        apply(
            &mut fold_view,
            codec::declared_frame("kalshi", "rest/program_markets", "", 1, &market_body)
                .expect("decode program_markets"),
        );
        let utc = view::terms::utc_from_wall_ns(1_797_484_800_000_000_000);

        // Adversarial control: WITHOUT `rest/parent_events`, the orphaned crypto market
        // reproduces the exact cut-33M refusal (`no taker fee formula` + `missing_maker_fee_term`).
        let before = fold_view
            .resolve_venue_terms("kalshi", "", "KXSOLD-26DEC0306-T64.2499", None, &[], &utc)
            .expect("listing terms present before parent event");
        assert!(matches!(
            before.taker_fee,
            Err("missing_venue_terms: no taker fee formula applies to the listing")
        ));
        assert_eq!(before.maker_error, Some("missing_maker_fee_term"));

        // Positive control: folding the lightweight `with_nested_markets=false` `rest/parent_events`
        // response closes `market -> event -> series` and resolves both taker and maker fees.
        let parent_event_body = serde_json::to_vec(&serde_json::json!({
            "events": [{
                "event_ticker": "KXSOLD-26DEC0306",
                "series_ticker": "KXSOLD",
                "mutually_exclusive": false
            }],
            "cursor": ""
        }))
        .expect("parent event json");
        apply(
            &mut fold_view,
            codec::declared_frame("kalshi", "rest/parent_events", "", 1, &parent_event_body)
                .expect("decode parent_events without nested markets"),
        );
        let after = fold_view
            .resolve_venue_terms("kalshi", "", "KXSOLD-26DEC0306-T64.2499", None, &[], &utc)
            .expect("venue terms resolve after parent event");
        assert!(after.taker_fee.is_ok(), "taker fee must resolve after parent event");
        assert!(after.maker_fee.is_some(), "maker fee must resolve: {:?}", after.maker_error);
        assert_eq!(after.maker_error, None);
    }

    #[test]
    fn flex_error_retry_policy_handles_documented_transient_codes_only() {
        assert!(flex_error_is_retryable("1018"));
        assert!(flex_error_is_retryable("1019"));
        assert!(flex_error_is_retryable("1021"));
        assert!(!flex_error_is_retryable("1012"));
        assert!(!flex_error_is_retryable("1015"));
    }

    #[test]
    fn a_whole_sets_page_lost_to_a_throttle_or_a_failing_server_is_asked_again_until_answered() {
        let stop = crate::StopSignal::new();
        let mut asked = 0;
        let mut each = vec![refused(429), refused(503), Attempt::Page("page")].into_iter();
        let got = ask_page(whole_set_attempts(true), &stop, || {
            asked += 1;
            match each.next() {
                Some(reply) => reply,
                None => Attempt::GiveUp,
            }
        });
        assert_eq!(got, Attempt::Page("page"));
        assert_eq!(asked, 3, "one request for each loss and one answered");
        for status in [429, 500, 502, 503, 504] {
            assert_eq!(refused::<()>(status), Attempt::Retry, "{status} may answer a later attempt");
        }
        for status in [400, 401, 403, 404, 410, 422] {
            assert_eq!(refused::<()>(status), Attempt::GiveUp, "{status} is the request's own");
        }
    }

    #[test]
    fn a_page_refused_for_the_requests_own_reason_or_lost_every_time_gives_the_walk_up() {
        let stop = crate::StopSignal::new();
        // A refusal asking again cannot change ends the walk at once.
        let mut asked = 0;
        let got = ask_page(whole_set_attempts(true), &stop, || {
            asked += 1;
            refused::<()>(404)
        });
        assert_eq!((got, asked), (Attempt::GiveUp, 1));
        // A page lost on every attempt gives the walk up after the bound, not before.
        let mut asked = 0;
        let got = ask_page(3, &stop, || {
            asked += 1;
            Attempt::<()>::Retry
        });
        assert_eq!((got, asked), (Attempt::GiveUp, 3));
        // A walk that states no whole set asks once, as it always did.
        let mut asked = 0;
        let got = ask_page(whole_set_attempts(false), &stop, || {
            asked += 1;
            Attempt::<()>::Retry
        });
        assert_eq!((got, asked), (Attempt::GiveUp, 1));
        // A stop ends the asking, between attempts as before the first.
        let mut asked = 0;
        let stopping = stop.clone();
        let got = ask_page(whole_set_attempts(true), &stop, || {
            asked += 1;
            stopping.trigger("test stop");
            Attempt::<()>::Retry
        });
        assert_eq!((got, asked), (Attempt::Stopped, 1));
        let got = ask_page(whole_set_attempts(true), &stop, || Attempt::Page(()));
        assert_eq!(got, Attempt::Stopped, "a stopped run asks for nothing");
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
            intake::wallets::target("/v2/accounts/{uuid}/transactions", "abc-123").unwrap(),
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

    /// Whether a page says anything `view` has not been told; when it does it is recorded, and
    /// the fold applies what it holds.
    fn news(view: &mut view::Folded, origin: &str, channel: &str, account: &str, body: &[u8]) -> bool {
        let codecs = codec::declared().expect("checked-in declarations");
        let news = match super::page_declarations(&codecs, origin, channel, account, 1, body) {
            Some(declared) => !declared
                .iter()
                .all(|(entity, digest)| view.last_declared(entity) == Some(digest)),
            None => true,
        };
        if news {
            let cut = view.cut_u64();
            let stamp = view::Stamp {
                wall_ns: cut,
                monotonic_ns: cut,
            };
            match codecs.decode(origin, channel, account, 1, body) {
                Ok(events) => {
                    for event in &events {
                        view.apply(cut, stamp, event);
                    }
                }
                Err(_) => view.advance(cut, stamp),
            }
        }
        news
    }

    #[test]
    fn a_catalog_page_is_recorded_exactly_when_it_tells_the_state_something_new() {
        let mut state = view::Folded::default();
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
        let base = base_page.to_string();

        // 1. The first sight of a listing is news.
        assert!(news(&mut state, "kalshi", "rest/events_open", "", base.as_bytes()));

        // 2. The same listing with only its quotes, volume, open interest, update time and the
        //    page cursor moved declares nothing new.
        let mut volatile = base_page.clone();
        volatile["cursor"] = serde_json::json!("cur-999-different");
        volatile["events"][0]["markets"][0]["yes_bid_dollars"] = serde_json::json!("0.6100");
        volatile["events"][0]["markets"][0]["volume_fp"] = serde_json::json!("99999.00");
        volatile["events"][0]["markets"][0]["open_interest_fp"] = serde_json::json!("42000.00");
        volatile["events"][0]["markets"][0]["updated_time"] =
            serde_json::json!("2026-12-11T19:01:05Z");
        let volatile_bytes = volatile.to_string();
        assert!(
            !news(&mut state, "kalshi", "rest/events_open", "", volatile_bytes.as_bytes()),
            "moved quotes, volume and cursor are not a declaration"
        );

        // 3. The answer comes from the state and not from this process's memory: a state built
        //    by another process from the one recorded page gives it too. This is what a restart
        //    is, and what used to re-record the whole catalog.
        let mut restarted = view::Folded::default();
        assert!(news(&mut restarted, "kalshi", "rest/events_open", "", base.as_bytes()));
        assert!(!news(&mut restarted, "kalshi", "rest/events_open", "", volatile_bytes.as_bytes()));

        // 4. Amended rule text is news at once.
        let mut amended = volatile.clone();
        amended["events"][0]["markets"][0]["rules_primary"] =
            serde_json::json!("AMENDED: If avg >= $90,000 then YES.");
        let amended_bytes = amended.to_string();
        assert!(
            news(&mut state, "kalshi", "rest/events_open", "", amended_bytes.as_bytes()),
            "an amended rule is a new declaration"
        );
        assert!(!news(&mut state, "kalshi", "rest/events_open", "", amended_bytes.as_bytes()));

        // 5. A market finalizing is news, even with a null settlement value.
        let mut finalized = amended.clone();
        finalized["events"][0]["markets"][0]["status"] = serde_json::json!("finalized");
        finalized["events"][0]["markets"][0]["result"] = serde_json::json!("no");
        finalized["events"][0]["markets"][0]["settlement_value_dollars"] = serde_json::Value::Null;
        assert!(
            news(&mut state, "kalshi", "rest/events_settled", "", finalized.to_string().as_bytes()),
            "a finalization is a lifecycle declaration"
        );

        // 6. A page that holds anything but declarations is always recorded, changed or not.
        let balance = br#"{"balance": 2269, "portfolio_value": 0}"#;
        assert!(news(&mut state, "kalshi", "rest/balance", "acct", balance));
        assert!(news(&mut state, "kalshi", "rest/balance", "acct", balance));

        // 7. A Polymarket price to beat going from null to a value is news; the unchanged page
        //    before it is not.
        let pmus_null_target = br#"{"events":[{"markets":[{"slug":"cpc-btc-updown-5m-test","description":"BTC 5m","assetPriceTerms":{"indexSymbol":"BRTI","horizon":"5m","windowStart":"2026-12-12T01:00:00Z","windowEnd":"2026-12-12T01:05:00Z","priceToBeat":null,"priceDecimals":2}}]}]}"#;
        let pmus_set_target = br#"{"events":[{"markets":[{"slug":"cpc-btc-updown-5m-test","description":"BTC 5m","assetPriceTerms":{"indexSymbol":"BRTI","horizon":"5m","windowStart":"2026-12-12T01:00:00Z","windowEnd":"2026-12-12T01:05:00Z","priceToBeat":{"value":"91234.56","currency":"USD"},"priceDecimals":2}}]}]}"#;
        assert!(news(&mut state, "polymarket-us", "rest/events_open", "", pmus_null_target));
        assert!(!news(&mut state, "polymarket-us", "rest/events_open", "", pmus_null_target));
        assert!(
            news(&mut state, "polymarket-us", "rest/events_open", "", pmus_set_target),
            "a price to beat that was null and is now stated is a new declaration"
        );
    }

    #[test]
    fn independent_catalogue_walks_on_one_channel_keep_spot_and_open_futures() {
        let terms =
            codec::terms::decode_venue_terms(include_bytes!("../../../rows/sources/coinbase.json"))
                .unwrap();
        let manifest = terms
            .iter()
            .find_map(|event| {
                if let view::Event::VenueTermDeclared(term) = event {
                    if let view::VenueTermRule::FeedManifest(m) = &term.rule {
                        return Some(m);
                    }
                }
                None
            })
            .unwrap();
        let bus = super::SymbolBus::for_manifest(manifest);
        let (index, endpoint) = manifest
            .rest_endpoints
            .iter()
            .enumerate()
            .find(|(_, ep)| ep.channel == "rest/product")
            .unwrap();
        let status: serde_json::Value = serde_json::from_str(include_str!(
            "../../../rows/evidence/fixtures/coinbase/ws_status.json"
        ))
        .unwrap();
        let wire = serde_json::to_vec(&status["payload"]).unwrap();
        let publish =
            || super::publish_ws_lifecycle_symbols(&codec::declared().expect("checked-in declarations"), "coinbase", "ws/advanced", "", 1, &wire, &bus);
        let mut pending = super::LifecycleKeys::default();
        let mut pages = super::PageKeys::default();
        publish();
        pending.prepare(&bus, index, endpoint, &mut pages, std::time::Instant::now());
        assert_eq!(
            pages.paths(index, endpoint),
            ["/api/v3/brokerage/market/products/BTC-USD"]
        );
        let mut sources = Vec::new();
        let fixtures = [
            include_str!("../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"),
            include_str!("../../../rows/evidence/fixtures/coinbase/rest_product_cde_future.json"),
        ];
        for (ep, raw) in manifest
            .rest_endpoints
            .iter()
            .filter(|ep| ep.channel == "rest/products")
            .zip(fixtures)
        {
            let source = super::catalogue_source(manifest.public_rest_host.as_deref().unwrap(), ep);
            let frame: serde_json::Value = serde_json::from_str(raw).unwrap();
            let val = serde_json::json!({"products":[frame["payload"]]});
            let mut seen = std::collections::BTreeSet::new();
            let mut symbols = Vec::new();
            super::extract_symbols_from_page(
                ep.extract_symbols.as_ref().unwrap(),
                &val,
                &mut symbols,
                &mut seen,
            );
            bus.publish_page(&source, &symbols);
            bus.replace(&source, seen);
            sources.push(source);
        }
        publish();
        pending.prepare(&bus, index, endpoint, &mut pages, std::time::Instant::now());
        assert!(pages.paths(index, endpoint).is_empty());
        bus.retire_live_declared("BTC-USD");
        assert_eq!(bus.len(), 2);
        bus.replace(&sources[1], std::collections::BTreeSet::new());
        assert_eq!(bus.len(), 1);
        assert!(bus
            .snapshot_for(super::WsSlotAssignment::RangeSlot {
                slot_idx: 0,
                capacity: 2
            })
            .contains("BTC-USD"));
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
        super::publish_ws_lifecycle_symbols(&codec::declared().expect("checked-in declarations"), "kalshi", "ws/v2", "", 1, created_frame, &bus);
        let after_ws = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 100,
        });
        assert!(after_ws.contains("KXBTC15M-LIVE-NEW"));

        // 4. Positive control: multi-leg `multivariate_market_lifecycle` combinations carry live
        //    SBE L2 depth and MUST be admitted immediately with clean `close_ts` expiry retirement.
        let mve_frame = br#"{"type":"multivariate_market_lifecycle","sid":2,"seq":14,"msg":{"market_ticker":"KXMVECROSSCATEGORY-LIVE-1","event_type":"created","open_ts":1797016334,"close_ts":1797020000}}"#;
        super::publish_ws_lifecycle_symbols(&codec::declared().expect("checked-in declarations"), "kalshi", "ws/v2", "", 2, mve_frame, &bus);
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
        super::publish_ws_lifecycle_symbols(&codec::declared().expect("checked-in declarations"), "kalshi", "ws/v2", "", 1, settled_frame, &bus);
        let after_settle = bus.snapshot_for(super::WsSlotAssignment::RangeSlot {
            slot_idx: 0,
            capacity: 100,
        });
        assert!(!after_settle.contains("KXBTC15M-LIVE-NEW"));
        assert!(after_settle.contains("KXOPEN-1"));
    }

    #[test]
    fn only_changed_slots_resync_and_empty_sources_release_their_own_symbols() {
        use std::sync::atomic::Ordering;
        let b = super::SymbolBus::new();
        let slot = |slot_idx| super::WsSlotAssignment::RangeSlot {
            slot_idx,
            capacity: 2,
        };
        let a = b.revision(2, 0);
        let z = b.revision(2, 1);
        b.publish_page("one", &["A".into(), "B".into()]);
        b.publish_page("two", &["B".into(), "C".into()]);
        b.publish_live_declared_with_expiry("D", Some(500));
        let (unchanged, rev) = b.snapshot(slot(1), &z);
        let old = a.load(Ordering::Acquire);
        b.publish_source_complete("one", &[]);
        assert_eq!(b.len(), 3);
        assert_eq!(b.snapshot_for(slot(0)), ["B".to_owned()].into());
        b.publish_live_declared("E");
        assert_ne!(old, a.load(Ordering::Acquire));
        assert_eq!(
            b.snapshot_for(slot(0)),
            ["B".to_owned(), "E".to_owned()].into()
        );
        assert_eq!(b.snapshot(slot(1), &z), (unchanged, rev));
        b.publish_live_declared_with_expiry("D", Some(600));
        assert_eq!(b.prune_expired_live_declared(501), 0);
        assert_eq!(b.prune_expired_live_declared(601), 1);
        b.publish_source_complete("two", &[]);
        b.retire_live_declared("E");
        assert!(!b.has_any_for(slot(0)) && !b.has_any_for(slot(1)) && b.is_empty());
    }

    #[test]
    fn ws_dial_priority_and_subscription_ack_detection_are_protocol_general() {
        let path = |steps: &[&str]| steps.iter().map(|step| (*step).to_owned()).collect::<Vec<String>>();
        let json_grammar = view::WsSubscribe {
            symbols: vec![r#"{"id":"$id","cmd":"subscribe","params":{"channels":["orderbook_delta"],"market_tickers":"$symbols"}}"#.to_owned()],
            symbols_need_auth: true,
            numbered: Some(view::WsNumbered {
                id: path(&["id"]),
                kind: path(&["type"]),
                opened: "subscribed".to_owned(),
                opened_channel: (path(&["msg", "channel"]), "orderbook_delta".to_owned()),
                opened_number: path(&["msg", "sid"]),
                amended: "ok".to_owned(),
                amended_number: path(&["sid"]),
                roster: path(&["msg", "market_tickers"]),
            }),
            refused: Some((path(&["type"]), vec!["error".to_owned(), "unsubscribed".to_owned()])),
            ..view::WsSubscribe::default()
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
            subscribe: json_grammar.clone(),
            symbols_expiring_within_secs: None,
            symbol_source: None,
            uses_discovered_symbols: false,
            wait_for_symbols: false,
        };
        let mut public_book_spec = private_spec.clone();
        assert!(super::subscription_wait(&json_grammar) > std::time::Duration::from_millis(599));
        public_book_spec.uses_discovered_symbols = true;
        public_book_spec.max_symbols_per_connection = Some(5000);
        let mut public_global_spec = private_spec.clone();
        public_global_spec.auth_mode = view::WsAuthMode::OptionalHeader;

        assert_eq!(
            super::ws_dial_priority(&private_spec),
            crate::governor::Priority::OrderSubmit
        );
        assert_eq!(
            super::ws_dial_priority(&public_global_spec),
            crate::governor::Priority::LiveDiscovery
        );
        assert_eq!(
            super::ws_dial_priority(&public_book_spec),
            crate::governor::Priority::HistoryBackfill
        );

        let roster = ["A".to_owned(), "B".to_owned()].into();
        let mut sid = None;
        let mut reply = |command, body: &[u8]| {
            super::subscription_reply(&json_grammar, 1, body, Some(command), &mut sid, &roster)
        };
        assert_eq!(
            reply(
                1,
                br#"{"id":1,"type":"subscribed","msg":{"channel":"orderbook_delta","sid":4}}"#
            ),
            Ok(true)
        );
        assert_eq!(
            reply(
                2,
                br#"{"id":1,"type":"ok","sid":4,"msg":{"market_tickers":["A"]}}"#
            ),
            Ok(false)
        );
        assert_eq!(
            reply(
                2,
                br#"{"id":2,"type":"ok","sid":4,"msg":{"market_tickers":["B","A"]}}"#
            ),
            Ok(true)
        );
        assert!(reply(
            2,
            br#"{"id":2,"type":"ok","sid":4,"msg":{"market_tickers":["A","A"]}}"#
        )
        .is_err());
        assert!(reply(
            2,
            br#"{"id":2,"type":"ok","sid":5,"msg":{"market_tickers":["A","B"]}}"#
        )
        .is_err());
        assert!(reply(2, br#"{"id":2,"type":"error","msg":{"code":27}}"#).is_err());

        // Pre-ready IBKR disconnects rotate client_id within [base, base + 500), never colliding
        // with orders.rs's +1000 offset, while post-ready reconnects preserve the healthy client_id.
        let base = 8720u32;
        let mut offset = 0u32;
        assert_eq!(super::next_broker_client_id(base, &mut offset, true), 8720);
        assert_eq!(super::next_broker_client_id(base, &mut offset, false), 8721);
        assert_eq!(super::next_broker_client_id(base, &mut offset, true), 8721);
        for _ in 0..498 {
            let id = super::next_broker_client_id(base, &mut offset, false);
            assert!(id >= base && id < base + super::TWS_CLIENT_ID_SPAN);
        }
        assert_eq!(super::next_broker_client_id(base, &mut offset, false), base);

        // Polymarket International ws/market only accepts a single {"type":"market",...}
        // subscribe per connection; max_subs_per_connection = 1 forces a clean reconnect instead
        // of sending a second subscribe frame that produces plain-text "INVALID OPERATION".
        let pmintl = codec::terms::decode_venue_terms(include_bytes!(
            "../../../rows/sources/polymarket-intl.json"
        ))
        .expect("decode polymarket-intl declarations");
        let manifest = pmintl
            .iter()
            .find_map(|ev| {
                if let view::Event::VenueTermDeclared(term) = ev {
                    if let view::VenueTermRule::FeedManifest(m) = &term.rule {
                        return Some(m);
                    }
                }
                None
            })
            .expect("polymarket-intl feed manifest");
        let ws = manifest
            .ws_streams
            .iter()
            .find(|s| s.channel == "ws/market")
            .expect("polymarket-intl ws/market");
        assert_eq!(ws.max_subs_per_connection, Some(1));
    }

    #[test]
    fn declarative_time_window_anchors_to_last_ok_poll_and_discovers_assets_open_universe() {
        let declarations = codec::terms::decode_venue_terms(include_bytes!(
            "../../../rows/sources/polymarket-us.json"
        ))
        .expect("retained source");
        let manifest = declarations
            .iter()
            .find_map(|event| {
                if let view::Event::VenueTermDeclared(term) = event {
                    if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                        return Some(manifest);
                    }
                }
                None
            })
            .expect("pmus feed manifest");
        let ep_idx = manifest
            .rest_endpoints
            .iter()
            .position(|ep| ep.channel == "rest/asset_prices")
            .expect("pmus rest/asset_prices endpoint");
        let ep = &manifest.rest_endpoints[ep_idx];
        let tw = ep.time_window.as_ref().expect("time_window declared");
        assert_eq!(tw.parameter, "from");
        assert_eq!(tw.lookback_s, 30);
        assert_eq!(tw.initial_lookback_s, Some(3600));
        assert!(ep.dedup_unchanged);
        assert_eq!(ep.every_n_cycles, 1);
        // Zero closed asset list in path: assets are discovered dynamically via key_query.
        assert_eq!(
            ep.path,
            "/v1/asset-prices/history?to=0&bucket=ASSET_PRICE_BUCKET_1S"
        );
        assert!(ep
            .key_query
            .as_ref()
            .is_some_and(|q| q.repeat_parameter && q.batch_size.get() == 10));

        // Open-universe asset discovery from live events/markets (including unseen future asset classes
        // like ASSET_CLASS_FX and new commodities like copper, while excluding crypto).
        let page = serde_json::json!({
            "events": [{
                "markets": [
                    {"assetPriceTerms": {"asset": {"assetClass": "ASSET_CLASS_CRYPTO", "symbol": "btc"}}},
                    {"assetPriceTerms": {"asset": {"assetClass": "ASSET_CLASS_COMMODITY", "symbol": "gold"}}},
                    {"assetPriceTerms": {"asset": {"assetClass": "ASSET_CLASS_COMMODITY", "symbol": "copper"}}},
                    {"assetPriceTerms": {"asset": {"assetClass": "ASSET_CLASS_EQUITY", "symbol": "usa500"}}},
                    {"assetPriceTerms": {"asset": {"assetClass": "ASSET_CLASS_FX", "symbol": "eurusd"}}}
                ]
            }]
        });
        let mut keys = super::PageKeys::default();
        keys.observe(&manifest.rest_endpoints, "rest/events_open", &page, 0);
        let paths = keys.paths(ep_idx, ep);
        assert_eq!(
            paths,
            vec![
                "/v1/asset-prices/history?to=0&bucket=ASSET_PRICE_BUCKET_1S&assets=commodity%3Acopper&assets=commodity%3Agold&assets=equity%3Ausa500&assets=fx%3Aeurusd"
                    .to_owned()
            ]
        );

        // Cursor-anchored time window: initial backfill covers 3600s, steady-state covers
        // last_ok - 30, and a 120s poll failure/delay does NOT advance last_ok so the next poll
        // widens `from` automatically to recover all missed seconds without data loss.
        let t0 = 1_797_465_000u64;
        let (first, gap0) = super::apply_time_window(&paths[0], tw, t0, None).expect("initial window");
        assert!(!gap0);
        assert_eq!(first, format!("{}&from={}", paths[0], t0 - 3600));

        let (steady, gap1) = super::apply_time_window(&paths[0], tw, t0 + 10, Some(t0)).expect("steady window");
        assert!(!gap1);
        assert_eq!(steady, format!("{}&from={}", paths[0], t0 - 30));

        // Delayed / failed poll for 120 s (last_ok still t0): widens to t0 - 30 (150 s back) with 0 loss!
        let (recovered, gap2) = super::apply_time_window(&paths[0], tw, t0 + 120, Some(t0)).expect("recovered window");
        assert!(!gap2);
        assert_eq!(recovered, format!("{}&from={}", paths[0], t0 - 30));

        // Outage > initial_lookback_s (3600 s): clamps cleanly to max_back and flags gap_exceeded = true.
        let (clamped, gap3) = super::apply_time_window(&paths[0], tw, t0 + 5000, Some(t0)).expect("clamped window");
        assert!(gap3);
        assert_eq!(clamped, format!("{}&from={}", paths[0], t0 + 5000 - 3600));

        // Underflow guard: clock smaller than lookback refuses instead of fabricating from=0.
        assert_eq!(super::apply_time_window("/v1/series", tw, 10, None), None);
    }

    #[test]
    fn incremental_history_cursor_walks_genesis_once_then_stops_on_overlap_without_missing_bursts() {
        // 1. Whole-inventory endpoints (full_walk_once=false, stamp_complete=true like rest/positions
        //    or rest/accounts) must always run a full walk to EOF on every cycle.
        assert_eq!(super::cursor_walk_mode(false, true, false), (true, false));
        assert_eq!(super::cursor_walk_mode(false, true, true), (true, false));

        // 2. Append-only history endpoints (full_walk_once=true, stamp_complete=true like PMUS
        //    rest/activities and Coinbase rest/fills) run full genesis walk on cycle 0, then switch
        //    to incremental overlap-checked pagination on cycles 1+.
        assert_eq!(super::cursor_walk_mode(true, true, false), (true, false));
        assert_eq!(super::cursor_walk_mode(true, true, true), (false, true));

        // 3. Simulate cycle 0 (3 pages to genesis), cycle 1 (1 new item -> stops on page 1),
        //    and cycle 2 (2-item burst exceeding page size -> automatically fetches page 2 until overlap).
        let page = |ids: &[&str]| {
            serde_json::json!({
                "activities": ids.iter().map(|id| serde_json::json!({"id": id})).collect::<Vec<_>>()
            })
        };
        let p0_head: std::collections::BTreeSet<[u8; 32]> =
            super::cursor_page_item_digests(&page(&["a4", "a3"]))
                .into_iter()
                .collect();
        assert_eq!(p0_head.len(), 2);

        // Cycle 1: 1 new fill a5 on page 1 -> a4 overlaps prior head -> 1 page only!
        let c1_p1 = super::cursor_page_item_digests(&page(&["a5", "a4"]));
        assert!(c1_p1.iter().any(|d| p0_head.contains(d)));
        let p1_head: std::collections::BTreeSet<[u8; 32]> = c1_p1.into_iter().collect();

        // Cycle 2: burst of 2 new fills (a7, a6) fills page 1 -> 0 overlap -> must keep paginating
        // to page 2 (a5, a4) where a5 overlaps p1_head!
        let c2_p1 = super::cursor_page_item_digests(&page(&["a7", "a6"]));
        assert!(!c2_p1.iter().any(|d| p1_head.contains(d)));
        let c2_p2 = super::cursor_page_item_digests(&page(&["a5", "a4"]));
        assert!(c2_p2.iter().any(|d| p1_head.contains(d)));
    }

    #[test]
    fn numbered_ws_removal_reconnects_instead_of_emptying_sid() {
        let subscribed: std::collections::BTreeSet<String> =
            ["KX-A", "KX-B"].into_iter().map(str::to_owned).collect();
        // Removing every remaining symbol on a numbered subscription must reconnect rather than
        // sending delete_markets that empties `sid` and triggers `Unknown subscription ID`.
        let empty_live: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        assert_eq!(super::removal_chunk(&subscribed, &empty_live, 100), None);
        let disjoint_live: std::collections::BTreeSet<String> =
            ["KX-C"].into_iter().map(str::to_owned).collect();
        assert_eq!(super::removal_chunk(&subscribed, &disjoint_live, 100), None);

        // Partial removal leaves at least one symbol live on `sid` and proceeds incrementally.
        let partial_live: std::collections::BTreeSet<String> =
            ["KX-A", "KX-C"].into_iter().map(str::to_owned).collect();
        assert_eq!(
            super::removal_chunk(&subscribed, &partial_live, 100),
            Some(vec!["KX-B".to_owned()])
        );
    }
}
