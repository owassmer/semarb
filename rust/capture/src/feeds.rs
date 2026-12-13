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
const WS_UNCORRELATED_SEND_INTERVAL: Duration = Duration::from_millis(500);

// A correlated reply shares the socket with an entire snapshot burst.
// Keep its command outstanding for the connection's liveness window, even
// when the peer continues to send data without acknowledging the command.
fn subscription_wait(grammar: &WsSubscribeGrammar) -> Duration {
    match grammar {
        WsSubscribeGrammar::JsonCmdParams { .. } => WS_IDLE_RECONNECT,
        WsSubscribeGrammar::NestedSubscribeObject { .. }
        | WsSubscribeGrammar::TypedChannelEnvelope { .. } => WS_UNCORRELATED_SEND_INTERVAL,
    }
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

mod dial;
mod discovery;
mod symbols;
use discovery::Discovery;
pub use symbols::SymbolBus;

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

/// Linked lookups use only keys observed in the current cycle. The poller
/// refreshes them on the next parent walk, including after a failed request,
/// a partial response or a correction to an already archived result.
#[derive(Default)]
struct PageKeys(BTreeMap<usize, BTreeSet<String>>);

impl PageKeys {
    fn observe(&mut self, endpoints: &[view::RestEndpointSpec], channel: &str, page: &Value) {
        for (index, endpoint) in endpoints.iter().enumerate() {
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
                }
            }
        }
    }

    fn paths(&mut self, index: usize, endpoint: &view::RestEndpointSpec) -> Vec<String> {
        let Some(query) = &endpoint.key_query else {
            return vec![endpoint.path.clone()];
        };
        let keys: Vec<_> = self.0.remove(&index).into_iter().flatten().collect();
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
}

impl LifecycleKeys {
    fn prepare(
        &mut self,
        bus: &SymbolBus,
        index: usize,
        ep: &view::RestEndpointSpec,
        keys: &mut PageKeys,
    ) {
        bus.take_nominations(&mut self.targets);
        keys.0.entry(index).or_default().extend(
            self.targets
                .values()
                .filter(|target| target.channel == ep.channel)
                .map(|target| target.key.clone()),
        );
    }

    fn delivered(&mut self, bus: &SymbolBus, channel: &str, events: &[view::Event]) {
        for event in events {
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
            if requested.channel != channel {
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
    governor: Arc<RateGovernor>,
    governing: Arc<GoverningQueue>,
    catalog: Arc<details::Catalog>,
    stop: StopSignal,
) {
    if manifest.rest_endpoints.iter().any(|ep| ep.channel == ibkr_public::CATALOG) {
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
    let mut live_keys = LifecycleKeys::default();
    let listens = manifest.rest_endpoints.iter().any(|ep| {
        ep.key_query.as_ref().is_some_and(|q| q.lifecycle.is_some())
    });
    let mut page_dedup = SemanticPageDedup::new();
    let mut err_log_seen: BTreeSet<(String, u16)> = BTreeSet::new();
    let mut env_recorded_hosts: BTreeSet<String> = BTreeSet::new();
    let mut cycle: u64 = 0;

    while !stop.is_stopped() {
        // A roster belongs to this cycle only; no page can nominate
        // wallets before the complete parent list has closed.
        let mut page_keys = PageKeys::default();
        let mut roster:Option<(String,intake::wallets::Roster)>=None;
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

            let catalogue = catalogue_source(host, ep);
            let mut ep_symbols: Vec<String> = Vec::new();
            let mut ep_seen_symbols: BTreeSet<String> = BTreeSet::new();
            let mut ep_walk_completed = false;
            let live_query = ep.key_query.as_ref().and_then(|query| query.lifecycle.as_ref());
            if live_query.is_some() {
                live_keys.prepare(&symbol_bus, ep_idx, ep, &mut page_keys);
            }
            let paths = page_keys.paths(ep_idx, ep);
            let mut handle_page = |body: &[u8], val: &Value, _page_num: usize| {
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
                    extract_symbols_from_page(sym_spec, val, &mut ep_symbols, &mut ep_seen_symbols);
                    symbol_bus.publish_page(&catalogue, &ep_symbols[prev_len..]);
                }
                if live_query.is_some() {
                    if let Ok(events) = codec::decode_frame(&origin, &ep.channel, &account, stream_id, body) {
                        live_keys.delivered(&symbol_bus, &ep.channel, &events);
                    }
                }
                page_keys.observe(&manifest.rest_endpoints, &ep.channel, val);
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
                    for target in paths {
                        let Ok(hdrs) =
                            sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                        else {
                            continue;
                        };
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
                            ep_walk_completed = true;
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
                        let pk = format!("{ep_idx}:{target}");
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
                    full_walk_once,
                    stamp_genesis,
                } => {
                    for base_path in paths {
                        let full_walk = *stamp_genesis || !*full_walk_once || !genesis_done[ep_idx];
                        let record_walk = *stamp_genesis || (ep.require_auth && full_walk);
                        let history_walk_id =
                            format!("{origin}:{stream_id}:{ep_idx}:{}", clock::now().wall_ns);
                        let mut cursor: Option<String> = None;
                        let mut seen_cursors: BTreeSet<String> = BTreeSet::new();
                        let mut page_num: usize = 0;
                        let mut walk_completed_cleanly = false;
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
                            let Ok(hdrs) =
                                sign_headers(&creds, &origin, "GET", host, &target, ep.require_auth)
                            else {
                                break;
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
                            if ep.require_auth && status==200 && !account.is_empty() && env_recorded_hosts.insert(host.to_owned()) {
                                record_session_environment(&writer,&stop,stream_id,&origin,&account,host,true,&ep.channel);
                            }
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
                            let pk = format!("{ep_idx}:{base_path}:p{page_num}");
                            let must_record = record_walk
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
                            if ep.extract_wallet_uuids && intake::wallets::add_page(&mut wallets,&val).is_err(){break;}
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
                        if ep.extract_wallet_uuids && full_walk && ep_walk_completed && !wallets.is_empty(){roster=Some((history_walk_id,wallets));}
                    }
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
                        ) {
                            return;
                        }
                        // A malformed page cannot withdraw the remainder of a catalogue.
                        let Some(page_len) = page_len else { break };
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
                        ) {
                            return;
                        }
                        match next_tok {
                            Some(tok) if seen_tokens.insert(tok.clone()) => token = Some(tok),
                            _ => break,
                        }
                    }
                }
                PaginationSpec::PerAccountWallet {path_template,cursor_param,cursor_path,limit,stamp_genesis} => {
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
                            let kind=if *stamp_genesis && i+1==wallets.len() && matches!(continuation,Ok(None)){FRAME_KIND_HISTORY_COMPLETE}else{status};
                            if !record_http_body(&writer,&stop,stream_id,&origin,&ep.channel,&account,kind,body){return;}
                            match continuation {
                                Ok(Some(c)) if seen.insert(c.clone())=>cursor=Some(c),
                                Ok(None)=>break,
                                Ok(Some(_))|Err(_)=>break 'wallet,
                            }
                        }
                    }
                }
            }

            if ep.extract_symbols.is_some() && ep_walk_completed {
                symbol_bus.replace(&catalogue, ep_seen_symbols);
            }
            symbol_bus.prune_expired_live_declared(clock::now().wall_ns / 1_000_000_000);
        }

        if let Some(n) = cycle.checked_add(1) {
            cycle = n;
        } else {
            cycle = 1;
        }
        let interval = Duration::from_secs(manifest.poll_interval_secs.max(1));
        if std::mem::take(&mut live_keys.advanced) {
            continue;
        }
        if !listens {
            stop.sleep_interruptible(interval);
        } else {
            symbol_bus.wait_for_nominations(&stop, interval);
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
    governor: &RateGovernor,
    budget: &Messages,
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
    let permit = || -> Result<(), String> {
        if let Some(key) = &budget.key {
            governor
                .acquire(
                    key,
                    Priority::LiveDiscovery,
                    stop,
                    Some(Instant::now() + CONNECT_TIMEOUT),
                )
                .map_err(|e| format!("ws init quota: {e:?}"))?;
        }
        Ok(())
    };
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
            permit()?;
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
                permit()?;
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
                permit()?;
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

/// A socket has one subscription per channel, not per chunk. The first
/// subscribe returns a SID, subsequent commands amend that SID and return
/// the entire roster. Never treat a nested message or error as acceptance.
fn subscription_reply(
    grammar: &WsSubscribeGrammar,
    kind: u16,
    payload: &[u8],
    pending: Option<u64>,
    sid: &mut Option<u64>,
    subscribed: &BTreeSet<String>,
) -> Result<bool, ()> {
    let WsSubscribeGrammar::JsonCmdParams {
        symbol_channels,
        symbol_field,
        ..
    } = grammar
    else {
        return Ok(kind == 1 || kind == 2);
    };
    if kind != 1 {
        return Ok(false);
    }
    if pending.is_none()
        && !payload.windows(14).any(|w| w == b"\"unsubscribed\"")
        && !payload.windows(7).any(|w| w == b"\"error\"")
    {
        return Ok(false);
    }
    let v: Value = serde_json::from_slice(payload).map_err(|_| ())?;
    let ty = v["type"].as_str();
    if matches!(ty, Some("error" | "unsubscribed")) {
        return Err(());
    }
    if pending.is_none() || pending != v["id"].as_u64() {
        return Ok(false);
    }
    match (ty, *sid) {
        (Some("subscribed"), None) => {
            if symbol_channels.len() != 1
                || v["msg"]["channel"].as_str() != Some(symbol_channels[0].as_str())
            {
                return Err(());
            }
            *sid = Some(v["msg"]["sid"].as_u64().filter(|s| *s != 0).ok_or(())?);
            Ok(true)
        }
        (Some("ok"), Some(id)) => {
            if v["sid"].as_u64() != Some(id) {
                return Err(());
            }
            let symbols = v["msg"][symbol_field].as_array().ok_or(())?;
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
        (Some("ok" | "subscribed"), _) => Err(()),
        _ => Ok(false),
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
    stop: &StopSignal,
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
    // Never exceed the active subscription quota while recycling a slot.
    // An endpoint lacking incremental delete must retire its old connection.
    if !subscribed.is_subset(live_set) {
        if let (
            Some(sid),
            WsSubscribeGrammar::JsonCmdParams {
                delete_action: Some(action),
                symbol_field,
                ..
            },
        ) = (ob_sid, &spec.grammar)
        {
            if let Some(wait) = budget.delay(governor) {
                return Ok(SyncStep::Wait(wait));
            }
            let remove: Vec<_> = subscribed
                .difference(live_set)
                .take(spec.chunk_size.max(1))
                .cloned()
                .collect();
            let msg = json!({"id":*cmd_id, "cmd":"update_subscription", "params": {"sid":sid,"action":action,(symbol_field):remove}});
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
            for s in remove {
                subscribed.remove(&s);
            }
            return Ok(SyncStep::Sent);
        }
        return Ok(SyncStep::Reconnect("subscription_removal"));
    }
    let to_add: Vec<String> = live_set.difference(subscribed).cloned().collect();
    let chunk_size = spec.chunk_size.max(1);
    if budget.sent > 0 && to_add.chunks(chunk_size).next() != Some(budget.chunk.as_slice()) {
        return Ok(SyncStep::Reconnect("subscription_changed"));
    }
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
        let msgs_needed = (to_add.len().div_ceil(chunk_size) * channels_per_chunk)
            .checked_sub(budget.sent)
            .ok_or("invalid channel progress")?;
        if let Some(max_subs) = spec.max_subs_per_connection {
            if *subs_sent + msgs_needed > max_subs {
                return Ok(SyncStep::Reconnect("subscription_budget"));
            }
        }
    }

    match &spec.grammar {
        WsSubscribeGrammar::JsonCmdParams {
            symbol_field,
            symbol_channels,
            symbol_requires_auth,
            ..
        } => {
            if (*symbol_requires_auth && !authed) || symbol_channels.is_empty() {
                return Ok(SyncStep::Current);
            }
            if let Some(chunk) = to_add.chunks(chunk_size).next() {
                if let Some(wait) = budget.delay(governor) {
                    return Ok(SyncStep::Wait(wait));
                }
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
                budget.sent = 0;
                budget.chunk.clear();
                for s in chunk {
                    subscribed.insert(s.clone());
                }
                return Ok(SyncStep::Sent);
            }
            Ok(SyncStep::Current)
        }
        WsSubscribeGrammar::NestedSubscribeObject {
            type_field,
            symbol_field,
            symbol_channels,
            ..
        } => {
            if symbol_channels.is_empty() {
                return Ok(SyncStep::Current);
            }
            if let Some(chunk) = to_add.chunks(chunk_size).next() {
                for ch in symbol_channels.iter().skip(budget.sent) {
                    if let Some(wait) = budget.delay(governor) {
                        return Ok(SyncStep::Wait(wait));
                    }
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
                    if budget.sent == 0 {
                        budget.chunk = chunk.to_vec();
                    }
                    budget.sent += 1;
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
                budget.sent = 0;
                budget.chunk.clear();
                for s in chunk {
                    subscribed.insert(s.clone());
                }
                return Ok(SyncStep::Sent);
            }
            Ok(SyncStep::Current)
        }
        WsSubscribeGrammar::TypedChannelEnvelope {
            symbol_field,
            symbol_channels,
        } => {
            if symbol_channels.is_empty() {
                return Ok(SyncStep::Current);
            }
            let need_jwt = matches!(
                spec.auth_mode,
                WsAuthMode::PerMessageJwt | WsAuthMode::RequiredPerMessageJwt
            );
            if let Some(chunk) = to_add.chunks(chunk_size).next() {
                for ch in symbol_channels.iter().skip(budget.sent) {
                    if let Some(wait) = budget.delay(governor) {
                        return Ok(SyncStep::Wait(wait));
                    }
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
                    if budget.sent == 0 {
                        budget.chunk = chunk.to_vec();
                    }
                    budget.sent += 1;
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
                budget.sent = 0;
                budget.chunk.clear();
                for s in chunk {
                    subscribed.insert(s.clone());
                }
                return Ok(SyncStep::Sent);
            }
            Ok(SyncStep::Current)
        }
    }
}

struct LiveWsConn {
    messages: Messages,
    ws: WsConnection,
    _guard: Option<HandleGuard>,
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
    let messages = Messages {
        key: governor.ws_message_bucket(
            origin,
            authed && !matches!(spec.auth_mode, WsAuthMode::None),
        ),
        ..Messages::default()
    };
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
        governor,
        &messages,
        &mut cmd_id,
    )?;
    let now = Instant::now();
    Ok(LiveWsConn {
        messages,
        ws,
        _guard: handle_guard,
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
        &spec.grammar,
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
                    if sync_now.duration_since(sent_at) >= subscription_wait(&spec.grammar) {
                        if matches!(spec.grammar, WsSubscribeGrammar::JsonCmdParams { .. }) {
                            failure = Some("subscription_ack_timeout");
                        } else {
                            c.in_flight_sub_since = None;
                        }
                    }
                }
                if failure.is_none()
                    && (c.sync_pending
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
                        let (live_set, s_ver) = symbol_bus.snapshot(assignment, &slot.revision);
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
                    if sent_at.elapsed() >= subscription_wait(&spec.grammar) {
                        if matches!(spec.grammar, WsSubscribeGrammar::JsonCmdParams { .. }) {
                            break;
                        }
                        conn.in_flight_sub_since = None;
                    }
                }
                if (conn.sync_pending || conn.last_synced_version != symbol_bus.version())
                    && conn.in_flight_sub_since.is_none()
                    && conn.messages.retry.is_none_or(|at| Instant::now() >= at)
                {
                    conn.messages.retry = None;
                    let (live_set, s_ver) = symbol_bus.global_snapshot(assignment);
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
                        let mut closed = false;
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
        let mut handle_guard = None;
        let Ok(mut tws) = TwsConnection::connect_interruptible(
            &cfg.addr,
            &cfg.versions,
            cfg.minimum,
            cfg.client_id,
            CONNECT_TIMEOUT,
            Some(Duration::from_millis(25)),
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
    };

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
            super::publish_ws_lifecycle_symbols("kalshi", "ws/v2", "", 1, &wire, &bus);
            let mut pending = super::LifecycleKeys::default();
            let mut pages = super::PageKeys::default();
            pending.prepare(&bus, market_idx, market, &mut pages);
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
                codec::decode_frame("kalshi", "rest/markets", "", 1, &body).unwrap()
            };
            let partial = receipt(serde_json::json!({"ticker":child}));
            pending.delivered(&bus, &market.channel, &partial);
            pending.prepare(&bus, market_idx, market, &mut pages);
            assert_eq!(pages.paths(market_idx, market), paths);
            let reply = receipt(serde_json::json!({"ticker":child,"event_ticker":"DECLARED"}));
            pending.delivered(&bus, &market.channel, &reply);
            assert!(pending.advanced);
            let (idx, parent) = lookup(parent_channel);
            pending.prepare(&bus, idx, parent, &mut pages);
            assert_eq!(
                pages.paths(idx, parent),
                vec![format!("{}&tickers=DECLARED", parent.path)]
            );
            pending.delivered(&bus, &market.channel, &reply);
            assert!(!pending.targets.is_empty());
            let nested = serde_json::json!({"events":[{"event_ticker":"DECLARED",
                "markets":[{"ticker":child}]}]});
            let response = codec::decode_frame(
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
        let publish = || super::publish_ws_lifecycle_symbols("kalshi", "ws/v2", "", 1, &wire, &bus);
        let (idx, endpoint) = lookup("rest/events");
        let mut pending = super::LifecycleKeys::default();
        let mut pages = super::PageKeys::default();
        publish();
        pending.prepare(&bus, idx, endpoint, &mut pages);
        let paths = pages.paths(idx, endpoint);
        assert_eq!(paths,vec!["/trade-api/v2/events?with_nested_markets=true&tickers=KXNBATEAMTOTAL-26DEC07GSWNOP"]);
        let events = codec::decode_frame("kalshi", "ws/v2", "", 1, &wire).unwrap();
        let mut other = fixture["payload"].clone();
        other["msg"]["additional_metadata"]["event_ticker"] = "different".into();
        let wrong = codec::decode_frame(
            "kalshi",
            "ws/v2",
            "",
            1,
            &serde_json::to_vec(&other).unwrap(),
        )
        .unwrap();
        pending.delivered(&bus, &endpoint.channel, &wrong);
        pending.prepare(&bus, idx, endpoint, &mut pages);
        assert_eq!(pages.paths(idx, endpoint), paths);
        publish();
        pending.delivered(&bus, &endpoint.channel, &events);
        pending.prepare(&bus, idx, endpoint, &mut pages);
        assert_eq!(pages.paths(idx, endpoint), paths);
        pending.delivered(&bus, &endpoint.channel, &events);
        pending.prepare(&bus, idx, endpoint, &mut pages);
        assert!(pages.paths(idx, endpoint).is_empty());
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
        let endpoints = &manifest.rest_endpoints;
        let (i, endpoint) = endpoints.iter().enumerate()
            .find(|(_, ep)| ep.channel == "rest/historical_markets").expect("archive");
        let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json"
        )).expect("portfolio fills");
        let page = &fixture["payload"];
        let keys: std::collections::BTreeSet<_> = page["fills"].as_array().unwrap()
            .iter().map(|f| f["market_ticker"].as_str().unwrap()).collect();
        assert!(!keys.is_empty());
        let mut observed = super::PageKeys::default();
        observed.observe(endpoints, "rest/fills", page);
        assert!(observed.paths(i, endpoint).is_empty());
        for _ in 0..2 {
            observed.observe(endpoints, "rest/historical_fills", page);
            observed.observe(endpoints, "rest/historical_fills", page);
            let expected = keys.iter().copied().collect::<Vec<_>>().join("%2C");
            assert_eq!(observed.paths(i, endpoint), [format!("{}?tickers={expected}", endpoint.path)]);
        }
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

    #[test]
    fn semantic_declaration_dedup_skips_volatile_quotes_and_records_novel_or_amended_or_settled_pages(
    ) {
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
            || super::publish_ws_lifecycle_symbols("coinbase", "ws/advanced", "", 1, &wire, &bus);
        let mut pending = super::LifecycleKeys::default();
        let mut pages = super::PageKeys::default();
        publish();
        pending.prepare(&bus, index, endpoint, &mut pages);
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
        pending.prepare(&bus, index, endpoint, &mut pages);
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
    }
}
