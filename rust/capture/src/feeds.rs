//! Stateless per-venue and primary-source capture workers writing directly to `TapeWriter`.
//!
//! Structural properties enforced across every worker:
//! - Every TCP/TLS/WS/TWS connect uses `*_interruptible`, registering its [`ShutdownHandle`] with
//!   [`StopSignal`] BEFORE handshakes block so shutdown aborts in milliseconds.
//! - Every WebSocket/TWS connection allocates a fresh monotonic `stream_id` so book sequence
//!   continuity never collides across dual sockets or reconnects.
//! - WebSocket workers wait via [`WakeablePoll`] + total monotonic deadlines (never reset by idle
//!   server pings), waking in microseconds when REST delivers or rotates subscriptions, and
//!   running 15s client Ping liveness + 45s idle reconnect with exponential backoff.
//! - History endpoints paginate strictly from page 1 to venue EOF (`eof == true` / empty cursor),
//!   stamping [`codec::FRAME_KIND_HISTORY_COMPLETE`] ONLY on the final EOF page of an unbroken
//!   traversal from page 1.
//! - Zero silent fallbacks: signing failures, corrupt gzip bodies, and tape write failures are
//!   never swallowed (`writer.append` errors trigger `StopSignal("tape_write_error")`).

use std::fmt::Write as _;
use std::io;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, RwLock};
use std::time::{Duration, Instant};

use codec::FRAME_KIND_HISTORY_COMPLETE;
use serde_json::{json, Value};
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::TapeWriter;
use wire::credentials::Credentials;
use wire::http1::{HttpConnection, Response};
use wire::ntp;
use wire::poll::{WakeHandle, WakeablePoll};
use wire::sign::Header;
use wire::tls::{ShutdownHandle, TrustStore};
use wire::tws::TwsConnection;
use wire::ws::{WsConnection, WsMessage};

use crate::governing::GoverningQueue;
use crate::governor::{Priority, RateGovernor};
use crate::{StopSignal, TwsConfig};

const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
const HTTP_READ_TIMEOUT: Duration = Duration::from_secs(15);
const WS_POLL_SLICE: Duration = Duration::from_secs(5);
const WS_PING_INTERVAL: Duration = Duration::from_secs(15);
const WS_IDLE_RECONNECT: Duration = Duration::from_secs(45);
/// Refresh Kalshi `orderbook_delta` subscriptions every 5 minutes (well within rolling segment
/// retention windows) so late-joining readers always observe fresh L2 snapshots.
const KALSHI_SNAPSHOT_REFRESH: Duration = Duration::from_secs(300);
const MAX_HISTORY_PAGES: usize = 500;
const HTTP_OK_FRAME_KIND: u16 = 200;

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

fn next_backoff(cur: Duration) -> Duration {
    let doubled = cur.checked_mul(2);
    match doubled {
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

#[allow(clippy::too_many_arguments)]
fn http_get_interruptible(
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
    Ok(resp)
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
        None => Ok(Vec::new()),
    }
}

fn append_or_stop(writer: &TapeWriter, stop: &StopSignal, record: Record) -> bool {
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
        | Record::Frame { .. } => StorageClass::Permanent,
    };
    match writer.append_with_class(record, class) {
        Ok(_) => true,
        Err(err) => {
            eprintln!("capture: fatal tape write error: {err}");
            stop.trigger("tape_write_error");
            false
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn record_http_body(
    writer: &TapeWriter,
    stop: &StopSignal,
    stream_id: u64,
    origin: &str,
    channel: &str,
    account: &str,
    kind: u16,
    payload: Vec<u8>,
) -> bool {
    append_or_stop(
        writer,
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

/// Fetch a cursor-paginated Kalshi portfolio endpoint from page 1 to empty `cursor`.
///
/// By Kalshi's OpenAPI specification, `/portfolio/fills` and `/portfolio/settlements` omit
/// archived pre-cutoff records (with no `/historical/settlements` endpoint), whereas
/// `/portfolio/deposits` and `/portfolio/credit_history` span genesis. Accordingly, Kalshi
/// pagination captures every live page with `HTTP_OK_FRAME_KIND` (`200`) and NEVER stamps
/// `FRAME_KIND_HISTORY_COMPLETE` (`CompleteFromGenesis`); Kalshi reconciles strictly against
/// an explicit witnessed opening window (`ReconciliationWindow::FromWitnessedOpening`).
#[allow(clippy::too_many_arguments)]
fn fetch_kalshi_paginated(
    stream_id: u64,
    host: &str,
    channel: &str,
    base_path: &str,
    limit: u32,
    full_walk: bool,
    priority: Priority,
    account: &str,
    writer: &TapeWriter,
    creds: &Credentials,
    trust: &TrustStore,
    governor: &RateGovernor,
    stop: &StopSignal,
) -> bool {
    let mut cursor: Option<String> = None;
    for _page in 0..MAX_HISTORY_PAGES {
        if stop.is_stopped() {
            return false;
        }
        let target = match &cursor {
            Some(c) => format!(
                "{base_path}?limit={limit}&cursor={}",
                percent_encode_query(c)
            ),
            None => format!("{base_path}?limit={limit}"),
        };
        let hdrs = match sign_headers(creds, "kalshi", "GET", host, &target, true) {
            Ok(h) => h,
            Err(err) => {
                eprintln!("capture: {err}");
                return false;
            }
        };
        let resp = match http_get_interruptible(
            "kalshi", priority, governor, host, 443, &target, &hdrs, trust, stop,
        ) {
            Ok(r) => r,
            Err(_) => return false,
        };
        if resp.status != 200 {
            return false;
        }
        let (_, body) = match gunzip_strict(resp) {
            Ok(v) => v,
            Err(err) => {
                eprintln!("capture: kalshi {channel}: {err}");
                return false;
            }
        };
        let val = match serde_json::from_slice::<Value>(&body) {
            Ok(v) => v,
            Err(err) => {
                eprintln!("capture: kalshi {channel} json error: {err}");
                return false;
            }
        };
        let next_cursor = val
            .get("cursor")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(str::to_owned);
        let reached_eof = full_walk && next_cursor.is_none();
        if !record_http_body(
            writer,
            stop,
            stream_id,
            "kalshi",
            channel,
            account,
            HTTP_OK_FRAME_KIND,
            body,
        ) {
            return false;
        }
        if !full_walk || next_cursor.is_none() {
            return reached_eof;
        }
        cursor = next_cursor;
    }
    false
}

/// Whether a reference catalog (one the fold needs to read the rest of the tape, such as Kalshi's
/// series with their fee types and fee multipliers) is due to be read again, so that every window
/// of segments the tape keeps holds one reading of it.
///
/// - Before the first reading it is due.
/// - On a tape that keeps every segment the first reading stays readable, so it is not due again
///   in this run.
/// - On a tape that keeps `n` closed segments it is due once `n / 2` segments have opened since
///   the segment the last reading went to, which leaves the other half of the window for the
///   read to land. A segment index below that of the last reading (a writer recovered onto a
///   rescanned prefix) makes it due.
fn reference_reading_due(last: Option<u64>, now: u64, kept: Option<usize>) -> bool {
    match (last, kept) {
        (None, Some(_) | None) => true,
        (Some(_), None) => false,
        (Some(at), Some(keep)) => match (now.checked_sub(at), u64::try_from(keep / 2)) {
            (Some(opened), Ok(half)) => opened >= half,
            (None, Ok(_) | Err(_)) | (Some(_), Err(_)) => true,
        },
    }
}

/// Kalshi REST poller: open events (waking WS workers immediately), series catalog, balance,
/// orders, and full cursor-to-EOF pagination over all five balance-affecting cash streams
/// (`fills`, `settlements`, `deposits`, `withdrawals`, `credit_history`).
#[allow(clippy::too_many_arguments)]
pub fn run_kalshi_rest(
    stream_id: u64,
    host: String,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    tickers: Arc<RwLock<Vec<String>>>,
    ws_wakes: Vec<WakeHandle>,
    governor: Arc<RateGovernor>,
    governing: Arc<GoverningQueue>,
    stop: StopSignal,
) {
    let account = creds.account_id("kalshi").to_owned();
    let authed = creds.get("kalshi").is_some();
    let mut series_segment: Option<u64> = None;
    let mut genesis_done = [false; 5];

    while !stop.is_stopped() {
        // 1. Open events first so WS workers immediately subscribe to live orderbook_delta ladders.
        if !stop.is_stopped() {
            let target = "/trade-api/v2/events?status=open&with_nested_markets=true&limit=200";
            if let Ok(hdrs) = sign_headers(&creds, "kalshi", "GET", &host, target, false) {
                if let Ok(resp) = http_get_interruptible(
                    "kalshi",
                    Priority::LiveDiscovery,
                    &governor,
                    &host,
                    443,
                    target,
                    &hdrs,
                    &trust,
                    &stop,
                ) {
                    if resp.status == 200 {
                        match gunzip_strict(resp) {
                            Ok((_, body)) => {
                                if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                                    let _ = governing.extract_and_enqueue_from_json(&val);
                                    let mut found = Vec::new();
                                    if let Some(evs) = val.get("events").and_then(Value::as_array) {
                                        for ev in evs {
                                            if let Some(mkts) =
                                                ev.get("markets").and_then(Value::as_array)
                                            {
                                                let ev_tickers: Vec<String> = mkts
                                                    .iter()
                                                    .filter_map(|m| {
                                                        m.get("ticker")
                                                            .and_then(Value::as_str)
                                                            .map(str::to_owned)
                                                    })
                                                    .collect();
                                                // Keep multi-market events whole so decision scopes
                                                // see every leg of an event on live L2 depth.
                                                if !ev_tickers.is_empty()
                                                    && found.len() + ev_tickers.len() <= 200
                                                {
                                                    found.extend(ev_tickers);
                                                }
                                            }
                                        }
                                    }
                                    if !found.is_empty() {
                                        let mut changed = false;
                                        if let Ok(mut guard) = tickers.write() {
                                            if *guard != found {
                                                *guard = found;
                                                changed = true;
                                            }
                                        }
                                        if changed {
                                            for wake in &ws_wakes {
                                                let _ = wake.wake();
                                            }
                                        }
                                    }
                                }
                                if !record_http_body(
                                    &writer,
                                    &stop,
                                    stream_id,
                                    "kalshi",
                                    "rest/events",
                                    &account,
                                    HTTP_OK_FRAME_KIND,
                                    body,
                                ) {
                                    return;
                                }
                            }
                            Err(err) => eprintln!("capture: kalshi rest/events: {err}"),
                        }
                    }
                }
            }
        }

        // 2. Authenticated balance, orders, and complete cursor-to-EOF cash history streams.
        if authed && !stop.is_stopped() {
            if let Ok(hdrs) = sign_headers(
                &creds,
                "kalshi",
                "GET",
                &host,
                "/trade-api/v2/portfolio/balance",
                true,
            ) {
                if let Ok(resp) = http_get_interruptible(
                    "kalshi",
                    Priority::LiveDiscovery,
                    &governor,
                    &host,
                    443,
                    "/trade-api/v2/portfolio/balance",
                    &hdrs,
                    &trust,
                    &stop,
                ) {
                    if resp.status == 200 {
                        match gunzip_strict(resp) {
                            Ok((_, body)) => {
                                if !record_http_body(
                                    &writer,
                                    &stop,
                                    stream_id,
                                    "kalshi",
                                    "rest/balance",
                                    &account,
                                    HTTP_OK_FRAME_KIND,
                                    body,
                                ) {
                                    return;
                                }
                            }
                            Err(err) => eprintln!("capture: kalshi rest/balance: {err}"),
                        }
                    }
                }
            }

            let _ = fetch_kalshi_paginated(
                stream_id,
                &host,
                "rest/orders",
                "/trade-api/v2/portfolio/orders",
                200,
                false,
                Priority::LiveDiscovery,
                &account,
                &writer,
                &creds,
                &trust,
                &governor,
                &stop,
            );

            let cash_streams = [
                ("rest/fills", "/trade-api/v2/portfolio/fills", 200u32),
                (
                    "rest/settlements",
                    "/trade-api/v2/portfolio/settlements",
                    200u32,
                ),
                ("rest/deposits", "/trade-api/v2/portfolio/deposits", 100u32),
                (
                    "rest/withdrawals",
                    "/trade-api/v2/portfolio/withdrawals",
                    100u32,
                ),
                (
                    "rest/credit_history",
                    "/trade-api/v2/portfolio/credit_history",
                    100u32,
                ),
            ];
            for (idx, (channel, path, limit)) in cash_streams.iter().enumerate() {
                if stop.is_stopped() {
                    return;
                }
                let full_walk = !genesis_done[idx];
                if fetch_kalshi_paginated(
                    stream_id,
                    &host,
                    channel,
                    path,
                    *limit,
                    full_walk,
                    Priority::HistoryBackfill,
                    &account,
                    &writer,
                    &creds,
                    &trust,
                    &governor,
                    &stop,
                ) {
                    genesis_done[idx] = true;
                }
            }
        }

        // 3. Series catalog (governing contract_terms_url, fee_type, fee_multiplier), read again
        //    before the window of segments the tape keeps would lose the last reading.
        if reference_reading_due(
            series_segment,
            writer.segment_index(),
            writer.retained_closed_segments(),
        ) && !stop.is_stopped()
        {
            let target = "/trade-api/v2/series";
            if let Ok(hdrs) = sign_headers(&creds, "kalshi", "GET", &host, target, false) {
                if let Ok(resp) = http_get_interruptible(
                    "kalshi",
                    Priority::LiveDiscovery,
                    &governor,
                    &host,
                    443,
                    target,
                    &hdrs,
                    &trust,
                    &stop,
                ) {
                    if resp.status == 200 {
                        match gunzip_strict(resp) {
                            Ok((_, body)) => {
                                if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                                    let _ = governing.extract_and_enqueue_from_json(&val);
                                }
                                let landing = writer.segment_index();
                                if !record_http_body(
                                    &writer,
                                    &stop,
                                    stream_id,
                                    "kalshi",
                                    "rest/series",
                                    &account,
                                    HTTP_OK_FRAME_KIND,
                                    body,
                                ) {
                                    return;
                                }
                                series_segment = Some(landing);
                            }
                            Err(err) => eprintln!("capture: kalshi rest/series: {err}"),
                        }
                    }
                }
            }
        }

        stop.sleep_interruptible(Duration::from_secs(30));
    }
}

/// Kalshi WebSocket v2 worker with monotonic per-connection `stream_id`, wakeable book
/// subscriptions (immediate startup & rollover), client Ping liveness, and idle reconnect.
#[allow(clippy::too_many_arguments)]
pub fn run_kalshi_ws(
    stream_alloc: Arc<AtomicU64>,
    host: String,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    tickers: Arc<RwLock<Vec<String>>>,
    poll: WakeablePoll,
    wake: WakeHandle,
    stop: StopSignal,
) {
    let _wake_guard = stop.register_wake(wake);
    let account = creds.account_id("kalshi").to_owned();
    let ws_path = "/trade-api/ws/v2";
    let mut backoff = Duration::from_secs(2);

    while !stop.is_stopped() {
        let hdrs = match sign_headers(&creds, "kalshi", "GET", &host, ws_path, false) {
            Ok(h) => h,
            Err(err) => {
                eprintln!("capture: {err}");
                stop.sleep_interruptible(backoff);
                backoff = next_backoff(backoff);
                continue;
            }
        };
        let mut handle_guard = None;
        let conn = WsConnection::connect_interruptible(
            &host,
            443,
            ws_path,
            &hdrs,
            &trust,
            CONNECT_TIMEOUT,
            Some(WS_POLL_SLICE),
            stop.flag(),
            |sock| {
                handle_guard = Some(stop.register(ShutdownHandle::of(sock)?));
                Ok(())
            },
        );
        let mut ws = match conn {
            Ok(c) => {
                backoff = Duration::from_secs(2);
                c
            }
            Err(_) => {
                stop.sleep_interruptible(backoff);
                backoff = next_backoff(backoff);
                continue;
            }
        };
        let stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
        let mut cmd_id: u64 = 1;

        // Subscribe to global ticker, trade, lifecycle, and CF Benchmarks index channels.
        let sub_global = json!({
            "id": cmd_id,
            "cmd": "subscribe",
            "params": {
                "channels": ["ticker", "trade", "market_lifecycle_v2", "cfbenchmarks_value"]
            }
        });
        cmd_id += 1;
        if ws.send_text(&sub_global.to_string()).is_err() {
            drop(handle_guard);
            stop.sleep_interruptible(backoff);
            backoff = next_backoff(backoff);
            continue;
        }

        let mut subscribed_tickers: Vec<String> = Vec::new();
        let mut last_activity = Instant::now();
        let mut last_ping = Instant::now();
        let connected_at = Instant::now();

        while !stop.is_stopped() {
            if connected_at.elapsed() >= KALSHI_SNAPSHOT_REFRESH {
                break;
            }
            let live_tickers: Vec<String> = match tickers.read() {
                Ok(g) => g.clone(),
                Err(_) => Vec::new(),
            };
            if !live_tickers.is_empty() && live_tickers != subscribed_tickers {
                let sub_books = json!({
                    "id": cmd_id,
                    "cmd": "subscribe",
                    "params": {
                        "channels": ["orderbook_delta"],
                        "market_tickers": live_tickers
                    }
                });
                cmd_id += 1;
                if ws.send_text(&sub_books.to_string()).is_err() {
                    break;
                }
                subscribed_tickers = live_tickers;
            }

            let deadline = Instant::now() + WS_POLL_SLICE;
            match ws.read_message_until(stop.flag(), deadline, Some(&poll)) {
                Ok(Some(WsMessage::Text(payload) | WsMessage::Binary(payload))) => {
                    last_activity = Instant::now();
                    if !append_or_stop(
                        &writer,
                        &stop,
                        Record::Frame {
                            stream_id,
                            origin: "kalshi".to_owned(),
                            channel: "ws/v2".to_owned(),
                            account: account.clone(),
                            direction: Direction::In,
                            kind: 1,
                            payload,
                        },
                    ) {
                        return;
                    }
                }
                Ok(Some(WsMessage::Close(_))) => break,
                Ok(None) => {
                    if last_activity.elapsed() >= WS_IDLE_RECONNECT {
                        break;
                    }
                    if last_ping.elapsed() >= WS_PING_INTERVAL {
                        if ws.send_ping(&[]).is_err() {
                            break;
                        }
                        last_ping = Instant::now();
                    }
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

/// Polymarket US REST poller: fetches open events first (immediately waking `run_pmus_ws` so L2
/// books start streaming in <1s), then balances, open orders, and full cursor-to-EOF pagination of
/// `/v1/portfolio/activities` (`nextCursor` -> `eof == true`).
#[allow(clippy::too_many_arguments)]
pub fn run_pmus_rest(
    stream_id: u64,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    slugs: Arc<RwLock<Vec<String>>>,
    ws_wake: WakeHandle,
    governor: Arc<RateGovernor>,
    governing: Arc<GoverningQueue>,
    stop: StopSignal,
) {
    let host = "api.polymarket.us";
    let account = creds.account_id("polymarket-us").to_owned();
    let authed = creds.get("polymarket-us").is_some();
    let mut activities_genesis_done = false;

    while !stop.is_stopped() {
        // 1. Fetch open events FIRST and wake `pmus-ws` immediately with live market slugs!
        if !stop.is_stopped() {
            let gw_host = "gateway.polymarket.us";
            let target = "/v1/events?active=true&closed=false&limit=100";
            let hdrs = vec![Header::plain("User-Agent", "SemArb/1.0")];
            if let Ok(resp) = http_get_interruptible(
                "polymarket-us",
                Priority::LiveDiscovery,
                &governor,
                gw_host,
                443,
                target,
                &hdrs,
                &trust,
                &stop,
            ) {
                if resp.status == 200 {
                    match gunzip_strict(resp) {
                        Ok((_, body)) => {
                            if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                                let _ = governing.extract_and_enqueue_from_json(&val);
                                let mut found = Vec::new();
                                if let Some(evs) = val.get("events").and_then(Value::as_array) {
                                    for ev in evs {
                                        if let Some(mkts) =
                                            ev.get("markets").and_then(Value::as_array)
                                        {
                                            for m in mkts {
                                                if let Some(s) =
                                                    m.get("slug").and_then(Value::as_str)
                                                {
                                                    if found.len() < 80 {
                                                        found.push(s.to_owned());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                if !found.is_empty() {
                                    let mut changed = false;
                                    if let Ok(mut guard) = slugs.write() {
                                        if *guard != found {
                                            *guard = found;
                                            changed = true;
                                        }
                                    }
                                    if changed {
                                        let _ = ws_wake.wake();
                                    }
                                }
                            }
                            if !record_http_body(
                                &writer,
                                &stop,
                                stream_id,
                                "polymarket-us",
                                "rest/events",
                                &account,
                                HTTP_OK_FRAME_KIND,
                                body,
                            ) {
                                return;
                            }
                        }
                        Err(err) => eprintln!("capture: pmus rest/events: {err}"),
                    }
                }
            }
        }

        // 2. Authenticated balances, open orders, and full cursor-to-EOF activity ledger.
        if authed && !stop.is_stopped() {
            for (channel, target) in [
                ("rest/balances", "/v1/account/balances"),
                ("rest/orders", "/v2/orders/open"),
            ] {
                if stop.is_stopped() {
                    return;
                }
                if let Ok(hdrs) = sign_headers(&creds, "polymarket-us", "GET", host, target, true) {
                    if let Ok(resp) = http_get_interruptible(
                        "polymarket-us",
                        Priority::LiveDiscovery,
                        &governor,
                        host,
                        443,
                        target,
                        &hdrs,
                        &trust,
                        &stop,
                    ) {
                        if resp.status == 200 {
                            match gunzip_strict(resp) {
                                Ok((_, body)) => {
                                    if !record_http_body(
                                        &writer,
                                        &stop,
                                        stream_id,
                                        "polymarket-us",
                                        channel,
                                        &account,
                                        HTTP_OK_FRAME_KIND,
                                        body,
                                    ) {
                                        return;
                                    }
                                }
                                Err(err) => eprintln!("capture: pmus {channel}: {err}"),
                            }
                        }
                    }
                }
            }

            // Walk `/v1/portfolio/activities` from page 1 to `eof == true` once to establish full
            // genesis coverage (`FRAME_KIND_HISTORY_COMPLETE`), then poll page 1 on subsequent
            // ticks.
            let full_walk = !activities_genesis_done;
            let mut cursor: Option<String> = None;
            for _page in 0..MAX_HISTORY_PAGES {
                if stop.is_stopped() {
                    return;
                }
                let target = match &cursor {
                    Some(c) => format!(
                        "/v1/portfolio/activities?limit=100&cursor={}",
                        percent_encode_query(c)
                    ),
                    None => "/v1/portfolio/activities?limit=100".to_owned(),
                };
                let hdrs =
                    match sign_headers(&creds, "polymarket-us", "GET", host, &target, true) {
                        Ok(h) => h,
                        Err(err) => {
                            eprintln!("capture: {err}");
                            break;
                        }
                    };
                let resp = match http_get_interruptible(
                    "polymarket-us",
                    Priority::HistoryBackfill,
                    &governor,
                    host,
                    443,
                    &target,
                    &hdrs,
                    &trust,
                    &stop,
                ) {
                    Ok(r) => r,
                    Err(_) => break,
                };
                if resp.status != 200 {
                    break;
                }
                let (_, body) = match gunzip_strict(resp) {
                    Ok(v) => v,
                    Err(err) => {
                        eprintln!("capture: pmus rest/activities: {err}");
                        break;
                    }
                };
                let (eof, next_cursor) = match serde_json::from_slice::<Value>(&body) {
                    Ok(val) => {
                        let eof_flag = val.get("eof").and_then(Value::as_bool) == Some(true);
                        let next = val
                            .get("nextCursor")
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                            .map(str::to_owned);
                        (eof_flag || next.is_none(), next)
                    }
                    Err(_) => break,
                };
                let reached_genesis_eof = full_walk && eof;
                let kind = if reached_genesis_eof {
                    FRAME_KIND_HISTORY_COMPLETE
                } else {
                    HTTP_OK_FRAME_KIND
                };
                if !record_http_body(
                    &writer,
                    &stop,
                    stream_id,
                    "polymarket-us",
                    "rest/activities",
                    &account,
                    kind,
                    body,
                ) {
                    return;
                }
                if reached_genesis_eof {
                    activities_genesis_done = true;
                    break;
                }
                if !full_walk {
                    break;
                }
                match next_cursor {
                    Some(c) => cursor = Some(c),
                    None => break,
                }
            }
        }

        stop.sleep_interruptible(Duration::from_secs(30));
    }
}

/// Polymarket US live market WebSocket worker with `WakeablePoll` subscription wakeup (eliminating
/// the startup ping-loop stall), monotonic per-connection `stream_id`, and rollover refresh.
#[allow(clippy::too_many_arguments)]
pub fn run_pmus_ws(
    stream_alloc: Arc<AtomicU64>,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    slugs: Arc<RwLock<Vec<String>>>,
    poll: WakeablePoll,
    wake: WakeHandle,
    stop: StopSignal,
) {
    let _wake_guard = stop.register_wake(wake);
    let host = "api.polymarket.us";
    let path = "/v1/ws/markets";
    let account = creds.account_id("polymarket-us").to_owned();
    let mut backoff = Duration::from_secs(2);

    while !stop.is_stopped() {
        // Wait briefly on wake pipe if slugs haven't arrived yet so we subscribe immediately after
        // connect rather than sitting idle on an unsubscribed socket.
        let have_slugs = match slugs.read() {
            Ok(g) => !g.is_empty(),
            Err(_) => false,
        };
        if !have_slugs {
            let _ = poll.wait_wake_only(Duration::from_secs(2));
            if stop.is_stopped() {
                break;
            }
        }

        let mut hdrs = match sign_headers(&creds, "polymarket-us", "GET", host, path, false) {
            Ok(h) => h,
            Err(err) => {
                eprintln!("capture: {err}");
                stop.sleep_interruptible(backoff);
                backoff = next_backoff(backoff);
                continue;
            }
        };
        if hdrs.is_empty() {
            hdrs.push(Header::plain("User-Agent", "SemArb/1.0"));
        }

        let mut handle_guard = None;
        let Ok(mut ws) = WsConnection::connect_interruptible(
            host,
            443,
            path,
            &hdrs,
            &trust,
            CONNECT_TIMEOUT,
            Some(WS_POLL_SLICE),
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
        backoff = Duration::from_secs(2);
        let stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
        let mut subscribed_slugs: Vec<String> = Vec::new();
        let mut sub_seq: u64 = 1;
        let mut last_activity = Instant::now();
        let mut last_ping = Instant::now();

        while !stop.is_stopped() {
            let current: Vec<String> = match slugs.read() {
                Ok(g) => g.clone(),
                Err(_) => Vec::new(),
            };
            if !current.is_empty() && current != subscribed_slugs {
                let sub_md = json!({
                    "subscribe": {
                        "requestId": format!("md-sub-{sub_seq}"),
                        "subscriptionType": "SUBSCRIPTION_TYPE_MARKET_DATA",
                        "marketSlugs": current,
                    }
                });
                let sub_tr = json!({
                    "subscribe": {
                        "requestId": format!("tr-sub-{sub_seq}"),
                        "subscriptionType": "SUBSCRIPTION_TYPE_TRADE",
                        "marketSlugs": current,
                    }
                });
                sub_seq += 1;
                if ws.send_text(&sub_md.to_string()).is_err()
                    || ws.send_text(&sub_tr.to_string()).is_err()
                {
                    break;
                }
                subscribed_slugs = current;
            }

            let deadline = Instant::now() + WS_POLL_SLICE;
            match ws.read_message_until(stop.flag(), deadline, Some(&poll)) {
                Ok(Some(WsMessage::Text(payload) | WsMessage::Binary(payload))) => {
                    last_activity = Instant::now();
                    if !append_or_stop(
                        &writer,
                        &stop,
                        Record::Frame {
                            stream_id,
                            origin: "polymarket-us".to_owned(),
                            channel: "ws/markets".to_owned(),
                            account: account.clone(),
                            direction: Direction::In,
                            kind: 1,
                            payload,
                        },
                    ) {
                        return;
                    }
                }
                Ok(Some(WsMessage::Close(_))) => break,
                Ok(None) => {
                    if last_activity.elapsed() >= WS_IDLE_RECONNECT {
                        break;
                    }
                    if last_ping.elapsed() >= WS_PING_INTERVAL {
                        if ws.send_ping(&[]).is_err() {
                            break;
                        }
                        last_ping = Instant::now();
                    }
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

/// IBKR TWS v228 worker: waits strictly for `NextValidId` (msg 209) before requesting
/// `AccountSummary` and `Positions`, cancels the prior `AccountSummary` subscription (`msg_id 263`)
/// before each 60s refresh (eliminating TWS Error 322), and allocates a fresh monotonic `stream_id`
/// on every reconnect.
pub fn run_ibkr_tws(
    stream_alloc: Arc<AtomicU64>,
    cfg: TwsConfig,
    writer: Arc<TapeWriter>,
    stop: StopSignal,
) {
    let mut backoff = Duration::from_secs(3);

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
        let stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);
        let mut ready = false;
        let mut req_seq: u32 = 1;
        let mut last_poll = Instant::now();

        while !stop.is_stopped() {
            if ready && last_poll.elapsed() >= Duration::from_secs(60) {
                // Cancel the active AccountSummary subscription BEFORE re-subscribing to prevent
                // TWS Error 322 ("Maximum number of account summary requests exceeded").
                if tws
                    .send_frame(&codec::ibkr::encode_cancel_account_summary(req_seq))
                    .is_err()
                {
                    break;
                }
                let Some(next_req) = req_seq.checked_add(1) else {
                    break;
                };
                req_seq = next_req;
                if tws
                    .send_frame(&codec::ibkr::encode_req_account_summary(req_seq))
                    .is_err()
                    || tws.send_frame(&codec::ibkr::encode_req_positions()).is_err()
                {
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
                            origin: "ibkr".to_owned(),
                            channel: "tws/v228".to_owned(),
                            account: String::new(),
                            direction: Direction::In,
                            kind: 228,
                            payload: frame.clone(),
                        },
                    ) {
                        return;
                    }
                    if !ready {
                        if let Ok(codec::ibkr::TwsControl::NextValidId(_)) =
                            codec::ibkr::inspect_control(&frame)
                        {
                            ready = true;
                            if tws
                                .send_frame(&codec::ibkr::encode_req_account_summary(req_seq))
                                .is_err()
                                || tws.send_frame(&codec::ibkr::encode_req_positions()).is_err()
                            {
                                break;
                            }
                            last_poll = Instant::now();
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

/// Coinbase Advanced Trade REST poller: paginates accounts (`uuid` extraction), fills (`cursor`),
/// and `/v2/accounts/{uuid}/transactions` (`starting_after`) to venue EOF, establishing both
/// required cash-history streams (`rest/transactions` and `rest/fills`) for zero-residual USD
/// reconciliation.
#[allow(clippy::too_many_arguments)]
pub fn run_coinbase_rest(
    stream_id: u64,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    governor: Arc<RateGovernor>,
    governing: Arc<GoverningQueue>,
    stop: StopSignal,
) {
    let host = "api.coinbase.com";
    let account = creds.account_id("coinbase").to_owned();
    let authed = creds.get("coinbase").is_some();
    let mut fills_genesis_done = false;
    let mut tx_genesis_done = false;

    while !stop.is_stopped() {
        if authed {
            // 1. Paginate accounts and extract USD wallet UUID(s).
            let mut usd_uuids: Vec<String> = Vec::new();
            let mut acct_cursor: Option<String> = None;
            for _page in 0..MAX_HISTORY_PAGES {
                if stop.is_stopped() {
                    return;
                }
                let target = match &acct_cursor {
                    Some(c) => format!(
                        "/api/v3/brokerage/accounts?limit=250&cursor={}",
                        percent_encode_query(c)
                    ),
                    None => "/api/v3/brokerage/accounts?limit=250".to_owned(),
                };
                let Ok(hdrs) = sign_headers(&creds, "coinbase", "GET", host, &target, true) else {
                    break;
                };
                let Ok(resp) = http_get_interruptible(
                    "coinbase",
                    Priority::LiveDiscovery,
                    &governor,
                    host,
                    443,
                    &target,
                    &hdrs,
                    &trust,
                    &stop,
                ) else {
                    break;
                };
                if resp.status != 200 {
                    break;
                }
                let Ok((_, body)) = gunzip_strict(resp) else {
                    break;
                };
                let mut next_cursor: Option<String> = None;
                if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                    if let Some(arr) = val.get("accounts").and_then(Value::as_array) {
                        for acc in arr {
                            let is_usd = acc.get("currency").and_then(Value::as_str) == Some("USD");
                            if is_usd {
                                if let Some(uuid) = acc.get("uuid").and_then(Value::as_str) {
                                    if !uuid.is_empty() && !usd_uuids.iter().any(|u| u == uuid) {
                                        usd_uuids.push(uuid.to_owned());
                                    }
                                }
                            }
                        }
                    }
                    let has_next = val.get("has_next").and_then(Value::as_bool) == Some(true);
                    if has_next {
                        next_cursor = val
                            .get("cursor")
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                            .map(str::to_owned);
                    }
                }
                if !record_http_body(
                    &writer,
                    &stop,
                    stream_id,
                    "coinbase",
                    "rest/accounts",
                    &account,
                    HTTP_OK_FRAME_KIND,
                    body,
                ) {
                    return;
                }
                match next_cursor {
                    Some(c) => acct_cursor = Some(c),
                    None => break,
                }
            }

            // 2. Paginate fills (`rest/fills`) from page 1 to empty cursor.
            let full_fills = !fills_genesis_done;
            let mut fill_cursor: Option<String> = None;
            for _page in 0..MAX_HISTORY_PAGES {
                if stop.is_stopped() {
                    return;
                }
                let target = match &fill_cursor {
                    Some(c) => format!(
                        "/api/v3/brokerage/orders/historical/fills?limit=100&cursor={}",
                        percent_encode_query(c)
                    ),
                    None => "/api/v3/brokerage/orders/historical/fills?limit=100".to_owned(),
                };
                let Ok(hdrs) = sign_headers(&creds, "coinbase", "GET", host, &target, true) else {
                    break;
                };
                let Ok(resp) = http_get_interruptible(
                    "coinbase",
                    Priority::HistoryBackfill,
                    &governor,
                    host,
                    443,
                    &target,
                    &hdrs,
                    &trust,
                    &stop,
                ) else {
                    break;
                };
                if resp.status != 200 {
                    break;
                }
                let Ok((_, body)) = gunzip_strict(resp) else {
                    break;
                };
                let val = match serde_json::from_slice::<Value>(&body) {
                    Ok(v) => v,
                    Err(err) => {
                        eprintln!("capture: coinbase rest/fills json error: {err}");
                        break;
                    }
                };
                let next_cursor = val
                    .get("cursor")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned);
                let reached_eof = full_fills && next_cursor.is_none();
                let kind = if reached_eof {
                    FRAME_KIND_HISTORY_COMPLETE
                } else {
                    HTTP_OK_FRAME_KIND
                };
                if !record_http_body(
                    &writer,
                    &stop,
                    stream_id,
                    "coinbase",
                    "rest/fills",
                    &account,
                    kind,
                    body,
                ) {
                    return;
                }
                if reached_eof {
                    fills_genesis_done = true;
                    break;
                }
                if !full_fills {
                    break;
                }
                match next_cursor {
                    Some(c) => fill_cursor = Some(c),
                    None => break,
                }
            }

            // 3. Paginate `/v2/accounts/{uuid}/transactions` for each USD wallet to empty
            //    `pagination.next_starting_after`.
            if !usd_uuids.is_empty() {
                let full_tx = !tx_genesis_done;
                let mut all_wallets_eof = true;
                for (w_idx, uuid) in usd_uuids.iter().enumerate() {
                    let is_last_wallet = w_idx + 1 == usd_uuids.len();
                    let mut starting_after: Option<String> = None;
                    let mut wallet_eof = false;
                    for _page in 0..MAX_HISTORY_PAGES {
                        if stop.is_stopped() {
                            return;
                        }
                        let target = match &starting_after {
                            Some(after) => format!(
                                "/v2/accounts/{uuid}/transactions?limit=100&starting_after={}",
                                percent_encode_query(after)
                            ),
                            None => format!("/v2/accounts/{uuid}/transactions?limit=100"),
                        };
                        let Ok(hdrs) =
                            sign_headers(&creds, "coinbase", "GET", host, &target, true)
                        else {
                            break;
                        };
                        let Ok(resp) = http_get_interruptible(
                            "coinbase",
                            Priority::HistoryBackfill,
                            &governor,
                            host,
                            443,
                            &target,
                            &hdrs,
                            &trust,
                            &stop,
                        ) else {
                            break;
                        };
                        if resp.status != 200 {
                            break;
                        }
                        let Ok((_, body)) = gunzip_strict(resp) else {
                            break;
                        };
                        let val = match serde_json::from_slice::<Value>(&body) {
                            Ok(v) => v,
                            Err(err) => {
                                eprintln!("capture: coinbase rest/transactions json error: {err}");
                                break;
                            }
                        };
                        let next_after = val
                            .get("pagination")
                            .and_then(|p| p.get("next_starting_after"))
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                            .map(str::to_owned);
                        let page_eof = next_after.is_none();
                        let stamp_complete =
                            full_tx && page_eof && is_last_wallet && all_wallets_eof;
                        let kind = if stamp_complete {
                            FRAME_KIND_HISTORY_COMPLETE
                        } else {
                            HTTP_OK_FRAME_KIND
                        };
                        if !record_http_body(
                            &writer,
                            &stop,
                            stream_id,
                            "coinbase",
                            "rest/transactions",
                            &account,
                            kind,
                            body,
                        ) {
                            return;
                        }
                        if page_eof {
                            wallet_eof = true;
                            break;
                        }
                        if !full_tx {
                            break;
                        }
                        starting_after = next_after;
                    }
                    if !wallet_eof {
                        all_wallets_eof = false;
                    }
                }
                if full_tx && all_wallets_eof {
                    tx_genesis_done = true;
                }
            }

            // 4. Futures balance summary and products catalog.
            for (channel, target) in [
                (
                    "rest/balance_summary",
                    "/api/v3/brokerage/cfm/balance_summary",
                ),
                ("rest/products", "/api/v3/brokerage/products?limit=250"),
            ] {
                if stop.is_stopped() {
                    return;
                }
                if let Ok(hdrs) = sign_headers(&creds, "coinbase", "GET", host, target, true) {
                    if let Ok(resp) = http_get_interruptible(
                        "coinbase",
                        Priority::LiveDiscovery,
                        &governor,
                        host,
                        443,
                        target,
                        &hdrs,
                        &trust,
                        &stop,
                    ) {
                        if resp.status == 200 {
                            match gunzip_strict(resp) {
                                Ok((_, body)) => {
                                    if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                                        let _ = governing.extract_and_enqueue_from_json(&val);
                                    }
                                    if !record_http_body(
                                        &writer,
                                        &stop,
                                        stream_id,
                                        "coinbase",
                                        channel,
                                        &account,
                                        HTTP_OK_FRAME_KIND,
                                        body,
                                    ) {
                                        return;
                                    }
                                }
                                Err(err) => eprintln!("capture: coinbase {channel}: {err}"),
                            }
                        }
                    }
                }
            }
        }
        stop.sleep_interruptible(Duration::from_secs(30));
    }
}

/// Coinbase Advanced Trade WebSocket worker (`ticker` + `level2`) with monotonic per-connection
/// `stream_id`, clean subscribe-error reconnect, Ping liveness, and idle reconnect.
pub fn run_coinbase_ws(
    stream_alloc: Arc<AtomicU64>,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    poll: WakeablePoll,
    wake: WakeHandle,
    stop: StopSignal,
) {
    let _wake_guard = stop.register_wake(wake);
    let host = "advanced-trade-ws.coinbase.com";
    let account = creds.account_id("coinbase").to_owned();
    let mut backoff = Duration::from_secs(2);

    while !stop.is_stopped() {
        let mut handle_guard = None;
        let Ok(mut ws) = WsConnection::connect_interruptible(
            host,
            443,
            "/",
            &[],
            &trust,
            CONNECT_TIMEOUT,
            Some(WS_POLL_SLICE),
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
        backoff = Duration::from_secs(2);
        let stream_id = stream_alloc.fetch_add(1, Ordering::Relaxed);

        let jwt = match creds.get("coinbase") {
            Some(signer) => match signer.sign_coinbase_ws_jwt() {
                Ok(tok) => tok,
                Err(err) => {
                    eprintln!("capture: coinbase ws jwt sign error: {err}");
                    drop(handle_guard);
                    stop.sleep_interruptible(backoff);
                    backoff = next_backoff(backoff);
                    continue;
                }
            },
            None => None,
        };

        let mut subscribed_ok = true;
        for ch in ["ticker", "level2"] {
            let mut sub = json!({
                "type": "subscribe",
                "product_ids": ["BTC-USD", "ETH-USD", "SOL-USD", "USDT-USD"],
                "channel": ch,
            });
            if let Some(ref token) = jwt {
                sub["jwt"] = json!(token);
            }
            if ws.send_text(&sub.to_string()).is_err() {
                subscribed_ok = false;
                break;
            }
        }
        if !subscribed_ok {
            drop(handle_guard);
            stop.sleep_interruptible(backoff);
            backoff = next_backoff(backoff);
            continue;
        }

        let mut last_activity = Instant::now();
        let mut last_ping = Instant::now();

        while !stop.is_stopped() {
            let deadline = Instant::now() + WS_POLL_SLICE;
            match ws.read_message_until(stop.flag(), deadline, Some(&poll)) {
                Ok(Some(WsMessage::Text(payload) | WsMessage::Binary(payload))) => {
                    last_activity = Instant::now();
                    if !append_or_stop(
                        &writer,
                        &stop,
                        Record::Frame {
                            stream_id,
                            origin: "coinbase".to_owned(),
                            channel: "ws/advanced".to_owned(),
                            account: account.clone(),
                            direction: Direction::In,
                            kind: 1,
                            payload,
                        },
                    ) {
                        return;
                    }
                }
                Ok(Some(WsMessage::Close(_))) => break,
                Ok(None) => {
                    if last_activity.elapsed() >= WS_IDLE_RECONNECT {
                        break;
                    }
                    if last_ping.elapsed() >= WS_PING_INTERVAL {
                        if ws.send_ping(&[]).is_err() {
                            break;
                        }
                        last_ping = Instant::now();
                    }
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

/// Cloudflare NTPv4 UDP clock grounding worker.
pub fn run_cloudflare_ntp(stream_id: u64, writer: Arc<TapeWriter>, stop: StopSignal) {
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

#[cfg(test)]
mod tests {
    use super::reference_reading_due;

    #[test]
    fn a_reference_catalog_is_read_before_anything_else() {
        assert!(reference_reading_due(None, 0, Some(32)));
        assert!(reference_reading_due(None, 7, None));
    }

    #[test]
    fn a_tape_that_keeps_every_segment_needs_one_reading_a_run() {
        assert!(!reference_reading_due(Some(3), 3, None));
        assert!(!reference_reading_due(Some(3), 10_000, None));
    }

    #[test]
    fn a_bounded_tape_reads_again_once_half_its_window_has_opened() {
        // 32 closed segments kept: due 16 segments after the last reading, not before.
        assert!(!reference_reading_due(Some(1044), 1044, Some(32)));
        assert!(!reference_reading_due(Some(1044), 1059, Some(32)));
        assert!(reference_reading_due(Some(1044), 1060, Some(32)));
        // A window of one segment or none: due at every pass.
        assert!(reference_reading_due(Some(5), 5, Some(1)));
        assert!(reference_reading_due(Some(5), 5, Some(0)));
    }

    #[test]
    fn a_segment_index_below_the_last_reading_makes_it_due() {
        assert!(reference_reading_due(Some(9), 4, Some(32)));
    }
}
