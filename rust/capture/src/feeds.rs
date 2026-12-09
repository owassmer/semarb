//! Stateless per-venue and primary-source capture workers writing directly to `TapeWriter`.
//!
//! Every live socket registers its `ShutdownHandle` with `StopSignal` via an RAII `HandleGuard`
//! so shutdown aborts any active read in milliseconds without leaking handles across reconnects.

use std::io;
use std::sync::{Arc, RwLock};
use std::time::{Duration, Instant};

use serde_json::{json, Value};
use tape::record::{Direction, Record};
use tape::store::TapeWriter;
use wire::credentials::Credentials;
use wire::http1::{HttpConnection, Response};
use wire::ntp;
use wire::sign::Header;
use wire::tls::TrustStore;
use wire::tws::TwsConnection;
use wire::ws::{WsConnection, WsMessage};

use crate::{StopSignal, TwsConfig};

const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
const READ_TIMEOUT: Duration = Duration::from_secs(15);

fn maybe_gunzip(resp: Response) -> Vec<u8> {
    let is_gzip = resp
        .header("content-encoding")
        .is_some_and(|v| v.eq_ignore_ascii_case("gzip"));
    if is_gzip {
        if let Ok(plain) = codec::gzip::decode_gzip(&resp.body) {
            return plain;
        }
    }
    resp.body
}

fn http_get(
    host: &str,
    port: u16,
    target: &str,
    headers: &[Header],
    trust: &TrustStore,
    stop: &StopSignal,
) -> io::Result<Response> {
    let mut conn = HttpConnection::connect(host, port, trust, CONNECT_TIMEOUT, Some(READ_TIMEOUT))?;
    let _guard = stop.register(conn.shutdown_handle()?);
    conn.request("GET", target, headers, None, stop.flag())
}

fn record_http(
    writer: &TapeWriter,
    stream_id: u64,
    origin: &str,
    channel: &str,
    account: &str,
    resp: Response,
) {
    let kind = resp.status;
    let payload = maybe_gunzip(resp);
    let _ = writer.append(Record::Frame {
        stream_id,
        origin: origin.to_owned(),
        channel: channel.to_owned(),
        account: account.to_owned(),
        direction: Direction::In,
        kind,
        payload,
    });
}

fn sign_or_empty(
    creds: &Credentials,
    origin: &str,
    method: &str,
    host: &str,
    target: &str,
) -> Vec<Header> {
    let path_only = match target.split_once('?') {
        Some((p, _)) => p,
        None => target,
    };
    if let Some(signer) = creds.get(origin) {
        if let Ok(headers) = signer.sign_request(method, host, path_only) {
            return headers;
        }
    }
    Vec::new()
}

/// Kalshi REST poller: authenticated balance/fills/settlements/orders + open events & series.
pub fn run_kalshi_rest(
    stream_id: u64,
    host: String,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    tickers: Arc<RwLock<Vec<String>>>,
    stop: StopSignal,
) {
    let account = creds.account_id("kalshi").to_owned();
    let authed = creds.get("kalshi").is_some();
    let mut series_fetched = false;

    while !stop.is_stopped() {
        // 1. Authenticated portfolio snapshot
        if authed {
            for (channel, target) in [
                ("rest/balance", "/trade-api/v2/portfolio/balance"),
                ("rest/orders", "/trade-api/v2/portfolio/orders?limit=200"),
                ("rest/fills", "/trade-api/v2/portfolio/fills?limit=200"),
                (
                    "rest/settlements",
                    "/trade-api/v2/portfolio/settlements?limit=200",
                ),
            ] {
                if stop.is_stopped() {
                    return;
                }
                let hdrs = sign_or_empty(&creds, "kalshi", "GET", &host, target);
                if let Ok(resp) = http_get(&host, 443, target, &hdrs, &trust, &stop) {
                    if resp.status == 200 {
                        record_http(&writer, stream_id, "kalshi", channel, &account, resp);
                    }
                }
            }
        }

        // 2. Open events with nested markets (populates live ticker set for WS orderbook_delta)
        if !stop.is_stopped() {
            let target = "/trade-api/v2/events?status=open&with_nested_markets=true&limit=200";
            let hdrs = sign_or_empty(&creds, "kalshi", "GET", &host, target);
            if let Ok(resp) = http_get(&host, 443, target, &hdrs, &trust, &stop) {
                if resp.status == 200 {
                    let body = maybe_gunzip(resp);
                    if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                        let mut found = Vec::new();
                        if let Some(evs) = val.get("events").and_then(Value::as_array) {
                            for ev in evs {
                                if let Some(mkts) = ev.get("markets").and_then(Value::as_array) {
                                    for m in mkts {
                                        if let Some(t) = m.get("ticker").and_then(Value::as_str) {
                                            if found.len() < 120 {
                                                found.push(t.to_owned());
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if !found.is_empty() {
                            if let Ok(mut guard) = tickers.write() {
                                *guard = found;
                            }
                        }
                    }
                    let _ = writer.append(Record::Frame {
                        stream_id,
                        origin: "kalshi".to_owned(),
                        channel: "rest/events".to_owned(),
                        account: account.clone(),
                        direction: Direction::In,
                        kind: 200,
                        payload: body,
                    });
                }
            }
        }

        // 3. Series catalog (governing contract_terms_url + fee_type), fetched once per run
        if !series_fetched && !stop.is_stopped() {
            let target = "/trade-api/v2/series";
            let hdrs = sign_or_empty(&creds, "kalshi", "GET", &host, target);
            if let Ok(resp) = http_get(&host, 443, target, &hdrs, &trust, &stop) {
                if resp.status == 200 {
                    record_http(&writer, stream_id, "kalshi", "rest/series", &account, resp);
                    series_fetched = true;
                }
            }
        }

        stop.sleep_interruptible(Duration::from_secs(30));
    }
}

/// Kalshi WebSocket v2 worker (can be spawned on multiple hosts simultaneously for dual-socket dedup).
pub fn run_kalshi_ws(
    stream_id: u64,
    host: String,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    tickers: Arc<RwLock<Vec<String>>>,
    stop: StopSignal,
) {
    let account = creds.account_id("kalshi").to_owned();
    let ws_path = "/trade-api/ws/v2";

    while !stop.is_stopped() {
        let hdrs = sign_or_empty(&creds, "kalshi", "GET", &host, ws_path);
        let conn = WsConnection::connect(
            &host,
            443,
            ws_path,
            &hdrs,
            &trust,
            CONNECT_TIMEOUT,
            Some(READ_TIMEOUT),
        );
        let mut ws = match conn {
            Ok(c) => c,
            Err(_) => {
                stop.sleep_interruptible(Duration::from_secs(3));
                continue;
            }
        };
        let _guard = match ws.shutdown_handle() {
            Ok(h) => Some(stop.register(h)),
            Err(_) => None,
        };

        // Subscribe to global ticker, trade, lifecycle, and CF Benchmarks index channels.
        let sub_global = json!({
            "id": 1,
            "cmd": "subscribe",
            "params": {
                "channels": ["ticker", "trade", "market_lifecycle_v2", "cfbenchmarks_value"]
            }
        });
        if ws.send_text(&sub_global.to_string()).is_err() {
            stop.sleep_interruptible(Duration::from_secs(2));
            continue;
        }
        let mut subscribed_books = false;

        while !stop.is_stopped() {
            if !subscribed_books {
                let live_tickers: Vec<String> = match tickers.read() {
                    Ok(g) => g.clone(),
                    Err(_) => Vec::new(),
                };
                if !live_tickers.is_empty() {
                    let sub_books = json!({
                        "id": 2,
                        "cmd": "subscribe",
                        "params": {
                            "channels": ["orderbook_delta"],
                            "market_tickers": live_tickers
                        }
                    });
                    if ws.send_text(&sub_books.to_string()).is_ok() {
                        subscribed_books = true;
                    }
                }
            }
            match ws.read_message(stop.flag()) {
                Ok(WsMessage::Text(payload) | WsMessage::Binary(payload)) => {
                    let _ = writer.append(Record::Frame {
                        stream_id,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: account.clone(),
                        direction: Direction::In,
                        kind: 1,
                        payload,
                    });
                }
                Ok(WsMessage::Close(_)) => break,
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
        if !stop.is_stopped() {
            stop.sleep_interruptible(Duration::from_secs(2));
        }
    }
}

/// Polymarket US REST poller: authenticated balances/orders/activities + open events.
pub fn run_pmus_rest(
    stream_id: u64,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    slugs: Arc<RwLock<Vec<String>>>,
    stop: StopSignal,
) {
    let host = "api.polymarket.us";
    let account = creds.account_id("polymarket-us").to_owned();
    let authed = creds.get("polymarket-us").is_some();

    while !stop.is_stopped() {
        if authed {
            for (channel, target) in [
                ("rest/balances", "/v1/account/balances"),
                ("rest/orders", "/v2/orders/open"),
                ("rest/activities", "/v1/portfolio/activities?limit=100"),
            ] {
                if stop.is_stopped() {
                    return;
                }
                let hdrs = sign_or_empty(&creds, "polymarket-us", "GET", host, target);
                if let Ok(resp) = http_get(host, 443, target, &hdrs, &trust, &stop) {
                    if resp.status == 200 {
                        record_http(&writer, stream_id, "polymarket-us", channel, &account, resp);
                    }
                }
            }
        }

        if !stop.is_stopped() {
            let gw_host = "gateway.polymarket.us";
            let target = "/v1/events?active=true&closed=false&limit=100";
            let hdrs = vec![Header::plain("User-Agent", "SemArb/1.0")];
            if let Ok(resp) = http_get(gw_host, 443, target, &hdrs, &trust, &stop) {
                if resp.status == 200 {
                    let body = maybe_gunzip(resp);
                    if let Ok(val) = serde_json::from_slice::<Value>(&body) {
                        let mut found = Vec::new();
                        if let Some(evs) = val.get("events").and_then(Value::as_array) {
                            for ev in evs {
                                if let Some(mkts) = ev.get("markets").and_then(Value::as_array) {
                                    for m in mkts {
                                        if let Some(s) = m.get("slug").and_then(Value::as_str) {
                                            if found.len() < 80 {
                                                found.push(s.to_owned());
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if !found.is_empty() {
                            if let Ok(mut guard) = slugs.write() {
                                *guard = found;
                            }
                        }
                    }
                    let _ = writer.append(Record::Frame {
                        stream_id,
                        origin: "polymarket-us".to_owned(),
                        channel: "rest/events".to_owned(),
                        account: account.clone(),
                        direction: Direction::In,
                        kind: 200,
                        payload: body,
                    });
                }
            }
        }

        stop.sleep_interruptible(Duration::from_secs(30));
    }
}

/// Polymarket US live market WebSocket worker.
pub fn run_pmus_ws(
    stream_id: u64,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    slugs: Arc<RwLock<Vec<String>>>,
    stop: StopSignal,
) {
    let host = "api.polymarket.us";
    let path = "/v1/ws/markets";
    let account = creds.account_id("polymarket-us").to_owned();

    while !stop.is_stopped() {
        let mut hdrs = sign_or_empty(&creds, "polymarket-us", "GET", host, path);
        if hdrs.is_empty() {
            hdrs.push(Header::plain("User-Agent", "SemArb/1.0"));
        }
        let Ok(mut ws) = WsConnection::connect(
            host,
            443,
            path,
            &hdrs,
            &trust,
            CONNECT_TIMEOUT,
            Some(READ_TIMEOUT),
        ) else {
            stop.sleep_interruptible(Duration::from_secs(5));
            continue;
        };
        let _guard = match ws.shutdown_handle() {
            Ok(h) => Some(stop.register(h)),
            Err(_) => None,
        };
        let mut subscribed = false;

        while !stop.is_stopped() {
            if !subscribed {
                let current: Vec<String> = match slugs.read() {
                    Ok(g) => g.clone(),
                    Err(_) => Vec::new(),
                };
                if !current.is_empty() {
                    let sub_md = json!({
                        "subscribe": {
                            "requestId": "md-sub-1",
                            "subscriptionType": "SUBSCRIPTION_TYPE_MARKET_DATA",
                            "marketSlugs": current,
                        }
                    });
                    let sub_tr = json!({
                        "subscribe": {
                            "requestId": "tr-sub-1",
                            "subscriptionType": "SUBSCRIPTION_TYPE_TRADE",
                            "marketSlugs": current,
                        }
                    });
                    if ws.send_text(&sub_md.to_string()).is_ok()
                        && ws.send_text(&sub_tr.to_string()).is_ok()
                    {
                        subscribed = true;
                    }
                }
            }
            match ws.read_message(stop.flag()) {
                Ok(WsMessage::Text(payload) | WsMessage::Binary(payload)) => {
                    let _ = writer.append(Record::Frame {
                        stream_id,
                        origin: "polymarket-us".to_owned(),
                        channel: "ws/markets".to_owned(),
                        account: account.clone(),
                        direction: Direction::In,
                        kind: 1,
                        payload,
                    });
                }
                Ok(WsMessage::Close(_)) => break,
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
        if !stop.is_stopped() {
            stop.sleep_interruptible(Duration::from_secs(3));
        }
    }
}

/// IBKR TWS v228 worker: waits strictly for `NextValidId` (msg 209) before requesting
/// `AccountSummary` and `Positions`, recording every wire frame directly to tape.
pub fn run_ibkr_tws(
    stream_id: u64,
    cfg: TwsConfig,
    writer: Arc<TapeWriter>,
    stop: StopSignal,
) {
    while !stop.is_stopped() {
        let Ok(mut tws) = TwsConnection::connect(
            &cfg.addr,
            &cfg.versions,
            cfg.minimum,
            cfg.client_id,
            CONNECT_TIMEOUT,
            Some(READ_TIMEOUT),
        ) else {
            stop.sleep_interruptible(Duration::from_secs(5));
            continue;
        };
        let _guard = match tws.shutdown_handle() {
            Ok(h) => Some(stop.register(h)),
            Err(_) => None,
        };
        let mut ready = false;
        let mut req_seq: u32 = 1;
        let mut last_poll = Instant::now();

        while !stop.is_stopped() {
            if ready && last_poll.elapsed() >= Duration::from_secs(60) {
                req_seq += 1;
                let _ = tws.send_frame(&codec::ibkr::encode_req_account_summary(req_seq));
                let _ = tws.send_frame(&codec::ibkr::encode_req_positions());
                last_poll = Instant::now();
            }
            match tws.read_frame(stop.flag()) {
                Ok(frame) => {
                    let _ = writer.append(Record::Frame {
                        stream_id,
                        origin: "ibkr".to_owned(),
                        channel: "tws/v228".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 228,
                        payload: frame.clone(),
                    });
                    if !ready {
                        if let Ok(codec::ibkr::TwsControl::NextValidId(_)) =
                            codec::ibkr::inspect_control(&frame)
                        {
                            ready = true;
                            let _ = tws.send_frame(&codec::ibkr::encode_req_account_summary(req_seq));
                            let _ = tws.send_frame(&codec::ibkr::encode_req_positions());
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
        if !stop.is_stopped() {
            stop.sleep_interruptible(Duration::from_secs(5));
        }
    }
}

/// Coinbase Advanced Trade REST poller.
pub fn run_coinbase_rest(
    stream_id: u64,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    stop: StopSignal,
) {
    let host = "api.coinbase.com";
    let account = creds.account_id("coinbase").to_owned();
    let authed = creds.get("coinbase").is_some();

    while !stop.is_stopped() {
        if authed {
            for (channel, target) in [
                ("rest/accounts", "/api/v3/brokerage/accounts?limit=250"),
                (
                    "rest/fills",
                    "/api/v3/brokerage/orders/historical/fills?limit=100",
                ),
                (
                    "rest/balance_summary",
                    "/api/v3/brokerage/cfm/balance_summary",
                ),
                ("rest/products", "/api/v3/brokerage/products?limit=250"),
            ] {
                if stop.is_stopped() {
                    return;
                }
                let hdrs = sign_or_empty(&creds, "coinbase", "GET", host, target);
                if let Ok(resp) = http_get(host, 443, target, &hdrs, &trust, &stop) {
                    if resp.status == 200 {
                        record_http(&writer, stream_id, "coinbase", channel, &account, resp);
                    }
                }
            }
        }
        stop.sleep_interruptible(Duration::from_secs(30));
    }
}

/// Coinbase Advanced Trade WebSocket worker (`ticker` + `level2`).
pub fn run_coinbase_ws(
    stream_id: u64,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    stop: StopSignal,
) {
    let host = "advanced-trade-ws.coinbase.com";
    let account = creds.account_id("coinbase").to_owned();

    while !stop.is_stopped() {
        let Ok(mut ws) = WsConnection::connect(
            host,
            443,
            "/",
            &[],
            &trust,
            CONNECT_TIMEOUT,
            Some(READ_TIMEOUT),
        ) else {
            stop.sleep_interruptible(Duration::from_secs(5));
            continue;
        };
        let _guard = match ws.shutdown_handle() {
            Ok(h) => Some(stop.register(h)),
            Err(_) => None,
        };
        let mut jwt: Option<String> = None;
        if let Some(signer) = creds.get("coinbase") {
            if let Ok(token) = signer.sign_coinbase_ws_jwt() {
                jwt = token;
            }
        }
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
                break;
            }
        }

        while !stop.is_stopped() {
            match ws.read_message(stop.flag()) {
                Ok(WsMessage::Text(payload) | WsMessage::Binary(payload)) => {
                    let _ = writer.append(Record::Frame {
                        stream_id,
                        origin: "coinbase".to_owned(),
                        channel: "ws/advanced".to_owned(),
                        account: account.clone(),
                        direction: Direction::In,
                        kind: 1,
                        payload,
                    });
                }
                Ok(WsMessage::Close(_)) => break,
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
        if !stop.is_stopped() {
            stop.sleep_interruptible(Duration::from_secs(3));
        }
    }
}

/// Cloudflare NTPv4 UDP clock grounding worker.
pub fn run_cloudflare_ntp(stream_id: u64, writer: Arc<TapeWriter>, stop: StopSignal) {
    while !stop.is_stopped() {
        if let Ok(reading) = ntp::query("time.cloudflare.com:123", Duration::from_secs(3)) {
            let _ = writer.append(Record::Frame {
                stream_id,
                origin: "cloudflare_ntp".to_owned(),
                channel: "ntp/v4".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 4,
                payload: reading.raw_reply.to_vec(),
            });
        }
        stop.sleep_interruptible(Duration::from_secs(30));
    }
}
