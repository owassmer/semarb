//! Immediate, event-driven governing-artifact acquisition worker (`B1` / `D1`).
//!
//! Whenever a listing, event, series, or governing document declares or references an external
//! governing URL (`contract_terms_url`, `rules_url`, etc.), the URL is enqueued into
//! [`GoverningQueue`] and this isolated worker wakes immediately via [`WakeablePoll`] — never
//! blocking L2 orderbook or order-boundary hot paths — acquires a [`Priority::GoverningFetch`]
//! permit from the shared [`RateGovernor`], fetches the immutable artifact over TLS, verifies its
//! SHA-256 content digest, parses HTTP `ETag` / `Last-Modified` / `Content-Type`, and persists the
//! original bytes in the tape's content-addressed blob archive before committing a permanent
//! provenance header (`origin = "issuer"`, `channel = "http/governing"`) to the unpruned `ledger_*`
//! tape store. Replay verifies the archived bytes against that recorded digest and length.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use serde_json::{json, Value};
use tape::blob::digest_hex;
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::TapeWriter;
use wire::http1::{HttpConnection, Response};
use wire::poll::{WakeHandle, WakeablePoll};
use wire::sign::Header;
use wire::tls::{ShutdownHandle, TrustStore};

use crate::governor::{Priority, RateGovernor};
use crate::StopSignal;

const FETCH_TIMEOUT: Duration = Duration::from_secs(15);
const MAX_REDIRECTS: usize = 5;

/// Thread-safe deduplicated FIFO queue of governing URLs awaiting immediate acquisition.
pub struct GoverningQueue {
    inner: Mutex<QueueInner>,
    wake: WakeHandle,
}

struct QueueInner {
    pending: VecDeque<String>,
    seen: BTreeSet<String>,
}

impl GoverningQueue {
    pub fn new(wake: WakeHandle) -> Self {
        Self {
            inner: Mutex::new(QueueInner {
                pending: VecDeque::new(),
                seen: BTreeSet::new(),
            }),
            wake,
        }
    }

    /// Enqueue `url` for immediate fetch if it is a valid `https://` URL and has not already been
    /// queued in this run. Wakes the fetcher immediately on insertion.
    pub fn enqueue_url(&self, url: &str) -> bool {
        let trimmed = url.trim();
        if parse_https_url(trimmed).is_none() {
            return false;
        }
        let inserted = {
            let mut guard = self.inner.lock().expect("governing queue mutex");
            if guard.seen.insert(trimmed.to_owned()) {
                guard.pending.push_back(trimmed.to_owned());
                true
            } else {
                false
            }
        };
        if inserted {
            let _ = self.wake.wake();
        }
        inserted
    }

    /// Force-enqueue `url` even if previously fetched (used when checking for an issuer amendment).
    pub fn recheck_url(&self, url: &str) -> bool {
        let trimmed = url.trim();
        if parse_https_url(trimmed).is_none() {
            return false;
        }
        {
            let mut guard = self.inner.lock().expect("governing queue mutex");
            guard.seen.insert(trimmed.to_owned());
            guard.pending.push_back(trimmed.to_owned());
        }
        let _ = self.wake.wake();
        true
    }

    /// Enqueue every `https://` governing source URL declared in canonical decoded [`view::Event`]s
    /// (`Event::ListingDeclared` / `Event::AgreementTerms` `ParamValue::Source` with registry
    /// `b"url"`). Guaranteeing 100% bijection with `View`'s `GoverningSourceUnfetched` obligations
    /// across every venue, REST endpoint, and WebSocket listing announcement.
    pub fn enqueue_from_events(&self, events: &[view::Event]) -> usize {
        let mut added = 0usize;
        for ev in events {
            let params = match ev {
                view::Event::ListingDeclared { params, .. }
                | view::Event::AgreementTerms { params, .. } => params.as_slice(),
                view::Event::VenueTermDeclared(_)
                | view::Event::BookSnapshot { .. }
                | view::Event::BookUpdates { .. }
                | view::Event::TradePrint { .. }
                | view::Event::RfqSignal { .. }
                | view::Event::Determination { .. }
                | view::Event::SettlementFinalized { .. }
                | view::Event::StreamTick { .. }
                | view::Event::OfficialRelease { .. }
                | view::Event::LifecycleSignal { .. }
                | view::Event::ClockReading { .. }
                | view::Event::BalanceAttested { .. }
                | view::Event::PositionAttested { .. }
                | view::Event::CashPosting { .. }
                | view::Event::HistoryWindow { .. }
                | view::Event::OrderState { .. }
                | view::Event::Fill { .. }
                | view::Event::SourceServed { .. }
                | view::Event::SourceUnavailable { .. }
                | view::Event::Maintenance { .. }
                | view::Event::WordStated { .. }
                | view::Event::OrderSubmitted { .. }
                | view::Event::OrderDispatched { .. }
                | view::Event::ForecastIssued { .. }
                | view::Event::AccountEvidence { .. }
                | view::Event::PositionEvidence { .. } => continue,
            };
            for p in params {
                if let exact::schema::ParamValue::Source { source } = &p.value {
                    if source.id().registry() == b"url" {
                        if let Ok(url) = std::str::from_utf8(source.id().code()) {
                            if self.enqueue_url(url) {
                                added += 1;
                            }
                        }
                    }
                }
            }
        }
        added
    }

    /// Walk any venue JSON payload (events, markets, series, listings) and immediately enqueue
    /// every declared governing URL field.
    pub fn extract_and_enqueue_from_json(&self, val: &Value) -> usize {
        let mut urls = Vec::new();
        collect_governing_urls(val, &mut urls);
        let mut added = 0usize;
        for u in urls {
            if self.enqueue_url(&u) {
                added += 1;
            }
        }
        added
    }

    fn pop_next(&self) -> Option<String> {
        let mut guard = self.inner.lock().expect("governing queue mutex");
        guard.pending.pop_front()
    }

    /// Count of URLs currently queued and not yet popped.
    pub fn pending_len(&self) -> usize {
        let guard = self.inner.lock().expect("governing queue mutex");
        guard.pending.len()
    }
}

fn collect_governing_urls(val: &Value, out: &mut Vec<String>) {
    match val {
        Value::Object(map) => {
            for (k, v) in map {
                if matches!(
                    k.as_str(),
                    "contract_terms_url"
                        | "contractTermsUrl"
                        | "contract_url"
                        | "contractUrl"
                        | "rules_url"
                        | "rulesUrl"
                        | "rulebook_url"
                        | "rulebookUrl"
                        | "settlement_source_url"
                        | "methodology_url"
                        | "terms_url"
                ) {
                    if let Some(s) = v.as_str() {
                        if !s.is_empty() {
                            out.push(s.to_owned());
                        }
                    }
                } else {
                    collect_governing_urls(v, out);
                }
            }
        }
        Value::Array(arr) => {
            for item in arr {
                collect_governing_urls(item, out);
            }
        }
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
    }
}

/// Parsed HTTPS endpoint `(host, port, request_target)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedHttpsUrl {
    pub host: String,
    pub port: u16,
    pub target: String,
}

/// Parse an `https://host[:port][/path[?query]]` URL strictly by URI grammar separators.
pub fn parse_https_url(raw: &str) -> Option<ParsedHttpsUrl> {
    let (scheme, rest) = raw.split_once("://")?;
    if scheme != "https" || rest.is_empty() {
        return None;
    }
    let (authority, target) = match rest.split_once('/') {
        Some((a, tail)) => (a, format!("/{tail}")),
        None => (rest, "/".to_owned()),
    };
    if authority.is_empty() {
        return None;
    }
    let (host, port) = match authority.rsplit_once(':') {
        Some((h, p_str)) if !h.is_empty() => match p_str.parse::<u16>() {
            Ok(p) if p > 0 => (h.to_owned(), p),
            _ => return None,
        },
        _ => (authority.to_owned(), 443),
    };
    Some(ParsedHttpsUrl { host, port, target })
}

fn gunzip_strict_body(resp: &Response) -> Result<Vec<u8>, String> {
    let is_gzip = match resp.header("Content-Encoding") {
        Some(v) => v.eq_ignore_ascii_case("gzip"),
        None => false,
    };
    if is_gzip {
        codec::gzip::decode_gzip(&resp.body).map_err(|e| format!("gzip: {e}"))
    } else {
        Ok(resp.body.clone())
    }
}

/// Parse an RFC 7231 IMF-fixdate (`"Wed, 09 Dec 2026 12:00:00 GMT"`) into Unix nanoseconds.
pub fn parse_http_date_unix_ns(raw: &str) -> Option<u64> {
    let parts: Vec<&str> = raw.split_whitespace().collect();
    if parts.len() != 6 || parts[5] != "GMT" {
        return None;
    }
    let day: i64 = match parts[1].parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    let month: i64 = match parts[2] {
        "Jan" => 1,
        "Feb" => 2,
        "Mar" => 3,
        "Apr" => 4,
        "May" => 5,
        "Jun" => 6,
        "Jul" => 7,
        "Aug" => 8,
        "Sep" => 9,
        "Oct" => 10,
        "Nov" => 11,
        "Dec" => 12,
        _ => return None,
    };
    let year: i64 = match parts[3].parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    let time_parts: Vec<&str> = parts[4].split(':').collect();
    if time_parts.len() != 3 {
        return None;
    }
    let hour: i64 = match time_parts[0].parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    let minute: i64 = match time_parts[1].parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    let second: i64 = match time_parts[2].parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    if !(1..=31).contains(&day)
        || !(0..=23).contains(&hour)
        || !(0..=59).contains(&minute)
        || !(0..=60).contains(&second)
    {
        return None;
    }
    // Howard Hinnant civil-from-days inverse (exact Gregorian calendar to Unix epoch days).
    let y = if month <= 2 { year - 1 } else { year };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400);
    let m_adj = if month > 2 { month - 3 } else { month + 9 };
    let doy = (153 * m_adj + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days_since_epoch = era * 146_097 + doe - 719_468;
    let secs = days_since_epoch * 86_400 + hour * 3_600 + minute * 60 + second;
    let secs_u64 = match u64::try_from(secs) {
        Ok(v) => v,
        Err(_) => return None,
    };
    secs_u64.checked_mul(1_000_000_000)
}

/// Fetch one governing artifact URL (following up to `MAX_REDIRECTS` HTTPS redirects under
/// `governor`), atomically persist its immutable bytes into `writer.blob_store()`, and commit a
/// compact SHA-256 provenance header (`origin = "issuer"`, `channel = "http/governing"`) onto the
/// permanent `ledger_*` store.
pub fn fetch_and_record_governing_url(
    stream_id: u64,
    source_url: &str,
    writer: &TapeWriter,
    governor: &RateGovernor,
    trust: &TrustStore,
    stop: &StopSignal,
) -> Result<(), String> {
    let mut pool = BTreeMap::new();
    fetch_and_record_governing_url_pooled(
        stream_id, source_url, writer, governor, trust, &mut pool, stop,
    )
}

fn fetch_and_record_governing_url_pooled(
    stream_id: u64,
    source_url: &str,
    writer: &TapeWriter,
    governor: &RateGovernor,
    trust: &TrustStore,
    pool: &mut BTreeMap<(String, u16), HttpConnection>,
    stop: &StopSignal,
) -> Result<(), String> {
    let mut current_url = source_url.to_owned();
    let hdrs = vec![
        Header::plain("User-Agent", "SemArb/1.0"),
        Header::plain("Accept-Encoding", "gzip"),
    ];
    for _hop in 0..=MAX_REDIRECTS {
        if stop.is_stopped() {
            return Err("stopped".to_owned());
        }
        let parsed = parse_https_url(&current_url)
            .ok_or_else(|| format!("unsupported governing url {current_url:?}"))?;
        governor
            .acquire("issuer", Priority::GoverningFetch, stop, None)
            .map_err(|_| "governor_aborted".to_owned())?;

        let host_key = (parsed.host.clone(), parsed.port);
        let mut pooled = match pool.remove(&host_key) {
            Some(mut c) => {
                if c.is_reusable() && c.check_idle_alive() {
                    Some(c)
                } else {
                    None
                }
            }
            None => None,
        };
        let resp = loop {
            let was_pooled = pooled.is_some();
            let mut handle_guard = None;
            let mut conn = match pooled.take() {
                Some(c) => {
                    if let Ok(sh) = c.shutdown_handle() {
                        handle_guard = Some(stop.register(sh));
                    }
                    c
                }
                None => HttpConnection::connect_interruptible(
                    &parsed.host,
                    parsed.port,
                    trust,
                    FETCH_TIMEOUT,
                    Some(FETCH_TIMEOUT),
                    stop.flag(),
                    |sock| {
                        handle_guard = Some(stop.register(ShutdownHandle::of(sock)?));
                        Ok(())
                    },
                )
                .map_err(|e| format!("connect {}:{}: {e}", parsed.host, parsed.port))?,
            };
            match conn.request("GET", &parsed.target, &hdrs, None, stop.flag()) {
                Ok(resp) => {
                    drop(handle_guard);
                    if conn.is_reusable() && pool.len() < 32 {
                        pool.insert(host_key.clone(), conn);
                    }
                    break resp;
                }
                Err(_) if was_pooled && !stop.is_stopped() => {
                    drop(handle_guard);
                    continue;
                }
                Err(e) => {
                    drop(handle_guard);
                    return Err(format!("GET {current_url}: {e}"));
                }
            }
        };
        governor.observe_response("issuer", &resp);

        if matches!(resp.status, 301 | 302 | 303 | 307 | 308) {
            if let Some(loc) = resp.header("Location") {
                if parse_https_url(loc).is_some() {
                    current_url = loc.to_owned();
                    continue;
                } else if loc.as_bytes().first() == Some(&b'/') {
                    current_url = format!("https://{}:{}{}", parsed.host, parsed.port, loc);
                    continue;
                }
            }
            return Err(format!(
                "redirect without valid https Location on {current_url}"
            ));
        }

        let observed_unix_ns = clock::now().wall_ns;
        if resp.status == 404 || resp.status == 410 {
            let envelope = json!({
                "source_url": source_url,
                "final_url": current_url,
                "status": resp.status,
                "detail": format!("HTTP {}", resp.status),
                "observed_unix_ns": observed_unix_ns,
            })
            .to_string()
            .into_bytes();
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id,
                        origin: "issuer".to_owned(),
                        channel: "http/governing".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: resp.status,
                        payload: envelope,
                    },
                    StorageClass::Permanent,
                )
                .map_err(|e| format!("tape write error: {e}"))?;
            return Ok(());
        }

        if resp.status != 200 {
            return Err(format!("HTTP {} for {current_url}", resp.status));
        }

        let body = gunzip_strict_body(&resp)?;
        let body_len = u64::try_from(body.len())
            .map_err(|_| format!("governing body length exceeds u64 for {current_url}"))?;
        // Persist immutable content-addressed blob atomically (fsync + rename) BEFORE recording
        // its SHA-256 header onto permanent `ledger_*.zst`.
        let digest = writer
            .blob_store()
            .put(&body)
            .map_err(|e| format!("blob store put for {current_url}: {e}"))?;
        let etag = resp.header("ETag").map(str::to_owned);
        let content_type = resp.header("Content-Type").map(str::to_owned);
        let published_unix_ns = resp
            .header("Last-Modified")
            .and_then(parse_http_date_unix_ns);

        let mut obj = serde_json::Map::new();
        obj.insert("source_url".to_owned(), json!(source_url));
        obj.insert("final_url".to_owned(), json!(current_url));
        obj.insert("status".to_owned(), json!(200u16));
        obj.insert("sha256_hex".to_owned(), json!(digest_hex(&digest)));
        obj.insert("body_len".to_owned(), json!(body_len));
        obj.insert("observed_unix_ns".to_owned(), json!(observed_unix_ns));
        if let Some(tag) = etag {
            obj.insert("etag".to_owned(), json!(tag));
        }
        if let Some(ct) = content_type {
            obj.insert("content_type".to_owned(), json!(ct));
        }
        if let Some(pub_ns) = published_unix_ns {
            obj.insert("published_unix_ns".to_owned(), json!(pub_ns));
        }

        let payload = Value::Object(obj).to_string().into_bytes();
        writer
            .append_with_class(
                Record::Frame {
                    stream_id,
                    origin: "issuer".to_owned(),
                    channel: "http/governing".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload,
                },
                StorageClass::Permanent,
            )
            .map_err(|e| format!("tape write error: {e}"))?;
        return Ok(());
    }
    Err(format!("too many redirects fetching {source_url}"))
}

/// Isolated background worker draining [`GoverningQueue`] immediately on wake using persistent
/// per-host TLS 1.3 keep-alive connections.
#[allow(clippy::too_many_arguments)]
pub fn run_governing_fetcher(
    stream_id: u64,
    queue: Arc<GoverningQueue>,
    writer: Arc<TapeWriter>,
    governor: Arc<RateGovernor>,
    trust: Arc<TrustStore>,
    poll: WakeablePoll,
    wake: WakeHandle,
    stop: StopSignal,
) {
    let _wake_guard = stop.register_wake(wake);
    let mut pool: BTreeMap<(String, u16), HttpConnection> = BTreeMap::new();
    while !stop.is_stopped() {
        while let Some(url) = queue.pop_next() {
            if stop.is_stopped() {
                return;
            }
            if let Err(err) = fetch_and_record_governing_url_pooled(
                stream_id, &url, &writer, &governor, &trust, &mut pool, &stop,
            ) {
                if err == "stopped" || stop.is_stopped() {
                    return;
                }
                eprintln!("capture: governing fetch {url}: {err}");
            }
        }
        let _ = poll.wait_wake_only(Duration::from_millis(250));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread;

    use exact::name::{Agreement, Quantity, Scoped, Source};
    use exact::schema::{Param, ParamValue};
    use intake::Fold;
    use rcgen::generate_simple_self_signed;
    use rustls::pki_types::PrivateKeyDer;
    use rustls::{ServerConfig, ServerConnection, StreamOwned};
    use tape::store::{TapeConfig, TapeReader};
    use view::{Event, SourceResolution, Stamp};

    #[test]
    fn http_date_parser_matches_rfc7231_exact_nanos() {
        // 2026-12-09 12:00:00 UTC = 1796817600 seconds
        assert_eq!(
            parse_http_date_unix_ns("Wed, 09 Dec 2026 12:00:00 GMT"),
            Some(1_796_817_600_000_000_000)
        );
        // 2026-12-10 12:00:00 UTC = 1796904000 seconds
        assert_eq!(
            parse_http_date_unix_ns("Thu, 10 Dec 2026 12:00:00 GMT"),
            Some(1_796_904_000_000_000_000)
        );
        assert_eq!(parse_http_date_unix_ns("invalid"), None);
    }

    #[test]
    fn governing_worker_fetches_verifies_sha256_closes_obligation_and_handles_ordered_amendment_and_404(
    ) {
        let cert = generate_simple_self_signed(vec!["localhost".to_owned()]).expect("rcgen");
        let cert_der = cert.cert.der().to_vec();
        let key_der = PrivateKeyDer::Pkcs8(cert.signing_key.serialize_der().into());
        let server_cfg = Arc::new(
            ServerConfig::builder()
                .with_no_client_auth()
                .with_single_cert(vec![cert.cert.der().clone()], key_der)
                .expect("server tls"),
        );
        let trust = Arc::new(TrustStore::from_der_roots(&[cert_der]).expect("trust"));

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let port = listener.local_addr().expect("addr").port();
        let req_count = Arc::new(AtomicUsize::new(0));
        let req_count_srv = Arc::clone(&req_count);

        let srv = thread::spawn(move || {
            for _ in 0..3 {
                let (tcp, _) = listener.accept().expect("accept");
                let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
                let mut tls = StreamOwned::new(conn, tcp);
                let mut buf = [0u8; 4096];
                let n = tls.read(&mut buf).expect("read req");
                let req_str = String::from_utf8_lossy(&buf[..n]);
                let req_path = req_str
                    .lines()
                    .next()
                    .and_then(|line| line.split_whitespace().nth(1))
                    .expect("http request target");
                let idx = req_count_srv.fetch_add(1, Ordering::SeqCst);
                let resp = if req_path == "/missing.pdf" {
                    "HTTP/1.1 404 Not Found\r\nContent-Length: 9\r\nConnection: close\r\n\r\nnot found".to_owned()
                } else if idx == 0 {
                    let body = "Kalshi CPI Official Rulebook v1";
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nETag: \"v1\"\r\nLast-Modified: Wed, 09 Dec 2026 12:00:00 GMT\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    )
                } else {
                    let body = "Kalshi CPI Official Rulebook v2 Amended";
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nETag: \"v2\"\r\nLast-Modified: Thu, 10 Dec 2026 12:00:00 GMT\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    )
                };
                tls.write_all(resp.as_bytes()).expect("write resp");
                tls.flush().expect("flush");
            }
        });

        let dir = std::env::temp_dir().join(format!(
            "semarb-gov-test-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let writer = Arc::new(TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open tape"));
        let gov = Arc::new(RateGovernor::new());
        let stop = StopSignal::new();
        let (poll, wake) = WakeablePoll::new().expect("wake pipe");
        let queue = Arc::new(GoverningQueue::new(wake.clone()));

        let url_ok = format!("https://localhost:{port}/rules/kxcpi.pdf");
        let url_404 = format!("https://localhost:{port}/missing.pdf");

        let w_bg = Arc::clone(&writer);
        let q_bg = Arc::clone(&queue);
        let g_bg = Arc::clone(&gov);
        let t_bg = Arc::clone(&trust);
        let s_bg = stop.clone();
        let worker = thread::spawn(move || {
            run_governing_fetcher(99, q_bg, w_bg, g_bg, t_bg, poll, wake, s_bg);
        });

        // 1. Trigger via venue JSON extraction (simulating Kalshi series declaration).
        let series_json = json!({
            "series": [{
                "ticker": "KXCPI",
                "contract_terms_url": url_ok,
            }]
        });
        assert_eq!(queue.extract_and_enqueue_from_json(&series_json), 1);
        // Wait until first fetch commits to tape.
        for _ in 0..80 {
            if writer.next_seq().0 >= 1 {
                break;
            }
            thread::sleep(Duration::from_millis(20));
        }
        assert_eq!(writer.next_seq().0, 1);

        // 2. Trigger ordered issuer amendment recheck (v2 with newer Last-Modified) + 404 URL.
        assert!(queue.recheck_url(&url_ok));
        assert!(queue.enqueue_url(&url_404));
        for _ in 0..80 {
            if writer.next_seq().0 >= 3 {
                break;
            }
            thread::sleep(Duration::from_millis(20));
        }
        stop.trigger("done");
        worker.join().expect("join worker");
        srv.join().expect("join srv");
        writer.close("test_done").expect("close");

        // Fold tape into View with its attached BlobStore and verify:
        // 1. ledger_*.zst headers carry NO `body_b64` and stay compact (<512 B);
        // 2. 0 unfetched governing sources, 0 missing bodies, 0 normative conflicts, 2 ordered
        //    revisions with v2 active and exact bytes verified in BlobStore;
        // 3. Adversarial controls: replay without BlobStore reports missing body; deleting the
        //    blob file reports missing body; flipping 1 bit in the blob fails SHA-256 verification.
        let mut reader = TapeReader::open(&dir).expect("open reader");
        let blobs = reader.blob_store();
        let mut fold = Fold::with_blob_store(blobs.clone());
        let mkt = Agreement::of(Scoped::of(b"kalshi market", b"KXCPI-26DEC"));
        let src_ok = Source::of(Scoped::of(b"url", url_ok.as_bytes()));
        let src_404 = Source::of(Scoped::of(b"url", url_404.as_bytes()));
        let listing_ev = Event::ListingDeclared {
            listing: mkt.clone(),
            constituting_source: src_ok.clone(),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"quantity", b"contract_terms_url")),
                value: ParamValue::Source {
                    source: src_ok.clone(),
                },
            }],
            legs: Vec::new(),
        };
        fold.view_mut().apply(
            0,
            Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            &listing_ev,
        );
        // Before replaying fetched governing records, obligation is explicitly identified.
        assert_eq!(
            fold.view()
                .acquisition_gap_summary()
                .governing_sources_unfetched,
            1
        );

        let mut envelopes = Vec::new();
        while let Some(env) = reader.read_next().expect("read") {
            if let Record::Frame {
                origin, payload, ..
            } = &env.record
            {
                if origin == "issuer" {
                    assert!(
                        payload.len() < 512,
                        "ledger governing header must stay compact, got {} bytes",
                        payload.len()
                    );
                    let hdr: Value = serde_json::from_slice(payload).expect("governing json hdr");
                    assert!(
                        hdr.get("body_b64").is_none(),
                        "ledger governing header must not embed inline body_b64"
                    );
                    if hdr.get("status").and_then(Value::as_u64) == Some(200) {
                        assert!(hdr.get("sha256_hex").and_then(Value::as_str).is_some());
                        assert!(hdr.get("body_len").and_then(Value::as_u64).is_some());
                    }
                }
            }
            let out = fold.take(&env);
            assert!(
                out.decode_error.is_none(),
                "decode error: {:?}",
                out.decode_error
            );
            envelopes.push(env);
        }

        let gaps = fold.view().acquisition_gap_summary();
        assert_eq!(gaps.governing_sources_unfetched, 0);
        assert_eq!(gaps.governing_bodies_missing, 0);
        assert_eq!(gaps.normative_conflicts, 0);
        assert!(matches!(
            fold.view().source_resolution(&src_ok),
            SourceResolution::Active {
                has_body: true,
                revision_count: 2,
                ..
            }
        ));
        let lineage = fold.view().source_lineage(&src_ok).expect("lineage");
        let active = lineage.active().expect("active");
        let active_version = active.version.clone();
        let active_cut = active.observed_cut;
        let revision_cuts: Vec<u64> = lineage
            .revisions
            .iter()
            .map(|revision| revision.observed_cut)
            .collect();
        assert!(active.body_stored);
        let mut active_sha = [0u8; 32];
        active_sha.copy_from_slice(active.version.digest.bytes());
        assert_eq!(
            active
                .body
                .as_ref()
                .map(view::RetainedSourceDocument::bytes),
            Some(b"Kalshi CPI Official Rulebook v2 Amended".as_slice())
        );
        assert_eq!(
            blobs.get_verified(&active_sha).expect("verified v2 blob"),
            b"Kalshi CPI Official Rulebook v2 Amended"
        );
        assert!(matches!(
            fold.view().source_resolution(&src_404),
            SourceResolution::Unavailable {
                status_code: 404,
                ..
            }
        ));

        let assert_unavailable_replay =
            |mut replay: Fold, expected_failure_cuts: &[u64], retained_revisions: usize| {
                replay.view_mut().apply(
                    0,
                    Stamp {
                        wall_ns: 1,
                        monotonic_ns: 1,
                    },
                    &listing_ev,
                );
                let mut failure_cuts = Vec::new();
                for env in &envelopes {
                    let out = replay.take(env);
                    if let Some(error) = out.decode_error {
                        assert_eq!(error.origin, "issuer");
                        assert_eq!(error.channel, "http/governing");
                        let (kind, detail) = error
                            .detail
                            .split_once(':')
                            .expect("body failure diagnostic");
                        assert_eq!(kind, "governing body unavailable");
                        assert!(!detail.trim().is_empty());
                        failure_cuts.push(out.cut);
                    }
                }
                assert_eq!(failure_cuts, expected_failure_cuts);
                assert_eq!(
                    replay
                        .view()
                        .acquisition_gap_summary()
                        .governing_bodies_missing,
                    1
                );
                assert!(matches!(
                    replay.view().source_resolution(&src_ok),
                    SourceResolution::Active {
                        version,
                        has_body: false,
                        revision_count: 2,
                        ..
                    } if version == active_version
                ));
                assert!(!replay.view().has_retained_source(&active_version));
                let replay_lineage = replay.view().source_lineage(&src_ok).expect("lineage");
                assert_eq!(
                    replay_lineage
                        .revisions
                        .iter()
                        .filter(|revision| revision.has_body())
                        .count(),
                    retained_revisions
                );
            };

        // Adversarial control 1: neither header can supply its body without the tape archive.
        assert_unavailable_replay(Fold::new(), &revision_cuts, 0);

        // Adversarial control 2: 1-bit corruption in blob file (same length) MUST fail SHA-256.
        let blob_path = blobs.path_for(&active_sha);
        let mut corrupted = std::fs::read(&blob_path).expect("read blob");
        corrupted[0] ^= 0x01;
        std::fs::write(&blob_path, &corrupted).expect("corrupt blob");
        let err = blobs
            .get_verified(&active_sha)
            .expect_err("corrupted blob must fail SHA-256 verification");
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
        // The healthy v1 remains available, but cannot replace the recorded v2 amendment.
        assert_unavailable_replay(Fold::with_blob_store(blobs.clone()), &[active_cut], 1);

        // Adversarial control 3: deleting the blob file makes Fold fail closed on body_missing.
        std::fs::remove_file(&blob_path).expect("delete blob");
        assert_unavailable_replay(Fold::with_blob_store(blobs), &[active_cut], 1);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
