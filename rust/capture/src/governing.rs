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
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

use serde_json::{json, Value};
use tape::blob::{digest_hex, sha256_bytes, BlobStore};
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::TapeWriter;
use view::{GoverningRootKind, GoverningRootSpec};
use wire::http1::{HttpConnection, Response};
use wire::poll::{WakeHandle, WakeablePoll};
use wire::sign::Header;
use wire::tls::{ShutdownHandle, TrustStore};

use crate::governor::{Priority, RateGovernor};
use crate::StopSignal;

const FETCH_TIMEOUT: Duration = Duration::from_secs(15);
const MAX_REDIRECTS: usize = 5;
const MAX_RATE_LIMIT_RETRIES: usize = 6;
const DETAIL_REFRESH_NS: u64 = 6 * 3_600 * 1_000_000_000;
const URL_CACHE_FILENAME: &str = "governing_url_cache.jsonl";

/// One queued governing-artifact fetch job carrying optional referring-page provenance (`D1`) and
/// shared host-wide rate-governor origin (`B3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoverningFetchJob {
    pub url: String,
    pub referred_by_url: Option<String>,
    pub referred_by_sha256_hex: Option<String>,
    pub governor_origin: Option<String>,
    pub force_recheck: bool,
}

/// Verified local resumption metadata for one previously fetched governing URL.
///
/// Strictly a local performance/dedup cache verified against [`BlobStore::verify_blob`] on every
/// lookup — never an authority. If a blob is missing or wrong-sized on disk, lookup returns `None`
/// and the worker re-fetches immediately.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedUrlEntry {
    pub sha256: [u8; 32],
    pub sha256_hex: String,
    pub body_len: u64,
    pub content_hash_hex: String,
    pub etag: Option<String>,
    pub last_modified: Option<String>,
    pub content_type: Option<String>,
    pub last_checked_unix_ns: u64,
    // Only a successful receipt on this writer can authorize local reuse.
    recorded_final_url: Option<String>,
}

// The fetcher needs only the edition metadata. Keep the reverse edges here
// so adding one citation never copies all previous references to a document.
struct CachedSource {
    edition: CachedUrlEntry,
    referrers: BTreeSet<(String, String)>,
}

/// Thread-safe, `BlobStore`-verified URL cache persisted alongside `<blob_dir>` so restarts resume
/// cleanly without re-downloading thousands of verified immutable blobs while mutable HTML pages
/// still re-validate via HTTP Conditional GET (`If-None-Match` / `If-Modified-Since`).
pub struct GoverningUrlCache {
    path: PathBuf,
    entries: Mutex<BTreeMap<String, CachedSource>>,
}

fn decode_hex_32(hex: &str) -> Option<[u8; 32]> {
    let b = hex.as_bytes();
    if b.len() != 64 {
        return None;
    }
    let nibble = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    };
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = nibble(b[i * 2])?;
        let lo = nibble(b[i * 2 + 1])?;
        *slot = (hi << 4) | lo;
    }
    Some(out)
}

impl GoverningUrlCache {
    /// Load cached URL metadata from `<blob_dir>/governing_url_cache.jsonl`, retaining ONLY
    /// entries whose blob file currently exists in `blobs` with exact `body_len`.
    pub fn load(blobs: &BlobStore) -> Self {
        let path = blobs.root().join(URL_CACHE_FILENAME);
        let mut map: BTreeMap<String, CachedSource> = BTreeMap::new();
        if let Ok(raw) = fs::read_to_string(&path) {
            for line in raw.lines() {
                if line.is_empty() {
                    continue;
                }
                let Ok(v) = serde_json::from_str::<Value>(line) else {
                    continue;
                };
                if let Some(url) = v.get("unavailable").and_then(Value::as_str) {
                    map.remove(url);
                    continue;
                }
                let (
                    Some(url),
                    Some(sha_hex),
                    Some(body_len),
                    Some(content_hash_hex),
                    Some(last_checked_unix_ns),
                ) = (
                    v.get("url").and_then(Value::as_str),
                    v.get("sha256_hex").and_then(Value::as_str),
                    v.get("body_len").and_then(Value::as_u64),
                    v.get("content_hash_hex").and_then(Value::as_str),
                    v.get("last_checked_unix_ns").and_then(Value::as_u64),
                ) else {
                    continue;
                };
                let Some(sha256) = decode_hex_32(sha_hex) else {
                    continue;
                };
                let etag = v.get("etag").and_then(Value::as_str).map(str::to_owned);
                let last_modified = v
                    .get("last_modified")
                    .and_then(Value::as_str)
                    .map(str::to_owned);
                let content_type = v
                    .get("content_type")
                    .and_then(Value::as_str)
                    .map(str::to_owned);
                map.insert(
                    url.to_owned(),
                    CachedSource {
                        edition: CachedUrlEntry {
                            sha256,
                            sha256_hex: sha_hex.to_owned(),
                            body_len,
                            content_hash_hex: content_hash_hex.to_owned(),
                            etag,
                            last_modified,
                            content_type,
                            last_checked_unix_ns,
                            recorded_final_url: None,
                        },
                        referrers: BTreeSet::new(),
                    },
                );
            }
        }
        // Select the latest edition before checking storage. A missing current body
        // must never resurrect a superseded edition on restart.
        map.retain(|_, entry| blobs.has_blob(&entry.edition.sha256, Some(entry.edition.body_len)));
        Self {
            path,
            entries: Mutex::new(map),
        }
    }

    /// Verify outside the cache lock so unrelated issuers can progress during disk I/O.
    pub fn get_verified(&self, url: &str, blobs: &BlobStore) -> Option<CachedUrlEntry> {
        let entry = self.entries.lock().expect("url cache mutex").get(url)?.edition.clone();
        match blobs.verify_blob(&entry.sha256, Some(entry.body_len)) {
            Ok(_) => Some(entry),
            Err(error) => {
                eprintln!("capture: refetching {url} after blob verification failed: {error}");
                None
            }
        }
    }

    /// Record/update a verified entry in memory and append one compact line to disk.
    #[allow(clippy::too_many_arguments)]
    pub fn record(
        &self,
        url: &str,
        final_url: &str,
        sha256: [u8; 32],
        body_len: u64,
        content_hash_hex: String,
        etag: Option<String>,
        last_modified: Option<String>,
        content_type: Option<String>,
        last_checked_unix_ns: u64,
        referred_by: Option<(&str, &str)>,
    ) {
        let sha_hex = digest_hex(&sha256);
        let mut guard = self.entries.lock().expect("url cache mutex");
        let mut referrers = match guard.remove(url) {
            Some(prev) if prev.edition.sha256 == sha256 => prev.referrers,
            Some(_) | None => BTreeSet::new(),
        };
        if let Some((ru, rs)) = referred_by {
            referrers.insert((ru.to_owned(), rs.to_owned()));
        }
        guard.insert(
            url.to_owned(),
            CachedSource {
                edition: CachedUrlEntry {
                    sha256,
                    sha256_hex: sha_hex.clone(),
                    body_len,
                    content_hash_hex: content_hash_hex.clone(),
                    etag: etag.clone(),
                    last_modified: last_modified.clone(),
                    content_type: content_type.clone(),
                    last_checked_unix_ns,
                    recorded_final_url: Some(final_url.to_owned()),
                },
                referrers,
            },
        );

        let mut obj = serde_json::Map::new();
        obj.insert("url".to_owned(), json!(url));
        obj.insert("sha256_hex".to_owned(), json!(sha_hex));
        obj.insert("body_len".to_owned(), json!(body_len));
        obj.insert("content_hash_hex".to_owned(), json!(content_hash_hex));
        obj.insert("last_checked_unix_ns".to_owned(), json!(last_checked_unix_ns));
        if let Some(tag) = etag {
            obj.insert("etag".to_owned(), json!(tag));
        }
        if let Some(lm) = last_modified {
            obj.insert("last_modified".to_owned(), json!(lm));
        }
        if let Some(ct) = content_type {
            obj.insert("content_type".to_owned(), json!(ct));
        }
        if let Some((ru, rs)) = referred_by {
            obj.insert("referred_by_url".to_owned(), json!(ru));
            obj.insert("referred_by_sha256_hex".to_owned(), json!(rs));
        }
        if let Some(parent) = self.path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        // Hold the mutex across a single atomic `write_all` buffer so concurrent governing root
        // threads and `governing-fetcher` NEVER interleave JSON lines on disk.
        let mut line = Value::Object(obj).to_string();
        line.push('\n');
        if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(&self.path) {
            let _ = f.write_all(line.as_bytes());
        }
        drop(guard);
    }

    fn unavailable(&self, url: &str) -> Result<(), String> {
        let mut entries = self.entries.lock().expect("url cache mutex");
        if entries.remove(url).is_some() {
            let mut file = OpenOptions::new().create(true).append(true).open(&self.path)
                .map_err(|e| format!("open governing cache: {e}"))?;
            writeln!(file, "{}", json!({"unavailable": url}))
                .map_err(|e| format!("invalidate governing cache: {e}"))?;
        }
        Ok(())
    }


}

/// Thread-safe deduplicated FIFO queue of governing URLs awaiting immediate acquisition.
pub struct GoverningQueue {
    inner: Mutex<QueueInner>,
    wake: WakeHandle,
}

struct QueueInner {
    pending: VecDeque<GoverningFetchJob>,
    // One deadline per URL, independent of how many parents name it.
    refresh: BTreeMap<(u128, String), Option<String>>,
    scheduled: BTreeSet<String>,
    // Each edition of a referring document supplies its own evidence edge.
    seen: BTreeSet<(String, Option<String>, Option<String>)>,
}

impl GoverningQueue {
    pub fn new(wake: WakeHandle) -> Self {
        Self {
            inner: Mutex::new(QueueInner {
                pending: VecDeque::new(),
                refresh: BTreeMap::new(),
                scheduled: BTreeSet::new(),
                seen: BTreeSet::new(),
            }),
            wake,
        }
    }

    /// Enqueue `url` for immediate fetch if it is a valid `https://` URL and has not already been
    /// queued in this run. Wakes the fetcher immediately on insertion.
    pub fn enqueue_url(&self, url: &str) -> bool {
        self.enqueue_url_with_referrer(url, None, None)
    }

    /// Enqueue `url` alongside its referring page's URL and verified SHA-256 hex digest (`D1`).
    pub fn enqueue_url_with_referrer(
        &self,
        url: &str,
        referred_by_url: Option<&str>,
        referred_by_sha256_hex: Option<&str>,
    ) -> bool {
        self.enqueue_url_with_provenance(url, referred_by_url, referred_by_sha256_hex, None)
    }

    /// Enqueue `url` with referring-page provenance (`D1`) and explicit shared rate-governor
    /// origin (`B3`) so root crawlers and attachment downloads share one host-wide quota budget.
    pub fn enqueue_url_with_provenance(
        &self,
        url: &str,
        referred_by_url: Option<&str>,
        referred_by_sha256_hex: Option<&str>,
        governor_origin: Option<&str>,
    ) -> bool {
        let trimmed = url.trim();
        if parse_https_url(trimmed).is_none() {
            return false;
        }
        let ref_key = referred_by_url.map(str::to_owned);
        let inserted = {
            let mut guard = self.inner.lock().expect("governing queue mutex");
            let revision = referred_by_sha256_hex.map(str::to_owned);
            if guard.seen.insert((trimmed.to_owned(), ref_key.clone(), revision.clone())) {
                guard.pending.push_back(GoverningFetchJob {
                    url: trimmed.to_owned(),
                    referred_by_url: ref_key,
                    referred_by_sha256_hex: revision,
                    governor_origin: governor_origin.map(str::to_owned),
                    force_recheck: false,
                });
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
            guard.seen.insert((trimmed.to_owned(), None, None));
            guard.pending.push_back(GoverningFetchJob {
                url: trimmed.to_owned(),
                referred_by_url: None,
                referred_by_sha256_hex: None,
                governor_origin: None,
                force_recheck: true,
            });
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
                | view::Event::AccountTerms { .. }
                | view::Event::AccountLifecycle { .. }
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
                | view::Event::OrderState { .. }
                | view::Event::Fill { .. }
                | view::Event::SourceServed { .. }
                | view::Event::AccountSourceServed { .. }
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

    fn schedule(&self, job: &GoverningFetchJob, checked: u64) {
        let mut guard = self.inner.lock().expect("governing queue mutex");
        if guard.scheduled.insert(job.url.clone()) {
            let due = u128::from(checked) + u128::from(DETAIL_REFRESH_NS);
            guard.refresh.insert((due, job.url.clone()), job.governor_origin.clone());
        }
    }

    fn pop_next(&self) -> Option<GoverningFetchJob> {
        self.pop_at(clock::now().wall_ns)
    }

    fn pop_at(&self, now: u64) -> Option<GoverningFetchJob> {
        let mut guard = self.inner.lock().expect("governing queue mutex");
        while guard.refresh.first_key_value().is_some_and(|((due, _), _)| *due <= u128::from(now)) {
            let ((_, url), governor_origin) = guard.refresh.pop_first()?;
            guard.scheduled.remove(&url);
            guard.pending.push_back(GoverningFetchJob {
                url,
                governor_origin,
                referred_by_url: None,
                referred_by_sha256_hex: None,
                force_recheck: true,
            });
        }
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

fn has_prefix_bytes(haystack: &[u8], prefix: &[u8]) -> bool {
    match haystack.get(..prefix.len()) {
        Some(head) => head == prefix,
        None => false,
    }
}

fn has_ascii_suffix_ci(haystack: &str, suffix: &str) -> bool {
    let hb = haystack.as_bytes();
    let sb = suffix.as_bytes();
    match hb.len().checked_sub(sb.len()) {
        Some(start) => match hb.get(start..) {
            Some(tail) => tail.eq_ignore_ascii_case(sb),
            None => false,
        },
        None => false,
    }
}

fn host_allowed(parsed: &ParsedHttpsUrl, allowed_hosts: &[String]) -> bool {
    let authority = if parsed.port == 443 {
        parsed.host.clone()
    } else {
        format!("{}:{}", parsed.host, parsed.port)
    };
    allowed_hosts
        .iter()
        .any(|h| parsed.host.eq_ignore_ascii_case(h) || authority.eq_ignore_ascii_case(h))
}

fn path_allowed(target: &str, allowed_path_prefixes: &[String]) -> bool {
    let path = match target.split_once('?') {
        Some((p, _)) => p,
        None => target,
    };
    allowed_path_prefixes
        .iter()
        .any(|pfx| has_prefix_bytes(path.as_bytes(), pfx.as_bytes()))
}

fn target_path_without_query(target: &str) -> &str {
    match target.split_once('?') {
        Some((p, _)) => p,
        None => target,
    }
}

/// Extract an ascending numeric pagination key (`?page=N`, `?p=N`, `?offset=N`) from a same-path
/// horizontal pagination link so reverse-chronological indexes walk monotonically `0 -> 1 -> 2 ...`
/// (newest filings first) without jumping to `rel="last"`.
fn extract_pagination_sort_key(target: &str) -> u64 {
    let Some((_, qs)) = target.split_once('?') else {
        return 0;
    };
    for pair in qs.split('&') {
        if let Some((k, v)) = pair.split_once('=') {
            if matches!(k, "page" | "p" | "offset") {
                if let Ok(n) = v.parse::<u64>() {
                    return n;
                }
            }
        }
    }
    u64::MAX
}

fn sleep_interruptible(total_ms: u128, stop: &StopSignal) {
    let mut remaining = total_ms;
    while remaining > 0 && !stop.is_stopped() {
        let step: u64 = if remaining >= 50 {
            50
        } else {
            u64::try_from(remaining).expect("remaining < 50 fits u64")
        };
        thread::sleep(Duration::from_millis(step));
        remaining -= u128::from(step);
    }
}

#[allow(clippy::too_many_arguments)]
fn fetch_https_pooled(
    initial_url: &str,
    governor_origin: &str,
    governor: &RateGovernor,
    trust: &TrustStore,
    pool: &mut BTreeMap<(String, u16), HttpConnection>,
    allowed_hosts: Option<&[String]>,
    extra_headers: &[Header],
    stop: &StopSignal,
) -> Result<(String, Response), String> {
    let mut current_url = initial_url.to_owned();
    let mut hdrs = Vec::with_capacity(2 + extra_headers.len());
    hdrs.push(Header::plain("User-Agent", "SemArb/1.0"));
    hdrs.push(Header::plain("Accept-Encoding", "gzip"));
    hdrs.extend(extra_headers.iter().cloned());
    let mut rate_limit_retries = 0usize;
    let mut redirects = 0usize;
    loop {
        if stop.is_stopped() {
            return Err("stopped".to_owned());
        }
        let parsed = parse_https_url(&current_url)
            .ok_or_else(|| format!("unsupported governing url {current_url:?}"))?;
        if let Some(hosts) = allowed_hosts {
            if !host_allowed(&parsed, hosts) {
                return Err(format!("disallowed governing host {}", parsed.host));
            }
        }
        governor
            .acquire(governor_origin, Priority::GoverningFetch, stop, None)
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
        governor.observe_response(governor_origin, &resp);

        if resp.status == 429 && rate_limit_retries < MAX_RATE_LIMIT_RETRIES {
            // Respectful rate-limit backoff: `observe_response` already applied Retry-After or
            // origin `default_backoff_ms` to `governor`, so the next `acquire` waits politely.
            rate_limit_retries += 1;
            continue;
        }

        if matches!(resp.status, 301 | 302 | 303 | 307 | 308) {
            if redirects >= MAX_REDIRECTS {
                return Err(format!("too many redirects fetching {initial_url}"));
            }
            redirects += 1;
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
        return Ok((current_url, resp));
    }
}

fn conditional_headers_from_cache(cached: Option<&CachedUrlEntry>) -> Vec<Header> {
    let mut out = Vec::new();
    if let Some(c) = cached {
        if let Some(ref etag) = c.etag {
            out.push(Header::plain("If-None-Match", etag));
        }
        if let Some(ref lm) = c.last_modified {
            out.push(Header::plain("If-Modified-Since", lm));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn append_governing_header_for_digest(
    stream_id: u64,
    source_url: &str,
    final_url: &str,
    sha256: &[u8; 32],
    body_len: u64,
    etag: Option<&str>,
    content_type: Option<&str>,
    published_unix_ns: Option<u64>,
    validation_status: Option<u16>,
    previous_fetch_sha256_hex: Option<&str>,
    referred_by_url: Option<&str>,
    referred_by_sha256_hex: Option<&str>,
    writer: &TapeWriter,
) -> Result<(), String> {
    let observed_unix_ns = clock::now().wall_ns;
    let mut obj = serde_json::Map::new();
    obj.insert("source_url".to_owned(), json!(source_url));
    obj.insert("final_url".to_owned(), json!(final_url));
    obj.insert("status".to_owned(), json!(200u16));
    obj.insert("sha256_hex".to_owned(), json!(digest_hex(sha256)));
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
    if let Some(status) = validation_status {
        obj.insert("validation_status".to_owned(), json!(status));
    }
    // Local retrieval order cannot prove issuer supersession.
    if let Some(previous) = previous_fetch_sha256_hex {
        obj.insert("previous_fetch_sha256_hex".to_owned(), json!(previous));
    }
    if let Some(ru) = referred_by_url {
        obj.insert("referred_by_url".to_owned(), json!(ru));
    }
    if let Some(rs) = referred_by_sha256_hex {
        obj.insert("referred_by_sha256_hex".to_owned(), json!(rs));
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
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn persist_blob_and_governing_header(
    stream_id: u64,
    source_url: &str,
    final_url: &str,
    resp: &Response,
    body: &[u8],
    previous_fetch_sha256_hex: Option<&str>,
    referred_by_url: Option<&str>,
    referred_by_sha256_hex: Option<&str>,
    writer: &TapeWriter,
) -> Result<([u8; 32], u64), String> {
    let body_len = u64::try_from(body.len())
        .map_err(|_| format!("governing body length exceeds u64 for {final_url}"))?;
    // Persist immutable content-addressed blob atomically (fsync + rename) BEFORE recording
    // its SHA-256 header onto permanent `ledger_*.zst`.
    let digest = writer
        .blob_store()
        .put(body)
        .map_err(|e| format!("blob store put for {final_url}: {e}"))?;
    let etag = resp.header("ETag");
    let content_type = resp.header("Content-Type");
    let published_unix_ns = resp
        .header("Last-Modified")
        .and_then(parse_http_date_unix_ns);

    append_governing_header_for_digest(
        stream_id,
        source_url,
        final_url,
        &digest,
        body_len,
        etag,
        content_type,
        published_unix_ns,
        None,
        previous_fetch_sha256_hex,
        referred_by_url,
        referred_by_sha256_hex,
        writer,
    )?;
    Ok((digest, body_len))
}

impl GoverningUrlCache {
    /// A conditional response can reuse the verified bytes, but the first
    /// reference on a new tape still needs a permanent source receipt.
    fn attach_verified(
        &self,
        stream_id: u64,
        url: &str,
        digest: &[u8; 32],
        validated_url: Option<&str>,
        referred_by: Option<(&str, &str)>,
        writer: &TapeWriter,
    ) -> Result<(), String> {
        let mut entries = self.entries.lock().expect("url cache mutex");
        let source = entries.get_mut(url).filter(|source| &source.edition.sha256 == digest)
            .ok_or_else(|| format!("governing edition changed during validation of {url}"))?;
        let entry = &mut source.edition;
        let edge = referred_by.map(|(page, sha)| (page.to_owned(), sha.to_owned()));
        if entry.recorded_final_url.is_none()
            || edge.as_ref().is_some_and(|pair| !source.referrers.contains(pair))
        {
            let final_url = validated_url.or(entry.recorded_final_url.as_deref())
                .ok_or_else(|| format!("unvalidated governing cache entry for {url}"))?;
            append_governing_header_for_digest(
                stream_id,
                url,
                final_url,
                digest,
                entry.body_len,
                entry.etag.as_deref(),
                entry.content_type.as_deref(),
                entry.last_modified.as_deref().and_then(parse_http_date_unix_ns),
                validated_url.map(|_| 304),
                None,
                referred_by.map(|(page, _)| page),
                referred_by.map(|(_, sha)| sha),
                writer,
            )?;
            entry.recorded_final_url = Some(final_url.to_owned());
            source.referrers.extend(edge);
        }
        if validated_url.is_some() {
            entry.last_checked_unix_ns = clock::now().wall_ns;
        }
        Ok(())
    }
}

fn record_unavailable(
    stream_id: u64,
    url: &str,
    final_url: &str,
    status: u16,
    referred_by: Option<(&str, &str)>,
    cache: Option<&GoverningUrlCache>,
    writer: &TapeWriter,
) -> Result<(), String> {
    if let Some(cache) = cache {
        cache.unavailable(url)?;
    }
    let mut header = json!({
        "source_url": url,
        "final_url": final_url,
        "status": status,
        "detail": format!("HTTP {status}"),
        "observed_unix_ns": clock::now().wall_ns,
    });
    if let Some((page, sha)) = referred_by {
        header["referred_by_url"] = json!(page);
        header["referred_by_sha256_hex"] = json!(sha);
    }
    writer
        .append_with_class(
            Record::Frame {
                stream_id,
                origin: "issuer".to_owned(),
                channel: "http/governing".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: status,
                payload: header.to_string().into_bytes(),
            },
            StorageClass::Permanent,
        )
        .map_err(|e| format!("tape write error: {e}"))?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn fetch_and_record_governing_job_pooled(
    stream_id: u64,
    job: &GoverningFetchJob,
    writer: &TapeWriter,
    governor: &RateGovernor,
    trust: &TrustStore,
    pool: &mut BTreeMap<(String, u16), HttpConnection>,
    cache: Option<&GoverningUrlCache>,
    stop: &StopSignal,
) -> Result<(), String> {
    let cached = cache.and_then(|c| c.get_verified(&job.url, &writer.blob_store()));
    let ref_pair = job.referred_by_url.as_deref().zip(job.referred_by_sha256_hex.as_deref());
    if let (Some(cache), Some(entry)) = (cache, &cached) {
        if !job.force_recheck && entry.recorded_final_url.is_some() {
            return cache.attach_verified(stream_id, &job.url, &entry.sha256, None, ref_pair, writer);
        }
    }
    let extra_headers = conditional_headers_from_cache(cached.as_ref());
    let gov_origin = match job.governor_origin.as_deref() {
        Some(o) if !o.is_empty() => o,
        _ => "issuer",
    };
    let (current_url, resp) = fetch_https_pooled(
        &job.url,
        gov_origin,
        governor,
        trust,
        pool,
        None,
        &extra_headers,
        stop,
    )?;

    if resp.status == 304 {
        let (Some(cache), Some(entry)) = (cache, cached.filter(|_| !extra_headers.is_empty())) else {
            return Err(format!("304 without a verified conditional request for {}", job.url));
        };
        return cache.attach_verified(
            stream_id, &job.url, &entry.sha256, Some(&current_url), ref_pair, writer,
        );
    }

    if resp.status == 404 || resp.status == 410 {
        return record_unavailable(
            stream_id, &job.url, &current_url, resp.status, ref_pair, cache, writer,
        );
    }

    let observed_unix_ns = clock::now().wall_ns;
    if resp.status != 200 {
        return Err(format!("HTTP {} for {current_url}", resp.status));
    }

    let body = gunzip_strict_body(&resp)?;
    let raw_sha = sha256_bytes(&body);
    let raw_sha_hex = digest_hex(&raw_sha);
    let previous_fetch = match cached.as_ref() {
        Some(prev) if prev.sha256_hex != raw_sha_hex => Some(prev.sha256_hex.as_str()),
        _ => None,
    };
    let (digest, body_len) = persist_blob_and_governing_header(
        stream_id,
        &job.url,
        &current_url,
        &resp,
        &body,
        previous_fetch,
        job.referred_by_url.as_deref(),
        job.referred_by_sha256_hex.as_deref(),
        writer,
    )?;
    if let Some(c) = cache {
        c.record(
            &job.url,
            &current_url,
            digest,
            body_len,
            raw_sha_hex,
            resp.header("ETag").map(str::to_owned),
            resp.header("Last-Modified").map(str::to_owned),
            resp.header("Content-Type").map(str::to_owned),
            observed_unix_ns,
            ref_pair,
        );
    }
    Ok(())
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
    let job = GoverningFetchJob {
        url: source_url.to_owned(),
        referred_by_url: None,
        referred_by_sha256_hex: None,
        governor_origin: None,
        force_recheck: true,
    };
    fetch_and_record_governing_job_pooled(stream_id, &job, writer, governor, trust, pool, None, stop)
}

#[allow(clippy::too_many_arguments)]
fn record_governing_root_summary(
    stream_id: u64,
    origin: &str,
    root_name: &str,
    kind_label: &str,
    status: u16,
    pages: u64,
    discovered: u64,
    enqueued: u64,
    blocked: bool,
    detail: Option<&str>,
    writer: &TapeWriter,
) -> Result<(), String> {
    let mut obj = serde_json::Map::new();
    obj.insert("origin".to_owned(), json!(origin));
    obj.insert("root_name".to_owned(), json!(root_name));
    obj.insert("kind".to_owned(), json!(kind_label));
    obj.insert("status".to_owned(), json!(status));
    obj.insert("pages".to_owned(), json!(pages));
    obj.insert("discovered".to_owned(), json!(discovered));
    obj.insert("enqueued".to_owned(), json!(enqueued));
    obj.insert("blocked".to_owned(), json!(blocked));
    obj.insert("observed_unix_ns".to_owned(), json!(clock::now().wall_ns));
    if let Some(d) = detail {
        obj.insert("detail".to_owned(), json!(d));
    }
    writer
        .append_with_class(
            Record::Frame {
                stream_id,
                origin: origin.to_owned(),
                channel: "http/governing_root".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: status,
                payload: Value::Object(obj).to_string().into_bytes(),
            },
            StorageClass::Permanent,
        )
        .map_err(|e| format!("tape write error: {e}"))?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn run_governing_root_cycle(
    origin: &str,
    root_stream_id: u64,
    gov_stream_id: u64,
    spec: &GoverningRootSpec,
    queue: &GoverningQueue,
    writer: &TapeWriter,
    governor: &RateGovernor,
    trust: &TrustStore,
    pool: &mut BTreeMap<(String, u16), HttpConnection>,
    cache: Option<&GoverningUrlCache>,
    detail_refresh_ns: u64,
    stop: &StopSignal,
) -> Result<bool, String> {
    match &spec.kind {
        GoverningRootKind::DailyDocuments {url_template, first_unix_day} => {
            let root = parse_https_url(url_template).ok_or("invalid daily publication URL")?;
            let hosts = [root.host];
            const DAY_NS:u64 = 86_400_000_000_000;
            let today = clock::now().wall_ns / DAY_NS;
            let mut count = 0;
            for day in (*first_unix_day..=today).rev() {
                if count != 0 { sleep_interruptible(u128::from(spec.min_interval_ms), stop); }
                if stop.is_stopped() {return Ok(false);}
                let date = crate::feeds::utc_yyyymmdd_from_wall_ns(day * DAY_NS);
                let label=format!("{}-{}-{}",&date[..4],&date[4..6],&date[6..]);
                let url=url_template.replace("{date}",&label);
                let (actual,resp)=fetch_https_pooled(&url,origin,governor,trust,pool,Some(&hosts),&[],stop)?;
                if actual!=url || resp.status!=200 {
                    record_governing_root_summary(root_stream_id,origin,&spec.name,"daily_documents",resp.status,count,count,count,true,Some(&url),writer)?;
                    if matches!(resp.status,403|429){return Ok(true);}
                    return Err(format!("unserved issuer date {url}: {}",resp.status));
                }
                let body=gunzip_strict_body(&resp)?;
                writer.append(Record::Frame {stream_id:gov_stream_id,origin:"issuer_document".into(),channel:url,account:String::new(),direction:Direction::In,kind:200,payload:body}).map_err(|e|format!("issuer report: {e}"))?;
                count+=1;
            }
            record_governing_root_summary(root_stream_id,origin,&spec.name,"daily_documents",200,count,count,count,false,None,writer)?;
            Ok(false)
        }
        GoverningRootKind::JsonIndex { index_url, entries, link, continuation, document_prefix } => {
            let root = parse_https_url(index_url).ok_or("invalid issuer index")?;
            let allowed = [root.host.clone()];
            let mut seen_pages = BTreeSet::new();
            let mut seen_documents = BTreeSet::new();
            let mut pending = VecDeque::from([(index_url.clone(), true)]);
            let mut requests = 0;
            while let Some((url, is_page)) = pending.pop_front() {
                if stop.is_stopped() {
                    return Ok(false);
                }
                if !is_page && !seen_documents.insert(url.clone()) {
                    continue;
                }
                let parsed = parse_https_url(&url).ok_or("non-HTTPS issuer link")?;
                if parsed.host != root.host || parsed.port != root.port
                    || url.bytes().any(|b| b.is_ascii_control() || b.is_ascii_whitespace())
                    || (!is_page && (!has_prefix_bytes(url.as_bytes(),document_prefix.as_bytes()) || url.len() == document_prefix.len()))
                    || (is_page && (target_path_without_query(&parsed.target) != target_path_without_query(&root.target)
                        || !seen_pages.insert(url.clone()))) {
                    return Err("out-of-scope or repeated issuer index link".into());
                }
                if requests != 0 {
                    sleep_interruptible(u128::from(spec.min_interval_ms), stop);
                }
                requests += 1;
                let (actual, resp) = fetch_https_pooled(&url, origin, governor, trust, pool, Some(&allowed), &[], stop)?;
                if actual != url || resp.status != 200 {
                    record_governing_root_summary(root_stream_id, origin, &spec.name, "json_index", resp.status,
                        u64::try_from(seen_pages.len()).expect("index count fits"), u64::try_from(seen_documents.len()).expect("document count fits"), 0, true, Some(&url), writer)?;
                    if matches!(resp.status,403|429) { return Ok(true); }
                    return Err(format!("unserved issuer resource {url}: {}",resp.status));
                }
                let body = gunzip_strict_body(&resp)?;
                if is_page {
                    let page: Value = serde_json::from_slice(&body).map_err(|e|format!("issuer index: {e}"))?;
                    for row in page.pointer(entries).and_then(Value::as_array).ok_or("issuer index entries missing")? {
                        let href = row.pointer(link).and_then(Value::as_str).ok_or("issuer document link missing")?;
                        pending.push_back((href.to_owned(),false));
                    }
                    if let Some(pointer)=continuation {
                        match page.pointer(pointer) {
                            Some(Value::Null) => {},
                            Some(Value::String(s)) if !s.is_empty() => pending.push_back((s.clone(),true)),
                            _ => return Err("issuer index lacks a declared continuation or terminal marker".into()),
                        }
                    }
                }
                writer.append(Record::Frame {
                    stream_id: if is_page {root_stream_id} else {gov_stream_id},
                    origin: "issuer_document".into(), channel: url, account: String::new(),
                    direction: Direction::In, kind: 200, payload: body,
                }).map_err(|e|format!("issuer publication: {e}"))?;
            }
            let docs = u64::try_from(seen_documents.len()).expect("document count fits");
            record_governing_root_summary(root_stream_id,origin,&spec.name,"json_index",200,
                u64::try_from(seen_pages.len()).expect("index count fits"), docs, docs, false, None, writer)?;
            Ok(false)
        }
        GoverningRootKind::S3ListV2 {
            bucket_host,
            prefix,
            allowed_suffixes,
        } => {
            let mut continuation: Option<String> = None;
            let mut pages: u64 = 0;
            let mut discovered: u64 = 0;
            let mut enqueued: u64 = 0;
            loop {
                if stop.is_stopped() {
                    return Ok(false);
                }
                if pages > 0 && spec.min_interval_ms > 0 {
                    sleep_interruptible(u128::from(spec.min_interval_ms), stop);
                    if stop.is_stopped() {
                        return Ok(false);
                    }
                }
                let mut url = format!("https://{bucket_host}/?list-type=2");
                if !prefix.is_empty() {
                    url.push_str("&prefix=");
                    url.push_str(&codec::sources::percent_encode_query_value(prefix));
                }
                if let Some(ref tok) = continuation {
                    url.push_str("&continuation-token=");
                    url.push_str(&codec::sources::percent_encode_query_value(tok));
                }
                let (final_url, resp) =
                    fetch_https_pooled(&url, origin, governor, trust, pool, None, &[], stop)?;
                pages += 1;
                if resp.status == 403 {
                    let detail = format!(
                        "HTTP 403 on {final_url} (access denied / anti-bot gate)"
                    );
                    eprintln!(
                        "capture: governing root {origin}/{} blocked: {detail}",
                        spec.name
                    );
                    record_governing_root_summary(
                        root_stream_id,
                        origin,
                        &spec.name,
                        "s3_list_v2",
                        resp.status,
                        pages,
                        discovered,
                        enqueued,
                        true,
                        Some(&detail),
                        writer,
                    )?;
                    return Ok(true);
                }
                if resp.status != 200 {
                    let detail = format!("HTTP {} on {final_url}", resp.status);
                    record_governing_root_summary(
                        root_stream_id,
                        origin,
                        &spec.name,
                        "s3_list_v2",
                        resp.status,
                        pages,
                        discovered,
                        enqueued,
                        false,
                        Some(&detail),
                        writer,
                    )?;
                    return Err(detail);
                }
                let body = gunzip_strict_body(&resp)?;
                let page = codec::sources::parse_s3_list_v2_xml(&body)
                    .map_err(|e| format!("s3 xml parse on {final_url}: {e}"))?;
                for key in &page.keys {
                    if key.is_empty() || key.as_bytes().last() == Some(&b'/') {
                        continue;
                    }
                    if !allowed_suffixes.is_empty()
                        && !allowed_suffixes
                            .iter()
                            .any(|suf| has_ascii_suffix_ci(key, suf))
                    {
                        continue;
                    }
                    let encoded = codec::sources::percent_encode_uri_path(key);
                    let doc_url = format!("https://{bucket_host}/{encoded}");
                    discovered += 1;
                    if queue.enqueue_url_with_provenance(&doc_url, None, None, Some(origin)) {
                        enqueued += 1;
                    }
                }
                if page.is_truncated {
                    continuation = page.next_continuation_token;
                } else {
                    break;
                }
            }
            record_governing_root_summary(
                root_stream_id,
                origin,
                &spec.name,
                "s3_list_v2",
                200,
                pages,
                discovered,
                enqueued,
                false,
                None,
                writer,
            )?;
            Ok(false)
        }
        GoverningRootKind::HtmlIndex {
            index_url,
            allowed_hosts,
            allowed_path_prefixes,
            attachment_path_prefixes,
            max_depth,
        } => {
            let index_base_path = parse_https_url(index_url)
                .map(|p| target_path_without_query(&p.target).to_owned())
                .ok_or_else(|| format!("invalid html_index url {index_url:?}"))?;

            // Separate horizontal same-path pagination (depth 0, ascending page order so newest
            // pages land first) from vertical child pages (depth 1..max_depth drained per page).
            let mut index_pages: BTreeSet<(u64, String)> = BTreeSet::new();
            let mut detail_queue: VecDeque<(String, u8)> = VecDeque::new();
            let mut visited: BTreeSet<String> = BTreeSet::new();
            index_pages.insert((extract_pagination_sort_key(index_url), index_url.clone()));
            visited.insert(index_url.clone());

            let mut pages: u64 = 0;
            let mut discovered: u64 = 0;
            let mut enqueued: u64 = 0;
            let mut last_status: u16 = 200;

            loop {
                if stop.is_stopped() {
                    return Ok(false);
                }
                let next_item = match detail_queue.pop_front() {
                    Some(item) => Some(item),
                    None => index_pages
                        .pop_first()
                        .map(|(_, url)| (url, 0u8)),
                };
                let Some((page_url, depth)) = next_item else {
                    break;
                };

                let cached = cache.and_then(|c| c.get_verified(&page_url, &writer.blob_store()));
                let now_ns = clock::now().wall_ns;
                // Freshness suppresses a transfer. The verified links must still be
                // walked after restart, including work interrupted on the prior pass.
                let fresh = cached.as_ref().filter(|entry| {
                    entry.recorded_final_url.is_some() && depth > 0 && now_ns.checked_sub(entry.last_checked_unix_ns)
                        .is_some_and(|age| age < detail_refresh_ns)
                });
                let (final_url, body, page_sha_hex) = if let Some(entry) = fresh {
                    let bytes = writer.blob_store().get_verified(&entry.sha256)
                        .map_err(|e| format!("governing page {page_url}: {e:?}"))?;
                    (entry.recorded_final_url.clone().expect("fresh page"), bytes, entry.sha256_hex.clone())
                } else {
                    if pages > 0 && spec.min_interval_ms > 0 {
                        sleep_interruptible(u128::from(spec.min_interval_ms), stop);
                        if stop.is_stopped() {
                            return Ok(false);
                        }
                    }
                    let cond_headers = conditional_headers_from_cache(cached.as_ref());
                    let (final_url, resp) = fetch_https_pooled(
                        &page_url,
                        origin,
                        governor,
                        trust,
                        pool,
                        Some(allowed_hosts.as_slice()),
                        &cond_headers,
                        stop,
                    )?;
                    pages += 1;
                    last_status = resp.status;
                    if resp.status == 403 {
                        let detail = format!(
                            "HTTP 403 on {final_url} (access denied / anti-bot gate)"
                        );
                        eprintln!(
                            "capture: governing root {origin}/{} blocked: {detail}",
                            spec.name
                        );
                        record_governing_root_summary(
                            root_stream_id,
                            origin,
                            &spec.name,
                            "html_index",
                            resp.status,
                            pages,
                            discovered,
                            enqueued,
                            true,
                            Some(&detail),
                            writer,
                        )?;
                        return Ok(true);
                    }
                    if resp.status == 404 || resp.status == 410 {
                        record_unavailable(
                            gov_stream_id, &page_url, &final_url, resp.status, None, cache, writer,
                        )?;
                        continue;
                    }

                    let (body, page_sha_hex): (Vec<u8>, String) = if resp.status == 304 {
                        let (Some(cache), Some(entry)) = (cache, cached.as_ref().filter(|_| !cond_headers.is_empty())) else {
                            return Err(format!("304 without verified conditional request for {page_url}"));
                        };
                        cache.attach_verified(
                            gov_stream_id, &page_url, &entry.sha256, Some(&final_url), None, writer,
                        )?;
                        let bytes = writer.blob_store().get_verified(&entry.sha256)
                            .map_err(|e| format!("governing page {page_url}: {e:?}"))?;
                        (bytes, entry.sha256_hex.clone())
                    } else if resp.status == 200 {
                        let body = gunzip_strict_body(&resp)?;
                        let stripped = codec::sources::strip_html_scripts(&body);
                        let content_hash_hex = digest_hex(&sha256_bytes(&stripped));
                        let unchanged_content = match cached.as_ref() {
                            Some(prev) => prev.recorded_final_url.is_some() && prev.content_hash_hex == content_hash_hex,
                            None => false,
                        };
                        let sha_hex = if unchanged_content {
                            let prev = cached.as_ref().expect("cached present");
                            if let Some(c) = cache {
                                c.record(
                                    &page_url,
                                    &final_url,
                                    prev.sha256,
                                    prev.body_len,
                                    content_hash_hex,
                                    resp.header("ETag")
                                        .map(str::to_owned)
                                        .or_else(|| prev.etag.clone()),
                                    resp.header("Last-Modified")
                                        .map(str::to_owned)
                                        .or_else(|| prev.last_modified.clone()),
                                    resp.header("Content-Type")
                                        .map(str::to_owned)
                                        .or_else(|| prev.content_type.clone()),
                                    clock::now().wall_ns,
                                    None,
                                );
                            }
                            prev.sha256_hex.clone()
                        } else {
                            let previous_fetch = cached.as_ref()
                                .filter(|prev| prev.sha256 != sha256_bytes(&body))
                                .map(|prev| prev.sha256_hex.as_str());
                            let (digest, body_len) = persist_blob_and_governing_header(
                                gov_stream_id,
                                &page_url,
                                &final_url,
                                &resp,
                                &body,
                                previous_fetch,
                                None,
                                None,
                                writer,
                            )?;
                            let hex = digest_hex(&digest);
                            if let Some(c) = cache {
                                c.record(
                                    &page_url,
                                    &final_url,
                                    digest,
                                    body_len,
                                    content_hash_hex,
                                    resp.header("ETag").map(str::to_owned),
                                    resp.header("Last-Modified").map(str::to_owned),
                                    resp.header("Content-Type").map(str::to_owned),
                                    clock::now().wall_ns,
                                    None,
                                );
                            }
                            hex
                        };
                        (body, sha_hex)
                    } else {
                        let detail = format!("HTTP {} on {final_url}", resp.status);
                        record_governing_root_summary(
                            root_stream_id,
                            origin,
                            &spec.name,
                            "html_index",
                            resp.status,
                            pages,
                            discovered,
                            enqueued,
                            false,
                            Some(&detail),
                            writer,
                        )?;
                        return Err(detail);
                    };
                    (final_url, body, page_sha_hex)
                };

                let links = codec::sources::extract_html_href_urls(&final_url, &body);
                for link in links {
                    let Some(parsed) = parse_https_url(&link) else {
                        continue;
                    };
                    if !host_allowed(&parsed, allowed_hosts)
                        || !path_allowed(&parsed.target, allowed_path_prefixes)
                    {
                        continue;
                    }
                    let link_path = target_path_without_query(&parsed.target);
                    if depth == 0 && link_path == index_base_path.as_str() {
                        // Horizontal same-path pagination (e.g. `?page=1`, `?page=2`, ...) stays at
                        // depth 0 in ascending order so full multi-hundred-page dockets close to EOF.
                        if visited.insert(link.clone()) {
                            index_pages.insert((extract_pagination_sort_key(&parsed.target), link));
                        }
                        continue;
                    }
                    let is_attachment = !attachment_path_prefixes.is_empty()
                        && path_allowed(&parsed.target, attachment_path_prefixes);
                    if is_attachment || depth >= *max_depth {
                        // Enqueue every attachment regardless of file extension or media type,
                        // preserving the exact referring page URL, verified SHA-256 digest, and
                        // shared host-wide rate-governor origin.
                        discovered += 1;
                        if queue.enqueue_url_with_provenance(
                            &link,
                            Some(&final_url),
                            Some(&page_sha_hex),
                            Some(origin),
                        ) {
                            enqueued += 1;
                        }
                    } else if visited.insert(link.clone()) {
                        detail_queue.push_back((link, depth + 1));
                    }
                }
            }

            record_governing_root_summary(
                root_stream_id,
                origin,
                &spec.name,
                "html_index",
                last_status,
                pages,
                discovered,
                enqueued,
                false,
                None,
                writer,
            )?;
            Ok(false)
        }
    }
}

/// Isolated declarative worker polling one external governing-document archive root (`S3ListV2`
/// or polite `HtmlIndex`), enqueueing discovered artifacts into [`GoverningQueue`] and recording
/// permanent `http/governing_root` status summaries. Fails closed without retrying when a host
/// returns HTTP `403`/`429`.
#[allow(clippy::too_many_arguments)]
pub fn run_governing_root_worker(
    origin: String,
    root_stream_id: u64,
    gov_stream_id: u64,
    spec: GoverningRootSpec,
    poll_interval_secs: u64,
    queue: Arc<GoverningQueue>,
    writer: Arc<TapeWriter>,
    governor: Arc<RateGovernor>,
    trust: Arc<TrustStore>,
    cache: Arc<GoverningUrlCache>,
    stop: StopSignal,
) {
    let mut pool: BTreeMap<(String, u16), HttpConnection> = BTreeMap::new();
    let cycle_ms = u128::from(poll_interval_secs.max(1))
        * u128::from(spec.every_n_cycles.max(1))
        * 1_000u128;
    while !stop.is_stopped() {
        match run_governing_root_cycle(
            &origin,
            root_stream_id,
            gov_stream_id,
            &spec,
            &queue,
            &writer,
            &governor,
            &trust,
            &mut pool,
            Some(&cache),
            DETAIL_REFRESH_NS,
            &stop,
        ) {
            Ok(true) => {
                // Host returned HTTP 403/429 access/anti-bot gate; stay quiet until shutdown.
                while !stop.is_stopped() {
                    thread::sleep(Duration::from_millis(100));
                }
                return;
            }
            Ok(false) => {}
            Err(err) => {
                if err == "stopped" || stop.is_stopped() {
                    return;
                }
                eprintln!("capture: governing root {origin}/{}: {err}", spec.name);
            }
        }
        sleep_interruptible(cycle_ms, &stop);
    }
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
    cache: Arc<GoverningUrlCache>,
    poll: WakeablePoll,
    wake: WakeHandle,
    stop: StopSignal,
) {
    let _wake_guard = stop.register_wake(wake);
    let mut pool: BTreeMap<(String, u16), HttpConnection> = BTreeMap::new();
    while !stop.is_stopped() {
        while let Some(job) = queue.pop_next() {
            if stop.is_stopped() {
                return;
            }
            if let Err(err) = fetch_and_record_governing_job_pooled(
                stream_id,
                &job,
                &writer,
                &governor,
                &trust,
                &mut pool,
                Some(&cache),
                &stop,
            ) {
                if err == "stopped" || stop.is_stopped() {
                    return;
                }
                // Let the next discovery cycle resubmit this exact edge. A
                // transport failure cannot discharge the reference forever.
                queue.inner.lock().expect("governing queue mutex").seen.remove(&(
                    job.url.clone(), job.referred_by_url.clone(), job.referred_by_sha256_hex.clone(),
                ));
                eprintln!("capture: governing fetch {}: {err}", job.url);
                queue.schedule(&job, clock::now().wall_ns);
            } else {
                let now = clock::now().wall_ns;
                let checked = match cache.entries.lock().expect("url cache mutex").get(&job.url) {
                    Some(entry) => entry.edition.last_checked_unix_ns.min(now),
                    None => now,
                };
                queue.schedule(&job, checked);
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
    fn governing_refresh_tracks_one_deadline_per_attachment_across_referrers() {
        let (_poll, wake) = WakeablePoll::new().expect("wake pipe");
        let queue = GoverningQueue::new(wake);
        let url = "https://issuer.example/terms";
        for revision in ["first", "amended"] {
            assert!(queue.enqueue_url_with_provenance(
                url, Some("https://issuer.example/index"), Some(revision), Some("issuer quota"),
            ));
            let job = queue.pop_at(0).expect("new provenance");
            assert_eq!(job.referred_by_sha256_hex.as_deref(), Some(revision));
            queue.schedule(&job, 0);
        }
        assert!(queue.pop_at(DETAIL_REFRESH_NS - 1).is_none());
        let due = queue.pop_at(DETAIL_REFRESH_NS).expect("amendment check");
        assert!(due.force_recheck);
        assert_eq!(due.url, url);
        assert_eq!(due.governor_origin.as_deref(), Some("issuer quota"));
        assert!(queue.pop_at(DETAIL_REFRESH_NS).is_none());
        queue.schedule(&due, DETAIL_REFRESH_NS);
        assert!(queue.pop_at(2 * DETAIL_REFRESH_NS).is_some());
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
        let c_bg = Arc::new(GoverningUrlCache::load(&writer.blob_store()));
        let s_bg = stop.clone();
        let worker = thread::spawn(move || {
            run_governing_fetcher(99, q_bg, w_bg, g_bg, t_bg, c_bg, poll, wake, s_bg);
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
        let mut fold = Fold::with_blob_store(blobs.clone()).with_codecs(codec::declared().expect("checked-in declarations"));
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
        fold.folded_mut().apply(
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
        // The view holds the stored body by its digest alone, and its bytes come back through
        // the tape's blob store, checked against the digest and the recorded length.
        let retained = active.body.as_ref().expect("the active revision is retained");
        assert!(retained.is_stored(), "a body the blob store holds is kept by its digest");
        let read_blob = |digest: &[u8; 32]| blobs.get_verified(digest).map_err(|err| err.to_string());
        assert_eq!(
            retained.bytes(Some(&read_blob)).expect("read through the blob store").as_ref(),
            b"Kalshi CPI Official Rulebook v2 Amended".as_slice()
        );
        assert!(retained.bytes(None).is_err(), "a stored body read with no blob read is refused");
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
                replay.folded_mut().apply(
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
        assert_unavailable_replay(Fold::declared().expect("checked-in declarations"), &revision_cuts, 0);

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
        assert_unavailable_replay(Fold::with_blob_store(blobs.clone()).with_codecs(codec::declared().expect("checked-in declarations")), &[active_cut], 1);

        // Adversarial control 3: deleting the blob file makes Fold fail closed on body_missing.
        std::fs::remove_file(&blob_path).expect("delete blob");
        assert_unavailable_replay(Fold::with_blob_store(blobs).with_codecs(codec::declared().expect("checked-in declarations")), &[active_cut], 1);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn governing_root_s3_list_v2_paginates_encodes_spaces_and_persists_blobs() {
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
        let seen_targets: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let seen_srv = Arc::clone(&seen_targets);

        let srv = thread::spawn(move || {
            // 2 S3 ListObjectsV2 pages + 3 PDF fetches = 5 requests.
            for _ in 0..5 {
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
                    .expect("http request target")
                    .to_owned();
                seen_srv.lock().expect("seen").push(req_path.clone());
                let (ct, body) = if req_path == "/?list-type=2" {
                    (
                        "application/xml",
                        concat!(
                            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>",
                            "<ListBucketResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">",
                            "<IsTruncated>true</IsTruncated>",
                            "<NextContinuationToken>p2+tok/==</NextContinuationToken>",
                            "<Contents><Key>2026-07-01_Ludlow_Public_RFQ Functionality, Rules (v1).pdf</Key></Contents>",
                            "<Contents><Key>ignored_readme.txt</Key></Contents>",
                            "<Contents><Key>subdir/</Key></Contents>",
                            "</ListBucketResult>"
                        )
                        .to_owned(),
                    )
                } else if req_path == "/?list-type=2&continuation-token=p2%2Btok%2F%3D%3D" {
                    (
                        "application/xml",
                        concat!(
                            "<?xml version=\"1.0\" encoding=\"UTF-8\"?>",
                            "<ListBucketResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">",
                            "<IsTruncated>false</IsTruncated>",
                            "<Contents><Key>2026-08-01/Filing &amp; Order.pdf</Key></Contents>",
                            "<Contents><Key>2026-09-01_Clean.PDF</Key></Contents>",
                            "</ListBucketResult>"
                        )
                        .to_owned(),
                    )
                } else if req_path
                    == "/2026-07-01_Ludlow_Public_RFQ%20Functionality%2C%20Rules%20%28v1%29.pdf"
                {
                    ("application/pdf", "%PDF-1.4 ludlow filing 1".to_owned())
                } else if req_path == "/2026-08-01/Filing%20%26%20Order.pdf" {
                    ("application/pdf", "%PDF-1.4 ludlow filing 2".to_owned())
                } else if req_path == "/2026-09-01_Clean.PDF" {
                    ("application/pdf", "%PDF-1.4 ludlow filing 3".to_owned())
                } else {
                    panic!("unexpected S3 request target: {req_path}");
                };
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                tls.write_all(resp.as_bytes()).expect("write resp");
                tls.flush().expect("flush");
            }
        });

        let dir = std::env::temp_dir().join(format!(
            "semarb-s3-root-test-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let writer = Arc::new(TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open tape"));
        let gov = Arc::new(RateGovernor::new());
        let stop = StopSignal::new();
        let (poll, wake) = WakeablePoll::new().expect("wake pipe");
        let queue = Arc::new(GoverningQueue::new(wake.clone()));

        let cache = Arc::new(GoverningUrlCache::load(&writer.blob_store()));
        let w_f = Arc::clone(&writer);
        let q_f = Arc::clone(&queue);
        let g_f = Arc::clone(&gov);
        let t_f = Arc::clone(&trust);
        let c_f = Arc::clone(&cache);
        let s_f = stop.clone();
        let fetcher = thread::spawn(move || {
            run_governing_fetcher(90, q_f, w_f, g_f, t_f, c_f, poll, wake, s_f);
        });

        let spec = GoverningRootSpec {
            name: "filings".to_owned(),
            kind: GoverningRootKind::S3ListV2 {
                bucket_host: format!("localhost:{port}"),
                prefix: String::new(),
                allowed_suffixes: vec![".pdf".to_owned()],
            },
            every_n_cycles: 60,
            min_interval_ms: 0,
        };
        let w_r = Arc::clone(&writer);
        let q_r = Arc::clone(&queue);
        let g_r = Arc::clone(&gov);
        let t_r = Arc::clone(&trust);
        let c_r = Arc::clone(&cache);
        let s_r = stop.clone();
        let root_worker = thread::spawn(move || {
            run_governing_root_worker(
                "ludlow".to_owned(),
                91,
                90,
                spec,
                60,
                q_r,
                w_r,
                g_r,
                t_r,
                c_r,
                s_r,
            );
        });

        // Expect 1 permanent `http/governing_root` summary + 3 permanent `http/governing` headers = 4 records.
        for _ in 0..100 {
            if writer.next_seq().0 >= 4 {
                break;
            }
            thread::sleep(Duration::from_millis(20));
        }
        assert_eq!(writer.next_seq().0, 4);
        stop.trigger("done");
        root_worker.join().expect("join root");
        fetcher.join().expect("join fetcher");
        srv.join().expect("join srv");
        writer.close("test_done").expect("close");

        let mut reader = TapeReader::open(&dir).expect("open reader");
        let blobs = reader.blob_store();
        let mut fold = Fold::with_blob_store(blobs.clone()).with_codecs(codec::declared().expect("checked-in declarations"));
        let mut root_summaries = 0usize;
        let mut pdf_headers = 0usize;
        while let Some(env) = reader.read_next().expect("read") {
            let out = fold.take(&env);
            assert!(out.decode_error.is_none(), "decode err: {:?}", out.decode_error);
            if let Record::Frame {
                origin,
                channel,
                payload,
                ..
            } = &env.record
            {
                if channel == "http/governing_root" {
                    assert_eq!(origin, "ludlow");
                    let v: Value = serde_json::from_slice(payload).expect("json");
                    assert_eq!(v["status"], 200);
                    assert_eq!(v["pages"], 2);
                    assert_eq!(v["discovered"], 3);
                    assert_eq!(v["enqueued"], 3);
                    assert_eq!(v["blocked"], false);
                    root_summaries += 1;
                } else if origin == "issuer" && channel == "http/governing" {
                    assert!(payload.len() < 512);
                    pdf_headers += 1;
                }
            }
        }
        assert_eq!(root_summaries, 1);
        assert_eq!(pdf_headers, 3);
        let u1 = format!(
            "https://localhost:{port}/2026-07-01_Ludlow_Public_RFQ%20Functionality%2C%20Rules%20%28v1%29.pdf"
        );
        let src1 = Source::of(Scoped::of(b"url", u1.as_bytes()));
        let lin1 = fold.view().source_lineage(&src1).expect("lineage 1");
        let mut sha1 = [0u8; 32];
        sha1.copy_from_slice(lin1.active().expect("active 1").version.digest.bytes());
        assert_eq!(
            blobs.get_verified(&sha1).expect("blob 1"),
            b"%PDF-1.4 ludlow filing 1"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn governing_root_html_index_crawls_allowed_scope_and_persists_index_and_pdfs() {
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

        let srv = thread::spawn(move || {
            // 2 HTML pages + 1 PDF = 3 requests (out-of-scope host and /other/ MUST NOT be requested).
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
                let (ct, body) = match req_path {
                    "/rulebook/CME/" => (
                        "text/html",
                        concat!(
                            "<html><body>",
                            "<a href=\"chapter1.html\">Ch1</a>",
                            "<a href=\"/other/forbidden.pdf\">Out of prefix</a>",
                            "<a href=\"https://evil.example.com/rulebook/bad.pdf\">Out of host</a>",
                            "</body></html>"
                        ),
                    ),
                    "/rulebook/CME/chapter1.html" => (
                        "text/html",
                        "<html><body><a href=\"../files/rule-576.pdf\">Rule 576</a></body></html>",
                    ),
                    "/rulebook/files/rule-576.pdf" => ("application/pdf", "%PDF-1.4 CME Rule 576"),
                    other => panic!("unexpected HTML crawl target: {other}"),
                };
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                tls.write_all(resp.as_bytes()).expect("write resp");
                tls.flush().expect("flush");
            }
        });

        let dir = std::env::temp_dir().join(format!(
            "semarb-html-root-test-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let writer = Arc::new(TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open tape"));
        let gov = Arc::new(RateGovernor::new());
        let stop = StopSignal::new();
        let (poll, wake) = WakeablePoll::new().expect("wake pipe");
        let queue = Arc::new(GoverningQueue::new(wake.clone()));

        let cache = Arc::new(GoverningUrlCache::load(&writer.blob_store()));
        let w_f = Arc::clone(&writer);
        let q_f = Arc::clone(&queue);
        let g_f = Arc::clone(&gov);
        let t_f = Arc::clone(&trust);
        let c_f = Arc::clone(&cache);
        let s_f = stop.clone();
        let fetcher = thread::spawn(move || {
            run_governing_fetcher(92, q_f, w_f, g_f, t_f, c_f, poll, wake, s_f);
        });

        let spec = GoverningRootSpec {
            name: "rulebook".to_owned(),
            kind: GoverningRootKind::HtmlIndex {
                index_url: format!("https://localhost:{port}/rulebook/CME/"),
                allowed_hosts: vec!["localhost".to_owned()],
                allowed_path_prefixes: vec!["/rulebook/".to_owned()],
                attachment_path_prefixes: vec!["/rulebook/files/".to_owned()],
                max_depth: 2,
            },
            every_n_cycles: 60,
            min_interval_ms: 0,
        };
        let w_r = Arc::clone(&writer);
        let q_r = Arc::clone(&queue);
        let g_r = Arc::clone(&gov);
        let t_r = Arc::clone(&trust);
        let c_r = Arc::clone(&cache);
        let s_r = stop.clone();
        let root_worker = thread::spawn(move || {
            run_governing_root_worker(
                "cme".to_owned(),
                93,
                92,
                spec,
                60,
                q_r,
                w_r,
                g_r,
                t_r,
                c_r,
                s_r,
            );
        });

        // 2 HTML pages persisted + 1 summary + 1 PDF persisted = 4 permanent records.
        for _ in 0..100 {
            if writer.next_seq().0 >= 4 {
                break;
            }
            thread::sleep(Duration::from_millis(20));
        }
        assert_eq!(writer.next_seq().0, 4);
        stop.trigger("done");
        root_worker.join().expect("join root");
        fetcher.join().expect("join fetcher");
        srv.join().expect("join srv");
        writer.close("test_done").expect("close");

        let mut reader = TapeReader::open(&dir).expect("open reader");
        let blobs = reader.blob_store();
        let mut fold = Fold::with_blob_store(blobs.clone()).with_codecs(codec::declared().expect("checked-in declarations"));
        while let Some(env) = reader.read_next().expect("read") {
            let out = fold.take(&env);
            assert!(out.decode_error.is_none(), "decode err: {:?}", out.decode_error);
        }
        let pdf_url = format!("https://localhost:{port}/rulebook/files/rule-576.pdf");
        let pdf_src = Source::of(Scoped::of(b"url", pdf_url.as_bytes()));
        let lin = fold.view().source_lineage(&pdf_src).expect("pdf lineage");
        let mut sha = [0u8; 32];
        sha.copy_from_slice(lin.active().expect("active").version.digest.bytes());
        assert_eq!(
            blobs.get_verified(&sha).expect("verified pdf"),
            b"%PDF-1.4 CME Rule 576"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn governing_root_html_index_fails_closed_on_http_403_without_retrying() {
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
        listener
            .set_nonblocking(true)
            .expect("nonblocking listener");
        let hits = Arc::new(AtomicUsize::new(0));
        let hits_srv = Arc::clone(&hits);
        let srv_stop = StopSignal::new();
        let srv_stop_bg = srv_stop.clone();

        let srv = thread::spawn(move || {
            while !srv_stop_bg.is_stopped() {
                match listener.accept() {
                    Ok((tcp, _)) => {
                        let _ = tcp.set_nonblocking(false);
                        let conn =
                            ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
                        let mut tls = StreamOwned::new(conn, tcp);
                        let mut buf = [0u8; 4096];
                        let _ = tls.read(&mut buf);
                        hits_srv.fetch_add(1, Ordering::SeqCst);
                        let body = "Access Denied";
                        let resp = format!(
                            "HTTP/1.1 403 Forbidden\r\nServer: AkamaiGHost\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                            body.len()
                        );
                        let _ = tls.write_all(resp.as_bytes());
                        let _ = tls.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        let dir = std::env::temp_dir().join(format!(
            "semarb-html-403-test-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let writer = Arc::new(TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open tape"));
        let gov = Arc::new(RateGovernor::new());
        let stop = StopSignal::new();
        let (_poll, wake) = WakeablePoll::new().expect("wake pipe");
        let queue = Arc::new(GoverningQueue::new(wake));

        let spec = GoverningRootSpec {
            name: "rulebook".to_owned(),
            kind: GoverningRootKind::HtmlIndex {
                index_url: format!("https://localhost:{port}/rulebook/CME/"),
                allowed_hosts: vec!["localhost".to_owned()],
                allowed_path_prefixes: vec!["/rulebook/".to_owned()],
                attachment_path_prefixes: vec!["/rulebook/files/".to_owned()],
                max_depth: 2,
            },
            every_n_cycles: 1,
            min_interval_ms: 0,
        };
        let cache = Arc::new(GoverningUrlCache::load(&writer.blob_store()));
        let w_r = Arc::clone(&writer);
        let q_r = Arc::clone(&queue);
        let g_r = Arc::clone(&gov);
        let t_r = Arc::clone(&trust);
        let s_r = stop.clone();
        let root_worker = thread::spawn(move || {
            run_governing_root_worker(
                "cme".to_owned(),
                94,
                92,
                spec,
                1,
                q_r,
                w_r,
                g_r,
                t_r,
                cache,
                s_r,
            );
        });

        for _ in 0..80 {
            if writer.next_seq().0 >= 1 {
                break;
            }
            thread::sleep(Duration::from_millis(20));
        }
        // Sleep slightly longer than a 200ms retry window to prove zero retry hammering after 403.
        thread::sleep(Duration::from_millis(250));
        stop.trigger("done");
        root_worker.join().expect("join root");
        srv_stop.trigger("done");
        srv.join().expect("join srv");
        writer.close("test_done").expect("close");

        assert_eq!(
            hits.load(Ordering::SeqCst),
            1,
            "HTTP 403 anti-bot gate must fail closed after 1 request with zero retries/evasion"
        );
        assert_eq!(queue.pending_len(), 0);

        let mut reader = TapeReader::open(&dir).expect("open reader");
        let mut fold = Fold::with_blob_store(reader.blob_store()).with_codecs(codec::declared().expect("checked-in declarations"));
        let mut saw_blocked = false;
        while let Some(env) = reader.read_next().expect("read") {
            let out = fold.take(&env);
            assert!(out.decode_error.is_none(), "decode err: {:?}", out.decode_error);
            if let Record::Frame {
                origin,
                channel,
                kind,
                payload,
                ..
            } = &env.record
            {
                if origin == "cme" && channel == "http/governing_root" {
                    assert_eq!(*kind, 403);
                    let v: Value = serde_json::from_slice(payload).expect("json");
                    assert_eq!(v["status"], 403);
                    assert_eq!(v["blocked"], true);
                    saw_blocked = true;
                }
            }
        }
        assert!(saw_blocked, "must persist explicit blocked=true summary on tape");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn governing_root_html_index_paginates_horizontally_preserves_referrers_and_tracks_mutable_status_revisions()
    {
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
        listener
            .set_nonblocking(true)
            .expect("nonblocking listener");

        let phase = Arc::new(AtomicUsize::new(1));
        let phase_srv = Arc::clone(&phase);
        let request_log: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let req_log_srv = Arc::clone(&request_log);
        let srv_stop = StopSignal::new();
        let srv_stop_bg = srv_stop.clone();

        let srv = thread::spawn(move || {
            let lm_v1 = "Fri, 11 Dec 2026 12:00:00 GMT";
            let lm_v2 = "Fri, 11 Dec 2026 14:00:00 GMT";
            while !srv_stop_bg.is_stopped() {
                match listener.accept() {
                    Ok((tcp, _)) => {
                        let _ = tcp.set_nonblocking(false);
                        let conn =
                            ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
                        let mut tls = StreamOwned::new(conn, tcp);
                        let mut buf = [0u8; 4096];
                        let n = match tls.read(&mut buf) {
                            Ok(n) if n > 0 => n,
                            _ => continue,
                        };
                        let req_str = String::from_utf8_lossy(&buf[..n]);
                        let req_path = req_str
                            .lines()
                            .next()
                            .and_then(|line| line.split_whitespace().nth(1))
                            .expect("http request target")
                            .to_owned();
                        let has_ims_v1 = req_str.lines().any(|l| {
                            l.trim()
                                .eq_ignore_ascii_case(&format!("If-Modified-Since: {lm_v1}"))
                        });
                        req_log_srv.lock().expect("log").push(req_path.clone());
                        let cur_phase = phase_srv.load(Ordering::SeqCst);

                        let resp = match req_path.as_str() {
                            // 3-page horizontal index (`page=0` also advertises `rel="last"` page=2
                            // to verify monotonic ascending order 0 -> 1 -> 2, detail-first!).
                            "/IndustryOversight/IndustryFilings/TradingOrganizationProducts" => {
                                if cur_phase == 2 && has_ims_v1 {
                                    "HTTP/1.1 304 Not Modified\r\nConnection: close\r\n\r\n"
                                        .to_owned()
                                } else {
                                    let ray = if cur_phase == 3 { "ray-3" } else { "ray-1" };
                                    let body = format!(
                                        concat!(
                                            "<html><body>",
                                            "<a href=\"/IndustryOversight/IndustryFilings/TradingOrganizationProducts/100\">F100</a>",
                                            "<a href=\"?page=1\">Next</a>",
                                            "<a href=\"?page=2\" rel=\"last\">Last</a>",
                                            "<a href=\"/IndustryOversight/IndustryFilings/OtherIndex\">Nav</a>",
                                            "<script>window.__CF='{}';</script></body></html>"
                                        ),
                                        ray
                                    );
                                    format!(
                                        "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nLast-Modified: {lm_v1}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                        body.len()
                                    )
                                }
                            }
                            "/IndustryOversight/IndustryFilings/TradingOrganizationProducts?page=1" => {
                                if cur_phase == 2 && has_ims_v1 {
                                    "HTTP/1.1 304 Not Modified\r\nConnection: close\r\n\r\n"
                                        .to_owned()
                                } else {
                                    let body = "<html><body><a href=\"/IndustryOversight/IndustryFilings/TradingOrganizationProducts/101\">F101</a><a href=\"?page=2\">Next</a></body></html>";
                                    format!(
                                        "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nLast-Modified: {lm_v1}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                        body.len()
                                    )
                                }
                            }
                            "/IndustryOversight/IndustryFilings/TradingOrganizationProducts?page=2" => {
                                if cur_phase == 2 && has_ims_v1 {
                                    "HTTP/1.1 304 Not Modified\r\nConnection: close\r\n\r\n"
                                        .to_owned()
                                } else {
                                    let body = "<html><body><a href=\"/IndustryOversight/IndustryFilings/TradingOrganizationProducts/102\">F102</a></body></html>";
                                    format!(
                                        "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nLast-Modified: {lm_v1}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                        body.len()
                                    )
                                }
                            }
                            "/IndustryOversight/IndustryFilings/TradingOrganizationProducts/100" => {
                                if cur_phase == 2 && has_ims_v1 {
                                    "HTTP/1.1 304 Not Modified\r\nConnection: close\r\n\r\n"
                                        .to_owned()
                                } else if cur_phase == 4 {
                                    // Mutable status change: Certified -> Stayed + new stay order PDF!
                                    let body = concat!(
                                        "<html><body><p>Status: Stayed</p>",
                                        "<a href=\"/media/14916/CME 11-12-26 Submission/download\">Download</a>",
                                        "<a href=\"/filings/ptc/exhibit.xlsx\">Exhibit</a>",
                                        "<a href=\"/filings/orgrules/stay_order.pdf\">Stay Order</a>",
                                        "<script>window.__CF='ray-4';</script></body></html>"
                                    );
                                    format!(
                                        "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nLast-Modified: {lm_v2}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                        body.len()
                                    )
                                } else {
                                    let ray = if cur_phase == 3 { "ray-3" } else { "ray-1" };
                                    let body = format!(
                                        concat!(
                                            "<html><body><p>Status: Certified</p>",
                                            "<a href=\"/media/14916/CME 11-12-26 Submission/download\">Download</a>",
                                            "<a href=\"/filings/ptc/exhibit.xlsx\">Exhibit</a>",
                                            "<script>window.__CF='{}';</script></body></html>"
                                        ),
                                        ray
                                    );
                                    format!(
                                        "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nLast-Modified: {lm_v1}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                        body.len()
                                    )
                                }
                            }
                            "/IndustryOversight/IndustryFilings/TradingOrganizationProducts/101" => {
                                if cur_phase >= 2 && has_ims_v1 {
                                    "HTTP/1.1 304 Not Modified\r\nConnection: close\r\n\r\n"
                                        .to_owned()
                                } else {
                                    let body = "<html><body><a href=\"/filings/ptc/f101.pdf\">F101</a></body></html>";
                                    format!(
                                        "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nLast-Modified: {lm_v1}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                        body.len()
                                    )
                                }
                            }
                            "/IndustryOversight/IndustryFilings/TradingOrganizationProducts/102" => {
                                if cur_phase >= 2 && has_ims_v1 {
                                    "HTTP/1.1 304 Not Modified\r\nConnection: close\r\n\r\n"
                                        .to_owned()
                                } else {
                                    let body = "<html><body><a href=\"/filings/ptc/f102.pdf\">F102</a></body></html>";
                                    format!(
                                        "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nLast-Modified: {lm_v1}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                        body.len()
                                    )
                                }
                            }
                            "/media/14916/CME%2011-12-26%20Submission/download" => {
                                let body = "%PDF-1.4 DCO no-extension download with spaces";
                                format!(
                                    "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                    body.len()
                                )
                            }
                            "/filings/ptc/exhibit.xlsx" => {
                                let body = "PK-XLSX-EXHIBIT-BYTES";
                                format!(
                                    "HTTP/1.1 200 OK\r\nContent-Type: application/vnd.openxmlformats-officedocument.spreadsheetml.sheet\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                    body.len()
                                )
                            }
                            "/filings/ptc/f101.pdf" => {
                                let body = "%PDF-1.4 F101";
                                format!(
                                    "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                    body.len()
                                )
                            }
                            "/filings/ptc/f102.pdf" => {
                                let body = "%PDF-1.4 F102";
                                format!(
                                    "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                    body.len()
                                )
                            }
                            "/filings/orgrules/stay_order.pdf" => {
                                let body = "%PDF-1.4 CFTC 40.11 STAY ORDER";
                                format!(
                                    "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                    body.len()
                                )
                            }
                            other => panic!("unexpected CFTC-style target: {other}"),
                        };
                        let _ = tls.write_all(resp.as_bytes());
                        let _ = tls.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        let dir = std::env::temp_dir().join(format!(
            "semarb-cftc-html-test-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let writer = Arc::new(TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open tape"));
        let gov = Arc::new(RateGovernor::new());
        let stop = StopSignal::new();
        let (poll, wake) = WakeablePoll::new().expect("wake pipe");
        let queue = Arc::new(GoverningQueue::new(wake.clone()));
        let cache = Arc::new(GoverningUrlCache::load(&writer.blob_store()));

        let w_f = Arc::clone(&writer);
        let q_f = Arc::clone(&queue);
        let g_f = Arc::clone(&gov);
        let t_f = Arc::clone(&trust);
        let c_f = Arc::clone(&cache);
        let s_f = stop.clone();
        let fetcher = thread::spawn(move || {
            run_governing_fetcher(95, q_f, w_f, g_f, t_f, c_f, poll, wake, s_f);
        });

        let spec = GoverningRootSpec {
            name: "dcm_products".to_owned(),
            kind: GoverningRootKind::HtmlIndex {
                index_url: format!(
                    "https://localhost:{port}/IndustryOversight/IndustryFilings/TradingOrganizationProducts"
                ),
                allowed_hosts: vec!["localhost".to_owned()],
                allowed_path_prefixes: vec![
                    "/IndustryOversight/IndustryFilings/TradingOrganizationProducts".to_owned(),
                    "/filings/".to_owned(),
                    "/media/".to_owned(),
                ],
                attachment_path_prefixes: vec!["/filings/".to_owned(), "/media/".to_owned()],
                max_depth: 1,
            },
            every_n_cycles: 60,
            min_interval_ms: 0,
        };
        let mut pool = BTreeMap::new();

        // Pass 1: initial full horizontal pagination (3 index pages + 3 detail pages + 4 attachments + 1 summary = 11 records).
        assert!(
            !run_governing_root_cycle(
                "cftc", 96, 95, &spec, &queue, &writer, &gov, &trust, &mut pool, Some(&cache), 0, &stop
            )
            .expect("pass 1")
        );
        for _ in 0..100 {
            if writer.next_seq().0 >= 11 {
                break;
            }
            thread::sleep(Duration::from_millis(15));
        }
        assert_eq!(writer.next_seq().0, 11);

        // Verify monotonic detail-first horizontal order: page0 -> detail100 -> page1 -> detail101 -> page2 -> detail102!
        {
            let log = request_log.lock().expect("log");
            let idx_p0 = log.iter().position(|p| p == "/IndustryOversight/IndustryFilings/TradingOrganizationProducts").expect("p0");
            let idx_d100 = log.iter().position(|p| p == "/IndustryOversight/IndustryFilings/TradingOrganizationProducts/100").expect("d100");
            let idx_p1 = log.iter().position(|p| p == "/IndustryOversight/IndustryFilings/TradingOrganizationProducts?page=1").expect("p1");
            let idx_d101 = log.iter().position(|p| p == "/IndustryOversight/IndustryFilings/TradingOrganizationProducts/101").expect("d101");
            let idx_p2 = log.iter().position(|p| p == "/IndustryOversight/IndustryFilings/TradingOrganizationProducts?page=2").expect("p2");
            assert!(idx_p0 < idx_d100 && idx_d100 < idx_p1 && idx_p1 < idx_d101 && idx_d101 < idx_p2);
        }

        // Pass 2: Conditional GET 304 Not Modified -> ONLY 1 new summary frame (0 duplicate page/attachment frames!).
        phase.store(2, Ordering::SeqCst);
        assert!(
            !run_governing_root_cycle(
                "cftc", 96, 95, &spec, &queue, &writer, &gov, &trust, &mut pool, Some(&cache), 0, &stop
            )
            .expect("pass 2")
        );
        assert_eq!(writer.next_seq().0, 12, "304 pass must write only 1 root summary");

        // Pass 3: Unconditional 200 with ONLY rotating `<script>` ray nonce changed -> 0 spurious revisions!
        phase.store(3, Ordering::SeqCst);
        assert!(
            !run_governing_root_cycle(
                "cftc", 96, 95, &spec, &queue, &writer, &gov, &trust, &mut pool, Some(&cache), 0, &stop
            )
            .expect("pass 3")
        );
        assert_eq!(writer.next_seq().0, 13, "script-only ray change must not emit spurious revisions");

        // Pass 4: Mutable status flips Certified -> Stayed + new stay_order.pdf ->
        // emits new detail revision (with previous_fetch_sha256_hex) + fetches stay_order.pdf + two retained links + one summary.
        phase.store(4, Ordering::SeqCst);
        assert!(
            !run_governing_root_cycle(
                "cftc", 96, 95, &spec, &queue, &writer, &gov, &trust, &mut pool, Some(&cache), 0, &stop
            )
            .expect("pass 4")
        );
        for _ in 0..100 {
            if writer.next_seq().0 >= 18 {
                break;
            }
            thread::sleep(Duration::from_millis(15));
        }
        assert_eq!(writer.next_seq().0, 18);

        stop.trigger("done");
        fetcher.join().expect("join fetcher");
        srv_stop.trigger("done");
        srv.join().expect("join srv");
        writer.close("test_done").expect("close");

        // Verify exact referring-page provenance, non-PDF attachment blobs, and ordered 2-revision lineage in View!
        let mut reader = TapeReader::open(&dir).expect("open reader");
        let blobs = reader.blob_store();
        let mut fold = Fold::with_blob_store(blobs.clone()).with_codecs(codec::declared().expect("checked-in declarations"));
        let d100_url = format!(
            "https://localhost:{port}/IndustryOversight/IndustryFilings/TradingOrganizationProducts/100"
        );
        let xlsx_url = format!("https://localhost:{port}/filings/ptc/exhibit.xlsx");
        let media_url = format!(
            "https://localhost:{port}/media/14916/CME%2011-12-26%20Submission/download"
        );
        let stay_url = format!("https://localhost:{port}/filings/orgrules/stay_order.pdf");
        let mut ref_by_url: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
        let mut d100_previous_fetch: Option<String> = None;

        while let Some(env) = reader.read_next().expect("read") {
            let out = fold.take(&env);
            assert!(out.decode_error.is_none(), "decode err: {:?}", out.decode_error);
            if let Record::Frame {
                origin,
                channel,
                payload,
                ..
            } = &env.record
            {
                if origin == "issuer" && channel == "http/governing" {
                    let v: Value = serde_json::from_slice(payload).expect("json");
                    if let (Some(su), Some(ru), Some(rs)) = (
                        v.get("source_url").and_then(Value::as_str),
                        v.get("referred_by_url").and_then(Value::as_str),
                        v.get("referred_by_sha256_hex").and_then(Value::as_str),
                    ) {
                        ref_by_url.entry(su.to_owned()).or_default().insert((ru.to_owned(), rs.to_owned()));
                    }
                    if v.get("source_url").and_then(Value::as_str) == Some(d100_url.as_str()) {
                        assert!(v.get("supersedes_sha256_hex").is_none());
                        if let Some(sup) = v.get("previous_fetch_sha256_hex").and_then(Value::as_str) {
                            d100_previous_fetch = Some(sup.to_owned());
                        }
                    }
                }
            }
        }

        // 1. Both non-PDF (.xlsx) and extensionless (/download with spaces) attachments preserved with exact referrer!
        let d100_src = Source::of(Scoped::of(b"url", d100_url.as_bytes()));
        let d100_lin = fold.view().source_lineage(&d100_src).expect("d100 lineage");
        assert_eq!(
            d100_lin.revisions.len(),
            2,
            "mutable detail page Certified -> Stayed must produce exact 2 ordered revisions"
        );
        let v1_hex = digest_hex(&{
            let mut a = [0u8; 32];
            a.copy_from_slice(d100_lin.revisions[0].version.digest.bytes());
            a
        });
        let v2_hex = digest_hex(&{
            let mut a = [0u8; 32];
            a.copy_from_slice(d100_lin.revisions[1].version.digest.bytes());
            a
        });
        assert_eq!(d100_previous_fetch.as_deref(), Some(v1_hex.as_str()));
        let both = BTreeSet::from([
            (d100_url.clone(), v1_hex),
            (d100_url.clone(), v2_hex.clone()),
        ]);
        assert_eq!(ref_by_url.get(&xlsx_url), Some(&both));
        assert_eq!(ref_by_url.get(&media_url), Some(&both));
        assert_eq!(ref_by_url[&stay_url], BTreeSet::from([(d100_url.clone(), v2_hex)]));
        let requests = request_log.lock().expect("log");
        for url in [&xlsx_url, &media_url] {
            let target = parse_https_url(url).expect("attachment").target;
            assert_eq!(requests.iter().filter(|path| **path == target).count(), 1);
        }

        // 2. Restart resumption control: reloading GoverningUrlCache from disk verifies blobs;
        //    deleting one blob immediately invalidates its cache entry!
        let reloaded = GoverningUrlCache::load(&blobs);
        let xlsx_entry = reloaded
            .get_verified(&xlsx_url, &blobs)
            .expect("reloaded xlsx cached");
        assert_eq!(
            blobs.get_verified(&xlsx_entry.sha256).expect("xlsx bytes"),
            b"PK-XLSX-EXHIBIT-BYTES"
        );
        assert_eq!(cache.entries.lock().expect("cache")[&xlsx_url].referrers, both);
        assert!(reloaded.entries.lock().expect("cache")[&xlsx_url].referrers.is_empty());
        let path = blobs.path_for(&xlsx_entry.sha256);
        std::fs::write(&path, b"XX-XLSX-EXHIBIT-BYTES").expect("same-length corruption");
        assert!(reloaded.get_verified(&xlsx_url, &blobs).is_none());
        let latest = reloaded.get_verified(&d100_url, &blobs).expect("latest detail");
        std::fs::remove_file(blobs.path_for(&latest.sha256)).expect("delete latest revision");
        assert!(GoverningUrlCache::load(&blobs).get_verified(&d100_url, &blobs).is_none());
        std::fs::remove_file(path).expect("delete blob");
        assert!(
            reloaded.get_verified(&xlsx_url, &blobs).is_none(),
            "deleting blob must immediately invalidate cache entry"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn restarted_writer_revalidates_the_body_once_and_fetch_order_cannot_resolve_a_rival() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-governing-restart-{}-{}", std::process::id(), clock::now().monotonic_ns
        ));
        let original = include_bytes!("../../../rows/evidence/sources/e64e28d630bcfa0a87b766ed275ade18b6542f16f77b48814690d590340f64d6.pdf");
        let rival = include_bytes!("../../../rows/evidence/sources/710608ce3ce35b339267bb4a666066744c7635f99322f12cb74dff82984f2236.pdf");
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
        let srv = thread::spawn(move || {
            for attempt in 0..2 {
                let (tcp, _) = listener.accept().expect("accept");
                let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
                let mut tls = StreamOwned::new(conn, tcp);
                let mut buf = [0u8; 4096];
                let n = tls.read(&mut buf).expect("request");
                assert!(String::from_utf8_lossy(&buf[..n]).lines().any(|line| {
                    line.eq_ignore_ascii_case("If-None-Match: \"original\"")
                }));
                if attempt == 0 {
                    tls.write_all(b"HTTP/1.1 304 Not Modified\r\nConnection: close\r\n\r\n")
                        .expect("revalidate");
                } else {
                    write!(tls, "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", rival.len()).expect("headers");
                    tls.write_all(rival).expect("rival");
                }
                tls.flush().expect("flush");
            }
        });
        let url = format!("https://localhost:{port}/terms.pdf");
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("writer");
        let blobs = writer.blob_store();
        let sha = blobs.put(original).expect("original");
        GoverningUrlCache::load(&blobs).record(
            &url, &url, sha, u64::try_from(original.len()).expect("length"), digest_hex(&sha),
            Some("\"original\"".into()), None, Some("application/pdf".into()), 1, None,
        );
        let cache = GoverningUrlCache::load(&blobs);
        let gov = RateGovernor::new();
        let stop = StopSignal::new();
        let mut pool = BTreeMap::new();
        for force_recheck in [false, false, true] {
            let job = GoverningFetchJob {
                url: url.clone(), referred_by_url: None, referred_by_sha256_hex: None,
                governor_origin: None, force_recheck,
            };
            fetch_and_record_governing_job_pooled(
                77, &job, &writer, &gov, &trust, &mut pool, Some(&cache), &stop,
            ).expect("governing acquisition");
        }
        srv.join().expect("server");
        writer.close("done").expect("close");
        let mut reader = TapeReader::open(&dir).expect("reader");
        let mut fold = Fold::with_blob_store(blobs).with_codecs(codec::declared().expect("codecs"));
        let source = Source::of(Scoped::of(b"url", url.as_bytes()));
        let mut receipts = 0;
        while let Some(env) = reader.read_next().expect("read") {
            assert!(fold.take(&env).decode_error.is_none());
            if let Record::Frame { payload, .. } = &env.record {
                let header: Value = serde_json::from_slice(payload).expect("header");
                let lineage = fold.view().source_lineage(&source).expect("lineage");
                receipts += 1;
                assert!(header.get("supersedes_sha256_hex").is_none());
                if receipts == 1 {
                    assert_eq!(header["validation_status"], 304);
                    let active = lineage.active().expect("verified");
                    assert!(active.body_stored);
                    assert_eq!(active.version.digest.bytes(), &sha);
                } else {
                    assert_eq!(header["previous_fetch_sha256_hex"], digest_hex(&sha));
                    assert_eq!(lineage.revisions.len(), 2);
                    assert!(lineage.active().is_none());
                }
            }
        }
        assert_eq!(receipts, 2);
        fs::remove_dir_all(dir).expect("cleanup");
    }

    #[test]
    fn governing_url_cache_concurrent_writes_stay_atomic_and_http_429_backs_off_cleanly() {
        // 1. Concurrency control: 8 threads x 25 records -> 200 valid non-interleaved JSON lines.
        let dir = std::env::temp_dir().join(format!(
            "semarb-cache-atomic-test-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let blobs = BlobStore::new(dir.join("blobs"));
        let sha = blobs.put(b"atomic test blob").expect("put");
        let cache = Arc::new(GoverningUrlCache::load(&blobs));
        let mut threads = Vec::new();
        for t in 0..8usize {
            let c = Arc::clone(&cache);
            threads.push(thread::spawn(move || {
                for j in 0..25usize {
                    let url = format!("https://example.test/doc/{t}/{j}.pdf");
                    c.record(
                        &url,
                        &url,
                        sha,
                        16,
                        digest_hex(&sha),
                        None,
                        None,
                        Some("application/pdf".to_owned()),
                        1000,
                        Some(("https://example.test/idx", &digest_hex(&sha))),
                    );
                }
            }));
        }
        for th in threads {
            th.join().expect("join");
        }
        let raw = fs::read_to_string(blobs.root().join(URL_CACHE_FILENAME)).expect("read cache");
        let lines: Vec<&str> = raw.lines().collect();
        assert_eq!(lines.len(), 200);
        for line in lines {
            let v: Value = serde_json::from_str(line).expect("zero interleaved JSON lines");
            assert!(v.get("url").and_then(Value::as_str).is_some());
        }

        // 2. HTTP 429 control: Retry-After backs off politely and succeeds on retry (unlike 403).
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
        let srv = thread::spawn(move || {
            for attempt in 0..2 {
                let (tcp, _) = listener.accept().expect("accept");
                let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
                let mut tls = StreamOwned::new(conn, tcp);
                let mut buf = [0u8; 4096];
                let _ = tls.read(&mut buf);
                let resp = if attempt == 0 {
                    "HTTP/1.1 429 Too Many Requests\r\nRetry-After: 1\r\nContent-Length: 9\r\nConnection: close\r\n\r\nslow down".to_owned()
                } else {
                    let body = "%PDF-1.4 recovered after polite 429 backoff";
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/pdf\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    )
                };
                tls.write_all(resp.as_bytes()).expect("write");
                tls.flush().expect("flush");
            }
        });
        let writer = TapeWriter::open(&dir.join("tape"), TapeConfig::unbounded()).expect("open");
        let gov = RateGovernor::new();
        let stop = StopSignal::new();
        let mut pool = BTreeMap::new();
        let job = GoverningFetchJob {
            url: format!("https://localhost:{port}/filings/ptc/retry.pdf"),
            referred_by_url: None,
            referred_by_sha256_hex: None,
            governor_origin: Some("cftc".to_owned()),
            force_recheck: false,
        };
        fetch_and_record_governing_job_pooled(
            77, &job, &writer, &gov, &trust, &mut pool, Some(&cache), &stop,
        )
        .expect("429 should back off and succeed on retry");
        srv.join().expect("join srv");
        writer.close("done").expect("close");
        let entry = cache
            .get_verified(&job.url, &writer.blob_store())
            .expect("cached after 429 retry");
        assert_eq!(
            writer.blob_store().get_verified(&entry.sha256).expect("blob"),
            b"%PDF-1.4 recovered after polite 429 backoff"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
