//! Host-wide, per-origin, priority-preemptive rate-limit governor (`B3`).
//!
//! Coordinates every REST/HTTP request across the host — order cancels, hedges, takes, live
//! discovery, governing-artifact acquisition, and history backfill — under one shared per-origin
//! token bucket adapted dynamically from live venue rate-limit and `Retry-After` headers.
//!
//! Invariants:
//! - Strict priority preemption: `CancelHedge > OrderSubmit > LiveDiscovery > GoverningFetch >
//!   HistoryBackfill`.
//! - Dedicated emergency burst reserve (`cancel_reserve`) held exclusively for `CancelHedge` and
//!   `OrderSubmit` so background backfill and governing fetches can NEVER exhaust cancel quota.
//! - Live header feedback (`Retry-After`, `X-RateLimit-Remaining`, `X-RateLimit-Reset`, HTTP 429)
//!   proactively throttles lower tiers to prevent self-inflicted rate-limit breaches.
//! - Interruptible by `StopSignal` and optional monotonic deadline so orders never stall past
//!   expiry.

use std::collections::BTreeMap;
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

use wire::http1::Response;

use crate::StopSignal;

/// Request priority tier ordered strictly from highest urgency (`CancelHedge`) to lowest
/// background traffic (`HistoryBackfill`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Priority {
    CancelHedge = 0,
    OrderSubmit = 1,
    LiveDiscovery = 2,
    GoverningFetch = 3,
    HistoryBackfill = 4,
}

impl Priority {
    fn index(self) -> usize {
        match self {
            Priority::CancelHedge => 0,
            Priority::OrderSubmit => 1,
            Priority::LiveDiscovery => 2,
            Priority::GoverningFetch => 3,
            Priority::HistoryBackfill => 4,
        }
    }

    fn may_use_emergency_reserve(self) -> bool {
        matches!(self, Priority::CancelHedge | Priority::OrderSubmit)
    }
}

/// Declarative quota parameters for one origin/host (millitoken integer precision).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OriginQuota {
    /// Sustained refill rate in requests per second (must be >= 1).
    pub permits_per_sec: u32,
    /// Maximum burst capacity in whole requests (must be >= 1).
    pub burst: u32,
    /// Tokens reserved exclusively for `CancelHedge` and `OrderSubmit` (`< burst`).
    pub cancel_reserve: u32,
}

impl OriginQuota {
    /// Venue-agnostic conservative baseline used ONLY when an origin has no declared
    /// `VenueTermRule::RateQuota` (e.g., ad-hoc external governing-document hosts); every
    /// connected venue loads its published quota declaratively from `rows/sources/<venue>.json`
    /// and updates it dynamically from live venue rate-limit endpoints and headers.
    pub fn conservative_unconfigured() -> Self {
        Self {
            permits_per_sec: 8,
            burst: 12,
            cancel_reserve: 2,
        }
    }
}

/// Reason a quota acquire did not proceed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AcquireError {
    Stopped,
    DeadlineExpired,
}

/// Per-origin live metrics exposed for telemetry and B3 verification.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OriginMetrics {
    pub grants_by_priority: [u64; 5],
    pub preemptions: u64,
    pub rate_limit_429s: u64,
    pub proactive_header_pauses: u64,
    pub max_wait_ns_by_priority: [u64; 5],
}

struct Bucket {
    quota: OriginQuota,
    /// Current tokens scaled by 1,000 (millitokens) for exact integer refill arithmetic.
    milli_tokens: u64,
    last_refill: Instant,
    /// Hard cooldown from HTTP 429 / `Retry-After`.
    cooldown: Option<(Instant, Duration)>,
    /// Soft cooldown applied to background traffic when `X-RateLimit-Remaining == 0`.
    soft_pause_until: Option<Instant>,
    consecutive_429s: u32,
    waiters_by_priority: [u32; 5],
    metrics: OriginMetrics,
}

impl Bucket {
    fn new(quota: OriginQuota, now: Instant) -> Self {
        let burst = u64::from(quota.burst.max(1));
        Self {
            quota,
            milli_tokens: burst * 1_000,
            last_refill: now,
            cooldown: None,
            soft_pause_until: None,
            consecutive_429s: 0,
            waiters_by_priority: [0; 5],
            metrics: OriginMetrics::default(),
        }
    }

    fn refill(&mut self, now: Instant) {
        let elapsed_ms = match now.checked_duration_since(self.last_refill) {
            Some(d) => {
                let raw = d.as_millis();
                if raw > u128::from(u64::MAX) {
                    u64::MAX
                } else {
                    u64::try_from(raw).expect("bounded by u64::MAX")
                }
            }
            None => 0,
        };
        if elapsed_ms == 0 {
            return;
        }
        let max_milli = u64::from(self.quota.burst.max(1)) * 1_000;
        let rate = u64::from(self.quota.permits_per_sec.max(1));
        // Halve refill rate temporarily while recovering from 429s.
        let eff_rate = if self.consecutive_429s > 0 {
            (rate / 2).max(1)
        } else {
            rate
        };
        let added = match elapsed_ms.checked_mul(eff_rate) {
            Some(v) => v,
            None => max_milli,
        };
        let next = match self.milli_tokens.checked_add(added) {
            Some(v) => v.min(max_milli),
            None => max_milli,
        };
        self.milli_tokens = next;
        self.last_refill = now;
    }

    fn higher_priority_waiting(&self, priority: Priority) -> bool {
        let idx = priority.index();
        self.waiters_by_priority[..idx].iter().any(|&c| c > 0)
    }

    fn min_required_milli(&self, priority: Priority) -> u64 {
        if priority.may_use_emergency_reserve() {
            1_000
        } else {
            let max_res = if self.quota.burst > 0 {
                self.quota.burst - 1
            } else {
                0
            };
            let reserve = u64::from(self.quota.cancel_reserve.min(max_res));
            (reserve + 1) * 1_000
        }
    }

    fn wait_to_send(&mut self, priority: Priority, now: Instant) -> Option<Duration> {
        self.refill(now);

        let hard_blocked = self.remaining_pause(now).is_some();
        let soft_paused = if !priority.may_use_emergency_reserve() {
            match self.soft_pause_until {
                Some(until) if now < until => true,
                Some(_) => {
                    self.soft_pause_until = None;
                    false
                }
                None => false,
            }
        } else {
            false
        };
        let preempted = self.higher_priority_waiting(priority);
        let need = self.min_required_milli(priority);
        if !hard_blocked && !soft_paused && !preempted && self.milli_tokens >= need {
            return None;
        }
        Some(self.next_ready_wait(priority, now))
    }

    // A delta-seconds Retry-After is not limited to a minute. Store the
    // interval without adding arbitrary publisher durations to Instant.
    fn remaining_pause(&self, now: Instant) -> Option<Duration> {
        let (start, length) = self.cooldown?;
        let elapsed = now.checked_duration_since(start)?;
        length.checked_sub(elapsed).filter(|t| !t.is_zero())
    }

    fn take(&mut self, priority: Priority, now: Instant) -> Result<(), Duration> {
        if let Some(wait) = self.wait_to_send(priority, now) {
            if self.higher_priority_waiting(priority) {
                self.metrics.preemptions += 1;
            }
            return Err(wait);
        }
        self.milli_tokens -= 1000;
        self.metrics.grants_by_priority[priority.index()] += 1;
        Ok(())
    }

    fn next_ready_wait(&self, priority: Priority, now: Instant) -> Duration {
        let mut wait = Duration::from_millis(5);
        if let Some(rem) = self.remaining_pause(now) {
            wait = wait.max(rem);
        }
        if !priority.may_use_emergency_reserve() {
            if let Some(until) = self.soft_pause_until {
                if let Some(rem) = until.checked_duration_since(now) {
                    if rem > wait {
                        wait = rem;
                    }
                }
            }
        }
        let need = self.min_required_milli(priority);
        if self.milli_tokens < need {
            let deficit = need - self.milli_tokens;
            let rate = u64::from(self.quota.permits_per_sec.max(1));
            let ms = deficit.div_ceil(rate).max(1);
            let refill_wait = Duration::from_millis(ms);
            if refill_wait > wait {
                wait = refill_wait;
            }
        }
        wait.min(Duration::from_millis(50))
    }
}

/// Shared host-wide rate-limit governor coordinating every HTTP/REST worker and order boundary.
pub struct RateGovernor {
    state: Mutex<BTreeMap<String, Bucket>>,
    cvar: Condvar,
}

impl Default for RateGovernor {
    fn default() -> Self {
        Self::new()
    }
}

impl RateGovernor {
    pub fn new() -> Self {
        Self {
            state: Mutex::new(BTreeMap::new()),
            cvar: Condvar::new(),
        }
    }

    /// Bucket key for priority-tiered WebSocket upgrade dials belonging to `origin`.
    pub fn ws_dial_bucket_key(origin: &str) -> String {
        format!("{origin}:ws_dial")
    }

    fn derive_ws_dial_quota(quota: OriginQuota) -> OriginQuota {
        // Pace WS upgrades conservatively relative to REST permits while always holding 2
        // emergency dial tokens exclusively for private authenticated streams (OrderSubmit /
        // CancelHedge) so dynamic public L2 pools can never 429-starve user/margin sockets.
        let permits_per_sec = (quota.permits_per_sec / 4).clamp(2, 5);
        OriginQuota {
            permits_per_sec,
            burst: 4,
            cancel_reserve: 2,
        }
    }

    fn upsert_bucket(map: &mut BTreeMap<String, Bucket>, key: &str, quota: OriginQuota, now: Instant) {
        match map.get_mut(key) {
            Some(b) => {
                b.quota = quota;
                let max_milli = u64::from(quota.burst.max(1)) * 1_000;
                if b.milli_tokens > max_milli {
                    b.milli_tokens = max_milli;
                }
            }
            None => {
                map.insert(key.to_owned(), Bucket::new(quota, now));
            }
        }
    }

    /// Explicitly register or update the declarative quota for `origin` and derive its paired
    /// `{origin}:ws_dial` upgrade bucket automatically.
    pub fn configure_origin(&self, origin: &str, quota: OriginQuota) {
        let mut map = self.state.lock().expect("governor mutex");
        let now = Instant::now();
        Self::upsert_bucket(&mut map, origin, quota, now);
        let ws_key = Self::ws_dial_bucket_key(origin);
        let ws_quota = Self::derive_ws_dial_quota(quota);
        Self::upsert_bucket(&mut map, &ws_key, ws_quota, now);
        self.cvar.notify_all();
    }

    /// Explicitly override only the `{origin}:ws_dial` upgrade bucket quota (e.g., deterministic tests).
    pub fn configure_ws_dial_origin(&self, origin: &str, quota: OriginQuota) {
        let mut map = self.state.lock().expect("governor mutex");
        let now = Instant::now();
        let ws_key = Self::ws_dial_bucket_key(origin);
        Self::upsert_bucket(&mut map, &ws_key, quota, now);
        self.cvar.notify_all();
    }

    /// Load declarative `VenueTermRule::RateQuota` rules from decoded venue term events (typically
    /// loaded from `rows/sources/*.json` at startup), returning how many origins were configured.
    pub fn configure_from_term_events(&self, events: &[view::Event]) -> usize {
        let mut configured = 0usize;
        for ev in events {
            if let view::Event::VenueTermDeclared(rec) = ev {
                if let view::VenueTermRule::FeedManifest(spec)=&rec.rule {
                    if let Some(rate)=spec.unauthenticated_ws_messages_per_sec {
                        let mut buckets=self.state.lock().expect("governor mutex");
                        Self::upsert_bucket(&mut buckets,&format!("{}:ws_messages",rec.origin), OriginQuota{permits_per_sec:rate,burst:1,cancel_reserve:0},Instant::now());
                    }
                }
                if let view::VenueTermRule::RateQuota(spec) = &rec.rule {
                    self.configure_origin(
                        &rec.origin,
                        OriginQuota {
                            permits_per_sec: spec.permits_per_sec,
                            burst: spec.burst,
                            cancel_reserve: spec.cancel_reserve,
                        },
                    );
                    configured += 1;
                }
            }
        }
        configured
    }

    pub fn ws_message_bucket(&self,origin:&str,authenticated:bool)->Option<String>{
        if authenticated {return None;}
        let key=format!("{origin}:ws_messages");
        self.origin_quota(&key).map(|_|key)
    }

    /// Dynamically adjust an origin's sustained refill rate from a live venue limit endpoint
    /// (e.g., Kalshi `GET /trade-api/v2/account/limits`) while preserving emergency cancel reserve.
    pub fn update_live_permits_per_sec(&self, origin: &str, permits_per_sec: u32) {
        if permits_per_sec == 0 {
            return;
        }
        let mut map = self.state.lock().expect("governor mutex");
        let now = Instant::now();
        let bucket = map
            .entry(origin.to_owned())
            .or_insert_with(|| Bucket::new(OriginQuota::conservative_unconfigured(), now));
        bucket.quota.permits_per_sec = permits_per_sec;
        if bucket.quota.burst < permits_per_sec {
            bucket.quota.burst = permits_per_sec;
        }
        if bucket.quota.cancel_reserve >= bucket.quota.burst {
            bucket.quota.cancel_reserve = bucket.quota.burst - 1;
        }
        self.cvar.notify_all();
    }

    /// Read the active configured quota for `origin`, if registered.
    pub fn origin_quota(&self, origin: &str) -> Option<OriginQuota> {
        let map = self.state.lock().expect("governor mutex");
        map.get(origin).map(|b| b.quota)
    }

    /// Non-blocking permit acquisition for single-thread multiplexed reactors (`run_dynamic_ws_pool`)
    /// so waiting for a dial permit NEVER stalls active socket draining (zero HOL blocking).
    ///
    /// Returns `None` when the permit was granted immediately, or `Some(wait)` advising how long
    /// before retrying.
    pub fn try_acquire(&self, origin: &str, priority: Priority) -> Option<Duration> {
        let mut map = self.state.lock().expect("governor mutex");
        let now = Instant::now();
        let bucket = map
            .entry(origin.to_owned())
            .or_insert_with(|| Bucket::new(OriginQuota::conservative_unconfigured(), now));
        if let Err(wait) = bucket.take(priority, now) {
            return Some(wait);
        }
        None
    }

    /// Non-consuming lookahead before writing an intent. A later grant is
    /// mandatory: this wait is advice, not a reservation of quota.
    pub(crate) fn order_wait(
        &self,
        origin: &str,
        priority: Priority,
    ) -> Result<Option<Duration>, &'static str> {
        let mut map = self.state.lock().expect("governor mutex");
        let bucket = map.get_mut(origin).ok_or("missing_order_quota")?;
        Ok(bucket.wait_to_send(priority, Instant::now()))
    }

    /// The caller supplies only the nonblocking TLS write and flush. Neither
    /// connection setup, custody, WAL sync nor a response wait belongs inside
    /// the lock. Header feedback and a grant→write are linearized against one
    /// another: a fresh cooldown can never be ignored by an old grant.
    pub(crate) fn write_order<T>(
        &self,
        origin: &str,
        priority: Priority,
        deadline: Instant,
        stop: &StopSignal,
        send: impl FnOnce() -> T,
    ) -> Result<T, &'static str> {
        let mut map = self.state.lock().expect("governor mutex");
        let bucket = map.get_mut(origin).ok_or("missing_order_quota")?;
        let now = Instant::now();
        if stop.is_stopped() {
            return Err("stopped_in_rate_governor");
        }
        if now >= deadline {
            return Err("deadline_expired_in_rate_governor");
        }
        bucket
            .take(priority, now)
            .map_err(|_| "order_quota_changed")?;
        let result = send();
        drop(map);
        Ok(result)
    }

    /// Acquire one request permit on `origin` at `priority`, respecting strict priority
    /// preemption, emergency cancel reserve, `Retry-After` cooldowns, `StopSignal`, and optional
    /// monotonic `deadline`.
    pub fn acquire(
        &self,
        origin: &str,
        priority: Priority,
        stop: &StopSignal,
        deadline: Option<Instant>,
    ) -> Result<(), AcquireError> {
        let started = Instant::now();
        let p_idx = priority.index();
        let mut map = self.state.lock().expect("governor mutex");
        let bucket = map
            .entry(origin.to_owned())
            .or_insert_with(|| Bucket::new(OriginQuota::conservative_unconfigured(), started));
        bucket.waiters_by_priority[p_idx] += 1;

        let result = loop {
            if stop.is_stopped() {
                break Err(AcquireError::Stopped);
            }
            let now = Instant::now();
            if let Some(dl) = deadline {
                if now >= dl {
                    break Err(AcquireError::DeadlineExpired);
                }
            }

            let bucket = map.get_mut(origin).expect("bucket exists");
            let mut sleep_for = match bucket.take(priority, now) {
                Err(wait) => wait,
                Ok(()) => {
                    let raw_wait = started.elapsed().as_nanos();
                    let waited_ns = if raw_wait > u128::from(u64::MAX) {
                        u64::MAX
                    } else {
                        u64::try_from(raw_wait).expect("bounded by u64::MAX")
                    };
                    if waited_ns > bucket.metrics.max_wait_ns_by_priority[p_idx] {
                        bucket.metrics.max_wait_ns_by_priority[p_idx] = waited_ns;
                    }
                    break Ok(());
                }
            };
            if let Some(dl) = deadline {
                match dl.checked_duration_since(now) {
                    Some(rem) if rem < sleep_for => sleep_for = rem,
                    Some(_) => {}
                    None => break Err(AcquireError::DeadlineExpired),
                }
            }
            let (guard, _) = self
                .cvar
                .wait_timeout(map, sleep_for)
                .expect("governor condvar");
            map = guard;
        };

        if let Some(bucket) = map.get_mut(origin) {
            if bucket.waiters_by_priority[p_idx] > 0 {
                bucket.waiters_by_priority[p_idx] -= 1;
            }
        }
        self.cvar.notify_all();
        result
    }

    /// Feed live HTTP status and rate-limit headers back into `origin`'s governor bucket.
    pub fn observe_response(&self, origin: &str, resp: &Response) {
        let retry_after = resp.header("Retry-After").and_then(parse_retry_after_secs);
        let remaining = resp
            .header("X-RateLimit-Remaining")
            .or_else(|| resp.header("RateLimit-Remaining"))
            .and_then(parse_u64_header);
        let reset_secs = resp
            .header("X-RateLimit-Reset")
            .or_else(|| resp.header("RateLimit-Reset"))
            .and_then(parse_u64_header);
        self.observe_status_and_headers(origin, resp.status, retry_after, remaining, reset_secs);
    }

    /// Lower-level response feedback hook (usable by both live HTTP responses and deterministic tests).
    pub fn observe_status_and_headers(
        &self,
        origin: &str,
        status: u16,
        retry_after_secs: Option<u64>,
        remaining: Option<u64>,
        reset_secs: Option<u64>,
    ) {
        let mut map = self.state.lock().expect("governor mutex");
        let now = Instant::now();
        let bucket = map
            .entry(origin.to_owned())
            .or_insert_with(|| Bucket::new(OriginQuota::conservative_unconfigured(), now));

        if status == 429 || (status == 503 && retry_after_secs.is_some()) {
            if status == 429 {
                bucket.metrics.rate_limit_429s += 1;
                if let Some(next) = bucket.consecutive_429s.checked_add(1) {
                    bucket.consecutive_429s = next;
                }
            }
            let wait = Duration::from_secs(match retry_after_secs {
                Some(s) => s,
                None => (1u64 << bucket.consecutive_429s.min(5)).min(30),
            });
            bucket.cooldown = Some((
                now,
                match bucket.remaining_pause(now) {
                    Some(prior) => prior.max(wait),
                    None => wait,
                },
            ));
            bucket.milli_tokens = 0;
            self.cvar.notify_all();
            return;
        }

        if (200..300).contains(&status) {
            bucket.consecutive_429s = 0;
        }

        if remaining == Some(0) {
            bucket.metrics.proactive_header_pauses += 1;
            let pause_secs = match reset_secs {
                Some(s) if s > 0 && s <= 60 => s,
                _ => 1,
            };
            let until = now + Duration::from_secs(pause_secs);
            bucket.soft_pause_until = Some(match bucket.soft_pause_until {
                Some(prev) => prev.max(until),
                None => until,
            });
            self.cvar.notify_all();
        }
    }

    /// Wake all blocked waiters (e.g., on `StopSignal::trigger`).
    pub fn wake_all(&self) {
        self.cvar.notify_all();
    }

    /// Snapshot live governor metrics for `origin`.
    pub fn metrics(&self, origin: &str) -> OriginMetrics {
        let map = self.state.lock().expect("governor mutex");
        match map.get(origin) {
            Some(b) => b.metrics.clone(),
            None => OriginMetrics::default(),
        }
    }
}

fn parse_u64_header(raw: &str) -> Option<u64> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut acc: u64 = 0;
    for b in trimmed.bytes() {
        acc = acc.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    Some(acc)
}

fn parse_retry_after_secs(raw: &str) -> Option<u64> {
    if let Some(seconds) = parse_u64_header(raw) {
        return Some(seconds);
    }
    let when = crate::governing::parse_http_date_unix_ns(raw.trim())?;
    Some(match when.checked_sub(tape::clock::now().wall_ns) {
        Some(ns) => ns.div_ceil(1_000_000_000),
        None => 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::thread;

    #[test]
    fn header_between_preview_and_write_preempts_even_an_urgent_grant() {
        let gov = RateGovernor::new();
        let stop = StopSignal::new();
        let end = Instant::now() + Duration::from_secs(3);
        let priority = Priority::CancelHedge;
        let send = || gov.write_order("market", priority, end, &stop, || true);
        assert_eq!(send(), Err("missing_order_quota"));
        gov.configure_origin(
            "market",
            OriginQuota {
                permits_per_sec: 3,
                burst: 3,
                cancel_reserve: 1,
            },
        );
        assert_eq!(send(), Ok(true));
        assert_eq!(gov.order_wait("market", priority), Ok(None));
        gov.observe_response(
            "market",
            &Response {
                status: 429,
                headers: vec![("Retry-After".into(), "180".into())],
                body: vec![],
            },
        );
        gov.observe_status_and_headers("market", 429, Some(2), None, None);
        assert_eq!(send(), Err("order_quota_changed"));
        assert!(gov.state.lock().expect("lock")["market"]
            .remaining_pause(Instant::now())
            .is_some_and(|v| v > Duration::from_secs(120)));
        assert_eq!(gov.metrics("market").grants_by_priority[0], 1);
        assert!(parse_retry_after_secs("Wed, 09 Dec 2026 12:00:00 GMT").is_some());
        stop.trigger("stop");
        assert_eq!(send(), Err("stopped_in_rate_governor"));
    }

    #[test]
    fn cancel_hedge_preempts_backfill_and_uses_reserved_headroom() {
        let gov = Arc::new(RateGovernor::new());
        // Burst 3, cancel_reserve 2 => backfill requires >= 3 tokens, cancel only requires >= 1.
        gov.configure_origin(
            "kalshi",
            OriginQuota {
                permits_per_sec: 1,
                burst: 3,
                cancel_reserve: 2,
            },
        );
        let stop = StopSignal::new();

        // First backfill consumes 1 of 3 tokens (leaving 2 == cancel_reserve).
        gov.acquire("kalshi", Priority::HistoryBackfill, &stop, None)
            .expect("first backfill");

        // Second backfill MUST block because remaining 2 tokens are reserved for CancelHedge/OrderSubmit!
        let dl_short = Instant::now() + Duration::from_millis(30);
        assert_eq!(
            gov.acquire("kalshi", Priority::HistoryBackfill, &stop, Some(dl_short)),
            Err(AcquireError::DeadlineExpired)
        );

        // CancelHedge acquires IMMEDIATELY from reserved emergency headroom!
        gov.acquire(
            "kalshi",
            Priority::CancelHedge,
            &stop,
            Some(Instant::now() + Duration::from_millis(50)),
        )
        .expect("cancel must draw from emergency reserve immediately");
        gov.acquire(
            "kalshi",
            Priority::OrderSubmit,
            &stop,
            Some(Instant::now() + Duration::from_millis(50)),
        )
        .expect("order submit draws second reserved token");

        let m = gov.metrics("kalshi");
        assert_eq!(m.grants_by_priority[Priority::HistoryBackfill.index()], 1);
        assert_eq!(m.grants_by_priority[Priority::CancelHedge.index()], 1);
        assert_eq!(m.grants_by_priority[Priority::OrderSubmit.index()], 1);
    }

    #[test]
    fn http_429_and_zero_remaining_headers_throttle_without_deadlocking_cancel() {
        let gov = Arc::new(RateGovernor::new());
        gov.configure_origin(
            "pmus",
            OriginQuota {
                permits_per_sec: 100,
                burst: 10,
                cancel_reserve: 2,
            },
        );
        let stop = StopSignal::new();

        // Proactive X-RateLimit-Remaining: 0 pauses background traffic while letting cancels proceed!
        gov.observe_status_and_headers("pmus", 200, None, Some(0), Some(2));
        assert_eq!(
            gov.acquire(
                "pmus",
                Priority::GoverningFetch,
                &stop,
                Some(Instant::now() + Duration::from_millis(25)),
            ),
            Err(AcquireError::DeadlineExpired)
        );
        gov.acquire(
            "pmus",
            Priority::CancelHedge,
            &stop,
            Some(Instant::now() + Duration::from_millis(50)),
        )
        .expect("cancel bypasses soft header pause");

        // HTTP 429 hard-blocks all traffic and records 429 metric.
        gov.observe_status_and_headers("pmus", 429, Some(2), Some(0), None);
        assert_eq!(
            gov.acquire(
                "pmus",
                Priority::OrderSubmit,
                &stop,
                Some(Instant::now() + Duration::from_millis(25)),
            ),
            Err(AcquireError::DeadlineExpired)
        );
        let m = gov.metrics("pmus");
        assert_eq!(m.rate_limit_429s, 1);
        assert_eq!(m.proactive_header_pauses, 1);
    }

    #[test]
    fn stop_signal_aborts_blocked_waiter_promptly() {
        let gov = Arc::new(RateGovernor::new());
        gov.configure_origin(
            "coinbase",
            OriginQuota {
                permits_per_sec: 1,
                burst: 1,
                cancel_reserve: 0,
            },
        );
        let stop = StopSignal::new();
        gov.observe_status_and_headers("coinbase", 429, Some(30), None, None);

        let g2 = Arc::clone(&gov);
        let s2 = stop.clone();
        let h = thread::spawn(move || g2.acquire("coinbase", Priority::HistoryBackfill, &s2, None));
        thread::sleep(Duration::from_millis(20));
        stop.trigger("test_stop");
        gov.wake_all();
        assert_eq!(h.join().expect("join"), Err(AcquireError::Stopped));
    }

    #[test]
    fn websocket_message_cost_is_shared_across_sockets_not_the_rest_or_upgrade_bucket(){
        let dir=codec::terms::locate_sources_dir().expect("sources");
        let events=codec::terms::load_venue_terms_dir(&dir).expect("venue declarations");
        let governor=RateGovernor::new();
        governor.configure_from_term_events(&events);
        let a=governor.ws_message_bucket("coinbase",false).expect("public stream");
        let b=governor.ws_message_bucket("coinbase",false).expect("second stream");
        assert_eq!(a,b);
        assert!(governor.ws_message_bucket("coinbase",true).is_none());
        assert_ne!(a,RateGovernor::ws_dial_bucket_key("coinbase"));
        let quota=governor.origin_quota(&a).expect("control rate");
        assert_eq!((quota.permits_per_sec,quota.burst),(8,1));
        let mut map=governor.state.lock().unwrap();
        let start=Instant::now();
        let p=Priority::HistoryBackfill;
        assert_eq!(map.get_mut(&a).unwrap().take(p,start),Ok(()));
        assert!(map.get_mut(&b).unwrap().take(p,start).is_err());
        assert!(map.get_mut(&b).unwrap().take(p,start+Duration::from_millis(124)).is_err());
        assert_eq!(map.get_mut(&b).unwrap().take(p,start+Duration::from_millis(125)),Ok(()));
        assert_eq!(map.get_mut("coinbase").unwrap().take(p,start),Ok(()));
    }

    #[test]
    fn loads_declarative_rate_quotas_for_all_four_venues_from_sources_json() {
        let dir = codec::terms::locate_sources_dir().expect("rows/sources dir exists");
        let events = codec::terms::load_venue_terms_dir(&dir).expect("decode venue terms");
        let gov = RateGovernor::new();
        let count = gov.configure_from_term_events(&events);
        assert!(
            count >= 4,
            "all connected venues + governing origins must declare provenance-cited rate_quota (got {count})"
        );
        assert_eq!(gov.origin_quota("kalshi").map(|q| q.permits_per_sec), Some(20));
        assert_eq!(
            gov.origin_quota("polymarket-us").map(|q| q.permits_per_sec),
            Some(25)
        );
        assert_eq!(gov.origin_quota("coinbase").map(|q| q.permits_per_sec), Some(15));
        assert_eq!(gov.origin_quota("ibkr").map(|q| q.permits_per_sec), Some(40));
        assert_eq!(gov.origin_quota("ludlow").map(|q| q.permits_per_sec), Some(5));
        assert_eq!(gov.origin_quota("cme").map(|q| q.permits_per_sec), Some(1));
        assert_eq!(gov.origin_quota("cftc").map(|q| q.permits_per_sec), Some(1));

        // Live venue limit update overrides sustained rate cleanly while keeping emergency headroom.
        gov.update_live_permits_per_sec("kalshi", 35);
        let kq = gov.origin_quota("kalshi").expect("kalshi quota");
        assert_eq!(kq.permits_per_sec, 35);
        assert!(kq.burst >= 35 && kq.cancel_reserve < kq.burst);

        // WS dial bucket is derived automatically with emergency cancel_reserve=2 so dynamic
        // public L2 book dials (HistoryBackfill) can never starve private authenticated WS dials
        // (OrderSubmit).
        let ws_key = RateGovernor::ws_dial_bucket_key("kalshi");
        let wq = gov.origin_quota(&ws_key).expect("kalshi ws_dial quota");
        assert_eq!(wq.burst, 4);
        assert_eq!(wq.cancel_reserve, 2);
        assert!(wq.permits_per_sec >= 2 && wq.permits_per_sec <= 5);
    }

    #[test]
    fn public_ws_pool_dials_cannot_starve_private_authenticated_ws_dials() {
        let gov = RateGovernor::new();
        gov.configure_origin(
            "kalshi",
            OriginQuota {
                permits_per_sec: 1,
                burst: 4,
                cancel_reserve: 2,
            },
        );
        let ws_key = RateGovernor::ws_dial_bucket_key("kalshi");
        // Tighten ws_dial refill to 1/s for deterministic timing.
        gov.configure_ws_dial_origin(
            "kalshi",
            OriginQuota {
                permits_per_sec: 1,
                burst: 4,
                cancel_reserve: 2,
            },
        );
        let stop = StopSignal::new();

        // Public L2 book pool consumes the 2 non-reserved burst tokens (leaving cancel_reserve=2).
        gov.acquire(&ws_key, Priority::HistoryBackfill, &stop, None)
            .expect("public dial 1");
        gov.acquire(&ws_key, Priority::HistoryBackfill, &stop, None)
            .expect("public dial 2");

        // Third public dial MUST block (cannot consume reserved private-WS headroom), and
        // non-blocking try_acquire must return Some(wait) without stalling the reactor.
        assert!(gov.try_acquire(&ws_key, Priority::HistoryBackfill).is_some());
        assert_eq!(
            gov.acquire(
                &ws_key,
                Priority::HistoryBackfill,
                &stop,
                Some(Instant::now() + Duration::from_millis(25)),
            ),
            Err(AcquireError::DeadlineExpired)
        );

        // Private user/margin WS dials (OrderSubmit) acquire BOTH reserved tokens immediately!
        gov.acquire(
            &ws_key,
            Priority::OrderSubmit,
            &stop,
            Some(Instant::now() + Duration::from_millis(50)),
        )
        .expect("private user-ws dial acquires reserved permit 1");
        gov.acquire(
            &ws_key,
            Priority::OrderSubmit,
            &stop,
            Some(Instant::now() + Duration::from_millis(50)),
        )
        .expect("private margin-ws dial acquires reserved permit 2");

        // HTTP 429 feedback on ws_dial throttles subsequent dials cleanly.
        gov.observe_status_and_headers(&ws_key, 429, Some(2), Some(0), None);
        assert_eq!(gov.metrics(&ws_key).rate_limit_429s, 1);
        assert_eq!(
            gov.acquire(
                &ws_key,
                Priority::HistoryBackfill,
                &stop,
                Some(Instant::now() + Duration::from_millis(25)),
            ),
            Err(AcquireError::DeadlineExpired)
        );
    }
}
