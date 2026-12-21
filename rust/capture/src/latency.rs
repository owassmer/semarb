//! Lock-free, zero-allocation live latency histograms (`B3`).
//!
//! Records monotonic nanosecond durations for capture (`wire_to_enqueue`,
//! `enqueue_to_dequeue`, `writer_service` including publication and rotation) and execution
//! paths using fixed-size atomic sub-logarithmic buckets (`16` linear sub-bins per power-of-two
//! doubling = `512` buckets = `4 KiB` per series, `~6.25%` resolution from `100 ns` to `~100 s`),
//! emitting compact periodic `capture:runtime/latency` receipts carrying exact `p50`, `p99`,
//! `p99.9`, `max`, and `count` without taking a lock or allocating on the hot path.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock};

use serde_json::{json, Value};
use wire::tls::ShutdownHandle;

/// Sub-buckets per power-of-two doubling (`16` => `<= 6.25%` relative bucket width).
const SUB_BINS: usize = 16;
/// Number of fixed histogram buckets (`32` doublings × `16` linear sub-bins = `512` = `4 KiB`).
const NUM_BUCKETS: usize = 512;

/// Upper bound in nanoseconds for `bucket` (`0..NUM_BUCKETS`).
pub fn bucket_upper_ns(bucket: usize) -> u64 {
    if bucket < SUB_BINS {
        return u64::try_from((bucket + 1) * 100).expect("small");
    }
    let band = bucket / SUB_BINS; // 1..31
    let exp = u32::try_from(band - 1).expect("band >= 1").min(50);
    let sub = u128::try_from((bucket % SUB_BINS) + 1).expect("1..=16");
    // Band `b >= 1` covers `1600 * 2^(b-1)` .. `3200 * 2^(b-1)` in 16 steps of `100 * 2^(b-1)`.
    let raw = ((16u128 + sub) * 100u128) << exp;
    if raw > u128::from(u64::MAX) {
        u64::MAX
    } else {
        u64::try_from(raw).expect("clamped to u64::MAX")
    }
}

/// Map a duration in nanoseconds to its bucket index (`0..NUM_BUCKETS`) in O(1) (~3 ns).
pub fn bucket_index(ns: u64) -> usize {
    if ns == 0 {
        return 0;
    }
    if ns <= 1_600 {
        let idx = usize::try_from((ns - 1) / 100).expect("<= 15");
        return idx.min(SUB_BINS - 1);
    }
    // Scale by 100 ns units (`scaled >= 16`); `msb >= 4` determines the doubling band.
    let scaled = (ns - 1) / 100; // >= 16
    let msb = 63 - scaled.leading_zeros(); // >= 4
    let band = usize::try_from(msb - 3).expect("msb >= 4"); // >= 1
    let shift = msb - 4;
    let sub = usize::try_from((scaled >> shift) & 0x0f).expect("0..16");
    let idx = band * SUB_BINS + sub;
    idx.min(NUM_BUCKETS - 1)
}

/// One lock-free atomic latency histogram series (`p50`, `p99`, `p99.9`, `max`, `count`).
pub struct LatencySeries {
    buckets: [AtomicU64; NUM_BUCKETS],
    count: AtomicU64,
    max_ns: AtomicU64,
}

impl Default for LatencySeries {
    fn default() -> Self {
        Self::new()
    }
}

impl LatencySeries {
    pub fn new() -> Self {
        Self {
            buckets: std::array::from_fn(|_| AtomicU64::new(0)),
            count: AtomicU64::new(0),
            max_ns: AtomicU64::new(0),
        }
    }

    /// Record one sample in nanoseconds (~5–10 ns, zero allocations, lock-free).
    pub fn record_ns(&self, ns: u64) {
        let idx = bucket_index(ns);
        self.buckets[idx].fetch_add(1, Ordering::Relaxed);
        self.count.fetch_add(1, Ordering::Relaxed);
        let mut cur = self.max_ns.load(Ordering::Relaxed);
        while ns > cur {
            match self.max_ns.compare_exchange_weak(
                cur,
                ns,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(actual) => cur = actual,
            }
        }
    }

    /// Snapshot and reset interval counters for periodic `capture:runtime/latency` emission.
    pub fn take_summary(&self) -> Option<LatencySummary> {
        let total = self.count.swap(0, Ordering::AcqRel);
        if total == 0 {
            return None;
        }
        let max_ns = self.max_ns.swap(0, Ordering::AcqRel);
        let mut counts = [0u64; NUM_BUCKETS];
        let mut sum: u128 = 0;
        for (i, b) in self.buckets.iter().enumerate() {
            let c = b.swap(0, Ordering::AcqRel);
            counts[i] = c;
            sum += u128::from(c);
        }
        let effective_total = sum.max(u128::from(total));
        let pct = |num: u128, den: u128| -> u64 {
            let target = (effective_total * num).div_ceil(den).max(1);
            let mut acc: u128 = 0;
            for (i, &c) in counts.iter().enumerate() {
                acc += u128::from(c);
                if acc >= target {
                    return bucket_upper_ns(i).min(max_ns);
                }
            }
            max_ns
        };
        let count_u64 = if effective_total > u128::from(u64::MAX) {
            u64::MAX
        } else {
            u64::try_from(effective_total).expect("clamped to u64::MAX")
        };
        Some(LatencySummary {
            count: count_u64,
            p50_ns: pct(50, 100),
            p99_ns: pct(99, 100),
            p999_ns: pct(999, 1000),
            max_ns,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LatencySummary {
    pub count: u64,
    pub p50_ns: u64,
    pub p99_ns: u64,
    pub p999_ns: u64,
    pub max_ns: u64,
}

/// Process-wide registry of lock-free latency histograms keyed by `(origin, path)`.
#[derive(Default)]
pub struct LatencyRegistry {
    /// By origin, then by path: a lookup by two borrowed names allocates nothing.
    series: RwLock<BTreeMap<String, BTreeMap<String, Arc<LatencySeries>>>>,
    /// The connections capture holds whose route is observed at each report.
    watched: Mutex<BTreeMap<u64, Watched>>,
    /// Origins that have already emitted at least one measured `tcp_rtt` sample.
    reported_origins: Mutex<BTreeSet<String>>,
    /// Set whenever an origin connects whose `tcp_rtt` has not yet been reported.
    pending_initial_route: AtomicBool,
    next_watch: AtomicU64,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct Watched {
    origin: String,
    endpoint: String,
    stream_id: Option<u64>,
    kernel_stamps: bool,
    socket: ShutdownHandle,
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
struct Watched;

/// A connection being watched: while this is held, each latency report states the kernel's
/// round-trip estimate for it.
pub struct RouteWatch {
    registry: Arc<LatencyRegistry>,
    id: u64,
}

impl Drop for RouteWatch {
    fn drop(&mut self) {
        self.registry
            .watched
            .lock()
            .expect("watched routes")
            .remove(&self.id);
    }
}

impl LatencyRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Resolve or create a reusable lock-free [`LatencySeries`] handle (call once at worker init
    /// so hot paths never touch the registry lock).
    pub fn series(&self, origin: &str, path: &str) -> Arc<LatencySeries> {
        if let Ok(map) = self.series.read() {
            if let Some(existing) = map.get(origin).and_then(|paths| paths.get(path)) {
                return Arc::clone(existing);
            }
        }
        let mut map = self.series.write().expect("latency registry write lock");
        Arc::clone(
            map.entry(origin.to_owned())
                .or_default()
                .entry(path.to_owned())
                .or_insert_with(|| Arc::new(LatencySeries::new())),
        )
    }

    /// Watch a connection capture holds: `origin` is whose feed it carries, `endpoint` the
    /// declared host or address it reaches, `stream_id` the stream recorded from it where it has
    /// one, `kernel_stamps` whether the receipts read from it are stamped with the kernel's
    /// receive time and not the time capture drained them. `socket` is the handle capture
    /// already keeps to shut it.
    pub fn watch(
        self: &Arc<Self>,
        origin: &str,
        endpoint: &str,
        stream_id: Option<u64>,
        kernel_stamps: bool,
        socket: ShutdownHandle,
    ) -> RouteWatch {
        let id = self.next_watch.fetch_add(1, Ordering::Relaxed);
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let entry = Watched {
            origin: origin.to_owned(),
            endpoint: endpoint.to_owned(),
            stream_id,
            kernel_stamps,
            socket,
        };
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let entry = {
            let _ = (endpoint, stream_id, kernel_stamps, socket);
            Watched
        };
        self.watched.lock().expect("watched routes").insert(id, entry);
        let unseen = !self
            .reported_origins
            .lock()
            .expect("reported route origins")
            .contains(origin);
        if unseen {
            self.pending_initial_route.store(true, Ordering::Release);
        }
        RouteWatch {
            registry: Arc::clone(self),
            id,
        }
    }

    /// True when at least one watched origin has not yet emitted an initial `tcp_rtt` report.
    pub fn has_pending_initial_route(&self) -> bool {
        self.pending_initial_route.load(Ordering::Acquire)
    }

    /// One row per watched connection the kernel states a round trip for, as of now.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn sample_routes(&self) -> Vec<Value> {
        let mut rows = Vec::new();
        let watched = self.watched.lock().expect("watched routes");
        let mut reported = self
            .reported_origins
            .lock()
            .expect("reported route origins");
        for entry in watched.values() {
            // A connection that closed since it was watched has no round trip to state.
            if let Ok(seen) = wire::tcp::round_trip(&entry.socket) {
                reported.insert(entry.origin.clone());
                rows.push(json!({
                    "kind": "tcp_rtt",
                    "origin": entry.origin,
                    "endpoint": entry.endpoint,
                    "stream_id": entry.stream_id,
                    "kernel_stamps": entry.kernel_stamps,
                    "sampled_ns": tape::clock::now().monotonic_ns,
                    "rtt_ns": seen.smoothed_ns,
                    "rttvar_ns": seen.variation_ns,
                    "min_rtt_ns": seen.least_ns,
                }));
            }
        }
        let still_unreported = watched
            .values()
            .any(|entry| !reported.contains(&entry.origin));
        self.pending_initial_route
            .store(still_unreported, Ordering::Release);
        rows
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    fn sample_routes(&self) -> Vec<Value> {
        self.pending_initial_route.store(false, Ordering::Release);
        Vec::new()
    }

    /// Record one sample directly by `(origin, path)`.
    pub fn record_ns(&self, origin: &str, path: &str, ns: u64) {
        self.series(origin, path).record_ns(ns);
    }

    /// Drain all active series, and sample every watched connection, into one
    /// `capture:runtime/latency` schema-2 JSON payload: `series` as schema 1 had them, and
    /// `routes`. Returns `None` when there is neither a sample nor a watched connection.
    pub fn drain_report_json(&self) -> Option<Vec<u8>> {
        let snapshot: Vec<(String, String, Arc<LatencySeries>)> = {
            let Ok(map) = self.series.read() else {
                return None;
            };
            map.iter()
                .flat_map(|(o, paths)| {
                    paths
                        .iter()
                        .map(move |(p, s)| (o.clone(), p.clone(), Arc::clone(s)))
                })
                .collect()
        };
        let mut entries: Vec<Value> = Vec::new();
        for (origin, path, s) in snapshot {
            if let Some(summary) = s.take_summary() {
                entries.push(json!({
                    "origin": origin,
                    "path": path,
                    "count": summary.count,
                    "p50_ns": summary.p50_ns,
                    "p99_ns": summary.p99_ns,
                    "p999_ns": summary.p999_ns,
                    "max_ns": summary.max_ns,
                }));
            }
        }
        let routes = self.sample_routes();
        if entries.is_empty() && routes.is_empty() {
            return None;
        }
        Some(
            json!({
                "schema": 2,
                "series": entries,
                "routes": routes,
            })
            .to_string()
            .into_bytes(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn latency_histogram_16_subbins_preserves_monotonicity_and_6pct_precision() {
        // Verify strictly increasing upper bounds across all 512 buckets and exact enclosure of
        // every probe sample within <= 6.25% of its true value.
        let mut prev = 0u64;
        for b in 0..NUM_BUCKETS {
            let up = bucket_upper_ns(b);
            assert!(up >= prev, "bucket {b} upper {up} < prev {prev}");
            prev = up;
        }
        for sample in [
            100u64,
            1_000,
            1_600,
            1_700,
            16_000,
            64_000,
            512_000,
            3_500_000,
            45_000_000,
            131_000_000,
        ] {
            let idx = bucket_index(sample);
            let upper = bucket_upper_ns(idx);
            assert!(upper >= sample, "sample {sample} > bucket {idx} upper {upper}");
            if idx > 0 {
                let lower = bucket_upper_ns(idx - 1);
                assert!(sample > lower, "sample {sample} <= prev bucket upper {lower}");
            }
            if sample >= 1_600 {
                // Max relative over-reporting is <= 1/16 (6.25%)
                assert!(
                    (upper - sample) * 16 <= sample + 1600,
                    "sample {sample} bucket {idx} upper {upper} exceeds 6.25% resolution"
                );
            }
        }

        let reg = LatencyRegistry::new();
        let s = reg.series("kalshi", "enqueue_to_dequeue");
        for _ in 0..990 {
            s.record_ns(1_000);
        }
        for _ in 0..9 {
            s.record_ns(50_000);
        }
        s.record_ns(5_000_000);

        let bytes = reg.drain_report_json().expect("report present");
        let val: Value = serde_json::from_slice(&bytes).expect("valid json");
        assert_eq!(val["schema"], 2);
        assert_eq!(val["routes"], json!([]));
        let row = &val["series"][0];
        assert_eq!(row["origin"], "kalshi");
        assert_eq!(row["path"], "enqueue_to_dequeue");
        assert_eq!(row["count"], 1_000);
        let p50 = row["p50_ns"].as_u64().expect("p50");
        let p99 = row["p99_ns"].as_u64().expect("p99");
        let p999 = row["p999_ns"].as_u64().expect("p999");
        let max = row["max_ns"].as_u64().expect("max");
        assert!(p50 <= p99 && p99 <= p999 && p999 <= max);
        assert_eq!(p50, 1_000);
        assert_eq!(max, 5_000_000);
        assert!((50_000..=54_000).contains(&p999), "p999={p999} must resolve 50us within 6.25%");
        assert!(reg.drain_report_json().is_none(), "second drain must be empty");
    }

    #[test]
    fn watched_origin_flags_immediate_route_report_and_clears_after_first_emission() {
        let reg = Arc::new(LatencyRegistry::new());
        assert!(!reg.has_pending_initial_route());

        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().expect("local addr");
        let mut stream_a = std::net::TcpStream::connect(addr).expect("connect a");
        let (mut peer_a, _) = listener.accept().expect("accept a");
        std::io::Write::write_all(&mut stream_a, b"p").expect("write ping");
        let mut buf = [0u8; 1];
        std::io::Read::read_exact(&mut peer_a, &mut buf).expect("read ping");
        std::io::Write::write_all(&mut peer_a, b"q").expect("write pong");
        std::io::Read::read_exact(&mut stream_a, &mut buf).expect("read pong");
        let _watch_a = reg.watch(
            "kalshi",
            "api.elections.kalshi.com",
            Some(1),
            true,
            ShutdownHandle::of(&stream_a).expect("handle a"),
        );
        assert!(
            reg.has_pending_initial_route(),
            "first watched connection for an origin must request immediate runtime/latency emission"
        );

        let report = reg.drain_report_json();
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let bytes = report.expect("linux/macos loopback socket reports tcp_rtt immediately");
            let val: Value = serde_json::from_slice(&bytes).expect("valid json");
            let routes = val["routes"].as_array().expect("routes array");
            assert!(
                routes.iter().any(|r| r["kind"] == "tcp_rtt" && r["origin"] == "kalshi"),
                "expected tcp_rtt row for kalshi: {val}"
            );
            assert!(
                !reg.has_pending_initial_route(),
                "pending flag clears once every watched origin has reported tcp_rtt"
            );

            // Second socket for the same already-reported origin must not re-trigger an initial burst.
            let stream_a2 = std::net::TcpStream::connect(addr).expect("connect a2");
            let _peer_a2 = listener.accept().expect("accept a2");
            let _watch_a2 = reg.watch(
                "kalshi",
                "api.elections.kalshi.com",
                Some(2),
                true,
                ShutdownHandle::of(&stream_a2).expect("handle a2"),
            );
            assert!(
                !reg.has_pending_initial_route(),
                "already-reported origin must not re-trigger initial burst"
            );

            // A new unseen origin connecting later must immediately re-arm the trigger.
            let stream_b = std::net::TcpStream::connect(addr).expect("connect b");
            let _peer_b = listener.accept().expect("accept b");
            let _watch_b = reg.watch(
                "polymarket-us",
                "api.polymarket.us",
                Some(3),
                true,
                ShutdownHandle::of(&stream_b).expect("handle b"),
            );
            assert!(
                reg.has_pending_initial_route(),
                "newly connected origin must trigger immediate runtime/latency emission"
            );
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = report;
            assert!(!reg.has_pending_initial_route());
        }
    }
}
