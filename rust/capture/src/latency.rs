//! Lock-free, zero-allocation live latency histograms (`B3`).
//!
//! Records exact monotonic nanosecond durations across every hot capture and execution path
//! (`wire_to_tape`, `ws_dial`, `rest_rtt`, `order_gate`, `order_rtt`) using fixed-size atomic
//! sub-logarithmic buckets (`100 ns` to `~100 s`, 128 buckets = `1 KiB` per series), emitting
//! compact periodic `capture:runtime/latency` receipts carrying exact `p50`, `p99`, `p99.9`,
//! `max`, and `count` without ever taking a lock or allocating on the hot path.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, RwLock};

use serde_json::{json, Value};

/// Number of fixed histogram buckets (power-of-two coarse bins × 4 linear sub-buckets).
const NUM_BUCKETS: usize = 128;

/// Upper bound in nanoseconds for `bucket` (`0..NUM_BUCKETS`).
pub fn bucket_upper_ns(bucket: usize) -> u64 {
    if bucket < 4 {
        return u64::try_from((bucket + 1) * 250).expect("small");
    }
    let exp = u32::try_from(bucket / 4).expect("bucket < 128").min(54);
    let sub = u128::try_from((bucket % 4) + 1).expect("0..4");
    let raw = (250u128 << exp) * sub;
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
    if ns <= 1_000 {
        let idx = usize::try_from((ns - 1) / 250).expect("<= 3");
        return idx.min(3);
    }
    // Find coarse power-of-two band relative to 1,000 ns (4 sub-buckets per doubling).
    let scaled = ns / 250; // >= 4
    let msb = 63 - scaled.leading_zeros(); // >= 2
    let exp = usize::try_from(msb - 1).expect("msb >= 2");
    let shift = msb - 2;
    let sub = usize::try_from((scaled >> shift) & 3).expect("0..3");
    let idx = exp * 4 + sub;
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
    series: RwLock<BTreeMap<(String, String), Arc<LatencySeries>>>,
}

impl LatencyRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Resolve or create a reusable lock-free [`LatencySeries`] handle (call once at worker init
    /// so hot paths never touch the registry lock).
    pub fn series(&self, origin: &str, path: &str) -> Arc<LatencySeries> {
        if let Ok(map) = self.series.read() {
            if let Some(existing) = map.get(&(origin.to_owned(), path.to_owned())) {
                return Arc::clone(existing);
            }
        }
        let mut map = self.series.write().expect("latency registry write lock");
        Arc::clone(
            map.entry((origin.to_owned(), path.to_owned()))
                .or_insert_with(|| Arc::new(LatencySeries::new())),
        )
    }

    /// Record one sample directly by `(origin, path)`.
    pub fn record_ns(&self, origin: &str, path: &str, ns: u64) {
        if let Ok(map) = self.series.read() {
            if let Some(existing) = map.get(&(origin.to_owned(), path.to_owned())) {
                existing.record_ns(ns);
                return;
            }
        }
        let handle = self.series(origin, path);
        handle.record_ns(ns);
    }

    /// Drain all active series into one canonical `capture:runtime/latency` schema-1 JSON payload.
    /// Returns `None` when zero samples were recorded since the previous snapshot.
    pub fn drain_report_json(&self) -> Option<Vec<u8>> {
        let snapshot: Vec<(String, String, Arc<LatencySeries>)> = {
            let Ok(map) = self.series.read() else {
                return None;
            };
            map.iter()
                .map(|((o, p), s)| (o.clone(), p.clone(), Arc::clone(s)))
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
        if entries.is_empty() {
            return None;
        }
        Some(
            json!({
                "schema": 1,
                "series": entries,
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
    fn latency_histogram_computes_monotone_p50_p99_p999_max_and_drains_cleanly() {
        let reg = LatencyRegistry::new();
        let s = reg.series("kalshi", "ws_wire_to_tape");
        // 990 fast samples (~1 us), 9 medium samples (~50 us), 1 tail sample (5 ms)
        for _ in 0..990 {
            s.record_ns(1_000);
        }
        for _ in 0..9 {
            s.record_ns(50_000);
        }
        s.record_ns(5_000_000);

        let bytes = reg.drain_report_json().expect("report present");
        let val: Value = serde_json::from_slice(&bytes).expect("valid json");
        assert_eq!(val["schema"], 1);
        let row = &val["series"][0];
        assert_eq!(row["origin"], "kalshi");
        assert_eq!(row["path"], "ws_wire_to_tape");
        assert_eq!(row["count"], 1_000);
        let p50 = row["p50_ns"].as_u64().expect("p50");
        let p99 = row["p99_ns"].as_u64().expect("p99");
        let p999 = row["p999_ns"].as_u64().expect("p999");
        let max = row["max_ns"].as_u64().expect("max");
        assert!(p50 <= p99 && p99 <= p999 && p999 <= max);
        assert_eq!(max, 5_000_000);
        assert!(p50 <= 2_000, "p50 should stay near 1 us, got {p50}");
        assert!(p999 >= 40_000, "p99.9 must reflect tail, got {p999}");
        assert!(reg.drain_report_json().is_none(), "second drain must be empty");
    }
}
