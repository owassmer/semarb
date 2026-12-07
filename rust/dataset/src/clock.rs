//! Clock domains, timestamp precision intervals, clock-bridge evidence, and positive MECE
//! temporal ordering (`2026-12-07-dataset-fold.md` §§2, 3, 5).
//!
//! Kalshi determinations arrive in whole seconds while Kalshi trades arrive in milliseconds;
//! ForecastEx pairs arrive in nanoseconds; host monotonic clocks are comparable only within one
//! boot of one host. Ordering claims therefore carry their clock domains, their precision
//! intervals, and the explicit evidence relating those domains — never fabricating an order
//! where the evidence leaves it open.

use tape::record::Seq;

/// Precision of a stated timestamp, determining its half-open interval `[t, t + quantum_ns)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TimePrecision {
    Seconds,
    Milliseconds,
    Microseconds,
    Nanoseconds,
}

impl TimePrecision {
    /// Width of one tick in nanoseconds.
    pub fn quantum_ns(self) -> i128 {
        match self {
            TimePrecision::Seconds => 1_000_000_000,
            TimePrecision::Milliseconds => 1_000_000,
            TimePrecision::Microseconds => 1_000,
            TimePrecision::Nanoseconds => 1,
        }
    }
}

/// Which clock issued a timestamp.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClockDomain {
    /// A host monotonic clock: strictly comparable only within the same `(host_boot, clock_name)`.
    HostMonotonic {
        host_boot: String,
        clock_name: String,
    },
    /// A host wall-clock reading (Unix ns); relates to UTC only through recorded offset evidence.
    HostWallUtc { host: String },
    /// An origin's own stated clock (e.g. Kalshi `determination_ts` vs `trade.ts`).
    OriginClock { origin: String, clock_name: String },
}

/// One instant stated on a named clock at an explicit precision.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Instant {
    pub domain: ClockDomain,
    /// Lower bound of the stated instant in nanoseconds on `domain`'s scale.
    pub value_ns: i128,
    pub precision: TimePrecision,
}

impl Instant {
    /// Closed nanosecond interval `[lo_ns, hi_ns]` spanned by this timestamp at its precision.
    ///
    /// A whole-second timestamp `s` represents `[s * 10^9, s * 10^9 + 999_999_999]`.
    pub fn interval_ns(&self) -> (i128, i128) {
        let width = self.precision.quantum_ns() - 1;
        (self.value_ns, self.value_ns + width)
    }
}

/// Recorded evidence bounding the offset `domain_b_time - domain_a_time` in `[min_offset_ns, max_offset_ns]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClockBridge {
    pub from_domain: ClockDomain,
    pub to_domain: ClockDomain,
    /// Minimum value of `(t_to - t_from)` in nanoseconds licensed by `evidence_seqs`.
    pub min_offset_ns: i128,
    /// Maximum value of `(t_to - t_from)` in nanoseconds licensed by `evidence_seqs`.
    pub max_offset_ns: i128,
    /// Tape records attesting this bound (e.g. NTP exchange or venue time reply).
    pub evidence_seqs: Vec<Seq>,
}

/// Why two instants cannot be ordered from the supplied evidence alone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UncomparableReason {
    /// Different clock domains with no recorded bridge evidence relating them.
    UnbridgedDomains { lhs: ClockDomain, rhs: ClockDomain },
    /// Bridge evidence was present but carried zero supporting tape records.
    UnattestedBridge,
}

/// Positive MECE result of comparing `lhs` against `rhs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TemporalOrder {
    /// Every instant compatible with `lhs` precedes every instant compatible with `rhs`.
    StrictlyBefore { evidence_seqs: Vec<Seq> },
    /// Every instant compatible with `lhs` follows every instant compatible with `rhs`.
    StrictlyAfter { evidence_seqs: Vec<Seq> },
    /// Both instants are exact nanoseconds on the same clock and equal.
    ExactEqual { evidence_seqs: Vec<Seq> },
    /// The precision/offset intervals overlap: `lhs - rhs` lies in `[min_diff_ns, max_diff_ns]`.
    BoundedOverlap {
        min_diff_ns: i128,
        max_diff_ns: i128,
        evidence_seqs: Vec<Seq>,
    },
    /// The supplied evidence does not relate the two clocks; names the acquisition job needed.
    Uncomparable {
        reason: UncomparableReason,
        acquisition_job: String,
    },
}

/// Compare two instants given recorded clock bridges (direct or reversed).
///
/// Never fabricates an order across unbridged clocks or inside overlapping precision intervals
/// (e.g. whole-second determination vs millisecond trade within the same second).
pub fn compare_instants(lhs: &Instant, rhs: &Instant, bridges: &[ClockBridge]) -> TemporalOrder {
    let (l_lo, l_hi) = lhs.interval_ns();
    let (r_lo, r_hi) = rhs.interval_ns();

    if lhs.domain == rhs.domain {
        return classify_intervals(l_lo, l_hi, r_lo, r_hi, Vec::new());
    }

    // Look for a direct bridge `lhs.domain -> rhs.domain` or reverse `rhs.domain -> lhs.domain`.
    for bridge in bridges {
        if bridge.from_domain == lhs.domain && bridge.to_domain == rhs.domain {
            if bridge.evidence_seqs.is_empty() {
                return TemporalOrder::Uncomparable {
                    reason: UncomparableReason::UnattestedBridge,
                    acquisition_job: format!(
                        "acquire attested clock-offset exchange between {:?} and {:?}",
                        lhs.domain, rhs.domain
                    ),
                };
            }
            // Translate `lhs` into `rhs`'s clock domain: t_rhs = t_lhs + offset.
            let adj_lo = l_lo + bridge.min_offset_ns;
            let adj_hi = l_hi + bridge.max_offset_ns;
            return classify_intervals(adj_lo, adj_hi, r_lo, r_hi, bridge.evidence_seqs.clone());
        }
        if bridge.from_domain == rhs.domain && bridge.to_domain == lhs.domain {
            if bridge.evidence_seqs.is_empty() {
                return TemporalOrder::Uncomparable {
                    reason: UncomparableReason::UnattestedBridge,
                    acquisition_job: format!(
                        "acquire attested clock-offset exchange between {:?} and {:?}",
                        lhs.domain, rhs.domain
                    ),
                };
            }
            // Translate `rhs` into `lhs`'s clock domain: t_lhs = t_rhs + offset.
            let adj_r_lo = r_lo + bridge.min_offset_ns;
            let adj_r_hi = r_hi + bridge.max_offset_ns;
            return classify_intervals(
                l_lo,
                l_hi,
                adj_r_lo,
                adj_r_hi,
                bridge.evidence_seqs.clone(),
            );
        }
    }

    TemporalOrder::Uncomparable {
        reason: UncomparableReason::UnbridgedDomains {
            lhs: lhs.domain.clone(),
            rhs: rhs.domain.clone(),
        },
        acquisition_job: format!(
            "acquire clock-bridge evidence relating {:?} and {:?}",
            lhs.domain, rhs.domain
        ),
    }
}

fn classify_intervals(
    l_lo: i128,
    l_hi: i128,
    r_lo: i128,
    r_hi: i128,
    evidence_seqs: Vec<Seq>,
) -> TemporalOrder {
    if l_hi < r_lo {
        TemporalOrder::StrictlyBefore { evidence_seqs }
    } else if l_lo > r_hi {
        TemporalOrder::StrictlyAfter { evidence_seqs }
    } else if l_lo == l_hi && r_lo == r_hi && l_lo == r_lo {
        TemporalOrder::ExactEqual { evidence_seqs }
    } else {
        TemporalOrder::BoundedOverlap {
            min_diff_ns: l_lo - r_hi,
            max_diff_ns: l_hi - r_lo,
            evidence_seqs,
        }
    }
}
