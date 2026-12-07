//! Clock domains, timestamp precision intervals, clock-bridge evidence, and positive MECE
//! temporal ordering (`2026-12-07-dataset-fold.md` §§2, 3, 5).
//!
//! Kalshi determinations arrive in whole seconds while Kalshi trades arrive in milliseconds;
//! ForecastEx pairs arrive in nanoseconds; host monotonic clocks are comparable only within one
//! boot of one host. Ordering claims therefore carry their clock domains, their precision
//! intervals, and the explicit evidence relating those domains — never fabricating an order
//! where the evidence leaves it open.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};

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
    ///
    /// Carries the exact **bridge-adjusted** positive elapsed gap `[min_gap_ns, max_gap_ns]`
    /// (`rhs - lhs`, with `0 < min_gap_ns <= max_gap_ns`) so downstream transitions remain exact
    /// under clock-domain shifts (`sierra-centre-a399a10.md` §4).
    StrictlyBefore {
        min_gap_ns: i128,
        max_gap_ns: i128,
        evidence_seqs: Vec<Seq>,
    },
    /// Every instant compatible with `lhs` follows every instant compatible with `rhs`.
    ///
    /// Carries the exact **bridge-adjusted** positive elapsed gap `[min_gap_ns, max_gap_ns]`
    /// (`lhs - rhs`, with `0 < min_gap_ns <= max_gap_ns`).
    StrictlyAfter {
        min_gap_ns: i128,
        max_gap_ns: i128,
        evidence_seqs: Vec<Seq>,
    },
    /// Both instants are exact nanoseconds on the same (or exactly bridged) clock and equal.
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

/// Compare two instants given recorded clock bridges (direct, reversed, or multi-hop acyclic
/// transitive composition selecting the globally tightest attested path by interval width).
///
/// Never fabricates an order across unbridged clocks or inside overlapping precision intervals
/// (e.g. whole-second determination vs millisecond trade within the same second).
pub fn compare_instants(lhs: &Instant, rhs: &Instant, bridges: &[ClockBridge]) -> TemporalOrder {
    let (l_lo, l_hi) = lhs.interval_ns();
    let (r_lo, r_hi) = rhs.interval_ns();

    if lhs.domain == rhs.domain {
        return classify_intervals(l_lo, l_hi, r_lo, r_hi, Vec::new());
    }

    if let Some((min_off, max_off, evidence_seqs)) =
        find_tightest_attested_bridge_path(&lhs.domain, &rhs.domain, bridges)
    {
        // Translate `lhs` into `rhs`'s clock domain: `t_rhs = t_lhs + offset`.
        if let (Some(adj_lo), Some(adj_hi)) = (l_lo.checked_add(min_off), l_hi.checked_add(max_off))
        {
            return classify_intervals(adj_lo, adj_hi, r_lo, r_hi, evidence_seqs);
        }
    }

    if has_unattested_bridge_path(&lhs.domain, &rhs.domain, bridges) {
        return TemporalOrder::Uncomparable {
            reason: UncomparableReason::UnattestedBridge,
            acquisition_job: format!(
                "acquire attested clock-offset exchange between {:?} and {:?}",
                lhs.domain, rhs.domain
            ),
        };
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

#[derive(Clone)]
struct DirectedBridgeEdge {
    to: ClockDomain,
    min_offset_ns: i128,
    max_offset_ns: i128,
    width_ns: u128,
    evidence_seqs: Vec<Seq>,
}

/// Find the globally tightest acyclic attested bridge composition from `src` to `dst` using
/// Dijkstra on additive nonnegative interval width `(total_width_ns, hops)`!
fn find_tightest_attested_bridge_path(
    src: &ClockDomain,
    dst: &ClockDomain,
    bridges: &[ClockBridge],
) -> Option<(i128, i128, Vec<Seq>)> {
    let mut adj: BTreeMap<ClockDomain, Vec<DirectedBridgeEdge>> = BTreeMap::new();
    for b in bridges {
        if b.evidence_seqs.is_empty() || b.min_offset_ns > b.max_offset_ns {
            continue;
        }
        let Some(diff) = b.max_offset_ns.checked_sub(b.min_offset_ns) else {
            continue;
        };
        let width_ns = diff.unsigned_abs();
        adj.entry(b.from_domain.clone())
            .or_default()
            .push(DirectedBridgeEdge {
                to: b.to_domain.clone(),
                min_offset_ns: b.min_offset_ns,
                max_offset_ns: b.max_offset_ns,
                width_ns,
                evidence_seqs: b.evidence_seqs.clone(),
            });
        // Reverse edge: `t_from - t_to in [-max_offset_ns, -min_offset_ns]`.
        if let (Some(rev_min), Some(rev_max)) =
            (b.max_offset_ns.checked_neg(), b.min_offset_ns.checked_neg())
        {
            adj.entry(b.to_domain.clone())
                .or_default()
                .push(DirectedBridgeEdge {
                    to: b.from_domain.clone(),
                    min_offset_ns: rev_min,
                    max_offset_ns: rev_max,
                    width_ns,
                    evidence_seqs: b.evidence_seqs.clone(),
                });
        }
    }

    // Priority queue keyed by `Reverse((total_width_ns, hops, node))` for deterministic extraction.
    let mut best_cost: BTreeMap<ClockDomain, (u128, usize)> = BTreeMap::new();
    let mut best_state: BTreeMap<ClockDomain, (i128, i128, BTreeSet<Seq>)> = BTreeMap::new();
    let mut heap: BinaryHeap<Reverse<(u128, usize, ClockDomain)>> = BinaryHeap::new();

    best_cost.insert(src.clone(), (0u128, 0usize));
    best_state.insert(src.clone(), (0i128, 0i128, BTreeSet::new()));
    heap.push(Reverse((0u128, 0usize, src.clone())));

    while let Some(Reverse((w, hops, node))) = heap.pop() {
        if best_cost.get(&node) != Some(&(w, hops)) {
            continue;
        }
        if &node == dst {
            let (min_off, max_off, ev_set) = best_state.get(&node)?;
            return Some((*min_off, *max_off, ev_set.iter().copied().collect()));
        }
        let (cur_min, cur_max, cur_ev) = match best_state.get(&node) {
            Some(s) => s.clone(),
            None => continue,
        };
        if let Some(edges) = adj.get(&node) {
            for edge in edges {
                let Some(next_w) = w.checked_add(edge.width_ns) else {
                    continue;
                };
                let Some(next_min) = cur_min.checked_add(edge.min_offset_ns) else {
                    continue;
                };
                let Some(next_max) = cur_max.checked_add(edge.max_offset_ns) else {
                    continue;
                };
                let next_cost = (next_w, hops + 1);
                let improves = match best_cost.get(&edge.to) {
                    None => true,
                    Some(&prev) => next_cost < prev,
                };
                if improves {
                    let mut next_ev = cur_ev.clone();
                    next_ev.extend(edge.evidence_seqs.iter().copied());
                    best_cost.insert(edge.to.clone(), next_cost);
                    best_state.insert(edge.to.clone(), (next_min, next_max, next_ev));
                    heap.push(Reverse((next_cost.0, next_cost.1, edge.to.clone())));
                }
            }
        }
    }
    None
}

/// Check whether `src` and `dst` are connected only via paths containing unattested bridges.
fn has_unattested_bridge_path(
    src: &ClockDomain,
    dst: &ClockDomain,
    bridges: &[ClockBridge],
) -> bool {
    let mut adj: BTreeMap<&ClockDomain, Vec<&ClockDomain>> = BTreeMap::new();
    for b in bridges {
        if b.min_offset_ns > b.max_offset_ns {
            continue;
        }
        adj.entry(&b.from_domain).or_default().push(&b.to_domain);
        adj.entry(&b.to_domain).or_default().push(&b.from_domain);
    }
    let mut visited: BTreeSet<&ClockDomain> = BTreeSet::new();
    let mut queue: VecDeque<&ClockDomain> = VecDeque::new();
    visited.insert(src);
    queue.push_back(src);
    while let Some(cur) = queue.pop_front() {
        if cur == dst {
            return true;
        }
        if let Some(neighbors) = adj.get(cur) {
            for &nxt in neighbors {
                if visited.insert(nxt) {
                    queue.push_back(nxt);
                }
            }
        }
    }
    false
}

fn classify_intervals(
    l_lo: i128,
    l_hi: i128,
    r_lo: i128,
    r_hi: i128,
    evidence_seqs: Vec<Seq>,
) -> TemporalOrder {
    if l_hi < r_lo {
        TemporalOrder::StrictlyBefore {
            min_gap_ns: r_lo - l_hi,
            max_gap_ns: r_hi - l_lo,
            evidence_seqs,
        }
    } else if l_lo > r_hi {
        TemporalOrder::StrictlyAfter {
            min_gap_ns: l_lo - r_hi,
            max_gap_ns: l_hi - r_lo,
            evidence_seqs,
        }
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
