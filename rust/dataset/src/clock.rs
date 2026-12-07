//! Kernel-native clock identities, arbitrary-precision `exact::instant::Precision` intervals,
//! unbounded `exact::num::Int` clock-bridge composition, and positive MECE temporal ordering
//! (`2026-12-07-dataset-fold.md` §§2, 3, 5; zero `i128` overflow, zero duplicate `TimePrecision`).
//!
//! - Uses `exact::instant::Precision` (`step_ns: PosMag` — natively representing 1ns, 1us, 1ms,
//!   5Hz `200ms`, 1s, or any source-stated step!).
//! - Converts directly from `exact::instant::UtcInstant` via [`ClockInstant::from_utc`].
//! - All intervals, multi-hop Dijkstra bridge offsets, widths, and gaps stay arbitrary-precision
//!   `exact::num::{Int, Mag}`.

use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
use std::fmt;

use exact::instant::{Precision, UtcInstant};
use exact::name::Clock;
use exact::num::{Int, Mag, PosMag};
use tape::record::Seq;

use crate::num_util::{
    int_add, int_cmp, int_neg, int_sub, int_to_decimal_string, mag_cmp, mag_to_decimal_string,
};

/// Canonical opaque clock identity unifying `exact::name::Clock` (origin/UTC clocks from `exact`)
/// and local host tape clocks (`HostMonotonic`, `HostWallUtc`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClockId {
    /// Opaque `(registry, code)` bytes extracted directly from `exact::name::Clock::id()`.
    /// Used strictly for equality/routing — NEVER parsed as meaning!
    ExactClock { registry: Vec<u8>, code: Vec<u8> },
    /// A host monotonic clock: strictly comparable only within one `(host_boot, clock_name)`.
    HostMonotonic {
        host_boot: String,
        clock_name: String,
    },
    /// A host wall-clock reading (Unix ns); relates to other clocks strictly via attested bridges.
    HostWallUtc { host: String },
}

impl ClockId {
    pub fn from_exact(clock: &Clock) -> Self {
        ClockId::ExactClock {
            registry: clock.id().registry().to_vec(),
            code: clock.id().code().to_vec(),
        }
    }
}

/// Canonical precision-step constructors backed by `exact::instant::Precision` (`PosMag`).
pub fn precision_ns() -> Precision {
    Precision::of(PosMag::one())
}

pub fn precision_us() -> Precision {
    Precision::of(PosMag::from_u64(1_000).expect("1_000 > 0"))
}

pub fn precision_ms() -> Precision {
    Precision::of(PosMag::from_u64(1_000_000).expect("1_000_000 > 0"))
}

pub fn precision_seconds() -> Precision {
    Precision::of(PosMag::from_u64(1_000_000_000).expect("10^9 > 0"))
}

/// One arbitrary-precision instant `[ticks_ns, ticks_ns + precision.step_ns())` on an explicit
/// [`ClockId`], using `exact::num::Int` and `exact::instant::Precision` directly.
#[derive(Clone, PartialEq, Eq)]
pub struct ClockInstant {
    pub clock: ClockId,
    /// Lower bound of the stated half-open interval `[ticks_ns, ticks_ns + step_ns)`.
    pub ticks_ns: Int,
    pub precision: Precision,
}

impl fmt::Debug for ClockInstant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClockInstant")
            .field("clock", &self.clock)
            .field("ticks_ns", &int_to_decimal_string(&self.ticks_ns))
            .field(
                "step_ns",
                &mag_to_decimal_string(self.precision.step_ns().as_mag()),
            )
            .finish()
    }
}

impl ClockInstant {
    pub fn new(clock: ClockId, ticks_ns: Int, precision: Precision) -> Self {
        ClockInstant {
            clock,
            ticks_ns,
            precision,
        }
    }

    /// Lossless projection from an `exact::instant::UtcInstant` (preserves exact clock bytes,
    /// arbitrary-precision `Int`, and `Precision`).
    pub fn from_utc(utc: &UtcInstant) -> Self {
        ClockInstant {
            clock: ClockId::from_exact(utc.clock()),
            ticks_ns: utc.ticks_ns().clone(),
            precision: utc.precision().clone(),
        }
    }

    /// Half-open interval `[lo, end)` in exact `Int` nanoseconds (`end = ticks_ns + step_ns`).
    pub fn half_open_ns(&self) -> (Int, Int) {
        let end = self.ticks_ns.plus(self.precision.step_ns().as_mag());
        (self.ticks_ns.clone(), end)
    }

    /// Closed interval `[lo, hi]` in exact `Int` nanoseconds (`hi = ticks_ns + step_ns - 1`).
    pub fn closed_ns(&self) -> (Int, Int) {
        let end = self.ticks_ns.plus(self.precision.step_ns().as_mag());
        let hi = int_sub(&end, &Int::of(exact::num::Sign::Pos, Mag::one()));
        (self.ticks_ns.clone(), hi)
    }
}

/// Wrapper implementing `Ord` on `Mag` purely for Dijkstra priority-queue extraction.
#[derive(Clone, PartialEq, Eq)]
struct OrdMag(Mag);

impl Ord for OrdMag {
    fn cmp(&self, other: &Self) -> Ordering {
        mag_cmp(&self.0, &other.0)
    }
}

impl PartialOrd for OrdMag {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Recorded evidence bounding `t_to - t_from in [min_offset_ns, max_offset_ns]` in unbounded `Int`.
#[derive(Clone, PartialEq, Eq)]
pub struct ClockBridge {
    pub from_clock: ClockId,
    pub to_clock: ClockId,
    pub min_offset_ns: Int,
    pub max_offset_ns: Int,
    pub evidence_seqs: Vec<Seq>,
}

impl fmt::Debug for ClockBridge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClockBridge")
            .field("from_clock", &self.from_clock)
            .field("to_clock", &self.to_clock)
            .field("min_offset_ns", &int_to_decimal_string(&self.min_offset_ns))
            .field("max_offset_ns", &int_to_decimal_string(&self.max_offset_ns))
            .field("evidence_seqs", &self.evidence_seqs)
            .finish()
    }
}

/// Why two instants cannot be ordered from the supplied evidence alone.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UncomparableReason {
    UnbridgedClocks { lhs: ClockId, rhs: ClockId },
    UnattestedBridge,
}

/// Positive MECE result of comparing `lhs` against `rhs` in arbitrary-precision `Int`/`Mag`.
#[derive(Clone, PartialEq, Eq)]
pub enum TemporalOrder {
    /// Every instant in `lhs` precedes every instant in `rhs`; gap `rhs - lhs in [min_gap_ns, max_gap_ns]` (`min_gap_ns > 0`).
    StrictlyBefore {
        min_gap_ns: Mag,
        max_gap_ns: Mag,
        evidence_seqs: Vec<Seq>,
    },
    /// Every instant in `lhs` follows every instant in `rhs`; gap `lhs - rhs in [min_gap_ns, max_gap_ns]` (`min_gap_ns > 0`).
    StrictlyAfter {
        min_gap_ns: Mag,
        max_gap_ns: Mag,
        evidence_seqs: Vec<Seq>,
    },
    /// Both instants are exact 1-ns points on the same (or exactly bridged) clock and equal.
    ExactEqual { evidence_seqs: Vec<Seq> },
    /// Intervals overlap: `lhs - rhs in [min_diff_ns, max_diff_ns]`.
    BoundedOverlap {
        min_diff_ns: Int,
        max_diff_ns: Int,
        evidence_seqs: Vec<Seq>,
    },
    /// Supplied evidence does not relate the two clocks; names the acquisition job needed.
    Uncomparable {
        reason: UncomparableReason,
        acquisition_job: String,
    },
}

impl fmt::Debug for TemporalOrder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TemporalOrder::StrictlyBefore {
                min_gap_ns,
                max_gap_ns,
                evidence_seqs,
            } => f
                .debug_struct("StrictlyBefore")
                .field("min_gap_ns", &mag_to_decimal_string(min_gap_ns))
                .field("max_gap_ns", &mag_to_decimal_string(max_gap_ns))
                .field("evidence_seqs", evidence_seqs)
                .finish(),
            TemporalOrder::StrictlyAfter {
                min_gap_ns,
                max_gap_ns,
                evidence_seqs,
            } => f
                .debug_struct("StrictlyAfter")
                .field("min_gap_ns", &mag_to_decimal_string(min_gap_ns))
                .field("max_gap_ns", &mag_to_decimal_string(max_gap_ns))
                .field("evidence_seqs", evidence_seqs)
                .finish(),
            TemporalOrder::ExactEqual { evidence_seqs } => f
                .debug_struct("ExactEqual")
                .field("evidence_seqs", evidence_seqs)
                .finish(),
            TemporalOrder::BoundedOverlap {
                min_diff_ns,
                max_diff_ns,
                evidence_seqs,
            } => f
                .debug_struct("BoundedOverlap")
                .field("min_diff_ns", &int_to_decimal_string(min_diff_ns))
                .field("max_diff_ns", &int_to_decimal_string(max_diff_ns))
                .field("evidence_seqs", evidence_seqs)
                .finish(),
            TemporalOrder::Uncomparable {
                reason,
                acquisition_job,
            } => f
                .debug_struct("Uncomparable")
                .field("reason", reason)
                .field("acquisition_job", acquisition_job)
                .finish(),
        }
    }
}

/// Compare two arbitrary-precision [`ClockInstant`]s given recorded multi-hop [`ClockBridge`]s
/// (globally tightest acyclic attested path by unbounded interval width `(Mag, hops)`).
pub fn compare_instants(
    lhs: &ClockInstant,
    rhs: &ClockInstant,
    bridges: &[ClockBridge],
) -> TemporalOrder {
    let (l_lo, l_hi) = lhs.closed_ns();
    let (r_lo, r_hi) = rhs.closed_ns();

    if lhs.clock == rhs.clock {
        return classify_intervals(&l_lo, &l_hi, &r_lo, &r_hi, Vec::new());
    }

    if let Some((min_off, max_off, evidence_seqs)) =
        find_tightest_attested_bridge_path(&lhs.clock, &rhs.clock, bridges)
    {
        let adj_lo = int_add(&l_lo, &min_off);
        let adj_hi = int_add(&l_hi, &max_off);
        return classify_intervals(&adj_lo, &adj_hi, &r_lo, &r_hi, evidence_seqs);
    }

    if has_unattested_bridge_path(&lhs.clock, &rhs.clock, bridges) {
        return TemporalOrder::Uncomparable {
            reason: UncomparableReason::UnattestedBridge,
            acquisition_job: format!(
                "acquire attested clock-offset exchange between {:?} and {:?}",
                lhs.clock, rhs.clock
            ),
        };
    }

    TemporalOrder::Uncomparable {
        reason: UncomparableReason::UnbridgedClocks {
            lhs: lhs.clock.clone(),
            rhs: rhs.clock.clone(),
        },
        acquisition_job: format!(
            "acquire clock-bridge evidence relating {:?} and {:?}",
            lhs.clock, rhs.clock
        ),
    }
}

#[derive(Clone)]
struct DirectedBridgeEdge {
    to: ClockId,
    min_offset_ns: Int,
    max_offset_ns: Int,
    width_ns: Mag,
    evidence_seqs: Vec<Seq>,
}

fn find_tightest_attested_bridge_path(
    src: &ClockId,
    dst: &ClockId,
    bridges: &[ClockBridge],
) -> Option<(Int, Int, Vec<Seq>)> {
    let mut adj: BTreeMap<ClockId, Vec<DirectedBridgeEdge>> = BTreeMap::new();
    for b in bridges {
        if b.evidence_seqs.is_empty()
            || int_cmp(&b.min_offset_ns, &b.max_offset_ns) == Ordering::Greater
        {
            continue;
        }
        let width_int = int_sub(&b.max_offset_ns, &b.min_offset_ns);
        let width_ns = match width_int {
            Int::Zero => Mag::zero(),
            Int::Of {
                sign: exact::num::Sign::Pos,
                mag,
            } => mag.into_mag(),
            Int::Of {
                sign: exact::num::Sign::Neg,
                mag: _,
            } => continue,
        };
        adj.entry(b.from_clock.clone())
            .or_default()
            .push(DirectedBridgeEdge {
                to: b.to_clock.clone(),
                min_offset_ns: b.min_offset_ns.clone(),
                max_offset_ns: b.max_offset_ns.clone(),
                width_ns: width_ns.clone(),
                evidence_seqs: b.evidence_seqs.clone(),
            });
        // Reverse edge: `t_from - t_to in [-max_offset_ns, -min_offset_ns]`.
        adj.entry(b.to_clock.clone())
            .or_default()
            .push(DirectedBridgeEdge {
                to: b.from_clock.clone(),
                min_offset_ns: int_neg(&b.max_offset_ns),
                max_offset_ns: int_neg(&b.min_offset_ns),
                width_ns,
                evidence_seqs: b.evidence_seqs.clone(),
            });
    }

    let mut best_cost: BTreeMap<ClockId, (OrdMag, usize)> = BTreeMap::new();
    let mut best_state: BTreeMap<ClockId, (Int, Int, BTreeSet<Seq>)> = BTreeMap::new();
    let mut heap: BinaryHeap<Reverse<(OrdMag, usize, ClockId)>> = BinaryHeap::new();

    let zero_cost = (OrdMag(Mag::zero()), 0usize);
    best_cost.insert(src.clone(), zero_cost.clone());
    best_state.insert(src.clone(), (Int::Zero, Int::Zero, BTreeSet::new()));
    heap.push(Reverse((zero_cost.0, zero_cost.1, src.clone())));

    while let Some(Reverse((w, hops, node))) = heap.pop() {
        let popped_cost = (w.clone(), hops);
        if best_cost.get(&node) != Some(&popped_cost) {
            continue;
        }
        if &node == dst {
            let (min_off, max_off, ev_set) = best_state.get(&node)?;
            return Some((
                min_off.clone(),
                max_off.clone(),
                ev_set.iter().copied().collect(),
            ));
        }
        let (cur_min, cur_max, cur_ev) = match best_state.get(&node) {
            Some(s) => s.clone(),
            None => continue,
        };
        if let Some(edges) = adj.get(&node) {
            for edge in edges {
                let next_w = OrdMag(w.0.add(&edge.width_ns));
                let next_min = int_add(&cur_min, &edge.min_offset_ns);
                let next_max = int_add(&cur_max, &edge.max_offset_ns);
                let next_cost = (next_w, hops + 1);
                let improves = match best_cost.get(&edge.to) {
                    None => true,
                    Some(prev) => &next_cost < prev,
                };
                if improves {
                    let mut next_ev = cur_ev.clone();
                    next_ev.extend(edge.evidence_seqs.iter().copied());
                    best_cost.insert(edge.to.clone(), next_cost.clone());
                    best_state.insert(edge.to.clone(), (next_min, next_max, next_ev));
                    heap.push(Reverse((next_cost.0, next_cost.1, edge.to.clone())));
                }
            }
        }
    }
    None
}

fn has_unattested_bridge_path(src: &ClockId, dst: &ClockId, bridges: &[ClockBridge]) -> bool {
    let mut adj: BTreeMap<&ClockId, Vec<&ClockId>> = BTreeMap::new();
    for b in bridges {
        if int_cmp(&b.min_offset_ns, &b.max_offset_ns) == Ordering::Greater {
            continue;
        }
        adj.entry(&b.from_clock).or_default().push(&b.to_clock);
        adj.entry(&b.to_clock).or_default().push(&b.from_clock);
    }
    let mut visited: BTreeSet<&ClockId> = BTreeSet::new();
    let mut queue: VecDeque<&ClockId> = VecDeque::new();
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

fn positive_mag(diff: Int) -> Mag {
    match diff {
        Int::Zero => Mag::zero(),
        Int::Of {
            sign: exact::num::Sign::Pos,
            mag,
        } => mag.into_mag(),
        Int::Of {
            sign: exact::num::Sign::Neg,
            mag: _,
        } => unreachable!("positive_mag called on negative difference"),
    }
}

fn classify_intervals(
    l_lo: &Int,
    l_hi: &Int,
    r_lo: &Int,
    r_hi: &Int,
    evidence_seqs: Vec<Seq>,
) -> TemporalOrder {
    if int_cmp(l_hi, r_lo) == Ordering::Less {
        TemporalOrder::StrictlyBefore {
            min_gap_ns: positive_mag(int_sub(r_lo, l_hi)),
            max_gap_ns: positive_mag(int_sub(r_hi, l_lo)),
            evidence_seqs,
        }
    } else if int_cmp(l_lo, r_hi) == Ordering::Greater {
        TemporalOrder::StrictlyAfter {
            min_gap_ns: positive_mag(int_sub(l_lo, r_hi)),
            max_gap_ns: positive_mag(int_sub(l_hi, r_lo)),
            evidence_seqs,
        }
    } else if l_lo == l_hi && r_lo == r_hi && l_lo == r_lo {
        TemporalOrder::ExactEqual { evidence_seqs }
    } else {
        TemporalOrder::BoundedOverlap {
            min_diff_ns: int_sub(l_lo, r_hi),
            max_diff_ns: int_sub(l_hi, r_lo),
            evidence_seqs,
        }
    }
}
