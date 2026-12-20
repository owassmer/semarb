//! The observation head: what a published series' recorded path says of a fixing on it.
//!
//! A fixing is a publisher's series and the operators its governing text applies to it
//! (`view::terms::Fixing`): PMUS's BRTI markets pay on CF Benchmarks' BRTI, the per-second
//! values in `[T - 60 s, T)` averaged, rounded to two places. The tape carries the series itself:
//! Kalshi relays CF Benchmarks' values, and a relayed value is the publisher's by key (party
//! `("publisher", <publisher>)`, series `(<publisher>, <id>)`, `codec::relay`), the keys the
//! fixing names its series by. So the head joins a claim to its series by key equality.
//!
//! For a fixing at a cut the head states:
//!
//! - the part of the fixing the path already determines, exactly: the values of the window's
//!   seconds already published are summed as the publisher stated them;
//! - the law of the rest, conditioned on the path. An unpublished value is the last published
//!   value moved by a martingale with the per-second variance of the path's own log returns,
//!   taken at every octave of lookback the path holds, so the law is a band over those
//!   variances. Values of one side of the last publication share their increments, so a window's
//!   sum carries `Σ min(dᵢ, dⱼ)` of them: an average over `L` seconds carries `σ²·L/3`, not
//!   `σ²·L`. The sum of the unpublished values is lognormal with that variance and the last
//!   value as its mean;
//! - the rounding the text declares. A threshold on the rounded value is a threshold on the raw
//!   one at the rounding boundary, and the band there holds both readings of a tie;
//! - its error, measured on the path. At each lead the head states its band
//!   with what was published by then, and the window's recorded
//!   values resolve it. The trials of one series and lead octave run one after another, each
//!   stated after the last resolved, so how often the realized value fell at or below each level
//!   of the band is a martingale count, bounded at every trial count at once. The law at a
//!   decision is those bounds, at the band's levels;
//! - how often the recorded series disagrees with the venue statistic for that duration and
//!   closure. Score every statement, and use disjoint windows for the measurement bound.
//!
//! The model's arithmetic is binary floating point: it states probabilities, and every
//! probability it hands on is rounded outward to an exact rational.

use super::{
    credal::{CredalSet, Law as CredalLaw},
    menu::{claim_key, Scoped},
    upstream::{marginal as region_resolution_bounds, Joint},
    Resolution,
};
use exact::{
    amount::ScalarExpr as E,
    instant::UtcInstant,
    num::{Int, Mag, PosMag, PosQ, Sign, Q},
    schema::ParamValue,
};
use reading::{
    formula::{cells, Bindings, Statement, ValueExpr},
    semantic::{
        determination::{port_name, ports, Port},
        egraph::{LoweredClaim, LoweredJointRelation, WallAuthority},
    },
};
use sha2_checkpoint::Digest;
use std::collections::BTreeMap;
use view::encoding::Encoded;
use view::{scoped_key, terms::Fixing, Event, Key};

pub(crate) mod checkpoint;
mod commitment;
mod delta;
mod drivers;
mod graph;
pub(super) mod revisions;
mod maintenance;
mod plans;
mod pricing;
mod regions;
mod source;
pub use source::Source;
mod statistic;
pub use delta::{ForecastDelta, ForecastOutput, SegmentId};
pub use regions::{ConditionalLaw, FixingRegion, Fixings, Forecast, CELL_PLACES};

/// Exact `(party, quantity)`-level necessary condition for any tick readable through
/// [`Source::stream_ticks`]: authoritative fixing publisher streams (`party.0 == PUBLISHER`),
/// indicative bid/ask quote streams (`quote_side`), or option IV/forward instrument streams
/// (`intake::series_meaning`). Skips unrelated high-cardinality venue telemetry streams (such as
/// 400k+ sports game-stat milestones) in `O(1)` without copying or indexing them.
pub(crate) fn is_pricing_relevant_series(party: &Key, quantity: &Key) -> bool {
    party.0 == PUBLISHER || drivers::is_surface_or_quote_series(party, quantity)
}

/// Exact tick-level predicate for [`Source::stream_ticks`] consumers.
pub(crate) fn is_pricing_relevant_tick(
    key: &view::state::StreamTickKey,
    tick: &view::StreamTickState,
) -> bool {
    key.0 .0 == PUBLISHER || drivers::is_surface_or_quote_tick(key, tick)
}

/// A published series: its publisher, by its key in the registry of publishers, and the
/// publisher's own identifier of it. A fixing names its series this way, and so does a tick
/// relayed under its publisher's name.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Series {
    pub publisher: Key,
    pub id: Vec<u8>,
}

impl Series {
    pub fn of_fixing(fixing: &Fixing) -> Self {
        Self {
            publisher: fixing.series.publisher.clone(),
            id: fixing.series.id.as_bytes().to_vec(),
        }
    }
}

/// The registry a publisher's key is in, as a fixing and a relayed tick both name it.
const PUBLISHER: &[u8] = b"publisher";

/// A window's closure: which of its two ends are in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Closure {
    /// `[T - L, T)`.
    StartClosedEndOpen,
    /// `(T - L, T]`.
    StartOpenEndClosed,
}

/// What a fixing's operators say to do with its series, as far as the head has a law for it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Program {
    /// The end of the averaging window, in milliseconds of the UTC clock.
    pub end_ms: i64,
    /// Its length in whole seconds.
    pub seconds: i64,
    pub closure: Closure,
    /// Decimal rounding applied to the mean (`places` and tie-breaking mode); none where the
    /// text states no rounding.
    pub rounding: Option<view::terms::FixingRounding>,
    trim: [u64; 2],
    running: Option<(bool, i64)>,
}

/// Why the head states no law for a fixing.
pub type Refusal = &'static str;

fn key(registry: &[u8], code: &[u8]) -> Key {
    (registry.to_vec(), code.to_vec())
}

fn param<'a>(op: &'a view::terms::Operator, name: &[u8]) -> Result<&'a ParamValue, Refusal> {
    op.params
        .get(&key(b"parameter", name))
        .ok_or("an operator the head reads is missing a parameter")
}

fn named(value: &ParamValue) -> Result<&[u8], Refusal> {
    match value {
        // classified(wire_fact): codec::terms states an operator's named value in the "observation value" registry
        ParamValue::Quantity { quantity } if quantity.id().registry() == b"observation value" => {
            Ok(quantity.id().code())
        }
        ParamValue::Quantity { .. }
        | ParamValue::Scalar { .. }
        | ParamValue::Instant { .. }
        | ParamValue::Asset { .. }
        | ParamValue::Flag { .. }
        | ParamValue::Legs { .. }
        | ParamValue::Agreement { .. }
        | ParamValue::Source { .. }
        | ParamValue::Inline { .. } => Err("an operator parameter is not a name"),
    }
}

fn whole(value: &ParamValue) -> Result<i64, Refusal> {
    let ParamValue::Scalar { value } = value else {
        return Err("an operator parameter is not a number");
    };
    let floored = value.floored();
    if floored.part != exact::num::Part::Whole {
        return Err("an operator parameter is not a whole number");
    }
    int_i128(&floored.floor)
        .and_then(|n| i64::try_from(n).map_err(|_| "an operator parameter is out of range"))
}

impl Program {
    /// The program of `fixing`: a trailing mean or single-instant observation (`value_at` /
    /// `first_open_session_mid`), followed by optional rounding (`round` / `round_half_up`) and
    /// optional terminal running extremum (`running_max` / `running_min`).
    pub fn of(fixing: &Fixing) -> Result<Self, Refusal> {
        let mut ops = fixing.operators.iter();
        let Some(first) = ops.next() else {
            return Err("the fixing applies no operator to its series");
        };
        let instant_ms_of = |value: &ParamValue| -> Result<i64, Refusal> {
            match value {
                ParamValue::Instant { value } => {
                    let ns = instant_ns(value)?;
                    if ns.rem_euclid(1_000_000) != 0 {
                        return Err("sub-millisecond fixing end");
                    }
                    i64::try_from(ns.div_euclid(1_000_000)).map_err(|_| "a window end out of range")
                }
                ParamValue::Quantity { .. }
                | ParamValue::Scalar { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Agreement { .. }
                | ParamValue::Source { .. }
                | ParamValue::Inline { .. } => Err("a window end is not an instant"),
            }
        };
        let (end_param, end_ms, seconds, closure, trim) = if first.op == key(b"operator", b"trailing_mean") {
            let end_param = param(first, b"end")?;
            let end_ms = instant_ms_of(end_param)?;
            let seconds = whole(param(first, b"seconds")?)?;
            if seconds <= 0 {
                return Err("a window of no seconds");
            }
            let closure = match named(param(first, b"interval")?)? {
                b"start_closed_end_open" => Closure::StartClosedEndOpen,
                b"start_open_end_closed" => Closure::StartOpenEndClosed,
                _ => return Err("the head has no law for the window's closure"),
            };
            let count = |fraction: &ParamValue| -> Result<u64, Refusal> {
                let ParamValue::Scalar { value } = fraction else {
                    return Err("trim fraction is not numeric");
                };
                let samples = value.mul(&Q::from_u64(seconds.unsigned_abs()));
                let n = whole(&ParamValue::Scalar { value: samples })?;
                u64::try_from(n).map_err(|_| "negative trim fraction")
            };
            let trim = match (
                first.params.len(),
                first.params.get(&key(b"parameter", b"trim_lower")),
                first.params.get(&key(b"parameter", b"trim_upper")),
            ) {
                (3, None, None) => [0, 0],
                (5, Some(lo), Some(hi)) => [count(lo)?, count(hi)?],
                _ => return Err("incomplete or unsupported sampling parameters"),
            };
            if trim[0].checked_add(trim[1]).is_none_or(|n| n >= seconds.unsigned_abs()) {
                return Err("trimming removes the whole fixing");
            }
            (end_param, end_ms, seconds, closure, trim)
        } else if first.op == key(b"operator", b"value_at") {
            if first.params.len() != 1 {
                return Err("unsupported value_at parameters");
            }
            let end_param = param(first, b"at")?;
            let end_ms = instant_ms_of(end_param)?;
            (end_param, end_ms, 1, Closure::StartOpenEndClosed, [0, 0])
        } else if first.op == key(b"operator", b"first_open_session_mid") {
            // classified(wire_fact): first_open_session_mid takes observationsTimestamp, lastSeenTimestampNs, unit
            if first.params.len() != 3 || named(param(first, b"lastSeenTimestampNs")?)? != b"at_or_after_session_open" {
                return Err("unsupported first_open_session_mid parameters");
            }
            let unit_code = match param(first, b"unit")? {
                ParamValue::Asset { asset } => asset.id().code(),
                ParamValue::Quantity { quantity } => quantity.id().code(),
                ParamValue::Scalar { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Inline { .. }
                | ParamValue::Source { .. }
                | ParamValue::Agreement { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Legs { .. } => {
                    return Err("first_open_session_mid unit must be an asset or named quantity");
                }
            };
            if unit_code.is_empty() {
                return Err("first_open_session_mid requires non-empty named unit");
            }
            let end_param = param(first, b"observationsTimestamp")?;
            let end_ms = instant_ms_of(end_param)?;
            (end_param, end_ms, 1, Closure::StartOpenEndClosed, [0, 0])
        } else {
            return Err("the head has no law for the fixing's first operator");
        };
        let duration = seconds
            .checked_mul(1000)
            .ok_or("fixing duration overflow")?;
        end_ms
            .checked_sub(duration)
            .and_then(|start| start.checked_sub(1000))
            .ok_or("fixing start overflow")?;
        let mut ops = ops.peekable();
        let rounding = if let Some(round) = ops.next_if(|op| {
            op.op == key(b"operator", b"round") || op.op == key(b"operator", b"round_half_up")
        }) {
            view::terms::FixingRounding::parse(round)?
        } else {
            None
        };
        // A monotone rounding commutes with min/max. Preserve half-grid
        // ambiguity when the terminal comparison is pulled back through it.
        let mut end_ms = end_ms;
        let running = if let Some(extreme) = ops.next() {
            let up = if extreme.op == key(b"operator", b"running_max") {
                true
            } else if extreme.op == key(b"operator", b"running_min") {
                false
            } else {
                return Err("unsupported observation operator");
            };
            // `windows: inside`: only an evaluation instant whose whole trailing window lies in the
            // running window counts, as where only values inside a market's window count.
            let inside = match extreme.params.get(&key(b"parameter", b"windows")) {
                None => false,
                Some(value) if named(value)? == b"inside" => true,
                Some(_) => return Err("unsupported running windows"),
            };
            if extreme.params.len() != 3 + usize::from(inside) || param(extreme, b"end")? != end_param {
                return Err("inconsistent running window");
            }
            let ParamValue::Instant { value } = param(extreme, b"start")? else {
                return Err("running window start is not an instant");
            };
            let start = instant_ns(value)?;
            let end = i128::from(end_ms) * 1_000_000;
            let (first, last) = match named(param(extreme, b"interval")?)? {
                b"start_closed_end_open" => (start, end - 1),
                b"start_open_end_closed" => (start.checked_add(1).ok_or("start overflow")?, end),
                _ => return Err("unsupported running interval"),
            };
            // Evaluation instants are whole UTC seconds. The extrema cache
            // indexes by the first observation of each evaluation window.
            let shift = match (inside, closure) {
                (false, _) => 0,
                (true, Closure::StartOpenEndClosed) => i128::from(seconds.unsigned_abs()) - 1,
                (true, Closure::StartClosedEndOpen) => i128::from(seconds.unsigned_abs()),
            };
            let first_tick = first.div_euclid(1_000_000_000)
                + i128::from(first.rem_euclid(1_000_000_000) != 0)
                + shift;
            let last_tick = last.div_euclid(1_000_000_000);
            if first_tick > last_tick {
                return Err("empty running window");
            }
            end_ms = i64::try_from(last_tick * 1000).map_err(|_| "running end overflow")?;
            let offset = i128::from(closure == Closure::StartOpenEndClosed) * 1000;
            let first_sample = first_tick * 1000 - i128::from(duration) + offset;
            Some((
                up,
                i64::try_from(first_sample).map_err(|_| "running start overflow")?,
            ))
        } else {
            None
        };
        if ops.next().is_some() {
            return Err("unsupported operator after running statistic");
        }
        Ok(Self {
            end_ms,
            seconds,
            closure,
            rounding,
            trim,
            running,
        })
    }

    /// The first and last whole seconds in the window, in UTC milliseconds (`(first_ms, last_ms)`).
    pub fn window_bounds(&self) -> (i64, i64) {
        // classified(wire_fact): milliseconds in a second
        let sec_ms = 1000i64;
        let start = self.end_ms - self.seconds * sec_ms;
        let (lo, hi) = match self.closure {
            Closure::StartClosedEndOpen => (start, self.end_ms - 1),
            Closure::StartOpenEndClosed => (start + 1, self.end_ms),
        };
        let first = lo.div_euclid(sec_ms) + i64::from(lo.rem_euclid(sec_ms) != 0);
        let last = hi.div_euclid(sec_ms);
        (first * sec_ms, last * sec_ms)
    }

    /// The whole seconds in the window, as milliseconds of the UTC clock, in order.
    pub fn window(&self) -> Vec<i64> {
        let (first_ms, last_ms) = self.window_bounds();
        if last_ms < first_ms {
            return Vec::new();
        }
        // classified(wire_fact): milliseconds in a second
        let sec_ms = 1000i64;
        ((first_ms / sec_ms)..=(last_ms / sec_ms))
            .map(|s| s * sec_ms)
            .collect()
    }

    /// The final whole second inside the window, in UTC milliseconds (`window().last()`).
    pub fn last_second_ms(&self) -> i64 {
        self.window_bounds().1
    }
}

/// A count as the nearest float: exact below 2^53, which every count here is.
fn f(n: u64) -> f64 {
    let hi = u32::try_from(n >> 32).expect("the high half of a u64 fits 32 bits");
    let lo = u32::try_from(n & 0xffff_ffff).expect("the low half of a u64 fits 32 bits");
    // classified(wire_fact): 2^32
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

/// A count as the nearest float, for the bounds other heads state from counts.
pub(crate) fn f_count(n: u64) -> f64 {
    f(n)
}

/// The share of a risk the k-th to appear takes, as its divisor: `(k+1)(k+2)`.
pub(crate) fn fk(k: u64) -> f64 {
    (f(k) + 1.0) * (f(k) + 2.0)
}

/// A signed count as the nearest float.
fn fi(n: i64) -> f64 {
    let m = f(n.unsigned_abs());
    if n < 0 {
        -m
    } else {
        m
    }
}

/// A length as the nearest float.
fn fu(n: usize) -> f64 {
    f(u64::try_from(n).expect("a length fits 64 bits"))
}

/// A length as a count.
fn count(n: usize) -> u64 {
    u64::try_from(n).expect("a length fits 64 bits")
}

/// `p · GRID`, for `p` in `(0, 1)`, rounded down or up to a whole number, from the float's own
/// bits: `p = mantissa · 2^(exponent - 1075)`.
fn on_grid(p: f64, ceil: bool) -> u64 {
    let bits = p.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    let fraction = bits & ((1u64 << 52) - 1);
    let (mantissa, exponent) = if exponent == 0 {
        (fraction, 1)
    } else {
        (fraction | (1u64 << 52), exponent)
    };
    let scaled = u128::from(mantissa) * u128::from(GRID);
    // `p < 1`, so the exponent is below 1023 and the shift is at least 53.
    let shift = u32::try_from(1075 - exponent).expect("an exponent of a float in (0, 1)");
    let Some(whole) = scaled.checked_shr(shift) else {
        return u64::from(ceil && scaled != 0);
    };
    let exact = whole << shift == scaled;
    let n = whole + u128::from(ceil && !exact);
    u64::try_from(n).expect("at most the grid")
}

fn mag_f64(m: &Mag) -> f64 {
    let mut out = 0.0;
    let mut scale = 1.0;
    for i in 0..m.limb_len() {
        out += f(m.limb_at(i)) * scale;
        // classified(wire_fact): a limb is base 2^64
        scale *= 18_446_744_073_709_551_616.0;
    }
    out
}

/// A rational as the nearest binary float the arithmetic allows: for the model's statistics,
/// never for a value the head states exactly.
pub fn q_f64(q: &Q) -> f64 {
    match q {
        Q::Zero => 0.0,
        Q::Of { sign, size } => {
            let v = mag_f64(size.numer().as_mag()) / mag_f64(size.denom().as_mag());
            match sign {
                Sign::Pos => v,
                Sign::Neg => -v,
            }
        }
    }
}

pub(crate) fn int_i128(i: &Int) -> Result<i128, Refusal> {
    match i {
        Int::Zero => Ok(0),
        Int::Of { sign, mag } => {
            let m = mag.as_mag();
            // classified(wire_fact): i128 holds at most two 64-bit magnitude limbs
            if m.limb_len() > 2 {
                return Err("an integer out of range");
            }
            let v = u128::from(m.limb_at(0)) | (u128::from(m.limb_at(1)) << 64);
            let v = i128::try_from(v).map_err(|_| "an integer out of range")?;
            Ok(match sign {
                Sign::Pos => v,
                Sign::Neg => -v,
            })
        }
    }
}

fn instant_ns(at: &UtcInstant) -> Result<i128, Refusal> {
    int_i128(at.ticks_ns())
}

// classified(wire_fact): IEEE 754 binary64 carries 53 significant bits, so a grid of 2^-60 holds every probability at or above 2^-7 the arithmetic states, exactly
/// The grid probabilities are stated on, `2^-60`: the head rounds outward to it.
pub(super) const GRID: u64 = 1 << 60;

/// `p` rounded down onto the `2^-60` grid in `0..=GRID`.
pub(super) fn down_grid(p: f64) -> u64 {
    if p.is_nan() || p <= 0.0 {
        return 0;
    }
    if p >= 1.0 {
        return GRID;
    }
    on_grid(p, false)
}

/// `p` rounded up onto the `2^-60` grid in `0..=GRID`.
pub(super) fn up_grid(p: f64) -> u64 {
    if p.is_nan() || p >= 1.0 {
        return GRID;
    }
    if p <= 0.0 {
        return 0;
    }
    on_grid(p, true).min(GRID)
}

/// Exact rational for a `2^-60` grid count `n` in `0..=GRID`, factoring out powers of two before
/// constructing `PosQ` so `gcd` reduces in O(1).
pub(super) fn grid_q(n: u64) -> Q {
    if n == 0 {
        return Q::zero();
    }
    if n >= GRID {
        return Q::one();
    }
    let tz = n.trailing_zeros();
    Q::from_u64_ratio(
        Sign::Pos,
        n >> tz,
        PosMag::from_u64(GRID >> tz).expect("positive"),
    )
}

/// Exact rational for `n / 2^60` reusing prior `PosQ::of` reductions across repeated error/tail
/// grid values (`error`, `GRID - error`) within a forecast pass.
pub(super) fn grid_q_cached(n: u64, cache: &mut std::collections::HashMap<u64, Q>) -> Q {
    if n == 0 {
        return Q::zero();
    }
    if n >= GRID {
        return Q::one();
    }
    if let Some(q) = cache.get(&n) {
        return q.clone();
    }
    let q = grid_q(n);
    cache.insert(n, q.clone());
    q
}

/// `p` as an exact rational at or below it, on the grid, within `[0, 1]`.
pub fn down(p: f64) -> Q {
    grid_q(down_grid(p))
}

/// `p` as an exact rational at or above it, on the grid, within `[0, 1]`.
pub fn up(p: f64) -> Q {
    grid_q(up_grid(p))
}

/// One whole-second point on a published series' path, carrying its exact stated value alongside
/// cached float and O(1) prefix-sum statistics for `count_in` and multi-octave `variance_band`.
#[derive(Clone)]
struct Point {
    value: std::sync::Arc<Q>,
    f: f64,
    sum_f: f64,
    val_count: u64,
    sum_sq_ret: f64,
    ret_count: u64,
}

/// One published series' path: its values at whole seconds, as the publisher stated them, with
/// inline O(1) cumulative count and squared-log-return prefix sums.
#[derive(Clone, Default)]
pub struct Path {
    graph: graph::Graph,
    /// Milliseconds of the UTC clock (a whole second) to the recorded point and prefix sums.
    values: BTreeMap<i64, Point>,
    /// Intermediate publications can forecast the next sample but cannot enter the
    /// contractual per-second sum. Keep their issue phase for like-for-like calibration.
    intermediate: BTreeMap<i64, Q>,
    /// Seconds stated twice with different values: kept as first stated, and counted.
    pub conflicts: u64,
    disputed: std::collections::BTreeSet<i64>,
    extrema: statistic::History,
}

impl Path {
    fn variance_lookback(shortest_ms: i64) -> i64 {
        // classified(estimated_band): variance_band starts its first octave at a minute or the window span.
        shortest_ms.max(60_000)
    }

    fn rebuild_prefix(&mut self) {
        self.extrema = statistic::History::default();
        let mut vc = 0u64;
        let mut sf = 0.0;
        let mut sum_sq = 0.0;
        let mut rc = 0u64;
        let mut prev: Option<(i64, f64)> = None;
        for (&t, p) in &mut self.values {
            vc += 1;
            sf += p.f;
            if let Some((pt, pf)) = prev {
                // classified(wire_fact): consecutive whole seconds are 1,000 ms apart
                if t - pt == 1000 && p.f > 0.0 && pf > 0.0 {
                    let r = p.f.ln() - pf.ln();
                    sum_sq += r * r;
                    rc += 1;
                }
            }
            p.sum_f = sf;
            p.val_count = vc;
            p.sum_sq_ret = sum_sq;
            p.ret_count = rc;
            prev = Some((t, p.f));
        }
    }

    fn note(&mut self, at_ms: i64, value: &Q) {
        if self.value(at_ms).or_else(|| self.intermediate.get(&at_ms)) == Some(value) {
            return;
        }
        let latest = self.last_ms().max(self.intermediate.last_key_value().map(|(&t, _)| t));
        self.graph.changed(latest.is_some_and(|t| at_ms <= t));
        if at_ms.rem_euclid(1000) != 0 {
            if let Some(first) = self.intermediate.get(&at_ms) {
                if first != value {
                    self.conflicts += 1;
                    self.disputed.insert(at_ms);
                }
            } else if self.last_ms().is_none_or(|last| last < at_ms) {
                // A message arriving after the next fixing sample cannot be used to predict it.
                self.intermediate.insert(at_ms, value.clone());
            }
            return;
        }
        match self.values.get(&at_ms) {
            Some(held) if held.value.as_ref() != value => {
                self.conflicts += 1;
                self.disputed.insert(at_ms);
                self.extrema = statistic::History::default();
            }
            Some(_) => {}
            None => {
                let f_val = q_f64(value);
                let tail = self
                    .values
                    .iter()
                    .next_back()
                    .map(|(&pt, p)| (pt, p.f, p.sum_f, p.val_count, p.sum_sq_ret, p.ret_count));
                match tail {
                    None => {
                        self.values.insert(
                            at_ms,
                            Point {
                                value: std::sync::Arc::new(value.clone()),
                                f: f_val,
                                sum_f: f_val,
                                val_count: 1,
                                sum_sq_ret: 0.0,
                                ret_count: 0,
                            },
                        );
                    }
                    Some((pt, pf, sf, vc, sum_sq, rc)) if at_ms > pt => {
                        // classified(wire_fact): consecutive whole seconds are 1,000 ms apart
                        let (next_sq, next_rc) = if at_ms - pt == 1000 && f_val > 0.0 && pf > 0.0 {
                            let r = f_val.ln() - pf.ln();
                            (sum_sq + r * r, rc + 1)
                        } else {
                            (sum_sq, rc)
                        };
                        self.values.insert(
                            at_ms,
                            Point {
                                value: std::sync::Arc::new(value.clone()),
                                f: f_val,
                                sum_f: sf + f_val,
                                val_count: vc + 1,
                                sum_sq_ret: next_sq,
                                ret_count: next_rc,
                            },
                        );
                    }
                    Some(_) => {
                        self.values.insert(
                            at_ms,
                            Point {
                                value: std::sync::Arc::new(value.clone()),
                                f: f_val,
                                sum_f: 0.0,
                                val_count: 0,
                                sum_sq_ret: 0.0,
                                ret_count: 0,
                            },
                        );
                        self.rebuild_prefix();
                    }
                }
            }
        }
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn first_ms(&self) -> Option<i64> {
        self.values.keys().next().copied()
    }

    pub fn last_ms(&self) -> Option<i64> {
        self.values.keys().next_back().copied()
    }

    pub fn value(&self, at_ms: i64) -> Option<&Q> {
        self.values.get(&at_ms).map(|p| p.value.as_ref())
    }

    /// The last value stated at or before `at_ms`.
    pub fn at_or_before(&self, at_ms: i64) -> Option<(i64, &Q)> {
        self.values
            .range(..=at_ms)
            .next_back()
            .map(|(t, p)| (*t, p.value.as_ref()))
    }

    fn point_at_or_before(&self, at_ms: i64) -> Option<(i64, &Point)> {
        self.values
            .range(..=at_ms)
            .next_back()
            .map(|(t, p)| (*t, p))
    }

    /// Count and float sum of recorded whole seconds in `[lo_ms, hi_ms]` in O(log N).
    fn count_and_sum_in(&self, lo_ms: i64, hi_ms: i64) -> (u64, f64) {
        if hi_ms < lo_ms {
            return (0, 0.0);
        }
        let Some((_, hi)) = self.values.range(..=hi_ms).next_back() else {
            return (0, 0.0);
        };
        match self.values.range(..lo_ms).next_back() {
            Some((_, lo)) if hi.val_count >= lo.val_count => {
                (hi.val_count - lo.val_count, hi.sum_f - lo.sum_f)
            }
            Some(_) => (0, 0.0),
            None => (hi.val_count, hi.sum_f),
        }
    }

    /// Count of recorded whole seconds in `[lo_ms, hi_ms]` in O(log N).
    fn count_in(&self, lo_ms: i64, hi_ms: i64) -> u64 {
        self.count_and_sum_in(lo_ms, hi_ms).0
    }

    /// The realized variance per second of the path's log returns between consecutive seconds
    /// stated at or before `at_ms`, over every octave of lookback from `shortest_ms` (the
    /// fixing's own window) that the path holds: the least and the most of them. `None` where no
    /// lookback holds two returns. Evaluated in O(log N) per octave via inline prefix sums.
    pub fn variance_band(&self, at_ms: i64, shortest_ms: i64) -> Option<(f64, f64)> {
        let mut lookback_ms = Self::variance_lookback(shortest_ms);
        let first = self.first_ms()?;
        let hi = self.values.range(..=at_ms).next_back()?.1;
        // classified(wire_fact): variance requires at least two consecutive returns
        if hi.ret_count < 2 {
            return None;
        }
        // classified(estimated_band): require at least 15 returns per variance octave when available
        let min_count: u64 = if hi.ret_count >= 15 { 15 } else { 2 };
        let mut band: Option<(f64, f64)> = None;
        loop {
            let from = at_ms - lookback_ms;
            // A consecutive 1-second return `(t - 1000, t)` lies in `[from, at_ms]` iff
            // `t >= from + 1000` and `t <= at_ms`.
            // classified(wire_fact): consecutive whole seconds are 1,000 ms apart
            let (sum, count) = match self.values.range(..(from + 1000)).next_back() {
                Some((_, lo)) if hi.ret_count >= lo.ret_count => (
                    (hi.sum_sq_ret - lo.sum_sq_ret).max(0.0),
                    hi.ret_count - lo.ret_count,
                ),
                Some(_) => (0.0, 0),
                None => (hi.sum_sq_ret, hi.ret_count),
            };
            if count >= min_count {
                let v = sum / f(count);
                band = Some(match band {
                    None => (v, v),
                    Some((lo, hi_v)) => (lo.min(v), hi_v.max(v)),
                });
            }
            if from <= first {
                return band;
            }
            // classified(wire_fact): lookback scales in octaves (powers of two)
            lookback_ms *= 2;
        }
    }
}

/// The law of a fixing at a cut, before calibration: the exact part and the band of the rest.
#[derive(Clone)]
pub struct Law {
    pub program: Program,
    /// Seconds of the window.
    pub n_window: u64,
    /// Seconds of the window already published, and the exact sum of their values when every
    /// second of the window is published (`None` while unpublished seconds remain).
    pub n_observed: u64,
    pub observed_sum: Option<Q>,
    /// Shared by every strike that inverts this partially observed fixing.
    partial_sum: std::sync::Arc<std::sync::OnceLock<Q>>,
    pub observed_sum_f64: f64,
    /// The last published value and its instant.
    pub reference_ms: i64,
    pub reference: f64,
    /// The band of the log-variance of the mean of the unpublished values.
    pub s2_lo: f64,
    pub s2_hi: f64,
    /// True when the band above comes from actual consecutive returns.
    realized_variance: bool,
    /// Span of recorded series history up to valuation time, in seconds.
    history_seconds: f64,
    /// Sum of common exposure times divided by the square of the remaining sample count.
    exposure_seconds: f64,
}

/// Evaluate `band` directly from its scalar parameters without constructing a `Law`.
fn band_scalar(
    n_window: u64,
    n_observed: u64,
    observed_sum_f64: f64,
    reference: f64,
    s2_lo: f64,
    s2_hi: f64,
    c: f64,
) -> (f64, f64) {
    let n_u = f(n_window - n_observed);
    let rhs = f(n_window) * c - observed_sum_f64;
    if rhs <= 0.0 {
        return (0.0, 0.0);
    }
    let Ok(model) = super::upstream::Lognormal::new((reference, reference), (s2_lo, s2_hi)) else {
        // Invalid model coordinates cannot provide evidence for either side of the knot.
        return (0.0, 1.0);
    };
    model.cdf(rhs / n_u)
}

impl Law {
    /// The law of `program` given the path as it stands at `at_ms`: only values stated at or
    /// before it are read.
    pub fn at(program: &Program, path: &Path, at_ms: i64) -> Result<Self, Refusal> {
        let (first_ms, last_ms) = program.window_bounds();
        // classified(wire_fact): milliseconds in a second
        let sec_ms = 1000i64;
        let n_window = if last_ms < first_ms {
            0
        } else {
            u64::try_from((last_ms - first_ms) / sec_ms + 1)
                .map_err(|_| "window length out of range")?
        };
        // A publisher can start between settlement samples. Its most recent
        // observation supplies the forecast anchor even before the first sample
        // that is eligible to enter the fixing sum.
        let (reference_ms, reference) = path
            .point_at_or_before(at_ms)
            .map(|(ms, point)| (ms, point.f))
            .into_iter()
            .chain(
                path.intermediate
                    .range(..=at_ms)
                    .next_back()
                    .map(|(&ms, q)| (ms, q_f64(q))),
            )
            .max_by_key(|(ms, _)| *ms)
            .ok_or("no value of the series by the cut")?;
        let obs_hi = last_ms.min(at_ms);
        let n_observed = path.count_in(first_ms, obs_hi);
        let n_unobserved = n_window - n_observed;
        // An incomplete forecast reads the entire variance history. A completed window only
        // reads its own samples: a dispute outside that window cannot change its mean.
        let start = if n_unobserved == 0 {
            first_ms
        } else {
            i64::MIN
        };
        let end = if n_unobserved == 0 { last_ms } else { at_ms };
        if start <= end
            && path
                .disputed
                .range(start..=end)
                .any(|ms| n_unobserved != 0 || ms.rem_euclid(sec_ms) == 0)
        {
            return Err("contradictory publisher values in fixing evidence");
        }
        if n_unobserved == 0 {
            let mut q_sum = Q::zero();
            let mut f_sum = 0.0;
            for (_, p) in path.values.range(first_ms..=last_ms) {
                q_sum = q_sum.add(&p.value);
                f_sum += p.f;
            }
            return Ok(Self {
                program: program.clone(),
                n_window,
                n_observed,
                observed_sum: Some(q_sum),
                partial_sum: Default::default(),
                observed_sum_f64: f_sum,
                reference_ms,
                reference,
                s2_lo: 0.0,
                s2_hi: 0.0,
                realized_variance: false,
                history_seconds: 0.0,
                exposure_seconds: 0.0,
            });
        }
        if !reference.is_finite() || reference <= 0.0 {
            return Err("log returns require a finite positive reference");
        }
        let expected_past = if obs_hi < first_ms {
            0
        } else {
            u64::try_from((obs_hi - first_ms) / sec_ms + 1)
                .map_err(|_| "window length out of range")?
        };
        let (observed_sum_f64, shared) = if n_observed == expected_past {
            let f_sum = if n_observed == 0 {
                0.0
            } else {
                path.values.range(first_ms..=obs_hi).map(|(_, p)| p.f).sum()
            };
            let first_unobs =
                first_ms + i64::try_from(n_observed).map_err(|_| "count out of range")? * sec_ms;
            // classified(wire_fact): milliseconds in a second
            let start_d = fi(first_unobs - reference_ms) / 1000.0;
            (f_sum, shared_sum_contiguous(start_d, n_unobserved))
        } else {
            let mut f_sum = 0.0;
            let mut ahead: Vec<f64> = Vec::new();
            let mut behind: Vec<f64> = Vec::new();
            let mut s = first_ms;
            while s <= last_ms {
                match path.values.get(&s) {
                    Some(p) if s <= at_ms => {
                        f_sum += p.f;
                    }
                    Some(_) | None => {
                        // classified(wire_fact): milliseconds in a second
                        let d = fi(s - reference_ms) / 1000.0;
                        if d >= 0.0 {
                            ahead.push(d);
                        } else {
                            behind.push(-d);
                        }
                    }
                }
                s += sec_ms;
            }
            (f_sum, shared_sum(&mut ahead) + shared_sum(&mut behind))
        };
        let realized = path.variance_band(at_ms, program.seconds * sec_ms);
        let (v_lo, v_hi) = match realized {
            Some(variance) => variance,
            None => drivers::INITIAL_VARIANCE,
        };
        let history_seconds = match path.first_ms() {
            // classified(wire_fact): milliseconds in a second
            Some(first) if at_ms > first => fi(at_ms - first) / 1000.0,
            _ => 0.0,
        };
        let n = f(n_unobserved);
        let (s2_lo, s2_hi) = (
            (v_lo * shared / (n * n)).ln_1p(),
            (v_hi * shared / (n * n)).ln_1p(),
        );
        Ok(Self {
            program: program.clone(),
            n_window,
            n_observed,
            observed_sum: None,
            partial_sum: Default::default(),
            observed_sum_f64,
            reference_ms,
            reference,
            s2_lo,
            s2_hi,
            realized_variance: realized.is_some(),
            history_seconds,
            exposure_seconds: shared / (n * n),
        })
    }

    /// The exact mean where every second of the window is published.
    pub fn exact_mean(&self) -> Option<Q> {
        let sum = self.observed_sum.as_ref()?;
        if self.n_observed != self.n_window || self.n_window == 0 {
            return None;
        }
        let n = PosQ::whole(PosMag::from_u64(self.n_window)?);
        Some(sum.over(Sign::Pos, &n))
    }

    /// The band of `P(mean <= c)`: the least and the most over the variance band.
    pub fn band(&self, c: f64) -> (f64, f64) {
        if let Some(mean) = self.exact_mean() {
            let m = q_f64(&mean);
            let p = if m <= c { 1.0 } else { 0.0 };
            return (p, p);
        }
        band_scalar(
            self.n_window,
            self.n_observed,
            self.observed_sum_f64,
            self.reference,
            self.s2_lo,
            self.s2_hi,
            c,
        )
    }

    /// The raw mean's threshold at which `fixing < k` (`strict`) or `fixing <= k` turns, and
    /// whether an exact tie at that threshold is excluded from the lower side (`Some(true)`
    /// upward, `Some(false)` downward, `None` ambiguous under tie-unspecified `Nearest`).
    pub fn boundary_tie(&self, k: &Q, strict: bool) -> Result<(Q, Option<bool>), Refusal> {
        match self.program.rounding {
            None => Ok((k.clone(), Some(strict))),
            Some(round) => Ok(round.boundary(k, strict)),
        }
    }

    /// The raw mean's threshold at which `fixing < k` (`strict`) or `fixing <= k` turns: the
    /// rounding boundary below the knot's grid value, or the knot where no rounding is declared.
    pub fn boundary(&self, k: &Q, strict: bool) -> Result<Q, Refusal> {
        Ok(self.boundary_tie(k, strict)?.0)
    }
}

fn ten_pow(places: u32) -> Result<PosQ, Refusal> {
    let mut m = PosMag::one();
    for _ in 0..places {
        m = m.mul(&PosMag::from_u64(10).ok_or("ten")?);
    }
    Ok(PosQ::whole(m))
}

/// `Σᵢ Σⱼ min(dᵢ, dⱼ)` for the distances of one side of the last publication: each distance is
/// the least of its pairs with every greater one, twice, and of itself once.
fn shared_sum(d: &mut [f64]) -> f64 {
    d.sort_by(f64::total_cmp);
    let n = d.len();
    d.iter()
        .enumerate()
        .map(|(k, &x)| x * fu(2 * (n - k - 1) + 1))
        .sum()
}

/// Closed-form `Σᵢ Σⱼ min(dᵢ, dⱼ)` for `m` consecutive 1-second distances `start_d, start_d + 1, ...`.
fn shared_sum_contiguous(start_d: f64, m: u64) -> f64 {
    if m == 0 {
        return 0.0;
    }
    let mf = f(m);
    // classified(wire_fact): exact algebra Σ_{k=0}^{m-1} (start_d + k)(2(m - 1 - k) + 1) = start_d*m^2 + (m-1)*m*(2m-1)/6
    start_d * mf * mf + (mf - 1.0) * mf * (2.0 * mf - 1.0) / 6.0
}

/// The levels of the band the calibration counts at: a grid even in log odds, so its tails are
/// as fine as its middle.
fn levels() -> &'static [f64] {
    // classified(estimated_band): calibration samples log odds from -24 to 24 in quarter steps.
    static GRID: std::sync::LazyLock<Vec<f64>> = std::sync::LazyLock::new(|| {
        (-96..=96).map(|k: i32| 1.0 / (1.0 + (-f64::from(k) / 4.0).exp())).collect()
    });
    &GRID
}

/// `kl(a, b)` of two Bernoulli laws.
fn kl(a: f64, b: f64) -> f64 {
    let term = |x: f64, y: f64| if x <= 0.0 { 0.0 } else { x * (x / y).ln() };
    term(a, b) + term(1.0 - a, 1.0 - b)
}

/// The most and the least a chance can be given `hits` of `n`, at `log(1/δ)` of confidence
/// (Chernoff's bound in Kullback–Leibler form, which holds for a martingale count: the
/// average of conditional chances is what it bounds).
pub(crate) fn kl_bounds(n: u64, hits: u64, log_inv_delta: f64) -> (f64, f64) {
    if n == 0 {
        return (0.0, 1.0);
    }
    let p = f(hits) / f(n);
    let budget = log_inv_delta / f(n);
    let search = |mut lo: f64, mut hi: f64, upper: bool| -> f64 {
        // Bisection to 2^-60.
        for _ in 0..60 {
            let mid = 0.5 * (lo + hi);
            if kl(p, mid) <= budget {
                if upper {
                    lo = mid;
                } else {
                    hi = mid;
                }
            } else if upper {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        if upper {
            hi
        } else {
            lo
        }
    };
    let upper = if p >= 1.0 { 1.0 } else { search(p, 1.0, true) };
    let lower = if p <= 0.0 { 0.0 } else { search(0.0, p, false) };
    (lower, upper)
}

/// The trials of one series at one octave of lead, and their counts at each level.
#[derive(Clone)]
pub struct Stratum {
    /// Position of the predictor between two contractual one-second observations.
    phase_ms: i64,
    /// Its order of first appearance among the head's strata: its share of the risk.
    pub first: u64,
    pub lead_ms: i64,
    /// The next trial's prediction instant.
    next_ms: Option<i64>,
    pub trials: u64,
    /// Trials whose window was not wholly recorded: never resolved, so never counted.
    pub unresolved: u64,
    /// Per level: trials whose realized mean fell at or below the band's upper and lower
    /// distribution functions' quantile at that level.
    upper_hits: Vec<u64>,
    lower_hits: Vec<u64>,
}

/// The octave of a lead in seconds, and the lead its trials are stated at.
pub fn octave(lead_ms: i64) -> u32 {
    let seconds = (lead_ms / 1000).max(1).unsigned_abs();
    63 - seconds.leading_zeros()
}

fn octave_lead_ms(k: u32) -> i64 {
    if k == 0 {
        1000
    } else {
        // The middle of the octave: 1.5 · 2^k seconds.
        3 * (1i64 << (k - 1)) * 1000
    }
}

impl Stratum {
    fn new(first: u64, k: u32, phase_ms: i64) -> Self {
        let n = levels().len();
        Self {
            phase_ms,
            first,
            lead_ms: octave_lead_ms(k),
            next_ms: None,
            trials: 0,
            unresolved: 0,
            upper_hits: vec![0; n],
            lower_hits: vec![0; n],
        }
    }

    /// Run every trial whose final window second has been published by `at_ms`.
    /// Each trial is stated `lead_ms` before the window's final second so even octave 0
    /// (`lead_ms = 1000 ms`) always leaves at least one unpublished second (never calibrating
    /// an already-exact point mass under floating-point rounding). Uses zero-allocation cached
    /// `f64` scans, closed-form `shared_sum`, and O(log G) difference-array level updates.
    fn advance(&mut self, path: &Path, template: &Program, at_ms: i64) {
        let Some(first) = path.first_ms() else {
            return;
        };
        // Trials are anchored to the publication grid, independent of the
        // decision clock, snapshot frequency and the age of the process.
        let sec_ms = 1000i64;
        let window_ms = template.seconds * sec_ms;
        let end_offset = template.end_ms - template.last_second_ms();
        let mut t = match self.next_ms {
            Some(next) => next,
            None => first + window_ms,
        };
        if t + self.lead_ms > at_ms {
            return;
        }
        let levels = levels();
        let mut upper_diff = vec![0u64; levels.len()];
        let mut lower_diff = vec![0u64; levels.len()];
        loop {
            let last_sec = t + self.lead_ms;
            if last_sec > at_ms {
                break;
            }
            let program = Program {
                end_ms: last_sec + end_offset,
                ..template.clone()
            };
            let (first_ms, last_ms) = program.window_bounds();
            let n_window = if last_ms < first_ms {
                0
            } else if let Ok(v) = u64::try_from((last_ms - first_ms) / sec_ms + 1) {
                v
            } else {
                self.unresolved += 1;
                t = last_sec;
                continue;
            };
            let (n_in_window, total_sum) = path.count_and_sum_in(first_ms, last_ms);
            if n_window == 0 || n_in_window != n_window {
                self.unresolved += 1;
                t = last_sec;
                continue;
            }
            let reference_ms = t + self.phase_ms;
            let reference = if self.phase_ms == 0 {
                path.values.get(&t).map(|p| p.f)
            } else {
                path.intermediate.get(&reference_ms).map(q_f64)
            };
            let Some(reference) = reference.filter(|x| x.is_finite() && *x > 0.0) else {
                self.unresolved += 1;
                t = last_sec;
                continue;
            };
            let Some((v_lo, v_hi)) = path.variance_band(t, window_ms) else {
                self.unresolved += 1;
                t = last_sec;
                continue;
            };
            let (n_observed, observed_sum) = path.count_and_sum_in(first_ms, last_ms.min(t));
            let n_unobserved = n_window - n_observed;
            if n_unobserved == 0 {
                self.unresolved += 1;
                t = last_sec;
                continue;
            }
            let Ok(n_obs_i64) = i64::try_from(n_observed) else {
                self.unresolved += 1;
                t = last_sec;
                continue;
            };
            let first_unobs = first_ms + n_obs_i64 * sec_ms;
            // classified(wire_fact): milliseconds in a second
            let start_d = fi(first_unobs - reference_ms) / 1000.0;
            let shared = shared_sum_contiguous(start_d, n_unobserved);
            let nu = f(n_unobserved);
            let s2_lo = (v_lo * shared / (nu * nu)).ln_1p();
            let s2_hi = (v_hi * shared / (nu * nu)).ln_1p();
            let mean = total_sum / f(n_window);
            let (lo, hi) = band_scalar(
                n_window,
                n_observed,
                observed_sum,
                reference,
                s2_lo,
                s2_hi,
                mean,
            );
            self.trials += 1;
            if !hi.is_nan() {
                let iu = levels.partition_point(|&p| p < hi);
                if iu < upper_diff.len() {
                    upper_diff[iu] += 1;
                }
            }
            if !lo.is_nan() {
                let il = levels.partition_point(|&p| p < lo);
                if il < lower_diff.len() {
                    lower_diff[il] += 1;
                }
            }
            t = last_sec;
        }
        let mut acc_u = 0u64;
        let mut acc_l = 0u64;
        for i in 0..levels.len() {
            acc_u += upper_diff[i];
            acc_l += lower_diff[i];
            self.upper_hits[i] += acc_u;
            self.lower_hits[i] += acc_l;
        }
        self.next_ms = Some(t);
    }

    /// At the grid level nearest `level`: that level, and the shares of trials whose realized
    /// mean fell at or below the band's upper and lower distribution functions' quantile there.
    pub fn shares(&self, level: f64) -> (f64, f64, f64) {
        let levels = levels();
        let mut j = 0;
        for (i, &p) in levels.iter().enumerate() {
            if (p - level).abs() < (levels[j] - level).abs() {
                j = i;
            }
        }
        if self.trials == 0 {
            return (levels[j], 0.0, 0.0);
        }
        let n = f(self.trials);
        (levels[j], f(self.upper_hits[j]) / n, f(self.lower_hits[j]) / n)
    }

    /// Horizon-aware empirical-residual calibration of `P(mean <= c)` from the model band
    /// `(lo, hi)`. Shrinks the jump prior as calibrated trials pass and widens immediately
    /// outward whenever realized hit frequencies breach the model band.
    fn calibrated(&self, lo: f64, hi: f64, exposure_seconds: f64, risk: f64) -> (f64, f64) {
        let levels = levels();
        let n = self.trials;
        let jump = drivers::jump_mass(exposure_seconds, n);
        let mut c_lo = (1.0 - jump) * lo;
        let mut c_hi = (1.0 - jump) * hi + jump;
        if n > 0 {
            let nf = f(n);
            let total = drivers::PRIOR_WINDOWS + nf;
            let w_emp = nf / total;
            // classified(estimated_band): risk-scaled sigma multiplier applied only when realized hits breach model band
            let z = (2.0 * (1.0 / risk.clamp(1e-6, 0.5)).ln()).sqrt().min(2.5);
            if let Some(j) = levels.iter().position(|&p| p >= hi) {
                let target_hi = levels[j];
                let emp_hi = f(self.upper_hits[j]) / nf;
                let excess = (emp_hi - target_hi).max(0.0);
                let se = (target_hi * (1.0 - target_hi) / nf).sqrt();
                if excess > se {
                    let adj = hi + w_emp * excess + z * (excess - se).min(se);
                    c_hi = c_hi.max(adj).min(1.0);
                }
            }
            if let Some(j) = levels.iter().rposition(|&p| p <= lo) {
                let target_lo = levels[j];
                let emp_lo = f(self.lower_hits[j]) / nf;
                let excess = (target_lo - emp_lo).max(0.0);
                let se = (target_lo * (1.0 - target_lo) / nf).sqrt();
                if excess > se {
                    let adj = lo - w_emp * excess - z * (excess - se).min(se);
                    c_lo = c_lo.min(adj).max(0.0);
                }
            }
        }
        (c_lo.max(0.0), c_hi.min(1.0))
    }
}

/// All window comparisons remain observable. Only disjoint windows form trials
/// for the measurement law. Select them by their clock alone, before scoring.
#[derive(Clone, Default)]
pub struct Agreement {
    pub first: u64,
    pub compared: u64,
    pub disagreed: u64,
    pub trials: u64,
    pub misses: u64,
    last_sample_ms: Option<i64>,
    /// Statements whose label states no rounding: never compared.
    pub unstated: u64,
}

/// A venue's statement of a trailing mean of a series: its length and closure, at its end, and
/// the places the venue rounded it to, to the nearest, where its label states them.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Statistic {
    seconds: i64,
    closure: Closure,
    places: Option<u32>,
}

/// Read a statistic's label by its grammar, whole tokens:
/// `trailing_mean <seconds> <closure> [quarter_hour] [round <places>]`. A statistic over a
/// calendar's windows (Kalshi's quarter-hour minute) is the same mean at its window's end.
fn statistic(label: &str) -> Option<Statistic> {
    let mut tokens = label.split_whitespace().peekable();
    if tokens.next()? != "trailing_mean" {
        return None;
    }
    let seconds: i64 = match tokens.next()?.parse() {
        Ok(seconds) => seconds,
        Err(_) => return None,
    };
    let closure = match tokens.next()? {
        "start_closed_end_open" => Closure::StartClosedEndOpen,
        "start_open_end_closed" => Closure::StartOpenEndClosed,
        _ => return None,
    };
    if tokens.peek() == Some(&"quarter_hour") {
        tokens.next();
    }
    let places = match tokens.next() {
        None => None,
        Some("round") => match tokens.next()?.parse() {
            Ok(places) => Some(places),
            Err(_) => return None,
        },
        Some(_) => return None,
    };
    if tokens.next().is_some() {
        return None;
    }
    Some(Statistic {
        seconds,
        closure,
        places,
    })
}

/// A frozen decision read. The tally retains exclusive ownership of training.
pub struct PricingSnapshot(Head);

impl std::ops::Deref for PricingSnapshot {
    type Target = Head;

    fn deref(&self) -> &Head {
        &self.0
    }
}

struct LawState<'a> {
    paths: &'a BTreeMap<Series, Path>,
    agreements: &'a BTreeMap<(Series, i64, Closure), Agreement>,
    units: &'a BTreeMap<Series, exact::unit::UnitSpec>,
    incompatible: &'a std::collections::BTreeSet<Series>,
    risk: f64,
}

/// The observation head.
#[derive(Clone)]
pub struct Head {
    // Immutable decision projections deliberately omit open training trials.
    // Even a clone of such a read cannot become a recovery authority.
    pricing_only: bool,
    commitment: commitment::Commitment,
    outputs: maintenance::Engine,
    signals: maintenance::Signals,
    plans: plans::Plans,
    public: drivers::Public,
    anchors: drivers::Anchors,
    pub paths: BTreeMap<Series, Path>,
    /// Venue statements of a trailing mean awaiting their window's values: the series, the
    /// window (with the places the statement is rounded to) and the stated value.
    pending: Vec<(Series, Program, Q)>,
    pub agreement: BTreeMap<(Series, i64, Closure), Agreement>,
    pub strata: BTreeMap<(Series, i64, Closure, u32, i64), Stratum>,
    evidence: sha2_checkpoint::Sha256,
    encoding: Vec<u8>,
    units: BTreeMap<Series, exact::unit::UnitSpec>,
    incompatible: std::collections::BTreeSet<Series>,
    /// The head's share of the desk's total evidence risk.
    risk: f64,
}

impl Head {
    /// A head that states its laws at `risk`, its share of the desk's total evidence risk:
    /// half for publication forecasts and half for adaptive relationship discovery.
    pub fn new(risk: &Q) -> Self {
        Self {
            pricing_only: false,
            commitment: Default::default(),
            outputs: maintenance::Engine::default(),
            signals: maintenance::Signals::default(),
            plans: plans::Plans::default(),
            public: drivers::Public::new(q_f64(risk) / 2.0),
            anchors: drivers::Anchors::default(),
            paths: BTreeMap::new(),
            pending: Vec::new(),
            agreement: BTreeMap::new(),
            strata: BTreeMap::new(),
            evidence: sha2_checkpoint::Sha256::new(),
            encoding: Vec::new(),
            units: BTreeMap::new(),
            incompatible: std::collections::BTreeSet::new(),
            risk: q_f64(risk) / 2.0,
        }
    }

    /// Drop in-flight anchor windows and basis across a run boundary or restart.
    pub fn interrupt_market(&mut self) {
        self.anchors = drivers::Anchors::new(None);
        self.public.reset_basis();
    }

    /// Whether the listing `key` names is indexed for observation.
    pub fn indexes_listing(&self, key: &view::Key) -> bool {
        self.public.indexes(key)
    }

    /// Index the listings and books `view` declares that the receipts this crossed would have
    /// declared ([`drivers::Public`]).
    pub fn reindex(&mut self, view: &view::Folded) {
        self.public.reindex(view);
    }

    pub fn observe_market(
        &mut self,
        view: &view::Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        self.public.record(
            view,
            &step.events,
            step.cut,
            step.stamp,
            &self.paths,
            &self.units,
        )
    }

    /// A publisher's whole seconds enter the fixing. Intermediate ticks condition the
    /// remaining exposure. Venue statistics are measured against their recorded windows.
    pub fn observe(&mut self, event: &Event) -> Result<(), Refusal> {
        let Event::StreamTick {
            party,
            quantity,
            stream_label,
            value,
            valid_at,
            unit,
        } = event
        else {
            return Ok(());
        };
        let Some(at) = valid_at else {
            return Ok(());
        };
        let ns = instant_ns(at)?;
        let at_ms =
            i64::try_from(ns.div_euclid(1_000_000)).map_err(|_| "an instant out of range")?;
        let series = Series {
            publisher: key(PUBLISHER, quantity.id().registry()),
            id: quantity.id().code().to_vec(),
        };
        let party = scoped_key(party.id());
        if party == series.publisher {
            if ns.rem_euclid(1_000_000) == 0 {
                self.bind(event, &series, unit);
                let path = self.paths.entry(series.clone()).or_default();
                path.note(at_ms, &unit.quantity(value));
                self.commitment.path(&series, path);
            }
        } else if let Some(stat) = statistic(stream_label) {
            let program = Program {
                end_ms: at_ms,
                seconds: stat.seconds,
                closure: stat.closure,
                rounding: stat.places.map(|places| view::terms::FixingRounding {
                    places,
                    mode: exact::amount::NearestRule::TieOpen,
                }),
                trim: [0, 0],
                running: None,
            };
            self.bind(event, &series, unit);
            self.pending.push((series, program, unit.quantity(value)));
        }
        self.settle_pending(at_ms);
        Ok(())
    }

    // Bind the actual decimals, units, publisher, instant and revisions in receipt order.
    // Two equal-length tapes with different prices must not share replay evidence.
    fn bind(&mut self, event: &Event, series: &Series, unit: &exact::unit::UnitSpec) {
        self.signals.record(series);
        let original = self.units.entry(series.clone()).or_insert_with(|| unit.clone());
        if original.numerator() != unit.numerator() || original.denominator() != unit.denominator() {
            self.incompatible.insert(series.clone());
        }
        self.encoding.clear();
        event.encode(&mut self.encoding);
        self.evidence.update(&self.encoding);
    }

    /// Compare every venue statement whose window has been recorded through `at_ms`.
    fn settle_pending(&mut self, at_ms: i64) {
        let mut keep = Vec::new();
        for (series, program, stated) in std::mem::take(&mut self.pending) {
            let Some(path) = self.paths.get(&series) else {
                keep.push((series, program, stated));
                continue;
            };
            let window = program.window();
            let last = window.last().copied();
            if last.is_some_and(|l| l > at_ms) {
                keep.push((series, program, stated));
                continue;
            }
            let values: Option<Vec<&Q>> = window.iter().map(|s| path.value(*s)).collect();
            let Some(values) = values else {
                // A window the tape did not record whole compares nothing.
                continue;
            };
            let mut sum = Q::zero();
            for v in &values {
                sum = sum.add(v);
            }
            let Some(n) = PosMag::from_u64(count(values.len())) else {
                continue;
            };
            let mean = sum.over(Sign::Pos, &PosQ::whole(n));
            self.signals.record(&series);
            let next = count(self.agreement.len());
            let key = (series, program.seconds, program.closure);
            let agreement = self.agreement.entry(key.clone()).or_insert_with(|| Agreement {
                first: next,
                ..Agreement::default()
            });
            // A statement whose rounding is not stated cannot be held to the mean exactly.
            let Some(rounding) = program.rounding else {
                agreement.unstated += 1;
                self.commitment.agreement(&key, agreement);
                continue;
            };
            let (first, last) = program.window_bounds();
            let trial = agreement.last_sample_ms.is_none_or(|through| first > through);
            let miss = u64::from(!rounding.agrees(&mean, &stated));
            agreement.compared += 1;
            agreement.disagreed += miss;
            if trial {
                agreement.trials += 1;
                agreement.misses += miss;
                agreement.last_sample_ms = Some(last);
            }
            self.commitment.agreement(&key,agreement);
        }
        self.pending = keep;
    }

    /// The calibrated law of `fixing` at `at`: for each threshold the bounds on the chance the
    /// fixing is below it.
    pub fn law(&mut self, fixing: &Fixing, at: &UtcInstant) -> Result<Calibrated, Refusal> {
        let state = LawState {
            paths: &self.paths,
            agreements: &self.agreement,
            units: &self.units,
            incompatible: &self.incompatible,
            risk: self.risk,
        };
        Self::law_inner(&state, &mut self.strata, fixing, at)
    }

    fn law_inner(
        state: &LawState<'_>,
        strata: &mut BTreeMap<(Series, i64, Closure, u32, i64), Stratum>,
        fixing: &Fixing,
        at: &UtcInstant,
    ) -> Result<Calibrated, Refusal> {
        let LawState { paths, agreements, units, incompatible, risk } = *state;
        let program = Program::of(fixing)?;
        let series = Series::of_fixing(fixing);
        if incompatible.contains(&series) {
            return Err("publisher series has inconsistent units");
        }
        if fixing
            .operators
            .first()
            .is_some_and(|op| op.op == key(b"operator", b"first_open_session_mid"))
        {
            let recorded_unit = units
                .get(&series)
                .ok_or("first_open_session_mid missing recorded series unit")?;
            if !matches!(recorded_unit.numerator(), exact::unit::Dimension::Ratio)
                || !matches!(recorded_unit.denominator(), exact::unit::Denominator::One)
            {
                return Err("first_open_session_mid requires dimensionless index-point series unit");
            }
        }
        let path = paths
            .get(&series)
            .ok_or("no recorded series under the fixing's publisher and id")?;
        let at_ms = i64::try_from(instant_ns(at)?.div_euclid(1_000_000))
            .map_err(|_| "an instant out of range")?;
        let node = path.graph.node(path, &program, at_ms)?;
        let mut law = node.law.clone();
        if law.n_observed < law.n_window {
            law.history_seconds = match path.first_ms() {
                Some(t) if t < at_ms => fi(at_ms - t) / 1000.0,
                _ => 0.0,
            };
        }
        let statistic = node.statistic.clone();
        let mut stratum = node.stratum.clone();
        if let Some((k, phase)) = node.trial {
            let next = count(strata.len());
            let entry = strata.entry((series.clone(), program.seconds, program.closure, k, phase))
                .or_insert_with(|| Stratum::new(next, k, phase));
            stratum.first = entry.first;
            entry.clone_from(&stratum);
        }
        // A new comparison stratum begins at the predictive disagreement prior.
        let agreement = match agreements.get(&(series, program.seconds, program.closure)) {
            Some(a) => a.clone(),
            None => Agreement {
                first: count(agreements.len()),
                ..Agreement::default()
            },
        };
        Ok(Calibrated {
            node,
            law,
            stratum,
            agreement,
            trigger: None,
            market: BTreeMap::new(),
            time_weighted: false,
            statistic,
            risk,
        })
    }

    /// Complete fork for an independent continuation of the evidence path.
    pub fn snapshot(&self) -> Self {
        self.clone()
    }

    pub fn pricing_snapshot(&self) -> PricingSnapshot {
        PricingSnapshot(Self {
            pricing_only: true,
            commitment: self.commitment.clone(),
            outputs: self.outputs.clone(),
            signals: self.signals.clone(),
            plans: self.plans.clone(),
            public: self.public.pricing_snapshot(),
            paths: self.paths.clone(),
            agreement: self.agreement.clone(),
            evidence: self.evidence.clone(),
            units: self.units.clone(),
            incompatible: self.incompatible.clone(),
            risk: self.risk,
            anchors: Default::default(),
            pending: Vec::new(),
            strata: BTreeMap::new(),
            encoding: Vec::new(),
        })
    }

    /// A digest of the head's recorded paths and measurement counts for deterministic replay.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = crate::markout::Sha256::new();
        h.update(b"semarb:observation-head:v6");
        h.update(self.public.digest());
        h.update(self.evidence.clone().finalize());
        h.update(self.commitment.root());
        h.finalize()
    }

    /// Join each settlement to its fixing and push one calibrated law through the payout
    /// regions on that fixing. Uncertainty in inferred terms belongs to K.
    pub fn laws(
        &mut self,
        lowered: &LoweredJointRelation,
        scoped: &Scoped,
        issued: view::Stamp,
        kinds: &mut BTreeMap<String, u64>,
        view: &view::Folded,
    ) -> Result<Forecast, String> {
        self.forecast(lowered, scoped, issued, kinds, view, (view.cut_u64(), view.last_stamp()), None)
    }

    /// Update the governing projection relative to the two published
    /// parents. Market conditioning and deadlines always use this issue.
    #[expect(clippy::too_many_arguments, reason = "the desk passes independently versioned menu and semantic publications alongside the frozen inputs")]
    pub fn laws_incremental(
        &self,
        lowered: &LoweredJointRelation,
        scoped: &Scoped,
        issued: view::Stamp,
        kinds: &mut BTreeMap<String, u64>,
        source: &dyn Source,
        (cut, custody): (u64, Option<view::Stamp>),
        delta: &super::menu::MenuDelta,
        semantic: &reading::semantic::publication::Delta,
    ) -> Result<Forecast, String> {
        let changes = plans::Changes {
            menu: delta, semantic,
            current: plans::Revision {
                cut: delta.cut,
                menu: delta.revision,
                semantics: semantic.revision,
            },
            parent_cut: delta.parent,
            parent_semantics: semantic.parent,
            names: &delta.changed_claims,
            slots: &delta.changed_slots,
            streams: &delta.changed_series,
            declarations: &delta.changed_listings,
        };
        self.forecast(lowered, scoped, issued, kinds, source, (cut, custody), Some(changes))
    }

    /// Sync any newer whole-millisecond publisher stream ticks present in `view.stream_ticks()`
    /// (e.g. from `LiveCellsReader` ahead of the background empirical fold) onto a lightweight
    /// per-cut pricing copy so `regions::publication` binds the exact live publication instead of
    /// refusing as `"observation: absent or superseded guard publication"`.
    fn with_live_ticks(&self, view: &dyn Source) -> Result<Option<(Self, Vec<Series>)>, String> {
        if !self.pricing_only {
            return Ok(None);
        }
        let mut pending: Vec<(i64, u64, Series, &view::StreamTickState)> = Vec::new();
        // Range-scan strictly over `party.0 == PUBLISHER` (~30 entries) instead of scanning all
        // 400k+ venue-emitted `StreamTick`s (e.g. Kalshi live game_stats) on every cut.
        let publisher_start = (
            (PUBLISHER.to_vec(), Vec::new()),
            (Vec::new(), Vec::new()),
            String::new(),
        );
        for ((party, _, _), tick) in view
            .stream_ticks()
            .range(publisher_start..)
            .take_while(|((p, _, _), _)| p.0.as_slice() == PUBLISHER)
        {
            let _ = party;
            let Some(at) = &tick.valid_at else {
                continue;
            };
            let ns = instant_ns(at)?;
            // classified(wire_fact): one millisecond in nanoseconds
            const NS_PER_MS: i128 = 1_000_000;
            if ns.rem_euclid(NS_PER_MS) != 0 {
                continue;
            }
            let series = Series {
                publisher: key(PUBLISHER, tick.quantity.id().registry()),
                id: tick.quantity.id().code().to_vec(),
            };
            if scoped_key(tick.party.id()) != series.publisher {
                continue;
            }
            let at_ms = i64::try_from(ns.div_euclid(NS_PER_MS)).map_err(|_| "an instant out of range")?;
            let normalized = tick.unit.quantity(&tick.value);
            let already = self.paths.get(&series).is_some_and(|path| {
                path.value(at_ms).or_else(|| path.intermediate.get(&at_ms)) == Some(&normalized)
            });
            if !already {
                pending.push((at_ms, tick.cut, series, tick));
            }
        }
        if pending.is_empty() {
            return Ok(None);
        }
        pending.sort_by_key(|(at_ms, cut, _, _)| (*at_ms, *cut));
        let mut synced = self.pricing_snapshot().0;
        let mut moved_series = Vec::new();
        for (_, _, series, tick) in pending {
            let event = Event::StreamTick {
                party: tick.party.clone(),
                quantity: tick.quantity.clone(),
                stream_label: tick.stream_label.clone(),
                value: tick.value.clone(),
                unit: tick.unit.clone(),
                valid_at: tick.valid_at.clone(),
            };
            synced.observe(&event)?;
            if !moved_series.contains(&series) {
                moved_series.push(series);
            }
        }
        // Keep `signals.revision` anchored to the empirical fold so incremental `maintenance`
        // never observes a non-monotonic revision jump on the next cut.
        synced.signals = self.signals.clone();
        Ok(Some((synced, moved_series)))
    }

    #[allow(clippy::too_many_arguments)]
    fn forecast(
        &self,
        lowered: &LoweredJointRelation,
        scoped: &Scoped,
        issued: view::Stamp,
        kinds: &mut BTreeMap<String, u64>,
        view: &dyn Source,
        (cut, custody): (u64, Option<view::Stamp>),
        changes: Option<plans::Changes<'_>>,
    ) -> Result<Forecast, String> {
        // The market read can advance while the custody prefix stays fixed.
        let aligned = match &changes {
            Some(change) => change.menu.cut == scoped.cut && change.menu.valid_at(issued),
            None => {
                let at = view::terms::utc_from_wall_ns(issued.wall_ns);
                scoped.menus.iter().all(|menu| menu.cut == scoped.cut && menu.at == issued && menu.now == at)
            }
        };
        if cut != scoped.cut
            || custody.is_none_or(|stamp| stamp.monotonic_ns > issued.monotonic_ns)
            || !aligned
        {
            return Err("observation: market and menu disagree on decision cut or clock".into());
        }
        if let Some((synced, moved_series)) = self.with_live_ticks(view)? {
            self.outputs.issue(
                &synced,
                maintenance::Cut { lowered, scoped, issued, view, changes: changes.as_ref() },
                &moved_series,
                kinds,
            )
        } else {
            self.outputs.issue(
                self,
                maintenance::Cut { lowered, scoped, issued, view, changes: changes.as_ref() },
                &[],
                kinds,
            )
        }
    }
}

/// Exact piecewise-affine `MeasuredAward` retained on [`ClaimRegions`] for both bounded
/// (`upper = Some(U)`) and unbounded nonnegative (`upper = None`) sloped contracts (e.g. IBKR
/// XSP puts/calls, capped spreads, scalar ranges, Coinbase CDE futures).
#[derive(Clone, PartialEq, Eq)]
pub(super) struct LinearPayoff {
    /// Exact certified upper payout `U > 0` for bounded awards, or `None` for unbounded
    /// nonnegative awards (`0 <= f(x) < +inf`).
    pub(super) upper: Option<Q>,
    /// Underlying domain (`NonNegative` or `FullLine`).
    pub(super) domain: exact::certificate::UnderlyingDomain,
    /// Exact piecewise-affine payout legs (`f(x) = sum_j leg_j.amount(x)`).
    pub(super) legs: Vec<exact::payout::measured::Measured>,
    /// Optional delayed-payment fallback award (admitted inside `[0, U]` when bounded).
    pub(super) delayed: Option<Q>,
    /// Optional review/discretion interval `[lo, hi]`.
    pub(super) determination: Option<(Q, Q)>,
    /// Contractual fixing rounding mode preserved when `ClaimRegions` has been pulled back to
    /// the raw measurement axis (`Joint::add` clears `calibrated.law.program.rounding`).
    pub(super) rounding: Option<view::terms::FixingRounding>,
}

impl LinearPayoff {
    pub(super) fn eval_point(&self, x: &Q) -> Q {
        self.legs
            .iter()
            .fold(Q::zero(), |sum, leg| sum.add(&leg.amount(x)))
    }

    pub(super) fn eval_left_limit(&self, x: &Q) -> Q {
        self.legs.iter().fold(Q::zero(), |sum, leg| {
            let val = match x.compare(&leg.piece.start_knot) {
                exact::num::Cmp::Equal => leg.left_limit.clone(),
                exact::num::Cmp::Less | exact::num::Cmp::Greater => leg.amount(x),
            };
            sum.add(&val)
        })
    }

    pub(super) fn eval_right_limit(&self, x: &Q) -> Q {
        self.legs.iter().fold(Q::zero(), |sum, leg| {
            let val = match x.compare(&leg.piece.start_knot) {
                exact::num::Cmp::Equal => leg.piece.right_limit.clone(),
                exact::num::Cmp::Less | exact::num::Cmp::Greater => leg.amount(x),
            };
            sum.add(&val)
        })
    }

    pub(super) fn slope_on_interval(&self, lo_knot: Option<&Q>) -> Q {
        self.legs.iter().fold(Q::zero(), |sum, leg| {
            let s = match lo_knot {
                None => &leg.left_slope,
                Some(k) => match leg.piece.start_knot.compare(k) {
                    exact::num::Cmp::Less | exact::num::Cmp::Equal => &leg.piece.slope,
                    exact::num::Cmp::Greater => &leg.left_slope,
                },
            };
            sum.add(s)
        })
    }

    pub(super) fn base_knots(&self) -> Vec<Q> {
        let mut knots: Vec<Q> = self
            .legs
            .iter()
            .map(|leg| leg.piece.start_knot.clone())
            .collect();
        if matches!(self.domain, exact::certificate::UnderlyingDomain::NonNegative) {
            knots.push(Q::zero());
        }
        knots.sort_by(|a, b| match a.compare(b) {
            exact::num::Cmp::Less => std::cmp::Ordering::Less,
            exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
            exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
        });
        knots.dedup();
        knots
    }

    /// Exact rational crossing points `x` where `f(x) == target` on every sloped interval/ray.
    pub(super) fn inverse_crossings(&self, target: &Q) -> Vec<Q> {
        let knots = self.base_knots();
        let mut out = Vec::new();
        let Some(first) = knots.first() else {
            return out;
        };
        let left_slope = self.slope_on_interval(None);
        if !left_slope.is_zero() {
            // f(x) = f(first^-) + left_slope * (x - first) == target  =>  x = first + (target - f(first^-)) / left_slope
            let v_right = self.eval_left_limit(first);
            let diff = target.sub(&v_right);
            if let Q::Of { sign, size } = &left_slope {
                let x = first.add(&diff.over(*sign, size));
                if x.compare(first) == exact::num::Cmp::Less
                    && (!matches!(self.domain, exact::certificate::UnderlyingDomain::NonNegative)
                        || !x.is_negative())
                {
                    out.push(x);
                }
            }
        }
        for (idx, k) in knots.iter().enumerate() {
            let slope = self.slope_on_interval(Some(k));
            if slope.is_zero() {
                continue;
            }
            let v_left = self.eval_right_limit(k);
            let diff = target.sub(&v_left);
            if let Q::Of { sign, size } = &slope {
                let x = k.add(&diff.over(*sign, size));
                let above_k = x.compare(k) == exact::num::Cmp::Greater;
                let below_next = knots
                    .get(idx + 1)
                    .is_none_or(|next| x.compare(next) == exact::num::Cmp::Less);
                if above_k && below_next {
                    out.push(x);
                }
            }
        }
        out
    }

    /// Conservative `[lo, hi]` payoff envelope across nominal, delayed fallback, and review bases.
    pub(super) fn range_with_bases(&self, lo_raw: &Q, hi_raw: &Q) -> (Q, Q) {
        let mut lo = lo_raw.max(&Q::zero());
        let mut hi = hi_raw.max(&Q::zero());
        if let Some(upper) = &self.upper {
            lo = lo.min(upper);
            hi = hi.min(upper);
        }
        if let Some(delayed) = &self.delayed {
            lo = lo.min(delayed);
            hi = hi.max(delayed);
        }
        if let Some((d_lo, d_hi)) = &self.determination {
            lo = lo.min(d_lo);
            hi = hi.max(d_hi);
        }
        (lo, hi)
    }
}

/// Elementary partition of `ℝ` induced by a claim's compiled 1D payout programs:
/// `knots` in strictly increasing order (`k_0 < ... < k_{m-1}`), and `2m + 1` elementary cells:
/// even index `2j` = open interval `(k_{j-1}, k_j)`, odd index `2j + 1` = point `{k_j}`.
/// Each cell lists the set of `Resolution`s admitted across `claim.programs` (`None` = open/review).
#[derive(Clone, PartialEq, Eq)]
pub(super) struct ClaimRegions {
    pub(super) knots: Vec<Q>,
    /// Per elementary cell (`2 * knots.len() + 1` entries): for each program, the resolution it
    /// produces on that cell (`None` if requirement failed / ambiguous / open).
    pub(super) cells: Vec<Vec<Option<Resolution>>>,
    /// Present for sloped `MeasuredAward`s (both bounded and unbounded nonnegative), carrying the
    /// exact piecewise-affine legs for adaptive quadrature and multi-milestone Local-Jensen laws.
    pub(super) linear: Option<LinearPayoff>,
}

fn substitute_slots(
    e: &ValueExpr,
    table: &BTreeMap<String, Port>,
    written: &[Option<Q>],
    stated: &str,
) -> Result<ValueExpr, Refusal> {
    let t = |x: &ValueExpr| substitute_slots(x, table, written, stated).map(Box::new);
    let slot = |k: usize| -> Result<Q, Refusal> {
        written
            .get(k)
            .cloned()
            .flatten()
            .ok_or("observation: claim program reads an unwritten slot")
    };
    Ok(match e {
        E::Const { value } => E::Const {
            value: value.clone(),
        },
        E::Input { name } => match table.get(name) {
            Some(Port::Stated) => E::Input { name: name.clone() },
            Some(Port::Slot(k)) => E::Const { value: slot(*k)? },
            Some(Port::LessSlot(k)) => E::Add {
                a: Box::new(E::Input {
                    name: stated.to_owned(),
                }),
                b: Box::new(E::Const {
                    value: slot(*k)?.neg(),
                }),
            },
            Some(Port::IsSlot(_)) => return Err("observation: claim program reads a word slot"),
            None => return Err("observation: claim program reads a foreign input"),
        },
        E::Add { a, b } => E::Add { a: t(a)?, b: t(b)? },
        E::Mul { a, b } => E::Mul { a: t(a)?, b: t(b)? },
        E::Neg { a } => E::Neg { a: t(a)? },
        E::DivOr { a, b, otherwise } => E::DivOr {
            a: t(a)?,
            b: t(b)?,
            otherwise: t(otherwise)?,
        },
        E::Least { a, b } => E::Least { a: t(a)?, b: t(b)? },
        E::Greatest { a, b } => E::Greatest { a: t(a)?, b: t(b)? },
        E::Round { a, quantum, mode } => E::Round {
            a: t(a)?,
            quantum: quantum.clone(),
            mode: *mode,
        },
        E::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => E::IfLe {
            a: t(a)?,
            b: t(b)?,
            when_le: t(when_le)?,
            otherwise: t(otherwise)?,
        },
    })
}

fn eval_program_at(
    flows: &[(ValueExpr, ValueExpr)],
    reqs: &[ValueExpr],
    stated: &str,
    x: &Q,
) -> Option<Resolution> {
    let mut facts = Bindings::new();
    facts.insert(stated.to_owned(), x.clone());
    for req in reqs {
        let val = match Statement::Predicate(req.clone()).evaluate(&facts) {
            Ok(Some(v)) => v,
            Ok(None) | Err(_) => return None,
        };
        if !val.is_positive() {
            return None;
        }
    }
    let mut total = Q::zero();
    for (when, amount) in flows {
        let award = match (Statement::Award {
            when: when.clone(),
            amount: amount.clone(),
        })
        .evaluate(&facts)
        {
            Ok(Some(v)) => v,
            Ok(None) => Q::zero(),
            Err(_) => return None,
        };
        total = total.add(&award);
    }
    Some(Resolution::Determined(total))
}

type BoundProgram = (Vec<(ValueExpr, ValueExpr)>, Vec<ValueExpr>);
pub(super) type ResolutionBound = (Resolution, (Q, Q));

fn evaluate_claim_regions(claim: &LoweredClaim) -> Result<Option<ClaimRegions>, Refusal> {
    let stated = port_name(Port::Stated);
    let table = ports(claim.slots);
    let written: Vec<Option<Q>> = (0..claim.slots)
        .map(|k| claim.fixed.get(&port_name(Port::Slot(k))).cloned())
        .collect();
    let mut statements = Vec::new();
    let mut bound_programs: Vec<BoundProgram> = Vec::new();
    for p in &claim.programs {
        let mut p_flows = Vec::with_capacity(p.flows.len());
        let mut p_reqs = Vec::with_capacity(p.requirements.len());
        for f in &p.flows {
            let when = substitute_slots(&f.when, &table, &written, &stated)?;
            let amount = substitute_slots(&f.amount, &table, &written, &stated)?;
            statements.push(Statement::Award {
                when: when.clone(),
                amount: amount.clone(),
            });
            p_flows.push((when, amount));
        }
        for r in &p.requirements {
            let when = substitute_slots(&r.when, &table, &written, &stated)?;
            statements.push(Statement::Predicate(when.clone()));
            p_reqs.push(when);
        }
        bound_programs.push((p_flows, p_reqs));
    }
    if statements.is_empty() {
        return Ok(None);
    }
    let Ok(witnesses) = cells::distinguish(&statements, &stated, &Bindings::new()) else {
        return Ok(None);
    };
    let mut knots: Vec<Q> = Vec::new();
    let mut cell_probes: Vec<Vec<Q>> = vec![Vec::new()];
    for w in witnesses {
        if w.boundary {
            knots.push(w.input.clone());
            cell_probes.push(vec![w.input]);
            cell_probes.push(Vec::new());
        } else if let Some(last) = cell_probes.last_mut() {
            last.push(w.input);
        }
    }
    let mut cells_out = Vec::with_capacity(cell_probes.len());
    for probes in &cell_probes {
        let Some(first) = probes.first() else {
            return Ok(None);
        };
        let mut per_prog = Vec::with_capacity(bound_programs.len());
        for (flows, reqs) in &bound_programs {
            let r0 = eval_program_at(flows, reqs, &stated, first);
            // If an open interval's two probes give different awards (e.g. non-constant linear
            // scalar payoff on an interval), do not collapse it to a single point award.
            let mut constant = true;
            for other in probes.iter().skip(1) {
                if eval_program_at(flows, reqs, &stated, other) != r0 {
                    constant = false;
                    break;
                }
            }
            if !constant {
                return Ok(None);
            }
            per_prog.push(r0);
        }
        cells_out.push(per_prog);
    }
    Ok(Some(ClaimRegions {
        knots,
        cells: cells_out,
        linear: None,
    }))
}

/// Whether a venue's statement of a mean, rounded to the nearest at `places`, is the exact mean
/// so rounded: at a tie, either neighbour.
#[cfg(test)]
fn agrees(mean: &Q, stated: &Q, places: u32) -> bool {
    view::terms::FixingRounding {
        places,
        mode: exact::amount::NearestRule::TieOpen,
    }
    .agrees(mean, stated)
}

/// A law with its calibration and measurement, ready to state bounds.
#[derive(Clone)]
pub struct Calibrated {
    node: std::sync::Arc<graph::Node>,
    // A trigger replaces the entire smile, including knots contributed by sibling claims.
    trigger: Option<super::upstream::Lognormal>,
    /// Keyed by the raw model boundary after contractual rounding. Joint
    /// projection uses each knot's smile even when a different claim added it.
    pub(super) market: BTreeMap<u64, super::upstream::Lognormal>,
    time_weighted: bool,
    statistic: statistic::Statistic,
    pub law: Law,
    pub stratum: Stratum,
    pub agreement: Agreement,
    risk: f64,
}

impl Calibrated {
    pub(super) fn triggered(&self, low: Option<&Q>, high: Option<&Q>) -> Result<Self, Refusal> {
        if !self.statistic.arithmetic() || self.law.n_observed == self.law.n_window {
            return Err("trigger requires an unfinished arithmetic fixing");
        }
        // Before the next sample each remaining exposure loses the same elapsed
        // time. At the sample limit the common part is just the staggered grid.
        let law = &self.law;
        let n = f(law.n_window - law.n_observed);
        let residual = shared_sum_contiguous(0.0, law.n_window - law.n_observed) / (n * n);
        let rate = law.s2_lo.exp_m1() / law.exposure_seconds;
        let variance = ((rate * residual).ln_1p().max(0.0), law.s2_hi);
        use super::upstream::Lognormal;
        let model = match (low, high) {
            (Some(l), Some(h)) if l.is_positive() => {
                Lognormal::new((q_f64(l), q_f64(h)), variance)?
            }
            (Some(l), None) => Lognormal::above(q_f64(l), variance)?,
            (_, Some(h)) => Lognormal::below(q_f64(h), variance)?,
            _ => return Err("trigger has no informative price bound"),
        };
        let mut result = self.clone();
        result.trigger = Some(model);
        result.market.clear();
        Ok(result)
    }

    /// One arbitrary distribution shared by every boundary of this forecast.
    pub(super) fn arbitrary_mass_grid(&self) -> u64 {
        if self.law.n_observed == self.law.n_window {
            return 0;
        }
        down_grid(drivers::jump_mass(
            self.law.exposure_seconds,
            self.stratum.trials,
        ))
    }

    #[cfg(test)]
    pub(super) fn arbitrary_mass(&self) -> Q {
        grid_q(self.arbitrary_mass_grid())
    }

    #[cfg(test)]
    pub(super) fn recorded_below(&self, k: &Q, strict: bool) -> Result<(Q, Q), Refusal> {
        let (lo, hi) = self.recorded_below_grid(k, strict)?;
        Ok((grid_q(lo), grid_q(hi)))
    }

    /// The chance the series as recorded disagrees with the publication the fixing is taken
    /// from: its most, from the venue comparisons.
    pub fn measurement(&self) -> f64 {
        let a = &self.agreement;
        drivers::measurement_error(a.misses, a.trials)
    }

    /// Bounds on `P(fixing < k)` (`strict`) or `P(fixing <= k)`, as exact rationals.
    pub fn below(&self, k: &Q, strict: bool) -> Result<(Q, Q), Refusal> {
        let (lo, hi) = self.recorded_below_grid(k, strict)?;
        let m = up_grid(self.measurement());
        let lower = u64::try_from((i128::from(lo) - i128::from(m)).max(0)).expect("grid bound");
        let upper = (hi + m).min(GRID);
        Ok((grid_q(lower), grid_q(upper)))
    }

    /// Exact resolved fixing mean when every contractual sample is already published.
    pub(super) fn exact_fixing(&self) -> Result<Option<Q>, Refusal> {
        self.statistic.exact(&self.law)
    }

    /// Current conditional `(center, log_std)` of the fixing distribution for endogenous
    /// multi-milestone support placement (never a hardcoded dollar scale).
    pub(super) fn support_scale(&self) -> Option<(f64, f64)> {
        if let Some(trig) = &self.trigger {
            let (lo, hi) = trig.mean();
            let center = if lo.is_finite() && hi.is_finite() && lo > 0.0 && hi > 0.0 {
                (lo * hi).sqrt()
            } else if lo.is_finite() && lo > 0.0 {
                lo
            } else if hi.is_finite() && hi > 0.0 {
                hi
            } else {
                return None;
            };
            let sigma = trig.variance().1.max(0.0).sqrt();
            return Some((center, sigma));
        }
        let n_win = self.law.n_window;
        let center = if n_win > 0 && self.law.n_observed < n_win {
            let n_rem = f(n_win - self.law.n_observed);
            (self.law.observed_sum_f64 + n_rem * self.law.reference) / f(n_win)
        } else {
            self.law.reference
        };
        if !center.is_finite() || center <= 0.0 {
            return None;
        }
        let sigma = self.law.s2_hi.max(0.0).sqrt();
        Some((center, sigma))
    }

    /// Push the recorded variable through a whole event before applying the chance
    /// the publisher and settlement disagree. Every endpoint shares that event.
    /// Exact integer grid counts in `0..=GRID` (`n / 2^60`).
    pub(super) fn recorded_below_grid(&self, k: &Q, strict: bool) -> Result<(u64, u64), Refusal> {
        let (c, exclude_tie) = self.law.boundary_tie(k, strict)?;
        if let Some(below) = self.statistic.crossed(&c, exclude_tie) {
            let probability = if below { GRID } else { 0 };
            return Ok((probability, probability));
        }
        if let Some(mean) = self.statistic.exact(&self.law)? {
            // Every second published: the mean is exact, and so is which side of `c` it is.
            return Ok(match mean.compare(&c) {
                exact::num::Cmp::Less => (GRID, GRID),
                exact::num::Cmp::Greater => (0, 0),
                exact::num::Cmp::Equal => match exclude_tie {
                    Some(true) => (0, 0),
                    Some(false) => (GRID, GRID),
                    // Only a tie-unspecified rounding boundary leaves either neighbour admissible.
                    None => (0, GRID),
                },
            });
        }
        let boundary = q_f64(&c);
        let market = self
            .trigger
            .or_else(|| self.market.get(&boundary.to_bits()).copied());
        self.node.probability_grid(self, boundary, market)
    }
}

#[cfg(test)]
pub(crate) mod tests;
