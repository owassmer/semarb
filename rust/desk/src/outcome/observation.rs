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
//! - its error, measured on the path. Every recorded window is a trial: at a lead the octave
//!   states, the head states its band with what was published by then, and the window's recorded
//!   values resolve it. The trials of one series and lead octave run one after another, each
//!   stated after the last resolved, so how often the realized value fell at or below each level
//!   of the band is a martingale count, bounded at every trial count at once. The law at a
//!   decision is those bounds, at the band's levels;
//! - how often the recorded series disagrees with what a venue computes of it from the same
//!   publication (Kalshi's trailing average at each second), bounded the same way and added.
//!
//! The model's arithmetic is binary floating point: it states probabilities, and every
//! probability it hands on is rounded outward to an exact rational.

use exact::{
    instant::UtcInstant,
    num::{Int, Mag, PosMag, PosQ, Q, Sign},
    schema::ParamValue,
};
use std::collections::BTreeMap;
use view::{scoped_key, terms::Fixing, Event, Key};

/// A published series: its publisher, by its key in the registry of publishers, and the
/// publisher's own identifier of it. A fixing names its series this way, and so does a tick
/// relayed under its publisher's name.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Closure {
    /// `[T - L, T)`.
    StartClosedEndOpen,
    /// `(T - L, T]`.
    StartOpenEndClosed,
}

/// What a fixing's operators say to do with its series, as far as the head has a law for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    /// The end of the averaging window, in milliseconds of the UTC clock.
    pub end_ms: i64,
    /// Its length in whole seconds.
    pub seconds: i64,
    pub closure: Closure,
    /// Decimal places the mean is rounded to, to the nearest; none where the text states no
    /// rounding.
    pub places: Option<u32>,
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
    /// The program of `fixing`: a trailing mean of the series over a window ending at an
    /// instant, then a rounding to the nearest at some places, or the mean alone.
    pub fn of(fixing: &Fixing) -> Result<Self, Refusal> {
        let mut ops = fixing.operators.iter();
        let Some(mean) = ops.next() else {
            return Err("the fixing applies no operator to its series");
        };
        if mean.op != key(b"operator", b"trailing_mean") {
            return Err("the head has no law for the fixing's first operator");
        }
        let end_ms = match param(mean, b"end")? {
            ParamValue::Instant { value } => {
                let ns = instant_ns(value)?;
                i64::try_from(ns.div_euclid(1_000_000)).map_err(|_| "a window end out of range")?
            }
            ParamValue::Quantity { .. }
            | ParamValue::Scalar { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Legs { .. }
            | ParamValue::Agreement { .. }
            | ParamValue::Source { .. }
            | ParamValue::Inline { .. } => return Err("a window end is not an instant"),
        };
        let seconds = whole(param(mean, b"seconds")?)?;
        if seconds <= 0 {
            return Err("a window of no seconds");
        }
        let closure = match named(param(mean, b"interval")?)? {
            b"start_closed_end_open" => Closure::StartClosedEndOpen,
            b"start_open_end_closed" => Closure::StartOpenEndClosed,
            _ => return Err("the head has no law for the window's closure"),
        };
        let places = match ops.next() {
            None => None,
            Some(round) => {
                if round.op != key(b"operator", b"round") {
                    return Err("the head has no law for the fixing's second operator");
                }
                if named(param(round, b"mode")?)? != b"nearest" {
                    return Err("the head has no law for the rounding mode");
                }
                let places = whole(param(round, b"places")?)?;
                Some(u32::try_from(places).map_err(|_| "rounding places out of range")?)
            }
        };
        if ops.next().is_some() {
            return Err("the head has no law for a third operator");
        }
        Ok(Self {
            end_ms,
            seconds,
            closure,
            places,
        })
    }

    /// The whole seconds in the window, as milliseconds of the UTC clock, in order.
    pub fn window(&self) -> Vec<i64> {
        let start = self.end_ms - self.seconds * 1000;
        let (lo, hi) = match self.closure {
            Closure::StartClosedEndOpen => (start, self.end_ms - 1),
            Closure::StartOpenEndClosed => (start + 1, self.end_ms),
        };
        let first = lo.div_euclid(1000) + i64::from(lo.rem_euclid(1000) != 0);
        let last = hi.div_euclid(1000);
        (first..=last).map(|s| s * 1000).collect()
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

fn int_i128(i: &Int) -> Result<i128, Refusal> {
    match i {
        Int::Zero => Ok(0),
        Int::Of { sign, mag } => {
            let m = mag.as_mag();
            if m.limb_at(2) != 0 {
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

/// The standard normal law's distribution function.
fn phi(x: f64) -> f64 {
    if x.is_nan() {
        return 0.5;
    }
    0.5 * libm::erfc(-x / std::f64::consts::SQRT_2)
}

// classified(wire_fact): IEEE 754 binary64 carries 53 significant bits, so a grid of 2^-60 holds every probability at or above 2^-7 the arithmetic states, exactly
/// The grid probabilities are stated on, `2^-60`: the head rounds outward to it.
const GRID: u64 = 1 << 60;

/// `p` as an exact rational at or below it, on the grid, within `[0, 1]`.
pub fn down(p: f64) -> Q {
    if p.is_nan() || p <= 0.0 {
        return Q::zero();
    }
    if p >= 1.0 {
        return Q::one();
    }
    let n = on_grid(p, false);
    Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(GRID).expect("positive"))
}

/// `p` as an exact rational at or above it, on the grid, within `[0, 1]`.
pub fn up(p: f64) -> Q {
    if p.is_nan() || p >= 1.0 {
        return Q::one();
    }
    if p <= 0.0 {
        return Q::zero();
    }
    let n = on_grid(p, true);
    if n >= GRID {
        return Q::one();
    }
    Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(GRID).expect("positive"))
}

/// One published series' path: its values at whole seconds, as the publisher stated them.
#[derive(Clone, Default)]
pub struct Path {
    /// Milliseconds of the UTC clock (a whole second) to the stated value.
    values: BTreeMap<i64, Q>,
    /// Seconds stated twice with different values: kept as first stated, and counted.
    pub conflicts: u64,
}

impl Path {
    fn note(&mut self, at_ms: i64, value: &Q) {
        match self.values.get(&at_ms) {
            Some(held) if held != value => self.conflicts += 1,
            Some(_) => {}
            None => {
                self.values.insert(at_ms, value.clone());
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
        self.values.get(&at_ms)
    }

    /// The last value stated at or before `at_ms`.
    pub fn at_or_before(&self, at_ms: i64) -> Option<(i64, &Q)> {
        self.values.range(..=at_ms).next_back().map(|(t, v)| (*t, v))
    }

    /// The realized variance per second of the path's log returns between consecutive seconds
    /// stated at or before `at_ms`, over every octave of lookback from `shortest_ms` (the
    /// fixing's own window) that the path holds: the least and the most of them. `None` where no
    /// lookback holds two returns.
    pub fn variance_band(&self, at_ms: i64, shortest_ms: i64) -> Option<(f64, f64)> {
        let mut lookback_ms = shortest_ms;
        let first = self.first_ms()?;
        let mut band: Option<(f64, f64)> = None;
        loop {
            let from = at_ms - lookback_ms;
            let mut sum = 0.0;
            let mut count = 0u64;
            let mut prev: Option<(i64, f64)> = None;
            for (t, v) in self.values.range(from..=at_ms) {
                let x = q_f64(v);
                if x <= 0.0 {
                    prev = None;
                    continue;
                }
                let lx = x.ln();
                if let Some((pt, plx)) = prev {
                    if (*t - pt) / 1000 == 1 {
                        let r = lx - plx;
                        sum += r * r;
                        count += 1;
                    }
                }
                prev = Some((*t, lx));
            }
            if count > 1 {
                let v = sum / f(count);
                band = Some(match band {
                    None => (v, v),
                    Some((lo, hi)) => (lo.min(v), hi.max(v)),
                });
            }
            if from <= first {
                return band;
            }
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
    /// Seconds of the window already published, and the exact sum of their values.
    pub n_observed: u64,
    pub observed_sum: Q,
    /// The last published value and its instant.
    pub reference_ms: i64,
    pub reference: f64,
    /// The band of the log-variance of the mean of the unpublished values.
    pub s2_lo: f64,
    pub s2_hi: f64,
}

impl Law {
    /// The law of `program` given the path as it stands at `at_ms`: only values stated at or
    /// before it are read.
    pub fn at(program: &Program, path: &Path, at_ms: i64) -> Result<Self, Refusal> {
        let window = program.window();
        let (reference_ms, reference_q) = path
            .at_or_before(at_ms)
            .ok_or("no value of the series by the cut")?;
        let reference = q_f64(reference_q);
        if reference <= 0.0 {
            return Err("the series' last value is not positive");
        }
        let mut observed_sum = Q::zero();
        let mut n_observed = 0u64;
        // Seconds from the last publication to each unpublished second, on each side of it.
        let mut ahead: Vec<f64> = Vec::new();
        let mut behind: Vec<f64> = Vec::new();
        for &s in &window {
            match path.value(s) {
                Some(v) if s <= at_ms => {
                    observed_sum = observed_sum.add(v);
                    n_observed += 1;
                }
                Some(_) | None => {
                    let d = fi(s - reference_ms) / 1000.0;
                    if d >= 0.0 {
                        ahead.push(d);
                    } else {
                        behind.push(-d);
                    }
                }
            }
        }
        let n_window = count(window.len());
        let n_unobserved = n_window - n_observed;
        let (s2_lo, s2_hi) = if n_unobserved == 0 {
            (0.0, 0.0)
        } else {
            let (v_lo, v_hi) = path
                .variance_band(at_ms, program.seconds * 1000)
                .ok_or("too few returns on the path to measure its variance")?;
            let shared = shared_sum(&mut ahead) + shared_sum(&mut behind);
            let n = f(n_unobserved);
            ((v_lo * shared / (n * n)).ln_1p(), (v_hi * shared / (n * n)).ln_1p())
        };
        Ok(Self {
            program: program.clone(),
            n_window,
            n_observed,
            observed_sum,
            reference_ms,
            reference,
            s2_lo,
            s2_hi,
        })
    }

    /// The exact mean where every second of the window is published.
    pub fn exact_mean(&self) -> Option<Q> {
        if self.n_observed != self.n_window || self.n_window == 0 {
            return None;
        }
        let n = PosQ::whole(PosMag::from_u64(self.n_window)?);
        Some(self.observed_sum.over(Sign::Pos, &n))
    }

    /// The band of `P(mean <= c)`: the least and the most over the variance band.
    pub fn band(&self, c: f64) -> (f64, f64) {
        if let Some(mean) = self.exact_mean() {
            let m = q_f64(&mean);
            let p = if m <= c { 1.0 } else { 0.0 };
            return (p, p);
        }
        let n_u = f(self.n_window - self.n_observed);
        let rhs = f(self.n_window) * c - q_f64(&self.observed_sum);
        if rhs <= 0.0 {
            return (0.0, 0.0);
        }
        let a = (rhs / (n_u * self.reference)).ln();
        let (s_lo, s_hi) = (self.s2_lo.sqrt(), self.s2_hi.sqrt());
        // P = Φ(a/s + s/2); over s in [s_lo, s_hi] its argument is least at sqrt(2a) when a > 0,
        // and otherwise at the low end; most at an end.
        let g = |s: f64| -> f64 {
            if s > 0.0 {
                a / s + s / 2.0
            } else if a > 0.0 {
                f64::INFINITY
            } else if a < 0.0 {
                f64::NEG_INFINITY
            } else {
                0.0
            }
        };
        let least = if a > 0.0 {
            g((2.0 * a).sqrt().clamp(s_lo, s_hi))
        } else {
            g(s_lo)
        };
        let most = g(s_lo).max(g(s_hi));
        (phi(least), phi(most))
    }

    /// The raw mean's threshold at which `fixing < k` (`strict`) or `fixing <= k` turns: the
    /// rounding boundary below the knot's grid value, or the knot where no rounding is declared.
    pub fn boundary(&self, k: &Q, strict: bool) -> Result<Q, Refusal> {
        let Some(places) = self.program.places else {
            return Ok(k.clone());
        };
        let unit = ten_pow(places)?;
        // The grid values of the rounded fixing are multiples of 10^-places.
        let scaled = k.mul(&unit.to_q());
        let floored = scaled.floored();
        let on_grid = floored.part == exact::num::Part::Whole;
        let below = if on_grid && strict {
            floored.floor.to_q().sub(&Q::one())
        } else {
            floored.floor.to_q()
        };
        let half = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).ok_or("two")?);
        Ok(below.add(&half).over(Sign::Pos, &unit))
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

/// The levels of the band the calibration counts at: a grid even in log odds, so its tails are
/// as fine as its middle.
fn levels() -> Vec<f64> {
    // Log odds from -24 to 24 in quarter steps.
    (-96..=96).map(|k: i32| 1.0 / (1.0 + (-f64::from(k) / 4.0).exp())).collect()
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
    fn new(first: u64, k: u32) -> Self {
        let n = levels().len();
        Self {
            first,
            lead_ms: octave_lead_ms(k),
            next_ms: None,
            trials: 0,
            unresolved: 0,
            upper_hits: vec![0; n],
            lower_hits: vec![0; n],
        }
    }

    /// Run every trial whose window has ended by `at_ms`.
    fn advance(&mut self, path: &Path, template: &Program, at_ms: i64) {
        let Some(first) = path.first_ms() else {
            return;
        };
        let levels = levels();
        let mut t = match self.next_ms {
            Some(t) => t,
            // The first trial is stated once a window of history has been published.
            None => first + template.seconds * 1000,
        };
        loop {
            let end = t + self.lead_ms;
            if end > at_ms {
                break;
            }
            let program = Program {
                end_ms: end,
                ..template.clone()
            };
            let realized = program
                .window()
                .iter()
                .map(|s| path.value(*s).cloned())
                .collect::<Option<Vec<Q>>>();
            match (Law::at(&program, path, t), realized) {
                (Ok(law), Some(values)) => {
                    let n = fu(values.len());
                    let mean = values.iter().map(q_f64).sum::<f64>() / n;
                    let (lo, hi) = law.band(mean);
                    self.trials += 1;
                    for (i, &p) in levels.iter().enumerate() {
                        if hi <= p {
                            self.upper_hits[i] += 1;
                        }
                        if lo <= p {
                            self.lower_hits[i] += 1;
                        }
                    }
                }
                (Ok(_), None) | (Err(_), _) => self.unresolved += 1,
            }
            t = end;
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

    /// The calibrated band of `P(mean <= c)` from the model's band `(lo, hi)` there, at
    /// `log(1/α)` of this stratum's risk.
    fn calibrated(&self, lo: f64, hi: f64, log_inv_alpha: f64) -> (f64, f64) {
        let levels = levels();
        let n = self.trials;
        let g = fu(levels.len());
        // Every level, both sides and every trial count at once.
        let log_inv_delta = log_inv_alpha + (2.0 * g).ln() + (f(n) * (f(n) + 1.0)).ln();
        let upper = match levels.iter().position(|&p| p >= hi) {
            Some(j) => kl_bounds(n, self.upper_hits[j], log_inv_delta).1,
            None => 1.0,
        };
        let lower = match levels.iter().rposition(|&p| p <= lo) {
            Some(j) => kl_bounds(n, self.lower_hits[j], log_inv_delta).0,
            None => 0.0,
        };
        (lower, upper)
    }
}

/// How often a series as recorded disagrees with what a venue computed of it, by series.
#[derive(Clone, Default)]
pub struct Agreement {
    pub first: u64,
    pub compared: u64,
    pub disagreed: u64,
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

/// The observation head.
#[derive(Clone)]
pub struct Head {
    pub paths: BTreeMap<Series, Path>,
    /// Venue statements of a trailing mean awaiting their window's values: the series, the
    /// window (with the places the statement is rounded to) and the stated value.
    pending: Vec<(Series, Program, Q)>,
    pub agreement: BTreeMap<Series, Agreement>,
    pub strata: BTreeMap<(Series, u32), Stratum>,
    /// The head's share of the desk's total evidence risk.
    risk: f64,
}

impl Head {
    /// A head that states its laws at `risk`, its share of the desk's total evidence risk:
    /// half for the calibration of its laws and half for the measurement of its series.
    pub fn new(risk: &Q) -> Self {
        Self {
            paths: BTreeMap::new(),
            pending: Vec::new(),
            agreement: BTreeMap::new(),
            strata: BTreeMap::new(),
            risk: q_f64(risk),
        }
    }

    /// Take one event of a step. A publisher's own value of its series extends the series'
    /// path at its whole second; a party's trailing mean of a series is held against the path
    /// once its window is recorded.
    pub fn observe(&mut self, event: &Event) -> Result<(), Refusal> {
        let Event::StreamTick {
            party,
            quantity,
            stream_label,
            value,
            valid_at,
            ..
        } = event
        else {
            return Ok(());
        };
        let Some(at) = valid_at else {
            return Ok(());
        };
        let ns = instant_ns(at)?;
        let at_ms = i64::try_from(ns.div_euclid(1_000_000)).map_err(|_| "an instant out of range")?;
        let series = Series {
            publisher: key(PUBLISHER, quantity.id().registry()),
            id: quantity.id().code().to_vec(),
        };
        let party = scoped_key(party.id());
        if party == series.publisher {
            if at_ms.rem_euclid(1000) == 0 && ns.rem_euclid(1_000_000) == 0 {
                self.paths.entry(series).or_default().note(at_ms, value);
            }
        } else if let Some(stat) = statistic(stream_label) {
            let program = Program {
                end_ms: at_ms,
                seconds: stat.seconds,
                closure: stat.closure,
                places: stat.places,
            };
            self.pending.push((series, program, value.clone()));
        }
        self.settle_pending(at_ms);
        Ok(())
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
            let next = count(self.agreement.len());
            let agreement = self.agreement.entry(series).or_insert_with(|| Agreement {
                first: next,
                ..Agreement::default()
            });
            // A statement whose rounding is not stated cannot be held to the mean exactly.
            let Some(places) = program.places else {
                agreement.unstated += 1;
                continue;
            };
            agreement.compared += 1;
            if !agrees(&mean, &stated, places) {
                agreement.disagreed += 1;
            }
        }
        self.pending = keep;
    }

    /// The calibrated law of `fixing` at `at`: for each threshold the bounds on the chance the
    /// fixing is below it.
    pub fn law(&mut self, fixing: &Fixing, at: &UtcInstant) -> Result<Calibrated, Refusal> {
        let program = Program::of(fixing)?;
        let series = Series::of_fixing(fixing);
        let path = self
            .paths
            .get(&series)
            .ok_or("no recorded series under the fixing's publisher and id")?;
        let at_ms = i64::try_from(instant_ns(at)?.div_euclid(1_000_000))
            .map_err(|_| "an instant out of range")?;
        let law = Law::at(&program, path, at_ms)?;
        let lead_ms = program.end_ms - at_ms;
        let k = octave(lead_ms);
        let next = count(self.strata.len());
        let stratum = self
            .strata
            .entry((series.clone(), k))
            .or_insert_with(|| Stratum::new(next, k));
        stratum.advance(path, &program, at_ms);
        // A series no venue statement has been held against is measured by none: its
        // measurement bound is then the whole of the unit interval.
        let agreement = match self.agreement.get(&series) {
            Some(a) => a.clone(),
            None => Agreement {
                first: count(self.agreement.len()),
                ..Agreement::default()
            },
        };
        Ok(Calibrated {
            law,
            stratum: stratum.clone(),
            agreement,
            risk: self.risk,
        })
    }
}

/// Whether a venue's statement of a mean, rounded to the nearest at `places`, is the exact mean
/// so rounded: at a tie, either neighbour.
fn agrees(mean: &Q, stated: &Q, places: u32) -> bool {
    let Ok(unit) = ten_pow(places) else {
        return false;
    };
    let floored = mean.mul(&unit.to_q()).floored();
    let low = floored.floor.to_q().over(Sign::Pos, &unit);
    let high = floored.floor.to_q().add(&Q::one()).over(Sign::Pos, &unit);
    match floored.part {
        exact::num::Part::Whole | exact::num::Part::UnderHalf => *stated == low,
        exact::num::Part::OverHalf => *stated == high,
        exact::num::Part::Half => *stated == low || *stated == high,
    }
}

/// A law with its calibration and measurement, ready to state bounds.
#[derive(Clone)]
pub struct Calibrated {
    pub law: Law,
    pub stratum: Stratum,
    pub agreement: Agreement,
    risk: f64,
}

impl Calibrated {
    fn log_inv(&self, first: u64) -> f64 {
        // The k-th to appear takes 1/((k+1)(k+2)) of its half of the head's risk.
        let k = f(first);
        let share = 0.5 * self.risk / ((k + 1.0) * (k + 2.0));
        (1.0 / share).ln()
    }

    /// The chance the series as recorded disagrees with the publication the fixing is taken
    /// from: its most, from the venue comparisons.
    pub fn measurement(&self) -> f64 {
        let a = &self.agreement;
        let n = a.compared;
        let log_inv = self.log_inv(a.first) + (f(n) * (f(n) + 1.0)).ln();
        kl_bounds(n, a.disagreed, log_inv).1
    }

    /// Bounds on `P(fixing < k)` (`strict`) or `P(fixing <= k)`, as exact rationals.
    pub fn below(&self, k: &Q, strict: bool) -> Result<(Q, Q), Refusal> {
        let c = self.law.boundary(k, strict)?;
        let (lo, hi) = if let Some(mean) = self.law.exact_mean() {
            // Every second published: the mean is exact, and so is which side of `c` it is.
            match mean.compare(&c) {
                exact::num::Cmp::Less => (1.0, 1.0),
                exact::num::Cmp::Greater => (0.0, 0.0),
                // On the rounding boundary itself: a tie, which the text's nearest leaves open.
                exact::num::Cmp::Equal => (0.0, 1.0),
            }
        } else {
            let (model_lo, model_hi) = self.law.band(q_f64(&c));
            self.stratum
                .calibrated(model_lo, model_hi, self.log_inv(self.stratum.first))
        };
        let m = self.measurement();
        Ok((down(lo - m), up(hi + m)))
    }
}

#[cfg(test)]
pub(crate) mod tests;
