//! Pillar 1: Factored orthogonal physical channel state, exact `f64` anchors, and dual-clock
//! (continuous-time RTRL + event-index) multi-scale filtering (`CONSTITUTION.md` §5.1).
//!
//! Every physical coordinate lives in its own persistent channel group and is updated ONLY when an
//! event actually observes that physical coordinate: a `TradePrint` never zeroes out book depth or
//! microprice, and a `BookUpdates` never zeroes out trade flow. Impulse channels (signed OFI,
//! depletion, print volume, tick/log-return innovations) decay cleanly to zero via Hawkes/shot-noise
//! exponential filters with exact closed-form RTRL sensitivities, while level channels use
//! conditional exponential moving averages with 1st and 2nd moments for realized volatility.
//!
//! An orthogonal event-index filter (`d_ev = exp(-lambda_ev)` per event) runs alongside the
//! continuous-time filters so bursts with identical timestamps (`dt == 0`) are never dropped.

use crate::number::{count_of, float_of, integer, NUMBER};
use crate::subject::Subject;
use burn::tensor::ElementConversion;
use exact::instant::{Precision, UtcInstant};
use exact::name::{Agreement, Clock, Quantity, Scoped};
use exact::num::{Int, Mag, PosMag, Sign, Q};
use exact::schema::{BookExtent, Param, ParamValue, Side};
use exact::unit::Dimension;
use std::sync::OnceLock;
use view::{Event, Ladder, LifecycleKind, Stamp};

// classified(measured_machine): orthogonal physical channel layout width (71 floats: 37 book + 9 print + 12 reported + 13 lifecycle/rfq/schedule)
/// Width of the factored persistent physical state vector per tracked subject.
pub(super) const P: usize = 71;
pub(super) type Physical = [f32; P];

// classified(measured_machine): touch-relative depth band distances in venue ticks (CONSTITUTION.md §5.1)
/// Touch-relative depth band horizons in venue ticks (or relative bps when no discrete grid exists).
pub(super) const BANDS: [f64; 6] = [1.0, 2.0, 5.0, 10.0, 25.0, 100.0];

// classified(measured_machine): number of top book levels used in opposite-side microprice (CONSTITUTION.md §5.1)
const MICROPRICE_LEVELS: usize = 3;

// classified(measured_machine): basis-point scaling factor (1e4 bps = 1.0) for log-return encoding
const BPS_SCALE: f64 = 10_000.0;

// classified(measured_machine): relative 1-bp fallback step when an instrument has no declared discrete tick grid
const RELATIVE_BP_STEP: f64 = 1e-4;

// classified(measured_machine): reference flow decay constant (10 s) for rolling volume-rate anchor
const FLOW_DECAY_PER_S: f64 = 0.1;

// classified(measured_machine): reference realized tick-volatility decay constant (60 s) for scale anchor
const VOL_DECAY_PER_S: f64 = 1.0 / 60.0;

// classified(wire_fact): nanoseconds per second
const NS_PER_S: f64 = 1e-9;

// classified(measured_machine): upper clamp on extreme single-tick jump ratios to keep f32 features finite
const MAX_ASINH_INPUT: f64 = 1e12;

// ---- Channel layout indices (sequentially offset; zero magic literals) ----
// Group A: Microstructure [0..37)
pub(super) const IDX_HAS_BOOK: usize = 0;
pub(super) const IDX_IS_FULL: usize = IDX_HAS_BOOK + 1;
pub(super) const IDX_TWO_SIDED: usize = IDX_IS_FULL + 1;
pub(super) const IDX_SPREAD_TICKS: usize = IDX_TWO_SIDED + 1;
pub(super) const IDX_SPREAD_BPS: usize = IDX_SPREAD_TICKS + 1;
pub(super) const IDX_MICRO_VS_BID: usize = IDX_SPREAD_BPS + 1;
pub(super) const IDX_ASK_VS_MICRO: usize = IDX_MICRO_VS_BID + 1;
pub(super) const IDX_BID_BANDS: usize = IDX_ASK_VS_MICRO + 1;
pub(super) const IDX_ASK_BANDS: usize = IDX_BID_BANDS + BANDS.len();
pub(super) const IDX_BAND_OBS: usize = IDX_ASK_BANDS + BANDS.len();
pub(super) const IDX_BAND_IMB: usize = IDX_BAND_OBS + BANDS.len();
pub(super) const IDX_OFI_TOP: usize = IDX_BAND_IMB + BANDS.len();
pub(super) const IDX_OFI_BAND5: usize = IDX_OFI_TOP + 1;
pub(super) const IDX_DEPL_NET: usize = IDX_OFI_BAND5 + 1;
pub(super) const IDX_DEPL_TOT: usize = IDX_DEPL_NET + 1;
pub(super) const IDX_DBID_TICKS: usize = IDX_DEPL_TOT + 1;
pub(super) const IDX_DASK_TICKS: usize = IDX_DBID_TICKS + 1;

// Group B: Flow & Print [37..46)
pub(super) const IDX_HAS_PRINT: usize = IDX_DASK_TICKS + 1;
pub(super) const IDX_PRINT_SIDE_KNOWN: usize = IDX_HAS_PRINT + 1;
pub(super) const IDX_BUY_VOL: usize = IDX_PRINT_SIDE_KNOWN + 1;
pub(super) const IDX_SELL_VOL: usize = IDX_BUY_VOL + 1;
pub(super) const IDX_UNSIGN_VOL: usize = IDX_SELL_VOL + 1;
pub(super) const IDX_PRINT_VS_BID: usize = IDX_UNSIGN_VOL + 1;
pub(super) const IDX_PRINT_VS_ASK: usize = IDX_PRINT_VS_BID + 1;
pub(super) const IDX_PRINT_RET: usize = IDX_PRINT_VS_ASK + 1;
pub(super) const IDX_PRINT_INTENSITY: usize = IDX_PRINT_RET + 1;

// Group C: Reported / External Measurement [46..58)
pub(super) const IDX_HAS_REPORTED: usize = IDX_PRINT_INTENSITY + 1;
pub(super) const IDX_REP_LEVEL: usize = IDX_HAS_REPORTED + 1;
pub(super) const IDX_REP_RET: usize = IDX_REP_LEVEL + 1;
pub(super) const IDX_REP_ABS_RET: usize = IDX_REP_RET + 1;
pub(super) const IDX_REP_REV: usize = IDX_REP_ABS_RET + 1;
pub(super) const IDX_HAS_PUB_DELAY: usize = IDX_REP_REV + 1;
pub(super) const IDX_PUB_DELAY: usize = IDX_HAS_PUB_DELAY + 1;
pub(super) const IDX_DIM_BASE: usize = IDX_PUB_DELAY + 1;
// classified(wire_fact): exact::unit::Dimension has 5 orthogonal variants
const NUM_DIMENSIONS: usize = 5;

// Group D: Lifecycle, RFQ & Ex-Ante Schedule [58..71)
pub(super) const IDX_LIFE_BASE: usize = IDX_DIM_BASE + NUM_DIMENSIONS;
// classified(wire_fact): view::LifecycleKind has 7 orthogonal variants
const NUM_LIFECYCLE_KINDS: usize = 7;
pub(super) const IDX_HAS_RFQ: usize = IDX_LIFE_BASE + NUM_LIFECYCLE_KINDS;
pub(super) const IDX_RFQ_PRESSURE: usize = IDX_HAS_RFQ + 1;
pub(super) const IDX_RFQ_QTY: usize = IDX_RFQ_PRESSURE + 1;
pub(super) const IDX_RFQ_LEGS: usize = IDX_RFQ_QTY + 1;
pub(super) const IDX_HAS_EX_ANTE_EXP: usize = IDX_RFQ_LEGS + 1;
pub(super) const IDX_EX_ANTE_TTE: usize = IDX_HAS_EX_ANTE_EXP + 1;

/// Bitmask of which physical channel groups were observed by an event.
#[derive(Clone, Copy, Default)]
pub(super) struct GroupMask {
    pub book: bool,
    pub print: bool,
    pub reported: bool,
    pub meta: bool,
}

#[cfg(test)]
impl GroupMask {
    #[inline]
    fn contains(self, idx: usize) -> bool {
        if idx < IDX_HAS_PRINT {
            self.book
        } else if idx < IDX_HAS_REPORTED {
            self.print
        } else if idx < IDX_LIFE_BASE {
            self.reported
        } else {
            self.meta
        }
    }
}

/// Whether channel `idx` is an instantaneous flow/return impulse (Hawkes/shot-noise decay toward 0)
/// rather than a persistent physical state level (conditional EMA).
#[cfg(test)]
#[inline]
pub(super) const fn is_impulse(idx: usize) -> bool {
    matches!(
        idx,
        IDX_OFI_TOP
            | IDX_OFI_BAND5
            | IDX_DEPL_NET
            | IDX_DEPL_TOT
            | IDX_DBID_TICKS
            | IDX_DASK_TICKS
            | IDX_BUY_VOL
            | IDX_SELL_VOL
            | IDX_UNSIGN_VOL
            | IDX_PRINT_RET
            | IDX_PRINT_INTENSITY
            | IDX_REP_RET
            | IDX_REP_ABS_RET
            | IDX_RFQ_PRESSURE
            | IDX_RFQ_QTY
    )
}

/// Caching state for discrete venue tick-step resolution per subject (`Anchor64`).
/// Eliminates scanning `View::venue_terms()` and cloning `Listing` on every `BookUpdates` tick
/// while invalidating immediately whenever a new `VenueTermDeclared` or listing update arrives.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum TickCache {
    /// Never resolved or invalidated by `ListingDeclared` / `AgreementTerms`.
    #[default]
    Unresolved,
    /// Resolved from `View::resolve_venue_terms` at `tick_terms_len`.
    FromTerms,
    /// `View::resolve_venue_terms` had no matching terms at `tick_terms_len`; using ladder fallback if present.
    NoTerms,
}

/// Exact `f64` physical reference anchor retained per subject so single-tick offsets, OFI,
/// depletion, and log-returns are computed with 53-bit significand precision before entering `f32`.
#[derive(Clone, Default)]
pub(super) struct Anchor64 {
    pub bid: Option<f64>,
    pub bid_qty: f64,
    pub ask: Option<f64>,
    pub ask_qty: f64,
    pub band5_bid_qty: f64,
    pub band5_ask_qty: f64,
    pub last_print: Option<f64>,
    pub reported: Option<f64>,
    pub tick_step: Option<f64>,
    /// Cached `(start, end, step)` price bands when `ResolvedVenueTerms::price_bands` is non-empty.
    pub tick_bands: Vec<(f64, f64, f64)>,
    /// `View::structural_venue_terms_for(origin).count()` when tick metadata was resolved (ignores
    /// non-structural `RestingReward` incentive additions that cannot alter price ticks).
    pub tick_terms_len: usize,
    /// Cache validity state for `tick_step` / `tick_bands`.
    pub tick_cache: TickCache,
    pub ex_ante_expiry_ns: Option<u64>,
    /// Whether `ex_ante_expiry_ns` still needs parent-agreement lineage resolution when the
    /// listing first receives a live book/trade or is explicitly observed (avoids eager
    /// `View::resolved_listing` across hundreds of thousands of unquoted declarations).
    pub expiry_needs_resolve: bool,
    pub ended: bool,
    /// Exponentially decayed trade + book-depletion volume per second (for physical fill hazard).
    pub flow_rate: f64,
    /// Exponentially decayed squared tick-change per second (for physical horizon-scale anchor).
    pub tick_var_per_s: f64,
    /// Last wall timestamp when `flow_rate` / `tick_var_per_s` were decayed.
    pub rate_wall_ns: Option<u64>,
}

impl Anchor64 {
    /// Decay rolling physical rate anchors (`flow_rate`, `tick_var_per_s`) to `wall_ns`.
    pub(super) fn decay_rates(&mut self, wall_ns: u64) -> f64 {
        let dt_s = match self.rate_wall_ns {
            Some(prev) if wall_ns > prev => f64::from(float_of(wall_ns - prev)) * NS_PER_S,
            Some(_) | None => 0.0,
        };
        if dt_s > 0.0 {
            self.flow_rate *= (-FLOW_DECAY_PER_S * dt_s).exp();
            self.tick_var_per_s *= (-VOL_DECAY_PER_S * dt_s).exp();
        }
        self.rate_wall_ns = Some(wall_ns);
        dt_s
    }

    /// Realized tick standard deviation over 1 second, strictly non-negative and finite.
    pub(super) fn realized_vol_ticks_1s(&self) -> f32 {
        let v = self.tick_var_per_s.max(0.0).sqrt();
        if v.is_finite() {
            v.elem::<f32>()
        } else {
            0.0
        }
    }

    /// Recent flow rate (units / second) for physical queue-depletion anchor.
    pub(super) fn recent_flow_rate(&self) -> f32 {
        if self.flow_rate.is_finite() && self.flow_rate > 0.0 {
            self.flow_rate.elem::<f32>()
        } else {
            0.0
        }
    }
}

/// Convert an exact rational `Q` to `f64` preserving full 53-bit significand precision.
pub fn q_to_f64(q: &Q) -> Option<f64> {
    match q {
        Q::Zero => Some(0.0),
        Q::Of { sign, size } => {
            let num = mag_to_f64(size.numer().as_mag())?;
            let den = mag_to_f64(size.denom().as_mag())?;
            if den <= 0.0 || !num.is_finite() || !den.is_finite() {
                return None;
            }
            let ratio = num / den;
            if !ratio.is_finite() {
                return None;
            }
            Some(match sign {
                Sign::Pos => ratio,
                Sign::Neg => -ratio,
            })
        }
    }
}

fn mag_to_f64(m: &Mag) -> Option<f64> {
    match m {
        Mag::Small { value } => Some(u64_to_f64(*value)),
        Mag::Wide { .. } => {
            let mut acc = 0.0f64;
            // classified(wire_fact): 2^64 base for little-endian u64 limbs
            const BASE: f64 = 18_446_744_073_709_551_616.0;
            for i in (0..m.limb_len()).rev() {
                acc = acc * BASE + u64_to_f64(m.limb_at(i));
                if !acc.is_finite() {
                    return None;
                }
            }
            Some(acc)
        }
    }
}

fn u64_to_f64(x: u64) -> f64 {
    // Exact conversion via two 32-bit halves (zero `as` cast).
    // classified(wire_fact): 2^32 radix for u64 high-word reconstruction
    const RADIX32: f64 = 4_294_967_296.0;
    let hi = u32::try_from(x >> 32).expect("high 32 bits fit in u32");
    let lo = u32::try_from(x & 0xFFFF_FFFF).expect("low 32 bits fit in u32");
    f64::from(hi) * RADIX32 + f64::from(lo)
}

#[inline]
fn safe_asinh(x: f64) -> f32 {
    if !x.is_finite() {
        return 0.0;
    }
    x.clamp(-MAX_ASINH_INPUT, MAX_ASINH_INPUT)
        .asinh()
        .elem::<f32>()
}

#[inline]
fn safe_log1p(x: f64) -> f32 {
    if !x.is_finite() || x <= 0.0 {
        return 0.0;
    }
    x.min(MAX_ASINH_INPUT).ln_1p().elem::<f32>()
}

// classified(wire_fact): exact IEEE-754 binary64 powers of 10 (10^0 .. 10^18) matching view::market::FINEST
const POW10: [f64; 19] = [
    1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
    1e17, 1e18,
];

#[inline]
fn i64_to_f64(x: i64) -> f64 {
    let mag = u64_to_f64(x.unsigned_abs());
    if x < 0 { -mag } else { mag }
}

#[inline]
fn pow10_f64(scale: u8) -> f64 {
    let idx = usize::from(scale);
    if idx < POW10.len() {
        POW10[idx]
    } else {
        // classified(wire_fact): base-10 decimal radix
        const TEN: f64 = 10.0;
        TEN.powi(i32::from(scale))
    }
}

/// Visit `(price_f64, qty_f64)` levels of `ladder` best-first with ZERO `Q` / `Arc<[BookLevel]>`
/// materialization on scaled decimal books (`Ladder::units()`), falling back to `Ladder::iter()`
/// only for non-decimal `Stated` ladders. Stops immediately when `visit` returns `false`.
#[inline]
fn for_each_level_f64(ladder: &Ladder, mut visit: impl FnMut(f64, f64) -> bool) {
    if let Some((ps, qs, iter)) = ladder.units() {
        let p_den = pow10_f64(ps);
        let q_den = pow10_f64(qs);
        for (p, q) in iter {
            if !visit(i64_to_f64(p) / p_den, i64_to_f64(q) / q_den) {
                break;
            }
        }
    } else {
        for lvl in ladder.iter() {
            if let (Some(p), Some(q)) = (q_to_f64(&lvl.price), q_to_f64(&lvl.qty)) {
                if !visit(p, q) {
                    break;
                }
            }
        }
    }
}

#[inline]
fn first_level_f64(ladder: &Ladder) -> Option<(f64, f64)> {
    let mut out = None;
    for_each_level_f64(ladder, |p, q| {
        out = Some((p, q));
        false
    });
    out
}

/// Resolve minimum positive adjacent ladder price step across standing `bids`/`asks`.
fn ladder_min_step(bids: Option<&Ladder>, asks: Option<&Ladder>) -> Option<f64> {
    // classified(measured_machine): scan top 16 ladder levels when inferring fallback tick step
    const MAX_SCAN_LEVELS: usize = 16;
    let mut best: Option<f64> = None;
    for ladder in [bids, asks].into_iter().flatten() {
        let mut prev: Option<f64> = None;
        let mut count = 0usize;
        for_each_level_f64(ladder, |p, _q| {
            if let Some(last) = prev {
                let diff = (p - last).abs();
                if diff > 0.0 && diff.is_finite() {
                    best = Some(match best {
                        Some(cur) => cur.min(diff),
                        None => diff,
                    });
                }
            }
            prev = Some(p);
            count += 1;
            count < MAX_SCAN_LEVELS
        });
    }
    best
}

/// Inputs needed to resolve or evaluate a cached discrete tick step for one listing.
pub(super) struct TickQuery<'a> {
    pub origin: &'a str,
    pub listing: &'a Agreement,
    pub price_f64: Option<f64>,
    pub bids: Option<&'a Ladder>,
    pub asks: Option<&'a Ladder>,
    pub stamp: Stamp,
}

struct ExpiryQuantities {
    can_close_early: Quantity,
    close_time: Quantity,
    window_end: Quantity,
}

fn expiry_quantities() -> &'static ExpiryQuantities {
    static QUANTITIES: OnceLock<ExpiryQuantities> = OnceLock::new();
    QUANTITIES.get_or_init(|| ExpiryQuantities {
        can_close_early: Quantity::of(Scoped::of(b"term", b"can_close_early")),
        close_time: Quantity::of(Scoped::of(b"term", b"close time")),
        window_end: Quantity::of(Scoped::of(b"term", b"window_end")),
    })
}

struct DirectExpiryScan {
    can_close_early: Option<bool>,
    close_time: Option<u64>,
    window_end: Option<u64>,
    has_parent: bool,
    touches_expiry: bool,
    has_non_inline: bool,
}

fn scan_expiry_params(params: &[Param]) -> DirectExpiryScan {
    let q = expiry_quantities();
    let mut can_close_early: Option<bool> = None;
    let mut can_close_conflict = false;
    let mut close_time: Option<u64> = None;
    let mut close_conflict = false;
    let mut window_end: Option<u64> = None;
    let mut window_conflict = false;
    let mut has_parent = false;
    let mut touches_expiry = false;
    let mut has_non_inline = false;

    for param in params {
        match &param.value {
            ParamValue::Inline { .. } => {}
            ParamValue::Agreement { .. } => {
                has_parent = true;
                has_non_inline = true;
            }
            ParamValue::Flag { value } => {
                has_non_inline = true;
                if param.quantity == q.can_close_early {
                    touches_expiry = true;
                    match can_close_early {
                        None => can_close_early = Some(*value),
                        Some(prev) if prev == *value => {}
                        Some(_) => can_close_conflict = true,
                    }
                }
            }
            ParamValue::Instant { value } => {
                has_non_inline = true;
                if param.quantity == q.close_time {
                    touches_expiry = true;
                    if let Some(ns) = int_to_u64(value.ticks_ns()) {
                        match close_time {
                            None => close_time = Some(ns),
                            Some(prev) if prev == ns => {}
                            Some(_) => close_conflict = true,
                        }
                    }
                } else if param.quantity == q.window_end {
                    touches_expiry = true;
                    if let Some(ns) = int_to_u64(value.ticks_ns()) {
                        match window_end {
                            None => window_end = Some(ns),
                            Some(prev) if prev == ns => {}
                            Some(_) => window_conflict = true,
                        }
                    }
                }
            }
            ParamValue::Scalar { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Quantity { .. }
            | ParamValue::Legs { .. }
            | ParamValue::Source { .. } => {
                has_non_inline = true;
            }
        }
    }

    DirectExpiryScan {
        can_close_early: if can_close_conflict { None } else { can_close_early },
        close_time: if close_conflict { None } else { close_time },
        window_end: if window_conflict { None } else { window_end },
        has_parent,
        touches_expiry,
        has_non_inline,
    }
}

/// Populate `anchor`'s cached tick schedule from `View::resolve_venue_terms` (passing the direct
/// `Listing` lookup to avoid scanning by code), falling back to adjacent ladder step on miss.
fn refresh_tick_cache(view: &view::View, query: &TickQuery<'_>, anchor: &mut Anchor64) {
    let terms_len = view.structural_venue_terms_for(query.origin).count();
    anchor.tick_terms_len = terms_len;
    if view.holds_listing(query.listing) {
        if let Ok(code) = std::str::from_utf8(query.listing.id().code()) {
            let ticks = match PosMag::from_u64(query.stamp.wall_ns) {
                Some(mag) => Int::Of {
                    sign: Sign::Pos,
                    mag,
                },
                None => Int::Zero,
            };
            let at = UtcInstant::on(
                Clock::of(Scoped::of(b"clock", b"host_utc")),
                ticks,
                Precision::of(PosMag::one()),
            );
            let direct = view.listing(query.listing);
            if anchor.expiry_needs_resolve {
                if let Some(l) = direct.as_ref() {
                    anchor.ex_ante_expiry_ns = l
                        .ex_ante_scheduled_expiry()
                        .and_then(|inst| int_to_u64(inst.ticks_ns()));
                    anchor.expiry_needs_resolve = false;
                }
            }
            if let Ok(terms) =
                view.resolve_venue_terms(query.origin, "", code, direct.as_ref(), &[], &at)
            {
                let base = q_to_f64(&terms.price_tick.to_q()).filter(|v| v.is_finite() && *v > 0.0);
                let mut bands = Vec::with_capacity(terms.price_bands.len());
                for band in &terms.price_bands {
                    if let (Some(lo), Some(hi), Some(step)) = (
                        q_to_f64(&band.start),
                        q_to_f64(&band.end),
                        q_to_f64(&band.step.to_q()),
                    ) {
                        if lo.is_finite() && hi.is_finite() && step.is_finite() && step > 0.0 {
                            bands.push((lo, hi, step));
                        }
                    }
                }
                anchor.tick_step = base;
                anchor.tick_bands = bands;
                anchor.tick_cache = TickCache::FromTerms;
                return;
            }
        }
    }
    anchor.tick_bands.clear();
    anchor.tick_cache = TickCache::NoTerms;
    if let Some(step) = ladder_min_step(query.bids, query.asks) {
        anchor.tick_step = Some(step);
    }
}

/// Evaluate the cached discrete tick step for `anchor` at optional reference price `price_f64`,
/// refreshing the cache ONLY when `TickCache::Unresolved` or the origin's structural venue term
/// count changed.
pub(super) fn resolve_tick_cached(
    view: &view::View,
    query: &TickQuery<'_>,
    anchor: &mut Anchor64,
) -> Option<f64> {
    let terms_len = view.structural_venue_terms_for(query.origin).count();
    if anchor.tick_cache == TickCache::Unresolved || anchor.tick_terms_len != terms_len {
        refresh_tick_cache(view, query, anchor);
    } else if anchor.tick_cache == TickCache::NoTerms
        && anchor.tick_step.is_none()
        && (query.bids.is_some_and(|l| l.len() > 1) || query.asks.is_some_and(|l| l.len() > 1))
    {
        if let Some(step) = ladder_min_step(query.bids, query.asks) {
            anchor.tick_step = Some(step);
        }
    }
    if !anchor.tick_bands.is_empty() {
        if let Some(p) = query.price_f64 {
            for &(lo, hi, step) in &anchor.tick_bands {
                if p >= lo && p <= hi {
                    return Some(step);
                }
            }
        }
    }
    anchor.tick_step
}

/// Effective step for tick-normalized distances: discrete tick if known, else 1 bp of reference price.
#[inline]
fn effective_step(tick: Option<f64>, ref_price: f64) -> f64 {
    match tick {
        Some(t) if t > 0.0 && t.is_finite() => t,
        Some(_) | None => (ref_price.abs() * RELATIVE_BP_STEP).max(f64::MIN_POSITIVE),
    }
}

/// 3-level quantity-weighted opposite-side microprice (`CONSTITUTION.md` §5.1).
/// Returns `(microprice, best_bid, best_ask)`. Never falls back to a naive midpoint.
fn microprice_3(bids: &Ladder, asks: &Ladder) -> Option<(f64, f64, f64)> {
    let mut b_qty = 0.0f64;
    let mut b_px_qty = 0.0f64;
    let mut best_bid = None;
    let mut b_seen = 0usize;
    for_each_level_f64(bids, |p, q| {
        if q > 0.0 {
            if best_bid.is_none() {
                best_bid = Some(p);
            }
            b_qty += q;
            b_px_qty += p * q;
        }
        b_seen += 1;
        b_seen < MICROPRICE_LEVELS
    });
    let mut a_qty = 0.0f64;
    let mut a_px_qty = 0.0f64;
    let mut best_ask = None;
    let mut a_seen = 0usize;
    for_each_level_f64(asks, |p, q| {
        if q > 0.0 {
            if best_ask.is_none() {
                best_ask = Some(p);
            }
            a_qty += q;
            a_px_qty += p * q;
        }
        a_seen += 1;
        a_seen < MICROPRICE_LEVELS
    });
    let (bb, ba) = (best_bid?, best_ask?);
    let total = b_qty + a_qty;
    if total <= 0.0 || b_qty <= 0.0 || a_qty <= 0.0 {
        return None;
    }
    let b_mean = b_px_qty / b_qty;
    let a_mean = a_px_qty / a_qty;
    // Opposite-side quantity weighting: heavy bid depth pulls microprice toward ask, heavy ask toward bid.
    let micro = (b_qty * a_mean + a_qty * b_mean) / total;
    Some((micro, bb, ba))
}

/// Touch-anchored cumulative quantities at `BANDS` distances (in `step` units) from `touch`.
fn cumulative_bands(ladder: &Ladder, touch: f64, step: f64, is_bid: bool) -> [f64; 6] {
    let mut out = [0.0f64; 6];
    let limits = BANDS.map(|b| b * step);
    let max_dist = limits[limits.len() - 1];
    let mut first_band = 0usize;
    for_each_level_f64(ladder, |p, q| {
        if q <= 0.0 {
            return true;
        }
        let dist = if is_bid { touch - p } else { p - touch };
        if dist < 0.0 {
            return true;
        }
        if dist > max_dist {
            return false;
        }
        while first_band < limits.len() && dist > limits[first_band] {
            first_band += 1;
        }
        for slot in &mut out[first_band..] {
            *slot += q;
        }
        true
    });
    out
}

/// Previous and current touch state for one side of the book.
struct TouchTransition {
    prev_px: Option<f64>,
    prev_qty: f64,
    curr_px: Option<f64>,
    curr_qty: f64,
}

/// Compute Cont-Kukanov-Stoikov top-of-book OFI and depletion from `(prev, curr)` touch state.
fn cks_ofi(bid: TouchTransition, ask: TouchTransition) -> (f64, f64, f64) {
    let bid_ofi = match (bid.prev_px, bid.curr_px) {
        (Some(pb), Some(cb)) => {
            if cb > pb {
                bid.curr_qty
            } else if cb < pb {
                -bid.prev_qty
            } else {
                bid.curr_qty - bid.prev_qty
            }
        }
        (None, Some(_)) => bid.curr_qty,
        (Some(_), None) => -bid.prev_qty,
        (None, None) => 0.0,
    };
    let ask_ofi = match (ask.prev_px, ask.curr_px) {
        (Some(pa), Some(ca)) => {
            if ca < pa {
                ask.curr_qty
            } else if ca > pa {
                -ask.prev_qty
            } else {
                ask.curr_qty - ask.prev_qty
            }
        }
        (None, Some(_)) => ask.curr_qty,
        (Some(_), None) => -ask.prev_qty,
        (None, None) => 0.0,
    };
    let bid_depl = (-bid_ofi).max(0.0);
    let ask_depl = (-ask_ofi).max(0.0);
    (bid_ofi - ask_ofi, bid_depl, ask_depl)
}

pub(super) fn int_to_u64(t: &Int) -> Option<u64> {
    match t {
        Int::Zero => Some(0),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } => match mag.as_mag() {
            Mag::Small { value } => Some(*value),
            Mag::Wide { .. } => None,
        },
        Int::Of {
            sign: Sign::Neg, ..
        } => None,
    }
}

struct BookInput<'a> {
    origin: &'a str,
    listing: &'a Agreement,
    bids: Option<&'a Ladder>,
    asks: Option<&'a Ladder>,
    is_full: bool,
    stamp: Stamp,
    folded: &'a view::Folded,
}

fn apply_book(
    input: BookInput<'_>,
    latest: &mut Physical,
    impulses: &mut Physical,
    anchor: &mut Anchor64,
) {
    let BookInput {
        origin,
        listing,
        bids,
        asks,
        is_full,
        stamp,
        folded,
    } = input;
    let (curr_bid, curr_bid_qty) = match bids.and_then(first_level_f64) {
        Some((p, q)) => (Some(p), q),
        None => (None, 0.0),
    };
    let (curr_ask, curr_ask_qty) = match asks.and_then(first_level_f64) {
        Some((p, q)) => (Some(p), q),
        None => (None, 0.0),
    };

    let active_tick = if curr_bid.is_some() || curr_ask.is_some() {
        resolve_tick_cached(
            &folded.view,
            &TickQuery {
                origin,
                listing,
                price_f64: curr_bid.or(curr_ask),
                bids,
                asks,
                stamp,
            },
            anchor,
        )
    } else {
        anchor.tick_step
    };
    let ref_px = match (curr_bid, curr_ask) {
        (Some(b), Some(a)) => b.abs().max(a.abs()),
        (Some(x), None) | (None, Some(x)) => x.abs(),
        (None, None) => 1.0,
    };
    let step = effective_step(active_tick, ref_px);

    let has_book = curr_bid.is_some() || curr_ask.is_some();
    latest[IDX_HAS_BOOK] = f32::from(has_book);
    latest[IDX_IS_FULL] = f32::from(is_full && has_book);
    latest[IDX_TWO_SIDED] = f32::from(curr_bid.is_some() && curr_ask.is_some());

    if let (Some(b), Some(a)) = (curr_bid, curr_ask) {
        let spread = (a - b).max(0.0);
        latest[IDX_SPREAD_TICKS] = safe_asinh(spread / step);
        let widest = b.abs().max(a.abs());
        let spread_bps = if widest > 0.0 {
            (spread / widest) * BPS_SCALE
        } else {
            0.0
        };
        latest[IDX_SPREAD_BPS] = safe_asinh(spread_bps);
        if let (Some(bl), Some(al)) = (bids, asks) {
            if let Some((micro, bb, ba)) = microprice_3(bl, al) {
                latest[IDX_MICRO_VS_BID] = safe_asinh((micro - bb) / step);
                latest[IDX_ASK_VS_MICRO] = safe_asinh((ba - micro) / step);
            } else {
                latest[IDX_MICRO_VS_BID] = 0.0;
                latest[IDX_ASK_VS_MICRO] = 0.0;
            }
        }
    } else {
        latest[IDX_SPREAD_TICKS] = 0.0;
        latest[IDX_SPREAD_BPS] = 0.0;
        latest[IDX_MICRO_VS_BID] = 0.0;
        latest[IDX_ASK_VS_MICRO] = 0.0;
    }

    let bid_bands = match (bids, curr_bid) {
        (Some(bl), Some(bb)) => cumulative_bands(bl, bb, step, true),
        (Some(_), None) | (None, Some(_)) | (None, None) => [0.0; 6],
    };
    let ask_bands = match (asks, curr_ask) {
        (Some(al), Some(ba)) => cumulative_bands(al, ba, step, false),
        (Some(_), None) | (None, Some(_)) | (None, None) => [0.0; 6],
    };
    for i in 0..BANDS.len() {
        let obs = if i == 0 {
            has_book
        } else {
            is_full && has_book
        };
        latest[IDX_BAND_OBS + i] = f32::from(obs);
        if obs {
            latest[IDX_BID_BANDS + i] = safe_log1p(bid_bands[i]);
            latest[IDX_ASK_BANDS + i] = safe_log1p(ask_bands[i]);
            let tot = bid_bands[i] + ask_bands[i];
            latest[IDX_BAND_IMB + i] = if tot > 0.0 {
                ((bid_bands[i] - ask_bands[i]) / tot).elem::<f32>()
            } else {
                0.0
            };
        } else {
            latest[IDX_BID_BANDS + i] = 0.0;
            latest[IDX_ASK_BANDS + i] = 0.0;
            latest[IDX_BAND_IMB + i] = 0.0;
        }
    }

    let (ofi_top, bid_depl, ask_depl) = cks_ofi(
        TouchTransition {
            prev_px: anchor.bid,
            prev_qty: anchor.bid_qty,
            curr_px: curr_bid,
            curr_qty: curr_bid_qty,
        },
        TouchTransition {
            prev_px: anchor.ask,
            prev_qty: anchor.ask_qty,
            curr_px: curr_ask,
            curr_qty: curr_ask_qty,
        },
    );
    let band5_bid = if is_full { bid_bands[2] } else { curr_bid_qty };
    let band5_ask = if is_full { ask_bands[2] } else { curr_ask_qty };
    let (ofi_band5, _, _) = cks_ofi(
        TouchTransition {
            prev_px: anchor.bid,
            prev_qty: anchor.band5_bid_qty,
            curr_px: curr_bid,
            curr_qty: band5_bid,
        },
        TouchTransition {
            prev_px: anchor.ask,
            prev_qty: anchor.band5_ask_qty,
            curr_px: curr_ask,
            curr_qty: band5_ask,
        },
    );

    let dbid_ticks = match (anchor.bid, curr_bid) {
        (Some(pb), Some(cb)) => (cb - pb) / step,
        (Some(_), None) | (None, Some(_)) | (None, None) => 0.0,
    };
    let dask_ticks = match (anchor.ask, curr_ask) {
        (Some(pa), Some(ca)) => (ca - pa) / step,
        (Some(_), None) | (None, Some(_)) | (None, None) => 0.0,
    };

    let ofi_top_f = safe_asinh(ofi_top);
    let ofi_b5_f = safe_asinh(ofi_band5);
    let depl_net_f = safe_asinh(bid_depl - ask_depl);
    let depl_tot_f = safe_log1p(bid_depl + ask_depl);
    let dbid_f = safe_asinh(dbid_ticks);
    let dask_f = safe_asinh(dask_ticks);

    impulses[IDX_OFI_TOP] = ofi_top_f;
    impulses[IDX_OFI_BAND5] = ofi_b5_f;
    impulses[IDX_DEPL_NET] = depl_net_f;
    impulses[IDX_DEPL_TOT] = depl_tot_f;
    impulses[IDX_DBID_TICKS] = dbid_f;
    impulses[IDX_DASK_TICKS] = dask_f;

    latest[IDX_OFI_TOP] = ofi_top_f;
    latest[IDX_OFI_BAND5] = ofi_b5_f;
    latest[IDX_DEPL_NET] = depl_net_f;
    latest[IDX_DEPL_TOT] = depl_tot_f;
    latest[IDX_DBID_TICKS] = dbid_f;
    latest[IDX_DASK_TICKS] = dask_f;

    let depl_vol = bid_depl + ask_depl;
    if depl_vol.is_finite() && depl_vol > 0.0 {
        anchor.flow_rate += FLOW_DECAY_PER_S * depl_vol;
    }
    let tick_sq = dbid_ticks * dbid_ticks + dask_ticks * dask_ticks;
    if tick_sq.is_finite() && tick_sq > 0.0 {
        // classified(measured_machine): average squared tick change across bid and ask sides
        const HALF: f64 = 0.5;
        anchor.tick_var_per_s += VOL_DECAY_PER_S * HALF * tick_sq.min(MAX_ASINH_INPUT);
    }

    anchor.bid = curr_bid;
    anchor.bid_qty = curr_bid_qty;
    anchor.ask = curr_ask;
    anchor.ask_qty = curr_ask_qty;
    anchor.band5_bid_qty = band5_bid;
    anchor.band5_ask_qty = band5_ask;
    update_ex_ante_tte(stamp.wall_ns, latest, anchor);
}

/// Update persistent `latest` physical state and `anchor` strictly for the physical coordinate
/// group(s) observed by `event`, returning the `GroupMask` and instantaneous impulse vector for
/// dual-clock filtering. Never zeroes out unrelated channel groups.
pub(super) fn apply_event(
    event: &Event,
    _subject: &Subject,
    stamp: Stamp,
    folded: &view::Folded,
    latest: &mut Physical,
    anchor: &mut Anchor64,
) -> (GroupMask, Physical) {
    let mut mask = GroupMask::default();
    let mut impulses = [0.0f32; P];
    let _dt_s = anchor.decay_rates(stamp.wall_ns);

    match event {
        Event::BookSnapshot {
            origin,
            listing,
            extent,
            ..
        } => {
            mask.book = true;
            let (bids, asks, is_full) = match extent {
                BookExtent::Full => match folded.market.book(origin, listing) {
                    Some(b) => (Some(&b.bids), Some(&b.asks), true),
                    None => (None, None, true),
                },
                BookExtent::Top => match folded.market.top(origin, listing) {
                    Some(t) => (Some(&t.bids), Some(&t.asks), false),
                    None => match folded.market.book(origin, listing) {
                        Some(b) => (Some(&b.bids), Some(&b.asks), true),
                        None => (None, None, false),
                    },
                },
            };
            apply_book(
                BookInput {
                    origin,
                    listing,
                    bids,
                    asks,
                    is_full,
                    stamp,
                    folded,
                },
                latest,
                &mut impulses,
                anchor,
            );
        }
        Event::BookUpdates {
            origin, listing, ..
        } => {
            mask.book = true;
            let (bids, asks, is_full) = match folded.market.book(origin, listing) {
                Some(b) => (Some(&b.bids), Some(&b.asks), true),
                None => match folded.market.top(origin, listing) {
                    Some(t) => (Some(&t.bids), Some(&t.asks), false),
                    None => (None, None, false),
                },
            };
            apply_book(
                BookInput {
                    origin,
                    listing,
                    bids,
                    asks,
                    is_full,
                    stamp,
                    folded,
                },
                latest,
                &mut impulses,
                anchor,
            );
        }
        Event::TradePrint {
            side, price, qty, ..
        } => {
            mask.print = true;
            let px = q_to_f64(price);
            let mut q = 0.0f64;
            if let Some(v) = q_to_f64(qty) {
                q = v.max(0.0);
            }
            latest[IDX_HAS_PRINT] = 1.0;
            latest[IDX_PRINT_SIDE_KNOWN] = f32::from(side.is_some());

            let buy_v = if *side == Some(Side::Buy) {
                safe_log1p(q)
            } else {
                0.0
            };
            let sell_v = if *side == Some(Side::Sell) {
                safe_log1p(q)
            } else {
                0.0
            };
            let unsign_v = if side.is_none() { safe_log1p(q) } else { 0.0 };
            impulses[IDX_BUY_VOL] = buy_v;
            impulses[IDX_SELL_VOL] = sell_v;
            impulses[IDX_UNSIGN_VOL] = unsign_v;
            impulses[IDX_PRINT_INTENSITY] = 1.0;
            latest[IDX_BUY_VOL] = buy_v;
            latest[IDX_SELL_VOL] = sell_v;
            latest[IDX_UNSIGN_VOL] = unsign_v;
            latest[IDX_PRINT_INTENSITY] = 1.0;

            if let Some(p) = px {
                let step = effective_step(anchor.tick_step, p);
                latest[IDX_PRINT_VS_BID] = match anchor.bid {
                    Some(b) => safe_asinh((p - b) / step),
                    None => 0.0,
                };
                latest[IDX_PRINT_VS_ASK] = match anchor.ask {
                    Some(a) => safe_asinh((p - a) / step),
                    None => 0.0,
                };
                let ret_bps = match anchor.last_print {
                    Some(prev) if prev > 0.0 && p > 0.0 => (p / prev).ln() * BPS_SCALE,
                    Some(prev) => (p - prev) / step,
                    None => 0.0,
                };
                let ret_f = safe_asinh(ret_bps);
                impulses[IDX_PRINT_RET] = ret_f;
                latest[IDX_PRINT_RET] = ret_f;
                if let Some(prev) = anchor.last_print {
                    let dtick = (p - prev) / step;
                    if dtick.is_finite() && dtick != 0.0 {
                        anchor.tick_var_per_s +=
                            VOL_DECAY_PER_S * (dtick * dtick).min(MAX_ASINH_INPUT);
                    }
                }
                anchor.last_print = Some(p);
            }
            if q.is_finite() && q > 0.0 {
                anchor.flow_rate += FLOW_DECAY_PER_S * q;
            }
        }
        Event::StreamTick {
            value,
            unit,
            valid_at,
            ..
        } => {
            mask.reported = true;
            apply_reported(
                ReportedInput {
                    value,
                    unit,
                    valid_at: valid_at.as_ref(),
                    revision_seq: 0,
                    stamp,
                },
                latest,
                &mut impulses,
                anchor,
            );
        }
        Event::OfficialRelease {
            value,
            unit,
            valid_at,
            revision_seq,
            ..
        } => {
            mask.reported = true;
            apply_reported(
                ReportedInput {
                    value,
                    unit,
                    valid_at: valid_at.as_ref(),
                    revision_seq: u64::from(*revision_seq),
                    stamp,
                },
                latest,
                &mut impulses,
                anchor,
            );
        }
        Event::ListingDeclared { params, .. } => {
            mask.meta = true;
            anchor.tick_cache = TickCache::Unresolved;
            let scan = scan_expiry_params(params);
            if scan.can_close_early == Some(true) {
                anchor.ex_ante_expiry_ns = scan.window_end;
                anchor.expiry_needs_resolve = scan.window_end.is_none() && scan.has_parent;
            } else if scan.close_time.is_some() {
                anchor.ex_ante_expiry_ns = scan.close_time;
                anchor.expiry_needs_resolve = scan.can_close_early.is_none() && scan.has_parent;
            } else {
                anchor.ex_ante_expiry_ns = scan.window_end;
                anchor.expiry_needs_resolve = scan.has_parent;
            }
            update_ex_ante_tte(stamp.wall_ns, latest, anchor);
        }
        Event::AgreementTerms { agreement, params } => {
            mask.meta = true;
            let scan = scan_expiry_params(params);
            if scan.has_non_inline && folded.view.holds_listing(agreement) {
                anchor.tick_cache = TickCache::Unresolved;
            }
            if scan.touches_expiry || scan.has_parent {
                if scan.can_close_early == Some(true) {
                    anchor.ex_ante_expiry_ns = scan.window_end;
                    anchor.expiry_needs_resolve =
                        scan.window_end.is_none() && folded.view.holds_listing(agreement);
                } else if scan.can_close_early == Some(false) && scan.close_time.is_some() {
                    anchor.ex_ante_expiry_ns = scan.close_time;
                    anchor.expiry_needs_resolve = false;
                } else if folded.view.holds_listing(agreement) {
                    anchor.expiry_needs_resolve = true;
                }
            }
            update_ex_ante_tte(stamp.wall_ns, latest, anchor);
        }
        Event::LifecycleSignal { kind, .. } => {
            mask.meta = true;
            let idx = match kind {
                LifecycleKind::Created => 0,
                LifecycleKind::Activated => 1,
                LifecycleKind::Halted => 2,
                LifecycleKind::Resumed => 3,
                LifecycleKind::Closed => 4,
                LifecycleKind::Finalized => 5,
                LifecycleKind::CorporateAction => 6,
            };
            for k in 0..7 {
                latest[IDX_LIFE_BASE + k] = f32::from(k == idx);
            }
            if matches!(kind, LifecycleKind::Closed | LifecycleKind::Finalized) {
                anchor.ended = true;
            }
            update_ex_ante_tte(stamp.wall_ns, latest, anchor);
        }
        Event::Determination { preliminary, .. } => {
            mask.meta = true;
            if !preliminary {
                anchor.ended = true;
            }
            update_ex_ante_tte(stamp.wall_ns, latest, anchor);
        }
        Event::SettlementFinalized { .. } => {
            mask.meta = true;
            anchor.ended = true;
            latest[IDX_LIFE_BASE + 5] = 1.0;
            update_ex_ante_tte(stamp.wall_ns, latest, anchor);
        }
        Event::RfqSignal {
            side,
            qty,
            details,
            ..
        } => {
            mask.meta = true;
            latest[IDX_HAS_RFQ] = 1.0;
            let mut q = 0.0f64;
            if let Some(v) = qty.as_ref().and_then(q_to_f64) {
                q = v.max(0.0);
            }
            let dir = match side {
                Some(Side::Buy) => 1.0,
                Some(Side::Sell) => -1.0,
                None => 0.0,
            };
            let pres = safe_asinh(dir * q);
            let qty_f = safe_log1p(q);
            impulses[IDX_RFQ_PRESSURE] = pres;
            impulses[IDX_RFQ_QTY] = qty_f;
            latest[IDX_RFQ_PRESSURE] = pres;
            latest[IDX_RFQ_QTY] = qty_f;
            if let Some(d) = details {
                latest[IDX_RFQ_LEGS] = count_of(d.legs.len());
            }
            update_ex_ante_tte(stamp.wall_ns, latest, anchor);
        }
        Event::SourceServed { .. }
        | Event::SourceUnavailable { .. }
        | Event::Maintenance { .. }
        | Event::ClockReading { .. }
        | Event::Fill { .. }
        | Event::OrderState { .. }
        | Event::VenueTermDeclared(_)
        | Event::AccountTerms { .. }
        | Event::AccountLifecycle { .. }
        | Event::AccountSourceServed { .. }
        | Event::AccountEvidence { .. }
        | Event::PositionEvidence { .. }
        | Event::PositionAttested { .. }
        | Event::BalanceAttested { .. }
        | Event::CashPosting { .. }
        | Event::WordStated { .. }
        | Event::OrderSubmitted { .. }
        | Event::OrderDispatched { .. }
        | Event::ForecastIssued { .. } => {
            mask.meta = true;
            update_ex_ante_tte(stamp.wall_ns, latest, anchor);
        }
    }

    (mask, impulses)
}

struct ReportedInput<'a> {
    value: &'a Q,
    unit: &'a exact::unit::UnitSpec,
    valid_at: Option<&'a UtcInstant>,
    revision_seq: u64,
    stamp: Stamp,
}

fn apply_reported(
    input: ReportedInput<'_>,
    latest: &mut Physical,
    impulses: &mut Physical,
    anchor: &mut Anchor64,
) {
    let ReportedInput {
        value,
        unit,
        valid_at,
        revision_seq,
        stamp,
    } = input;
    let scaled = unit.quantity(value);
    let val = q_to_f64(&scaled);
    latest[IDX_HAS_REPORTED] = 1.0;
    if let Some(v) = val {
        latest[IDX_REP_LEVEL] = safe_asinh(v);
        let ret = match anchor.reported {
            Some(prev) if prev > 0.0 && v > 0.0 => (v / prev).ln() * BPS_SCALE,
            Some(prev) => v - prev,
            None => 0.0,
        };
        let ret_f = safe_asinh(ret);
        let abs_f = safe_asinh(ret.abs());
        impulses[IDX_REP_RET] = ret_f;
        impulses[IDX_REP_ABS_RET] = abs_f;
        latest[IDX_REP_RET] = ret_f;
        latest[IDX_REP_ABS_RET] = abs_f;
        if ret.is_finite() && ret != 0.0 {
            anchor.tick_var_per_s += VOL_DECAY_PER_S * (ret * ret).min(MAX_ASINH_INPUT);
        }
        anchor.reported = Some(v);
    }
    latest[IDX_REP_REV] = safe_log1p(u64_to_f64(revision_seq));
    match valid_at.and_then(|t| int_to_u64(t.ticks_ns())) {
        Some(v_ns) => {
            latest[IDX_HAS_PUB_DELAY] = 1.0;
            let delay_s = if stamp.wall_ns >= v_ns {
                f64::from(float_of(stamp.wall_ns - v_ns)) * NS_PER_S
            } else {
                -f64::from(float_of(v_ns - stamp.wall_ns)) * NS_PER_S
            };
            latest[IDX_PUB_DELAY] = safe_asinh(delay_s);
        }
        None => {
            latest[IDX_HAS_PUB_DELAY] = 0.0;
            latest[IDX_PUB_DELAY] = 0.0;
        }
    }
    let dim_idx = match unit.numerator() {
        Dimension::Asset { .. } => 0,
        Dimension::Nanoseconds => 1,
        Dimension::Ratio => 2,
        Dimension::Probability => 3,
        Dimension::Count => 4,
    };
    for d in 0..5 {
        latest[IDX_DIM_BASE + d] = f32::from(d == dim_idx);
    }
}

pub(super) fn update_ex_ante_tte(wall_ns: u64, latest: &mut Physical, anchor: &Anchor64) {
    match anchor.ex_ante_expiry_ns {
        Some(exp_ns) => {
            latest[IDX_HAS_EX_ANTE_EXP] = 1.0;
            let tte_s = if exp_ns > wall_ns {
                f64::from(float_of(exp_ns - wall_ns)) * NS_PER_S
            } else {
                0.0
            };
            latest[IDX_EX_ANTE_TTE] = safe_asinh(tte_s);
        }
        None => {
            latest[IDX_HAS_EX_ANTE_EXP] = 0.0;
            latest[IDX_EX_ANTE_TTE] = 0.0;
        }
    }
}

/// Mutable filter state passed to [`step_dual_filters`].
pub(super) struct DualFilters<'a> {
    pub filtered: &'a mut [Physical],
    pub filtered_sq: &'a mut [Physical],
    pub filtered_grad: &'a mut [Physical],
    pub event_filtered: &'a mut Physical,
    pub event_filtered_sq: &'a mut Physical,
    pub event_filtered_grad: &'a mut Physical,
}

/// Parameters of one dual-clock filter step.
pub(super) struct DualFilterStep<'a> {
    pub latest: &'a Physical,
    pub impulses: &'a Physical,
    pub mask: GroupMask,
    pub dt_s: f64,
    pub rates: &'a [f32],
    pub event_rate: f32,
    pub first_sample: bool,
}

// Contiguous channel-range partition of `0..P` matching `is_impulse` and `GroupMask::contains`
// identically so `step_dual_filters` executes branchless slice updates strictly over active groups.
// classified(measured_machine): 5 contiguous impulse sub-slices covering all 15 impulse channels
const IMPULSE_RANGES: [(usize, usize); 5] = [
    (IDX_OFI_TOP, IDX_HAS_PRINT),
    (IDX_BUY_VOL, IDX_PRINT_VS_BID),
    (IDX_PRINT_RET, IDX_HAS_REPORTED),
    (IDX_REP_RET, IDX_REP_REV),
    (IDX_RFQ_PRESSURE, IDX_RFQ_LEGS),
];

const BOOK_LEVEL_RANGES: [(usize, usize); 1] = [(IDX_HAS_BOOK, IDX_OFI_TOP)];
// classified(measured_machine): 2 contiguous print level sub-slices around print impulse channels
const PRINT_LEVEL_RANGES: [(usize, usize); 2] = [
    (IDX_HAS_PRINT, IDX_BUY_VOL),
    (IDX_PRINT_VS_BID, IDX_PRINT_RET),
];
// classified(measured_machine): 2 contiguous reported level sub-slices around reported return impulses
const REPORTED_LEVEL_RANGES: [(usize, usize); 2] = [
    (IDX_HAS_REPORTED, IDX_REP_RET),
    (IDX_REP_REV, IDX_LIFE_BASE),
];
// classified(measured_machine): 2 contiguous lifecycle/RFQ level sub-slices around RFQ impulse channels
const META_LEVEL_RANGES: [(usize, usize); 2] = [
    (IDX_LIFE_BASE, IDX_RFQ_PRESSURE),
    (IDX_RFQ_LEGS, P),
];

#[derive(Clone, Copy)]
struct FilterCoeff {
    d_f: f32,
    om_d: f32,
    dt_d: f32,
}

#[inline]
fn update_level_ranges(
    ranges: &[(usize, usize)],
    latest: &Physical,
    s: &mut Physical,
    s2: &mut Physical,
    g: &mut Physical,
    c: FilterCoeff,
) {
    for &(lo, hi) in ranges {
        for i in lo..hi {
            let x = latest[i];
            let diff = x - s[i];
            s[i] += c.om_d * diff;
            s2[i] += c.om_d * (x * x - s2[i]);
            g[i] = c.d_f * g[i] + c.dt_d * diff;
        }
    }
}

#[inline]
fn update_active_levels(
    mask: GroupMask,
    latest: &Physical,
    s: &mut Physical,
    s2: &mut Physical,
    g: &mut Physical,
    c: FilterCoeff,
) {
    if mask.book {
        update_level_ranges(&BOOK_LEVEL_RANGES, latest, s, s2, g, c);
    }
    if mask.print {
        update_level_ranges(&PRINT_LEVEL_RANGES, latest, s, s2, g, c);
    }
    if mask.reported {
        update_level_ranges(&REPORTED_LEVEL_RANGES, latest, s, s2, g, c);
    }
    if mask.meta {
        update_level_ranges(&META_LEVEL_RANGES, latest, s, s2, g, c);
    }
}

/// Initialize the 1st- and 2nd-moment physical state vectors on a subject's first observed event
/// (used by lazy `Track` initialization in `history.rs` to avoid allocating 6-scale arrays for
/// 1-event dead historical markets).
pub(super) fn init_first_sample(latest: &Physical, impulses: &Physical) -> (Physical, Physical) {
    let mut init = *latest;
    for &(lo, hi) in &IMPULSE_RANGES {
        init[lo..hi].copy_from_slice(&impulses[lo..hi]);
    }
    let mut init_sq = [0.0f32; P];
    for i in 0..P {
        init_sq[i] = init[i] * init[i];
    }
    (init, init_sq)
}

/// Neighbor dynamics for a 1-event track whose continuous-time scales all equal `event_filtered`
/// (exact bit-identical match with `neighbor_dynamics` when `filtered[k] == event_filtered`).
pub(super) fn neighbor_dynamics_first(
    latest: &Physical,
    event_filtered: &Physical,
    event_filtered_sq: &Physical,
) -> NeighborDynamics {
    let mut innov_fast = [0.0f32; P];
    for i in 0..P {
        innov_fast[i] = latest[i] - event_filtered[i];
    }
    let sum = event_filtered_sq[IDX_DBID_TICKS].max(0.0)
        + event_filtered_sq[IDX_DASK_TICKS].max(0.0)
        + event_filtered_sq[IDX_PRINT_RET].max(0.0)
        + event_filtered_sq[IDX_REP_RET].max(0.0);
    let rms = if sum.is_finite() { sum.sqrt() } else { 0.0 };
    let tfi = event_filtered[IDX_BUY_VOL] - event_filtered[IDX_SELL_VOL];
    NeighborDynamics {
        innov_fast,
        innov_med: [0.0; P],
        innov_slow: [0.0; P],
        vol: [rms, rms, rms, rms],
        flow: [
            event_filtered[IDX_OFI_TOP] + event_filtered[IDX_OFI_TOP],
            event_filtered[IDX_OFI_TOP],
            tfi,
            tfi,
        ],
    }
}

/// Advance continuous-time multi-scale RTRL filters (1st + 2nd moments) AND event-index RTRL filter
/// (`dt_ev = 1.0` per event so equal-timestamp bursts never stall).
///
/// - Level channels update ONLY when their group is in `mask` (never zeroed by other event kinds).
/// - Impulse channels decay by `exp(-lambda * dt)` and add instantaneous `impulses[i]`.
pub(super) fn step_dual_filters(step: DualFilterStep<'_>, state: DualFilters<'_>) {
    let DualFilterStep {
        latest,
        impulses,
        mask,
        dt_s,
        rates,
        event_rate,
        first_sample,
    } = step;
    let DualFilters {
        filtered,
        filtered_sq,
        filtered_grad,
        event_filtered,
        event_filtered_sq,
        event_filtered_grad,
    } = state;
    if first_sample {
        let mut init = *latest;
        for &(lo, hi) in &IMPULSE_RANGES {
            init[lo..hi].copy_from_slice(&impulses[lo..hi]);
        }
        let mut init_sq = [0.0f32; P];
        for i in 0..P {
            init_sq[i] = init[i] * init[i];
        }
        for k in 0..rates.len() {
            filtered[k] = init;
            filtered_sq[k] = init_sq;
            filtered_grad[k] = [0.0; P];
        }
        *event_filtered = init;
        *event_filtered_sq = init_sq;
        *event_filtered_grad = [0.0; P];
        return;
    }

    // Continuous-time RTRL exponential filters (dt_s >= 0).
    if dt_s == 0.0 {
        // When dt_s == 0, d = 1.0, om_d = 0.0, dt_d = 0.0: level channels and gradients are
        // unchanged; only impulse channels receive instantaneous additions.
        for k in 0..rates.len() {
            let s = &mut filtered[k];
            let s2 = &mut filtered_sq[k];
            for &(lo, hi) in &IMPULSE_RANGES {
                for i in lo..hi {
                    let u = impulses[i];
                    if u != 0.0 {
                        s[i] += u;
                        s2[i] += u * u;
                    }
                }
            }
        }
    } else {
        for (k, &rate) in rates.iter().enumerate() {
            let lam = f64::from(rate);
            let d = (-lam * dt_s).exp();
            let d_f = d.elem::<f32>();
            let om_d = (1.0 - d).elem::<f32>();
            let dt_d = (dt_s * d).elem::<f32>();
            let s = &mut filtered[k];
            let s2 = &mut filtered_sq[k];
            let g = &mut filtered_grad[k];
            for &(lo, hi) in &IMPULSE_RANGES {
                for i in lo..hi {
                    let prev = s[i];
                    let u = impulses[i];
                    s[i] = d_f * prev + u;
                    s2[i] = d_f * s2[i] + u * u;
                    // d/dlambda (exp(-lambda * dt) * prev + u) = d * g_prev - dt * d * prev.
                    g[i] = d_f * g[i] - dt_d * prev;
                }
            }
            update_active_levels(mask, latest, s, s2, g, FilterCoeff { d_f, om_d, dt_d });
        }
    }

    // Event-index RTRL exponential filter (unit step dt_ev = 1.0 on EVERY event, including dt == 0).
    let lam_ev = f64::from(event_rate);
    let d_ev = (-lam_ev).exp();
    let d_ev_f = d_ev.elem::<f32>();
    let om_d_ev = (1.0 - d_ev).elem::<f32>();
    for &(lo, hi) in &IMPULSE_RANGES {
        for i in lo..hi {
            let prev = event_filtered[i];
            let u = impulses[i];
            event_filtered[i] = d_ev_f * prev + u;
            event_filtered_sq[i] = d_ev_f * event_filtered_sq[i] + u * u;
            event_filtered_grad[i] = d_ev_f * event_filtered_grad[i] - d_ev_f * prev;
        }
    }
    update_active_levels(
        mask,
        latest,
        event_filtered,
        event_filtered_sq,
        event_filtered_grad,
        FilterCoeff {
            d_f: d_ev_f,
            om_d: om_d_ev,
            dt_d: d_ev_f,
        },
    );
}

/// Per-scale variance `max(0, E[x^2] - E[x]^2)` derived from continuous-time 1st & 2nd moments.
pub(super) fn scale_std(mean: &Physical, mean_sq: &Physical) -> Physical {
    let mut out = [0.0f32; P];
    for i in 0..P {
        let var = (mean_sq[i] - mean[i] * mean[i]).max(0.0);
        out[i] = if var.is_finite() { var.sqrt() } else { 0.0 };
    }
    out
}

/// Compact neighbor dynamic summary: fast/medium/slow innovations, realized volatilities, and
/// filtered OFI/TFI flow channels (`Pillar 1`).
#[derive(Clone, Debug, PartialEq)]
pub(super) struct NeighborDynamics {
    pub innov_fast: Physical,
    pub innov_med: Physical,
    pub innov_slow: Physical,
    /// Realized volatility on price/reported move channels across [fast, med, slow, event] scales.
    pub vol: [f32; 4],
    /// Filtered [ofi_fast, ofi_med, tfi_fast, tfi_med].
    pub flow: [f32; 4],
}

impl Default for NeighborDynamics {
    fn default() -> Self {
        Self {
            innov_fast: [0.0; P],
            innov_med: [0.0; P],
            innov_slow: [0.0; P],
            vol: [0.0; 4],
            flow: [0.0; 4],
        }
    }
}

pub(super) fn neighbor_dynamics(
    latest: &Physical,
    filtered: &[Physical],
    filtered_sq: &[Physical],
    event_filtered: &Physical,
    event_filtered_sq: &Physical,
) -> NeighborDynamics {
    let scales = filtered.len();
    if scales == 0 {
        return NeighborDynamics::default();
    }
    let fast_i = 0;
    let med_i = scales / 2;
    let slow_i = scales - 1;
    let mut innov_fast = [0.0f32; P];
    let mut innov_med = [0.0f32; P];
    let mut innov_slow = [0.0f32; P];
    for i in 0..P {
        innov_fast[i] = latest[i] - filtered[fast_i][i];
        innov_med[i] = filtered[fast_i][i] - filtered[med_i][i];
        innov_slow[i] = filtered[med_i][i] - filtered[slow_i][i];
    }
    let move_rms = |s2: &Physical| -> f32 {
        let sum = s2[IDX_DBID_TICKS].max(0.0)
            + s2[IDX_DASK_TICKS].max(0.0)
            + s2[IDX_PRINT_RET].max(0.0)
            + s2[IDX_REP_RET].max(0.0);
        if sum.is_finite() {
            sum.sqrt()
        } else {
            0.0
        }
    };
    let vol = [
        move_rms(&filtered_sq[fast_i]),
        move_rms(&filtered_sq[med_i]),
        move_rms(&filtered_sq[slow_i]),
        move_rms(event_filtered_sq),
    ];
    let tfi = |f: &Physical| f[IDX_BUY_VOL] - f[IDX_SELL_VOL];
    let flow = [
        filtered[fast_i][IDX_OFI_TOP] + event_filtered[IDX_OFI_TOP],
        filtered[med_i][IDX_OFI_TOP],
        tfi(&filtered[fast_i]),
        tfi(&filtered[med_i]),
    ];
    NeighborDynamics {
        innov_fast,
        innov_med,
        innov_slow,
        vol,
        flow,
    }
}

/// Signed age log-seconds for elapsed-time cross-attention bias (`CONSTITUTION.md` §5.1).
pub(super) fn signed_age_log_s(observed_ns: u64, subject_ns: u64) -> ([f32; NUMBER], f32, f32) {
    let obs = Mag::from_u64(observed_ns);
    let sub = Mag::from_u64(subject_ns);
    let age = integer(&crate::number::since(&obs, &sub));
    let (delta_s, is_neg) = if observed_ns >= subject_ns {
        (f64::from(float_of(observed_ns - subject_ns)) * NS_PER_S, 0.0)
    } else {
        (
            -f64::from(float_of(subject_ns - observed_ns)) * NS_PER_S,
            1.0,
        )
    };
    (age, safe_asinh(delta_s), is_neg)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference_step_dual_filters(step: DualFilterStep<'_>, state: DualFilters<'_>) {
        let DualFilterStep {
            latest,
            impulses,
            mask,
            dt_s,
            rates,
            event_rate,
            first_sample,
        } = step;
        let DualFilters {
            filtered,
            filtered_sq,
            filtered_grad,
            event_filtered,
            event_filtered_sq,
            event_filtered_grad,
        } = state;
        if first_sample {
            for k in 0..rates.len() {
                for i in 0..P {
                    let v = if is_impulse(i) { impulses[i] } else { latest[i] };
                    filtered[k][i] = v;
                    filtered_sq[k][i] = v * v;
                    filtered_grad[k][i] = 0.0;
                }
            }
            for i in 0..P {
                let v = if is_impulse(i) { impulses[i] } else { latest[i] };
                event_filtered[i] = v;
                event_filtered_sq[i] = v * v;
                event_filtered_grad[i] = 0.0;
            }
            return;
        }
        for (k, &rate) in rates.iter().enumerate() {
            let lam = f64::from(rate);
            let d = (-lam * dt_s).exp();
            let d_f = d.elem::<f32>();
            let om_d = (1.0 - d).elem::<f32>();
            let dt_d = (dt_s * d).elem::<f32>();
            let s = &mut filtered[k];
            let s2 = &mut filtered_sq[k];
            let g = &mut filtered_grad[k];
            for i in 0..P {
                if is_impulse(i) {
                    let prev = s[i];
                    let u = impulses[i];
                    s[i] = d_f * prev + u;
                    s2[i] = d_f * s2[i] + u * u;
                    g[i] = d_f * g[i] - dt_d * prev;
                } else if mask.contains(i) {
                    let x = latest[i];
                    let diff = x - s[i];
                    s[i] += om_d * diff;
                    s2[i] += om_d * (x * x - s2[i]);
                    g[i] = d_f * g[i] + dt_d * diff;
                }
            }
        }
        let lam_ev = f64::from(event_rate);
        let d_ev = (-lam_ev).exp();
        let d_ev_f = d_ev.elem::<f32>();
        let om_d_ev = (1.0 - d_ev).elem::<f32>();
        for i in 0..P {
            if is_impulse(i) {
                let prev = event_filtered[i];
                let u = impulses[i];
                event_filtered[i] = d_ev_f * prev + u;
                event_filtered_sq[i] = d_ev_f * event_filtered_sq[i] + u * u;
                event_filtered_grad[i] = d_ev_f * event_filtered_grad[i] - d_ev_f * prev;
            } else if mask.contains(i) {
                let x = latest[i];
                let diff = x - event_filtered[i];
                event_filtered[i] += om_d_ev * diff;
                event_filtered_sq[i] += om_d_ev * (x * x - event_filtered_sq[i]);
                event_filtered_grad[i] = d_ev_f * event_filtered_grad[i] + d_ev_f * diff;
            }
        }
    }

    #[test]
    fn step_dual_filters_is_bit_identical_to_reference_across_all_masks_and_clocks() {
        // Verify static slice partition covers 0..P exactly once and matches is_impulse/GroupMask.
        let mut seen = [0u8; P];
        for &(lo, hi) in &IMPULSE_RANGES {
            for (i, slot) in seen.iter_mut().enumerate().take(hi).skip(lo) {
                assert!(is_impulse(i), "channel {i} in IMPULSE_RANGES is not impulse");
                *slot += 1;
            }
        }
        let groups: [(&[(usize, usize)], GroupMask); 4] = [
            (&BOOK_LEVEL_RANGES, GroupMask { book: true, ..GroupMask::default() }),
            (&PRINT_LEVEL_RANGES, GroupMask { print: true, ..GroupMask::default() }),
            (&REPORTED_LEVEL_RANGES, GroupMask { reported: true, ..GroupMask::default() }),
            (&META_LEVEL_RANGES, GroupMask { meta: true, ..GroupMask::default() }),
        ];
        for (ranges, mask) in groups {
            for &(lo, hi) in ranges {
                for (i, slot) in seen.iter_mut().enumerate().take(hi).skip(lo) {
                    assert!(!is_impulse(i), "channel {i} in level range is impulse");
                    assert!(mask.contains(i), "channel {i} not in its group mask");
                    *slot += 1;
                }
            }
        }
        assert!(seen.iter().all(|&c| c == 1), "slice partition missed or duplicated a channel");

        let rates = [25.0f32, 2.5, 0.25, 0.025, 0.0025, 0.00025];
        let event_rate = 0.5f32;
        let mut opt_f = vec![[0.0f32; P]; rates.len()];
        let mut opt_f2 = vec![[0.0f32; P]; rates.len()];
        let mut opt_g = vec![[0.0f32; P]; rates.len()];
        let mut opt_ef = [0.0f32; P];
        let mut opt_ef2 = [0.0f32; P];
        let mut opt_eg = [0.0f32; P];

        let mut ref_f = vec![[0.0f32; P]; rates.len()];
        let mut ref_f2 = vec![[0.0f32; P]; rates.len()];
        let mut ref_g = vec![[0.0f32; P]; rates.len()];
        let mut ref_ef = [0.0f32; P];
        let mut ref_ef2 = [0.0f32; P];
        let mut ref_eg = [0.0f32; P];

        let dts = [0.0f64, 0.0, 0.001, 0.25, 12.5, 0.0, 3.2];
        for step_idx in 0..32usize {
            let mask = GroupMask {
                book: (step_idx & 1) != 0,
                print: (step_idx & 2) != 0,
                reported: (step_idx & 4) != 0,
                meta: (step_idx & 8) != 0,
            };
            let mut latest = [0.0f32; P];
            let mut impulses = [0.0f32; P];
            for i in 0..P {
                let s = f64::from(u32::try_from(step_idx + 1).expect("small"))
                    * 0.13
                    + f64::from(u32::try_from(i + 1).expect("small")) * 0.07;
                latest[i] = (s.sin() * 2.5).elem::<f32>();
                impulses[i] = if (step_idx + i).is_multiple_of(3) {
                    (s.cos() * 1.7).elem::<f32>()
                } else {
                    0.0
                };
            }
            let dt_s = dts[step_idx % dts.len()];
            let first_sample = step_idx == 0;
            step_dual_filters(
                DualFilterStep {
                    latest: &latest,
                    impulses: &impulses,
                    mask,
                    dt_s,
                    rates: &rates,
                    event_rate,
                    first_sample,
                },
                DualFilters {
                    filtered: &mut opt_f,
                    filtered_sq: &mut opt_f2,
                    filtered_grad: &mut opt_g,
                    event_filtered: &mut opt_ef,
                    event_filtered_sq: &mut opt_ef2,
                    event_filtered_grad: &mut opt_eg,
                },
            );
            reference_step_dual_filters(
                DualFilterStep {
                    latest: &latest,
                    impulses: &impulses,
                    mask,
                    dt_s,
                    rates: &rates,
                    event_rate,
                    first_sample,
                },
                DualFilters {
                    filtered: &mut ref_f,
                    filtered_sq: &mut ref_f2,
                    filtered_grad: &mut ref_g,
                    event_filtered: &mut ref_ef,
                    event_filtered_sq: &mut ref_ef2,
                    event_filtered_grad: &mut ref_eg,
                },
            );
            for k in 0..rates.len() {
                for i in 0..P {
                    assert_eq!((opt_f[k][i] + 0.0).to_bits(), (ref_f[k][i] + 0.0).to_bits(), "f[{k}][{i}] at step {step_idx}");
                    assert_eq!((opt_f2[k][i] + 0.0).to_bits(), (ref_f2[k][i] + 0.0).to_bits(), "f2[{k}][{i}] at step {step_idx}");
                    assert_eq!((opt_g[k][i] + 0.0).to_bits(), (ref_g[k][i] + 0.0).to_bits(), "g[{k}][{i}] at step {step_idx}");
                }
            }
            for i in 0..P {
                assert_eq!((opt_ef[i] + 0.0).to_bits(), (ref_ef[i] + 0.0).to_bits(), "ef[{i}] at step {step_idx}");
                assert_eq!((opt_ef2[i] + 0.0).to_bits(), (ref_ef2[i] + 0.0).to_bits(), "ef2[{i}] at step {step_idx}");
                assert_eq!((opt_eg[i] + 0.0).to_bits(), (ref_eg[i] + 0.0).to_bits(), "eg[{i}] at step {step_idx}");
            }
        }
    }

    #[test]
    fn tick_cache_resolves_ladder_bands_and_invalidates_on_listing_update() {
        let view = view::View::default();
        let listing = Agreement::of(Scoped::of(b"test", b"BTC-USD"));
        let stamp = Stamp {
            monotonic_ns: 1,
            wall_ns: 1_700_000_000_000_000_000,
        };
        let q_cents = |c: u64| Q::from_u64_ratio(Sign::Pos, c, PosMag::from_u64(100).expect("100"));
        let raw_bids = vec![
            exact::schema::BookLevel { price: q_cents(50), qty: Q::from_u64(10) },
            exact::schema::BookLevel { price: q_cents(49), qty: Q::from_u64(20) },
        ];
        let bids = Ladder::from_wire(&raw_bids, true);
        let mut anchor = Anchor64::default();
        let step1 = resolve_tick_cached(
            &view,
            &TickQuery {
                origin: "test",
                listing: &listing,
                price_f64: Some(0.50),
                bids: Some(&bids),
                asks: None,
                stamp,
            },
            &mut anchor,
        );
        assert_eq!(anchor.tick_cache, TickCache::NoTerms);
        assert!(step1.is_some_and(|s| (s - 0.01).abs() < 1e-12));

        // Banded schedule lookup works in O(bands) with zero view scans.
        anchor.tick_cache = TickCache::FromTerms;
        anchor.tick_step = Some(0.01);
        anchor.tick_bands = vec![(0.0, 0.10, 0.001), (0.10, 0.90, 0.01), (0.90, 1.00, 0.001)];
        assert_eq!(
            resolve_tick_cached(
                &view,
                &TickQuery {
                    origin: "test",
                    listing: &listing,
                    price_f64: Some(0.05),
                    bids: None,
                    asks: None,
                    stamp,
                },
                &mut anchor,
            ),
            Some(0.001)
        );
        assert_eq!(
            resolve_tick_cached(
                &view,
                &TickQuery {
                    origin: "test",
                    listing: &listing,
                    price_f64: Some(0.50),
                    bids: None,
                    asks: None,
                    stamp,
                },
                &mut anchor,
            ),
            Some(0.01)
        );

        // ListingDeclared invalidates cache back to Unresolved.
        let folded = view::Folded::default();
        let mut latest = [0.0f32; P];
        let ev = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: exact::name::Source::of(Scoped::of(b"test", b"catalog")),
            params: Vec::new(),
            legs: Vec::new(),
        };
        let _ = apply_event(&ev, &Subject::Agreement(listing), stamp, &folded, &mut latest, &mut anchor);
        assert_eq!(anchor.tick_cache, TickCache::Unresolved);
    }
}
