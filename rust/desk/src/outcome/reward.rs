//! What a venue pays a resting order for resting: the reward side of a maker's quote.
//!
//! A venue's incentive program is an agreement of its own that names the market it rewards and
//! states its terms: a reward in an asset over a period, a target size, a discount factor, and
//! the rule a resting order is scored by. The rule, as both venues that run one state it: once
//! per snapshot interval each side of the book is walked from its best price outward; an order
//! scores while the size walked before it is short of the target; the anchor price is the first
//! level at which the walk reaches a declared share of the target (none of it: the best price);
//! an order at or better than the anchor scores its size, one behind it its size times the
//! discount factor to the number of ticks behind; a side's scores are normalised to one, a
//! snapshot counts where the side reaches the target (and, where the program says so, the other
//! side does too, within its Max Spread), and an uncounted snapshot's share is forfeited. So a
//! counted side-snapshot is worth the reward over twice the snapshots in the period, and an
//! order's part of it is its share of the side's scores. All of that is a function of the book.
//!
//! What the rule does not give is the book's future. A quote of size `q` at the touch has, at
//! the cut, the share `q / (D + q)`, `D` the scores of the others the walk qualifies. Over the
//! time it rests the others move: `D` grows, the best price moves away, a side falls short of
//! its target. For every `q` the share later, over the share at the cut, is at least
//! `min(1, m · D0 / D)` where the snapshot counts (`m` the quote's own multiplier then) and
//! nothing where it does not. That retention is counted here on the tape: for every program
//! market and side, a quote joining the touch is followed for each of a ladder of doubling
//! horizons (one window at a time per horizon, so windows never overlap), integrating its
//! retention to the horizon and noting whether anything could have filled it: a print at or
//! through its price, or the opposite quote reaching it. A window that a fill may have ended
//! retains nothing. From those counts, valid at every count (`markout::bound`), come the two
//! laws a resting quote needs, together, of one horizon: the most the chance it fills while it
//! rests can be, and the least the chance it is unfilled with its reward accrued can be. The
//! accrued reward is a share in `[0, 1]` of the reward at full retention; stating it as an event
//! of that chance is conservative, since the logarithm is concave.
//!
//! The reward is concave in the quote's size, so a part of the quote earns at least its part of
//! the whole quote's reward: the law is stated of the whole quote and holds for any less.
//!
//! Two things are not the book's and not counted. A period that states no end has no count of
//! snapshots, so its reward is worth nothing here. And a program pays nothing below its minimum
//! payout for the period: a window's accrual is counted only where resting on at the window's
//! bounded rate reaches that minimum by the period's end. Whether the desk rests on is its own
//! later decisions', so that condition is the desk's plan and not a law.
use super::{
    bootstrap::{adverse_contact, retention_prior, Trials},
    credal::{Accrual, CredalSet, Law, OrderRef},
    observation::{down, q_f64, up},
    sleeve::u64_to_f64,
    menu::Scoped,
};
use chrono::{DateTime, LocalResult, TimeZone};
use exact::{
    amount::Rounding,
    instant::UtcInstant,
    num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q},
    schema::{BookLevel, Param, ParamValue, Side},
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use view::{
    scoped_key, Event, Folded, Key, Op, PeriodEnd, PeriodStart, RestingRewardSpec, VenueTermRule,
    View,
};

// classified(wire_fact): nanoseconds in a second of the tape's clocks
const NS_PER_SECOND: u64 = 1_000_000_000;
// classified(wire_fact): bit width of one u64 limb in exact::num::Mag
const LIMB_BITS: u32 = 64;
// classified(wire_fact): last hour, minute, and second of a 24-hour clock day
const LAST_HOUR: u32 = 23;
// classified(wire_fact): last minute or second of an hour/minute
const LAST_MIN_SEC: u32 = 59;
// classified(wire_fact): retention is kept on a grid of 2^-16, rounded down
const GRID: u64 = 65_536;
// classified(wire_fact): IEEE-754 binary64 significand precision in bits
const F64_MANTISSA_BITS: u32 = 53;
// classified(wire_fact): IEEE-754 binary64 explicit fraction bits
const F64_FRAC_BITS: u32 = 52;
// classified(wire_fact): IEEE-754 binary64 exponent bit mask (11 bits)
const F64_EXP_MASK: u64 = 0x7ff;
// classified(wire_fact): IEEE-754 binary64 exponent bias
const F64_EXP_BIAS: i64 = 1023;
// classified(wire_fact): IEEE-754 binary64 minimum normal exponent
const F64_MIN_EXP: i64 = -1022;
// classified(wire_fact): conservative binary64 normal shift floor preventing subnormal underflow
const F64_MIN_NORMAL_SHIFT: i64 = -1000;
// classified(wire_fact): number of spread_tier buckets (None, Some(0), Some(1), Some(2))
const SPREAD_BUCKETS: usize = 4;

/// When a reward period runs: either a single `[start, end)` window (clamped by `until` when the
/// underlying market declares an earlier close) or a recurring per-local-day pool in an IANA time
/// zone (midnight to midnight local time each day from `since` onward).
#[derive(Clone, PartialEq, Eq)]
pub enum Period {
    Fixed {
        start: UtcInstant,
        end: UtcInstant,
        until: Option<UtcInstant>,
    },
    RecurringLocalDay {
        since: UtcInstant,
        tz: chrono_tz::Tz,
        until: Option<UtcInstant>,
    },
}

/// One incentive program as its agreement states it.
#[derive(Clone, PartialEq, Eq)]
pub struct Program {
    pub market: Key,
    /// The reward of one period (or one local day for a recurring daily pool), in `asset`.
    pub reward: Q,
    pub asset: Key,
    pub period: Period,
    pub target: Q,
    pub discount: Q,
    pub max_spread: Option<Q>,
    pub snapshot_seconds: PosQ,
    /// The share of the target the walk reaches at the anchor price.
    pub anchor_share: Q,
    /// Whether a snapshot counts only where both sides reach the target.
    pub both_sides: bool,
    /// The part of a counted snapshot's reward one side shares out.
    pub side_share: Q,
    /// Whether every order at the price level where the walk reaches the target scores. Where
    /// it does not, an order of the desk's is taken as the last at its level.
    pub whole_level: bool,
    pub minimum_payout: Q,
    /// Business days after the period's end by which the reward is credited, where stated.
    pub payout_business_days: Option<u32>,
}

fn positive(q: &Q) -> Option<PosQ> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Some(size.clone()),
        Q::Zero | Q::Of { .. } => None,
    }
}

fn word(n: &Int) -> Option<u64> {
    match n {
        Int::Zero => Some(0),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } if mag.as_mag().limb_len() <= 1 => Some(mag.as_mag().limb_at(0)),
        Int::Of { .. } => None,
    }
}

fn instant_to_ns(at: &UtcInstant) -> Result<i128, String> {
    match at.ticks_ns() {
        Int::Zero => Ok(0),
        Int::Of { sign, mag } => {
            let m = mag.as_mag();
            // classified(wire_fact): a 128-bit nanosecond timestamp occupies at most two 64-bit limbs
            if m.limb_len() > 2 {
                return Err("program: instant out of range".into());
            }
            let lo = u128::from(m.limb_at(0));
            let hi = if m.limb_len() > 1 {
                u128::from(m.limb_at(1))
            } else {
                0
            };
            let raw = lo | (hi << LIMB_BITS);
            let signed = i128::try_from(raw).map_err(|_| "program: instant out of range")?;
            Ok(match sign {
                Sign::Pos => signed,
                Sign::Neg => -signed,
            })
        }
    }
}

fn ns_to_instant(reference: &UtcInstant, ns: i128) -> UtcInstant {
    let ticks = if ns == 0 {
        Int::Zero
    } else {
        let sign = if ns < 0 { Sign::Neg } else { Sign::Pos };
        Int::of(sign, Mag::from_u128(ns.unsigned_abs()))
    };
    UtcInstant::on(
        reference.clock().clone(),
        ticks,
        reference.precision().clone(),
    )
}

/// Resolve midnight `00:00:00` of `date` in `tz` to a UTC Unix timestamp in seconds (exact across
/// DST transitions; on an ambiguous fall-back midnight, `take_latest` picks the later instant; on
/// a spring-forward gap across 00:00:00, resolves to 1 s after `prev_date 23:59:59`).
fn midnight_secs(tz: chrono_tz::Tz, date: chrono::NaiveDate, take_latest: bool) -> Option<i64> {
    let midnight = date.and_hms_opt(0, 0, 0)?;
    match tz.from_local_datetime(&midnight) {
        LocalResult::Single(dt) => Some(dt.timestamp()),
        LocalResult::Ambiguous(earliest, latest) => {
            Some(if take_latest { latest } else { earliest }.timestamp())
        }
        LocalResult::None => {
            let prev = date.pred_opt()?;
            let before = prev.and_hms_opt(LAST_HOUR, LAST_MIN_SEC, LAST_MIN_SEC)?;
            let before_dt = tz.from_local_datetime(&before).latest()?;
            before_dt.timestamp().checked_add(1)
        }
    }
}

/// The `[day_start_ns, day_end_ns)` UTC nanosecond interval of the local calendar day in `tz`
/// containing `at_ns` (exact across DST: 23h, 24h, or 25h).
fn local_day_bounds_ns(at_ns: &Q, tz: chrono_tz::Tz) -> Option<(Q, Q)> {
    let floored = at_ns.floored().floor;
    let ns: i128 = match floored {
        Int::Zero => 0,
        Int::Of { sign, mag } => {
            let m = mag.as_mag();
            // classified(wire_fact): a 128-bit nanosecond timestamp occupies at most two 64-bit limbs
            if m.limb_len() > 2 {
                return None;
            }
            let lo = u128::from(m.limb_at(0));
            let hi = if m.limb_len() > 1 {
                u128::from(m.limb_at(1))
            } else {
                0
            };
            let raw = match i128::try_from(lo | (hi << LIMB_BITS)) {
                Ok(v) => v,
                Err(_) => return None,
            };
            match sign {
                Sign::Pos => raw,
                Sign::Neg => -raw,
            }
        }
    };
    let ns_per_sec = i128::from(NS_PER_SECOND);
    let secs = match i64::try_from(ns.div_euclid(ns_per_sec)) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let sub = match u32::try_from(ns.rem_euclid(ns_per_sec)) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let utc = DateTime::from_timestamp(secs, sub)?;
    let date = utc.with_timezone(&tz).date_naive();
    let next_date = date.succ_opt()?;
    let start_s = midnight_secs(tz, date, false)?;
    let end_s = midnight_secs(tz, next_date, true)?;
    let to_q = |s: i64| -> Option<Q> {
        let val = i128::from(s).checked_mul(ns_per_sec)?;
        if val == 0 {
            return Some(Q::zero());
        }
        let sign = if val < 0 { Sign::Neg } else { Sign::Pos };
        Some(Int::of(sign, Mag::from_u128(val.unsigned_abs())).to_q())
    };
    Some((to_q(start_s)?, to_q(end_s)?))
}

/// Why a scored program could not be read from its agreement params.
enum ReadError {
    /// Waiting on the named market's declaration to supply its settlement close.
    WaitingMarket(Key, String),
    /// Missing or invalid term on the program itself.
    Failed(String),
}

impl Program {
    /// The program an agreement's `params` state under the venue's declared rule `spec`.
    /// `Ok(None)` where the rule does not score it (another kind of program); an error naming
    /// what a scored program lacks.
    ///
    /// When the period carries no explicit `end`, the end is resolved from `spec.period_kind` and
    /// `spec.period_ends`: `LocalMidnight` resolves exact next midnight in the declared IANA zone
    /// (handling DST 23h/24h/25h days), `BeforeEventStart` subtracts the declared offset from
    /// `spec.event_start`, and `Settlement` takes the market's declared close.
    pub fn read(
        view: &View,
        spec: &RestingRewardSpec,
        params: &[Param],
    ) -> Result<Option<Program>, String> {
        match Self::read_inner(view, spec, params) {
            Ok(opt) => Ok(opt),
            Err(ReadError::WaitingMarket(_, reason) | ReadError::Failed(reason)) => Err(reason),
        }
    }

    fn read_inner(
        view: &View,
        spec: &RestingRewardSpec,
        params: &[Param],
    ) -> Result<Option<Program>, ReadError> {
        let fail = |msg: &str| ReadError::Failed(msg.to_owned());
        let find = |name: &str| {
            params
                .iter()
                .find(|p| p.quantity.id().code() == name.as_bytes())
                .map(|p| &p.value)
        };
        let scalar = |name: &str| match find(name) {
            Some(ParamValue::Scalar { value }) => Some(value.clone()),
            Some(_) | None => None,
        };
        let instant = |name: &str| match find(name) {
            Some(ParamValue::Instant { value }) => Some(value.clone()),
            Some(_) | None => None,
        };
        let scored = match find(&spec.applies.0) {
            Some(ParamValue::Quantity { quantity }) => {
                quantity.id().code() == spec.applies.1.as_bytes()
            }
            Some(_) | None => false,
        };
        if !scored {
            return Ok(None);
        }
        let market = match find(&spec.market) {
            Some(ParamValue::Agreement { agreement }) => agreement.clone(),
            Some(_) | None => return Err(fail("program: names no market")),
        };
        let market_key = scoped_key(market.id());
        let target =
            scalar(&spec.target_size).ok_or_else(|| fail("program: states no target size"))?;
        let reward = scalar(&spec.reward.0)
            .ok_or_else(|| fail("program: states no reward"))?
            .over(Sign::Pos, &spec.reward.1);
        let discount = scalar(&spec.discount_factor.0)
            .ok_or_else(|| fail("program: states no discount factor"))?
            .over(Sign::Pos, &spec.discount_factor.1);
        let api_start = instant(&spec.start).ok_or_else(|| fail("program: states no start"))?;
        let kind_code = spec
            .period_kind
            .as_deref()
            .and_then(|kind_param| match find(kind_param) {
                Some(ParamValue::Quantity { quantity }) => Some(quantity.id().code()),
                Some(_) | None => None,
            });
        let event_offset = |seconds: u64| -> Result<UtcInstant, ReadError> {
            let event_param = spec
                .event_start
                .as_deref()
                .ok_or_else(|| fail("program: period bound needs event_start parameter"))?;
            let event_start = instant(event_param)
                .ok_or_else(|| fail("program: period states no event start"))?;
            let event_ns = instant_to_ns(&event_start).map_err(ReadError::Failed)?;
            let delta_ns = i128::from(seconds)
                .checked_mul(i128::from(NS_PER_SECOND))
                .ok_or_else(|| fail("program: event offset overflow"))?;
            let target_ns = event_ns
                .checked_sub(delta_ns)
                .ok_or_else(|| fail("program: event offset underflow"))?;
            Ok(ns_to_instant(&event_start, target_ns))
        };
        let start_rule = kind_code.and_then(|code| {
            spec.period_starts
                .iter()
                .find(|(name, _)| name.as_bytes() == code)
                .map(|(_, rule)| rule)
        });
        let start = match start_rule {
            Some(PeriodStart::BeforeEventStart { seconds }) => event_offset(*seconds)?,
            Some(PeriodStart::LocalMidnight { .. }) | None => api_start.clone(),
        };
        let period = match instant(&spec.end) {
            Some(end) => Period::Fixed {
                start,
                end,
                until: super::menu::declared_release(view, &market),
            },
            None => {
                let code =
                    kind_code.ok_or_else(|| fail("program: states no end and no period kind"))?;
                let (_, rule) = spec
                    .period_ends
                    .iter()
                    .find(|(name, _)| name.as_bytes() == code)
                    .ok_or_else(|| {
                        fail("program: states no end and its period kind has no stated end")
                    })?;
                match rule {
                    PeriodEnd::LocalMidnight { zone } => {
                        let tz: chrono_tz::Tz = zone
                            .parse()
                            .map_err(|_| fail("program: unknown period time zone"))?;
                        Period::RecurringLocalDay {
                            since: api_start,
                            tz,
                            until: super::menu::declared_release(view, &market),
                        }
                    }
                    PeriodEnd::BeforeEventStart { seconds } => {
                        let end = event_offset(*seconds)?;
                        Period::Fixed {
                            start,
                            end,
                            until: super::menu::declared_release(view, &market),
                        }
                    }
                    PeriodEnd::Settlement => match super::menu::declared_release(view, &market) {
                        Some(close) => Period::Fixed {
                            start,
                            end: close.clone(),
                            until: Some(close),
                        },
                        None => {
                            return Err(ReadError::WaitingMarket(
                                market_key,
                                "program: ends at settlement and its market declares no close"
                                    .into(),
                            ));
                        }
                    },
                }
            }
        };
        let max_spread = match &spec.max_spread {
            Some(name) => scalar(name),
            None => None,
        };
        let payout_business_days = match spec.credited_within_business_days {
            Some(days) => Some(
                u32::try_from(days).map_err(|_| fail("program: its payout days are no count"))?,
            ),
            None => None,
        };
        let side_share = spec
            .side_share
            .as_ref()
            .ok_or_else(|| fail("program: states no side share"))?
            .to_q();
        let valid_window = match &period {
            Period::Fixed { start, end, until } => {
                let s = start.ticks_ns().to_q();
                let e = end.ticks_ns().to_q();
                e.compare(&s) == Cmp::Greater
                    && until
                        .as_ref()
                        .is_none_or(|close| close.ticks_ns().to_q().compare(&s) == Cmp::Greater)
            }
            Period::RecurringLocalDay { since, until, .. } => until.as_ref().is_none_or(|end| {
                end.ticks_ns().to_q().compare(&since.ticks_ns().to_q()) == Cmp::Greater
            }),
        };
        if !target.is_positive()
            || reward.is_negative()
            || discount.is_negative()
            || discount.compare(&Q::one()) == Cmp::Greater
            || !valid_window
        {
            return Err(fail("program: its stated terms are no program"));
        }
        Ok(Some(Program {
            market: market_key,
            reward,
            // classified(wire_fact): an asset is named in the `asset` registry
            asset: scoped_key(
                exact::name::Asset::of(exact::name::Scoped::of(b"asset", spec.asset.as_bytes()))
                    .id(),
            ),
            period,
            target,
            discount,
            max_spread,
            snapshot_seconds: spec.snapshot_seconds.clone(),
            anchor_share: match &spec.anchor_share_of_target {
                Some(share) => share.to_q(),
                None => Q::zero(),
            },
            both_sides: spec.both_sides,
            side_share,
            // No venue states that every order at the level reaching the target scores.
            whole_level: false,
            minimum_payout: spec.minimum_payout.to_q(),
            payout_business_days,
        }))
    }
}

struct DayCache(Vec<(chrono_tz::Tz, Option<(Q, Q)>)>);

impl DayCache {
    fn insert_tz(&mut self, tz: chrono_tz::Tz, now: &Q) {
        if !self.0.iter().any(|(existing, _)| *existing == tz) {
            self.0.push((tz, local_day_bounds_ns(now, tz)));
        }
    }

    fn for_programs(programs: &BTreeMap<Key, Program>, now: &Q) -> Self {
        let mut cache = Self(Vec::new());
        for program in programs.values() {
            if let Period::RecurringLocalDay { tz, .. } = program.period {
                cache.insert_tz(tz, now);
            }
        }
        cache
    }

    fn for_markets(
        programs: &BTreeMap<Key, Program>,
        of_market: &BTreeMap<Key, Vec<Key>>,
        markets: &BTreeSet<Key>,
        now: &Q,
    ) -> Self {
        let mut cache = Self(Vec::new());
        for market in markets {
            if let Some(ids) = of_market.get(market) {
                for id in ids {
                    if let Some(Program {
                        period: Period::RecurringLocalDay { tz, .. },
                        ..
                    }) = programs.get(id)
                    {
                        cache.insert_tz(*tz, now);
                    }
                }
            }
        }
        cache
    }

    fn bounds(&self, tz: chrono_tz::Tz, now: &Q) -> Option<(Q, Q)> {
        match self.0.iter().find(|(existing, _)| *existing == tz) {
            Some((_, cached)) => cached.clone(),
            None => local_day_bounds_ns(now, tz),
        }
    }
}

impl Program {
    fn window_at_cached(&self, now: &Q, days: &DayCache) -> Option<(Q, Q, Q)> {
        match &self.period {
            Period::Fixed { start, end, until } => {
                let s = start.ticks_ns().to_q();
                let e = end.ticks_ns().to_q();
                let effective_end = match until {
                    Some(close) => e.min(&close.ticks_ns().to_q()),
                    None => e.clone(),
                };
                if s.compare(now) != Cmp::Greater && effective_end.compare(now) == Cmp::Greater {
                    Some((s, e, effective_end))
                } else {
                    None
                }
            }
            Period::RecurringLocalDay { since, tz, until } => {
                if since.ticks_ns().to_q().compare(now) == Cmp::Greater {
                    return None;
                }
                if let Some(close) = until {
                    if close.ticks_ns().to_q().compare(now) != Cmp::Greater {
                        return None;
                    }
                }
                let (day_start, day_end) = days.bounds(*tz, now)?;
                if day_end.compare(&day_start) != Cmp::Greater
                    || day_end.compare(now) != Cmp::Greater
                {
                    return None;
                }
                let effective_end = match until {
                    Some(close) => day_end.min(&close.ticks_ns().to_q()),
                    None => day_end.clone(),
                };
                if effective_end.compare(now) != Cmp::Greater {
                    return None;
                }
                Some((day_start, day_end, effective_end))
            }
        }
    }

    fn next_activation_after(&self, now: &Q) -> Option<Q> {
        match &self.period {
            Period::Fixed { start, end, until } => {
                let s = start.ticks_ns().to_q();
                let effective_end = match until {
                    Some(close) => end.ticks_ns().to_q().min(&close.ticks_ns().to_q()),
                    None => end.ticks_ns().to_q(),
                };
                (s.compare(now) == Cmp::Greater && effective_end.compare(&s) == Cmp::Greater)
                    .then_some(s)
            }
            Period::RecurringLocalDay { since, until, .. } => {
                let s = since.ticks_ns().to_q();
                let still_open = until
                    .as_ref()
                    .is_none_or(|close| close.ticks_ns().to_q().compare(&s) == Cmp::Greater);
                (s.compare(now) == Cmp::Greater && still_open).then_some(s)
            }
        }
    }

    fn side_snapshot_for_window(&self, start: &Q, period_end: &Q, per_second: &PosQ) -> Q {
        let secs = period_end.sub(start).over(Sign::Pos, per_second);
        let Some(period) = positive(&secs) else {
            return Q::zero();
        };
        self.reward
            .mul(&self.snapshot_seconds.to_q())
            .over(Sign::Pos, &period)
            .mul(&self.side_share)
    }

    /// The active window `(period_start_ns, period_end_ns, effective_end_ns)` at `now`, where
    /// `period_end_ns - period_start_ns` is the full denominator of the period's snapshots and
    /// `effective_end_ns` is when accrual ends (clamped by market close for recurring pools).
    /// `None` where the program is not active at `now`.
    pub fn window_at(&self, now: &Q) -> Option<(Q, Q, Q)> {
        self.window_at_cached(now, &DayCache(Vec::new()))
    }

    /// The period's length in seconds at `now`.
    pub fn period_seconds_at(&self, now: &Q) -> Option<Q> {
        let (start, end, _) = self.window_at(now)?;
        Some(end.sub(&start).over(
            Sign::Pos,
            &PosQ::whole(PosMag::from_u64(NS_PER_SECOND).expect("positive")),
        ))
    }

    /// What one counted snapshot of one side is worth at `now`, in the reward's asset: the side's
    /// share of the reward over the snapshots in the active period.
    pub fn side_snapshot_at(&self, now: &Q) -> Q {
        let Some(secs) = self.period_seconds_at(now) else {
            return Q::zero();
        };
        let Some(period) = positive(&secs) else {
            return Q::zero();
        };
        self.reward
            .mul(&self.snapshot_seconds.to_q())
            .over(Sign::Pos, &period)
            .mul(&self.side_share)
    }

    #[cfg(test)]
    fn active(&self, now: &Q) -> bool {
        self.window_at(now).is_some()
    }
}

/// One side of a book as a program walks it.
#[derive(Clone, PartialEq, Eq)]
pub struct Walk {
    /// Whether the side's resting size reaches the target.
    pub reaches: bool,
    /// The price at which the walk reaches the target: the side's size-adjusted price.
    pub adjusted: Option<Q>,
    /// The anchor price the discount is counted from.
    pub anchor: Option<Q>,
    // Prices at or better than the anchor all score their full size.
    at_anchor: Q,
    behind: Vec<BookLevel>,
    /// The best price.
    pub best: Option<Q>,
}

/// How many ticks `price` stands behind `anchor` on a side (`bids`: below it), rounded down or
/// up; nothing where it stands at or better.
fn ticks_behind(bids: bool, anchor: &Q, price: &Q, tick: &PosQ, up: bool) -> Option<u64> {
    let behind = if bids {
        anchor.sub(price)
    } else {
        price.sub(anchor)
    };
    if !behind.is_positive() {
        return Some(0);
    }
    let floored = behind.over(Sign::Pos, tick).floored();
    let whole = word(&floored.floor)?;
    if up && floored.part != exact::num::Part::Whole {
        whole.checked_add(1)
    } else {
        Some(whole)
    }
}

fn power(base: &PosMag, mut exponent: u64) -> PosMag {
    let mut out = PosMag::one();
    let mut square = base.clone();
    while exponent > 0 {
        if exponent % 2 == 1 {
            out = out.mul(&square);
        }
        exponent /= 2;
        if exponent > 0 {
            square = square.mul(&square);
        }
    }
    out
}

impl Walk {
    /// Evaluate only when the snapshot counts or a quote needs its knee.
    /// From deepest to nearest, move the subtotal up by each tick gap,
    /// then add the next size. Keep the exact numerator and denominator
    /// throughout so a sparse book needs just one fraction reduction.
    fn scores(&self, program: &Program, tick: &PosQ, bids: bool) -> Q {
        let Some(anchor) = &self.anchor else {
            return Q::zero();
        };
        let mut subtotal: Option<(PosMag, PosMag, u64)> = None;
        let discount = positive(&program.discount);
        let levels = self.behind.iter().rev().filter_map(|level| {
            let ticks = ticks_behind(bids, anchor, &level.price, tick, false)?;
            Some((&level.qty, ticks))
        });
        for (qty, ticks) in levels.chain([(&self.at_anchor, 0)]) {
            let Some(size) = positive(qty) else {
                continue;
            };
            let mut numer = size.numer().clone();
            let mut denom = size.denom().clone();
            if let Some((mut n, mut d, deeper)) = subtotal {
                let gap = deeper - ticks;
                if gap > 0 {
                    let Some(base) = &discount else {
                        subtotal = Some((numer, denom, ticks));
                        continue;
                    };
                    n = n.mul(&power(base.numer(), gap));
                    d = d.mul(&power(base.denom(), gap));
                }
                numer = numer.mul(&d).plus(n.mul(&denom).as_mag());
                denom = denom.mul(&d);
            }
            subtotal = Some((numer, denom, ticks));
        }
        match subtotal {
            Some((n, d, _)) => PosQ::of(n, d).to_q(),
            None => Q::zero(),
        }
    }
}

/// Walk a best-first ladder through the level crossing the program target.
fn walk(program: &Program, levels: &[BookLevel]) -> Walk {
    walk_levels(program, levels.iter().cloned())
}

fn walk_levels(
    program: &Program,
    levels: impl Iterator<Item = BookLevel>,
) -> Walk {
    let threshold = program.anchor_share.mul(&program.target);
    let mut walked = Q::zero();
    let mut anchor = None;
    let mut adjusted = None;
    let mut best = None;
    let mut at_anchor = Q::zero();
    let mut behind = Vec::new();
    for level in levels {
        if !level.qty.is_positive() {
            continue;
        }
        best.get_or_insert_with(|| level.price.clone());
        walked = walked.add(&level.qty);
        let reached = walked.compare(&program.target) != Cmp::Less;
        if reached {
            adjusted = Some(level.price.clone());
        }
        if anchor.is_some() {
            behind.push(level);
        } else if walked.compare(&threshold) != Cmp::Less {
            anchor = Some(level.price);
            at_anchor = walked.clone();
        }
        if reached {
            break;
        }
    }
    Walk {
        reaches: adjusted.is_some(),
        adjusted,
        anchor,
        at_anchor,
        behind,
        best,
    }
}

/// In a best-first walk the size ahead reaches the target exactly when the
/// target-crossing level is ahead. A tie counts ahead only when the venue
/// excludes orders joining the last qualifying level.
pub fn multiplier(
    program: &Program,
    tick: &PosQ,
    bids: bool,
    side: &Walk,
    price: &Q,
) -> Q {
    if let Some(boundary) = &side.adjusted {
        let order = if bids { boundary.compare(price) } else { price.compare(boundary) };
        if order == Cmp::Greater || (order == Cmp::Equal && !program.whole_level) {
            return Q::zero();
        }
    }
    let Some(anchor) = &side.anchor else {
        return Q::zero();
    };
    match ticks_behind(bids, anchor, price, tick, true) {
        Some(0) => Q::one(),
        Some(ticks) => match positive(&program.discount) {
            Some(base) => PosQ::of(power(base.numer(), ticks), power(base.denom(), ticks)).to_q(),
            None => Q::zero(),
        },
        None => Q::zero(),
    }
}

/// Whether a snapshot of the book counts for the side walked as `own`, the other side being
/// `other`.
pub fn counts(program: &Program, own: &Walk, other: &Walk) -> bool {
    if !own.reaches {
        return false;
    }
    if let Some(max) = &program.max_spread {
        let (Some(a), Some(b)) = (&own.adjusted, &other.adjusted) else {
            return false;
        };
        return a.sub(b).abs().compare(&max.add(max)) != Cmp::Greater;
    }
    !program.both_sides || other.reaches
}

/// Coarse 2-tier price-level stratification (`true` for tail quotes `<= 10 ticks`, e.g., 1–10¢
/// deep LIP bids; `false` for active body markets `> 10 ticks`). Keeps sample counts dense right
/// after startup while preventing 50¢ ATM fills from contaminating deep LIP fill-risk bounds.
fn is_tail_price(price: &Q, tick: &PosQ) -> bool {
    // classified(measured_machine): ten venue ticks separates extreme tail LIP bids from active body markets
    let tail_ticks = 10u64;
    let ticks = price.over(Sign::Pos, tick).floored().floor;
    match word(&ticks) {
        Some(v) => v <= tail_ticks,
        None => false,
    }
}

/// Coarse 3-tier spread bucketing (`0 => <= 2 ticks`, `1 => <= 10 ticks`, `2 => > 10 ticks`)
/// so live retention windows pool densely across markets instead of fragmenting over 99 exact
/// rational spread strings.
fn spread_tier(bid: Option<&Q>, ask: Option<&Q>, tick: &PosQ) -> Option<u8> {
    let (Some(b), Some(a)) = (bid, ask) else {
        return None;
    };
    let diff = a.sub(b);
    if !diff.is_positive() {
        return Some(0);
    }
    let ticks = diff.over(Sign::Pos, tick).floored().floor;
    // classified(measured_machine): 2-tick tight and 10-tick medium spread tiers
    let tight_ticks = 2u64;
    // classified(measured_machine): 10-tick medium spread ceiling
    let medium_ticks = 10u64;
    match word(&ticks) {
        Some(v) if v <= tight_ticks => Some(0),
        Some(v) if v <= medium_ticks => Some(1),
        // classified(measured_machine): spread tier 2 represents wide spreads (> 10 ticks)
        Some(_) | None => Some(2),
    }
}

type ReserveStep = (PosQ, Option<Q>);
pub(crate) type VenueGrid = (PosQ, Option<ReserveStep>);

/// Compact resolved price-tick grids for active reward-program markets so off-thread empirical
/// accumulators can fold market changes without borrowing or cloning `view::View`.
#[derive(Clone, Default)]
pub struct RewardGridSnapshot {
    cut: u64,
    origins: BTreeSet<String>,
    /// Reverse index: ancestor agreement key -> active reward markets inheriting from it.
    by_ancestor: BTreeMap<Key, BTreeSet<Key>>,
    /// Forward index: active reward market -> its last resolved ancestor keys.
    ancestors_of: BTreeMap<Key, Vec<Key>>,
    /// Earliest future `VenueTermDeclared` effective window boundary (`> snapshot_at_ns`).
    next_term_boundary_ns: Option<u64>,
    grids: std::collections::HashMap<(String, Key), Option<VenueGrid>>,
}

impl RewardGridSnapshot {
    pub fn cut(&self) -> u64 {
        self.cut
    }
}

/// Declarative per-contract reserve quantum (`balance_grid / least_fill`) when coarser than
/// `price_tick` (e.g. Kalshi's `$0.0001 / 0.01 = $0.01` ceil-to-cent reserve step over `$0.001`
/// sub-cent ticks, `#2869`).
pub(crate) fn reserve_step_for_terms(terms: &view::ResolvedVenueTerms) -> Option<ReserveStep> {
    let step_q = terms.balance_grid.to_q().over(Sign::Pos, &terms.least_fill);
    if step_q.compare(&terms.price_tick.to_q()) == Cmp::Greater {
        positive(&step_q).map(|step| (step, terms.full_payout.clone()))
    } else {
        None
    }
}

/// Per-contract cash reserved at `price` under a coarser reserve quantum `step` (`#2869`):
/// buys reserve `ceil_step(price)`, sells of a binary complement with `full` reserve
/// `ceil_step(full - price)`.
fn unit_reserve_on_step(buy: bool, price: &Q, step: &PosQ, full: Option<&Q>) -> Option<PosQ> {
    let outlay = if buy { price.clone() } else { full?.sub(price) };
    if !outlay.is_positive() {
        return None;
    }
    positive(&Rounding::Up.apply(step, &outlay))
}

/// Choose the highest score-per-reserved-dollar quote price among `anchor` and its adjacent
/// `reserve_step` boundaries (`floor_step` saving a reserve quantum; `ceil_step` improving
/// priority/score for zero extra reserve without crossing `opp_best`), `#2869`.
fn best_reserve_efficient_price(
    program: &Program,
    tick: &PosQ,
    buy: bool,
    w: &Walk,
    anchor: &Q,
    opp_best: Option<&Q>,
    step_info: Option<&ReserveStep>,
) -> Q {
    let Some((step, full)) = step_info else {
        return anchor.clone();
    };
    let mut candidates = vec![anchor.clone()];
    let round_side = if buy { Rounding::Down } else { Rounding::Up };
    let ceil_raw = if buy {
        Rounding::Up.apply(step, anchor)
    } else {
        match full {
            Some(f) => f.sub(&Rounding::Up.apply(step, &f.sub(anchor))),
            None => anchor.clone(),
        }
    };
    let ceil_p = round_side.apply(tick, &ceil_raw);
    let ceil_ok = ceil_p.is_positive()
        && full.as_ref().is_none_or(|f| ceil_p.compare(f) == Cmp::Less)
        && opp_best.is_none_or(|opp| {
            if buy {
                ceil_p.compare(opp) == Cmp::Less
            } else {
                ceil_p.compare(opp) == Cmp::Greater
            }
        });
    if ceil_ok && !candidates.contains(&ceil_p) {
        candidates.push(ceil_p);
    }
    let floor_raw = if buy {
        Rounding::Down.apply(step, anchor)
    } else {
        match full {
            Some(f) => f.sub(&Rounding::Down.apply(step, &f.sub(anchor))),
            None => anchor.clone(),
        }
    };
    let floor_p = round_side.apply(tick, &floor_raw);
    let floor_ok = floor_p.is_positive()
        && full
            .as_ref()
            .is_none_or(|f| floor_p.compare(f) == Cmp::Less)
        && opp_best.is_none_or(|opp| {
            if buy {
                floor_p.compare(opp) == Cmp::Less
            } else {
                floor_p.compare(opp) == Cmp::Greater
            }
        });
    if floor_ok && !candidates.contains(&floor_p) {
        candidates.push(floor_p);
    }
    let mut best_p = anchor.clone();
    let mut best_eff = Q::zero();
    let mut best_m = Q::zero();
    for p in candidates {
        let m = multiplier(program, tick, buy, w, &p);
        if !m.is_positive() {
            continue;
        }
        let Some(res) = unit_reserve_on_step(buy, &p, step, full.as_ref()) else {
            continue;
        };
        let eff = m.over(Sign::Pos, &res);
        let better = match eff.compare(&best_eff) {
            Cmp::Greater => true,
            Cmp::Less => false,
            Cmp::Equal => match m.compare(&best_m) {
                Cmp::Greater => true,
                Cmp::Less => false,
                Cmp::Equal => {
                    if buy {
                        p.compare(&best_p) == Cmp::Greater
                    } else {
                        p.compare(&best_p) == Cmp::Less
                    }
                }
            },
        };
        if better {
            best_eff = eff;
            best_m = m;
            best_p = p;
        }
    }
    best_p
}

// classified(measured_machine): 256 CoW shards match the 60k-book reward universe (~230 entries/shard) so incremental anchor updates avoid full-map clones while WarmScopes retains the prior snapshot
const ANCHOR_SHARDS: usize = 256;

fn anchor_shard_for_key(market: &Key) -> usize {
    use std::hash::{Hash as _, Hasher as _};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    market.hash(&mut h);
    let mask = u64::try_from(ANCHOR_SHARDS - 1).expect("anchor shard mask fits u64");
    usize::try_from(h.finish() & mask).expect("anchor shard index fits usize")
}

type AnchorQuoteShard = Arc<BTreeMap<(String, Key, bool), Vec<AnchorQuote>>>;
type AnchorAssetShard = Arc<BTreeMap<Key, BTreeSet<Key>>>;

/// A credit can settle in a different asset from the traded claim.
/// Include those marks even for prices chosen away from the anchor.
/// Sharded by market key into 256 CoW shards so incremental anchor refreshes and `WarmScopes`
/// diffs touch only the dirty shards in `O(|Δ|)` even while prior snapshots stay alive.
#[derive(Clone)]
pub struct Anchors {
    quotes: [AnchorQuoteShard; ANCHOR_SHARDS],
    assets: [AnchorAssetShard; ANCHOR_SHARDS],
}

impl Default for Anchors {
    fn default() -> Self {
        Self {
            quotes: std::array::from_fn(|_| Arc::default()),
            assets: std::array::from_fn(|_| Arc::default()),
        }
    }
}

impl PartialEq for Anchors {
    fn eq(&self, other: &Self) -> bool {
        self.quotes
            .iter()
            .zip(&other.quotes)
            .all(|(a, b)| Arc::ptr_eq(a, b) || a == b)
            && self
                .assets
                .iter()
                .zip(&other.assets)
                .all(|(a, b)| Arc::ptr_eq(a, b) || a == b)
    }
}

impl Eq for Anchors {}

impl Anchors {
    pub fn get_assets(&self, market: &Key) -> Option<&BTreeSet<Key>> {
        self.assets[anchor_shard_for_key(market)].get(market)
    }

    fn insert_asset(&mut self, market: Key, asset: Key) {
        let shard = anchor_shard_for_key(&market);
        if self.assets[shard]
            .get(&market)
            .is_some_and(|set| set.contains(&asset))
        {
            return;
        }
        Arc::make_mut(&mut self.assets[shard])
            .entry(market)
            .or_default()
            .insert(asset);
    }

    fn remove_assets(&mut self, market: &Key) {
        let shard = anchor_shard_for_key(market);
        if !self.assets[shard].contains_key(market) {
            return;
        }
        Arc::make_mut(&mut self.assets[shard]).remove(market);
    }

    pub fn get_quotes(&self, key: &(String, Key, bool)) -> Option<&Vec<AnchorQuote>> {
        self.quotes[anchor_shard_for_key(&key.1)].get(key)
    }

    pub fn contains_quotes(&self, key: &(String, Key, bool)) -> bool {
        self.quotes[anchor_shard_for_key(&key.1)].contains_key(key)
    }

    pub fn has_any_quotes(&self) -> bool {
        self.quotes.iter().any(|shard| !shard.is_empty())
    }

    fn merge_quote(&mut self, origin: &str, market: &Key, buy: bool, quote: AnchorQuote) {
        let shard = anchor_shard_for_key(market);
        let key = (origin.to_owned(), market.clone(), buy);
        let entry = Arc::make_mut(&mut self.quotes[shard]).entry(key).or_default();
        if let Some(existing) = entry.iter_mut().find(|a| a.limit == quote.limit) {
            if let Some(size) = quote.knee_size {
                if existing
                    .knee_size
                    .as_ref()
                    .is_none_or(|cur| size.compare(cur) == Cmp::Greater)
                {
                    existing.knee_size = Some(size);
                }
            }
        } else {
            entry.push(quote);
        }
    }

    fn remove_quotes(&mut self, key: &(String, Key, bool)) {
        let shard = anchor_shard_for_key(&key.1);
        if !self.quotes[shard].contains_key(key) {
            return;
        }
        Arc::make_mut(&mut self.quotes[shard]).remove(key);
    }

    /// Visit every market whose reward-asset set differs between `self` and `other`, skipping
    /// unchanged CoW shards in O(1) via `Arc::ptr_eq`. Returns whether any shard differed.
    pub fn diff_assets<'a>(&'a self, other: &'a Self, mut visit: impl FnMut(&'a Key)) -> bool {
        let mut changed = false;
        for (a, b) in self.assets.iter().zip(&other.assets) {
            if Arc::ptr_eq(a, b) {
                continue;
            }
            for (k, v) in b.iter() {
                if a.get(k) != Some(v) {
                    changed = true;
                    visit(k);
                }
            }
            for k in a.keys() {
                if !b.contains_key(k) {
                    changed = true;
                    visit(k);
                }
            }
        }
        changed
    }

    /// Visit every `(origin, market)` whose reward anchor quotes differ between `self` and
    /// `other`, skipping unchanged CoW shards in O(1) via `Arc::ptr_eq`.
    pub fn diff_quotes<'a>(&'a self, other: &'a Self, mut visit: impl FnMut(&'a str, &'a Key)) -> bool {
        let mut changed = false;
        for (a, b) in self.quotes.iter().zip(&other.quotes) {
            if Arc::ptr_eq(a, b) {
                continue;
            }
            for (k, v) in b.iter() {
                if a.get(k) != Some(v) {
                    changed = true;
                    visit(k.0.as_str(), &k.1);
                }
            }
            for k in a.keys() {
                if !b.contains_key(k) {
                    changed = true;
                    visit(k.0.as_str(), &k.1);
                }
            }
        }
        changed
    }

    #[cfg(test)]
    pub(crate) fn insert_assets_for_test(&mut self, market: Key, assets: BTreeSet<Key>) {
        let shard = anchor_shard_for_key(&market);
        Arc::make_mut(&mut self.assets[shard]).insert(market, assets);
    }
}

/// One active reward program's anchor price and concave sizing knee (`S / m`: matching the
/// competing book's score for 50% pool share, raised where needed to clear `minimum_payout` over
/// the remaining period, and capped at `target_size` where declared).
#[derive(Clone, PartialEq, Eq)]
pub struct AnchorQuote {
    pub limit: Q,
    pub knee_size: Option<Q>,
}

// The unadjusted knee depends only on the program, grid and both ladders.
// Even with those unchanged, the minimum payout and period end must still
// be applied at this issue's clock.
struct AnchorPair {
    program: Program,
    grid: VenueGrid,
    cell: std::sync::Weak<view::market::Cell>,
    bids: view::Ladder,
    asks: view::Ladder,
    quotes: Vec<(bool, AnchorQuote)>,
    /// Precomputed `base.min(target)` quotes valid whenever `minimum_payout == 0` or
    /// `pool >= 2 * minimum_payout` (algebraically exact, zero per-cut `Q` pool divisions).
    default_quotes: Vec<(bool, AnchorQuote)>,
}

pub(super) struct AnchorState {
    snapshot_id: (u64, u64, u64),
    market_cursor: super::observation::revisions::Cursor,
    at_ns: Q,
    issued_ns: u64,
    boundary_markets: BTreeMap<super::credal::OrderedQ<Q>, BTreeSet<Key>>,
    future_markets: BTreeSet<(u64, Key)>,
    tail_markets: BTreeSet<Key>,
    market_keys: BTreeMap<Key, BTreeSet<(String, bool)>>,
    anchors: Anchors,
}

/// Program-declared competing score floor (`target * discount`, i.e., one tick behind target
/// depth). Prevents dust-tip books (e.g., 0.05 contracts at the touch on a 500-contract program)
/// from projecting a 50% static pool share onto sub-dollar quotes.
fn competition_floor(program: &Program) -> Q {
    if program.target.is_positive() && program.discount.is_positive() {
        program.target.mul(&program.discount)
    } else {
        Q::zero()
    }
}

impl AnchorPair {
    fn build_for_cell(
        program: &Program,
        grid: &VenueGrid,
        cell: std::sync::Weak<view::market::Cell>,
        book: &view::SocketBook,
    ) -> Self {
        let (tick, step) = grid;
        let floor = competition_floor(program);
        let mut quotes = Vec::new();
        let mut default_quotes = Vec::new();
        for (buy, levels, opposite) in [
            (true, &book.bids, &book.asks),
            (false, &book.asks, &book.bids),
        ] {
            let w = walk_levels(program, levels.iter());
            let Some(anchor) = &w.anchor else { continue };
            let limit = best_reserve_efficient_price(
                program, tick, buy, &w, anchor, opposite.first().as_ref().map(|l| &l.price), step.as_ref(),
            );
            let m = multiplier(program, tick, buy, &w, &limit);
            let effective_scores = w.scores(program, tick, buy).max(&floor);
            let knee_size = positive(&m).map(|size| effective_scores.over(Sign::Pos, &size));
            let default_knee = knee_size.as_ref().and_then(|base| {
                let size = if program.target.is_positive() {
                    base.min(&program.target)
                } else {
                    base.clone()
                };
                size.is_positive().then_some(size)
            });
            default_quotes.push((buy, AnchorQuote { limit: limit.clone(), knee_size: default_knee }));
            quotes.push((buy, AnchorQuote { limit, knee_size }));
        }
        Self {
            program: program.clone(),
            grid: grid.clone(),
            cell,
            bids: book.bids.clone(),
            asks: book.asks.clone(),
            quotes,
            default_quotes,
        }
    }

    #[cfg(test)]
    fn build(program: &Program, grid: &VenueGrid, book: &view::SocketBook) -> Self {
        Self::build_for_cell(program, grid, std::sync::Weak::new(), book)
    }

    /// Exact quotes at `now` for `(start, period_end, effective_end)` plus the earliest timestamp
    /// at which the returned quotes can change (`None` when currently inside the `pool < 2*min`
    /// tail where `knee_size` moves continuously with `now`).
    fn quotes_at(
        &self,
        now: &Q,
        start: &Q,
        period_end: &Q,
        effective_end: &Q,
        per_second: &PosQ,
    ) -> (Vec<(bool, AnchorQuote)>, Option<Q>) {
        if !self.program.minimum_payout.is_positive() {
            return (self.default_quotes.clone(), Some(effective_end.clone()));
        }
        let total_pool = self.program.reward.mul(&self.program.side_share);
        let Some(total_pos) = positive(&total_pool) else {
            let empty = self
                .quotes
                .iter()
                .map(|(buy, q)| (*buy, AnchorQuote { limit: q.limit.clone(), knee_size: None }))
                .collect();
            return (empty, Some(effective_end.clone()));
        };
        let two_min = self.program.minimum_payout.add(&self.program.minimum_payout);
        let span_ns = period_end.sub(start);
        let tail_ns = two_min.mul(&span_ns).over(Sign::Pos, &total_pos);
        let t_knee = effective_end.sub(&tail_ns);
        if now.compare(&t_knee) != Cmp::Greater {
            return (self.default_quotes.clone(), Some(t_knee));
        }
        let left = effective_end.sub(now).over(Sign::Pos, per_second);
        let pool = self
            .program
            .side_snapshot_for_window(start, period_end, per_second)
            .mul(&left)
            .over(Sign::Pos, &self.program.snapshot_seconds);
        let quotes = self
            .quotes
            .iter()
            .map(|(buy, quote)| {
                (*buy, AnchorQuote { limit: quote.limit.clone(), knee_size: self.knee(quote, &pool) })
            })
            .collect();
        (quotes, None)
    }

    fn knee(&self, quote: &AnchorQuote, pool: &Q) -> Option<Q> {
        let base = quote.knee_size.as_ref()?;
        let minimum = &self.program.minimum_payout;
        let mut size = base.clone();
        if minimum.is_positive() {
            // At or below the minimum leave the quantity uncapped. Above
            // twice the minimum the ordinary knee already clears it.
            let excess = positive(&pool.sub(minimum))?;
            if minimum.compare(&excess.to_q()) == Cmp::Greater {
                size = base.mul(minimum).over(Sign::Pos, &excess);
            }
        }
        if self.program.target.is_positive() {
            size = size.min(&self.program.target);
        }
        size.is_positive().then_some(size)
    }
}

/// A kind of resting quote: a reward law's coordinate.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Kind {
    pub origin: String,
    pub buy: bool,
    /// The horizon: two to this many seconds.
    pub octave: u32,
    /// True for tail quotes (`<= 10 ticks`) so deep LIP bids never pool with active ATM markets.
    pub tail_price: bool,
    /// Coarse 3-tier spread bucket (`0`: `<= 2 ticks`, `1`: `<= 10 ticks`, `2`: `> 10 ticks`).
    pub spread_tier: Option<u8>,
}

/// What has been counted of one kind.
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Count {
    /// Its order of first appearance: its share of the risk, fixed when it appears.
    pub first: u64,
    pub windows: u64,
    /// Windows in which something could have filled the quote.
    pub filled: u64,
    /// The retention of the windows nothing could have filled, summed, on the grid.
    pub retained: u128,
}

impl Count {
    /// Each horizon is one experiment. Other horizons can share time
    /// with this one, so their evidence is never added to its exposure.
    fn retained(&self) -> Result<Trials, String> {
        let clear = self
            .windows
            .checked_sub(self.filled)
            .ok_or("more fills than windows")?;
        let retained = Q::from_ratio(
            Sign::Pos,
            Mag::from_u128(self.retained),
            PosMag::from_u64(GRID).ok_or("retention grid")?,
        );
        if retained.compare(&Q::from_u64(clear)) == Cmp::Greater {
            return Err("retained credit exceeds unfilled windows".into());
        }
        Ok(Trials { n: u64_to_f64(clear), hits: q_f64(&retained) })
    }
}

#[derive(Clone)]
struct Window {
    start_ns: u64,
    price: Q,
    tail_price: bool,
    scores: Q,
    spread_tier: Option<u8>,
    last_ns: u64,
    // The retention standing since `last_ns`, on the grid.
    factor: u64,
    integral: u128,
    filled: bool,
}

type Windows = BTreeMap<(String, bool), Vec<Option<Window>>>;

type Cohort = (String, bool, u32, bool);

impl Kind {
    fn cohort(&self) -> Cohort {
        (self.origin.clone(), self.buy, self.octave, self.tail_price)
    }
}

// The original estimator sums spreads in Kind order. Replace the one
// changed spread and reduce only its siblings, preserving that order.
#[derive(Clone, Default)]
struct Retention {
    spreads: BTreeMap<Option<u8>, Trials>,
    total: Trials,
}

impl Retention {
    fn replace(&mut self, spread: Option<u8>, local: Trials) {
        self.spreads.insert(spread, local);
        self.total = Trials::default();
        for sample in self.spreads.values() {
            self.total.include(*sample);
        }
    }
}

use super::observation::revisions::{Cursor, Revisions};

type RetentionIndex = std::sync::Arc<BTreeMap<Cohort, Retention>>;

pub(super) type ProfileCurve = Vec<(Q, Q, Q)>;
pub(super) type OriginProfiles = [[[ProfileCurve; SPREAD_BUCKETS]; 2]; 2];

fn spread_bucket(spread: Option<u8>) -> usize {
    match spread {
        None => 0,
        Some(0) => 1,
        Some(1) => 2,
        Some(_) => 3,
    }
}

fn bucket_spread(idx: usize) -> Option<u8> {
    match idx {
        0 => None,
        1 => Some(0),
        2 => Some(1),
        // classified(measured_machine): bucket 3 holds wide spread tier 2 (> 10 ticks)
        _ => Some(2),
    }
}


mod candidates;
mod pricing;
pub use candidates::RewardIndex;

// classified(wire_fact): 8 bits per byte in SHA-256 256-bit digest
const TRIE_BITS_PER_BYTE: usize = 8;
// classified(wire_fact): most-significant bit mask 0x80 within one byte
const TRIE_MSB_MASK: u8 = 128;

fn trie_divergence(a: &[u8; 32], b: &[u8; 32]) -> usize {
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        if x != y {
            return i * TRIE_BITS_PER_BYTE
                + usize::try_from((x ^ y).leading_zeros()).expect("leading zeros fit usize");
        }
    }
    a.len() * TRIE_BITS_PER_BYTE
}

fn trie_side(key: &[u8; 32], bit: usize) -> usize {
    usize::from(key[bit / TRIE_BITS_PER_BYTE] & (TRIE_MSB_MASK >> (bit % TRIE_BITS_PER_BYTE)) != 0)
}

#[derive(Clone)]
struct ProgramTrieNode {
    first: [u8; 32],
    root: [u8; 32],
    children: Option<(usize, [std::sync::Arc<Self>; 2])>,
}

impl ProgramTrieNode {
    fn leaf(first: [u8; 32], value: [u8; 32]) -> Self {
        let mut h = crate::markout::Sha256::new();
        h.update(b"semarb:reward-program-leaf:v1");
        h.update(first);
        h.update(value);
        Self {
            first,
            root: h.finalize(),
            children: None,
        }
    }

    fn fork_hash(bit: usize, children: &[std::sync::Arc<Self>; 2]) -> [u8; 32] {
        let mut h = crate::markout::Sha256::new();
        h.update(b"semarb:reward-program-fork:v1");
        let bit_u64 = u64::try_from(bit).expect("trie bit fits u64");
        h.update(bit_u64.to_le_bytes());
        h.update(children[0].root);
        h.update(children[1].root);
        h.finalize()
    }

    /// Persistent CoW path-copying update in O(log N) (~19 SHA-256 hashes at 540k programs).
    /// Returns `true` iff this entire subtree became empty.
    fn edit(node: &mut std::sync::Arc<Self>, key: [u8; 32], value: Option<[u8; 32]>) -> bool {
        let common = trie_divergence(&key, &node.first);
        if let Some((bit, _)) = &node.children {
            if *bit <= common {
                let bit = *bit;
                let index = trie_side(&key, bit);
                let me = std::sync::Arc::make_mut(node);
                let (_, children) = me.children.as_mut().expect("fork children");
                if Self::edit(&mut children[index], key, value) {
                    let (_, old) = me.children.take().expect("edited fork");
                    let [left, right] = old;
                    *node = if index == 0 { right } else { left };
                } else {
                    me.first = children[0].first;
                    me.root = Self::fork_hash(bit, children);
                }
                return false;
            }
        }
        if node.first == key {
            let Some(v) = value else {
                return true;
            };
            *node = std::sync::Arc::new(Self::leaf(key, v));
            return false;
        }
        let Some(v) = value else {
            return false;
        };
        let previous = std::sync::Arc::clone(node);
        let leaf = std::sync::Arc::new(Self::leaf(key, v));
        let pair = if key < previous.first {
            [leaf, previous]
        } else {
            [previous, leaf]
        };
        let first = pair[0].first;
        let root = Self::fork_hash(common, &pair);
        *node = std::sync::Arc::new(Self {
            first,
            root,
            children: Some((common, pair)),
        });
        false
    }
}

/// Persistent order-independent compressed binary SHA-256 radix trie over declared reward programs.
/// Cloning in `Rewards::counts()` is O(1) (`Arc::clone`); updating one program in `Rewards::state()`
/// copies and rehashes only the O(log N) root-to-leaf path instead of scanning 540k programs.
#[derive(Clone, Default)]
struct ProgramCommitment(Option<std::sync::Arc<ProgramTrieNode>>);

impl ProgramCommitment {
    fn root(&self) -> [u8; 32] {
        match &self.0 {
            Some(node) => node.root,
            None => {
                let mut h = crate::markout::Sha256::new();
                h.update(b"semarb:reward-program-empty:v1");
                h.finalize()
            }
        }
    }

    fn set(&mut self, key: [u8; 32], value: Option<[u8; 32]>) {
        if let Some(node) = &mut self.0 {
            if ProgramTrieNode::edit(node, key, value) {
                self.0 = None;
            }
        } else if let Some(v) = value {
            self.0 = Some(std::sync::Arc::new(ProgramTrieNode::leaf(key, v)));
        }
    }
}

fn program_key_hash(key: &Key) -> [u8; 32] {
    let mut h = crate::markout::Sha256::new();
    h.update(b"semarb:reward-program-key:v1");
    crate::markout::field(&mut h, &key.0);
    crate::markout::field(&mut h, &key.1);
    h.finalize()
}

fn hash_encoded<T: view::encoding::Encoded>(
    h: &mut crate::markout::Sha256,
    buf: &mut Vec<u8>,
    value: &T,
) {
    buf.clear();
    value.encode(buf);
    crate::markout::field(h, buf);
}

fn program_value_hash(key: &Key, program: &Program) -> [u8; 32] {
    let mut h = crate::markout::Sha256::new();
    let mut buf = Vec::new();
    h.update(b"semarb:reward-program-val:v1");
    crate::markout::field(&mut h, &key.0);
    crate::markout::field(&mut h, &key.1);
    crate::markout::field(&mut h, &program.market.0);
    crate::markout::field(&mut h, &program.market.1);
    hash_encoded(&mut h, &mut buf, &program.reward);
    crate::markout::field(&mut h, &program.asset.0);
    crate::markout::field(&mut h, &program.asset.1);
    match &program.period {
        Period::Fixed { start, end, until } => {
            h.update(b"F");
            hash_encoded(&mut h, &mut buf, start);
            hash_encoded(&mut h, &mut buf, end);
            match until {
                Some(u) => {
                    h.update(b"1");
                    hash_encoded(&mut h, &mut buf, u);
                }
                None => h.update(b"0"),
            }
        }
        Period::RecurringLocalDay { since, tz, until } => {
            h.update(b"R");
            hash_encoded(&mut h, &mut buf, since);
            crate::markout::field(&mut h, tz.name().as_bytes());
            match until {
                Some(u) => {
                    h.update(b"1");
                    hash_encoded(&mut h, &mut buf, u);
                }
                None => h.update(b"0"),
            }
        }
    }
    hash_encoded(&mut h, &mut buf, &program.target);
    hash_encoded(&mut h, &mut buf, &program.discount);
    match &program.max_spread {
        Some(ms) => {
            h.update(b"1");
            hash_encoded(&mut h, &mut buf, ms);
        }
        None => h.update(b"0"),
    }
    hash_encoded(&mut h, &mut buf, &program.snapshot_seconds);
    hash_encoded(&mut h, &mut buf, &program.anchor_share);
    h.update([u8::from(program.both_sides)]);
    hash_encoded(&mut h, &mut buf, &program.side_share);
    h.update([u8::from(program.whole_level)]);
    hash_encoded(&mut h, &mut buf, &program.minimum_payout);
    match program.payout_business_days {
        Some(days) => {
            h.update(b"1");
            h.update(days.to_le_bytes());
        }
        None => h.update(b"0"),
    }
    h.finalize()
}

/// The programs the tape has stated and the counts of what a quote joining the touch retained.
#[derive(Clone, Default)]
pub struct Rewards {
    // Each venue's declared rule, by the registry its programs are agreements of.
    rules: std::sync::Arc<BTreeMap<Vec<u8>, RestingRewardSpec>>,
    // Programs whose end waits on their market's declaration, by market.
    waiting: BTreeMap<Key, Vec<(Key, exact::name::Agreement, Vec<Param>)>>,
    programs: std::sync::Arc<BTreeMap<Key, Program>>,
    // Persistent O(log N) order-independent SHA-256 trie over declared programs.
    // Lazily initialized after checkpoint load; maintained incrementally on every `state()`.
    program_commitment: std::sync::OnceLock<ProgramCommitment>,
    // Revision log keyed by market listing so incremental `Rewards::anchors` and
    // `RewardIndex::jobs` dirty only the affected market(s) when a program changes.
    market_revisions: std::sync::Arc<Revisions<Key>>,
    of_market: std::sync::Arc<BTreeMap<Key, Vec<Key>>>,
    // Per origin, program and side: the open window of each octave.
    open: BTreeMap<Key, Windows>,
    kinds: std::sync::Arc<BTreeMap<Kind, Count>>,
    retention: RetentionIndex,
    // Origins whose prints have been observed since the last interruption.
    first_print_ns: BTreeMap<String, u64>,
    // Current refusal reason per program agreement key (idempotent across re-deliveries and
    // cleared if a waiting program later resolves).
    refused: std::sync::Arc<BTreeMap<Key, String>>,
    // Derived per-cut cache of resolved venue price grids for `market_change` rescoring
    // (invalidated immediately whenever `view.cut_u64()` advances, and bypassed for any origin
    // carrying time-bounded structural venue terms).
    grid_cache_cut: u64,
    grid_cache: BTreeMap<(String, Key), Option<VenueGrid>>,
    grid_time_bounded: BTreeMap<String, bool>,
    // Derived delta of `of_market` keys added/removed since the last `RewardGridSnapshot` refresh.
    dirty_grid_markets: BTreeSet<Key>,
    dirty_grid_reset: bool,
}

fn horizon_ns(octave: u32) -> Option<u64> {
    1u64.checked_shl(octave)?.checked_mul(NS_PER_SECOND)
}

/// `q` in `[0, 1]` on the grid, rounded down.
fn on_grid(q: &Q) -> u64 {
    let clipped = q.max(&Q::zero()).min(&Q::one());
    word(&clipped.mul(&Q::from_u64(GRID)).floored().floor).expect("a share of one on the grid")
}

fn pow2_f64(exp: i64) -> Option<f64> {
    if !(F64_MIN_EXP..=F64_EXP_BIAS).contains(&exp) {
        return None;
    }
    let biased = match u64::try_from(F64_EXP_BIAS + exp) {
        Ok(bits) => bits,
        Err(_) => return None,
    };
    Some(f64::from_bits(biased << F64_FRAC_BITS))
}

fn normalize_interval(lo: f64, hi: f64, exp: i64) -> Option<(f64, f64, i64)> {
    if !hi.is_finite() || hi <= 0.0 || !lo.is_finite() || lo < 0.0 || lo > hi {
        return None;
    }
    let raw_exp = match i64::try_from((hi.to_bits() >> F64_FRAC_BITS) & F64_EXP_MASK) {
        Ok(bits) => bits,
        Err(_) => return None,
    };
    if raw_exp == 0 {
        return None;
    }
    let shift = raw_exp - F64_EXP_BIAS;
    let scale = pow2_f64(-shift)?;
    let n_lo = lo * scale;
    let n_hi = hi * scale;
    if n_lo > 0.0 && n_lo < f64::MIN_POSITIVE {
        return None;
    }
    let n_exp = exp.checked_add(shift)?;
    Some((n_lo, n_hi, n_exp))
}

// Exact binary-scaled enclosure lo * 2^exp <= m <= hi * 2^exp with hi in [1, 2).
// Handles arbitrarily many limbs without binary64 overflow.
fn mag_interval(m: &Mag) -> Option<(f64, f64, i64)> {
    let n = m.limb_len();
    if n == 0 {
        return None;
    }
    let top = m.limb_at(n - 1);
    if top == 0 {
        return None;
    }
    let top_bits = LIMB_BITS - top.leading_zeros();
    let lower_limbs = match u64::try_from(n - 1) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let bit_len = lower_limbs
        .checked_mul(u64::from(LIMB_BITS))?
        .checked_add(u64::from(top_bits))?;
    if bit_len <= u64::from(F64_MANTISSA_BITS) {
        let v = u64_to_f64(top);
        return normalize_interval(v, v, 0);
    }
    let shift = bit_len - u64::from(F64_MANTISSA_BITS);
    let (top53, has_tail) = if top_bits >= F64_MANTISSA_BITS {
        let r = top_bits - F64_MANTISSA_BITS;
        let masked = r > 0 && (top & ((1u64 << r) - 1)) != 0;
        let tail = masked || (0..(n - 1)).any(|i| m.limb_at(i) != 0);
        (top >> r, tail)
    } else {
        let need = F64_MANTISSA_BITS - top_bits;
        let low = m.limb_at(n - 2);
        let r = LIMB_BITS - need;
        let masked = (low & ((1u64 << r) - 1)) != 0;
        let tail = masked || (0..(n - 2)).any(|i| m.limb_at(i) != 0);
        ((top << need) | (low >> r), tail)
    };
    let lo = u64_to_f64(top53);
    let hi = if has_tail { u64_to_f64(top53 + 1) } else { lo };
    let exp = match i64::try_from(shift) {
        Ok(v) => v,
        Err(_) => return None,
    };
    normalize_interval(lo, hi, exp)
}

fn posq_interval(size: &PosQ) -> Option<(f64, f64, i64)> {
    let (n_lo, n_hi, n_exp) = mag_interval(size.numer().as_mag())?;
    let (d_lo, d_hi, d_exp) = mag_interval(size.denom().as_mag())?;
    let r_lo = (n_lo / d_hi).next_down().max(0.0);
    let r_hi = (n_hi / d_lo).next_up();
    let r_exp = n_exp.checked_sub(d_exp)?;
    normalize_interval(r_lo, r_hi, r_exp)
}

fn sign_of_sum_interval<const N: usize>(terms: [(Sign, &[&Q]); N]) -> Option<Cmp> {
    let mut parsed: [Option<(Sign, f64, f64, i64)>; N] = [None; N];
    let mut max_exp: Option<i64> = None;
    for (slot, (mut sign, factors)) in parsed.iter_mut().zip(terms) {
        let mut lo = 1.0_f64;
        let mut hi = 1.0_f64;
        let mut exp = 0_i64;
        let mut zero = false;
        for factor in factors {
            let Q::Of { sign: direction, size } = factor else {
                zero = true;
                break;
            };
            sign = sign.times(*direction);
            let (f_lo, f_hi, f_exp) = posq_interval(size)?;
            let next_lo = (lo * f_lo).next_down().max(0.0);
            let next_hi = (hi * f_hi).next_up();
            let next_exp = exp.checked_add(f_exp)?;
            (lo, hi, exp) = normalize_interval(next_lo, next_hi, next_exp)?;
        }
        if !zero {
            max_exp = Some(match max_exp {
                Some(cur) => cur.max(exp),
                None => exp,
            });
            *slot = Some((sign, lo, hi, exp));
        }
    }
    let Some(base_exp) = max_exp else {
        return Some(Cmp::Equal);
    };
    let mut pos_lo = 0.0_f64;
    let mut pos_hi = 0.0_f64;
    let mut neg_lo = 0.0_f64;
    let mut neg_hi = 0.0_f64;
    let tiny_hi = pow2_f64(F64_MIN_NORMAL_SHIFT)?;
    for entry in parsed.into_iter().flatten() {
        let (sign, lo, hi, exp) = entry;
        let (t_lo, t_hi) = match exp.checked_sub(base_exp) {
            Some(delta) if delta >= F64_MIN_NORMAL_SHIFT => {
                let scale = pow2_f64(delta)?;
                let s_lo = lo * scale;
                let s_hi = hi * scale;
                if s_lo > 0.0 && s_lo < f64::MIN_POSITIVE {
                    return None;
                }
                (s_lo, s_hi)
            }
            Some(_) | None => (0.0, tiny_hi),
        };
        let (sum_lo, sum_hi) = match sign {
            Sign::Pos => (&mut pos_lo, &mut pos_hi),
            Sign::Neg => (&mut neg_lo, &mut neg_hi),
        };
        *sum_lo = if *sum_lo == 0.0 {
            t_lo
        } else if t_lo == 0.0 {
            *sum_lo
        } else {
            (*sum_lo + t_lo).next_down().max(0.0)
        };
        *sum_hi = if *sum_hi == 0.0 {
            t_hi
        } else {
            (*sum_hi + t_hi).next_up()
        };
    }
    if !(pos_lo.is_finite() && pos_hi.is_finite() && neg_lo.is_finite() && neg_hi.is_finite()) {
        return None;
    }
    if pos_lo > neg_hi {
        Some(Cmp::Greater)
    } else if pos_hi < neg_lo {
        Some(Cmp::Less)
    } else {
        None
    }
}

// Only the ordering matters here. Discounting through a deep ladder can leave a
// rate with thousands of digits. Screen with a certified binary-scaled interval
// first, and clear denominators exactly whenever intervals overlap or tie.
fn sign_of_sum<const N: usize>(terms: [(Sign, &[&Q]); N]) -> Cmp {
    if let Some(decided) = sign_of_sum_interval(terms) {
        return decided;
    }
    sign_of_sum_exact(terms)
}

fn sign_of_sum_exact<const N: usize>(terms: [(Sign, &[&Q]); N]) -> Cmp {
    let products = terms.map(|(mut sign, factors)| {
        let mut numer = Mag::one();
        let mut denom = Mag::one();
        for factor in factors {
            let Q::Of { sign: direction, size } = factor else {
                return (sign, Mag::zero(), Mag::one());
            };
            sign = sign.times(*direction);
            numer = numer.mul(size.numer().as_mag());
            denom = denom.mul(size.denom().as_mag());
        }
        (sign, numer, denom)
    });
    let mut positive = Mag::zero();
    let mut negative = Mag::zero();
    for (i, (sign, numer, _)) in products.iter().enumerate() {
        let mut scaled = numer.clone();
        for (j, (_, _, denom)) in products.iter().enumerate() {
            if i != j {
                scaled = scaled.mul(denom);
            }
        }
        match sign {
            Sign::Pos => positive = positive.add(&scaled),
            Sign::Neg => negative = negative.add(&scaled),
        }
    }
    positive.compare(&negative)
}

// The payout rate is pool * mine / (mine + others). Express both
// scores over their common denominator and cancel that denominator
// before reducing. Deep discounts otherwise cause several full GCDs.
fn share_rate(pool: &Q, mine: &Q, others: &Q) -> Result<Q, String> {
    if mine.is_zero() {
        return Ok(Q::zero());
    }
    let mine = positive(mine).ok_or("reward: negative order score")?;
    if others.is_zero() {
        return Ok(pool.clone());
    }
    let other = positive(others).ok_or("reward: negative competing scores")?;
    let own = mine.numer().mul(other.denom());
    let total = own.plus(other.numer().mul(mine.denom()).as_mag());
    Ok(match pool {
        Q::Zero => Q::zero(),
        Q::Of { sign, size } => Q::Of {
            sign: *sign,
            size: PosQ::of(own.mul(size.numer()), total.mul(size.denom())),
        },
    })
}

#[derive(Clone, PartialEq, Eq)]
struct QuoteRate {
    id: Key,
    program: std::sync::Arc<Program>,
    period: (Q, Q),
    rate: Q,
}

// A menu coordinate is only a lookup hint. Compare the actual quote, grid,
// ladders, declaration and program period before borrowing any computation.
struct Scored {
    order: OrderRef,
    tick: PosQ,
    cell: std::sync::Weak<view::market::Cell>,
    levels: std::sync::Arc<(view::Ladder, view::Ladder)>,
    rates: Vec<QuoteRate>,
    payout: Option<(Q, Q, Q)>,
    binding: Binding,
    reserve: Q,
    contact: Option<Q>,
    lefts: Vec<Q>,
    same_asset: bool,
    winner_octave: Option<usize>,
    winner_programs: Vec<usize>,
    winner: Option<Horizon>,
}

#[cfg(test)]
impl PartialEq for Scored {
    fn eq(&self, other: &Self) -> bool {
        self.order == other.order
            && self.tick == other.tick
            && self.levels == other.levels
            && self.rates == other.rates
            && self.payout == other.payout
            && self.binding == other.binding
            && self.reserve == other.reserve
            && self.contact == other.contact
            && self.lefts == other.lefts
            && self.same_asset == other.same_asset
            && self.winner_octave == other.winner_octave
            && self.winner_programs == other.winner_programs
            && self.winner == other.winner
    }
}

// Keep a weak reference so edits via Arc::make_mut and allocator reuse
// cannot alias the immutable leg whose reserve was certified.
struct Binding(super::menu::BatchId, usize);

#[cfg(test)]
impl PartialEq for Binding {
    fn eq(&self, other: &Self) -> bool {
        self.0.ptr_eq(&other.0) && self.1 == other.1
    }
}

impl Scored {
    // When all active programs pay the same asset and every remaining time only
    // shortens (with identical rates, profile, contact and reserve), every octave's
    // qualifying subset can only shrink, so no octave's objective can increase.
    // Retaining the exact prior winning subset therefore preserves the global winner
    // and tie-breaking identically; payout release is always refreshed.
    fn retains(&self, rates: &[QuoteRate], active: &[(&Program, Q, Q, Option<Q>)]) -> bool {
        if !self.same_asset
            || self.rates.as_slice() != rates
            || self.lefts.len() != active.len()
        {
            return false;
        }
        if !self
            .lefts
            .iter()
            .zip(active)
            .all(|(prior, (_, _, left, _))| prior.compare(left) != Cmp::Less)
        {
            return false;
        }
        match &self.winner {
            None => true,
            Some(best) => self.winner_programs.iter().all(|&i| {
                active.get(i).is_some_and(|(program, rate, left, _)| {
                    best.seconds.compare(left) != Cmp::Greater
                        && clears_minimum(rate, &best.lower, left, &program.minimum_payout)
                })
            }),
        }
    }

    /// Exact per-octave delta retention: when only a subset of octaves (`changed_mask`)
    /// moved in the profile curve (e.g. 1s/2s short octaves ticking while a longer octave
    /// wins), unchanged octaves cannot improve and only the changed octaves need checking
    /// against the prior winner. Matches cold search bit-for-bit including tie-breaking.
    #[allow(clippy::too_many_arguments)]
    fn retains_with_delta(
        &self,
        rates: &[QuoteRate],
        active: &[(&Program, Q, Q, Option<Q>)],
        changed_mask: u64,
        horizons: &[(u32, Q, f64)],
        curve: &ProfileCurve,
        contact: &Option<Q>,
        reserve: &Q,
    ) -> bool {
        if changed_mask == u64::MAX || !self.retains(rates, active) {
            return false;
        }
        if changed_mask == 0 {
            return true;
        }
        match (&self.winner, self.winner_octave) {
            (Some(best), Some(w_idx)) => {
                if (changed_mask & (1u64 << w_idx)) != 0 {
                    return false;
                }
                let mut mask = changed_mask;
                let mut qual: Vec<usize> = Vec::with_capacity(active.len());
                while mask != 0 {
                    let h_idx = usize::try_from(mask.trailing_zeros()).expect("octave index");
                    mask &= mask - 1;
                    let Some((_, seconds, _)) = horizons.get(h_idx) else {
                        continue;
                    };
                    if active
                        .iter()
                        .all(|(_, _, left, _)| left.compare(seconds) == Cmp::Less)
                    {
                        continue;
                    }
                    let (adverse, retention, default_accrued) = &curve[h_idx];
                    let custom_accrued;
                    let (fill_most, accrued) = match contact {
                        Some(bound) if bound.compare(adverse) == Cmp::Greater => {
                            custom_accrued = Q::one().sub(bound).mul(retention);
                            (bound, &custom_accrued)
                        }
                        Some(_) | None => (adverse, default_accrued),
                    };
                    qual.clear();
                    for (i, (program, rate, left, _)) in active.iter().enumerate() {
                        if left.compare(seconds) == Cmp::Less {
                            continue;
                        }
                        if !clears_minimum(rate, accrued, left, &program.minimum_payout) {
                            continue;
                        }
                        qual.push(i);
                    }
                    if qual.is_empty() {
                        continue;
                    }
                    let owned_rate;
                    let cand_rate = if qual.as_slice() == self.winner_programs.as_slice() {
                        &best.rate
                    } else if qual.len() == 1 {
                        &active[qual[0]].1
                    } else {
                        let mut sum = active[qual[0]].1.clone();
                        for &i in &qual[1..] {
                            sum = sum.add(&active[i].1);
                        }
                        owned_rate = sum;
                        &owned_rate
                    };
                    let cmp = Horizon::compare_parts(
                        cand_rate,
                        accrued,
                        seconds,
                        fill_most,
                        &best.rate,
                        &best.lower,
                        &best.seconds,
                        &best.fill,
                        reserve,
                    );
                    if (h_idx < w_idx && cmp != Cmp::Less) || (h_idx > w_idx && cmp == Cmp::Greater)
                    {
                        return false;
                    }
                }
                true
            }
            (Some(_), None) => false,
            (None, _) => {
                let mut mask = changed_mask;
                while mask != 0 {
                    let h_idx = usize::try_from(mask.trailing_zeros()).expect("octave index");
                    mask &= mask - 1;
                    let Some((_, seconds, _)) = horizons.get(h_idx) else {
                        continue;
                    };
                    if active
                        .iter()
                        .all(|(_, _, left, _)| left.compare(seconds) == Cmp::Less)
                    {
                        continue;
                    }
                    let (adverse, retention, default_accrued) = &curve[h_idx];
                    let custom_accrued;
                    let accrued = match contact {
                        Some(bound) if bound.compare(adverse) == Cmp::Greater => {
                            custom_accrued = Q::one().sub(bound).mul(retention);
                            &custom_accrued
                        }
                        Some(_) | None => default_accrued,
                    };
                    if active.iter().any(|(program, rate, left, _)| {
                        left.compare(seconds) != Cmp::Less
                            && clears_minimum(rate, accrued, left, &program.minimum_payout)
                    }) {
                        return false;
                    }
                }
                true
            }
        }
    }
}

#[derive(Default)]
struct Scoring {
    scores: Vec<std::sync::Arc<Scored>>,
    visited: usize,
    unchanged: usize,
    searches: usize,
    retained: usize,
}

#[derive(Clone)]
#[cfg_attr(test, derive(PartialEq))]
struct Horizon {
    rate: Q,
    lower: Q,
    seconds: Q,
    fill: Q,
    asset: Key,
    release: Option<Q>,
}

fn clears_minimum(rate: &Q, accrued: &Q, left: &Q, minimum: &Q) -> bool {
    !minimum.is_positive() || sign_of_sum([
        (Sign::Pos, &[rate, accrued, left]),
        (Sign::Neg, &[minimum]),
    ]) != Cmp::Less
}

impl Horizon {
    #[cfg(test)]
    fn compare(&self, other: &Self, reserve: &Q) -> Cmp {
        Self::compare_parts(
            &self.rate,
            &self.lower,
            &self.seconds,
            &self.fill,
            &other.rate,
            &other.lower,
            &other.seconds,
            &other.fill,
            reserve,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn compare_parts(
        a_rate: &Q,
        a_lower: &Q,
        a_seconds: &Q,
        a_fill: &Q,
        b_rate: &Q,
        b_lower: &Q,
        b_seconds: &Q,
        b_fill: &Q,
        reserve: &Q,
    ) -> Cmp {
        sign_of_sum([
            (Sign::Pos, &[a_lower, a_rate, a_seconds]),
            (Sign::Neg, &[a_fill, reserve]),
            (Sign::Neg, &[b_lower, b_rate, b_seconds]),
            (Sign::Pos, &[b_fill, reserve]),
        ])
    }
}

impl Rewards {
    pub fn kinds(&self) -> &std::sync::Arc<BTreeMap<Kind, Count>> {
        &self.kinds
    }

    pub fn replace_counts(&mut self, kinds: std::sync::Arc<BTreeMap<Kind, Count>>) -> Result<(), String> {
        let mut retention = BTreeMap::<Cohort, Retention>::new();
        for (kind, count) in kinds.iter() {
            retention.entry(kind.cohort()).or_default().replace(kind.spread_tier, count.retained()?);
        }
        self.retention = std::sync::Arc::new(retention);
        self.kinds = kinds;
        Ok(())
    }

    pub fn programs(&self) -> usize {
        self.programs.len()
    }

    fn insert_rule(&mut self, registry: Vec<u8>, spec: RestingRewardSpec) {
        if self.rules.get(&registry) != Some(&spec) {
            std::sync::Arc::make_mut(&mut self.rules).insert(registry, spec);
        }
    }

    fn insert_refusal(&mut self, key: Key, reason: String) {
        if self.refused.get(&key) != Some(&reason) {
            std::sync::Arc::make_mut(&mut self.refused).insert(key, reason);
        }
    }

    fn remove_refusal(&mut self, key: &Key) {
        if self.refused.contains_key(key) {
            std::sync::Arc::make_mut(&mut self.refused).remove(key);
        }
    }

    /// Read an agreement's terms as a program of its registry's declared rule, where there is
    /// one. A program whose period ends at settlement and whose market declares no close yet waits
    /// for the market's terms.
    fn read(&mut self, view: &View, agreement: &exact::name::Agreement, params: &[Param]) {
        let Some(spec) = self.rules.get(agreement.id().registry()).cloned() else {
            return;
        };
        let key = scoped_key(agreement.id());
        match Program::read_inner(view, &spec, params) {
            Ok(Some(program)) => {
                self.remove_refusal(&key);
                if matches!(
                    program.period,
                    Period::RecurringLocalDay { until: None, .. }
                        | Period::Fixed { until: None, .. }
                ) {
                    let waiting = self.waiting.entry(program.market.clone()).or_default();
                    waiting.retain(|(id, _, _)| id != &key);
                    waiting.push((key.clone(), agreement.clone(), params.to_vec()));
                }
                self.state(key, program);
            }
            Ok(None) => {
                self.remove_refusal(&key);
            }
            Err(ReadError::WaitingMarket(market, reason)) => {
                let waiting = self.waiting.entry(market).or_default();
                waiting.retain(|(id, _, _)| id != &key);
                waiting.push((key.clone(), agreement.clone(), params.to_vec()));
                self.insert_refusal(key, reason);
            }
            Err(ReadError::Failed(reason)) => {
                self.insert_refusal(key, reason);
            }
        }
    }

    /// A market's terms were stated: they may state the close its settlement-ended programs waited on.
    fn retry(&mut self, view: &View, market: &Key) {
        if let Some(waiting) = self.waiting.remove(market) {
            for (_, program, params) in waiting {
                self.read(view, &program, &params);
            }
        }
    }

    /// Reset declared rules, programs, and refusals before re-reading a tape prefix on rebuild,
    /// while preserving the empirical retention counts in `self.kinds`.
    pub fn reset_declarations(&mut self) {
        self.rules = Default::default();
        self.waiting.clear();
        self.program_commitment = std::sync::OnceLock::from(ProgramCommitment::default());
        self.programs = Default::default();
        self.of_market = Default::default();
        self.market_revisions = Default::default();
        self.refused = Default::default();
        self.dirty_grid_markets.clear();
        self.dirty_grid_reset = true;
    }

    /// Record one declaration event (`VenueTermDeclared` or `AgreementTerms`) without touching
    /// `View` yet, so checkpoint-resumed `live` (scanning `ops::LedgerReader`) and `replay`
    /// resolve the exact same set of declarations against the view at the gap end cut.
    pub fn note_declaration_event(
        &mut self,
        event: &Event,
        agreements: &mut BTreeMap<Key, (exact::name::Agreement, Vec<Param>)>,
    ) {
        if let Event::VenueTermDeclared(record) = event {
            if let VenueTermRule::RestingReward(spec) = &record.rule {
                self.insert_rule(spec.program_registry.as_bytes().to_vec(), (**spec).clone());
            }
        }
        if let Event::AgreementTerms { agreement, params } = event {
            let key = scoped_key(agreement.id());
            agreements.insert(key, (agreement.clone(), params.clone()));
        }
    }

    /// Resolve every collected agreement against `view` at the resume cut in deterministic key
    /// order, matching `live` checkpoint resumes and `replay` gaps bit-for-bit.
    pub fn resolve_declarations(
        &mut self,
        view: &View,
        agreements: &BTreeMap<Key, (exact::name::Agreement, Vec<Param>)>,
    ) {
        self.waiting.clear();
        self.program_commitment = std::sync::OnceLock::from(ProgramCommitment::default());
        self.programs = Default::default();
        self.of_market = Default::default();
        self.market_revisions = Default::default();
        self.refused = Default::default();
        self.dirty_grid_markets.clear();
        self.dirty_grid_reset = true;
        for (agreement, _params) in agreements.values() {
            if let Some(params) = view.agreement_params(agreement) {
                self.read(view, agreement, &params);
            }
        }
    }

    fn remove_program(&mut self, id: &Key) {
        self.remove_refusal(id);
        self.open.remove(id);
        let Some(removed) = self.programs.get(id).cloned() else {
            return;
        };
        std::sync::Arc::make_mut(&mut self.programs).remove(id);
        if let Some(commitment) = self.program_commitment.get_mut() {
            commitment.set(program_key_hash(id), None);
        }
        std::sync::Arc::make_mut(&mut self.market_revisions).mark(removed.market.clone());
        if let Some(ids) = std::sync::Arc::make_mut(&mut self.of_market).get_mut(&removed.market) {
            ids.retain(|key| key != id);
            if ids.is_empty() {
                std::sync::Arc::make_mut(&mut self.of_market).remove(&removed.market);
                self.dirty_grid_markets.insert(removed.market.clone());
            }
        }
        if let Some(waiters) = self.waiting.get_mut(&removed.market) {
            waiters.retain(|(key, _, _)| key != id);
            if waiters.is_empty() {
                self.waiting.remove(&removed.market);
            }
        }
    }

    /// Apply only declaration events from `step` (resting-reward rules, agreement terms, and
    /// listings), skipping book scoring. Used during steady-state observation.
    pub fn observe_declarations(&mut self, view: &View, step: &intake::FoldOutcome) {
        for event in &step.events {
            if let Event::VenueTermDeclared(record) = event {
                if let VenueTermRule::RestingReward(spec) = &record.rule {
                    self.insert_rule(spec.program_registry.as_bytes().to_vec(), (**spec).clone());
                }
            }
            if let Event::AgreementTerms { agreement, .. } = event {
                let key = scoped_key(agreement.id());
                match view.agreement_params(agreement) {
                    Some(params) => {
                        self.read(view, agreement, &params);
                        self.retry(view, &key);
                    }
                    None => self.remove_program(&key),
                }
            }
            if let Event::ListingDeclared { listing, .. } = event {
                let key = scoped_key(listing.id());
                self.remove_refusal(&key);
                self.retry(view, &key);
            }
        }
        if !self.programs.is_empty() || !self.refused.is_empty() {
            let evicted: Vec<Key> = view
                .changed_agreements_since(step.cut)
                .into_iter()
                .flatten()
                .filter(|key| self.programs.contains_key(*key) || self.refused.contains_key(*key))
                .filter(|key| {
                    let agreement = exact::name::Agreement::of(exact::name::Scoped::of(
                        &key.0, &key.1,
                    ));
                    view.agreement_params(&agreement).is_none()
                })
                .cloned()
                .collect();
            for key in &evicted {
                self.remove_program(key);
            }
        }
    }

    /// Every program held, by its agreement.
    pub fn held_programs(&self) -> &BTreeMap<Key, Program> {
        &self.programs
    }

    /// The programs as `view` states them, for a reader that crossed receipts without taking
    /// them: every venue's reward rule from its terms, every program agreement of a rule's
    /// registry read from its terms, and every program waiting on a market the view now
    /// declares. Measured counts and retention stay; every program is read again.
    pub fn reindex(&mut self, view: &View) {
        // A program the crossed receipts withdrew or restated is read again or not at all.
        self.reset_declarations();
        for record in view.venue_terms().values() {
            if let VenueTermRule::RestingReward(spec) = &record.rule {
                self.insert_rule(spec.program_registry.as_bytes().to_vec(), (**spec).clone());
            }
        }
        let registries: Vec<Vec<u8>> = self.rules.keys().cloned().collect();
        for registry in &registries {
            for agreement in view.agreements_in(registry) {
                if let Some(params) = view.agreement_params(&agreement) {
                    self.read(view, &agreement, &params);
                }
            }
        }
        let waiting: Vec<Key> = self.waiting.keys().cloned().collect();
        for market in &waiting {
            if view.has_listing_key(market) {
                self.retry(view, market);
            }
        }
    }

    /// Current refusal counts by reason across all currently refused programs.
    pub fn refusal_counts(&self) -> BTreeMap<String, u64> {
        let mut out: BTreeMap<String, u64> = BTreeMap::new();
        for reason in self.refused.values() {
            *out.entry(reason.clone()).or_default() += 1;
        }
        out
    }

    /// The counts and the programs alone, as a reader of them holds them: no window in flight.
    pub fn counts(&self) -> Rewards {
        Rewards {
            rules: self.rules.clone(),
            waiting: BTreeMap::new(),
            programs: self.programs.clone(),
            program_commitment: self.program_commitment.clone(),
            of_market: self.of_market.clone(),
            market_revisions: self.market_revisions.clone(),
            open: BTreeMap::new(),
            kinds: self.kinds.clone(),
            retention: self.retention.clone(),
            first_print_ns: BTreeMap::new(),
            refused: self.refused.clone(),
            grid_cache_cut: 0,
            grid_cache: BTreeMap::new(),
            grid_time_bounded: BTreeMap::new(),
            dirty_grid_markets: BTreeSet::new(),
            dirty_grid_reset: false,
        }
    }

    fn build_program_commitment(&self) -> ProgramCommitment {
        let mut commitment = ProgramCommitment::default();
        for (key, program) in self.programs.iter() {
            commitment.set(program_key_hash(key), Some(program_value_hash(key, program)));
        }
        commitment
    }

    /// Keep the declared programs and counted kinds in canonical order.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = crate::markout::Sha256::new();
        h.update(b"semarb:reward-counts:v5");
        let programs_root = self
            .program_commitment
            .get_or_init(|| self.build_program_commitment())
            .root();
        h.update(programs_root);
        for (kind, count) in self.kinds.iter() {
            crate::markout::field(&mut h, format!("{kind:?}").as_bytes());
            h.update(count.first.to_le_bytes());
            h.update(count.windows.to_le_bytes());
            h.update(count.filled.to_le_bytes());
            h.update(count.retained.to_le_bytes());
        }
        h.finalize()
    }

    /// Take one step, after the view has taken it.
    pub fn observe(&mut self, view: &Folded, step: &intake::FoldOutcome) {
        for op in &step.transition.ops {
            if let Op::RetireSessionBooks = op {
                self.interrupt();
            }
        }
        let now_ns = step.stamp.monotonic_ns;
        let mut changed: BTreeMap<(String, Key), &exact::name::Agreement> = BTreeMap::new();
        self.observe_declarations(view, step);
        for event in &step.events {
            if let Event::TradePrint {
                origin,
                listing,
                price,
                qty,
                ..
            } = event
            {
                self.print(origin, &scoped_key(listing.id()), price, qty, now_ns);
            }
            if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                let market = scoped_key(listing.id());
                if self.of_market.contains_key(&market) {
                    changed.insert((origin.clone(), market), listing);
                }
            }
        }
        let Some(now) = view.current_utc() else {
            return;
        };
        for ((origin, market), listing) in changed {
            if !self.can_score(&origin, now_ns) {
                continue;
            }
            let Some(book) = view.market.book(&origin, listing) else {
                self.insert_refusal(
                    market,
                    "reward: a program's market shows no full book to walk".into(),
                );
                continue;
            };
            self.rescore(view, &origin, &market, listing, |program| {
                (walk_levels(program, book.bids.iter()), walk_levels(program, book.asks.iter()))
            }, now_ns, &now);
        }
    }

    /// A gap in the tape: every open window is let go uncounted.
    pub fn interrupt(&mut self) {
        self.open.clear();
        self.first_print_ns.clear();
    }

    fn venue_grid_with_resolver(
        view: &View,
        resolver: &mut view::ListingResolver<'_>,
        origin: &str,
        listing: &exact::name::Agreement,
        at: &UtcInstant,
    ) -> (Option<VenueGrid>, Vec<Key>) {
        let Some((declared, lineage)) = resolver.listing_with_lineage(listing) else {
            return (None, Vec::new());
        };
        let grid = match crate::markout::Fold::venue_for(view, origin, &declared, None, at) {
            Ok((venue_res, _, tick, _, _)) => {
                let step = match venue_res {
                    Ok(crate::markout::cash::Venue::Claim(terms)) => reserve_step_for_terms(&terms),
                    Ok(crate::markout::cash::Venue::Delivery(terms, _)) => {
                        reserve_step_for_terms(&terms)
                    }
                    Err(_) => None,
                };
                Some((tick, step))
            }
            Err(_) => None,
        };
        (grid, lineage)
    }

    fn venue_grid(
        view: &View,
        origin: &str,
        listing: &exact::name::Agreement,
        at: &UtcInstant,
    ) -> Option<VenueGrid> {
        let mut resolver = view.listing_resolver();
        Self::venue_grid_with_resolver(view, &mut resolver, origin, listing, at).0
    }

    /// A gap clears open windows. Prints drained before a full reread
    /// cannot retroactively start a trial on an older publication.
    pub fn can_score(&self, origin: &str, book_ns: u64) -> bool {
        self.first_print_ns.get(origin).is_some_and(|&start| start <= book_ns)
    }

    fn withdraw(&mut self, origin: &str, market: &Key) {
        if let Some(programs) = self.of_market.get(market) {
            for id in programs {
                if let Some(seats) = self.open.get_mut(id) {
                    seats.retain(|(venue, _), _| venue != origin);
                }
            }
        }
    }

    /// Feed a change before coalescing any displayed depth. A print between
    /// books can hit the first quote. A withdrawal between identical books
    /// ends the trial even if the price returns before the next decision.
    pub fn market_change(&mut self, view: &View, change: &intake::markets::Observed<'_>) {
        use intake::markets::Observed;
        match change {
            Observed::Book {origin, listing, top, made, depth, ..} => {
                if self.of_market.is_empty() {
                    return;
                }
                let key = scoped_key(listing.id());
                if !self.of_market.contains_key(&key) {
                    return;
                }
                if !top.held || depth.stream_id != made.stream_id {
                    self.withdraw(origin, &key);
                    return;
                }
                if !self.can_score(origin, made.monotonic_ns) {
                    return;
                }
                let utc = view::terms::utc_from_wall_ns(made.wall_ns);
                self.rescore(view, origin, &key, listing, |program| {
                    let side = |levels: &[(i64, i64)], (p, q)| {
                        walk_levels(program, levels.iter().map(|&(price, qty)| BookLevel {
                            price: view::q_at(price, p), qty: view::q_at(qty, q),
                        }))
                    };
                    (side(&depth.bids, depth.bid_scales), side(&depth.asks, depth.ask_scales))
                }, made.monotonic_ns, &utc);
            }
            Observed::Print { origin, listing, print, made } => self.print(
                origin, &scoped_key(listing.id()),
                &print.price, &print.quantity,
                made.monotonic_ns,
            ),
            Observed::Ended {origin, listing, ..} | Observed::Lifecycle {origin, listing, ..} =>
                self.withdraw(origin, &scoped_key(listing.id())),
            Observed::Origin {origin, halted, ..} => {
                if *halted {
                    self.first_print_ns.remove(origin);
                    for seats in self.open.values_mut() {
                        seats.retain(|(venue, _), _| venue != origin);
                    }
                }
            }
            Observed::Series(_) => {}
            Observed::Discontinuity {..} => self.interrupt(),
        }
    }

    fn snapshot_origins(view: &View) -> BTreeSet<String> {
        let mut origins: BTreeSet<String> = view
            .venue_terms()
            .values()
            .map(|t| t.origin.clone())
            .collect();
        origins.extend(view.origin_states().into_keys());
        origins
    }

    fn next_term_boundary_ns(view: &View, at: &UtcInstant) -> Option<u64> {
        let at_ns = word(at.ticks_ns())?;
        let mut earliest: Option<u64> = None;
        for term in view.venue_terms().values() {
            for bound in term.effective_from.iter().chain(&term.effective_until) {
                if let Some(ns) = word(bound.ticks_ns()) {
                    if ns > at_ns {
                        earliest = Some(match earliest {
                            Some(prev) => prev.min(ns),
                            None => ns,
                        });
                    }
                }
            }
        }
        earliest
    }

    fn record_market_ancestors(
        market: &Key,
        lineage: Vec<Key>,
        by_ancestor: &mut BTreeMap<Key, BTreeSet<Key>>,
        ancestors_of: &mut BTreeMap<Key, Vec<Key>>,
    ) {
        if let Some(old_lineage) = ancestors_of.remove(market) {
            for anc in old_lineage {
                if let Some(children) = by_ancestor.get_mut(&anc) {
                    children.remove(market);
                    if children.is_empty() {
                        by_ancestor.remove(&anc);
                    }
                }
            }
        }
        if !lineage.is_empty() {
            for anc in &lineage {
                by_ancestor
                    .entry(anc.clone())
                    .or_default()
                    .insert(market.clone());
            }
            ancestors_of.insert(market.clone(), lineage);
        }
    }

    /// Clear tracked reward-market membership deltas after building a fresh cold snapshot.
    pub fn clear_grid_dirty(&mut self) {
        self.dirty_grid_markets.clear();
        self.dirty_grid_reset = false;
    }

    /// Whether any reward market entered, left, or reset since the last grid refresh.
    pub fn has_dirty_grid_markets(&self) -> bool {
        self.dirty_grid_reset || !self.dirty_grid_markets.is_empty()
    }

    /// Snapshot the resolved price-tick grids for every market covered by an active reward
    /// program so an off-thread empirical accumulator can fold market changes without borrowing
    /// or cloning `view::View`. Shares one [`view::ListingResolver`] across all markets.
    pub fn snapshot_grids(&self, view: &View, at: &UtcInstant) -> RewardGridSnapshot {
        let origins = Self::snapshot_origins(view);
        let next_term_boundary_ns = Self::next_term_boundary_ns(view, at);
        let mut resolver = view.listing_resolver();
        let mut grids = std::collections::HashMap::with_capacity(self.of_market.len());
        let mut by_ancestor: BTreeMap<Key, BTreeSet<Key>> = BTreeMap::new();
        let mut ancestors_of: BTreeMap<Key, Vec<Key>> = BTreeMap::new();
        for market in self.of_market.keys() {
            let listing = exact::name::Agreement::of(exact::name::Scoped::of(&market.0, &market.1));
            let mut recorded_lineage = false;
            for origin in &origins {
                if !view::Listing::registry_belongs_to(&market.0, origin) {
                    continue;
                }
                let cache_key = (origin.clone(), market.clone());
                if let std::collections::hash_map::Entry::Vacant(slot) = grids.entry(cache_key) {
                    let (grid, lineage) = Self::venue_grid_with_resolver(
                        view,
                        &mut resolver,
                        origin,
                        &listing,
                        at,
                    );
                    if !recorded_lineage {
                        Self::record_market_ancestors(
                            market,
                            lineage,
                            &mut by_ancestor,
                            &mut ancestors_of,
                        );
                        recorded_lineage = true;
                    }
                    slot.insert(grid);
                }
            }
        }
        RewardGridSnapshot {
            cut: view.cut_u64(),
            origins,
            by_ancestor,
            ancestors_of,
            next_term_boundary_ns,
            grids,
        }
    }

    /// Incrementally refresh `snap` in place in `O(|Δ|)` time, touching only reward markets
    /// affected by `dirty_listings`, `dirty_agreements` (via `by_ancestor`), or `of_market`
    /// membership changes. Falls back to a full `ListingResolver`-backed rebuild only when
    /// `full` is set, `of_market` was reset, the active origin set changed, or a time-bounded
    /// venue term boundary was crossed. Bit-for-bit identical to [`Self::snapshot_grids`].
    pub fn refresh_grids_in_place(
        &mut self,
        snap: &mut RewardGridSnapshot,
        view: &View,
        at: &UtcInstant,
        full: bool,
        dirty_listings: &BTreeSet<Key>,
        dirty_agreements: &BTreeSet<Key>,
    ) {
        let reset = std::mem::take(&mut self.dirty_grid_reset);
        let dirty_members = std::mem::take(&mut self.dirty_grid_markets);
        let at_ns = word(at.ticks_ns());
        let crossed_boundary = snap
            .next_term_boundary_ns
            .is_some_and(|b| at_ns.is_none_or(|now| now >= b));
        let current_origins = Self::snapshot_origins(view);
        if full || reset || crossed_boundary || current_origins != snap.origins {
            *snap = self.snapshot_grids(view, at);
            return;
        }
        snap.cut = view.cut_u64();
        let mut to_update: BTreeSet<Key> = BTreeSet::new();
        for market in dirty_members {
            to_update.insert(market);
        }
        for listing in dirty_listings {
            if self.of_market.contains_key(listing) {
                to_update.insert(listing.clone());
            }
        }
        for agreement in dirty_agreements {
            if self.of_market.contains_key(agreement) {
                to_update.insert(agreement.clone());
            }
            if let Some(children) = snap.by_ancestor.get(agreement) {
                for child in children {
                    if self.of_market.contains_key(child) {
                        to_update.insert(child.clone());
                    }
                }
            }
        }
        if to_update.is_empty() {
            return;
        }
        let mut resolver = view.listing_resolver();
        for market in to_update {
            if !self.of_market.contains_key(&market) {
                for origin in &snap.origins {
                    if view::Listing::registry_belongs_to(&market.0, origin) {
                        snap.grids.remove(&(origin.clone(), market.clone()));
                    }
                }
                Self::record_market_ancestors(
                    &market,
                    Vec::new(),
                    &mut snap.by_ancestor,
                    &mut snap.ancestors_of,
                );
                continue;
            }
            let listing = exact::name::Agreement::of(exact::name::Scoped::of(&market.0, &market.1));
            let mut recorded_lineage = false;
            for origin in &snap.origins {
                if !view::Listing::registry_belongs_to(&market.0, origin) {
                    continue;
                }
                let (grid, lineage) =
                    Self::venue_grid_with_resolver(view, &mut resolver, origin, &listing, at);
                if !recorded_lineage {
                    Self::record_market_ancestors(
                        &market,
                        lineage,
                        &mut snap.by_ancestor,
                        &mut snap.ancestors_of,
                    );
                    recorded_lineage = true;
                }
                snap.grids.insert((origin.clone(), market.clone()), grid);
            }
        }
    }

    /// Fold one market change using a pre-resolved [`RewardGridSnapshot`] (used by the async
    /// background empirical accumulator thread with zero `View` lock or clone).
    pub fn market_change_with_grids(
        &mut self,
        grids: &RewardGridSnapshot,
        change: &intake::markets::Observed<'_>,
    ) {
        use intake::markets::Observed;
        match change {
            Observed::Book { origin, listing, top, made, depth, .. } => {
                if self.of_market.is_empty() {
                    return;
                }
                let key = scoped_key(listing.id());
                if !self.of_market.contains_key(&key) {
                    return;
                }
                if !top.held || depth.stream_id != made.stream_id {
                    self.withdraw(origin, &key);
                    return;
                }
                if !self.can_score(origin, made.monotonic_ns) {
                    return;
                }
                let utc = view::terms::utc_from_wall_ns(made.wall_ns);
                let resolved_grid = grids
                    .grids
                    .get(&(origin.to_string(), key.clone()))
                    .and_then(Clone::clone);
                self.rescore_grid(
                    resolved_grid,
                    origin,
                    &key,
                    |program| {
                        let side = |levels: &[(i64, i64)], (p, q)| {
                            walk_levels(program, levels.iter().map(|&(price, qty)| BookLevel {
                                price: view::q_at(price, p),
                                qty: view::q_at(qty, q),
                            }))
                        };
                        (side(&depth.bids, depth.bid_scales), side(&depth.asks, depth.ask_scales))
                    },
                    made.monotonic_ns,
                    &utc,
                );
            }
            Observed::Print { origin, listing, print, made } => self.print(
                origin,
                &scoped_key(listing.id()),
                &print.price,
                &print.quantity,
                made.monotonic_ns,
            ),
            Observed::Ended { origin, listing, .. } | Observed::Lifecycle { origin, listing, .. } => {
                self.withdraw(origin, &scoped_key(listing.id()))
            }
            Observed::Origin { origin, halted, .. } => {
                if *halted {
                    self.first_print_ns.remove(origin);
                    for seats in self.open.values_mut() {
                        seats.retain(|(venue, _), _| venue != origin);
                    }
                }
            }
            Observed::Series(_) => {}
            Observed::Discontinuity { .. } => self.interrupt(),
        }
    }

    fn rescore_grid(
        &mut self,
        resolved_grid: Option<VenueGrid>,
        origin: &str,
        market: &Key,
        walks: impl Fn(&Program) -> (Walk, Walk),
        now_ns: u64,
        at: &UtcInstant,
    ) {
        let now = &at.ticks_ns().to_q();
        let Some((tick, _)) = resolved_grid else {
            self.insert_refusal(
                market.clone(),
                "reward: a program's market resolves no price tick".into(),
            );
            return;
        };
        self.remove_refusal(market);
        let Some(programs) = self.of_market.get(market) else {
            return;
        };
        for id in programs {
            let Some(program) = self.programs.get(id) else {
                continue;
            };
            let Some((start, end, _)) = program.window_at(now) else {
                if let Some(seats) = self.open.get_mut(id) {
                    seats.retain(|(at, _), _| at != origin);
                }
                continue;
            };
            let (bids, asks) = walks(program);
            Self::advance(
                &mut self.open,
                &mut self.kinds,
                &mut self.retention,
                origin,
                id,
                program,
                &tick,
                bids,
                asks,
                now_ns,
                end.sub(&start),
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn rescore(
        &mut self,
        view: &View,
        origin: &str,
        market: &Key,
        listing: &exact::name::Agreement,
        walks: impl Fn(&Program) -> (Walk, Walk),
        now_ns: u64,
        at: &UtcInstant,
    ) {
        let cut = view.cut_u64();
        if self.grid_cache_cut != cut {
            self.grid_cache.clear();
            self.grid_time_bounded.clear();
            self.grid_cache_cut = cut;
        }
        let time_bounded = match self.grid_time_bounded.get(origin) {
            Some(&bounded) => bounded,
            None => {
                let bounded = view
                    .structural_venue_terms_for(origin)
                    .any(|t| t.effective_from.is_some() || t.effective_until.is_some());
                self.grid_time_bounded.insert(origin.to_owned(), bounded);
                bounded
            }
        };
        let resolved_grid = if time_bounded {
            Self::venue_grid(view, origin, listing, at)
        } else {
            let cache_key = (origin.to_owned(), market.clone());
            match self.grid_cache.get(&cache_key) {
                Some(cached) => cached.clone(),
                None => {
                    let computed = Self::venue_grid(view, origin, listing, at);
                    self.grid_cache.insert(cache_key, computed.clone());
                    computed
                }
            }
        };
        self.rescore_grid(resolved_grid, origin, market, walks, now_ns, at);
    }

    /// State a program under the name of its agreement.
    pub fn state(&mut self, id: Key, program: Program) {
        if let Some(previous) = self.programs.get(&id) {
            if previous == &program {
                return;
            }
            // Keep completed counts, discard just this agreement's trials.
            self.open.remove(&id);
            if previous.market != program.market {
                std::sync::Arc::make_mut(&mut self.market_revisions).mark(previous.market.clone());
                if let Some(ids) = std::sync::Arc::make_mut(&mut self.of_market).get_mut(&previous.market) {
                    ids.retain(|key| key != &id);
                    if ids.is_empty() {
                        std::sync::Arc::make_mut(&mut self.of_market).remove(&previous.market);
                        self.dirty_grid_markets.insert(previous.market.clone());
                    }
                }
            }
        }
        if self.programs.is_empty() {
            let _ = self.program_commitment.set(ProgramCommitment::default());
        }
        if let Some(commitment) = self.program_commitment.get_mut() {
            commitment.set(program_key_hash(&id), Some(program_value_hash(&id, &program)));
        }
        std::sync::Arc::make_mut(&mut self.market_revisions).mark(program.market.clone());
        let is_new_market = !self.of_market.contains_key(&program.market);
        let listed = std::sync::Arc::make_mut(&mut self.of_market)
            .entry(program.market.clone())
            .or_default();
        if !listed.contains(&id) {
            listed.push(id.clone());
        }
        if is_new_market {
            self.dirty_grid_markets.insert(program.market.clone());
        }
        std::sync::Arc::make_mut(&mut self.programs).insert(id, program);
    }

    /// A print on `market` at `origin`: every open window whose quote it traded at or through
    /// may have been filled by it.
    pub fn print(&mut self, origin: &str, market: &Key, price: &Q, qty: &Q, now_ns: u64) {
        self.first_print_ns.entry(origin.to_owned()).or_insert(now_ns);
        if !qty.is_positive() {
            return;
        }
        let Some(programs) = self.of_market.get(market) else {
            return;
        };
        for program in programs {
            let Some(seats) = self.open.get_mut(program) else {
                continue;
            };
            for buy in [true, false] {
                let Some(windows) = seats.get_mut(&(origin.to_owned(), buy))
                else {
                    continue;
                };
                for w in windows.iter_mut().flatten() {
                    let through = if buy {
                        price.compare(&w.price) != Cmp::Greater
                    } else {
                        price.compare(&w.price) != Cmp::Less
                    };
                    if through {
                        w.filled = true;
                    }
                }
            }
        }
    }

    /// Score the book of an active program's market as it stands at `now_ns`: carry every open
    /// window of each side to now, count those whose horizon has passed, and open a window at
    /// the touch for every horizon that has none.
    #[allow(clippy::too_many_arguments)]
    pub fn score(
        &mut self,
        origin: &str,
        id: &Key,
        program: &Program,
        tick: &PosQ,
        bids: &[BookLevel],
        asks: &[BookLevel],
        now_ns: u64,
        now_utc: &Q,
    ) {
        // A window can open only after a print from this origin. An
        // interruption clears both the windows and the observed origins,
        // so the initial book reread has no trials to advance either.
        if !self.can_score(origin, now_ns) {
            return;
        }
        let Some((start, end, _)) = program.window_at(now_utc) else {
            return;
        };
        Self::advance(
            &mut self.open,
            &mut self.kinds,
            &mut self.retention,
            origin,
            id,
            program,
            tick,
            walk(program, bids),
            walk(program, asks),
            now_ns,
            end.sub(&start),
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn advance(
        open: &mut BTreeMap<Key, Windows>,
        kinds: &mut std::sync::Arc<BTreeMap<Kind, Count>>,
        retention: &mut RetentionIndex,
        origin: &str,
        id: &Key,
        program: &Program,
        tick: &PosQ,
        bid_walk: Walk,
        ask_walk: Walk,
        now_ns: u64,
        period_ns: Q,
    ) {
        let spread = spread_tier(bid_walk.best.as_ref(), ask_walk.best.as_ref(), tick);
        let mut octaves = 0u32;
        while let Some(horizon) = horizon_ns(octaves) {
            if Q::from_u64(horizon).compare(&period_ns) == Cmp::Greater {
                break;
            }
            octaves += 1;
        }
        let seats = open.entry(id.clone()).or_default();
        for buy in [true, false] {
            let (own, other) = if buy {
                (&bid_walk, &ask_walk)
            } else {
                (&ask_walk, &bid_walk)
            };
            let opposite = &other.best;
            let scores = if counts(program, own, other) {
                positive(&own.scores(program, tick, buy))
            } else {
                None
            };
            let mut previous: Option<(&Q, &Q, u64)> = None;
            let mut tail = None;
            let mut closed: Vec<(u32, bool, bool, u128, Option<u8>)> = Vec::new();
            let windows = seats.entry((origin.to_owned(), buy)).or_default();
            let len = usize::try_from(octaves).expect("a count of octaves");
            if windows.len() < len {
                windows.resize_with(len, || None);
            }
            for (octave, slot) in (0..octaves).zip(windows.iter_mut()) {
                let horizon = horizon_ns(octave).expect("bounded by the period");
                if let Some(w) = slot {
                    let end = w.start_ns.checked_add(horizon);
                    let upto = match end {
                        Some(end) if end < now_ns => end,
                        Some(_) | None => now_ns,
                    };
                    if upto > w.last_ns {
                        w.integral += u128::from(w.factor) * u128::from(upto - w.last_ns);
                        w.last_ns = upto;
                    }
                    if end.is_some_and(|end| end <= now_ns) {
                        closed.push((
                            octave,
                            w.tail_price,
                            w.filled,
                            w.integral / u128::from(horizon),
                            w.spread_tier,
                        ));
                        *slot = None;
                    } else {
                        // The opposite quote at the quote's price may have filled it.
                        let crossed = match opposite {
                            Some(o) if buy => o.compare(&w.price) != Cmp::Greater,
                            Some(o) => o.compare(&w.price) != Cmp::Less,
                            None => false,
                        };
                        if crossed {
                            w.filled = true;
                        }
                        // Horizons opened on the same book share a factor,
                        // even though each keeps its own integral and fill.
                        w.factor = match (&scores, previous) {
                            (None, _) => 0,
                            (Some(_), Some((price, base, factor)))
                                if price == &w.price && base == &w.scores => factor,
                            (Some(scores), _) => {
                                let m = multiplier(program, tick, buy, own, &w.price);
                                on_grid(&m.mul(&w.scores).over(Sign::Pos, scores))
                            }
                        };
                        previous = slot.as_ref().map(|w| (&w.price, &w.scores, w.factor));
                        continue;
                    }
                }
                if let Some(scores) = &scores {
                    // Open the followed window at the program's anchor price (on PMUS `anchor ==
                    // best`; on Kalshi `anchor` is the 1/5-target reference level where
                    // multiplier == 1.0 even behind a small top-of-book order).
                    if let Some(anchor) = &own.anchor {
                        *slot = Some(Window {
                            start_ns: now_ns,
                            price: anchor.clone(),
                            tail_price: *tail.get_or_insert_with(|| is_tail_price(anchor, tick)),
                            scores: scores.to_q(),
                            spread_tier: spread,
                            last_ns: now_ns,
                            factor: GRID,
                            integral: 0,
                            filled: false,
                        });
                    }
                }
            }
            for (octave, tail_price, filled, retained, spread_tier) in closed {
                let next = u64::try_from(kinds.len()).expect("a count of kinds");
                let kind = Kind { origin: origin.to_owned(), buy, octave, tail_price, spread_tier };
                let count = std::sync::Arc::make_mut(kinds)
                    .entry(kind.clone())
                    .or_insert(Count {
                        first: next,
                        windows: 0,
                        filled: 0,
                        retained: 0,
                    });
                count.windows += 1;
                if filled {
                    count.filled += 1;
                } else {
                    count.retained += retained;
                }
                let local = count.retained().expect("closed window retention is on the unit grid");
                std::sync::Arc::make_mut(retention).entry(kind.cohort()).or_default()
                    .replace(spread_tier, local);
            }
        }
    }

    /// Anchor prices and concave sizing knees of active resting-reward programs on `view`, keyed
    /// by `(origin, market, buy)`. `Scoped::from_view` includes these beside `[touch, touch + 1 tick]`
    /// sized to the pool's concave efficiency knee `S / m` rather than saturating a thin pool with
    /// 100% of cash.
    pub fn anchors(
        &self,
        snapshot: &super::menu::PricingSnapshot,
        at: &UtcInstant,
        issued_ns: u64,
        index: &mut RewardIndex,
    ) -> Anchors {
        let books = &*snapshot.index;
        let now = &at.ticks_ns().to_q();
        let per_second = PosQ::whole(PosMag::from_u64(NS_PER_SECOND).expect("positive seconds"));

        let can_incremental = index.anchor_state.as_ref().is_some_and(|state| {
            snapshot.snapshot_id.0 != 0
                && state.snapshot_id.0 == snapshot.snapshot_id.0
                && state.snapshot_id.1 == snapshot.snapshot_id.1
                && state.snapshot_id.2.checked_add(1) == Some(snapshot.snapshot_id.2)
                && now.compare(&state.at_ns) != Cmp::Less
                && issued_ns >= state.issued_ns
        });
        if can_incremental {
            let state = index.anchor_state.as_mut().expect("checked incremental anchor state");
            if let Some(prog_dirty) = self.market_revisions.since(&mut state.market_cursor) {
                let mut dirty_markets: BTreeSet<Key> = BTreeSet::new();
                for market in prog_dirty {
                    dirty_markets.insert(market.clone());
                }
                while state
                    .future_markets
                    .first()
                    .is_some_and(|(ns, _)| *ns <= issued_ns)
                {
                    if let Some((_, market)) = state.future_markets.pop_first() {
                        dirty_markets.insert(market);
                    }
                }
                while state
                    .boundary_markets
                    .first_key_value()
                    .is_some_and(|(b, _)| b.0.compare(now) != Cmp::Greater)
                {
                    if let Some((_, markets)) = state.boundary_markets.pop_first() {
                        dirty_markets.extend(markets);
                    }
                }
                for (_, market) in snapshot.changed.keys() {
                    if self.of_market.contains_key(market) {
                        dirty_markets.insert(market.clone());
                    }
                }
                for listing in &snapshot.listings {
                    if self.of_market.contains_key(listing) {
                        dirty_markets.insert(listing.clone());
                    }
                }
                for market in &state.tail_markets {
                    dirty_markets.insert(market.clone());
                }
                for (ns, market) in books.future_full(issued_ns) {
                    if self.of_market.contains_key(market) {
                        state.future_markets.insert((ns, market.clone()));
                    }
                }
                state.snapshot_id = snapshot.snapshot_id;
                state.at_ns = now.clone();
                state.issued_ns = issued_ns;
                if dirty_markets.is_empty() {
                    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                        eprintln!("anchor_pairs {}", serde_json::json!({
                            "incremental": true, "dirty_markets": 0, "cut": snapshot.cut,
                            "program_markets": self.of_market.len(),
                        }));
                    }
                    return state.anchors.clone();
                }
                let dirty_count = dirty_markets.len();
                let days =
                    DayCache::for_markets(&self.programs, &self.of_market, &dirty_markets, now);
                let mut recomputed = 0usize;
                let mut unchanged = 0usize;
                for market in dirty_markets {
                    state.anchors.remove_assets(&market);
                    state.tail_markets.remove(&market);
                    if let Some(old_keys) = state.market_keys.remove(&market) {
                        for (origin, buy) in old_keys {
                            state
                                .anchors
                                .remove_quotes(&(origin, market.clone(), buy));
                        }
                    }
                    let Some(ids) = self.of_market.get(&market) else { continue };
                    for id in ids {
                        if let Some(program) = self.programs.get(id) {
                            if let Some(start) = program.next_activation_after(now) {
                                state
                                    .boundary_markets
                                    .entry(super::credal::OrderedQ(start))
                                    .or_default()
                                    .insert(market.clone());
                            }
                        }
                    }
                    let mut slots: Vec<usize> = books.slots(&market).collect();
                    slots.sort_unstable();
                    let mut new_keys: BTreeSet<(String, bool)> = BTreeSet::new();
                    for slot in slots {
                        let Some(cell) = books.cell_at(slot) else { continue };
                        let Some(book) = cell.book.as_ref() else { continue };
                        if book.updated_at.monotonic_ns > issued_ns {
                            state
                                .future_markets
                                .insert((book.updated_at.monotonic_ns, market.clone()));
                            continue;
                        }
                        let grid_cell = std::cell::OnceCell::new();
                        for id in ids {
                            let Some(program) = self.programs.get(id) else { continue };
                            let Some((start, period_end, effective_end)) =
                                program.window_at_cached(now, &days)
                            else {
                                continue;
                            };
                            state
                                .anchors
                                .insert_asset(market.clone(), program.asset.clone());
                            let key = (slot, id.clone());
                            let Some(grid) = grid_cell.get_or_init(|| {
                                snapshot.grid(&(cell.origin.clone(), market.clone()))
                            }) else {
                                state
                                    .boundary_markets
                                    .entry(super::credal::OrderedQ(effective_end))
                                    .or_default()
                                    .insert(market.clone());
                                continue;
                            };
                            let saved = index.anchors.get(&key).filter(|old| {
                                old.program == *program
                                    && old.grid == *grid
                                    && (old
                                        .cell
                                        .upgrade()
                                        .is_some_and(|prior_cell| Arc::ptr_eq(&prior_cell, cell))
                                        || (old.bids == book.bids && old.asks == book.asks))
                            });
                            let pair = match saved {
                                Some(row) => {
                                    unchanged += 1;
                                    Arc::clone(row)
                                }
                                None => {
                                    recomputed += 1;
                                    Arc::new(AnchorPair::build_for_cell(
                                        program,
                                        grid,
                                        Arc::downgrade(cell),
                                        book,
                                    ))
                                }
                            };
                            let (quotes, valid_until) = pair.quotes_at(
                                now,
                                &start,
                                &period_end,
                                &effective_end,
                                &per_second,
                            );
                            match valid_until {
                                Some(until) => {
                                    state
                                        .boundary_markets
                                        .entry(super::credal::OrderedQ(until))
                                        .or_default()
                                        .insert(market.clone());
                                }
                                None => {
                                    state.tail_markets.insert(market.clone());
                                    state
                                        .boundary_markets
                                        .entry(super::credal::OrderedQ(effective_end))
                                        .or_default()
                                        .insert(market.clone());
                                }
                            }
                            index.anchors.insert(key, pair);
                            for (buy, quote) in quotes {
                                new_keys.insert((cell.origin.clone(), buy));
                                state.anchors.merge_quote(&cell.origin, &market, buy, quote);
                            }
                        }
                    }
                    if !new_keys.is_empty() {
                        state.market_keys.insert(market, new_keys);
                    }
                }
                if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                    eprintln!("anchor_pairs {}", serde_json::json!({
                        "incremental": true, "dirty_markets": dirty_count, "cut": snapshot.cut,
                        "program_markets": self.of_market.len(), "recomputed": recomputed,
                        "unchanged": unchanged,
                    }));
                }
                return state.anchors.clone();
            }
        }

        let days = DayCache::for_programs(&self.programs, now);
        let mut boundary_markets: BTreeMap<super::credal::OrderedQ<Q>, BTreeSet<Key>> =
            BTreeMap::new();
        for program in self.programs.values() {
            if let Some(start) = program.next_activation_after(now) {
                boundary_markets
                    .entry(super::credal::OrderedQ(start))
                    .or_default()
                    .insert(program.market.clone());
            }
        }
        let mut future_markets: BTreeSet<(u64, Key)> = BTreeSet::new();
        for (ns, market) in books.future_full(issued_ns) {
            if self.of_market.contains_key(market) {
                future_markets.insert((ns, market.clone()));
            }
        }
        // Preserve market-slot order through parallel reads. Account and
        // venue terms can revise the grid without any book publication.
        let mut visited = 0usize;
        let mut markets: Vec<_> = books
            .current_full(issued_ns)
            .filter_map(|(market, slot)| {
                visited += 1;
                self.of_market.get(market).map(|ids| (market, ids, slot))
            })
            .collect();
        markets.sort_unstable_by_key(|&(market, _, slot)| (market, slot));
        let prior = &index.anchors;
        let build = |chunk: &[(&Key, &Vec<Key>, usize)], _: &mut ()| {
            let mut rows = Vec::new();
            for &(market, ids, slot) in chunk {
                let Some(cell) = books.cell_at(slot) else { continue };
                let book = cell.book.as_ref().expect("eligible full book");
                let grid = std::cell::OnceCell::new();
                for id in ids {
                    let Some(program) = self.programs.get(id) else { continue };
                    let Some((start, period_end, effective_end)) =
                        program.window_at_cached(now, &days)
                    else {
                        continue;
                    };
                    let key = (slot, id.clone());
                    let Some(grid) =
                        grid.get_or_init(|| snapshot.grid(&(cell.origin.clone(), market.clone())))
                    else {
                        rows.push((
                            market.clone(),
                            program.asset.clone(),
                            key,
                            Some(effective_end),
                            None,
                        ));
                        continue;
                    };
                    let saved = prior.get(&key).filter(|old| {
                        old.program == *program
                            && old.grid == *grid
                            && (old
                                .cell
                                .upgrade()
                                .is_some_and(|prior_cell| Arc::ptr_eq(&prior_cell, cell))
                                || (old.bids == book.bids && old.asks == book.asks))
                    });
                    let pair = match saved {
                        Some(row) => Arc::clone(row),
                        None => Arc::new(AnchorPair::build_for_cell(
                            program,
                            grid,
                            Arc::downgrade(cell),
                            book,
                        )),
                    };
                    let (quotes, valid_until) =
                        pair.quotes_at(now, &start, &period_end, &effective_end, &per_second);
                    let boundary = match valid_until {
                        Some(until) => (Some(until), false),
                        None => (Some(effective_end), true),
                    };
                    rows.push((
                        market.clone(),
                        program.asset.clone(),
                        key,
                        boundary.0,
                        Some((pair, quotes, saved.is_some(), boundary.1)),
                    ));
                }
            }
            rows
        };
        let batches = pricing::ordered("anchors", &markets, build);
        let mut next = BTreeMap::new();
        let mut anchors = Anchors::default();
        let mut market_keys: BTreeMap<Key, BTreeSet<(String, bool)>> = BTreeMap::new();
        let mut tail_markets: BTreeSet<Key> = BTreeSet::new();
        let mut unchanged = 0;
        for (market, asset, key, boundary, row) in batches.into_iter().flatten() {
            if let Some(b) = boundary {
                boundary_markets
                    .entry(super::credal::OrderedQ(b))
                    .or_default()
                    .insert(market.clone());
            }
            anchors.insert_asset(market.clone(), asset);
            let Some((pair, quotes, reused, in_tail)) = row else { continue };
            unchanged += usize::from(reused);
            if in_tail {
                tail_markets.insert(market.clone());
            }
            let Some(origin) = books.cell_at(key.0).map(|cell| &cell.origin) else { continue };
            next.insert(key, pair);
            for (buy, quote) in quotes {
                market_keys
                    .entry(market.clone())
                    .or_default()
                    .insert((origin.clone(), buy));
                anchors.merge_quote(origin, &market, buy, quote);
            }
        }
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("anchor_pairs {}", serde_json::json!({
                "incremental": false, "books_visited": visited,
                "program_markets": self.of_market.len(), "matched_books": markets.len(),
                "cut": snapshot.cut, "visited": next.len(), "invalidated": prior.len() - unchanged,
                "recomputed": next.len() - unchanged, "unchanged": unchanged,
            }));
        }
        index.anchors = next;
        let mut market_cursor = super::observation::revisions::Cursor::default();
        let _ = self.market_revisions.since(&mut market_cursor);
        index.anchor_state = if snapshot.snapshot_id.0 != 0 {
            Some(AnchorState {
                snapshot_id: snapshot.snapshot_id,
                market_cursor,
                at_ns: now.clone(),
                issued_ns,
                boundary_markets,
                future_markets,
                tail_markets,
                market_keys,
                anchors: anchors.clone(),
            })
        } else {
            None
        };
        anchors
    }

    /// Price each eligible resting quote at its actual score and horizon.
    /// Sibling spreads inform conditional retention at the same exposure
    /// duration. Count adverse contact directly on this horizon.
    pub fn laws(
        &self,
        snapshot: &super::menu::PricingSnapshot,
        scoped: &Scoped,
        fills: &super::fills::Fills,
        now: &Q,
        admission: &super::menu::AdmissionDelta,
        index: &mut RewardIndex,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        self.laws_with_contact(snapshot, scoped, now, admission, index, |leg, at| {
            fills.contact(snapshot, leg, at).map(|p| up(p.any))
        })
    }

    /// [`Self::laws`] reading resting-order adverse contact from sealed [`super::fills::FillEvidence`].
    pub fn laws_with_evidence(
        &self,
        snapshot: &super::menu::PricingSnapshot,
        scoped: &Scoped,
        fills: &super::fills::FillEvidence,
        now: &Q,
        admission: &super::menu::AdmissionDelta,
        index: &mut RewardIndex,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        self.laws_with_contact(snapshot, scoped, now, admission, index, |leg, at| {
            fills.contact(leg, at).map(|p| up(p.any))
        })
    }

    fn laws_with_contact(
        &self,
        snapshot: &super::menu::PricingSnapshot,
        scoped: &Scoped,
        now: &Q,
        admission: &super::menu::AdmissionDelta,
        index: &mut RewardIndex,
        contact_of: impl Fn(&super::Leg, view::Stamp) -> Option<Q> + Sync,
    ) -> Result<(CredalSet, BTreeMap<String, u64>), String> {
        let per_second = PosQ::whole(PosMag::from_u64(NS_PER_SECOND).ok_or("ns")?);
        let mut horizons: Vec<(u32, Q, f64)> = Vec::new();
        let mut octave = 0u32;
        while let Some(horizon) = horizon_ns(octave) {
            let seconds = Q::from_u64(horizon).over(Sign::Pos, &per_second);
            // classified(wire_fact): seconds per exposure hour
            let hours = q_f64(&seconds) / 3600.0;
            horizons.push((octave, seconds, hours));
            octave += 1;
        }
        // Scope-local lifetime bounds depth storage. One walk serves
        // all quote prices and sizes on this book, program and tick grid.
        struct QuotedSide {
            depth: Walk,
            scores: std::cell::OnceCell<Q>,
        }
        struct Display<'a> {
            cell: &'a std::sync::Arc<view::market::Cell>,
            book: &'a view::SocketBook,
            levels: std::cell::OnceCell<std::sync::Arc<(view::Ladder, view::Ladder)>>,
            walks: BTreeMap<Key, (PosQ, QuotedSide, QuotedSide)>,
        }
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        let t_jobs_start = profile.then(std::time::Instant::now);
        let jobs = index.jobs(self, scoped, admission).to_vec();
        let jobs_secs = t_jobs_start.map(|t| t.elapsed().as_secs_f64());
        let t_prep_start = profile.then(std::time::Instant::now);
        // Cache local-day bounds once per distinct timezone and pre-compute payout release dates
        // and remaining-window seconds ONLY for programs actually referenced by `jobs` (avoiding
        // scanning 500k+ historical/expired entries in `self.programs` on every cut).
        let mut day_cache = DayCache(Vec::new());
        let mut payout_days: BTreeMap<(super::credal::OrderedQ<Q>, u32), Q> = BTreeMap::new();
        let mut left_by_end: BTreeMap<super::credal::OrderedQ<Q>, Q> = BTreeMap::new();
        let mut seen_listings: std::collections::HashSet<&Key> =
            std::collections::HashSet::with_capacity(jobs.len());
        for (m_idx, alt_indices) in &jobs {
            let menu = &scoped.menus[*m_idx];
            for &a_idx in alt_indices {
                let [leg] = menu.alternatives[a_idx].legs.as_slice() else {
                    continue;
                };
                if !seen_listings.insert(&leg.listing) {
                    continue;
                }
                let Some(ids) = self.of_market.get(&leg.listing) else {
                    continue;
                };
                for id in ids {
                    let Some(program) = self.programs.get(id) else {
                        continue;
                    };
                    if let Period::RecurringLocalDay { tz, .. } = program.period {
                        day_cache.insert_tz(tz, now);
                    }
                    let Some((_, period_end_ns, effective_end_ns)) =
                        program.window_at_cached(now, &day_cache)
                    else {
                        continue;
                    };
                    let end_key = super::credal::OrderedQ(effective_end_ns.clone());
                    if let std::collections::btree_map::Entry::Vacant(slot) =
                        left_by_end.entry(end_key)
                    {
                        slot.insert(effective_end_ns.sub(now).over(Sign::Pos, &per_second));
                    }
                    if let Some(days) = program.payout_business_days {
                        let key = (super::credal::OrderedQ(period_end_ns.clone()), days);
                        if let std::collections::btree_map::Entry::Vacant(slot) =
                            payout_days.entry(key)
                        {
                            let release = super::joint::after_business_days(&period_end_ns, days)?
                                .sub(now)
                                .max(&Q::zero())
                                .over(Sign::Pos, &per_second);
                            slot.insert(release);
                        }
                    }
                }
            }
        }
        type BatchOutcome = Result<(Vec<Law>, BTreeMap<String, u64>, Scoring), String>;
        let prior = &index.scores;
        let same_counts = index.counts.as_ref().is_some_and(|old|
            Arc::ptr_eq(old, &self.kinds) || *old == self.kinds
        );
        let mut job_origins: BTreeSet<String> = BTreeSet::new();
        for (m_idx, alt_indices) in &jobs {
            if let Some(&first_alt) = alt_indices.first() {
                let origin = &scoped.menus[*m_idx].alternatives[first_alt].legs[0].origin;
                if !job_origins.contains(origin) {
                    job_origins.insert(origin.clone());
                }
            }
        }
        let mut profiles: BTreeMap<String, OriginProfiles> = BTreeMap::new();
        let mut profile_changed: BTreeMap<String, [[[u64; SPREAD_BUCKETS]; 2]; 2]> =
            BTreeMap::new();
        for origin in job_origins {
            let mut origin_curves: OriginProfiles = Default::default();
            let mut origin_changed = [[[u64::MAX; SPREAD_BUCKETS]; 2]; 2];
            let prior_origin = index.profiles.get(&origin);
            for buy_idx in 0..2 {
                let buy = buy_idx == 1;
                for tail_idx in 0..2 {
                    let tail_price = tail_idx == 1;
                    for spread_idx in 0..SPREAD_BUCKETS {
                        let spread = bucket_spread(spread_idx);
                        let mut curve = Vec::with_capacity(horizons.len());
                        for (octave, _, hours) in &horizons {
                            let kind = Kind {
                                origin: origin.clone(),
                                buy,
                                octave: *octave,
                                tail_price,
                                spread_tier: spread,
                            };
                            let group = self.retention.get(&kind.cohort());
                            let cohort = match group {
                                Some(group) => group.total,
                                None => Trials::default(),
                            };
                            let (local, windows, fills) = match self.kinds.get(&kind) {
                                Some(count) => {
                                    let local = group
                                        .and_then(|g| g.spreads.get(&kind.spread_tier))
                                        .ok_or("reward window absent from retention index")?;
                                    (*local, count.windows, count.filled)
                                }
                                None => (Trials::default(), 0, 0),
                            };
                            let adverse = up(adverse_contact(kind.tail_price, *hours, windows, fills));
                            let prior = retention_prior(*hours);
                            let retention = down(local.band(cohort.siblings(local, prior)).0);
                            let default_accrued = Q::one().sub(&adverse).mul(&retention);
                            curve.push((adverse, retention, default_accrued));
                        }
                        let mask = if same_counts {
                            0u64
                        } else if let Some(old_origin) = prior_origin {
                            let old_curve = &old_origin[buy_idx][tail_idx][spread_idx];
                            if old_curve.len() == curve.len()
                                && matches!(u32::try_from(curve.len()), Ok(n) if n < u64::BITS)
                            {
                                let mut diff = 0u64;
                                for (h_idx, (old_pt, new_pt)) in
                                    old_curve.iter().zip(&curve).enumerate()
                                {
                                    if old_pt != new_pt {
                                        diff |= 1u64 << h_idx;
                                    }
                                }
                                diff
                            } else {
                                u64::MAX
                            }
                        } else {
                            u64::MAX
                        };
                        origin_changed[buy_idx][tail_idx][spread_idx] = mask;
                        origin_curves[buy_idx][tail_idx][spread_idx] = curve;
                    }
                }
            }
            profiles.insert(origin.clone(), origin_curves);
            profile_changed.insert(origin, origin_changed);
        }
        let score_batch = |batch: &[(usize, Vec<usize>)], _: &mut ()| -> BatchOutcome {
            let mut scoring = Scoring::default();
            let mut laws = Vec::new();
            let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
            let mut refuse = |why: &str| *refusals.entry(why.to_owned()).or_default() += 1;
            for (m_idx, alt_indices) in batch {
                let menu = &scoped.menus[*m_idx];
                let mut displays = BTreeMap::new();
                for &a_idx in alt_indices {
                    let alternative = &menu.alternatives[a_idx];
                    let [leg] = alternative.legs.as_slice() else {
                        continue;
                    };
                    let Some(programs) = self.of_market.get(&leg.listing) else {
                        continue;
                    };
                    let buy = leg.side == Side::Buy;
                    let display = displays.entry((&leg.origin, &leg.listing)).or_insert_with(|| {
                        let name = (leg.origin.clone(), leg.listing.clone());
                        snapshot.index.cell(&name).and_then(|cell| {
                            cell.book.as_ref().map(|book| Display {
                                cell,
                                levels: std::cell::OnceCell::new(),
                                book,
                                walks: BTreeMap::new(),
                            })
                        })
                    });
                    let Some(Display { cell, book, walks, levels }) = display else {
                        refuse("reward: a program's market shows no full book to walk");
                        continue;
                    };
                    // The funded leg already resolved the applicable grid
                    // for its clearing account at this precise decision cut.
                    let Some(venue) = leg.venue() else {
                        refuse("reward: quote has no venue terms");
                        continue;
                    };
                    let tick = venue.terms().price_tick.clone();
                    let order = OrderRef::of(leg);
                    let previous = prior
                        .get(order.origin.as_str())
                        .and_then(|by_listing| by_listing.get(&order.listing))
                        .and_then(|rows| {
                            rows.iter().find(|old| {
                                old.order == order
                                    && old.tick == tick
                                    && (old.cell.upgrade().is_some_and(|prior_cell| {
                                        std::sync::Arc::ptr_eq(&prior_cell, cell)
                                    }) || (old.levels.0 == book.bids && old.levels.1 == book.asks))
                            })
                        });
                    let levels = match previous {
                        Some(old) => Arc::clone(&old.levels),
                        None => Arc::clone(
                            levels.get_or_init(|| Arc::new((book.bids.clone(), book.asks.clone()))),
                        ),
                    };
                    let mut rates = Vec::new();
                    let spread = spread_tier(
                        book.bids.first().as_ref().map(|l| &l.price),
                        book.asks.first().as_ref().map(|l| &l.price),
                        &tick,
                    );
                    let binding = Binding(menu.alternatives.identity(), a_idx);
                    let reserve = if let Some(old) = previous.filter(|old|
                        old.binding.0.ptr_eq(&binding.0) && old.binding.1 == binding.1
                    ) {
                        old.reserve.clone()
                    } else {
                        let mut amount = Q::zero();
                        for p in leg.reserve()? {
                            if p.amount.is_negative() {
                                amount = amount.add(&p.amount.neg());
                            }
                        }
                        amount
                    };
                    // Per program active now where `leg.limit` earns positive score (`m > 0`, covering
                    // both anchor and `#2869` ceil-to-cent reserve-optimal prices): what the whole
                    // quote earns per second at full retention, the seconds left, and its payout lag.
                    let mut active: Vec<(&Program, Q, Q, Option<Q>)> = Vec::new();
                    let mut any_active_program = false;
                    for id in programs {
                        let Some(program) = self.programs.get(id) else {
                            continue;
                        };
                        let Some((start, period_end_ns, effective_end_ns)) =
                            program.window_at_cached(now, &day_cache)
                        else {
                            continue;
                        };
                        any_active_program = true;
                        let period = (start.clone(), period_end_ns.clone());
                        let saved = previous.and_then(|old| old.rates.iter().find(|row| {
                            row.id == *id && *row.program == *program && row.period == period
                        }));
                        let (rate, program_arc) = if let Some(row) = saved {
                            scoring.unchanged += 1;
                            (row.rate.clone(), std::sync::Arc::clone(&row.program))
                        } else {
                            let side = |levels: &view::Ladder| QuotedSide {
                                depth: walk_levels(program, levels.iter()),
                                scores: std::cell::OnceCell::new(),
                            };
                            let score = || (tick.clone(), side(&book.bids), side(&book.asks));
                            let pair = walks.entry(id.clone()).or_insert_with(score);
                            if pair.0 != tick {
                                *pair = score();
                            }
                            let (own, other) = if buy {
                                (&pair.1, &pair.2)
                            } else {
                                (&pair.2, &pair.1)
                            };
                            if own.depth.anchor.is_none() {
                                continue;
                            }
                            if !counts(program, &own.depth, &other.depth) {
                                refuse("reward: the book's snapshot does not count for its program now");
                                continue;
                            }
                            let m = multiplier(program, &tick, buy, &own.depth, &leg.limit);
                            if !m.is_positive() {
                                continue;
                            }
                            let mine = leg.quantity.mul(&m);
                            let scores = own.scores.get_or_init(|| own.depth.scores(program, &tick, buy));
                            let effective = scores.max(&competition_floor(program));
                            if mine.is_zero() && effective.is_zero() {
                                continue;
                            }
                            let pool = program
                                .side_snapshot_for_window(&start, &period_end_ns, &per_second)
                                .over(Sign::Pos, &program.snapshot_seconds);
                            (share_rate(&pool, &mine, &effective)?, std::sync::Arc::new(program.clone()))
                        };
                        scoring.visited += 1;
                        rates.push(QuoteRate { id: id.clone(), program: program_arc, period, rate: rate.clone() });
                        let left = match left_by_end.get(&super::credal::OrderedQ(effective_end_ns.clone())) {
                            Some(cached) => cached.clone(),
                            None => effective_end_ns.sub(now).over(Sign::Pos, &per_second),
                        };
                        let credited = match program.payout_business_days {
                            Some(days) => {
                                let key = (super::credal::OrderedQ(period_end_ns.clone()), days);
                                match payout_days.get(&key) {
                                    Some(release) => Some(release.clone()),
                                    None => Some(
                                        super::joint::after_business_days(&period_end_ns, days)?
                                            .sub(now)
                                            .max(&Q::zero())
                                            .over(Sign::Pos, &per_second),
                                    ),
                                }
                            }
                            None => None,
                        };
                        active.push((program, rate, left, credited));
                    }
                    if active.is_empty() {
                        if any_active_program {
                            refuse("reward: quote earns no program score at its price");
                        }
                        continue;
                    }
                    let tail_price = is_tail_price(&leg.limit, &tick);
                    let buy_idx = usize::from(buy);
                    let tail_idx = usize::from(tail_price);
                    let spread_idx = spread_bucket(spread);
                    let changed_mask = match profile_changed.get(leg.origin.as_str()) {
                        Some(masks) => masks[buy_idx][tail_idx][spread_idx],
                        None => u64::MAX,
                    };
                    let curve = &profiles
                        .get(leg.origin.as_str())
                        .ok_or("reward origin missing precomputed confidence curve")?
                        [buy_idx][tail_idx][spread_idx];
                    let contact = contact_of(leg, menu.at);
                    let same_asset = active
                        .iter()
                        .all(|(p, ..)| p.asset == active[0].0.asset);
                    let retained = previous
                        .filter(|old| {
                            old.contact == contact
                                && old.reserve == reserve
                                && old.retains_with_delta(
                                    &rates,
                                    &active,
                                    changed_mask,
                                    &horizons,
                                    curve,
                                    &contact,
                                    &reserve,
                                )
                        })
                        .map(|old| {
                            let winner = old.winner.clone().map(|mut winner| {
                                let mut release: Option<Q> = Some(Q::zero());
                                for &i in &old.winner_programs {
                                    release = match (release, &active[i].3) {
                                        (Some(a), Some(b)) => Some(a.max(b)),
                                        (None, _) | (_, None) => None,
                                    };
                                }
                                winner.release = release;
                                winner
                            });
                            (winner, old.winner_octave, old.winner_programs.clone())
                        });
                    let retained_hit = retained.is_some();
                    let (best, winner_octave, winner_programs) = if let Some(retained) = retained {
                        scoring.retained += 1;
                        retained
                    } else {
                        scoring.searches += 1;
                        let mut best: Option<Horizon> = None;
                        let mut winner_octave: Option<usize> = None;
                        let mut winner_programs: Vec<usize> = Vec::new();
                        if let [(program, rate, left, credited)] = active.as_slice() {
                            // Single-program fast path: compare horizons by borrowed references
                            // without cloning multi-thousand-digit `rate` or calling `Q::zero().add(rate)`.
                            let mut winner: Option<(usize, Option<Q>)> = None;
                            for (h_idx, (_, seconds, _)) in horizons.iter().enumerate() {
                                if left.compare(seconds) == Cmp::Less {
                                    break;
                                }
                                let (adverse, retention, default_accrued) = &curve[h_idx];
                                let custom_accrued;
                                let (fill_most, accrued) = match &contact {
                                    Some(bound) if bound.compare(adverse) == Cmp::Greater => {
                                        custom_accrued = Some(Q::one().sub(bound).mul(retention));
                                        (bound, custom_accrued.as_ref().expect("custom accrued"))
                                    }
                                    Some(_) | None => {
                                        custom_accrued = None;
                                        (adverse, default_accrued)
                                    }
                                };
                                if !clears_minimum(rate, accrued, left, &program.minimum_payout) {
                                    continue;
                                }
                                let beats = match &winner {
                                    None => true,
                                    Some((b_idx, b_custom)) => {
                                        let (b_adv, _, b_def) = &curve[*b_idx];
                                        let b_fill = match (b_custom.is_some(), &contact) {
                                            (true, Some(bound)) => bound,
                                            (true, None) | (false, Some(_)) | (false, None) => b_adv,
                                        };
                                        let b_acc = match b_custom {
                                            Some(acc) => acc,
                                            None => b_def,
                                        };
                                        Horizon::compare_parts(
                                            rate,
                                            accrued,
                                            seconds,
                                            fill_most,
                                            rate,
                                            b_acc,
                                            &horizons[*b_idx].1,
                                            b_fill,
                                            &reserve,
                                        ) == Cmp::Greater
                                    }
                                };
                                if beats {
                                    winner = Some((h_idx, custom_accrued));
                                }
                            }
                            if let Some((w_idx, w_custom)) = winner {
                                let (w_adv, _, w_def) = &curve[w_idx];
                                let (w_fill, w_acc) = match (w_custom, &contact) {
                                    (Some(acc), Some(bound)) => (bound.clone(), acc),
                                    (Some(acc), None) => (w_adv.clone(), acc),
                                    (None, _) => (w_adv.clone(), w_def.clone()),
                                };
                                winner_octave = Some(w_idx);
                                winner_programs.push(0);
                                best = Some(Horizon {
                                    rate: rate.clone(),
                                    lower: w_acc,
                                    seconds: horizons[w_idx].1.clone(),
                                    fill: w_fill,
                                    asset: program.asset.clone(),
                                    release: credited.clone(),
                                });
                            }
                        } else {
                            // Multi-program fast path: memoize `(total_rate, asset_idx, release)` per
                            // distinct qualifying subset across the 14 octaves so multi-thousand-digit
                            // `PosQ` addition runs at most once per subset instead of once per octave.
                            let mut subset_cache: Vec<(Vec<usize>, Q, usize, Option<Q>)> = Vec::new();
                            let mut qual: Vec<usize> = Vec::with_capacity(active.len());
                            let mut winner: Option<(usize, usize, Option<Q>)> = None;
                            for (h_idx, (_, seconds, _)) in horizons.iter().enumerate() {
                                if active
                                    .iter()
                                    .all(|(_, _, left, _)| left.compare(seconds) == Cmp::Less)
                                {
                                    break;
                                }
                                let (adverse, retention, default_accrued) = &curve[h_idx];
                                // Any contact depletes retained credit. The same
                                // public flow that can fill a passive quote must also
                                // widen its adverse execution envelope.
                                let custom_accrued;
                                let (fill_most, accrued) = match &contact {
                                    Some(bound) if bound.compare(adverse) == Cmp::Greater => {
                                        custom_accrued = Some(Q::one().sub(bound).mul(retention));
                                        (bound, custom_accrued.as_ref().expect("custom accrued"))
                                    }
                                    Some(_) | None => {
                                        custom_accrued = None;
                                        (adverse, default_accrued)
                                    }
                                };
                                qual.clear();
                                let mut first_asset_idx: Option<usize> = None;
                                for (i, (program, rate, left, _)) in active.iter().enumerate() {
                                    if left.compare(seconds) == Cmp::Less {
                                        continue;
                                    }
                                    if !clears_minimum(rate, accrued, left, &program.minimum_payout) {
                                        continue;
                                    }
                                    match first_asset_idx {
                                        Some(first) if active[first].0.asset != program.asset => continue,
                                        Some(_) => {}
                                        None => first_asset_idx = Some(i),
                                    }
                                    qual.push(i);
                                }
                                let Some(asset_idx) = first_asset_idx else {
                                    continue;
                                };
                                let cache_idx = match subset_cache
                                    .iter()
                                    .position(|(k, ..)| k.as_slice() == qual.as_slice())
                                {
                                    Some(idx) => idx,
                                    None => {
                                        let mut total_rate = active[qual[0]].1.clone();
                                        for &i in &qual[1..] {
                                            total_rate = total_rate.add(&active[i].1);
                                        }
                                        let mut release: Option<Q> = Some(Q::zero());
                                        for &i in &qual {
                                            release = match (release, &active[i].3) {
                                                (Some(a), Some(b)) => Some(a.max(b)),
                                                (None, _) | (_, None) => None,
                                            };
                                        }
                                        subset_cache.push((qual.clone(), total_rate, asset_idx, release));
                                        subset_cache.len() - 1
                                    }
                                };
                                let total_rate = &subset_cache[cache_idx].1;
                                let beats = match &winner {
                                    None => true,
                                    Some((b_idx, b_cache, b_custom)) => {
                                        let (b_adv, _, b_def) = &curve[*b_idx];
                                        let b_fill = match (b_custom.is_some(), &contact) {
                                            (true, Some(bound)) => bound,
                                            (true, None) | (false, Some(_)) | (false, None) => b_adv,
                                        };
                                        let b_acc = match b_custom {
                                            Some(acc) => acc,
                                            None => b_def,
                                        };
                                        Horizon::compare_parts(
                                            total_rate,
                                            accrued,
                                            seconds,
                                            fill_most,
                                            &subset_cache[*b_cache].1,
                                            b_acc,
                                            &horizons[*b_idx].1,
                                            b_fill,
                                            &reserve,
                                        ) == Cmp::Greater
                                    }
                                };
                                if beats {
                                    winner = Some((h_idx, cache_idx, custom_accrued));
                                }
                            }
                            if let Some((w_idx, w_cache, w_custom)) = winner {
                                let (w_adv, _, w_def) = &curve[w_idx];
                                let (w_fill, w_acc) = match (w_custom, &contact) {
                                    (Some(acc), Some(bound)) => (bound.clone(), acc),
                                    (Some(acc), None) => (w_adv.clone(), acc),
                                    (None, _) => (w_adv.clone(), w_def.clone()),
                                };
                                let (w_qual, w_rate, w_asset_idx, w_release) =
                                    subset_cache.swap_remove(w_cache);
                                winner_octave = Some(w_idx);
                                winner_programs = w_qual;
                                best = Some(Horizon {
                                    rate: w_rate,
                                    lower: w_acc,
                                    seconds: horizons[w_idx].1.clone(),
                                    fill: w_fill,
                                    asset: active[w_asset_idx].0.asset.clone(),
                                    release: w_release,
                                });
                            }
                        }
                        (best, winner_octave, winner_programs)
                    };
                    let payout = best.as_ref().map(|winner| {
                        let saved = previous.and_then(|old| old.payout.as_ref())
                            .filter(|(rate, seconds, _)| rate == &winner.rate && seconds == &winner.seconds);
                        let amount = match saved {
                            Some((_, _, q)) => q.clone(),
                            None => winner.rate.mul(&winner.seconds),
                        };
                        (winner.rate.clone(), winner.seconds.clone(), amount)
                    });
                    // When the quote retained its exact prior winner and cell pointer, keep the
                    // prior `Arc<Scored>` untouched (`prior.lefts >= new_lefts` remains valid for
                    // future monotone retention checks, and release was already refreshed on `best`).
                    if let Some(old) = previous.filter(|old| {
                        retained_hit
                            && changed_mask == 0
                            && old.binding.0.ptr_eq(&binding.0)
                            && old.binding.1 == binding.1
                            && old.cell.upgrade().is_some_and(|prior_cell| {
                                std::sync::Arc::ptr_eq(&prior_cell, cell)
                            })
                    }) {
                        scoring.scores.push(std::sync::Arc::clone(old));
                    } else {
                        let lefts = active.into_iter().map(|(_, _, left, _)| left).collect();
                        scoring.scores.push(std::sync::Arc::new(Scored {
                            order: order.clone(),
                            tick,
                            cell: std::sync::Arc::downgrade(cell),
                            levels,
                            rates,
                            payout: payout.clone(),
                            binding,
                            reserve,
                            contact,
                            lefts,
                            same_asset,
                            winner_octave,
                            winner_programs,
                            winner: best.clone(),
                        }));
                    }
                    let Some(best) = best else {
                        refuse("reward: at its bounded rate the period's end is short of the minimum payout");
                        continue;
                    };
                    let fill_most = best.fill;
                    let credit = Accrual {
                        order: order.clone(),
                        asset: best.asset,
                        amount: payout.expect("winning horizon has a payout").2,
                        seconds: best.seconds,
                        release: best.release,
                        lower: best.lower,
                    };
                    if fill_most.compare(&Q::one()) == Cmp::Less {
                        laws.push(Law::Contact {
                            order: Box::new(order.clone()),
                            upper: fill_most,
                        });
                    }
                    if credit.lower.is_positive() && credit.amount.is_positive() {
                        laws.push(Law::Accrual(Box::new(credit)));
                    } else {
                        refuse("reward: its counts bound the accrual by nothing");
                    }
                }
            }
            Ok((laws, refusals, scoring))
        };
        let prep_secs = t_prep_start.map(|t| t.elapsed().as_secs_f64());
        let t_rates_start = profile.then(std::time::Instant::now);
        let results = pricing::ordered("rates", &jobs, score_batch);
        let rates_secs = t_rates_start.map(|t| t.elapsed().as_secs_f64());
        let t_merge_start = profile.then(std::time::Instant::now);
        let mut laws = Vec::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        let mut next: std::collections::HashMap<
            String,
            std::collections::HashMap<Key, Vec<std::sync::Arc<Scored>>>,
        > = std::collections::HashMap::with_capacity(prior.len());
        let mut visited = 0;
        let mut unchanged = 0;
        let mut searches = 0;
        let mut retained = 0;
        for chunk in results {
            let (chunk_laws, chunk_refusals, scoring) = chunk?;
            laws.extend(chunk_laws);
            for (reason, count) in chunk_refusals {
                *refusals.entry(reason).or_default() += count;
            }
            searches += scoring.searches;
            retained += scoring.retained;
            visited += scoring.visited;
            unchanged += scoring.unchanged;
            for row in scoring.scores {
                let by_listing = match next.get_mut(row.order.origin.as_str()) {
                    Some(map) => map,
                    None => next.entry(row.order.origin.clone()).or_default(),
                };
                match by_listing.get_mut(&row.order.listing) {
                    Some(rows) => rows.push(row),
                    None => {
                        by_listing.insert(row.order.listing.clone(), vec![row]);
                    }
                }
            }
        }
        if profile {
            let merge_secs = t_merge_start.map(|t| t.elapsed().as_secs_f64());
            let previous = prior
                .values()
                .flat_map(|by_listing| by_listing.values())
                .flatten()
                .map(|row| row.rates.len())
                .sum::<usize>();
            eprintln!("reward_rates {}", serde_json::json!({
                "searched_horizons": searches, "retained_horizons": retained,
                "cut": scoped.cut, "visited": visited, "invalidated": previous - unchanged,
                "recomputed": visited - unchanged, "unchanged": unchanged,
                "jobs_s": jobs_secs, "prep_s": prep_secs, "rates_s": rates_secs, "merge_s": merge_secs,
            }));
        }
        index.retained_searches = retained;
        index.counts = Some(Arc::clone(&self.kinds));
        index.profiles = profiles;
        index.scores = next;
        Ok((CredalSet { laws }, refusals))
    }
}

#[cfg(test)]
mod tests {
    //! The scoring walk held to the venues' own worked examples (Polymarket US's Liquidity
    //! Incentive Program page and Kalshi's, archived under rows/evidence/sources), and the
    //! counted retention of a followed quote.
    use super::*;
    use exact::name::{Agreement, Asset, Scoped as Name};

    fn q(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap())
    }
    fn level(price: Q, qty: u64) -> BookLevel {
        BookLevel {
            price,
            qty: Q::from_u64(qty),
        }
    }
    fn cent() -> PosQ {
        positive(&q(1, 100)).unwrap()
    }
    fn market() -> Key {
        scoped_key(Agreement::of(Name::of(b"control market", b"m")).id())
    }
    /// A program of `reward` dollars over `seconds` from the epoch's first second.
    fn program(
        target: u64,
        discount: Q,
        anchor_share: Q,
        both_sides: bool,
        max_spread: Option<Q>,
    ) -> Program {
        Program {
            market: market(),
            reward: Q::from_u64(100),
            asset: scoped_key(Asset::of(Name::of(b"asset", b"USD")).id()),
            period: Period::Fixed {
                start: view::terms::utc_from_wall_ns(NS_PER_SECOND),
                end: view::terms::utc_from_wall_ns(10_001 * NS_PER_SECOND),
                until: None,
            },
            target: Q::from_u64(target),
            discount,
            max_spread,
            snapshot_seconds: PosQ::one(),
            anchor_share,
            both_sides,
            side_share: q(1, 2),
            whole_level: true,
            minimum_payout: Q::one(),
            payout_business_days: None,
        }
    }

    #[test]
    fn a_discount_of_three_tenths_scores_each_tick_behind_the_best_as_the_page_works_it() {
        let p = program(4000, q(3, 10), Q::zero(), false, None);
        let bids = [
            level(q(50, 100), 1000),
            level(q(49, 100), 1000),
            level(q(48, 100), 1000),
            level(q(47, 100), 1000),
        ];
        let side = walk(&p, &bids);
        // 1,000 + 300 + 90 + 27.
        assert!(side.scores(&p, &cent(), true) == Q::from_u64(1417));
        assert!(
            side.reaches && side.adjusted == Some(q(47, 100)) && side.anchor == Some(q(50, 100))
        );
        assert!(multiplier(&p, &cent(), true, &side, &q(50, 100)) == Q::one());
        assert!(multiplier(&p, &cent(), true, &side, &q(49, 100)) == q(3, 10));
        // Offers are walked upward from the best the same way.
        let asks = [level(q(51, 100), 1000), level(q(53, 100), 3000)];
        let offered = walk(&p, &asks);
        assert!(offered.scores(&p, &cent(), false) == Q::from_u64(1000).add(&Q::from_u64(3000).mul(&q(9, 100))));
    }

    #[test]
    fn a_best_level_past_the_target_leaves_the_second_level_no_score() {
        let p = program(20_000, q(3, 10), Q::zero(), false, None);
        let bids = [level(q(50, 100), 25_000), level(q(49, 100), 500)];
        let side = walk(&p, &bids);
        assert!(side.scores(&p, &cent(), true) == Q::from_u64(25_000) && side.adjusted == Some(q(50, 100)));
        assert!(multiplier(&p, &cent(), true, &side, &q(49, 100)).is_zero());
        // Joining the best level scores where the level scores whole, and not where the desk's
        // order is taken as last behind a level already at target.
        assert!(multiplier(&p, &cent(), true, &side, &q(50, 100)) == Q::one());
        let last = Program {
            whole_level: false,
            ..p
        };
        assert!(multiplier(&last, &cent(), true, &side, &q(50, 100)).is_zero());
    }

    #[test]
    fn a_max_spread_counts_a_snapshot_by_the_two_size_adjusted_prices() {
        let p = program(1000, q(3, 10), Q::zero(), false, Some(q(35, 1000)));
        let side = |levels: &[BookLevel]| walk(&p, levels);
        let bid = side(&[level(q(49, 100), 1000)]);
        assert!(counts(&p, &bid, &side(&[level(q(51, 100), 1000)])));
        // Offers reaching the target only by 57 cents: 8 cents apart, more than twice 3.5.
        assert!(!counts(
            &p,
            &bid,
            &side(&[level(q(51, 100), 400), level(q(57, 100), 600)])
        ));
        // Exactly on the limit still counts; a side short of target counts for neither.
        let low = side(&[level(q(47, 100), 1000)]);
        assert!(counts(&p, &low, &side(&[level(q(54, 100), 1000)])));
        assert!(!counts(&p, &bid, &side(&[level(q(51, 100), 999)])));
    }

    #[test]
    fn an_anchor_at_a_fifth_of_the_target_is_not_set_by_a_small_order_at_the_top() {
        let p = program(1000, q(1, 2), q(1, 5), true, None);
        let bids = [
            level(q(60, 100), 10),
            level(q(58, 100), 300),
            level(q(57, 100), 800),
        ];
        let side = walk(&p, &bids);
        assert!(side.anchor == Some(q(58, 100)));
        // At or better than the anchor in full, one tick behind at the discount.
        assert!(side.scores(&p, &cent(), true) == Q::from_u64(710));
        assert!(multiplier(&p, &cent(), true, &side, &q(60, 100)) == Q::one());
        assert!(multiplier(&p, &cent(), true, &side, &q(57, 100)) == q(1, 2));
        // Both sides must reach the target for the snapshot to count.
        let short = walk(&p, &[level(q(62, 100), 999)]);
        let full = walk(&p, &[level(q(62, 100), 1000)]);
        assert!(!counts(&p, &side, &short) && counts(&p, &side, &full));
    }

    #[test]
    fn a_fifth_of_the_scores_over_eight_tenths_of_the_snapshots_pays_sixteen_of_a_hundred() {
        // Kalshi's example: $100, 10,000 snapshots, 8,000 counted, a 20% share of the period's
        // score. Each counted snapshot is worth 2 across both sides, so the share is 3,200
        // side-snapshots.
        let p = program(1000, q(1, 2), q(1, 5), true, None);
        let at = Q::from_u64(2 * NS_PER_SECOND);
        assert!(p.side_snapshot_at(&at) == q(1, 200));
        assert!(p.side_snapshot_at(&at).mul(&Q::from_u64(3200)) == Q::from_u64(16));
    }

    fn recorded_book() -> (Vec<BookLevel>, Vec<BookLevel>) {
        use intake::forecast::number;
        use serde_json::Value;

        let recorded: Value = serde_json::from_slice(include_bytes!(
            "../../../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json"
        )).unwrap();
        let book = &recorded["payload"]["marketData"];
        let levels = |side: &str| -> Vec<BookLevel> {
            book[side].as_array().unwrap().iter().map(|row| BookLevel {
                price: number(row["px"]["value"].as_str().unwrap()).unwrap(),
                qty: number(row["qty"].as_str().unwrap()).unwrap(),
            }).collect()
        };
        (levels("bids"), levels("offers"))
    }

    #[test]
    fn recorded_anchors_reapply_the_remaining_pool_and_payout_boundary() {
        let (bids, asks) = recorded_book();
        let mut view = Folded::default();
        let listing = Agreement::of(Name::of(&market().0, &market().1));
        let origin = "polymarket-us";
        view.market.snapshot(origin, 1, &listing, exact::schema::BookExtent::Full,
            &bids, &asks, None, view::OriginState { epoch: 0, in_maintenance: false },
            false, None, 1, view::Stamp { wall_ns: 1, monotonic_ns: 1 }, None);
        let book = view.market.book(origin, &listing).unwrap();
        let program = program(4000, q(3, 10), q(1, 5), false, None);
        let pair = AnchorPair::build(&program, &(cent(), None), book);
        assert_eq!(pair.quotes.len(), 2);
        for (_, quote) in &pair.quotes {
            let base = quote.knee_size.as_ref().unwrap();
            for pool in [q(1, 2), Q::one(), q(3, 2), q(2, 1), q(3, 1)] {
                let expected = positive(&pool.sub(&program.minimum_payout)).and_then(|excess| {
                    let floor = base.mul(&program.minimum_payout).over(Sign::Pos, &excess);
                    let size = base.max(&floor).min(&program.target);
                    size.is_positive().then_some(size)
                });
                assert!(pair.knee(quote, &pool) == expected);
            }
        }
    }

    #[test]
    fn recorded_rates_give_the_same_payout_boundaries_and_horizon_order_as_reduced_amounts() {
        let (bids, asks) = recorded_book();
        for (buy, levels) in [(true, bids), (false, asks)] {
            let p = program(4000, q(3, 10), q(1, 5), false, None);
            let scores = walk(&p, &levels).scores(&p, &cent(), buy);
            let mine = &levels[0].qty;
            let rate = p.side_snapshot_at(&Q::from_u64(2 * NS_PER_SECOND))
                .mul(&mine.over(Sign::Pos, &positive(&scores.add(mine)).unwrap()));
            assert!(rate.is_positive());
            let pool = p.side_snapshot_at(&Q::from_u64(2 * NS_PER_SECOND));
            assert!(share_rate(&pool, mine, &scores).unwrap() == rate);
            assert!(share_rate(&pool, mine, &Q::zero()).unwrap() == pool);
            let reserve = mine.mul(&levels[0].price);
            let mut cases = Vec::new();
            for (lower, fill, seconds) in [
                (Q::zero(), Q::one(), Q::one()),
                (q(1, 2), q(1, 3), Q::from_u64(2)),
                (q(1, 4), q(1, 3), Q::from_u64(4)),
                (Q::one(), Q::zero(), Q::from_u64(8)),
            ] {
                let amount = rate.mul(&seconds);
                let payout = lower.mul(&amount);
                for minimum in [&Q::zero(), &payout, &p.minimum_payout] {
                    assert!(sign_of_sum([
                        (Sign::Pos, &[&rate, &lower, &seconds]),
                        (Sign::Neg, &[minimum]),
                    ]) == payout.compare(minimum));
                }
                for extra in [Q::zero(), q(1, 11)] {
                    let full = amount.add(&extra.mul(&seconds));
                    let value = lower.mul(&full).sub(&fill.mul(&reserve));
                    let candidate = Horizon {
                        rate: rate.add(&extra),
                        lower: lower.clone(),
                        fill: fill.clone(),
                        seconds: seconds.clone(),
                        asset: p.asset.clone(),
                        release: None,
                    };
                    assert!(candidate.rate.mul(&seconds) == full);
                    cases.push((candidate, value));
                }
            }
            for (a, left) in &cases {
                for (b, right) in &cases {
                    assert!(a.compare(b, &reserve) == left.compare(right));
                }
            }
        }
    }

    #[test]
    fn discounting_by_tick_gaps_matches_each_recorded_level_weighted_separately() {
        let (bids, asks) = recorded_book();
        for (buy, levels) in [(true, bids), (false, asks)] {
            for discount in [Q::zero(), q(3, 10), Q::one()] {
                let p = program(4000, discount, q(1, 5), false, None);
                let side = walk(&p, &levels);
                let anchor = side.anchor.as_ref().unwrap();
                let mut size = Q::zero();
                let mut expected = Q::zero();
                for level in &levels {
                    let ticks = ticks_behind(buy, anchor, &level.price, &cent(), false).unwrap();
                    let mut weighted = level.qty.clone();
                    for _ in 0..ticks {
                        weighted = weighted.mul(&p.discount);
                    }
                    expected = expected.add(&weighted);
                    size = size.add(&level.qty);
                    if size.compare(&p.target) != Cmp::Less {
                        break;
                    }
                }
                assert!(side.scores(&p, &cent(), buy) == expected);
            }
        }
    }

    #[test]
    fn target_boundary_matches_the_size_ahead_on_both_recorded_ladders() {
        let (bids, asks) = recorded_book();
        for (buy, levels) in [(true, bids), (false, asks)] {
            for whole_level in [true, false] {
                let mut p = program(1000, q(3, 10), q(1, 5), false, None);
                p.whole_level = whole_level;
                let side = walk(&p, &levels);
                assert!(side.adjusted.as_ref() == Some(&levels[1].price));
                let mut ahead = Q::zero();
                for level in &levels {
                    let through = ahead.add(&level.qty);
                    let queued = if whole_level { &ahead } else { &through };
                    let m = multiplier(&p, &cent(), buy, &side, &level.price);
                    assert_eq!(m.is_positive(), queued.compare(&p.target) == Cmp::Less);
                    ahead = through;
                }
            }
        }
    }

    /// The Coinbase snapshots and trade prints are recorded. Their interleaving,
    /// the seconds on the test clock and the incentive are controlled inputs.
    #[test]
    fn booked_then_traded_then_withdrawn_survives_a_single_drain_and_restart() {
        use intake::{book_cells::SocketCells, guards::GuardBook, markets::{Markets, Observed}};
        use std::sync::Arc;
        use tape::shm::cells::Cells;
        let (fold, source) = crate::markout::tests::coinbase_book();
        let origin = "coinbase";
        let listing = fold.view().resolved_listing_by_code(origin, "BTC-USD").unwrap().agreement;
        let mut incentive = program(1, q(3,10), Q::zero(), false, None);
        incentive.market = scoped_key(listing.id());
        incentive.target = q(1, 1000);
        let start = source.stamp.wall_ns;
        incentive.period = Period::Fixed {
            start: view::terms::utc_from_wall_ns(start),
            end: view::terms::utc_from_wall_ns(start + 300 * NS_PER_SECOND),
            until: None,
        };
        let id = scoped_key(Agreement::of(Name::of(b"program", b"depth")).id());
        let mut ordered = Rewards::default();
        ordered.state(id.clone(), incentive);
        let mut batched = ordered.clone();
        let dir = std::env::temp_dir().join(format!("semarb-reward-path-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let ring = dir.join("sample.ring");
        let cells = Arc::new(Cells::create(&ring.with_extension("cells"), 5).unwrap());
        let (guards, _) = GuardBook::new();
        let socket = |stream| SocketCells::of(
            Arc::clone(&cells), intake::declared_codecs().unwrap(), Arc::clone(&guards),
            origin, "ws/advanced", "", stream,
        ).unwrap();
        let mut bids = socket(81);
        let mut prints = socket(82);
        let snapshot = include_bytes!("../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
        let trades: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../rows/evidence/fixtures/coinbase/ws_market_trades_update.json"
        )).unwrap();
        let tape = serde_json::to_vec(&trades["payload"]).unwrap();
        let stamp = |s| tape::clock::Stamp {wall_ns: start + s * NS_PER_SECOND, monotonic_ns: s * NS_PER_SECOND};
        let mut early = Markets::open_oldest(&ring).unwrap();
        let mut later = Markets::open_oldest(&ring).unwrap();
        let mut one_market = view::Market::default();
        let mut all_market = view::Market::default();
        let drain = |reader: &mut Markets, market: &mut view::Market, stats: &mut Rewards| {
            let mut seen = Vec::new();
            reader.overlay(market, |event| {
                stats.market_change(fold.view(), &event);
                match event {
                    Observed::Print { made, .. } => seen.push((made.receipt, 'p')),
                    Observed::Book { made, top, depth, .. } => {
                        assert_eq!(depth.receipt, made.receipt);
                        seen.push((made.receipt, if top.held { 'b' } else { 'x' }));
                    }
                    Observed::Discontinuity { from:0, to:0, .. } => {}
                    Observed::Series(_) | Observed::Origin { .. } | Observed::Ended { .. }
                    | Observed::Lifecycle { .. } | Observed::Discontinuity { .. } =>
                        panic!("unexpected publication"),
                }
            }).unwrap();
            seen
        };
        // Establish a print before opening the experimental quote.
        prints.frame(&tape, 10, stamp(1));
        let mut expected = drain(&mut early, &mut one_market, &mut ordered);
        assert_eq!(expected, [(10,'p'),(10,'p')]);
        bids.frame(snapshot, 11, stamp(2));
        expected.extend(drain(&mut early, &mut one_market, &mut ordered));
        assert!(ordered.open[&id].values().any(|slots| slots.iter().any(Option::is_some)));
        let checkpoint = early.checkpoint().unwrap();
        let mut resumed = ordered.clone();
        let mut restored = one_market.clone();
        prints.frame(&tape, 12, stamp(3));
        expected.extend(drain(&mut early, &mut one_market, &mut ordered));
        bids.frame(snapshot, 13, stamp(4));
        expected.extend(drain(&mut early, &mut one_market, &mut ordered));
        assert!(ordered.kinds.values().any(|count| count.filled > 0));
        bids.close();
        expected.extend(drain(&mut early, &mut one_market, &mut ordered));
        assert!(ordered.open[&id].is_empty(), "withdrawal ends outstanding trials");
        let mut replacement = socket(83);
        replacement.frame(snapshot, 14, stamp(5));
        expected.extend(drain(&mut early, &mut one_market, &mut ordered));
        assert_eq!(expected, [(10,'p'),(10,'p'),(11,'b'),(12,'p'),(12,'p'),(13,'b'),(13,'x'),(14,'b')]);
        assert_eq!(drain(&mut later, &mut all_market, &mut batched), expected);
        let mut from_cut = Markets::resume(&ring, checkpoint).unwrap();
        assert_eq!(drain(&mut from_cut, &mut restored, &mut resumed), expected[3..]);
        for (stats, image) in [(&batched, &all_market), (&resumed, &restored)] {
            assert_eq!(stats.digest(), ordered.digest());
            assert_eq!(image.book(origin, &listing).unwrap().stream_id, 83);
            for windows in stats.open[&id].values() {
                assert!(windows.iter().flatten().all(|w| w.start_ns == stamp(5).monotonic_ns));
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn rereading_a_book_after_a_gap_is_inert_until_the_origin_prints_again() {
        let (bids, asks) = recorded_book();
        let origin = "polymarket-us";
        let id = scoped_key(Agreement::of(Name::of(b"program", b"liquidity")).id());
        let p = program(4000, q(3, 10), Q::zero(), false, None);
        let score = |rewards: &mut Rewards, second: u64| {
            let at = second * NS_PER_SECOND;
            rewards.score(origin, &id, &p, &cent(), &bids, &asks, at, &Q::from_u64(at));
        };
        let mut rewards = Rewards::default();
        rewards.state(id.clone(), p.clone());
        rewards.print(origin, &market(), &bids[0].price, &bids[0].qty, NS_PER_SECOND);
        score(&mut rewards, 1);
        assert!(!rewards.open.is_empty());
        rewards.interrupt();
        let mut fresh = rewards.counts();
        rewards.print("another origin", &market(), &asks[0].price, &asks[0].qty, 3 * NS_PER_SECOND);
        score(&mut rewards, 3);
        assert!(rewards.open.is_empty());
        assert!(rewards.kinds.is_empty());
        for reader in [&mut rewards, &mut fresh] {
            reader.print(origin, &market(), &asks[0].price, &asks[0].qty, 3 * NS_PER_SECOND);
            score(reader, 2);
            assert!(reader.open.is_empty());
            assert!(reader.can_score(origin, 3 * NS_PER_SECOND));
            score(reader, 4);
            score(reader, 5);
        }
        assert!(fresh.kinds.values().any(|count| count.windows != 0));
        assert_eq!(rewards.digest(), fresh.digest());
        let pinned = fresh.counts();
        let digest = pinned.digest();
        score(&mut fresh, 8);
        assert_ne!(fresh.digest(), digest);
        assert_eq!(pinned.digest(), digest);
        for state in [&fresh, &pinned] {
            let mut cold = BTreeMap::<Cohort, Trials>::new();
            for (kind, count) in state.kinds().iter() {
                cold.entry(kind.cohort()).or_default().include(count.retained().unwrap());
            }
            assert_eq!(cold.len(), state.retention.len());
            for (key, expected) in cold {
                let actual = state.retention[&key].total;
                assert_eq!((actual.hits, actual.n), (expected.hits, expected.n));
            }
        }
        let mut invalid = pinned.kinds().clone();
        std::sync::Arc::make_mut(&mut invalid).values_mut().next().unwrap().retained = u128::MAX;
        let before = fresh.digest();
        assert!(fresh.replace_counts(invalid).is_err());
        assert_eq!(fresh.digest(), before);
        fresh.replace_counts(pinned.kinds().clone()).unwrap();
        assert_eq!(fresh.digest(), digest);
        fresh.replace_counts(Default::default()).unwrap();
        assert!(fresh.retention.is_empty());
    }

    #[test]
    fn reward_reuse_matches_cold_through_book_program_size_and_expiry_edits() {
        use crate::outcome::{menu::AdmissionDelta, tests::{decision::one_quote, eth_market}};
        let (fold, listing, _, _, _, ask, bid) = eth_market();
        let mut view = Folded { view: fold.view().clone(), market: Default::default() };
        let mut rewards = Rewards::default();
        let mut maintained = RewardIndex::default();
        let mut program = program(1000, q(1, 2), Q::zero(), false, None);
        program.market = scoped_key(listing.id());
        program.minimum_payout = Q::zero();
        let mut revision = 0;
        for (seconds, depth, reward, lots) in [
            (2, 1000, 100, 10), (3, 1000, 100, 10), (4, 1500, 100, 10),
            (4, 1500, 101, 10), (4, 1500, 101, 20), (10_000, 1500, 101, 20),
            (10_001, 1500, 101, 20),
        ] {
            revision += 1;
            let (scoped, bankroll, leg) = one_quote(lots);
            let wall_ns = seconds * NS_PER_SECOND;
            view.market.snapshot(
                &leg.origin, 1, &listing, exact::schema::BookExtent::Full,
                &[level(bid.clone(), depth)], &[level(ask.clone(), depth)], None,
                view::OriginState { epoch: 0, in_maintenance: false }, false, None, revision,
                view::Stamp { wall_ns, monotonic_ns: wall_ns }, None,
            );
            program.reward = Q::from_u64(reward);
            rewards.state(market(), program.clone());
            let edit = AdmissionDelta {
                parent: Some(revision - 1), revision, len: scoped.menus.len(), changed: [0].into(),
                ..AdmissionDelta::default()
            };
            let stamp = view::Stamp { wall_ns, monotonic_ns: wall_ns };
            let snapshot = crate::outcome::menu::PricingSnapshot::cold(&view, Arc::new(bankroll), stamp).unwrap();
            let evaluate = |index: &mut RewardIndex| rewards.laws(
                &snapshot, &scoped, &Default::default(), &Q::from_u64(wall_ns), &edit, index,
            ).unwrap();
            let mut cold = RewardIndex::default();
            let (left, refusals) = evaluate(&mut maintained);
            let (right, expected) = evaluate(&mut cold);
            assert_eq!(refusals, expected);
            if revision == 2 {
                assert!(maintained.retained_searches > 0);
                assert_eq!(cold.retained_searches, 0);
            }
            assert_eq!(cold.scores.is_empty(), seconds == 10_001);
            assert!(maintained.scores == cold.scores);
            assert_eq!(left.laws.len(), right.laws.len());
            for (a, b) in left.laws.iter().zip(&right.laws) {
                match (a, b) {
                    (Law::Contact { order, upper }, Law::Contact { order: other, upper: bound }) =>
                        assert!(order == other && upper == bound),
                    (Law::Accrual(x), Law::Accrual(y)) => assert!(
                        x.order == y.order && x.asset == y.asset && x.amount == y.amount
                            && x.seconds == y.seconds && x.release == y.release && x.lower == y.lower
                    ),
                    _ => panic!("reward laws diverged"),
                }
            }
        }
    }

    #[test]
    fn reward_candidates_follow_admission_rebinding_forks_and_skipped_cuts() {
        use crate::outcome::{menu::{ActKind, AdmissionDelta}, tests::decision::one_take};
        let (mut scoped, _, leg) = one_take(10);
        let quote = &mut scoped.menus[0].alternatives[1];
        quote.kind = ActKind::PassiveQuote;
        quote.legs[0].mode = intake::admission::LimitMode::GTC;
        let duplicate = quote.clone();
        scoped.menus[0].alternatives.push(duplicate);
        let mut rewards = Rewards::default();
        let mut index = RewardIndex::default();
        let mut check = |rewards: &Rewards, scoped: &Scoped, revision, parent, changed: &[usize], expected| {
            let edit = AdmissionDelta {
                parent, revision, len: scoped.menus.len(), changed: changed.iter().copied().collect(),
                ..AdmissionDelta::default()
            };
            let jobs = index.jobs(rewards, scoped, &edit);
            assert_eq!(jobs, RewardIndex::default().jobs(rewards, scoped, &edit));
            assert_eq!(jobs, expected);
        };
        check(&rewards, &scoped, 1, None, &[0], vec![]);
        let mut p = program(1000, q(1, 2), Q::zero(), false, None);
        p.market = leg.listing;
        rewards.state(market(), p.clone());
        check(&rewards, &scoped, 2, Some(1), &[], vec![(0, vec![1])]);
        let mut sibling = rewards.clone();
        p.market = market();
        rewards.state(market(), p);
        check(&rewards, &scoped, 3, Some(2), &[], vec![]);
        sibling.state(market(), program(500, q(1, 2), Q::zero(), false, None));
        check(&sibling, &scoped, 4, Some(3), &[], vec![]);
        let mut p = program(500, q(1, 2), Q::zero(), false, None);
        p.market = scoped.menus[0].alternatives[1].legs[0].listing.clone();
        sibling.state(market(), p);
        check(&sibling, &scoped, 5, Some(4), &[], vec![(0, vec![1])]);
        scoped.menus[0].alternatives.insert(1, one_take(10).0.menus[0].alternatives[1].clone());
        check(&sibling, &scoped, 6, Some(5), &[0], vec![(0, vec![2])]);
        check(&sibling, &scoped, 8, Some(7), &[], vec![(0, vec![2])]);
        scoped.menus.clear();
        check(&sibling, &scoped, 9, Some(8), &[], vec![]);
    }

    #[test]
    fn reward_candidates_follow_admission_shifts_and_match_cold_on_insert_delete_and_swap() {
        use crate::outcome::{
            menu::{ActKind, AdmissionDelta, SlotShift},
            tests::decision::one_take,
        };
        let make_passive = |price: u64| {
            let (mut scoped, _, leg) = one_take(price);
            let quote = &mut scoped.menus[0].alternatives[1];
            quote.kind = ActKind::PassiveQuote;
            quote.legs[0].mode = intake::admission::LimitMode::GTC;
            (scoped.menus.remove(0), leg.listing)
        };
        let (mut m_unrewarded, _) = make_passive(10);
        m_unrewarded.alternatives[1].legs[0].listing.1.push(b'U');
        let (m_rewarded, rewarded_key) = make_passive(20);
        let (mut m_inserted, _) = make_passive(30);
        m_inserted.alternatives[1].legs[0].listing.1.push(b'I');

        let mut rewards = Rewards::default();
        let mut p = program(1000, q(1, 2), Q::zero(), false, None);
        p.market = rewarded_key;
        rewards.state(market(), p);

        let mut index = RewardIndex::default();
        let mut scoped = one_take(10).0;

        // Cut 1 (initial): [unrewarded, rewarded] -> slot 1 eligible.
        scoped.menus = vec![m_unrewarded, m_rewarded];
        let edit1 = AdmissionDelta {
            parent: None,
            revision: 1,
            len: 2,
            changed: [0, 1].into(),
            ..AdmissionDelta::default()
        };
        let jobs1 = index.jobs(&rewards, &scoped, &edit1);
        assert_eq!(jobs1, vec![(1, vec![1])]);
        assert_eq!(jobs1, RewardIndex::default().jobs(&rewards, &scoped, &edit1));

        // Cut 2 (front insertion): [inserted, unrewarded, rewarded] -> shifts 0..2 -> 1..3, changed = {0}.
        scoped.menus.insert(0, m_inserted);
        let shift_insert = vec![SlotShift { old_start: 0, new_start: 1, len: 2 }];
        let edit2 = AdmissionDelta {
            parent: Some(1),
            revision: 2,
            len: 3,
            changed: [0].into(),
            shifts_by_old: shift_insert.clone(),
            shifts_by_new: shift_insert,
        };
        let jobs2 = index.jobs(&rewards, &scoped, &edit2);
        assert_eq!(jobs2, vec![(2, vec![1])]);
        assert_eq!(jobs2, RewardIndex::default().jobs(&rewards, &scoped, &edit2));

        // Cut 3 (front deletion): [unrewarded, rewarded] -> shifts 1..3 -> 0..2, changed = {}.
        scoped.menus.remove(0);
        let shift_delete = vec![SlotShift { old_start: 1, new_start: 0, len: 2 }];
        let edit3 = AdmissionDelta {
            parent: Some(2),
            revision: 3,
            len: 2,
            changed: Default::default(),
            shifts_by_old: shift_delete.clone(),
            shifts_by_new: shift_delete,
        };
        let jobs3 = index.jobs(&rewards, &scoped, &edit3);
        assert_eq!(jobs3, vec![(1, vec![1])]);
        assert_eq!(jobs3, RewardIndex::default().jobs(&rewards, &scoped, &edit3));

        // Cut 4 (swap): [rewarded, unrewarded] -> 0->1, 1->0, changed = {}.
        scoped.menus.swap(0, 1);
        let edit4 = AdmissionDelta {
            parent: Some(3),
            revision: 4,
            len: 2,
            changed: Default::default(),
            shifts_by_old: vec![
                SlotShift { old_start: 0, new_start: 1, len: 1 },
                SlotShift { old_start: 1, new_start: 0, len: 1 },
            ],
            shifts_by_new: vec![
                SlotShift { old_start: 1, new_start: 0, len: 1 },
                SlotShift { old_start: 0, new_start: 1, len: 1 },
            ],
        };
        let jobs4 = index.jobs(&rewards, &scoped, &edit4);
        assert_eq!(jobs4, vec![(0, vec![1])]);
        assert_eq!(jobs4, RewardIndex::default().jobs(&rewards, &scoped, &edit4));

        // Cut 5 (adversarial retirement at slot 0): stale filter leaves hold-only batch -> empty jobs.
        let hold_only = vec![scoped.menus[0].alternatives[0].clone()].into();
        scoped.menus[0].alternatives = hold_only;
        let edit5 = AdmissionDelta {
            parent: Some(4),
            revision: 5,
            len: 2,
            changed: [0].into(),
            ..AdmissionDelta::default()
        };
        let jobs5 = index.jobs(&rewards, &scoped, &edit5);
        assert!(jobs5.is_empty());
        assert_eq!(jobs5, RewardIndex::default().jobs(&rewards, &scoped, &edit5));
    }

    #[test]
    fn restatement_removes_only_its_own_trials_and_previous_market_binding() {
        let mut rewards = Rewards::default();
        let mut p = program(1000, q(1, 2), Q::zero(), false, None);
        let id = scoped_key(Agreement::of(Name::of(b"program", b"first")).id());
        let other = scoped_key(Agreement::of(Name::of(b"program", b"second")).id());
        let bids = [level(q(50, 100), 1000)];
        let asks = [level(q(52, 100), 1000)];
        let now = Q::from_u64(NS_PER_SECOND);
        rewards.print("control", &market(), &q(51, 100), &Q::zero(), NS_PER_SECOND);
        for key in [&id, &other] {
            rewards.state(key.clone(), p.clone());
            rewards.score("control", key, &p, &cent(), &bids, &asks, NS_PER_SECOND, &now);
        }
        let original = rewards.digest();
        let frozen = rewards.counts();
        rewards.state(id.clone(), p.clone());
        assert!(rewards.program_commitment.get().is_some());
        assert!(std::sync::Arc::ptr_eq(&rewards.programs, &frozen.programs));
        assert!(std::sync::Arc::ptr_eq(&rewards.refused, &frozen.refused));
        assert!(rewards.open.contains_key(&id));
        p.market = scoped_key(Agreement::of(Name::of(b"control market", b"new")).id());
        rewards.state(id.clone(), p.clone());
        assert!(!rewards.open.contains_key(&id));
        assert!(rewards.open.contains_key(&other));
        assert_eq!(rewards.of_market[&market()], vec![other]);
        assert_eq!(rewards.of_market[&p.market], vec![id.clone()]);
        // Persistent CoW trie stays live in O(log N) while keeping `frozen` bit-identical.
        assert!(rewards.program_commitment.get().is_some());
        assert_eq!(frozen.of_market[&market()].len(), 2);
        assert_eq!(frozen.digest(), original);
        assert_eq!(
            rewards.program_commitment.get().expect("incremental trie").root(),
            rewards.build_program_commitment().root()
        );
        p.reward = Q::from_u64(7);
        rewards.state(id, p);
        assert_ne!(rewards.digest(), original);
        assert_eq!(frozen.digest(), original);
        assert_eq!(
            rewards.program_commitment.get().expect("incremental trie").root(),
            rewards.build_program_commitment().root()
        );
    }

    #[test]
    fn incremental_program_commitment_is_order_independent_and_matches_cold_checkpoint_reload() {
        let mut forward = Rewards::default();
        let mut reverse = Rewards::default();
        let mut entries = Vec::new();
        for idx in 0..32u64 {
            let id = scoped_key(
                Agreement::of(Name::of(b"program", format!("p-{idx}").as_bytes())).id(),
            );
            let mut p = program(1000 + idx, q(1, 2), Q::zero(), idx % 2 == 0, None);
            p.market = scoped_key(
                Agreement::of(Name::of(b"market", format!("m-{idx}").as_bytes())).id(),
            );
            entries.push((id, p));
        }
        for (id, p) in &entries {
            forward.state(id.clone(), p.clone());
        }
        for (id, p) in entries.iter().rev() {
            reverse.state(id.clone(), p.clone());
        }
        assert_eq!(forward.digest(), reverse.digest());
        // Mutate one entry in both orders and confirm persistent CoW snapshot isolation.
        let snap = forward.counts();
        let snap_digest = snap.digest();
        let mut edited = entries[7].1.clone();
        edited.reward = Q::from_u64(999_999);
        forward.state(entries[7].0.clone(), edited.clone());
        reverse.state(entries[7].0.clone(), edited);
        assert_eq!(forward.digest(), reverse.digest());
        assert_ne!(forward.digest(), snap_digest);
        assert_eq!(snap.digest(), snap_digest);
        // Simulate Store checkpoint round-trip where `program_commitment` starts uninitialized.
        let mut bytes = Vec::new();
        crate::outcome::observation::checkpoint::Store::save(&forward, &mut bytes).unwrap();
        let reloaded: Rewards =
            crate::outcome::observation::checkpoint::Store::load(&mut bytes.as_slice()).unwrap();
        assert!(reloaded.program_commitment.get().is_none());
        assert_eq!(reloaded.digest(), forward.digest());
        assert!(reloaded.program_commitment.get().is_some());
    }

    #[test]
    fn a_followed_quote_retains_its_share_as_the_others_scores_grow_and_nothing_once_it_may_have_filled(
    ) {
        let p = program(1000, q(1, 2), Q::zero(), false, None);
        let id = scoped_key(Agreement::of(Name::of(b"control program", b"p")).id());
        let mut rewards = Rewards::default();
        rewards.state(id.clone(), p.clone());
        // Nothing is followed before the origin's prints are observed.
        let bids = [level(q(50, 100), 1000)];
        let asks = [level(q(52, 100), 1000)];
        let second = NS_PER_SECOND;
        let t = |k: u64| Q::from_u64(k * second);
        rewards.score("control", &id, &p, &cent(), &bids, &asks, second, &t(1));
        assert!(rewards.open.is_empty());
        rewards.print("control", &market(), &q(51, 100), &Q::zero(), NS_PER_SECOND);
        rewards.score("control", &id, &p, &cent(), &bids, &asks, second, &t(1));
        // A second later the others at the bid have doubled: the quote's share is at least half.
        let doubled = [level(q(50, 100), 2000)];
        rewards.score(
            "control",
            &id,
            &p,
            &cent(),
            &doubled,
            &asks,
            2 * second,
            &t(2),
        );
        let kind = |buy: bool, octave: u32| Kind {
            origin: "control".into(),
            buy,
            octave,
            tail_price: is_tail_price(&q(50, 100), &cent()),
            spread_tier: Some(0),
        };
        let one_second = rewards.kinds.get(&kind(true, 0)).unwrap();
        assert!(
            one_second.windows == 1
                && one_second.filled == 0
                && one_second.retained == u128::from(GRID)
        );
        rewards.score(
            "control",
            &id,
            &p,
            &cent(),
            &doubled,
            &asks,
            3 * second,
            &t(3),
        );
        // The two-second window: a whole second, then a second at one half.
        let two_seconds = rewards.kinds.get(&kind(true, 1)).unwrap();
        assert!(two_seconds.windows == 1 && two_seconds.retained == u128::from(GRID / 4 * 3));
        // A print at the offer may have filled the offers followed since: they retain nothing.
        rewards.print("control", &market(), &q(52, 100), &Q::one(), NS_PER_SECOND);
        rewards.score(
            "control",
            &id,
            &p,
            &cent(),
            &doubled,
            &asks,
            4 * second,
            &t(4),
        );
        let offers: u64 = rewards
            .kinds
            .iter()
            .filter(|(k, _)| !k.buy)
            .map(|(_, c)| c.filled)
            .sum();
        let bids_filled: u64 = rewards
            .kinds
            .iter()
            .filter(|(k, _)| k.buy)
            .map(|(_, c)| c.filled)
            .sum();
        assert!(offers > 0 && bids_filled == 0);
        // Deep 1-10c LIP bids sit in the tail_price tier, isolated from 50c ATM markets.
        assert!(is_tail_price(&q(1, 100), &cent()));
        assert!(is_tail_price(&q(2, 100), &cent()));
        assert!(is_tail_price(&q(10, 100), &cent()));
        assert!(!is_tail_price(&q(50, 100), &cent()));
    }

    fn pmus_spec() -> RestingRewardSpec {
        RestingRewardSpec {
            program_registry: "polymarket-us incentive period".into(),
            applies: ("program_type".into(), "liquidityProgram".into()),
            market: "market".into(),
            asset: "USD".into(),
            reward: ("reward_pool_usd".into(), PosQ::one()),
            start: "start".into(),
            end: "end".into(),
            period_kind: Some("period".into()),
            period_ends: vec![
                (
                    "early".into(),
                    PeriodEnd::BeforeEventStart { seconds: 21_600 },
                ),
                ("day_of".into(), PeriodEnd::BeforeEventStart { seconds: 0 }),
                ("live".into(), PeriodEnd::Settlement),
                (
                    "daily_event".into(),
                    PeriodEnd::LocalMidnight {
                        zone: "America/New_York".into(),
                    },
                ),
                (
                    "daily".into(),
                    PeriodEnd::LocalMidnight {
                        zone: "America/New_York".into(),
                    },
                ),
            ],
            period_starts: vec![
                (
                    "day_of".into(),
                    PeriodStart::BeforeEventStart { seconds: 21_600 },
                ),
                ("live".into(), PeriodStart::BeforeEventStart { seconds: 0 }),
                (
                    "daily_event".into(),
                    PeriodStart::LocalMidnight {
                        zone: "America/New_York".into(),
                    },
                ),
                (
                    "daily".into(),
                    PeriodStart::LocalMidnight {
                        zone: "America/New_York".into(),
                    },
                ),
            ],
            event_start: Some("event_start".into()),
            target_size: "target_size".into(),
            discount_factor: ("discount_factor".into(), PosQ::one()),
            max_spread: Some("max_spread".into()),
            max_reward_per_account: None,
            snapshot_seconds: PosQ::one(),
            anchor_share_of_target: None,
            both_sides: false,
            side_share: Some(positive(&q(1, 2)).unwrap()),
            minimum_payout: PosQ::one(),
            credited_within_business_days: Some(7),
        }
    }

    fn param(name: &[u8], value: ParamValue) -> Param {
        Param {
            quantity: exact::name::Quantity::of(Name::of(b"parameter", name)),
            value,
        }
    }

    fn qty_param(name: &[u8], reg: &[u8], code: &[u8]) -> Param {
        param(
            name,
            ParamValue::Quantity {
                quantity: exact::name::Quantity::of(Name::of(reg, code)),
            },
        )
    }

    fn unix_sec(sec: u64) -> UtcInstant {
        view::terms::utc_from_wall_ns(sec * NS_PER_SECOND)
    }

    fn base_pmus_params(
        market_code: &[u8],
        period_kind: &[u8],
        start_sec: u64,
        event_start_sec: Option<u64>,
    ) -> Vec<Param> {
        let mut params = vec![
            qty_param(
                b"program_type",
                b"polymarket-us incentive program type",
                b"liquidityProgram",
            ),
            qty_param(
                b"period",
                b"polymarket-us incentive period type",
                period_kind,
            ),
            param(
                b"market",
                ParamValue::Agreement {
                    agreement: Agreement::of(Name::of(b"polymarket-us market", market_code)),
                },
            ),
            param(
                b"reward_pool_usd",
                ParamValue::Scalar {
                    value: Q::from_u64(250),
                },
            ),
            param(
                b"target_size",
                ParamValue::Scalar {
                    value: Q::from_u64(500),
                },
            ),
            param(b"discount_factor", ParamValue::Scalar { value: q(3, 10) }),
            param(
                b"start",
                ParamValue::Instant {
                    value: unix_sec(start_sec),
                },
            ),
        ];
        if let Some(ev) = event_start_sec {
            params.push(param(
                b"event_start",
                ParamValue::Instant {
                    value: unix_sec(ev),
                },
            ));
        }
        params
    }

    #[test]
    fn pmus_daily_event_resolves_exact_eastern_midnight_across_standard_and_dst_days() {
        let view = View::default();
        let spec = pmus_spec();
        // Recurring daily pool started 2 months earlier (e.g. Oct 13) MUST still be active on
        // Dec 14, on Mar 8 (spring forward 23h), and on Nov 1 (fall back 25h)!
        let oct_start = 1_760_000_000u64;
        let p = Program::read(
            &view,
            &spec,
            &base_pmus_params(b"m1", b"daily_event", oct_start, None),
        )
        .unwrap()
        .unwrap();
        let at_sec = |s: u64| Q::from_u64(s).mul(&Q::from_u64(NS_PER_SECOND));
        // Before start -> inactive.
        assert!(!p.active(&at_sec(oct_start - 1)));
        // 2026-12-14 16:05:00 UTC -> EST standard 24h day = 86,400 s.
        let dec14 = at_sec(1_797_264_300);
        assert!(p.active(&dec14));
        assert!(p.period_seconds_at(&dec14) == Some(Q::from_u64(86_400)));
        // 2026-03-08 12:00:00 UTC -> US spring-forward day = 82,800 s (23h).
        let mar8 = at_sec(1_772_971_200);
        assert!(p.period_seconds_at(&mar8) == Some(Q::from_u64(82_800)));
        // 2026-11-01 12:00:00 UTC -> US fall-back day = 90,000 s (25h).
        let nov1 = at_sec(1_793_534_400);
        assert!(p.period_seconds_at(&nov1) == Some(Q::from_u64(90_000)));
    }

    #[test]
    fn pmus_early_day_of_unknown_and_missing_side_share_behave_as_declared() {
        let view = View::default();
        let spec = pmus_spec();
        let start = 1_797_224_400u64;
        let event = start + 100_000;
        let early_now = Q::from_u64(start + 100).mul(&Q::from_u64(NS_PER_SECOND));
        let day_of_now = Q::from_u64(event - 10_000).mul(&Q::from_u64(NS_PER_SECOND));
        // early runs from API start until 21,600 s (6h) before event_start.
        let early = Program::read(
            &view,
            &spec,
            &base_pmus_params(b"m1", b"early", start, Some(event)),
        )
        .unwrap()
        .unwrap();
        assert!(early.period_seconds_at(&early_now) == Some(Q::from_u64(100_000 - 21_600)));
        assert!(!early.active(&day_of_now));
        // day_of runs strictly from 6h before event_start until event_start (21,600 s), NOT from API start!
        let day_of = Program::read(
            &view,
            &spec,
            &base_pmus_params(b"m1", b"day_of", start, Some(event)),
        )
        .unwrap()
        .unwrap();
        assert!(
            !day_of.active(&early_now),
            "day_of must not activate days early at API start"
        );
        assert!(day_of.period_seconds_at(&day_of_now) == Some(Q::from_u64(21_600)));
        // Positive control: PMUS `"daily"` API spelling resolves identically to `"daily_event"`
        // (midnight-to-midnight Eastern Time across standard 24h and DST 23h/25h days).
        let daily = Program::read(
            &view,
            &spec,
            &base_pmus_params(b"m1", b"daily", start, None),
        )
        .unwrap()
        .unwrap();
        assert!(daily.active(&early_now));
        assert!(daily.period_seconds_at(&early_now) == Some(Q::from_u64(86_400)));
        // Adversarial control: genuinely unknown period kind is still refused cleanly.
        let unknown = Program::read(
            &view,
            &spec,
            &base_pmus_params(b"m1", b"unknown_period", start, Some(event)),
        );
        assert!(unknown.is_err());
        // Missing side_share is refused cleanly, never silently defaulted.
        let mut no_share = spec.clone();
        no_share.side_share = None;
        let res = Program::read(
            &view,
            &no_share,
            &base_pmus_params(b"m1", b"day_of", start, Some(event)),
        );
        assert!(res.is_err());
    }

    #[test]
    fn live_settlement_program_waits_for_market_close_and_clears_refusal_idempotently() {
        let mut rewards = Rewards::default();
        let spec = pmus_spec();
        rewards.insert_rule(spec.program_registry.as_bytes().to_vec(), spec);
        let prog_ag = Agreement::of(Name::of(b"polymarket-us incentive period", b"m_live/p1"));
        let market_ag = Agreement::of(Name::of(b"polymarket-us market", b"m_live"));
        let start = 1_797_224_400u64;
        let event = start + 3_600;
        let close = start + 7_200;
        let params = base_pmus_params(b"m_live", b"live", start, Some(event));

        // Before market declares close: refused once, even if re-delivered twice.
        let empty = View::default();
        rewards.read(&empty, &prog_ag, &params);
        rewards.read(&empty, &prog_ag, &params);
        assert_eq!(rewards.programs(), 0);
        assert_eq!(rewards.refusal_counts().values().sum::<u64>(), 1);

        // Once market declares its close in the view, retry resolves the program and clears its refusal.
        let mut folded = Folded::default();
        let close_params = vec![Param {
            quantity: exact::name::Quantity::of(Name::of(b"term", b"latest_expiration_time")),
            value: ParamValue::Instant {
                value: unix_sec(close),
            },
        }];
        folded.apply(
            1,
            view::Stamp {
                wall_ns: start * NS_PER_SECOND,
                monotonic_ns: 1,
            },
            &Event::ListingDeclared {
                listing: market_ag.clone(),
                constituting_source: exact::name::Source::of(Name::of(b"source", b"pmus")),
                params: close_params,
                legs: Vec::new(),
            },
        );
        rewards.retry(&folded, &scoped_key(market_ag.id()));
        assert_eq!(rewards.programs(), 1);
        assert!(rewards.refusal_counts().is_empty());
    }

    #[test]
    fn kalshi_ceil_to_cent_reserve_scoring_picks_whole_cent_over_subcent_anchor() {
        // Kalshi fractional terms (#2869): least_fill = 0.01, balance_grid = $0.0001 => reserve
        // quantum = $0.01 while price_tick = $0.001.
        let tick = PosQ::of(PosMag::one(), PosMag::from_u64(1_000).unwrap());
        let cent = PosQ::of(PosMag::one(), PosMag::from_u64(100).unwrap());
        let step_info = (cent, Some(Q::one()));
        let prog = program(100, q(9, 10), q(1, 5), false, None);

        // Case 1: anchor = $0.014 (reserves $0.02), ask = $0.050 => $0.020 reserves the exact same
        // $0.02 with full 1.0 multiplier and better priority (strictly beats $0.014).
        let bids_14 = vec![BookLevel {
            price: q(14, 1_000),
            qty: Q::from_u64(200),
        }];
        let w_14 = walk(&prog, &bids_14);
        let chosen_14 = best_reserve_efficient_price(
            &prog,
            &tick,
            true,
            &w_14,
            w_14.anchor.as_ref().unwrap(),
            Some(&q(50, 1_000)),
            Some(&step_info),
        );
        assert!(
            chosen_14 == q(20, 1_000),
            "sub-cent 0.014 must move up to whole-cent 0.020 at identical $0.02 reserve"
        );

        // Case 2a: anchor = $0.021 with 50 < target (100) ahead, 60 at $0.020, discount = 0.9 =>
        // $0.020 reserves $0.02 (score/reserve = 0.9 / 0.02 = 45 vs 1.0 / 0.03 = 33.3): picks $0.020!
        let bids_21_room = vec![
            BookLevel {
                price: q(21, 1_000),
                qty: Q::from_u64(50),
            },
            BookLevel {
                price: q(20, 1_000),
                qty: Q::from_u64(60),
            },
        ];
        let w_21_room = walk(&prog, &bids_21_room);
        let chosen_21_room = best_reserve_efficient_price(
            &prog,
            &tick,
            true,
            &w_21_room,
            w_21_room.anchor.as_ref().unwrap(),
            Some(&q(50, 1_000)),
            Some(&step_info),
        );
        assert!(
            chosen_21_room == q(20, 1_000),
            "0.021 reserving $0.03 with room under target must step down to whole-cent 0.020 reserving $0.02 (+35% score/dollar)"
        );

        // Case 2b: 200 >= target (100) sitting at $0.021 => $0.020 scores 0 (past target), so
        // $0.030 jumps ahead of the queue at the exact same $0.03 reserve as $0.021!
        let bids_21_full = vec![BookLevel {
            price: q(21, 1_000),
            qty: Q::from_u64(200),
        }];
        let w_21_full = walk(&prog, &bids_21_full);
        let chosen_21_full = best_reserve_efficient_price(
            &prog,
            &tick,
            true,
            &w_21_full,
            w_21_full.anchor.as_ref().unwrap(),
            Some(&q(50, 1_000)),
            Some(&step_info),
        );
        assert!(
            chosen_21_full == q(30, 1_000),
            "when 0.021 is full past target, 0.030 takes priority ahead of queue at identical $0.03 reserve"
        );
    }

    #[test]
    fn sign_of_sum_interval_prescreen_matches_exact_across_huge_rationals_and_ties() {
        // Build a 3,000+ bit discounted rational whose numerator and denominator both exceed f64::MAX
        // (where naive mag_f64(n) / mag_f64(d) would produce NaN).
        let base = q(99, 100);
        let mut huge = Q::one();
        for _ in 0..800 {
            huge = huge.mul(&base);
        }
        let slightly_bigger = huge.mul(&q(10_001, 10_000));
        let slightly_smaller = huge.mul(&q(9_999, 10_000));
        let tiny_eps = {
            let mut e = Q::one();
            let half = q(1, 2);
            for _ in 0..200 {
                e = e.mul(&half);
            }
            e
        };
        let deep_tiny = {
            let mut e = Q::one();
            let half = q(1, 2);
            for _ in 0..1_100 {
                e = e.mul(&half);
            }
            e
        };
        let huge_plus_eps = huge.add(&tiny_eps);
        let huge_minus_eps = huge.sub(&tiny_eps);
        let reserve = q(7, 10);
        let fill_a = q(3, 17);
        let fill_b = q(4, 19);
        let secs = Q::from_u64(64);
        let lower = q(123_456_789, 200_000_000);

        // Positive controls: huge rationals strictly separated are decided by the interval prescreen.
        let sep_pos = [
            (Sign::Pos, &[&slightly_bigger, &lower, &secs][..]),
            (Sign::Neg, &[&huge, &lower, &secs][..]),
        ];
        assert!(sign_of_sum_interval(sep_pos) == Some(Cmp::Greater));
        assert!(sign_of_sum(sep_pos) == sign_of_sum_exact(sep_pos));

        let sep_neg = [
            (Sign::Pos, &[&slightly_smaller, &lower, &secs][..]),
            (Sign::Neg, &[&huge, &lower, &secs][..]),
        ];
        assert!(sign_of_sum_interval(sep_neg) == Some(Cmp::Less));
        assert!(sign_of_sum(sep_neg) == sign_of_sum_exact(sep_neg));

        // Adversarial controls: exact ties and ultra-tiny perturbations (below binary64 precision)
        // fall back cleanly to sign_of_sum_exact and return the exact order.
        let exact_tie = [
            (Sign::Pos, &[&huge, &lower, &secs][..]),
            (Sign::Neg, &[&fill_a, &reserve][..]),
            (Sign::Neg, &[&huge, &lower, &secs][..]),
            (Sign::Pos, &[&fill_a, &reserve][..]),
        ];
        assert!(sign_of_sum_interval(exact_tie).is_none());
        assert!(sign_of_sum(exact_tie) == Cmp::Equal);

        let near_tie_gt = [
            (Sign::Pos, &[&huge_plus_eps, &lower, &secs][..]),
            (Sign::Neg, &[&huge, &lower, &secs][..]),
        ];
        assert!(sign_of_sum_interval(near_tie_gt).is_none());
        assert!(sign_of_sum(near_tie_gt) == Cmp::Greater);
        assert!(sign_of_sum(near_tie_gt) == sign_of_sum_exact(near_tie_gt));

        let near_tie_lt = [
            (Sign::Pos, &[&huge_minus_eps, &lower, &secs][..]),
            (Sign::Neg, &[&huge, &lower, &secs][..]),
        ];
        assert!(sign_of_sum_interval(near_tie_lt).is_none());
        assert!(sign_of_sum(near_tie_lt) == Cmp::Less);
        assert!(sign_of_sum(near_tie_lt) == sign_of_sum_exact(near_tie_lt));

        // Deep delta (< -1000 binary exponent difference) + zero factors + 4-term Horizon comparisons.
        let one = Q::one();
        let zero = Q::zero();
        let deep_terms = [
            (Sign::Pos, &[&one, &secs][..]),
            (Sign::Pos, &[&deep_tiny][..]),
            (Sign::Neg, &[&one, &secs][..]),
        ];
        assert!(sign_of_sum(deep_terms) == Cmp::Greater);
        assert!(sign_of_sum(deep_terms) == sign_of_sum_exact(deep_terms));

        let zeros = [(Sign::Pos, &[&zero, &huge][..]), (Sign::Neg, &[&zero][..])];
        assert!(sign_of_sum_interval(zeros) == Some(Cmp::Equal));
        assert!(sign_of_sum(zeros) == Cmp::Equal);

        let four_term = [
            (Sign::Pos, &[&lower, &slightly_bigger, &secs][..]),
            (Sign::Neg, &[&fill_a, &reserve][..]),
            (Sign::Neg, &[&lower, &huge, &secs][..]),
            (Sign::Pos, &[&fill_b, &reserve][..]),
        ];
        assert!(sign_of_sum(four_term) == sign_of_sum_exact(four_term));
    }

    #[test]
    fn per_profile_retention_survives_unrelated_count_updates_and_invalidates_own_profile() {
        use crate::outcome::{
            menu::AdmissionDelta,
            tests::{decision::one_quote, eth_market},
        };
        let (fold, listing, _, _, _, ask, bid) = eth_market();
        let mut view = Folded { view: fold.view().clone(), market: Default::default() };
        let mut rewards = Rewards::default();
        let mut maintained = RewardIndex::default();
        let mut prog = program(1000, q(1, 2), Q::zero(), false, None);
        prog.market = scoped_key(listing.id());
        prog.minimum_payout = Q::zero();
        rewards.state(market(), prog);

        let (scoped, bankroll, leg) = one_quote(10);
        let bankroll = Arc::new(bankroll);
        let quote_buy = leg.side == Side::Buy;
        let wall1 = 2 * NS_PER_SECOND;
        view.market.snapshot(
            &leg.origin, 1, &listing, exact::schema::BookExtent::Full,
            &[level(bid.clone(), 1000)], &[level(ask.clone(), 1000)], None,
            view::OriginState { epoch: 0, in_maintenance: false }, false, None, 1,
            view::Stamp { wall_ns: wall1, monotonic_ns: wall1 }, None,
        );
        let edit1 = AdmissionDelta {
            parent: None, revision: 1, len: scoped.menus.len(), changed: [0].into(),
            ..AdmissionDelta::default()
        };
        let snap1 = crate::outcome::menu::PricingSnapshot::cold(
            &view, Arc::clone(&bankroll), view::Stamp { wall_ns: wall1, monotonic_ns: wall1 },
        ).unwrap();
        rewards.laws(&snap1, &scoped, &Default::default(), &Q::from_u64(wall1), &edit1, &mut maintained).unwrap();

        // 1. Mutate counts on the OPPOSITE side (unrelated profile): maintained must still retain!
        let mut kinds = (**rewards.kinds()).clone();
        kinds.insert(
            Kind {
                origin: leg.origin.clone(),
                buy: !quote_buy,
                octave: 0,
                tail_price: false,
                spread_tier: Some(0),
            },
            Count { first: 1, windows: 100, filled: 5, retained: 90 * u128::from(GRID) },
        );
        rewards.replace_counts(Arc::new(kinds.clone())).unwrap();
        let wall2 = 3 * NS_PER_SECOND;
        let edit2 = AdmissionDelta {
            parent: Some(1), revision: 2, len: scoped.menus.len(), changed: Default::default(),
            ..AdmissionDelta::default()
        };
        let snap2 = crate::outcome::menu::PricingSnapshot::cold(
            &view, Arc::clone(&bankroll), view::Stamp { wall_ns: wall2, monotonic_ns: wall2 },
        ).unwrap();
        let (kept, kept_ref) = rewards.laws(&snap2, &scoped, &Default::default(), &Q::from_u64(wall2), &edit2, &mut maintained).unwrap();
        let mut cold = RewardIndex::default();
        let (exp, exp_ref) = rewards.laws(&snap2, &scoped, &Default::default(), &Q::from_u64(wall2), &edit2, &mut cold).unwrap();
        assert_eq!(kept_ref, exp_ref);
        assert!(maintained.retained_searches > 0, "unrelated profile update must keep horizon winner retained");
        assert!(maintained.scores == cold.scores);
        assert_eq!(kept.laws.len(), exp.laws.len());

        // 2. Mutating ONLY a non-winning octave (`octave = 10`, with low retention so it does not
        //    beat the winning horizon) on the quote's OWN side still retains via per-octave delta
        //    and matches cold bit-for-bit.
        for spread in [None, Some(0), Some(1), Some(2)] {
            for tail in [false, true] {
                kinds.insert(
                    Kind {
                        origin: leg.origin.clone(),
                        buy: quote_buy,
                        octave: 10,
                        tail_price: tail,
                        spread_tier: spread,
                    },
                    Count { first: 2, windows: 200, filled: 100, retained: 10 * u128::from(GRID) },
                );
            }
        }
        rewards.replace_counts(Arc::new(kinds.clone())).unwrap();
        let wall3 = 4 * NS_PER_SECOND;
        let edit3 = AdmissionDelta {
            parent: Some(2), revision: 3, len: scoped.menus.len(), changed: Default::default(),
            ..AdmissionDelta::default()
        };
        let snap3 = crate::outcome::menu::PricingSnapshot::cold(
            &view, Arc::clone(&bankroll), view::Stamp { wall_ns: wall3, monotonic_ns: wall3 },
        ).unwrap();
        let (delta_kept, delta_ref) = rewards.laws(&snap3, &scoped, &Default::default(), &Q::from_u64(wall3), &edit3, &mut maintained).unwrap();
        let mut cold3 = RewardIndex::default();
        let (exp3, exp3_ref) = rewards.laws(&snap3, &scoped, &Default::default(), &Q::from_u64(wall3), &edit3, &mut cold3).unwrap();
        assert_eq!(delta_ref, exp3_ref);
        assert!(maintained.retained_searches > 0, "non-winning octave-10 tick must retain via per-octave delta");
        assert!(maintained.scores == cold3.scores);
        assert_eq!(delta_kept.laws.len(), exp3.laws.len());

        // 3. Adversarial control: mutate ALL octaves (including the winning octave) on the quote's
        //    own side -> must invalidate (`retained_searches == 0`) and match cold bit-for-bit!
        for octave in 0u32..14 {
            for spread in [None, Some(0), Some(1), Some(2)] {
                for tail in [false, true] {
                    kinds.insert(
                        Kind {
                            origin: leg.origin.clone(),
                            buy: quote_buy,
                            octave,
                            tail_price: tail,
                            spread_tier: spread,
                        },
                        Count { first: 3, windows: 400, filled: 20, retained: 370 * u128::from(GRID) },
                    );
                }
            }
        }
        rewards.replace_counts(Arc::new(kinds)).unwrap();
        let wall4 = 5 * NS_PER_SECOND;
        let edit4 = AdmissionDelta {
            parent: Some(3), revision: 4, len: scoped.menus.len(), changed: Default::default(),
            ..AdmissionDelta::default()
        };
        let snap4 = crate::outcome::menu::PricingSnapshot::cold(
            &view, bankroll, view::Stamp { wall_ns: wall4, monotonic_ns: wall4 },
        ).unwrap();
        let (recomp, recomp_ref) = rewards.laws(&snap4, &scoped, &Default::default(), &Q::from_u64(wall4), &edit4, &mut maintained).unwrap();
        let mut cold4 = RewardIndex::default();
        let (exp4, exp4_ref) = rewards.laws(&snap4, &scoped, &Default::default(), &Q::from_u64(wall4), &edit4, &mut cold4).unwrap();
        assert_eq!(recomp_ref, exp4_ref);
        assert_eq!(maintained.retained_searches, 0, "winning-octave change must invalidate retained horizon");
        assert!(maintained.scores == cold4.scores);
        assert_eq!(recomp.laws.len(), exp4.laws.len());
    }

    #[test]
    fn multi_program_retention_matches_cold_and_refuses_mixed_asset_switch() {
        use crate::outcome::{
            menu::AdmissionDelta,
            tests::{decision::one_quote, eth_market},
        };
        let (fold, listing, _, _, _, ask, bid) = eth_market();
        let mut view = Folded { view: fold.view().clone(), market: Default::default() };
        let (scoped, bankroll, leg) = one_quote(10);
        let bankroll = Arc::new(bankroll);
        let wall1 = 2 * NS_PER_SECOND;
        view.market.snapshot(
            &leg.origin, 1, &listing, exact::schema::BookExtent::Full,
            &[level(bid.clone(), 1000)], &[level(ask.clone(), 1000)], None,
            view::OriginState { epoch: 0, in_maintenance: false }, false, None, 1,
            view::Stamp { wall_ns: wall1, monotonic_ns: wall1 }, None,
        );

        // 1. Two overlapping same-asset programs (matching PMUS daily + live pools):
        //    both active at t=2s and t=4s -> must retain and equal cold bit-for-bit;
        //    at t=9995s program B has only 5s left (< winning octave) -> must invalidate and match cold.
        let mut rewards = Rewards::default();
        let mut p1 = program(1000, q(1, 2), Q::zero(), false, None);
        p1.market = scoped_key(listing.id());
        p1.period = Period::Fixed {
            start: view::terms::utc_from_wall_ns(0),
            end: view::terms::utc_from_wall_ns(100_000 * NS_PER_SECOND),
            until: None,
        };
        let mut p2 = p1.clone();
        p2.reward = Q::from_u64(500);
        p2.period = Period::Fixed {
            start: view::terms::utc_from_wall_ns(0),
            end: view::terms::utc_from_wall_ns(10_000 * NS_PER_SECOND),
            until: None,
        };
        rewards.state((b"prog".to_vec(), b"p1".to_vec()), p1.clone());
        rewards.state((b"prog".to_vec(), b"p2".to_vec()), p2);

        let mut maintained = RewardIndex::default();
        let edit1 = AdmissionDelta {
            parent: None, revision: 1, len: scoped.menus.len(), changed: [0].into(),
            ..AdmissionDelta::default()
        };
        let snap1 = crate::outcome::menu::PricingSnapshot::cold(
            &view, Arc::clone(&bankroll), view::Stamp { wall_ns: wall1, monotonic_ns: wall1 },
        ).unwrap();
        rewards.laws(&snap1, &scoped, &Default::default(), &Q::from_u64(wall1), &edit1, &mut maintained).unwrap();

        let wall2 = 4 * NS_PER_SECOND;
        let edit2 = AdmissionDelta {
            parent: Some(1), revision: 2, len: scoped.menus.len(), changed: Default::default(),
            ..AdmissionDelta::default()
        };
        let snap2 = crate::outcome::menu::PricingSnapshot::cold(
            &view, Arc::clone(&bankroll), view::Stamp { wall_ns: wall2, monotonic_ns: wall2 },
        ).unwrap();
        let (kept, kept_ref) = rewards.laws(&snap2, &scoped, &Default::default(), &Q::from_u64(wall2), &edit2, &mut maintained).unwrap();
        let mut cold2 = RewardIndex::default();
        let (exp2, exp2_ref) = rewards.laws(&snap2, &scoped, &Default::default(), &Q::from_u64(wall2), &edit2, &mut cold2).unwrap();
        assert_eq!(kept_ref, exp2_ref);
        assert!(maintained.retained_searches > 0, "multi-program same-asset quote must retain");
        assert!(maintained.scores == cold2.scores);
        assert_eq!(kept.laws.len(), exp2.laws.len());

        // Advance near p2's end so p2 drops out of the winning horizon.
        let wall3 = 9_995 * NS_PER_SECOND;
        let edit3 = AdmissionDelta {
            parent: Some(2), revision: 3, len: scoped.menus.len(), changed: Default::default(),
            ..AdmissionDelta::default()
        };
        let snap3 = crate::outcome::menu::PricingSnapshot::cold(
            &view, Arc::clone(&bankroll), view::Stamp { wall_ns: wall3, monotonic_ns: wall3 },
        ).unwrap();
        let (recomp, recomp_ref) = rewards.laws(&snap3, &scoped, &Default::default(), &Q::from_u64(wall3), &edit3, &mut maintained).unwrap();
        let mut cold3 = RewardIndex::default();
        let (exp3, exp3_ref) = rewards.laws(&snap3, &scoped, &Default::default(), &Q::from_u64(wall3), &edit3, &mut cold3).unwrap();
        assert_eq!(recomp_ref, exp3_ref);
        assert!(maintained.scores == cold3.scores);
        assert_eq!(recomp.laws.len(), exp3.laws.len());

        // 2. Adversarial control: two programs paying DIFFERENT assets where the earlier-ordered
        //    asset expires first, revealing a larger-payout second asset at long octaves.
        //    `same_asset == false` must disable retention and match cold exactly.
        let mut mixed = Rewards::default();
        let mut a1 = p1.clone();
        a1.asset = (b"iso".to_vec(), b"AAA".to_vec());
        a1.reward = Q::from_u64(10);
        a1.period = Period::Fixed {
            start: view::terms::utc_from_wall_ns(0),
            end: view::terms::utc_from_wall_ns(20 * NS_PER_SECOND),
            until: None,
        };
        let mut a2 = p1;
        a2.asset = (b"iso".to_vec(), b"BBB".to_vec());
        a2.reward = Q::from_u64(5_000);
        a2.period = Period::Fixed {
            start: view::terms::utc_from_wall_ns(0),
            end: view::terms::utc_from_wall_ns(100_000 * NS_PER_SECOND),
            until: None,
        };
        mixed.state((b"prog".to_vec(), b"a1".to_vec()), a1);
        mixed.state((b"prog".to_vec(), b"a2".to_vec()), a2);

        let mut mix_idx = RewardIndex::default();
        mixed.laws(&snap1, &scoped, &Default::default(), &Q::from_u64(wall1), &edit1, &mut mix_idx).unwrap();
        let wall_drop = 19 * NS_PER_SECOND;
        let snap_drop = crate::outcome::menu::PricingSnapshot::cold(
            &view, bankroll, view::Stamp { wall_ns: wall_drop, monotonic_ns: wall_drop },
        ).unwrap();
        let (mix_kept, mix_ref) = mixed.laws(&snap_drop, &scoped, &Default::default(), &Q::from_u64(wall_drop), &edit2, &mut mix_idx).unwrap();
        let mut mix_cold = RewardIndex::default();
        let (mix_exp, mix_exp_ref) = mixed.laws(&snap_drop, &scoped, &Default::default(), &Q::from_u64(wall_drop), &edit2, &mut mix_cold).unwrap();
        assert_eq!(mix_ref, mix_exp_ref);
        assert_eq!(mix_idx.retained_searches, 0, "mixed-asset multi-program quote must never retain across asset switch");
        assert!(mix_idx.scores == mix_cold.scores);
        assert_eq!(mix_kept.laws.len(), mix_exp.laws.len());
    }

    #[test]
    fn fixed_period_clamps_to_declared_release_and_dust_book_uses_competition_floor() {
        // 1. Period::Fixed with a 12-day program end on a game closing in 2 hours must clamp
        //    effective_end to 2 hours while preserving the 12-day snapshot denominator.
        let mut p = program(500, q(3, 10), Q::zero(), false, None);
        let day_ns = 86_400 * NS_PER_SECOND;
        let hour_ns = 3_600 * NS_PER_SECOND;
        p.period = Period::Fixed {
            start: view::terms::utc_from_wall_ns(0),
            end: view::terms::utc_from_wall_ns(12 * day_ns),
            until: Some(view::terms::utc_from_wall_ns(2 * hour_ns)),
        };
        let now = Q::from_u64(hour_ns);
        let (start, period_end, effective_end) = p.window_at(&now).expect("active before game close");
        assert!(start == Q::zero());
        assert!(period_end == Q::from_u64(12 * day_ns));
        assert!(effective_end == Q::from_u64(2 * hour_ns));
        assert!(p.window_at(&Q::from_u64(2 * hour_ns)).is_none(), "must stop accruing at game close");

        // 2. Horizon-decayed retention prior decays multi-day unobserved octaves to ~0 while
        //    remaining positive at short horizons.
        assert!(retention_prior(1.0 / 3600.0) > 0.5);
        assert!(retention_prior(18.0) < 1.0e-6);
        assert!(retention_prior(291.0) < 1.0e-100);

        // 3. Dust-tip book (0.05 contracts at touch, 500 contracts 10 ticks behind on a 500-target,
        //    0.3-discount program) must apply competition_floor = 500 * 0.3 = 150 so a 0.05-contract
        //    quote never sizes to 0.05 or claims 50% of the pool.
        let mut view = Folded::default();
        let listing = Agreement::of(Name::of(&market().0, &market().1));
        let bids = vec![
            BookLevel { price: q(50, 100), qty: q(5, 100) },
            BookLevel { price: q(40, 100), qty: Q::from_u64(500) },
        ];
        let asks = vec![
            BookLevel { price: q(51, 100), qty: q(5, 100) },
            BookLevel { price: q(61, 100), qty: Q::from_u64(500) },
        ];
        view.market.snapshot(
            "polymarket-us", 1, &listing, exact::schema::BookExtent::Full,
            &bids, &asks, None, view::OriginState { epoch: 0, in_maintenance: false },
            false, None, 1, view::Stamp { wall_ns: 1, monotonic_ns: 1 }, None,
        );
        let book = view.market.book("polymarket-us", &listing).unwrap();
        let pair = AnchorPair::build(&p, &(cent(), None), book);
        assert_eq!(pair.quotes.len(), 2);
        for (_, quote) in &pair.quotes {
            let knee = quote.knee_size.as_ref().expect("knee sized against competition floor");
            assert!(
                knee.compare(&Q::from_u64(150)) != Cmp::Less,
                "dust-tip knee must reflect target*discount=150 floor"
            );
        }
    }

    #[test]
    fn anchor_pair_quotes_at_matches_exact_knee_across_threshold_and_tail() {
        let listing = exact::name::Agreement::of(exact::name::Scoped::of(
            b"polymarket-us market",
            b"KNEE-TEST",
        ));
        let market = view::scoped_key(listing.id());
        let asset: Key = (b"currency".to_vec(), b"USD".to_vec());
        let utc_at = |secs: u64| view::terms::utc_from_wall_ns(secs * NS_PER_SECOND);
        // 1000 s period, $100 reward, side_share = 1/2 -> $50 side pool, minimum_payout = $5
        // -> pool >= 2*min ($10) for first 800 s (now <= t_knee = 1_000_800s), tail for last 200 s.
        let t_start = 1_000_000u64;
        let t_end = 1_001_000u64;
        let program = Program {
            market,
            reward: Q::from_u64(100),
            asset,
            period: Period::Fixed {
                start: utc_at(t_start),
                end: utc_at(t_end),
                until: None,
            },
            target: Q::from_u64(500),
            discount: Q::from_u64_ratio(Sign::Pos, 9, PosMag::from_u64(10).unwrap()),
            max_spread: None,
            snapshot_seconds: PosQ::whole(PosMag::from_u64(10).unwrap()),
            anchor_share: Q::zero(),
            both_sides: false,
            side_share: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).unwrap()),
            whole_level: true,
            minimum_payout: Q::from_u64(5),
            payout_business_days: None,
        };
        let mut view = Folded::default();
        let bids = vec![BookLevel { price: q(50, 100), qty: Q::from_u64(50) }];
        let asks = vec![BookLevel { price: q(51, 100), qty: Q::from_u64(50) }];
        view.market.snapshot(
            "polymarket-us",
            1,
            &listing,
            exact::schema::BookExtent::Full,
            &bids,
            &asks,
            None,
            view::OriginState { epoch: 0, in_maintenance: false },
            false,
            None,
            1,
            view::Stamp { wall_ns: 1, monotonic_ns: 1 },
            None,
        );
        let book = view.market.book("polymarket-us", &listing).unwrap();
        let pair = AnchorPair::build(&program, &(cent(), None), book);
        let per_second = PosQ::whole(PosMag::from_u64(NS_PER_SECOND).unwrap());
        let day_cache = DayCache(Vec::new());
        for (sec, expect_tail) in [
            (1_000_100u64, false),
            (1_000_800u64, false),
            (1_000_850u64, true),
            (1_000_920u64, true),
            (1_000_950u64, true),
        ] {
            let now = utc_at(sec).ticks_ns().to_q();
            let (s, e, eff) = program.window_at_cached(&now, &day_cache).expect("active");
            let (fast, valid_until) = pair.quotes_at(&now, &s, &e, &eff, &per_second);
            assert_eq!(valid_until.is_none(), expect_tail, "tail flag mismatch at {sec}");
            let left = eff.sub(&now).over(Sign::Pos, &per_second);
            let pool = program
                .side_snapshot_at(&now)
                .mul(&left)
                .over(Sign::Pos, &program.snapshot_seconds);
            let reference: Vec<(bool, AnchorQuote)> = pair
                .quotes
                .iter()
                .map(|(buy, q)| {
                    (*buy, AnchorQuote { limit: q.limit.clone(), knee_size: pair.knee(q, &pool) })
                })
                .collect();
            assert!(
                fast == reference,
                "quotes_at must match exact knee reference bit-for-bit at {sec}"
            );
        }
    }

    #[test]
    fn incremental_reward_grid_refresh_matches_cold_across_unrelated_listing_ancestor_and_program_changes()
    {
        let (fold, listing, _, _, _, _, _) = crate::outcome::tests::eth_market();
        let mut view = Folded { view: fold.view().clone(), market: Default::default() };
        let at = view.view.current_utc().expect("recorded market utc");
        let m_key = scoped_key(listing.id());

        let mut rewards = Rewards::default();
        let mut p1 = program(1000, q(1, 2), Q::zero(), false, None);
        p1.market = m_key.clone();
        rewards.state((b"prog".to_vec(), b"p1".to_vec()), p1.clone());

        let mut snap = rewards.snapshot_grids(&view.view, &at);
        rewards.clear_grid_dirty();
        let cold0 = rewards.snapshot_grids(&view.view, &at);
        assert!(snap.grids == cold0.grids);
        assert!(
            snap.grids.values().any(Option::is_some),
            "resolved VenueGrid must be Some at recorded 2026 UTC instant"
        );

        // 1. Unrelated listing/agreement edits leave grids bit-exact with zero dirty recomputation.
        let other_key = (m_key.0.clone(), b"UNRELATED-MKT".to_vec());
        let unrelated_listings: BTreeSet<Key> = [other_key.clone()].into();
        let unrelated_agreements: BTreeSet<Key> = [(b"ev".to_vec(), b"UNRELATED-EV".to_vec())].into();
        rewards.refresh_grids_in_place(
            &mut snap,
            &view.view,
            &at,
            false,
            &unrelated_listings,
            &unrelated_agreements,
        );
        assert!(snap.grids == cold0.grids);

        // 2. Direct ListingDeclared tick change on a reward market refreshes that market incrementally.
        // `eth_market()` has Kalshi `price_ranges` with step `0.001` at band 0 (`price range step[0]`);
        // updating both `price range step[0]`/`[1]`/`[2]` and `price_tick` to `0.005` visibly moves the grid.
        let src = view
            .view
            .listing(&listing)
            .expect("declared listing")
            .constituting_source;
        let new_tick = Q::from_u64_ratio(Sign::Pos, 5, PosMag::from_u64(1000).unwrap());
        let step_param = |name: &[u8]| exact::schema::Param {
            quantity: exact::name::Quantity::of(exact::name::Scoped::of(b"term", name)),
            value: exact::schema::ParamValue::Scalar { value: new_tick.clone() },
        };
        let decl_update = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: src,
            params: vec![
                step_param(b"price_tick"),
                step_param(b"price range step[0]"),
                step_param(b"price range step[1]"),
                step_param(b"price range step[2]"),
            ],
            legs: Vec::new(),
        };
        let next_cut = view.cut_u64() + 1;
        view.apply(
            next_cut,
            view::Stamp { wall_ns: 3 * NS_PER_SECOND, monotonic_ns: 3 * NS_PER_SECOND },
            &decl_update,
        );
        let dirty_listings: BTreeSet<Key> = [m_key.clone()].into();
        rewards.refresh_grids_in_place(
            &mut snap,
            &view.view,
            &at,
            false,
            &dirty_listings,
            &BTreeSet::new(),
        );
        let cold1 = rewards.snapshot_grids(&view.view, &at);
        assert!(snap.grids == cold1.grids, "incremental tick update must equal cold snapshot bit-for-bit");
        assert!(snap.grids != cold0.grids, "tick mutation must visibly change resolved VenueGrid");

        // 3. Moving program to a new market adds the new market and removes the old one cleanly.
        let mut p1_moved = p1;
        p1_moved.market = other_key;
        rewards.state((b"prog".to_vec(), b"p1".to_vec()), p1_moved);
        assert!(rewards.has_dirty_grid_markets());
        rewards.refresh_grids_in_place(
            &mut snap,
            &view.view,
            &at,
            false,
            &BTreeSet::new(),
            &BTreeSet::new(),
        );
        let cold2 = rewards.snapshot_grids(&view.view, &at);
        assert!(snap.grids == cold2.grids, "program market move must equal cold snapshot bit-for-bit");
        assert!(!rewards.has_dirty_grid_markets());
    }

    #[test]
    fn incremental_anchors_stay_incremental_across_future_books_program_edits_and_boundaries() {
        use crate::outcome::menu::Projector;
        use crate::outcome::world::BankrollState;
        use exact::name::{Agreement, Scoped as NameScoped};
        use exact::schema::BookExtent;
        use view::Stamp;

        let (fold, listing, _, _, _, _, _) = crate::outcome::tests::eth_market();
        let mut view = Folded { view: fold.view().clone(), market: Default::default() };
        let m1 = scoped_key(listing.id());
        // Declare a second listing m2 so we verify unrelated shards preserve exact Arc::ptr_eq.
        let l2 = Agreement::of(NameScoped::of(b"kalshi market", b"ETH-FUTURE-BOOK"));
        let m2 = scoped_key(l2.id());
        let src = view.view.listing(&listing).expect("declared").constituting_source;
        let orig_params = view.view.listing(&listing).expect("declared").params;
        let base_stamp = view.view.last_stamp().expect("eth_market last_stamp");
        let t0_wall = base_stamp.wall_ns + 20 * NS_PER_SECOND;
        let t0_mono = base_stamp.monotonic_ns + 100;
        let m1_mono = t0_mono + 100;
        let m2_mono = t0_mono + 500;
        view.apply(
            view.cut_u64() + 1,
            Stamp { wall_ns: t0_wall - 10 * NS_PER_SECOND, monotonic_ns: t0_mono },
            &Event::ListingDeclared {
                listing: l2.clone(),
                constituting_source: src,
                params: orig_params,
                legs: Vec::new(),
            },
        );
        // m1 has book at `m1_mono`; m2 has a future book at `m2_mono` (simulating live
        // SHM cell ahead of custody's `issued_ns`).
        let book_ev = |lx: &Agreement, bid_c: u64, ask_c: u64| Event::BookSnapshot {
            origin: "kalshi".into(),
            listing: lx.clone(),
            stream_id: 1,
            extent: BookExtent::Full,
            bids: vec![level(q(bid_c, 100), 100)],
            asks: vec![level(q(ask_c, 100), 100)],
            sequence: Some(1),
        };
        view.apply(
            view.cut_u64() + 1,
            Stamp { wall_ns: t0_wall, monotonic_ns: m1_mono },
            &book_ev(&listing, 45, 55),
        );
        view.apply(
            view.cut_u64() + 1,
            Stamp { wall_ns: t0_wall, monotonic_ns: m2_mono },
            &book_ev(&l2, 40, 60),
        );

        let mut rewards = Rewards::default();
        let start_u = view::terms::utc_from_wall_ns(t0_wall - 10 * NS_PER_SECOND);
        let end_m1 = view::terms::utc_from_wall_ns(t0_wall + 60 * NS_PER_SECOND);
        let end_m2 = view::terms::utc_from_wall_ns(t0_wall + 120 * NS_PER_SECOND);
        let mut p1 = program(1000, q(1, 2), Q::zero(), false, None);
        p1.market = m1.clone();
        p1.period = Period::Fixed { start: start_u.clone(), end: end_m1.clone(), until: Some(end_m1) };
        let mut p2 = program(1000, q(1, 2), Q::zero(), false, None);
        p2.market = m2.clone();
        p2.period = Period::Fixed { start: start_u, end: end_m2.clone(), until: Some(end_m2) };
        rewards.state((b"prog".to_vec(), b"p1".to_vec()), p1.clone());
        rewards.state((b"prog".to_vec(), b"p2".to_vec()), p2.clone());

        let mut projector = Projector::default();
        let usd = (b"asset".to_vec(), b"USD".to_vec());
        let pool = crate::outcome::world::PoolAccount {
            origin: "kalshi".into(),
            account: "acct".into(),
            asset: usd.clone(),
            available_cash: Q::from_u64(1000),
            maintenance_floor: Q::zero(),
            numeraire_rate: Q::one(),
        };
        let bankroll = Arc::new(BankrollState::new(usd, vec![pool], Vec::new(), Vec::new()).expect("bankroll"));
        let all_slots: BTreeSet<usize> = (0..view.market.cells().len()).collect();
        let empty_slots: BTreeSet<usize> = BTreeSet::new();
        let make_snap = |proj: &mut Projector, v: &Folded, slots: &BTreeSet<usize>, wall: u64, mono: u64| {
            let clocks = Arc::new(view::market::MarketClocks::at(&v.market, v.cut_u64()));
            proj.observe(slots, &clocks);
            proj.advance(v, Arc::clone(&bankroll), clocks, Stamp { wall_ns: wall, monotonic_ns: mono })
                .expect("advance")
        };

        let mut warm = RewardIndex::default();
        let at0 = view::terms::utc_from_wall_ns(t0_wall);
        // Cut 1: issued_ns between m1_mono and m2_mono -> m1 anchored, m2 queued in future_markets.
        let cut1_mono = m1_mono + 100;
        let snap1 = make_snap(&mut projector, &view, &all_slots, t0_wall, cut1_mono);
        let a1 = rewards.anchors(&snap1, &at0, cut1_mono, &mut warm);
        let cold1 = rewards.anchors(&snap1, &at0, cut1_mono, &mut RewardIndex::default());
        assert!(a1 == cold1);
        assert!(a1.get_assets(&m1).is_some());
        assert!(a1.get_assets(&m2).is_none());
        assert!(warm.anchor_state.as_ref().is_some_and(|s| !s.future_markets.is_empty()));

        // Cut 2: issued_ns >= m2_mono -> incremental path pops m2 from future_markets!
        let cut2_mono = m2_mono + 100;
        let snap2 = make_snap(&mut projector, &view, &empty_slots, t0_wall + NS_PER_SECOND, cut2_mono);
        let at2 = view::terms::utc_from_wall_ns(t0_wall + NS_PER_SECOND);
        let a2 = rewards.anchors(&snap2, &at2, cut2_mono, &mut warm);
        let cold2 = rewards.anchors(&snap2, &at2, cut2_mono, &mut RewardIndex::default());
        assert!(a2 == cold2, "future_markets release must match cold bit-for-bit");
        assert!(a2.get_assets(&m2).is_some());
        // Unchanged m1 shard preserves exact Arc::ptr_eq across incremental update of m2 (when in distinct shards).
        let s1 = anchor_shard_for_key(&m1);
        let s2 = anchor_shard_for_key(&m2);
        if s1 != s2 {
            assert!(Arc::ptr_eq(&a1.quotes[s1], &a2.quotes[s1]));
        }

        // Cut 3: Mutate p2 via Rewards::state (market_revisions dirties ONLY m2).
        let mut p2_edited = p2;
        p2_edited.target = Q::from_u64(2500);
        rewards.state((b"prog".to_vec(), b"p2".to_vec()), p2_edited);
        let cut3_mono = cut2_mono + 100;
        let snap3 = make_snap(&mut projector, &view, &empty_slots, t0_wall + 2 * NS_PER_SECOND, cut3_mono);
        let at3 = view::terms::utc_from_wall_ns(t0_wall + 2 * NS_PER_SECOND);
        let a3 = rewards.anchors(&snap3, &at3, cut3_mono, &mut warm);
        let cold3 = rewards.anchors(&snap3, &at3, cut3_mono, &mut RewardIndex::default());
        assert!(a3 == cold3, "incremental single-program edit must match cold bit-for-bit");

        // Cut 4: Advance past m1's effective_end (t0 + 60s) -> boundary_markets expires m1 only!
        let t4_wall = t0_wall + 70 * NS_PER_SECOND;
        let cut4_mono = cut3_mono + 100;
        let snap4 = make_snap(&mut projector, &view, &empty_slots, t4_wall, cut4_mono);
        let at4 = view::terms::utc_from_wall_ns(t4_wall);
        let a4 = rewards.anchors(&snap4, &at4, cut4_mono, &mut warm);
        let cold4 = rewards.anchors(&snap4, &at4, cut4_mono, &mut RewardIndex::default());
        assert!(a4 == cold4, "incremental boundary expiry must match cold bit-for-bit");
        assert!(a4.get_assets(&m1).is_none());
        assert!(a4.get_assets(&m2).is_some());
    }
}

mod checkpoint {
    use super::{Count, Kind, Period, Program, Rewards, Window};
    use crate::outcome::observation::checkpoint::{record, malformed, Store};
    use std::io::{self, Read, Write};

    record!(Kind { origin, buy, octave, tail_price, spread_tier });
    record!(Count { first, windows, filled, retained });
    record!(Window { start_ns, price, tail_price, scores, spread_tier, last_ns, factor, integral, filled });
    record!(Program { market, reward, asset, period, target, discount, max_spread, snapshot_seconds,
        anchor_share, both_sides, side_share, whole_level, minimum_payout, payout_business_days });
    record!(Rewards { rules, waiting, programs, of_market, open, kinds, first_print_ns, refused; derive program_commitment, retention, market_revisions, grid_cache_cut, grid_cache, grid_time_bounded, dirty_grid_markets, dirty_grid_reset });

    impl Store for Period {
        fn save(&self, out: &mut impl Write) -> io::Result<()> {
            match self {
                Self::Fixed { start, end, until } => {
                    false.save(out)?;
                    start.save(out)?;
                    end.save(out)?;
                    until.save(out)
                }
                Self::RecurringLocalDay { since, tz, until } => {
                    true.save(out)?;
                    since.save(out)?;
                    tz.name().to_owned().save(out)?;
                    until.save(out)
                }
            }
        }
        fn load(input: &mut impl Read) -> io::Result<Self> {
            Ok(if bool::load(input)? {
                Self::RecurringLocalDay {
                    since: Store::load(input)?,
                    tz: String::load(input)?.parse().map_err(|_| malformed())?,
                    until: Store::load(input)?,
                }
            } else {
                Self::Fixed {
                    start: Store::load(input)?,
                    end: Store::load(input)?,
                    until: Store::load(input)?,
                }
            })
        }
    }
}
