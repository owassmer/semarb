//! Order statistics on the recorded part of a fixing and the remaining
//! conditional path. Only a model in K: future observations share a random
//! level in the conditional-mean approximation. Realized observations retain
//! their own ranks and weights. A completed trimmed window uses rational sums.
use super::{f, fu, q_f64, Law, Path, Refusal};
use crate::outcome::upstream::Lognormal;
use exact::num::{Cmp, PosMag, PosQ, Sign, Q};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// Decision snapshots share the reductions. The tally writer never locks
/// them. A correction or a late insertion forks a fresh history in Path.
pub(super) type History = Arc<Mutex<BTreeMap<(u64, [u64; 2]), Extrema>>>;

fn order(a: &Q, b: &Q) -> std::cmp::Ordering {
    match a.compare(b) {
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}

fn trimmed(sorted: &[Q], tail: [u64; 2]) -> Result<Q, Refusal> {
    let lower = usize::try_from(tail[0]).map_err(|_| "lower trim count overflow")?;
    let upper = usize::try_from(tail[1]).map_err(|_| "upper trim count overflow")?;
    let center = &sorted[lower..sorted.len() - upper];
    let sum = center.iter().fold(Q::zero(), |s, x| s.add(x));
    let n = u64::try_from(center.len()).map_err(|_| "window length overflow")?;
    let count = PosMag::from_u64(n).ok_or("empty trimmed window")?;
    Ok(sum.over(Sign::Pos, &PosQ::whole(count)))
}

/// Suffix records indexed by the first sample of a complete window. An
/// earlier, less extreme value can never win for any later contract start.
/// Both directions and all strikes share the work on each publication.
#[derive(Clone, Default)]
pub(super) struct Extrema {
    through: Option<(i64, Arc<Q>)>,
    highs: BTreeMap<i64, Q>,
    lows: BTreeMap<i64, Q>,
}

impl Extrema {
    fn observed(
        path: &Path,
        law: &Law,
        tail: [u64; 2],
        first: i64,
        last: i64,
        up: bool,
    ) -> Result<Option<Q>, Refusal> {
        if first > last {
            return Ok(None);
        }
        let mut history = path
            .extrema
            .lock()
            .map_err(|_| "interrupted rolling-window reduction")?;
        let cache = history.entry((law.n_window, tail)).or_default();
        // Clones can grow different suffixes at the same timestamp. The
        // immutable sample identity witnesses the shared append-only prefix.
        if cache.through.as_ref().is_some_and(|(t, q)| {
            *t > last
                || !path
                    .values
                    .get(t)
                    .is_some_and(|sample| Arc::ptr_eq(&sample.value, q))
        }) {
            *cache = Self::default();
        }
        let from = match &cache.through {
            Some((t, _)) => std::ops::Bound::Excluded(*t),
            None => std::ops::Bound::Unbounded,
        };
        let span = law.program.last_second_ms() - law.program.window_bounds().0;
        let mut sorted = Vec::new();
        for (&end, point) in path.values.range((from, std::ops::Bound::Included(last))) {
            cache.through = Some((end, point.value.clone()));
            let start = end
                .checked_sub(span)
                .ok_or("rolling window start out of range")?;
            if path
                .disputed
                .range(start..=end)
                .any(|ms| ms.rem_euclid(1000) == 0)
            {
                continue;
            }
            sorted.clear();
            sorted.extend(
                path.values
                    .range(start..=end)
                    .map(|(_, p)| p.value.as_ref().clone()),
            );
            if u64::try_from(sorted.len()) != Ok(law.n_window) {
                continue;
            }
            sorted.sort_by(order);
            let mean = trimmed(&sorted, tail)?;
            while cache
                .highs
                .last_key_value()
                .is_some_and(|(_, q)| q.compare(&mean) != Cmp::Greater)
            {
                cache.highs.pop_last();
            }
            while cache
                .lows
                .last_key_value()
                .is_some_and(|(_, q)| q.compare(&mean) != Cmp::Less)
            {
                cache.lows.pop_last();
            }
            cache.highs.insert(start, mean.clone());
            cache.lows.insert(start, mean);
        }
        let records = if up { &cache.highs } else { &cache.lows };
        Ok(records
            .range(first..)
            .next()
            .map(|(_, price)| price.clone()))
    }
}

#[derive(Clone, Default)]
pub(super) struct Statistic {
    tail: [u64; 2],
    running_maximum: Option<(bool, i64)>,
    realized: Option<Q>,
    complete: bool,
    known: Vec<Q>,
}

impl Statistic {
    pub(super) fn at(
        path: &Path,
        law: &Law,
        at_ms: i64,
        tail: [u64; 2],
        running_maximum: Option<(bool, i64)>,
    ) -> Result<Self, Refusal> {
        if tail[0].checked_add(tail[1]).is_none_or(|n| n >= law.n_window) {
            return Err("trimming removes the whole fixing");
        }
        let (start, end) = law.program.window_bounds();
        let mut known = Vec::new();
        if tail != [0, 0] && start <= at_ms {
            known.extend(
                path.values
                    .range(start..=end.min(at_ms))
                    .map(|(_, p)| p.value.as_ref().clone()),
            );
            known.sort_by(order);
        }
        let mut statistic = Self {
            tail,
            known,
            ..Self::default()
        };
        if let Some((up, begin)) = running_maximum {
            // The conditional forecast starts with a still-open contract.
            // Missing pre-attach samples are never evidence for a crossing.
            let first = begin.max(match path.first_ms() {
                Some(t) => t.min(at_ms),
                None => at_ms,
            });
            statistic.running_maximum = Some((up, first));
            statistic.realized = Extrema::observed(path, law, tail, first, end.min(at_ms), up)?;
            let aligned = begin.div_euclid(1000) + i64::from(begin.rem_euclid(1000) != 0);
            let expected = end.div_euclid(1000) - aligned + 1;
            statistic.complete = at_ms >= end
                && begin <= start
                && u64::try_from(expected) == Ok(path.count_in(begin, end))
                && !path
                    .disputed
                    .range(begin..=end)
                    .any(|ms| ms.rem_euclid(1000) == 0);
        }
        Ok(statistic)
    }

    /// The observed maximum is a lower bound, the minimum an upper bound.
    /// A half-grid tie remains ambiguous when rounding is declared.
    pub(super) fn crossed(&self, c: &Q, exclude_tie: Option<bool>) -> Option<bool> {
        let (up, _) = self.running_maximum?;
        match self.realized.as_ref()?.compare(c) {
            Cmp::Greater if up => Some(false),
            Cmp::Less if !up => Some(true),
            Cmp::Equal if exclude_tie == Some(up) => Some(!up),
            Cmp::Greater | Cmp::Less | Cmp::Equal => None,
        }
    }

    pub(super) fn arithmetic(&self) -> bool {
        self.tail == [0, 0] && self.running_maximum.is_none()
    }

    pub(super) fn exact(&self, law: &Law) -> Result<Option<Q>, Refusal> {
        if self.running_maximum.is_some() {
            return Ok(if self.complete {
                self.realized.clone()
            } else {
                None
            });
        }
        self.terminal(law)
    }

    fn terminal(&self, law: &Law) -> Result<Option<Q>, Refusal> {
        if self.tail == [0, 0] || law.n_observed < law.n_window {
            return Ok(law.exact_mean());
        }
        trimmed(&self.known, self.tail).map(Some)
    }

    /// With an unknown common level x the trimmed sum is a continuous
    /// piecewise-affine function. Between adjacent known values its slope
    /// is exactly the number of copies of x that survive trimming.
    pub(super) fn thresholds(&self, law: &Law, c: f64) -> Result<(f64, f64), Refusal> {
        let remaining = law.n_window - law.n_observed;
        if self.tail == [0, 0] || self.known.is_empty() {
            let x = (c * f(law.n_window) - law.observed_sum_f64) / f(remaining);
            return Ok((x, x));
        }
        let tail = usize::try_from(self.tail[0]).map_err(|_| "lower trim count overflow")?;
        let upper = usize::try_from(self.tail[1]).map_err(|_| "upper trim count overflow")?;
        let n = usize::try_from(remaining).map_err(|_| "window length overflow")?;
        let end = self.known.len() + n - upper;
        let target = c * fu(end - tail);
        let mut y = self
            .known
            .iter()
            .enumerate()
            .filter(|(i, _)| (tail..end).contains(&(i + n)))
            .map(|(_, x)| q_f64(x))
            .sum::<f64>();
        if y > target {
            return Ok((0.0, 0.0));
        }
        let mut x = 0.0;
        let mut tie = None;
        for i in 0..=self.known.len() {
            if y == target && tie.is_none() {
                tie = Some(x)
            }
            let (left, right) = (i.max(tail), (i + n).min(end));
            let slope = if left < right { fu(right - left) } else { 0.0 };
            let next = match self.known.get(i) {
                Some(q) => q_f64(q),
                None => f64::INFINITY,
            };
            if slope > 0.0 {
                let cross = x + (target - y) / slope;
                if cross < next {
                    return Ok((*tie.get_or_insert(cross), cross));
                }
                y += slope * (next - x);
            }
            x = next;
        }
        Ok((*tie.get_or_insert(x), x))
    }

    pub(super) fn forecast(
        &self,
        law: &Law,
        market: Option<Lognormal>,
        c: f64,
    ) -> Result<(f64, f64), Refusal> {
        if self.arithmetic() && market.is_none() {
            return Ok(law.band(c));
        }
        let model = match market {
            Some(m) => m,
            None => Lognormal::new((law.reference, law.reference), (law.s2_lo, law.s2_hi))?,
        };
        let (lo, hi) = if law.n_observed == law.n_window {
            let mean = q_f64(
                &self
                    .terminal(law)?
                    .ok_or("missing completed terminal window")?,
            );
            (f64::from(mean < c), f64::from(mean <= c))
        } else {
            let (left, right) = self.thresholds(law, c)?;
            (model.cdf(left).0, model.cdf(right).1)
        };
        let Some((up, _)) = self.running_maximum else {
            return Ok((lo, hi));
        };
        // Conditional on still being live: a terminal crossing suffices.
        // An excursion of the unfiltered path is necessary. If the current
        // rolling window is already in progress it can carry a prior excursion.
        if law.n_observed == law.n_window && !self.complete {
            // An unobserved earlier crossing can decide either way. The
            // terminal window can still establish a crossing on its own.
            return Ok(if up { (0.0, hi) } else { (lo, 1.0) });
        }
        let elapsed = super::fi(law.program.last_second_ms() - law.reference_ms) / 1000.0;
        let hit = if law.exposure_seconds > 0.0 && law.n_observed == 0 {
            model.passage_ceiling(c, up, (elapsed / law.exposure_seconds).max(1.0))
        } else {
            1.0
        };
        Ok(if up {
            ((1.0 - hit).min(lo), hi)
        } else {
            (lo, hit.max(hi))
        })
    }
}
