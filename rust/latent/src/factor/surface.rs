//! A measurement law, not one marginal per contract. Integrate a weighted
//! observation of a level process once. Every interval on the same fixing then
//! sees the *same draw*, including disjoint, nested and complementary legs.
//! No book or contract price is an input. A proxy for a published reference is
//! not an assertion that the publication equals the proxy.
use super::{count, Error};
use std::time::Duration;

/// Strictly increasing event times. A live caller appends only on receipt;
/// historical callers must also impose a defensible publication embargo.
#[derive(Default)]
pub struct Series {
    levels: Vec<(u64, f64)>,
}

pub struct Window {
    pub lookback_ns: u64,
    pub max_gap_ns: u64,
    pub min_span_ns: u64,
}

/// The schedule is in event time, not the possibly earlier realized close.
pub struct Sample {
    pub at_ns: u64,
    pub weight: f64,
}

/// One conditional location-scale distribution. The variance includes the
/// covariance of all future samples and none of the observed variation twice.
#[derive(Clone, Copy, Debug)]
pub struct Surface {
    pub first_ns: u64,
    pub last_ns: u64,
    pub observed: usize,
    pub mean: f64,
    pub variance: f64,
}

impl Series {
    /// The measurement's quote, never the subject derivative's quote.
    pub fn observe_top(&mut self, q: &view::TopQuote) -> Result<f64, Error> {
        let bid = q.bids.first().ok_or(Error::InvalidTouch)?;
        let ask = q.asks.first().ok_or(Error::InvalidTouch)?;
        let b = super::real(&bid.price).map_err(|_| Error::InvalidTouch)?;
        let a = super::real(&ask.price).map_err(|_| Error::InvalidTouch)?;
        if !bid.qty.is_positive() || !ask.qty.is_positive() || a <= b {
            return Err(Error::InvalidTouch);
        }
        let level = (b + a) * 0.5;
        self.append(q.updated_at.wall_ns, level)?;
        Ok(level)
    }
    pub fn append(&mut self, at_ns: u64, level: f64) -> Result<(), Error> {
        if self.levels.last().is_some_and(|(prior, _)| *prior >= at_ns) {
            return Err(Error::Chronology);
        }
        if !level.is_finite() {
            return Err(Error::Numerical);
        }
        self.levels.push((at_ns, level));
        Ok(())
    }

    /// Predict from the strict prefix. Conditional on the latest observation,
    /// an increment on (u,v] enters every subsequent sample, so its coefficient
    /// is the sum of their weights. Running the clock backwards computes this
    /// integral in linear time, not a quadratic covariance matrix.
    pub fn project(
        &self,
        before_ns: u64,
        w: &Window,
        samples: &[Sample],
    ) -> Result<Surface, Error> {
        if w.min_span_ns == 0
            || w.min_span_ns > w.lookback_ns
            || w.max_gap_ns == 0
            || samples.is_empty()
            || samples.windows(2).any(|p| p[0].at_ns >= p[1].at_ns)
            || samples
                .iter()
                .any(|s| !(s.weight > 0.0 && s.weight.is_finite()))
        {
            return Err(Error::Dimension);
        }
        let levels = &self.levels[..self.levels.partition_point(|(t, _)| *t < before_ns)];
        let &(last, x) = levels.last().ok_or(Error::MissingDriver)?;
        if before_ns - last > w.max_gap_ns {
            return Err(Error::StaleBook);
        }
        let start = last.checked_sub(w.lookback_ns).ok_or(Error::Chronology)?;
        let history = &levels[levels.partition_point(|(t, _)| *t < start)..];
        let first = history[0].0;
        if last - first < w.min_span_ns {
            return Err(Error::MissingDriver);
        }
        let mut variation = 0.0;
        for pair in history.windows(2) {
            if pair[1].0 - pair[0].0 > w.max_gap_ns {
                return Err(Error::StaleBook);
            }
            variation += (pair[1].1 - pair[0].1).powi(2);
        }
        let observed = samples.partition_point(|s| s.at_ns <= last);
        if observed == samples.len() {
            return Err(Error::Chronology);
        }
        let mut mean = 0.0;
        let mut total = 0.0;
        for s in &samples[..observed] {
            // Last recorded level at or before the sample. Never interpolate
            // from the subsequent bar even when it is visible at the query.
            let i = levels.partition_point(|(t, _)| *t <= s.at_ns);
            let &(t, value) = levels[..i].last().ok_or(Error::MissingDriver)?;
            if s.at_ns - t > w.max_gap_ns {
                return Err(Error::StaleBook);
            }
            mean += value * s.weight;
            total += s.weight;
        }
        let seconds = |ns| Duration::from_nanos(ns).as_secs_f64();
        let mut horizon = 0.0;
        let mut remaining = 0.0;
        for i in (observed..samples.len()).rev() {
            remaining += samples[i].weight;
            let prior = if i == observed {
                last
            } else {
                samples[i - 1].at_ns
            };
            horizon += seconds(samples[i].at_ns - prior) * remaining * remaining;
        }
        total += remaining;
        mean = (mean + x * remaining) / total;
        let variance = variation / seconds(last - first) * horizon / (total * total);
        if !mean.is_finite() || !variance.is_finite() || variance <= 0.0 {
            return Err(Error::Numerical);
        }
        Ok(Surface {
            first_ns: first,
            last_ns: last,
            observed,
            mean,
            variance,
        })
    }
}

/// A measurable region of the continuous level, not a rule for cash payment.
/// Endpoints have zero mass under this law. A discrete fixing requires its
/// own rounding and atom model, not a change to hard payoff support.
#[derive(Clone, Copy)]
pub struct Region {
    pub lower: Option<f64>,
    pub upper: Option<f64>,
    pub inside: bool,
}
impl Region {
    fn bounds(&self) -> Result<(f64, f64), Error> {
        let (l, u) = match (self.lower, self.upper) {
            (Some(l), Some(u)) => (l, u),
            (None, Some(u)) => (f64::NEG_INFINITY, u),
            (Some(l), None) => (l, f64::INFINITY),
            (None, None) => (f64::NEG_INFINITY, f64::INFINITY),
        };
        if self.lower.is_some_and(|x| !x.is_finite())
            || self.upper.is_some_and(|x| !x.is_finite())
            || l >= u
        {
            return Err(Error::Dimension);
        }
        Ok((l, u))
    }
}
impl Surface {
    fn mass(&self, l: f64, u: f64) -> f64 {
        let scale = (2.0 * self.variance).sqrt();
        if l >= self.mean {
            0.5 * (libm::erfc((l - self.mean) / scale) - libm::erfc((u - self.mean) / scale))
        } else {
            0.5 * (libm::erfc((self.mean - u) / scale) - libm::erfc((self.mean - l) / scale))
        }
    }
    pub fn probability(&self, r: Region) -> Result<f64, Error> {
        let (l, u) = r.bounds()?;
        let p = if r.inside {
            self.mass(l, u)
        } else {
            self.mass(f64::NEG_INFINITY, l) + self.mass(u, f64::INFINITY)
        };
        if p.is_finite() && (0.0..=1.0).contains(&p) {
            Ok(p)
        } else {
            Err(Error::Numerical)
        }
    }

    /// All allowed-miss queries at once. Sweep the common fixing's ordered
    /// boundaries. No independent residual per strike, no Monte Carlo and no
    /// 2^N table. Zero-width cells at tied endpoints contribute exactly zero.
    pub fn miss_distribution(&self, legs: &[Region]) -> Result<Vec<f64>, Error> {
        if legs.is_empty() {
            return Err(Error::Dimension);
        }
        let mut missed = 0usize;
        let mut edges = Vec::new();
        for r in legs {
            let (l, u) = r.bounds()?;
            missed += usize::from(r.inside == l.is_finite());
            if l.is_finite() {
                edges.push((l, !r.inside));
            }
            if u.is_finite() {
                edges.push((u, r.inside));
            }
        }
        edges.sort_unstable_by(|a, b| a.0.total_cmp(&b.0));
        let mut pmf = vec![0.0; legs.len() + 1];
        let mut left = f64::NEG_INFINITY;
        for (right, add) in edges {
            if right > left {
                pmf[missed] += self.mass(left, right);
            }
            if add {
                missed += 1;
            } else {
                missed -= 1;
            }
            left = right;
        }
        pmf[missed] += self.mass(left, f64::INFINITY);
        let total: f64 = pmf.iter().sum();
        if !total.is_finite()
            || (total - 1.0).abs() > 64.0 * f64::EPSILON * count(pmf.len())
            || pmf.iter().any(|x| *x < 0.0)
        {
            return Err(Error::Numerical);
        }
        Ok(pmf)
    }
}
