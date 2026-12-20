//! Distribution envelopes for positive conditional means. Model calculations only, never
//! an exact payoff proof or a conversion from risk-neutral to physical probabilities.
use super::Refusal;

/// Bounds on E[X] and Var(log X), after conditioning on the already-known fixing samples.
/// Endpoints need not be attained simultaneously. A zero variance admits a point mass.
#[derive(Clone, Copy, PartialEq)]
pub struct Lognormal {
    mean: (f64, f64),
    variance: (f64, f64),
}

fn phi(x: f64) -> f64 {
    // classified(wire_fact): standard normal integral, Phi(z)=erfc(-z/sqrt(2))/2
    0.5 * libm::erfc(-x / std::f64::consts::SQRT_2)
}

impl Lognormal {
    pub(crate) fn mean(&self) -> (f64, f64) {
        self.mean
    }

    pub(crate) fn variance(&self) -> (f64, f64) {
        self.variance
    }

    /// Reflection principle for a mean-preserving lognormal path in variance
    /// time. The running extreme can only move farther as that clock advances.
    /// A maximum (minimum) of rolling averages cannot exceed the maximum
    /// (fall below the minimum) of the path from which it is computed.
    pub(crate) fn passage_ceiling(&self, k: f64, upward: bool, time_ratio: f64) -> f64 {
        let start = if upward { self.mean.1 } else { self.mean.0 };
        if k <= 0.0 {
            return if upward { 1.0 } else { 0.0 };
        }
        if upward && start.is_infinite() {
            return 1.0;
        }
        if !upward && start <= 0.0 {
            return 1.0;
        }
        let sign = if upward { 1.0 } else { -1.0 };
        let distance = sign * (k.ln() - start.ln());
        if distance <= 0.0 {
            return 1.0;
        }
        let v = self.variance.1 * time_ratio;
        if v <= 0.0 {
            return 0.0;
        }
        let drift = -sign * v * 0.5;
        let direct = phi((drift - distance) / v.sqrt());
        let reflected = (-sign * distance).exp() * phi((-drift - distance) / v.sqrt());
        (direct + reflected).min(1.0)
    }

    pub fn new(mean: (f64, f64), variance: (f64, f64)) -> Result<Self, Refusal> {
        if ![mean.0, mean.1, variance.0, variance.1]
            .into_iter()
            .all(f64::is_finite)
            || mean.0 <= 0.0
            || mean.0 > mean.1
            || variance.0 < 0.0
            || variance.0 > variance.1
        {
            return Err("invalid conditional mean or log variance domain");
        }
        Ok(Self { mean, variance })
    }

    /// One-sided envelope for an unbounded upper half-line `E[X] >= min_mean` (`mean.1 = +inf`).
    pub fn above(min_mean: f64, variance: (f64, f64)) -> Result<Self, Refusal> {
        if ![min_mean, variance.0, variance.1]
            .into_iter()
            .all(f64::is_finite)
            || min_mean <= 0.0
            || variance.0 < 0.0
            || variance.0 > variance.1
        {
            return Err("invalid half-line lower mean or log variance domain");
        }
        Ok(Self {
            mean: (min_mean, f64::INFINITY),
            variance,
        })
    }

    /// One-sided envelope for a lower half-line `0 < E[X] <= max_mean` (`mean.0 = 0`).
    pub fn below(max_mean: f64, variance: (f64, f64)) -> Result<Self, Refusal> {
        if ![max_mean, variance.0, variance.1]
            .into_iter()
            .all(f64::is_finite)
            || max_mean <= 0.0
            || variance.0 < 0.0
            || variance.0 > variance.1
        {
            return Err("invalid half-line upper mean or log variance domain");
        }
        Ok(Self {
            mean: (0.0, max_mean),
            variance,
        })
    }

    /// For all positive s, the normal argument is log(k/m)/s + s/2. It decreases in m,
    /// and has at most one interior minimum in s. At s=0 include both sides of an atom
    /// when no comparator is specified (the calibration grid is not a tie-break rule).
    pub fn cdf(&self, k: f64) -> (f64, f64) {
        if k.is_nan() {
            return (0.0, 1.0);
        }
        if k <= 0.0 {
            return (0.0, 0.0);
        }
        let (lo, hi) = (self.variance.0.sqrt(), self.variance.1.sqrt());
        let log_ratio = |m: f64| {
            if m.is_infinite() {
                return f64::NEG_INFINITY;
            }
            if m <= 0.0 {
                return f64::INFINITY;
            }
            let ratio = k / m;
            if ratio > 0.0 && ratio.is_finite() {
                ratio.ln()
            } else {
                k.ln() - m.ln()
            }
        };
        let g = |a: f64, s: f64, upper: bool| {
            if a.is_infinite() {
                return a;
            }
            // classified(wire_fact): drift of a mean-preserving lognormal is -s²/2
            if s > 0.0 {
                a / s + 0.5 * s
            } else if a > 0.0 || (upper && a == 0.0) {
                f64::INFINITY
            } else {
                f64::NEG_INFINITY
            }
        };
        let a = log_ratio(self.mean.1);
        let b = log_ratio(self.mean.0);
        // classified(wire_fact): set the derivative -a/s² + 1/2 to zero
        let least = if a.is_finite() && a > 0.0 {
            (2.0 * a).sqrt().clamp(lo, hi)
        } else {
            lo
        };
        (
            phi(g(a, least, false)),
            phi(g(b, lo, true).max(g(b, hi, true))),
        )
    }

    /// An outer box, not a claim that both endpoint probabilities attain their optima
    /// under a common law. This includes volatility extrema strictly between the inputs.
    pub fn interval(&self, lower: f64, upper: f64) -> Result<(f64, f64), Refusal> {
        if lower.is_nan() || upper.is_nan() || lower > upper {
            return Err("invalid interval");
        }
        let (a, b) = self.cdf(lower);
        let (c, d) = self.cdf(upper);
        Ok(((c - b).max(0.0), (d - a).min(1.0)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interior_volatility_is_not_bounded_by_endpoint_range_prices() {
        let years = 86_360.0 / 31_557_600.0;
        let means = (100.0 * (-0.0015_f64).exp(), 100.0 * 0.0015_f64.exp());
        let range = |m, vol: (f64, f64)| {
            let wing = |multiplier: f64| {
                Lognormal::new(
                    m,
                    (
                        (vol.0 * multiplier).powi(2) * years,
                        (vol.1 * multiplier).powi(2) * years,
                    ),
                )
                .unwrap()
                .interval(102.0, 103.0)
                .unwrap()
                .1
            };
            0.95 * wing(1.0) + 0.05 * wing(2.2)
        };
        let mut corners = 0.0_f64;
        for m in [means.0, means.1] {
            for vol in [0.2, 0.8] {
                corners = corners.max(range((m, m), (vol, vol)));
            }
        }
        let inside = range((100.0, 100.0), (0.5, 0.5));
        assert!((corners - 0.0768053322925355).abs() < 1e-12);
        assert!((inside - 0.09245190558584318).abs() < 1e-12);
        assert!(inside > corners && range(means, (0.2, 0.8)) >= inside);
    }

    #[test]
    fn recorded_deribit_iv_box_includes_the_whole_strike_slice() {
        let source: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../rows/evidence/fixtures/deribit/ws_ticker_option.json"
        ))
        .unwrap();
        let row = &source["payload"]["params"]["data"];
        let forward = row["underlying_price"].as_f64().unwrap();
        let iv = |key: &str| row[key].as_f64().unwrap() / 100.0;
        // A one-day stress of the observed smile point, not a synthetic expiry assertion.
        let variance = |vol: f64| vol.powi(2) / 365.25;
        let observed = Lognormal::new(
            (forward, forward),
            (variance(iv("bid_iv")), variance(iv("ask_iv"))),
        )
        .unwrap();
        let (lower, upper) = observed.interval(46_500.0, 47_000.0).unwrap();
        assert!(lower > 0.0 && lower < upper && upper < 1.0);
        for j in 0..=100 {
            let v = iv("bid_iv") + (iv("ask_iv") - iv("bid_iv")) * f64::from(j) / 100.0;
            let s = variance(v).sqrt();
            let cdf = |k: f64| phi(((k / forward).ln() + 0.5 * s * s) / s);
            let p = cdf(47_000.0) - cdf(46_500.0);
            assert!(p >= lower - 1e-14 && p <= upper + 1e-14);
        }
        let at = Lognormal::new((forward, forward), (0.0, 0.0)).unwrap();
        assert_eq!(at.cdf(forward), (0.0, 1.0));
        assert!(Lognormal::new((forward, forward), (1.0, 0.0)).is_err());
    }
}
