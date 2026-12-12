//! Gaussian factor copula. For leg i, U_i = (epsilon_i + beta_i · Z) /
//! sqrt(1 + ||beta_i||²), with independent standard normal innovations and
//! shared continuous shocks Z. The YES event is U_i <= Phi^-1(p_i).
//! Conditional independence is a *model assumption*, not a support claim.
//! Integrate out private shocks analytically. Common random numbers keep
//! counterfactual reads comparable; no mutable random stream or outcome grid.
use super::{count, Error};
use std::collections::BTreeMap;

/// A loading names a common physical innovation, not a ticker feature. Signs
/// act on the YES event; selection of NO reverses the entire exposure.
#[derive(Clone)]
pub struct Exposure {
    pub yes: f64,
    pub select_yes: bool,
    pub loadings: BTreeMap<u64, f64>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Estimate {
    pub probability: f64,
    pub log_probability: f64,
    pub independent: f64,
    pub shared_factors: usize,
    /// Dispersion of antithetic pair means divided by sqrt(pair count).
    /// Numerical diagnostic only, never a calibration bound.
    pub integration_se: f64,
}

#[derive(Clone, Copy)]
pub struct Integration {
    pub pairs: usize,
    pub seed: u64,
}

fn cdf(x: f64) -> f64 {
    0.5 * libm::erfc(-x * std::f64::consts::FRAC_1_SQRT_2)
}

fn quantile(p: f64) -> f64 {
    // Bisect on the small tail, including for large positive thresholds.
    let tail = p.min(1.0 - p);
    let (mut a, mut b) = (-40.0, 0.0);
    for _ in 0..60 {
        let x = (a + b) * 0.5;
        if cdf(x) < tail {
            a = x;
        } else {
            b = x;
        }
    }
    if p < 0.5 {
        b
    } else {
        -b
    }
}

// SplitMix64 as a counter mixer. Each integral addresses the same draws by
// (factor, pair); adding an unrelated factor cannot renumber earlier draws.
fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
pub(super) fn normal(seed: u64, factor: u64, pair: usize) -> f64 {
    let sample = u64::from_le_bytes(pair.to_le_bytes());
    let x = seed
        ^ mix(factor.wrapping_add(0x9e3779b97f4a7c15))
        ^ mix(sample.wrapping_add(0xd1b54a32d192ed03));
    let uniform = |u| f64::from_bits((1023_u64 << 52) | (mix(u) >> 12)) - 1.0 + 2.0_f64.powi(-53);
    (-2.0 * uniform(x).ln()).sqrt() * (std::f64::consts::TAU * uniform(!x)).cos()
}

struct Conditional {
    threshold: f64,
    loading: Vec<(usize, f64)>,
}

/// Coefficients of product (hit_i + miss_i z) through z^m. Rescaling avoids
/// turning a long conjunction into a spurious impossibility in the log score.
fn log_mass(ps: impl Iterator<Item = f64>, work: &mut [f64]) -> Result<f64, Error> {
    work.fill(0.0);
    work[0] = 1.0;
    let mut log_scale = 0.0;
    for (n, p) in ps.enumerate() {
        if !(0.0..=1.0).contains(&p) {
            return Err(Error::Numerical);
        }
        for j in (1..=work.len().min(n + 2) - 1).rev() {
            work[j] = work[j] * p + work[j - 1] * (1.0 - p);
        }
        work[0] *= p;
        let total: f64 = work.iter().sum();
        if total == 0.0 {
            return Ok(f64::NEG_INFINITY);
        }
        if total < 1e-100 {
            log_scale += total.ln();
            for x in work.iter_mut() {
                *x /= total;
            }
        }
    }
    Ok((log_scale + work.iter().sum::<f64>().ln()).min(0.0))
}

fn hit(leg: &Exposure) -> f64 {
    if leg.select_yes {
        leg.yes
    } else {
        1.0 - leg.yes
    }
}

impl Integration {
    /// Probability of at most `misses` failed selections under the supplied
    /// binary statistical hypothesis. This is not a venue payoff evaluator.
    pub fn estimate(&self, legs: &[Exposure], misses: usize) -> Result<Estimate, Error> {
        if legs.is_empty() || misses >= legs.len() || self.pairs < 2 {
            return Err(Error::Dimension);
        }
        let mut uses = BTreeMap::<u64, usize>::new();
        for leg in legs {
            if !(0.0..=1.0).contains(&leg.yes) {
                return Err(Error::Numerical);
            }
            for (&index, &b) in &leg.loadings {
                if !b.is_finite() {
                    return Err(Error::Numerical);
                }
                if b != 0.0 && leg.yes > 0.0 && leg.yes < 1.0 {
                    *uses.entry(index).or_default() += 1;
                }
            }
        }
        let factors: BTreeMap<_, _> = uses
            .into_iter()
            .filter(|(_, n)| *n > 1)
            .enumerate()
            .map(|(slot, (name, _))| (name, slot))
            .collect();
        // Sort economic coordinates, not registry names. Reversing the RFQ
        // or renaming its legs must leave even the rounding order unchanged.
        let mut ordered: Vec<_> = legs.iter().collect();
        ordered.sort_by(|a, b| {
            hit(a)
                .total_cmp(&hit(b))
                .then(a.select_yes.cmp(&b.select_yes))
                .then_with(|| {
                    a.loadings
                        .iter()
                        .map(|(k, v)| (k, v.to_bits()))
                        .cmp(b.loadings.iter().map(|(k, v)| (k, v.to_bits())))
                })
        });
        let mut work = vec![0.0; misses + 1];
        let independent = log_mass(ordered.iter().map(|l| hit(l)), &mut work)?;
        if factors.is_empty() {
            return Ok(Estimate {
                probability: independent.exp(),
                log_probability: independent,
                independent: independent.exp(),
                shared_factors: 0,
                integration_se: 0.0,
            });
        }
        let mut fixed = Vec::new();
        let mut coupled = Vec::new();
        for leg in ordered {
            let p = hit(leg);
            let mut noise = 1.0;
            let mut loading = Vec::new();
            for (k, &b) in &leg.loadings {
                if let Some(&idx) = factors.get(k) {
                    loading.push((idx, if leg.select_yes { b } else { -b }));
                } else {
                    noise += b * b;
                }
            }
            if !noise.is_finite() {
                return Err(Error::Numerical);
            }
            if loading.is_empty() || p == 0.0 || p == 1.0 {
                fixed.push(p);
            } else {
                for (_, b) in &mut loading {
                    *b /= noise.sqrt();
                }
                let scale = (1.0 + loading.iter().map(|(_, b)| b * b).sum::<f64>()).sqrt();
                if !scale.is_finite() {
                    return Err(Error::Numerical);
                }
                coupled.push(Conditional {
                    threshold: scale * quantile(p),
                    loading,
                });
            }
        }
        let mut z = vec![0.0; factors.len()];
        let mut shift = vec![0.0; coupled.len()];
        let mut log_sum = f64::NEG_INFINITY;
        let (mut mean, mut ss) = (0.0, 0.0);
        for pair in 0..self.pairs {
            for (&k, &slot) in &factors {
                z[slot] = normal(self.seed, k, pair);
            }
            for (s, leg) in shift.iter_mut().zip(&coupled) {
                *s = leg.loading.iter().map(|&(j, b)| z[j] * b).sum();
            }
            let mut observation = 0.0;
            for orientation in [1.0, -1.0] {
                let ps = coupled
                    .iter()
                    .zip(&shift)
                    .map(|(l, s)| cdf(l.threshold + orientation * s));
                let log_p = log_mass(fixed.iter().copied().chain(ps), &mut work)?;
                if log_p.is_finite() {
                    let large = log_sum.max(log_p);
                    log_sum = large + (log_sum.min(log_p) - large).exp().ln_1p();
                }
                observation += log_p.exp() * 0.5;
            }
            let error = observation - mean;
            mean += error / count(pair + 1);
            ss += error * (observation - mean);
        }
        if !log_sum.is_finite() && independent.is_finite() {
            return Err(Error::Numerical);
        }
        let log_probability = (log_sum - (2.0 * count(self.pairs)).ln()).min(0.0);
        Ok(Estimate {
            probability: log_probability.exp(),
            log_probability,
            independent: independent.exp(),
            shared_factors: factors.len(),
            integration_se: (ss / count(self.pairs - 1) / count(self.pairs)).sqrt(),
        })
    }
}
