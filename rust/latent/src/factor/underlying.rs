//! Source-only RFQ read. A fixing, not a strike, owns the private innovation.
//! Within a fixing sweep the exact interval partition under the continuous
//! prior. Across fixings condition on common shocks, then convolve counts.
//! This is a binary observation hypothesis, never the venue's payout evaluator.
use super::surface::{Region, Sample, Series, Surface, Window};
use super::{count, selection, Error, Filter, Integration, Market, Source};
use exact::name::Agreement;
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Key, RfqDetails, View};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Fixing {
    pub measurement: Source,
    pub sample_ns: Vec<u64>,
}
struct Target {
    coordinate: Fixing,
    region: Region,
    available_ns: u64,
}
#[derive(Default)]
pub struct ProjectionBook {
    targets: BTreeMap<Market, Target>,
}
impl ProjectionBook {
    pub fn bind(
        &mut self,
        origin: String,
        listing: Key,
        coordinate: Fixing,
        region: Region,
        available_ns: u64,
    ) -> Result<(), Error> {
        if origin.is_empty()
            || listing.0.is_empty()
            || listing.1.is_empty()
            || coordinate.sample_ns.is_empty()
            || coordinate.sample_ns.windows(2).any(|p| p[1] <= p[0])
            || available_ns == 0
        {
            return Err(Error::Dimension);
        }
        let key = (origin, listing);
        if self.targets.contains_key(&key) {
            return Err(Error::DuplicateLeg);
        }
        self.targets.insert(
            key,
            Target {
                coordinate,
                region,
                available_ns,
            },
        );
        Ok(())
    }
    pub fn is_empty(&self) -> bool {
        self.targets.is_empty()
    }
}

pub struct SourceQuote {
    pub probability: f64,
    /// Same surfaces and payoff regions without *cross*-fixing shocks.
    pub uncoupled: f64,
    pub fixings: usize,
    pub source_seqs: Vec<u64>,
    pub integration_se: f64,
}
struct Group {
    regions: Vec<Region>,
    law: Surface,
    loading: BTreeMap<u64, f64>,
}
impl Filter {
    pub fn price_from_sources(
        &self,
        view: &View,
        origin: &str,
        parent: &Agreement,
        request: &RfqDetails,
        book: &ProjectionBook,
        integration: Integration,
    ) -> Result<SourceQuote, Error> {
        let now = view.last_stamp().ok_or(Error::MissingClock)?;
        let cut = view.cut_u64();
        if self.last_seq.is_some_and(|s| s >= cut) || cut <= self.first_sequence {
            return Err(Error::Chronology);
        }
        let misses = usize::from(request.allowed_leg_misses.ok_or(Error::MissingRule)?);
        if misses >= request.legs.len() || integration.pairs < 2 {
            return Err(Error::Dimension);
        }
        let mut groups = BTreeMap::<&Fixing, Vec<Region>>::new();
        let mut seen = BTreeSet::new();
        let mut lost = 0;
        for leg in &request.legs {
            let (claim, yes) = selection(view, parent, leg, &mut seen)?;
            if let Some(v) = &leg.yes_settlement_value {
                lost += usize::from(yes == v.is_zero());
                continue;
            }
            let t = book
                .targets
                .get(&(origin.to_owned(), scoped_key(claim.id())))
                .ok_or(Error::MissingDriver)?;
            if now.wall_ns <= t.available_ns {
                return Err(Error::Chronology);
            }
            let mut r = t.region;
            r.inside = r.inside == yes;
            groups.entry(&t.coordinate).or_default().push(r);
        }
        let mut used = BTreeSet::new();
        let mut active = Vec::new();
        for (fix, regions) in groups {
            let mut series = Series::default();
            let mut loading = BTreeMap::<u64, f64>::new();
            let mut prev = None;
            let mut previous_time = None;
            for &(stamp, seq, x) in self.drivers.levels(&fix.measurement)? {
                if seq >= cut
                    || stamp.wall_ns >= now.wall_ns
                    || stamp.monotonic_ns >= now.monotonic_ns
                {
                    return Err(Error::Chronology);
                }
                if previous_time == Some(stamp.wall_ns) {
                    return Err(Error::Chronology);
                }
                previous_time = Some(stamp.wall_ns);
                series.append(stamp.wall_ns, x)?;
                used.insert(seq);
                let bin = stamp.monotonic_ns / self.window.bucket_ns;
                if let Some(y) = prev {
                    if bin < now.monotonic_ns / self.window.bucket_ns {
                        *loading.entry(bin).or_default() += x - y;
                    }
                }
                prev = Some(x);
            }
            let samples = fix
                .sample_ns
                .iter()
                .map(|&at_ns| Sample { at_ns, weight: 1.0 })
                .collect::<Vec<_>>();
            let w = Window {
                lookback_ns: self.window.lookback_ns,
                max_gap_ns: self.window.max_age_ns,
                min_span_ns: self.window.lookback_ns / 2,
            };
            let law = series.project(now.wall_ns, &w, &samples)?;
            let norm = loading.values().fold(0.0_f64, |s, x| s.hypot(*x));
            if norm > 0.0 {
                for x in loading.values_mut() {
                    *x /= norm;
                }
            }
            active.push(Group {
                law,
                regions,
                loading,
            });
        }
        let mut q = SourceQuote {
            probability: 0.0,
            uncoupled: 0.0,
            fixings: active.len(),
            source_seqs: used.into_iter().collect(),
            integration_se: 0.0,
        };
        if lost > misses {
            return Ok(q);
        }
        let cap = misses - lost;
        q.uncoupled = joint(&active, cap, None)?;
        if active.len() < 2 {
            q.probability = q.uncoupled;
            return Ok(q);
        }
        let mut ss = 0.0;
        for i in 0..integration.pairs {
            let p = 0.5
                * (joint(&active, cap, Some((integration.seed, i, 1.0)))?
                    + joint(&active, cap, Some((integration.seed, i, -1.0)))?);
            let err = p - q.probability;
            q.probability += err / count(i + 1);
            ss += err * (p - q.probability);
        }
        q.integration_se = (ss / count(integration.pairs - 1) / count(integration.pairs)).sqrt();
        Ok(q)
    }
}

fn joint(groups: &[Group], cap: usize, draw: Option<(u64, usize, f64)>) -> Result<f64, Error> {
    let mut pmf = vec![0.0; cap + 1];
    pmf[0] = 1.0;
    for g in groups {
        let mut law = g.law;
        if let Some((seed, i, sign)) = draw {
            // One unit of private variance per measurement, *not* per leg.
            let mut scale = 1.0;
            let mut shift = 0.0;
            for (&axis, &b) in &g.loading {
                shift += b * super::copula::normal(seed, axis, i);
                scale += b * b;
            }
            law.variance /= scale;
            law.mean += sign * shift * law.variance.sqrt();
        }
        let mass = law.miss_distribution(&g.regions)?;
        for n in (0..=cap).rev() {
            pmf[n] = mass
                .iter()
                .take(n + 1)
                .enumerate()
                .map(|(j, p)| p * pmf[n - j])
                .sum();
        }
    }
    let p = pmf.iter().sum::<f64>();
    if !p.is_finite() || p > 1.0 + 64.0 * f64::EPSILON * count(groups.len() + 1) {
        return Err(Error::Numerical);
    }
    Ok(p.min(1.0))
}
