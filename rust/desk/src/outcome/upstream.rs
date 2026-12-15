//! Push forward ONE distribution on a published fixing through every claim reading it.
//! The joint atoms are the refinement of their payout partitions, never the Cartesian
//! product of independently priced claims. All statements here belong to K, not Γ.
pub(super) mod cross;
mod lognormal;
mod conditional;
pub use lognormal::Lognormal;

use super::{
    credal::{At, Law},
    observation::{up, Calibrated, ClaimRegions, Program, Refusal, Series, StatisticKey},
    Resolution,
};
use exact::num::{Cmp, Q};
use std::collections::BTreeMap;
use view::{encoding::Encoded, Key};

/// One boundary of a CDF box. Entry i is the CDF immediately before elementary cell i.
/// Separate left and right limits preserve atoms, including those introduced by rounding.
struct Distribution {
    edges: Vec<(Q, Q)>,
    arbitrary: Q,
}

impl Distribution {
    fn of(knots: &[Q], calibrated: &Calibrated) -> Result<Self, Refusal> {
        let mut edges = vec![(Q::zero(), Q::zero())];
        for knot in knots {
            edges.push(calibrated.recorded_below(knot, true)?);
            edges.push(calibrated.recorded_below(knot, false)?);
        }
        edges.push((Q::one(), Q::one()));
        // Intersect with CDF monotonicity, never truncate a contradiction to zero width.
        let mut floor = Q::zero();
        for (low, _) in &mut edges {
            floor = floor.max(low);
            *low = floor.clone();
        }
        let mut arbitrary = calibrated.arbitrary_mass();
        let mut ceiling = Q::one();
        for (low, high) in edges.iter_mut().rev() {
            ceiling = ceiling.min(high);
            if low.compare(&ceiling) == Cmp::Greater {
                return Err("inconsistent fixing CDF");
            }
            *high = ceiling.clone();
            // Only reclaim the mass common to all unresolved CDF bands after
            // rounding and monotonicity. A realized crossing has no such band.
            if !high.is_zero() && *low != Q::one() {
                arbitrary = arbitrary.min(&high.sub(low));
            }
        }
        Ok(Self { edges, arbitrary })
    }

    /// The same arbitrary draw cannot be below L and above R. The structured
    /// CDF at L is at most high(L) - arbitrary. A deterministic endpoint
    /// already gives the one-sided bound with the uncertainty counted once.
    fn interval(&self, start: usize, end: usize) -> Q {
        let left = &self.edges[start].1;
        let right = &self.edges[end].0;
        if left.is_zero() || *right == Q::one() {
            return right.sub(left);
        }
        right.sub(left).add(&self.arbitrary).max(&Q::zero())
    }

    /// Sweep the possible mass across consecutive runs. Disconnected intervals share a
    /// probability budget: compute the upper bound from the forced mass of the complement.
    /// Between i and j, at least max(0, F_lo(j) - F_hi(i)) has to occur, even when the
    /// conditional variance yielding F_lo(j) lies strictly inside the model's domain.
    fn forced(&self, mut holds: impl FnMut(usize) -> bool) -> Q {
        let mut mass = Q::zero();
        let mut i = 0;
        while i + 1 < self.edges.len() {
            if !holds(i) {
                i += 1;
                continue;
            }
            let start = i;
            i += 1;
            while i + 1 < self.edges.len() && holds(i) {
                i += 1;
            }
            mass = mass.add(&self.interval(start, i));
        }
        mass
    }
}

pub(super) fn marginal(
    regions: &ClaimRegions,
    calibrated: &Calibrated,
    error: f64,
) -> Result<Vec<super::observation::ResolutionBound>, Refusal> {
    let distribution = Distribution::of(&regions.knots, calibrated)?;
    let mut distinct = Vec::new();
    for outcome in regions.cells.iter().flatten().flatten() {
        if !distinct.contains(&outcome) {
            distinct.push(outcome);
        }
    }
    // On measurement failure the entire fixing can move. Its probability bounds
    // lost mass once for any event, including both tails of a range.
    let mut error = up(error).add(&up(calibrated.measurement()));
    if let Some((_,risk))=calibrated.schedule_risk(){
        error=error.add(&risk);
    }
    Ok(distinct
        .into_iter()
        .map(|outcome| {
            let forced = |i: usize, matches: bool| {
                let cell = &regions.cells[i];
                !cell.is_empty()
                    && cell
                        .iter()
                        .all(|r| r.as_ref().is_some_and(|x| (x == outcome) == matches))
            };
            let lower = distribution
                .forced(|i| forced(i, true))
                .sub(&error)
                .max(&Q::zero());
            let upper = Q::one()
                .sub(&distribution.forced(|i| forced(i, false)))
                .add(&error)
                .min(&Q::one());
            (outcome.clone(), (lower, upper))
        })
        .collect())
}

struct Reading {
    claims: Vec<(String, Key)>,
    regions: ClaimRegions,
    error: f64,
}

/// Claims on a common declared publisher, series, sampling window and rounding law.
struct Group {
    calibrated: Calibrated,
    readings: Vec<Reading>,
    schedules:BTreeMap<(String,Vec<u8>),Q>,
}

type GroupKey = (Series, Program, StatisticKey);

#[derive(Default)]
pub(super) struct Joint(BTreeMap<GroupKey, Group>);

impl Joint {
    pub(super) fn add(
        &mut self,
        series: Series,
        calibrated: Calibrated,
        origins: &[String],
        key: Key,
        regions: ClaimRegions,
        error: f64,
    ) {
        let schedule=calibrated.schedule_risk().map(|(k,p)|(k.clone(),p));
        let group = self
            .0
            .entry((series, calibrated.law.program.clone(),calibrated.statistic_key()))
            .and_modify(|group| group.calibrated.market.extend(&calibrated.market))
            .or_insert_with(|| Group {
                calibrated,
                readings: Vec::new(),
                schedules:BTreeMap::new(),
            });
        if let Some((key,risk))=schedule {
            group.schedules.insert(key,risk);
        }
        group.readings.push(Reading {
            claims: origins.iter().map(|o| (o.clone(), key.clone())).collect(),
            regions,
            error,
        });
    }

    pub(super) fn extend(self, laws: &mut Vec<Law>, mut refuse: impl FnMut(&str)) {
        for group in self.0.into_values() {
            if group.readings.len() > 1 {
                if let Err(why) = group.push_forward(&group.calibrated, laws) {
                    refuse(why);
                }
            }
        }
    }
}

fn order(a: &Q, b: &Q) -> std::cmp::Ordering {
    match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}

impl Group {
    fn push_forward(&self, calibrated: &Calibrated, laws: &mut Vec<Law>) -> Result<(), Refusal> {
        let common=self.schedules.values().fold(up(calibrated.measurement()), |e,risk|e.add(risk));
        let error = self.readings.iter().fold(common, |e, r| e.add(&up(r.error)));
        if error.compare(&Q::one()) != Cmp::Less {
            return Err("joint fixing measurement and authority errors cover the unit interval");
        }
        let mut knots: Vec<Q> = self
            .readings
            .iter()
            .flat_map(|r| r.regions.knots.iter().cloned())
            .collect();
        knots.sort_by(order);
        knots.dedup();
        let distribution = Distribution::of(&knots, calibrated)?;
        let mut rows = BTreeMap::<Vec<u8>, (Vec<At>, Q)>::new();
        let mut previous: Option<Vec<u8>> = None;
        let mut start = 0;
        // Sweep the ordered cells. Coalesce adjacent equal outcomes before differencing;
        // splitting a run at someone else's strike can otherwise lose its entire lower bound.
        for boundary in 0..distribution.edges.len() {
            let row = if boundary + 1 == distribution.edges.len() {
                None
            } else {
                self.row(&knots, boundary)
            };
            let key = row.as_ref().map(|(key, _)| key);
            if previous.as_ref() == key {
                continue;
            }
            if let Some(id) = previous.take() {
                let forced = distribution.interval(start, boundary);
                let (_, mass) = rows.get_mut(&id).ok_or("unindexed joint atom")?;
                *mass = mass.add(&forced);
            }
            start = boundary;
            if let Some((id, at)) = row {
                previous = Some(id.clone());
                rows.entry(id).or_insert((at, Q::zero()));
            }
        }
        // Ambiguous cells place no forced mass. The upper bound leaves that mass free.
        let total = rows.values().fold(Q::zero(), |s, (_, p)| s.add(p));
        if total.compare(&Q::one()) == Cmp::Greater {
            return Err("inconsistent joint probability mass");
        }
        for (at, mass) in rows.into_values() {
            let lower = mass.sub(&error).max(&Q::zero());
            let upper = Q::one().sub(&total.sub(&mass)).add(&error).min(&Q::one());
            if lower.is_positive() || upper != Q::one() {
                laws.push(Law::World { at, lower, upper });
            }
        }
        Ok(())
    }

    fn row(&self, knots: &[Q], i: usize) -> Option<(Vec<u8>, Vec<At>)> {
        // classified(wire_fact): knot partition alternates open intervals and singleton points
        let stride = 2;
        let mut id = Vec::new();
        let mut at = Vec::new();
        for reading in &self.readings {
            let partition = &reading.regions;
            let local = match knots.get(i / stride) {
                None => stride * partition.knots.len(),
                Some(knot) => match partition.knots.binary_search_by(|k| order(k, knot)) {
                    Ok(j) => stride * j + i % stride,
                    Err(j) => stride * j,
                },
            };
            let cell = &partition.cells[local];
            let result = cell.first()?.as_ref()?;
            if !cell.iter().all(|r| r.as_ref() == Some(result)) {
                return None;
            }
            let Resolution::Determined(amount) = result else {
                return None;
            };
            amount.encode(&mut id);
            for (origin, listing) in &reading.claims {
                at.push((origin.clone(), listing.clone(), result.clone()));
            }
        }
        Some((id, at))
    }
}
