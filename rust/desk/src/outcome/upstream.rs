//! Push forward ONE distribution on a published fixing through every claim reading it.
//! The joint atoms are the refinement of their payout partitions, never the Cartesian
//! product of independently priced claims. All statements here belong to K, not Γ.
pub(in crate::outcome) mod conditional;
pub(super) mod cross;
mod lognormal;
pub use lognormal::Lognormal;

use super::{
    credal::{At, Law},
    observation::{up, Calibrated, ClaimRegions, Program, Refusal, Series},
    Resolution,
};
use exact::num::{Cmp, Q};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, OnceLock};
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
    let error = up(error).add(&up(calibrated.measurement()));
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

#[derive(Clone, PartialEq)]
struct Reading {
    claims: Vec<(String, Key)>,
    regions: ClaimRegions,
    error: f64,
}

/// Claims on a common declared publisher, series, sampling window and rounding law.
struct Group {
    calibrated: Calibrated,
    readings: Vec<Reading>,
    partition: OnceLock<Arc<Partition>>,
}

type GroupKey = (Series, Program);

type Layouts = BTreeMap<GroupKey, Arc<Partition>>;

/// A branch's payout geometry is independent of prices, clock, guards
/// and calibration. Exact structural equality authorizes reuse across cuts.
#[derive(Clone, Default)]
pub(super) struct Partitions(Arc<Mutex<Layouts>>);

struct Partition {
    readings: Vec<Reading>,
    knots: Vec<Q>,
    atoms: Vec<Atom>,
}

#[derive(Default)]
struct Atom {
    at: Vec<At>,
    intervals: Vec<(usize, usize)>,
}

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
        let group = self
            .0
            .entry((series, calibrated.law.program.clone()))
            .and_modify(|group| group.calibrated.market.extend(&calibrated.market))
            .or_insert_with(|| Group {
                calibrated,
                readings: Vec::new(),
                partition: OnceLock::new(),
            });
        group.readings.push(Reading {
            claims: origins.iter().map(|o| (o.clone(), key.clone())).collect(),
            regions,
            error,
        });
    }

    #[cfg(test)]
    pub(super) fn shares_partition(&self, other: &Self) -> bool {
        self.0.iter().any(|(key, group)| {
            group
                .partition
                .get()
                .zip(other.0.get(key).and_then(|g| g.partition.get()))
                .is_some_and(|(a, b)| Arc::ptr_eq(a, b))
        })
    }

    pub(super) fn prepare(&self, retained: &Partitions) -> Result<(), Refusal> {
        let mut next = BTreeMap::new();
        for (key, group) in &self.0 {
            // classified(wire_fact): a joint partition requires at least two readings.
            if group.readings.len() < 2 {
                continue;
            }
            let existing = retained
                .0
                .lock()
                .map_err(|_| "joint partition interrupted")?
                .get(key)
                .filter(|p| p.readings == group.readings)
                .cloned();
            let partition = group.partition.get_or_init(|| match existing {
                Some(partition) => partition,
                None => group.compile(),
            });
            next.insert(key.clone(), partition.clone());
        }
        *retained
            .0
            .lock()
            .map_err(|_| "joint partition interrupted")? = next;
        Ok(())
    }

    pub(super) fn group_laws(
        &self,
        program: &Program,
        series: &Series,
        laws: &mut Vec<Law>,
    ) -> Result<(), Refusal> {
        if let Some(group) = self.0.get(&(series.clone(), program.clone())) {
            if group.readings.len() > 1 {
                group.push_forward(&group.calibrated, laws)?;
            }
        }
        Ok(())
    }

    #[cfg(test)]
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
        let common = up(calibrated.measurement());
        let error = self
            .readings
            .iter()
            .fold(common, |e, r| e.add(&up(r.error)));
        if error.compare(&Q::one()) != Cmp::Less {
            return Err("joint fixing measurement and authority errors cover the unit interval");
        }
        let partition = self.partition.get_or_init(|| self.compile());
        let distribution = Distribution::of(&partition.knots, calibrated)?;
        let masses: Vec<_> = partition
            .atoms
            .iter()
            .map(|atom| {
                atom.intervals.iter().fold(Q::zero(), |sum, &(start, end)| {
                    sum.add(&distribution.interval(start, end))
                })
            })
            .collect();
        // Ambiguous cells place no forced mass. The upper bound leaves that mass free.
        let total = masses.iter().fold(Q::zero(), |s, p| s.add(p));
        if total.compare(&Q::one()) == Cmp::Greater {
            return Err("inconsistent joint probability mass");
        }
        for (atom, mass) in partition.atoms.iter().zip(masses) {
            let lower = mass.sub(&error).max(&Q::zero());
            let upper = Q::one().sub(&total.sub(&mass)).add(&error).min(&Q::one());
            if lower.is_positive() || upper != Q::one() {
                laws.push(Law::World {
                    at: atom.at.clone(),
                    lower,
                    upper,
                });
            }
        }
        Ok(())
    }

    fn compile(&self) -> Arc<Partition> {
        let mut knots: Vec<Q> = self
            .readings
            .iter()
            .flat_map(|r| r.regions.knots.iter().cloned())
            .collect();
        knots.sort_by(order);
        knots.dedup();
        let mut atoms = BTreeMap::<Vec<u8>, Atom>::new();
        // Merge adjacent identical cells before differencing their CDF
        // bounds. Ambiguous cells break the run and force no mass.
        let mut previous: Option<Vec<u8>> = None;
        let mut start = 0;
        let cells = 2 * knots.len() + 1;
        for boundary in 0..=cells {
            let row = (boundary < cells)
                .then(|| self.row(&knots, boundary))
                .flatten();
            if previous.as_ref() == row.as_ref().map(|(id, _)| id) {
                continue;
            }
            if let Some(id) = previous.take() {
                atoms
                    .entry(id)
                    .or_default()
                    .intervals
                    .push((start, boundary));
            }
            start = boundary;
            if let Some((id, at)) = row {
                atoms.entry(id.clone()).or_default().at = at;
                previous = Some(id);
            }
        }
        Arc::new(Partition {
            readings: self.readings.clone(),
            knots,
            atoms: atoms.into_values().collect(),
        })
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
