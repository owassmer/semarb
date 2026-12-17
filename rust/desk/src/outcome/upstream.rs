//! Push forward ONE distribution on a published fixing through every claim reading it.
//! The joint atoms are the refinement of their payout partitions, never the Cartesian
//! product of independently priced claims. All statements here belong to K, not Γ.
pub(in crate::outcome) mod conditional;
pub(super) mod cross;
mod lognormal;
pub use lognormal::Lognormal;

use super::{
    credal::{At, Law},
    observation::{grid_q, grid_q_cached, up_grid, Calibrated, ClaimRegions, Program, Refusal, Series, GRID},
    Resolution,
};
use exact::num::{Cmp, Q};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};
use view::{encoding::Encoded, Key};

/// One boundary of a CDF box on the exact `2^-60` integer grid (`0..=GRID`). Entry i is the CDF
/// immediately before elementary cell i. Separate left and right limits preserve atoms, including
/// those introduced by rounding, with zero big-integer rational allocations in the hot path.
struct Distribution {
    edges: Vec<(u64, u64)>,
    arbitrary: u64,
}

impl Distribution {
    fn of(knots: &[Q], calibrated: &Calibrated) -> Result<Self, Refusal> {
        let mut edges = Vec::with_capacity(2 * knots.len() + 2);
        edges.push((0, 0));
        for knot in knots {
            edges.push(calibrated.recorded_below_grid(knot, true)?);
            edges.push(calibrated.recorded_below_grid(knot, false)?);
        }
        edges.push((GRID, GRID));
        // Intersect with CDF monotonicity, never truncate a contradiction to zero width.
        let mut floor = 0u64;
        for (low, _) in &mut edges {
            if *low < floor {
                *low = floor;
            } else {
                floor = *low;
            }
        }
        let mut arbitrary = calibrated.arbitrary_mass_grid();
        let mut ceiling = GRID;
        for (low, high) in edges.iter_mut().rev() {
            if *high > ceiling {
                *high = ceiling;
            } else {
                ceiling = *high;
            }
            if *low > ceiling {
                return Err("inconsistent fixing CDF");
            }
            // Only reclaim the mass common to all unresolved CDF bands after
            // rounding and monotonicity. A realized crossing has no such band.
            if *high != 0 && *low != GRID {
                let width = *high - *low;
                if width < arbitrary {
                    arbitrary = width;
                }
            }
        }
        Ok(Self { edges, arbitrary })
    }

    /// The same arbitrary draw cannot be below L and above R. The structured
    /// CDF at L is at most high(L) - arbitrary. A deterministic endpoint
    /// already gives the one-sided bound with the uncertainty counted once.
    fn interval(&self, start: usize, end: usize) -> u64 {
        let left = self.edges[start].1;
        let right = self.edges[end].0;
        if left == 0 || right == GRID {
            return right - left;
        }
        let diff = i128::from(right) - i128::from(left) + i128::from(self.arbitrary);
        if diff <= 0 {
            0
        } else {
            u64::try_from(diff).expect("CDF interval fits u64")
        }
    }

    /// Sweep the possible mass across consecutive runs. Disconnected intervals share a
    /// probability budget: compute the upper bound from the forced mass of the complement.
    /// Between i and j, at least max(0, F_lo(j) - F_hi(i)) has to occur, even when the
    /// conditional variance yielding F_lo(j) lies strictly inside the model's domain.
    fn forced(&self, mut holds: impl FnMut(usize) -> bool) -> u128 {
        let mut mass = 0u128;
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
            mass += u128::from(self.interval(start, i));
        }
        mass
    }
}

pub(super) type GridBound = (Resolution, (u64, u64));

pub(super) fn marginal_grid(
    regions: &ClaimRegions,
    calibrated: &Calibrated,
    error: f64,
) -> Result<Vec<GridBound>, Refusal> {
    let distribution = Distribution::of(&regions.knots, calibrated)?;
    let mut distinct = Vec::new();
    for outcome in regions.cells.iter().flatten().flatten() {
        if !distinct.contains(&outcome) {
            distinct.push(outcome);
        }
    }
    // On measurement failure the entire fixing can move. Its probability bounds
    // lost mass once for any event, including both tails of a range.
    let error = i128::from(up_grid(error)) + i128::from(up_grid(calibrated.measurement()));
    let full = i128::from(GRID);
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
            let forced_true = i128::try_from(distribution.forced(|i| forced(i, true)))
                .expect("grid mass fits i128");
            let forced_false = i128::try_from(distribution.forced(|i| forced(i, false)))
                .expect("grid mass fits i128");
            let lower = u64::try_from((forced_true - error).clamp(0, full)).expect("grid bound");
            let upper =
                u64::try_from((full - forced_false + error).clamp(0, full)).expect("grid bound");
            (outcome.clone(), (lower, upper))
        })
        .collect())
}

type SingleAtom = Arc<[At]>;
type MarginalAtoms = (Resolution, Vec<SingleAtom>);
pub(super) type MarginalBound<'a> = (&'a [SingleAtom], u64, u64);

pub(super) fn marginal_grid_with_atoms<'a>(
    regions: &ClaimRegions,
    atoms: &'a [MarginalAtoms],
    calibrated: &Calibrated,
    error: f64,
) -> Result<Vec<MarginalBound<'a>>, Refusal> {
    let distribution = Distribution::of(&regions.knots, calibrated)?;
    // On measurement failure the entire fixing can move. Its probability bounds
    // lost mass once for any event, including both tails of a range.
    let error = i128::from(up_grid(error)) + i128::from(up_grid(calibrated.measurement()));
    let full = i128::from(GRID);
    Ok(atoms
        .iter()
        .map(|(outcome, targets)| {
            let forced = |i: usize, matches: bool| {
                let cell = &regions.cells[i];
                !cell.is_empty()
                    && cell
                        .iter()
                        .all(|r| r.as_ref().is_some_and(|x| (x == outcome) == matches))
            };
            let forced_true = i128::try_from(distribution.forced(|i| forced(i, true)))
                .expect("grid mass fits i128");
            let forced_false = i128::try_from(distribution.forced(|i| forced(i, false)))
                .expect("grid mass fits i128");
            let lower = u64::try_from((forced_true - error).clamp(0, full)).expect("grid bound");
            let upper =
                u64::try_from((full - forced_false + error).clamp(0, full)).expect("grid bound");
            (targets.as_slice(), lower, upper)
        })
        .collect())
}

pub(super) fn marginal(
    regions: &ClaimRegions,
    calibrated: &Calibrated,
    error: f64,
) -> Result<Vec<super::observation::ResolutionBound>, Refusal> {
    Ok(marginal_grid(regions, calibrated, error)?
        .into_iter()
        .map(|(outcome, (lo, hi))| (outcome, (grid_q(lo), grid_q(hi))))
        .collect())
}

#[derive(Clone)]
struct Reading {
    claims: Vec<(String, Key)>,
    regions: ClaimRegions,
    error: f64,
    single_atoms: OnceLock<Vec<MarginalAtoms>>,
}

impl PartialEq for Reading {
    fn eq(&self, other: &Self) -> bool {
        self.claims == other.claims && self.regions == other.regions && self.error == other.error
    }
}

impl Reading {
    fn single_atoms(&self) -> &[MarginalAtoms] {
        self.single_atoms.get_or_init(|| {
            let mut distinct = Vec::new();
            for outcome in self.regions.cells.iter().flatten().flatten() {
                if !distinct.contains(outcome) {
                    distinct.push(outcome.clone());
                }
            }
            distinct
                .into_iter()
                .map(|outcome| {
                    let targets = self
                        .claims
                        .iter()
                        .map(|(origin, key)| {
                            Arc::from([(origin.clone(), key.clone(), outcome.clone())])
                        })
                        .collect();
                    (outcome, targets)
                })
                .collect()
        })
    }
}

/// Claims on one measured statistic. Contract rounding belongs to the
/// individual reading and is pulled back before the shared draw is priced.
struct Group {
    calibrated: Calibrated,
    readings: Vec<Reading>,
    partition: OnceLock<Arc<Partition>>,
}

type GroupKey = (Series, Program);

struct Partition {
    knots: Vec<Q>,
    atoms: Vec<Atom>,
    /// True when at least one cell fixes a strict subset of readings while another reading is
    /// ambiguous (e.g. a mixed `TieOpen` + `HalfUp` exact tie). When false, every atom fixes all
    /// readings and atoms are pairwise disjoint.
    has_partial: bool,
}

type DefiniteRow = (Vec<u8>, Vec<At>, Vec<(usize, Q)>);

struct Atom {
    at: Arc<[At]>,
    intervals: Vec<(usize, usize)>,
    /// Runs of elementary cells that refute this atom (populated when `Partition::has_partial`).
    refuted: Vec<(usize, usize)>,
    /// For a strict partial atom (`assigned.len() < readings.len()`), the runs of strictly partial
    /// cells where this atom is the exact definite assignment. Empty for full atoms.
    partial_cells: Vec<(usize, usize)>,
}

impl Default for Atom {
    fn default() -> Self {
        Self {
            at: Arc::from([]),
            intervals: Vec::new(),
            refuted: Vec::new(),
            partial_cells: Vec::new(),
        }
    }
}

#[derive(Default)]
pub(super) struct Joint(BTreeMap<GroupKey, Group>);

impl Program {
    pub(super) fn measurement(&self) -> Self {
        let mut raw = self.clone();
        raw.rounding = None;
        raw
    }
}

// On the raw axis each reported knot contributes two transitions, into
// and out of equality. Coincident transitions skip unattainable prices.
// At a half tick, tie-breaking follows the fixing's declared rounding mode.
fn raw_regions(
    law: &super::observation::Law,
    regions: ClaimRegions,
) -> Result<ClaimRegions, Refusal> {
    let Some(round) = law.program.rounding else {
        return Ok(regions);
    };
    let unit = round.scale();
    let mut edges = Vec::new();
    for k in &regions.knots {
        edges.push(law.boundary(k, true)?);
        edges.push(law.boundary(k, false)?);
    }
    let mut knots = Vec::new();
    let mut cells = vec![regions.cells[0].clone()];
    let mut start = 0;
    while start < edges.len() {
        let boundary = &edges[start];
        let mut end = start + 1;
        while end < edges.len() && &edges[end] == boundary {
            end += 1;
        }
        knots.push(boundary.clone());
        let below_floor = boundary.mul(&unit.to_q()).floored().floor;
        let tie = match round.tie_excludes_below(&below_floor) {
            Some(false) => regions.cells[start].clone(),
            Some(true) => regions.cells[end].clone(),
            None => {
                let mut both = regions.cells[start].clone();
                both.extend_from_slice(&regions.cells[end]);
                both
            }
        };
        cells.push(tie);
        cells.push(regions.cells[end].clone());
        start = end;
    }
    Ok(ClaimRegions { knots, cells })
}

impl Joint {
    pub(super) fn add(
        &mut self,
        series: Series,
        mut calibrated: Calibrated,
        origins: &[String],
        key: Key,
        regions: ClaimRegions,
        error: f64,
    ) -> Result<(), Refusal> {
        let regions = raw_regions(&calibrated.law, regions)?;
        calibrated.law.program.rounding = None;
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
            single_atoms: OnceLock::new(),
        });
        Ok(())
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

    /// Compile only new or structurally changed payout partitions. The
    /// current joint holds the surviving groups, including unedited windows.
    pub(super) fn prepare(&self, previous: &Self) {
        for (key, group) in &self.0 {
            // classified(objective_output): a joint payout partition relates at least two readings.
            if group.readings.len() < 2 {
                continue;
            }
            group.partition.get_or_init(|| {
                match previous
                    .0
                    .get(key)
                    .filter(|prior| prior.readings == group.readings)
                    .and_then(|prior| prior.partition.get())
                {
                    Some(shared) => shared.clone(),
                    None => group.compile(),
                }
            });
        }
    }

    pub(super) fn replace(&mut self, series: &Series, programs: &BTreeSet<Program>, changes: Self) {
        changes.prepare(self);
        for program in programs {
            self.0.remove(&(series.clone(), program.clone()));
        }
        self.0.extend(changes.0);
    }

    pub(super) fn group_laws(
        &self,
        program: &Program,
        series: &Series,
        laws: &mut Vec<Law>,
        q_cache: &mut HashMap<u64, Q>,
    ) -> Result<(), Refusal> {
        if let Some(group) = self.0.get(&(series.clone(), program.clone())) {
            if group.readings.len() > 1 {
                group.push_forward(&group.calibrated, laws, q_cache)?;
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn extend(self, laws: &mut Vec<Law>, mut refuse: impl FnMut(&str)) {
        let mut q_cache = HashMap::new();
        for group in self.0.into_values() {
            if group.readings.len() > 1 {
                if let Err(why) = group.push_forward(&group.calibrated, laws, &mut q_cache) {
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
    fn push_forward(
        &self,
        calibrated: &Calibrated,
        laws: &mut Vec<Law>,
        q_cache: &mut HashMap<u64, Q>,
    ) -> Result<(), Refusal> {
        let full = u128::from(GRID);
        let common = u128::from(up_grid(calibrated.measurement()));
        let error = self
            .readings
            .iter()
            .fold(common, |e, r| e + u128::from(up_grid(r.error)));
        if error >= full {
            return Err("joint fixing measurement and authority errors cover the unit interval");
        }
        let partition = self.partition.get_or_init(|| self.compile());
        let distribution = Distribution::of(&partition.knots, calibrated)?;
        let masses: Vec<u128> = partition
            .atoms
            .iter()
            .map(|atom| {
                atom.intervals.iter().fold(0u128, |sum, &(start, end)| {
                    sum + u128::from(distribution.interval(start, end))
                })
            })
            .collect();
        if !partition.has_partial {
            // Disjoint full-assignment atoms: ambiguous cells place no forced mass.
            let total: u128 = masses.iter().copied().sum();
            if total > full {
                return Err("inconsistent joint probability mass");
            }
            for (atom, mass) in partition.atoms.iter().zip(masses) {
                let lower = if mass > error {
                    u64::try_from(mass - error).expect("grid bound")
                } else {
                    0
                };
                let upper = u64::try_from((full - (total - mass) + error).min(full))
                    .expect("grid bound");
                if lower > 0 || upper < GRID {
                    laws.push(Law::World {
                        at: atom.at.clone(),
                        lower: grid_q_cached(lower, q_cache),
                        upper: grid_q_cached(upper, q_cache),
                    });
                }
            }
            return Ok(());
        }
        // Partial-tie partition: each atom (full or partial) takes its own forced lower bound
        // across every cell that forces it, and its forced upper bound from cells that refute it.
        // A strict partial atom is emitted only when its strictly partial tie cells carry positive
        // forced mass; when continuous CDF mass on singleton tie points is zero, full atoms and
        // per-claim marginals already capture every constraint without redundant rows.
        for (atom, mass) in partition.atoms.iter().zip(masses) {
            if !atom.partial_cells.is_empty() {
                let tie_mass = atom.partial_cells.iter().fold(0u128, |sum, &(start, end)| {
                    sum + u128::from(distribution.interval(start, end))
                });
                if tie_mass == 0 {
                    continue;
                }
            }
            let refuted = atom.refuted.iter().fold(0u128, |sum, &(start, end)| {
                sum + u128::from(distribution.interval(start, end))
            });
            if mass + refuted > full {
                return Err("inconsistent joint probability mass");
            }
            let lower = if mass > error {
                u64::try_from(mass - error).expect("grid bound")
            } else {
                0
            };
            let upper = u64::try_from((full - refuted + error).min(full)).expect("grid bound");
            if lower > 0 || upper < GRID {
                laws.push(Law::World {
                    at: atom.at.clone(),
                    lower: grid_q_cached(lower, q_cache),
                    upper: grid_q_cached(upper, q_cache),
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
        let cells = 2 * knots.len() + 1;
        let cell_states: Vec<Vec<CellValue>> = (0..cells)
            .map(|i| self.cell_values(&knots, i))
            .collect();
        let has_partial = cell_states.iter().any(|row| {
            let fixed = row.iter().filter(|v| matches!(v, CellValue::Fixed(_))).count();
            fixed > 0 && fixed < row.len()
        });
        if !has_partial {
            let mut atoms = BTreeMap::<Vec<u8>, Atom>::new();
            // Merge adjacent identical cells before differencing their CDF
            // bounds. Ambiguous cells break the run and force no mass.
            let mut previous: Option<Vec<u8>> = None;
            let mut start = 0;
            for boundary in 0..=cells {
                let row = cell_states
                    .get(boundary)
                    .and_then(|state| self.definite_row(state));
                if previous.as_ref() == row.as_ref().map(|(id, _, _)| id) {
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
                if let Some((id, at, _)) = row {
                    atoms.entry(id.clone()).or_default().at = Arc::from(at);
                    previous = Some(id);
                }
            }
            return Arc::new(Partition {
                knots,
                atoms: atoms.into_values().collect(),
                has_partial: false,
            });
        }
        // Collect every distinct non-empty definite assignment (full or partial) across all cells.
        let mut specs = BTreeMap::<Vec<u8>, (Vec<At>, Vec<(usize, Q)>)>::new();
        for state in &cell_states {
            if let Some((id, at, assigned)) = self.definite_row(state) {
                specs.entry(id).or_insert((at, assigned));
            }
        }
        let runs = |pred: &dyn Fn(usize) -> bool| -> Vec<(usize, usize)> {
            let mut out = Vec::new();
            let mut i = 0;
            while i < cells {
                if !pred(i) {
                    i += 1;
                    continue;
                }
                let start = i;
                i += 1;
                while i < cells && pred(i) {
                    i += 1;
                }
                out.push((start, i));
            }
            out
        };
        let reading_count = self.readings.len();
        let atoms = specs
            .into_values()
            .map(|(at, assigned)| {
                let intervals = runs(&|i| {
                    assigned.iter().all(|(r, val)| matches!(&cell_states[i][*r], CellValue::Fixed(v) if v == val))
                });
                let refuted = runs(&|i| {
                    assigned.iter().any(|(r, val)| !cell_states[i][*r].admits(val))
                });
                let partial_cells = if assigned.len() < reading_count {
                    runs(&|i| {
                        let fixed = cell_states[i]
                            .iter()
                            .filter(|v| matches!(v, CellValue::Fixed(_)))
                            .count();
                        fixed == assigned.len()
                            && assigned.iter().all(|(r, val)| {
                                matches!(&cell_states[i][*r], CellValue::Fixed(v) if v == val)
                            })
                    })
                } else {
                    Vec::new()
                };
                Atom {
                    at: Arc::from(at),
                    intervals,
                    refuted,
                    partial_cells,
                }
            })
            .collect();
        Arc::new(Partition {
            knots,
            atoms,
            has_partial: true,
        })
    }

    fn cell_values(&self, knots: &[Q], i: usize) -> Vec<CellValue> {
        // classified(wire_fact): knot partition alternates open intervals and singleton points
        let stride = 2;
        self.readings
            .iter()
            .map(|reading| {
                let partition = &reading.regions;
                let local = match knots.get(i / stride) {
                    None => stride * partition.knots.len(),
                    Some(knot) => match partition.knots.binary_search_by(|k| order(k, knot)) {
                        Ok(j) => stride * j + i % stride,
                        Err(j) => stride * j,
                    },
                };
                let cell = &partition.cells[local];
                if cell.is_empty() {
                    return CellValue::Open;
                }
                let mut possible = Vec::new();
                for entry in cell {
                    let Some(Resolution::Determined(amount)) = entry else {
                        return CellValue::Open;
                    };
                    if !possible.contains(amount) {
                        possible.push(amount.clone());
                    }
                }
                match possible.as_slice() {
                    [only] => CellValue::Fixed(only.clone()),
                    _ => CellValue::Possible(possible),
                }
            })
            .collect()
    }

    fn definite_row(&self, state: &[CellValue]) -> Option<DefiniteRow> {
        let mut id = Vec::new();
        let mut at = Vec::new();
        let mut assigned = Vec::new();
        for (idx, (reading, value)) in self.readings.iter().zip(state).enumerate() {
            let CellValue::Fixed(amount) = value else {
                continue;
            };
            u64::try_from(idx).expect("reading index fits u64").encode(&mut id);
            amount.encode(&mut id);
            assigned.push((idx, amount.clone()));
            let result = Resolution::Determined(amount.clone());
            for (origin, listing) in &reading.claims {
                at.push((origin.clone(), listing.clone(), result.clone()));
            }
        }
        (!assigned.is_empty()).then_some((id, at, assigned))
    }
}

enum CellValue {
    Fixed(Q),
    Possible(Vec<Q>),
    Open,
}

impl CellValue {
    fn admits(&self, target: &Q) -> bool {
        match self {
            CellValue::Fixed(v) => v == target,
            CellValue::Possible(vs) => vs.contains(target),
            CellValue::Open => true,
        }
    }
}
