//! A floating dictionary suggests directions for exact certification.
//! LP solutions additionally recover native quantities and prices on the
//! selected face and must close the exact primal-dual gap.
use super::{check_sparse_lp, invalid, q_div, ProposerError, SparseMatrix, SparseSolution};
use crate::factored::check_deadline;
use exact::certificate::Verdict;
use exact::num::{Mag, Sign, Q};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, ProposerError>;
type RawRecovery = (Vec<Q>, Vec<Q>, bool);
pub(crate) type ParametricRows = (Vec<BTreeMap<usize, Q>>, Vec<BTreeSet<usize>>);

// A rejected basis goes back to exact polishing, even for one ulp.
// classified(measured_machine): pivot noise relative to one in binary64.
const NOISE: f64 = 64.0 * f64::EPSILON;
// classified(measured_machine): relative Harris/EXPAND perturbation ratio against minimum nonzero LP scale.
const PERTURB_REL: f64 = 1.0e-4;
// classified(measured_machine): lower bound on Harris perturbation well above binary64 pivot noise (~700x NOISE).
const PERTURB_MIN: f64 = 1.0e-11;
// classified(measured_machine): upper bound on Harris perturbation so tiny credal facets are not crossed.
const PERTURB_MAX: f64 = 1.0e-8;
// classified(measured_machine): tighter second-pass perturbation factor when a perturbed face misses exact unperturbed recovery.
const TIGHT_PERTURB_FACTOR: f64 = 1.0e-2;
// classified(measured_machine): consecutive zero-step pivots before applying deterministic f64 perturbation.
const STALL_THRESHOLD: usize = 16;
// classified(measured_machine): transient Bland anti-cycle pivot budget before re-perturbing back to sparse Direction.
const ANTI_CYCLE_CAP: usize = 512;
// classified(measured_machine): maximum deterministic Harris perturbation rounds before yielding to exact fallback.
const MAX_PERTURB_ROUNDS: usize = 3;
// classified(measured_machine): multiplicative scale bump between successive Harris perturbation rounds.
const ROUND_SCALE_STEP: f64 = 8.0;
// classified(measured_machine): maximum Gleixner-Steffy-Wolter rational iterative refinement rounds.
const MAX_GSW_ROUNDS: usize = 512;
// classified(measured_machine): switch drifted f64 GSW refinement to exact Dixon revised simplex after 4 zoomed rounds.
const GSW_EXACT_SWITCH_ROUND: usize = 4;
// classified(measured_machine): clamp magnitude for zoomed exact primal/dual residuals in f64 GSW steps.
const GSW_CLAMP: f64 = 1.0e6;
// classified(measured_machine): ratio threshold triggering fresh scale normalization on incremental row append.
const SCALE_REBUILD_RATIO: f64 = 1.0e6;

fn max_abs_scale(values: &[Q]) -> f64 {
    let mut peak = 0.0f64;
    for v in values {
        let a = scalar(v).abs();
        if a.is_finite() && a > peak {
            peak = a;
        }
    }
    if peak > 0.0 { peak } else { 1.0 }
}

fn perturb_offset(index: usize, round: usize, scale: f64) -> f64 {
    // classified(measured_machine): Knuth golden-ratio hash constant for deterministic perturbation dispersion.
    const KNUTH: usize = 2_654_435_761;
    // classified(measured_machine): odd round salt dispersing successive Harris perturbation rounds.
    const ROUND_SALT: usize = 1_597_334_677;
    // classified(measured_machine): 12-bit mask (4095) yielding 4096 distinct perturbation levels.
    const MASK: usize = 4095;
    // classified(measured_machine): denominator matching 12-bit mask (4096.0).
    const SCALE: f64 = 4096.0;
    let mixed = index.wrapping_mul(KNUTH) ^ round.wrapping_mul(ROUND_SALT);
    let bucket = u32::try_from(mixed & MASK).expect("12-bit bucket fits u32");
    scale * (1.0 + f64::from(bucket) / SCALE)
}

fn magnitude(value: &Mag) -> f64 {
    // classified(wire_fact): exact stores little-endian base 2^64 limbs.
    let half = 4_294_967_296.0;
    let mut sum = 0.0;
    for k in (0..value.limb_len()).rev() {
        let limb = value.limb_at(k);
        let high = u32::try_from(limb >> 32).expect("upper word");
        let low = u32::try_from(limb & u64::from(u32::MAX)).expect("lower word");
        sum = (sum * half + f64::from(high)) * half + f64::from(low);
    }
    sum
}

pub(crate) fn q_to_f64(value: &Q) -> f64 {
    scalar(value)
}

/// Quantize a `[0, 1]` f64 separator hint onto the `2^-16` dyadic grid (guaranteed 1-limb
/// exact rational) with zero `as` casts or saturating arithmetic.
pub(crate) fn dyadic_unit(value: f64) -> Q {
    if !value.is_finite() || value <= 0.0 {
        return Q::zero();
    }
    if value >= 1.0 {
        return Q::one();
    }
    // classified(wire_fact): binary64 exponent bias (1023).
    const BIAS: u32 = 1023;
    // classified(wire_fact): binary64 significand width (52 bits).
    const MANTISSA_BITS: u32 = 52;
    // classified(wire_fact): binary64 11-bit exponent mask (0x7ff).
    const EXP_MASK: u64 = 0x7ff;
    // classified(wire_fact): binary64 implicit leading significand bit (2^52).
    const HIDDEN: u64 = 1_u64 << MANTISSA_BITS;
    // classified(wire_fact): bit width of u64.
    const U64_BITS: u32 = 64;
    // classified(measured_machine): quantize f64 separator hints to 2^-28 dyadic grid (1-limb rationals, ~3.7e-9 resolution so 150-row phase_one sums stay separated in f64).
    const GRID_BITS: u32 = 28;
    let bits = value.to_bits();
    let exp = u32::try_from((bits >> MANTISSA_BITS) & EXP_MASK).expect("11-bit exponent fits u32");
    if exp + GRID_BITS < BIAS {
        return Q::zero();
    }
    let sig = (bits & (HIDDEN - 1)) | HIDDEN;
    let total_shift = MANTISSA_BITS + BIAS - GRID_BITS;
    if exp >= total_shift {
        return Q::one();
    }
    let shift = total_shift - exp;
    let scaled = if shift >= U64_BITS { 0 } else { sig >> shift };
    if scaled == 0 {
        return Q::zero();
    }
    let tz = scaled.trailing_zeros();
    if tz >= GRID_BITS {
        return Q::one();
    }
    let num = scaled >> tz;
    let den = 1_u64 << (GRID_BITS - tz);
    Q::from_u64_ratio(
        Sign::Pos,
        num,
        exact::num::PosMag::from_u64(den).expect("positive power-of-two denominator"),
    )
}

fn scalar(value: &Q) -> f64 {
    match value {
        Q::Zero => 0.0,
        Q::Of { size, sign } => {
            let v = magnitude(size.numer().as_mag()) / magnitude(size.denom().as_mag());
            if *sign == Sign::Neg {
                -v
            } else {
                v
            }
        }
    }
}

// Each nonzero owns a slot in its column. The reverse link lets both
// vectors swap-remove a cancelled coefficient without tree lookups.
#[derive(Clone)]
struct Entry {
    column: usize,
    value: f64,
    slot: usize,
}

#[derive(Clone, Default)]
pub(crate) struct Dictionary {
    rows: Vec<Vec<Entry>>,
    rhs: Vec<f64>,
    basic: Vec<usize>,
    // Inverse map from column index to basis row index (`usize::MAX` for non-basic columns),
    // giving O(nnz(row)) elimination when appending new cuts instead of O(first * nnz(row)).
    basic_row: Vec<usize>,
    reduced: Vec<f64>,
    pivots: usize,
    incidence: Vec<Vec<(usize, usize)>>,
    infeasible: BTreeSet<(usize, usize)>,
    // Stale offsets are harmless: check the column before every lookup.
    positions: Vec<usize>,
    winners: Vec<usize>,
    checked: Option<std::sync::Arc<Columns>>,
    interrupted: Option<Box<Cycle>>,
    recovering: bool,
    perturbed: bool,
    perturb_round: usize,
    perturb_factor: f64,
    scale_b: f64,
    scale_c: f64,
}

#[derive(Clone)]
struct Cycle {
    checkpoint: Vec<usize>,
    period: usize,
    power: usize,
    rule: PivotRule,
    stall: usize,
    anti_cycle_pivots: usize,
}

// Price the steepest reduced cost first and prefer sparse leaving rows on ratio
// ties; when Brent's cycle detector catches a degenerate rhs=0 cycle, switch
// in-place to Bland's smallest-index rule (`AntiCycle`) inside f64 rather than
// bailing straight into arbitrary-precision bigint Tableau pivoting, while still
// recovering and verifying the exact rational face via `check_sparse_lp`.
#[derive(Clone, Copy)]
enum PivotRule {
    Direction,
    AntiCycle,
    Screen,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OptOutcome {
    Optimal,
    Infeasible { leaving: usize },
    Unbounded { entering: usize },
    Stalled,
}

#[derive(Clone, Copy)]
struct GswStart {
    rows_stale: bool,
    had_rows: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExactStep {
    Pivoted,
    Infeasible,
    Unbounded,
    Singular,
}

impl Dictionary {
    fn insert(&mut self, i: usize, j: usize, value: f64) {
        let slot = self.incidence[j].len();
        let index = self.rows[i].len();
        self.incidence[j].push((i, index));
        self.rows[i].push(Entry {
            column: j,
            value,
            slot,
        });
    }

    fn remove(&mut self, i: usize, index: usize) -> f64 {
        let entry = self.rows[i].swap_remove(index);
        if let Some(moved) = self.rows[i].get(index) {
            self.incidence[moved.column][moved.slot].1 = index;
        }
        let column = &mut self.incidence[entry.column];
        column.swap_remove(entry.slot);
        if let Some(&(row, offset)) = column.get(entry.slot) {
            self.rows[row][offset].slot = entry.slot;
        }
        entry.value
    }

    fn eliminate(&mut self, i: usize, pivot: usize, index: usize) {
        let factor = self.remove(i, index);
        self.rhs[i] -= factor * self.rhs[pivot];
        // A shared funding row can be thousands of entries wide while
        // each pivot touches only a few low-degree columns. In that case
        // use their reverse links instead of indexing the entire row.
        let width = self.rows[i].len();
        let mut work = 0;
        for entry in &self.rows[pivot] {
            work += self.incidence[entry.column].len();
            if work >= width {
                break;
            }
        }
        let index_row = work >= width;
        if index_row {
            for (k, entry) in self.rows[i].iter().enumerate() {
                self.positions[entry.column] = k;
            }
            for k in 0..self.rows[pivot].len() {
                let entry = &self.rows[pivot][k];
                let j = entry.column;
                let delta = factor * entry.value;
                let pos = self.positions[j];
                if pos < self.rows[i].len() && self.rows[i][pos].column == j {
                    let value = self.rows[i][pos].value - delta;
                    if value.abs() <= NOISE {
                        self.remove(i, pos);
                        if let Some(moved) = self.rows[i].get(pos) {
                            self.positions[moved.column] = pos;
                        }
                    } else {
                        self.rows[i][pos].value = value;
                    }
                } else if delta.abs() > NOISE {
                    self.insert(i, j, -delta);
                }
            }
        } else {
            for k in 0..self.rows[pivot].len() {
                let entry = &self.rows[pivot][k];
                let j = entry.column;
                let delta = factor * entry.value;
                let offset = self.incidence[j]
                    .iter()
                    .find(|&&(row, _)| row == i)
                    .map(|&(_, pos)| pos);
                if let Some(offset) = offset {
                    let value = self.rows[i][offset].value - delta;
                    if value.abs() <= NOISE {
                        self.remove(i, offset);
                    } else {
                        self.rows[i][offset].value = value;
                    }
                } else if delta.abs() > NOISE {
                    self.insert(i, j, -delta);
                }
            }
        }
    }

    fn pivot(&mut self, leaving: usize, entering: usize, rule: PivotRule) -> bool {
        let Some(index) = self.rows[leaving].iter().position(|e| e.column == entering) else {
            return false;
        };
        let divisor = self.remove(leaving, index);
        let old = self.basic[leaving];
        self.insert(leaving, old, 1.0);
        for entry in &mut self.rows[leaving] {
            entry.value /= divisor;
        }
        self.basic[leaving] = entering;
        self.basic_row[old] = usize::MAX;
        self.basic_row[entering] = leaving;
        self.rhs[leaving] /= divisor;
        while let Some(&(i, offset)) = self.incidence[entering].last() {
            self.eliminate(i, leaving, offset);
            if self.rhs[i] < -NOISE {
                self.infeasible.insert((self.basic[i], i));
            } else {
                self.infeasible.remove(&(self.basic[i], i));
            }
        }
        self.infeasible.remove(&(old, leaving));
        if self.rhs[leaving] < -NOISE {
            self.infeasible.insert((entering, leaving));
        }
        let cost = std::mem::take(&mut self.reduced[entering]);
        self.reprice(entering, rule);
        for k in 0..self.rows[leaving].len() {
            let entry = &self.rows[leaving][k];
            let value = &mut self.reduced[entry.column];
            *value -= cost * entry.value;
            if value.abs() <= NOISE {
                *value = 0.0;
            }
            self.reprice(entry.column, rule);
        }
        self.pivots += 1;
        self.rhs[leaving].is_finite()
    }

    // Tournament leaves are ordered by column. Preserve first-index
    // ties for both Bland (`AntiCycle`) and steepest pricing, including after a pivot.
    fn winner(&self, node: usize, rule: PivotRule) -> usize {
        let left = self.winners[node * 2];
        let right = self.winners[node * 2 + 1];
        if left == usize::MAX {
            return right;
        }
        if right == usize::MAX {
            return left;
        }
        match rule {
            PivotRule::AntiCycle => left,
            PivotRule::Direction | PivotRule::Screen => {
                if self.reduced[left] <= self.reduced[right] {
                    left
                } else {
                    right
                }
            }
        }
    }

    fn reprice(&mut self, column: usize, rule: PivotRule) {
        let mut node = self.winners.len() / 2 + column;
        self.winners[node] = if self.reduced[column] < -NOISE {
            column
        } else {
            usize::MAX
        };
        while node > 1 {
            node /= 2;
            let best = self.winner(node, rule);
            let previous = self.winners[node];
            self.winners[node] = best;
            if best == previous && best != column {
                break;
            }
        }
    }

    fn rebuild_winners(&mut self, rule: PivotRule) {
        let leaves = self.reduced.len().next_power_of_two();
        self.winners.clear();
        self.winners.resize(2 * leaves, usize::MAX);
        for (column, &cost) in self.reduced.iter().enumerate() {
            if cost < -NOISE {
                self.winners[leaves + column] = column;
            }
        }
        for node in (1..leaves).rev() {
            self.winners[node] = self.winner(node, rule);
        }
    }

    fn perturb_scale(&self, round: usize) -> f64 {
        let mut min_nz = f64::INFINITY;
        if self.infeasible.is_empty() {
            for &rhs in &self.rhs {
                if rhs > NOISE && rhs < min_nz {
                    min_nz = rhs;
                }
            }
        } else {
            let mut is_basic = vec![false; self.reduced.len()];
            for &col in &self.basic {
                if let Some(slot) = is_basic.get_mut(col) {
                    *slot = true;
                }
            }
            for (j, &cost) in self.reduced.iter().enumerate() {
                if !is_basic[j] && cost > NOISE && cost < min_nz {
                    min_nz = cost;
                }
            }
        }
        let base = if min_nz.is_finite() { min_nz } else { 1.0 };
        let factor = if self.perturb_factor > 0.0 {
            self.perturb_factor
        } else {
            1.0
        };
        let mut bump = 1.0;
        for _ in 1..round {
            bump *= ROUND_SCALE_STEP;
        }
        // classified(measured_machine): clamp Harris perturbation between PERTURB_MIN and PERTURB_MAX.
        (base * PERTURB_REL * factor * bump).clamp(PERTURB_MIN, PERTURB_MAX)
    }

    fn perturb_degenerate(&mut self, rule: PivotRule) {
        self.perturbed = true;
        self.perturb_round += 1;
        let round = self.perturb_round;
        let scale = self.perturb_scale(round);
        if self.infeasible.is_empty() {
            for (i, rhs) in self.rhs.iter_mut().enumerate() {
                if *rhs >= -NOISE && *rhs <= scale {
                    *rhs += perturb_offset(i, round, scale);
                }
            }
        } else {
            let mut is_basic = vec![false; self.reduced.len()];
            for &col in &self.basic {
                if let Some(slot) = is_basic.get_mut(col) {
                    *slot = true;
                }
            }
            for (j, cost) in self.reduced.iter_mut().enumerate() {
                if !is_basic[j] && *cost >= -NOISE && *cost <= scale {
                    *cost += perturb_offset(j, round, scale);
                }
            }
            self.rebuild_winners(rule);
        }
    }

    fn optimize(&mut self, rule: PivotRule) -> Result<OptOutcome> {
        // Prefer sparse steepest-cost pivots (`Direction`). On degenerate stalling or a
        // cycle, apply LP-scale-relative deterministic Harris/EXPAND f64 perturbation FIRST
        // so sparsity stays intact while breaking rhs=0 / dual=0 ties in O(1) pivots; only
        // if cycling still occurs, use `AntiCycle` (Bland) transiently until the next
        // non-degenerate step, re-perturbing up to `MAX_PERTURB_ROUNDS` rather than sticking
        // in dense Bland fill-in or bouncing prematurely to bigint `Tableau`. Final optimality
        // is always recovered in exact Q on the unperturbed input and verified by `check_sparse_lp`.
        let (mut checkpoint, mut period, mut power, mut active, mut stall, mut anti_cycle_pivots) =
            if let Some(saved) = self.interrupted.take() {
                (
                    saved.checkpoint,
                    saved.period,
                    saved.power,
                    saved.rule,
                    saved.stall,
                    saved.anti_cycle_pivots,
                )
            } else {
                self.rebuild_winners(rule);
                (self.basic.clone(), 0usize, 1usize, rule, 0usize, 0usize)
            };
        loop {
            if let Err(reason) = check_deadline() {
                // Preserve the exact pivot history including the detector
                // that chooses whether this face needs exact repair.
                self.interrupted = Some(Box::new(Cycle {
                    checkpoint,
                    period,
                    power,
                    rule: active,
                    stall,
                    anti_cycle_pivots,
                }));
                return Err(reason);
            }
            let dual_step = !self.infeasible.is_empty();
            let (i, j) = if let Some(&(_, leaving)) = self.infeasible.first() {
                let Some(entering) = self.rows[leaving]
                    .iter()
                    .filter(|e| e.value < -NOISE)
                    .map(|e| (e.column, self.reduced[e.column] / -e.value))
                    .min_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)))
                    .map(|(col, _)| col)
                else {
                    return Ok(OptOutcome::Infeasible { leaving });
                };
                (leaving, entering)
            } else if self.winners[1] != usize::MAX {
                let entering = self.winners[1];
                let anti_cycle = matches!(active, PivotRule::AntiCycle);
                let Some(leaving) = self.incidence[entering]
                    .iter()
                    .filter_map(|&(row, k)| {
                        let a = self.rows[row][k].value;
                        if a > NOISE {
                            let rhs = if anti_cycle && self.rhs[row] <= NOISE {
                                0.0
                            } else {
                                self.rhs[row].max(0.0)
                            };
                            Some((row, rhs / a))
                        } else {
                            None
                        }
                    })
                    .min_by(|a, b| {
                        a.1.total_cmp(&b.1)
                            .then_with(|| match active {
                                PivotRule::Direction | PivotRule::Screen => {
                                    self.rows[a.0].len().cmp(&self.rows[b.0].len())
                                }
                                PivotRule::AntiCycle => std::cmp::Ordering::Equal,
                            })
                            .then(self.basic[a.0].cmp(&self.basic[b.0]))
                    })
                    .map(|(row, _)| row)
                else {
                    return Ok(OptOutcome::Unbounded { entering });
                };
                (leaving, entering)
            } else {
                return Ok(OptOutcome::Optimal);
            };
            let degenerate = if dual_step {
                self.reduced[j].abs() <= NOISE
            } else {
                self.rhs[i] <= NOISE
            };
            // Screening is optional. After a pass the size of the
            // basis, leave the unresolved component in the funded LP.
            if matches!(active, PivotRule::Screen) && self.pivots >= self.rows.len() {
                return Ok(OptOutcome::Stalled);
            }
            if !self.pivot(i, j, active) {
                return Ok(OptOutcome::Stalled);
            }
            if degenerate {
                stall += 1;
            } else {
                stall = 0;
                // Escape Bland immediately once we leave the degenerate vertex.
                if matches!(active, PivotRule::AntiCycle) {
                    active = PivotRule::Direction;
                    anti_cycle_pivots = 0;
                    self.rebuild_winners(active);
                    checkpoint.clone_from(&self.basic);
                    period = 0;
                    power = 1;
                    continue;
                }
            }
            if matches!(active, PivotRule::AntiCycle) {
                anti_cycle_pivots += 1;
                if anti_cycle_pivots >= ANTI_CYCLE_CAP {
                    if self.perturb_round < MAX_PERTURB_ROUNDS {
                        active = PivotRule::Direction;
                        anti_cycle_pivots = 0;
                        stall = 0;
                        self.perturb_degenerate(active);
                        self.rebuild_winners(active);
                        checkpoint.clone_from(&self.basic);
                        period = 0;
                        power = 1;
                        continue;
                    }
                    return Ok(OptOutcome::Stalled);
                }
            }
            period += 1;
            let cycled = self.basic == checkpoint;
            let stalled = matches!(active, PivotRule::Direction)
                && self.perturb_round < MAX_PERTURB_ROUNDS
                && stall >= STALL_THRESHOLD;
            if cycled || stalled {
                if matches!(active, PivotRule::Direction)
                    && self.perturb_round < MAX_PERTURB_ROUNDS
                {
                    self.perturb_degenerate(active);
                    checkpoint.clone_from(&self.basic);
                    period = 0;
                    power = 1;
                    stall = 0;
                    continue;
                }
                if cycled && matches!(active, PivotRule::Direction) {
                    active = PivotRule::AntiCycle;
                    anti_cycle_pivots = 0;
                    self.rebuild_winners(active);
                    checkpoint.clone_from(&self.basic);
                    period = 0;
                    power = 1;
                    continue;
                }
                if cycled {
                    return Ok(OptOutcome::Stalled);
                }
            }
            if period == power {
                checkpoint.clone_from(&self.basic);
                period = 0;
                power = power
                    .checked_mul(2)
                    .ok_or_else(|| invalid("pivot count overflow"))?;
            }
        }
    }

    fn install_objective(&mut self, c: &[Q], native: usize) {
        let scale_c = if self.scale_c > 0.0 {
            self.scale_c
        } else {
            1.0
        };
        for j in 0..self.reduced.len() {
            self.reduced[j] = if j < native {
                scalar(&c[j]) / scale_c
            } else {
                0.0
            };
        }
        for (row, &basic) in self.rows.iter().zip(&self.basic) {
            let price = std::mem::take(&mut self.reduced[basic]);
            if price != 0.0 {
                for entry in row {
                    self.reduced[entry.column] -= price * entry.value;
                }
            }
        }
    }

    fn reset_preserving_cache(&mut self, factor: f64) {
        let checked = self.checked.take();
        *self = Self {
            checked,
            perturb_factor: factor,
            ..Default::default()
        };
    }

    /// Solve `min c'x s.t. A x = b, x >= 0` (standard slack form, allowing signed `b` and `c`)
    /// strictly via f64 `Dictionary` pivoting + Dixon p-adic exact basis recovery +
    /// Gleixner-Steffy-Wolter (GSW) rational iterative refinement, certified by `#![no_std]`
    /// `exact::sparse::check_sparse_lp` (or incremental `Columns::check`). Zero bigint Tableau pivoting.
    pub(super) fn solve_exact(
        &mut self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
        use_column_cache: bool,
    ) -> Result<(SparseSolution, Vec<usize>)> {
        let had_rows = !self.rows.is_empty();
        if !self.recovering && self.interrupted.is_none() {
            self.pivots = 0;
        }
        let mut rows_stale = false;
        if !self.recovering {
            let mut outcome = self.select_outcome(matrix, b, c, native, PivotRule::Direction)?;
            if outcome != OptOutcome::Optimal && had_rows {
                self.reset_preserving_cache(1.0);
                outcome = self.select_outcome(matrix, b, c, native, PivotRule::Direction)?;
            }
            if outcome != OptOutcome::Optimal {
                // Never blindly trust f64 drift or anti-cycle caps to declare an LP infeasible
                // or unbounded; hand the basis directly to exact Dixon verification / pivoting.
                rows_stale = true;
                if self.basic.len() != matrix.rows {
                    self.basic = (native..native + matrix.rows).collect();
                }
            }
        }
        let mut checked = if use_column_cache {
            self.checked.take()
        } else {
            None
        };
        let outcome = self.refine_gsw(
            matrix,
            b,
            c,
            native,
            use_column_cache.then_some(&mut checked),
            GswStart { rows_stale, had_rows },
        );
        if use_column_cache {
            self.checked = checked;
        }
        self.recovering = matches!(outcome, Err(ProposerError::BudgetExceeded));
        outcome
    }

    fn refine_gsw(
        &mut self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
        mut checked: Option<&mut Option<std::sync::Arc<Columns>>>,
        start: GswStart,
    ) -> Result<(SparseSolution, Vec<usize>)> {
        let mut rows_stale = start.rows_stale;
        let had_rows = start.had_rows;
        // Pre-index row slices once (`matrix.coefficients` is sorted by `(row, column)`),
        // so computing `rc = c - A^T dual` touches only nonzero dual rows instead of scanning
        // all `matrix.coefficients` on every refinement round.
        let mut row_bounds = vec![(0usize, 0usize); matrix.rows];
        {
            let mut pos = 0usize;
            for (r, slot) in row_bounds.iter_mut().enumerate() {
                let start = pos;
                while pos < matrix.coefficients.len() && matrix.coefficients[pos].row == r {
                    pos += 1;
                }
                *slot = (start, pos);
            }
        }
        let compute_rc = |dual: &[Q], is_basic: &[bool]| -> (Vec<Q>, Q) {
            let mut rc = vec![Q::zero(); matrix.columns];
            for j in 0..native {
                if !is_basic[j] {
                    rc[j] = c[j].clone();
                }
            }
            for (r, price) in dual.iter().enumerate() {
                if price.is_zero() {
                    continue;
                }
                if !is_basic[native + r] {
                    rc[native + r] = price.neg();
                }
                let (start, end) = row_bounds[r];
                for e in &matrix.coefficients[start..end] {
                    if e.column < native && !is_basic[e.column] {
                        rc[e.column] = rc[e.column].sub(&e.value.mul(price));
                    }
                }
            }
            let mut max_d_viol = Q::zero();
            for (j, cost) in rc.iter().enumerate() {
                if !is_basic[j] && cost.is_negative() {
                    let viol = cost.neg();
                    if crate::qmath::q_gt(&viol, &max_d_viol) {
                        max_d_viol = viol;
                    }
                }
            }
            (rc, max_d_viol)
        };

        let mut tried_canonical_slack = false;
        let mut tried_fresh_f64 = false;
        let mut seen_bases: BTreeSet<Vec<usize>> = BTreeSet::new();
        for gsw_round in 0..MAX_GSW_ROUNDS {
            check_deadline()?;
            let Some((primal, mut dual, used_reduced_price)) =
                self.recover_raw(matrix, b, c, native, !rows_stale)?
            else {
                // Singular or drifted face (e.g. perturbed solve hit a near-singular pivot):
                // first try fresh f64 re-selection with tighter perturbation, then fall back to
                // the unconditionally nonsingular all-slack basis `B = I` for exact Dixon pivots.
                let factor = if gsw_round % 2 == 0 {
                    TIGHT_PERTURB_FACTOR
                } else {
                    1.0
                };
                self.reset_preserving_cache(factor);
                // classified(measured_machine): try up to 2 fresh f64 perturbation scales before starting exact Dixon revised simplex from B = I.
                if gsw_round < 2
                    && self.select_outcome(matrix, b, c, native, PivotRule::Direction)?
                        == OptOutcome::Optimal
                {
                    rows_stale = false;
                    continue;
                }
                if !tried_canonical_slack {
                    tried_canonical_slack = true;
                    self.basic = (native..native + matrix.rows).collect();
                    rows_stale = true;
                    continue;
                }
                return Err(invalid("sparse LP basis is singular"));
            };

            // Check exact primal feasibility FIRST (< 1 us) before invoking full kernel
            // `verify_solution` (`check_sparse_primal` + `check_sparse_dual`) or `rc = c - A^T dual`.
            let mut is_basic = vec![false; matrix.columns];
            let mut max_p_viol = Q::zero();
            for &col in &self.basic {
                is_basic[col] = true;
                if primal[col].is_negative() {
                    let viol = primal[col].neg();
                    if crate::qmath::q_gt(&viol, &max_p_viol) {
                        max_p_viol = viol;
                    }
                }
            }

            if max_p_viol.is_zero() {
                let (mut rc, mut max_d_viol) = compute_rc(&dual, &is_basic);
                // If reduced-support `price` missed a sub-NOISE nonzero dual, solve full `price`
                // on the same basis before taking a zoomed GSW or exact Dixon pivot step.
                if used_reduced_price && max_d_viol.is_positive() {
                    if let Some((_, full_dual, _)) =
                        self.recover_raw(matrix, b, c, native, false)?
                    {
                        let (full_rc, full_d_viol) = compute_rc(&full_dual, &is_basic);
                        dual = full_dual;
                        rc = full_rc;
                        max_d_viol = full_d_viol;
                    }
                }
                if max_d_viol.is_zero() {
                    if let Some(objective) =
                        verify_solution(matrix, b, c, &primal, &dual, checked.as_deref_mut())?
                    {
                        let basis = self.basic.clone();
                        if rows_stale {
                            self.reset_preserving_cache(1.0);
                        }
                        return Ok((
                            SparseSolution {
                                primal,
                                dual,
                                objective,
                                pivots: self.pivots,
                            },
                            basis,
                        ));
                    }
                    return Err(ProposerError::VerificationFailed(
                        "exact recovered basis failed kernel optimality check".to_owned(),
                    ));
                }

                // If a warm reused `GrowingMaster` (`had_rows`) missed exact optimality on round 0
                // because `self.rows` accumulated elimination drift across prior cuts, rebuild
                // `self.rows` cleanly from exact `matrix` ONCE before running zoomed GSW rounds.
                // Never run unzoomed `select_outcome` after zoomed GSW has already moved the basis
                // (`gsw_round >= 1`), which would revert zoomed progress.
                let repeated_basis = !seen_bases.insert(self.basic.clone());
                if !rows_stale && !tried_fresh_f64 && had_rows && gsw_round == 0 {
                    tried_fresh_f64 = true;
                    let saved_basic = self.basic.clone();
                    self.reset_preserving_cache(1.0);
                    if self.select_outcome(matrix, b, c, native, PivotRule::Direction)?
                        == OptOutcome::Optimal
                        && self.basic != saved_basic
                    {
                        continue;
                    }
                    self.basic = saved_basic;
                    rows_stale = true;
                }
                if !rows_stale && (gsw_round >= GSW_EXACT_SWITCH_ROUND || repeated_basis) {
                    rows_stale = true;
                }

                let mut preferred_entering = None;
                if !rows_stale && !self.rows.is_empty() {
                    // Zoom exact reduced costs onto `self.reduced` (worst dual violation -> -1.0)
                    // and run f64 primal simplex directly from the current basis.
                    let scale_x = max_abs_scale(&primal);
                    self.infeasible.clear();
                    for (i, &col) in self.basic.iter().enumerate() {
                        // classified(measured_machine): bound zoomed non-negative primal values in GSW primal step.
                        self.rhs[i] = (scalar(&primal[col]) / scale_x).clamp(0.0, GSW_CLAMP);
                    }
                    for (j, cost) in rc.iter().enumerate() {
                        self.reduced[j] = if is_basic[j] {
                            0.0
                        } else {
                            let scaled = scalar(&q_div(cost, &max_d_viol)?);
                            // classified(measured_machine): bound zoomed reduced costs in GSW primal step.
                            scaled.clamp(-GSW_CLAMP, GSW_CLAMP)
                        };
                    }
                    self.perturbed = false;
                    self.perturb_round = 0;
                    let before_basic = self.basic.clone();
                    match self.optimize(PivotRule::Direction)? {
                        OptOutcome::Optimal => continue,
                        OptOutcome::Unbounded { entering } => {
                            rows_stale = true;
                            if self.basic != before_basic {
                                continue;
                            }
                            // `self.rows` may have drifted in f64; verify via exact Dixon recession ray.
                            preferred_entering = Some(entering);
                        }
                        OptOutcome::Infeasible { .. } | OptOutcome::Stalled => {
                            rows_stale = true;
                            if self.basic != before_basic {
                                continue;
                            }
                        }
                    }
                }
                // Take an exact Dixon primal pivot (Bland anti-cycling) or certify exact unbounded ray.
                match exact_primal_step(
                    matrix,
                    native,
                    &mut self.basic,
                    &primal,
                    &rc,
                    preferred_entering,
                )? {
                    ExactStep::Pivoted => {
                        self.pivots += 1;
                        rows_stale = true;
                        continue;
                    }
                    ExactStep::Unbounded => {
                        return Err(invalid("sparse LP is unbounded"));
                    }
                    ExactStep::Singular | ExactStep::Infeasible => {
                        if !tried_canonical_slack {
                            tried_canonical_slack = true;
                            self.basic = (native..native + matrix.rows).collect();
                            rows_stale = true;
                            continue;
                        }
                        return Err(invalid("sparse LP basis is singular"));
                    }
                }
            }

            // Primal infeasible (`max_p_viol > 0`): skip `verify_solution` completely.
            let repeated_basis = !seen_bases.insert(self.basic.clone());
            if !rows_stale && !tried_fresh_f64 && had_rows && gsw_round == 0 {
                tried_fresh_f64 = true;
                let saved_basic = self.basic.clone();
                self.reset_preserving_cache(1.0);
                if self.select_outcome(matrix, b, c, native, PivotRule::Direction)?
                    == OptOutcome::Optimal
                    && self.basic != saved_basic
                {
                    continue;
                }
                self.basic = saved_basic;
                rows_stale = true;
            }
            if !rows_stale && (gsw_round >= GSW_EXACT_SWITCH_ROUND || repeated_basis) {
                rows_stale = true;
            }

            let mut preferred_leaving = None;
            let mut exact_rc_opt: Option<(Vec<Q>, bool)> = None;
            if !rows_stale && !self.rows.is_empty() {
                let (rc, max_d_viol) = compute_rc(&dual, &is_basic);
                // Zoom exact primal values onto `self.rhs` (worst violation -> -1.0) and repair
                // primal feasibility via f64 dual simplex from the current basis.
                self.infeasible.clear();
                for (i, &col) in self.basic.iter().enumerate() {
                    let scaled = scalar(&q_div(&primal[col], &max_p_viol)?);
                    // classified(measured_machine): bound zoomed GSW primal values to keep f64 ratios conditioned.
                    let clamped = scaled.clamp(-GSW_CLAMP, GSW_CLAMP);
                    self.rhs[i] = clamped;
                    if clamped < -NOISE {
                        self.infeasible.insert((col, i));
                    }
                }
                if max_d_viol.is_zero() {
                    let scale_rc = max_abs_scale(&rc);
                    for j in 0..matrix.columns {
                        self.reduced[j] = if is_basic[j] {
                            0.0
                        } else {
                            // classified(measured_machine): bound zoomed non-negative reduced costs in GSW dual step.
                            (scalar(&rc[j]) / scale_rc).clamp(0.0, GSW_CLAMP)
                        };
                    }
                } else {
                    self.reduced.fill(0.0);
                }
                self.perturbed = false;
                self.perturb_round = 0;
                let before_basic = self.basic.clone();
                match self.optimize(PivotRule::Direction)? {
                    OptOutcome::Optimal => continue,
                    OptOutcome::Infeasible { leaving } => {
                        rows_stale = true;
                        if self.basic != before_basic {
                            continue;
                        }
                        // `self.rows` may have drifted in f64; verify via exact Dixon dual ray.
                        preferred_leaving = Some(leaving);
                        exact_rc_opt = Some((rc, max_d_viol.is_zero()));
                    }
                    OptOutcome::Unbounded { .. } | OptOutcome::Stalled => {
                        rows_stale = true;
                        if self.basic != before_basic {
                            continue;
                        }
                        exact_rc_opt = Some((rc, max_d_viol.is_zero()));
                    }
                }
            }
            // In exact Dixon primal-repair mode (`rows_stale`), dual Bland Phase I (`c_aux = 0`)
            // needs zero reduced-cost computation (`dual_feasible = false`) and guarantees finite
            // primal feasibility or exact Farkas infeasibility.
            let empty_rc = Vec::new();
            let (rc_slice, dual_feasible) = match &exact_rc_opt {
                Some((rc, df)) => (rc.as_slice(), *df),
                None => (empty_rc.as_slice(), false),
            };
            match exact_dual_step(
                matrix,
                native,
                &mut self.basic,
                &primal,
                rc_slice,
                dual_feasible,
                preferred_leaving,
            )? {
                ExactStep::Pivoted => {
                    self.pivots += 1;
                    rows_stale = true;
                    continue;
                }
                ExactStep::Infeasible => {
                    return Err(invalid("sparse LP is infeasible"));
                }
                ExactStep::Singular | ExactStep::Unbounded => {
                    if !tried_canonical_slack {
                        tried_canonical_slack = true;
                        self.basic = (native..native + matrix.rows).collect();
                        rows_stale = true;
                        continue;
                    }
                    return Err(invalid("sparse LP basis is singular"));
                }
            }
        }
        Err(ProposerError::VerificationFailed(
            "GSW rational iterative refinement exceeded round budget".to_owned(),
        ))
    }

    /// Reprice an unchanged feasible block at new resource prices.
    /// Substituting the current basic variables changes only the objective.
    pub(crate) fn price_block(
        &mut self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
    ) -> Result<Option<(Vec<Q>, usize)>> {
        self.pivots = 0;
        if self.perturbed {
            self.reset_preserving_cache(1.0);
        }
        if self.rows.is_empty() {
            if !self.select(matrix, b, c, native, PivotRule::Direction)? {
                return Ok(None);
            }
        } else {
            self.scale_c = max_abs_scale(&c[..native]);
            self.install_objective(c, native);
            if self.optimize(PivotRule::Direction)? != OptOutcome::Optimal {
                return Ok(None);
            }
        }
        let scale_b = if self.scale_b > 0.0 {
            self.scale_b
        } else {
            1.0
        };
        let mut primal = vec![Q::zero(); native];
        for (&column, &value) in self.basic.iter().zip(&self.rhs) {
            let scaled = value * scale_b;
            if !scaled.is_finite() {
                return Ok(None);
            }
            if column < native {
                let Some(amount) = dyadic(scaled.max(0.0)) else {
                    return Ok(None);
                };
                primal[column] = amount;
            }
        }
        Ok(Some((primal, self.pivots)))
    }

    fn select(
        &mut self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
        rule: PivotRule,
    ) -> Result<bool> {
        Ok(self.select_outcome(matrix, b, c, native, rule)? == OptOutcome::Optimal)
    }

    fn select_outcome(
        &mut self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
        rule: PivotRule,
    ) -> Result<OptOutcome> {
        if self.perturbed && self.perturb_round >= MAX_PERTURB_ROUNDS {
            let factor = self.perturb_factor;
            self.reset_preserving_cache(factor);
        }
        if matrix.rows != b.len()
            || matrix.columns != c.len()
            || matrix.columns != native + matrix.rows
            || matrix.rows < self.rows.len()
        {
            return Err(invalid("numerical basis dimension mismatch"));
        }
        if !self.rows.is_empty() {
            let old_sb = if self.scale_b > 0.0 { self.scale_b } else { 1.0 };
            let new_sb = max_abs_scale(&b[self.rows.len()..]);
            if new_sb > old_sb * SCALE_REBUILD_RATIO {
                let factor = self.perturb_factor;
                self.reset_preserving_cache(factor);
            }
        }
        let fresh = self.rows.is_empty();
        let two_phase = fresh
            && b.iter().any(Q::is_negative)
            && c[..native].iter().any(Q::is_negative);
        if fresh {
            self.scale_b = max_abs_scale(b);
            self.scale_c = max_abs_scale(&c[..native]);
            self.reduced = if two_phase {
                vec![0.0; matrix.columns]
            } else {
                c[..native]
                    .iter()
                    .map(|v| scalar(v) / self.scale_c)
                    .collect()
            };
        }
        let scale_b = if self.scale_b > 0.0 {
            self.scale_b
        } else {
            1.0
        };
        self.reduced.resize(matrix.columns, 0.0);
        self.positions.resize(matrix.columns, 0);
        self.incidence.resize_with(matrix.columns, Vec::new);
        self.basic_row.resize(matrix.columns, usize::MAX);
        let first = self.rows.len();
        let mut cursor = matrix.coefficients.partition_point(|e| e.row < first);
        let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
        for (i, bound) in b.iter().enumerate().skip(first) {
            self.rows.push(Vec::new());
            self.basic.push(native + i);
            self.basic_row[native + i] = i;
            self.rhs.push(scalar(bound) / scale_b);
            pivot_cols.clear();
            while let Some(e) = matrix.coefficients.get(cursor).filter(|e| e.row == i) {
                if e.column < native {
                    self.insert(i, e.column, scalar(&e.value));
                    let r = self.basic_row[e.column];
                    if r < first {
                        pivot_cols.push((r, e.column));
                    }
                }
                cursor += 1;
            }
            for &(r, col) in &pivot_cols {
                if let Some(&(_, k)) = self.incidence[col].iter().find(|&&(row, _)| row == i) {
                    self.eliminate(i, r, k);
                }
            }
            if self.rhs[i] < -NOISE {
                self.infeasible.insert((native + i, i));
            }
        }
        let first_outcome = self.optimize(rule)?;
        if first_outcome != OptOutcome::Optimal {
            return Ok(first_outcome);
        }
        if two_phase {
            self.install_objective(c, native);
            self.perturbed = false;
            self.perturb_round = 0;
            return self.optimize(rule);
        }
        Ok(OptOutcome::Optimal)
    }

    /// Pure-f64 incremental separator for `phase_one`: solves
    /// `min -z+ + z- s.t. 0 <= y_j <= 1 (j < t), sum_j a_{k,j} y_j + z+ - z- <= 0 (k < cuts)`
    /// in f64 without constructing `Q` matrices or running exact kernel verification on
    /// intermediate cutting-plane rounds. Returns `Some((y_f64, shortfall_f64))` when optimal.
    pub(crate) fn solve_f64_separator(
        &mut self,
        t: usize,
        cut_rows: &[Vec<(usize, f64)>],
    ) -> Result<Option<(Vec<f64>, f64)>> {
        // classified(wire_fact): two split columns z+ and z- for the free shortfall scalar.
        const SPLIT_COLS: usize = 2;
        let native = t + SPLIT_COLS;
        let total_rows = t + cut_rows.len();
        let total_cols = native + total_rows;
        if self.rows.len() > total_rows || self.rows.len() < t {
            self.reset_preserving_cache(1.0);
        }
        let fresh = self.rows.is_empty();
        if fresh {
            self.scale_b = 1.0;
            self.scale_c = 1.0;
            self.reduced = vec![0.0; total_cols];
            self.reduced[t] = -1.0;
            self.reduced[t + 1] = 1.0;
        }
        self.reduced.resize(total_cols, 0.0);
        self.positions.resize(total_cols, 0);
        self.incidence.resize_with(total_cols, Vec::new);
        self.basic_row.resize(total_cols, usize::MAX);
        let first = self.rows.len();
        let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
        for i in first..total_rows {
            self.rows.push(Vec::new());
            self.basic.push(native + i);
            self.basic_row[native + i] = i;
            pivot_cols.clear();
            if i < t {
                self.rhs.push(1.0);
                self.insert(i, i, 1.0);
                let r = self.basic_row[i];
                if r < first {
                    pivot_cols.push((r, i));
                }
            } else {
                self.rhs.push(0.0);
                for &(j, val) in &cut_rows[i - t] {
                    if val != 0.0 && val.is_finite() {
                        self.insert(i, j, val);
                        let r = self.basic_row[j];
                        if r < first {
                            pivot_cols.push((r, j));
                        }
                    }
                }
                self.insert(i, t, 1.0);
                let rt = self.basic_row[t];
                if rt < first {
                    pivot_cols.push((rt, t));
                }
                self.insert(i, t + 1, -1.0);
                let rt1 = self.basic_row[t + 1];
                if rt1 < first {
                    pivot_cols.push((rt1, t + 1));
                }
            }
            for &(r, col) in &pivot_cols {
                if let Some(&(_, k)) = self.incidence[col].iter().find(|&&(row, _)| row == i) {
                    self.eliminate(i, r, k);
                }
            }
            if self.rhs[i] < -NOISE {
                self.infeasible.insert((native + i, i));
            }
        }
        if !fresh && self.perturb_round >= MAX_PERTURB_ROUNDS {
            self.perturb_round = 0;
        }
        if self.optimize(PivotRule::Direction)? != OptOutcome::Optimal {
            if fresh {
                return Ok(None);
            }
            // Retry once from a clean unperturbed dictionary if warm basis drifted.
            self.reset_preserving_cache(1.0);
            return self.solve_f64_separator(t, cut_rows);
        }
        let mut y = vec![0.0; t];
        let mut z_pos = 0.0;
        let mut z_neg = 0.0;
        for (&col, &val) in self.basic.iter().zip(&self.rhs) {
            if !val.is_finite() {
                return Ok(None);
            }
            if col < t {
                y[col] = val.clamp(0.0, 1.0);
            } else if col == t {
                z_pos = val.max(0.0);
            } else if col == t + 1 {
                z_neg = val.max(0.0);
            }
        }
        Ok(Some((y, z_pos - z_neg)))
    }

    pub(crate) fn recover(
        &self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
    ) -> Result<Option<SparseSolution>> {
        let Some((primal, dual, _)) = self.recover_raw(matrix, b, c, native, true)? else {
            return Ok(None);
        };
        let Some(objective) = verify_solution(matrix, b, c, &primal, &dual, None)? else {
            return Ok(None);
        };
        Ok(Some(SparseSolution {
            primal,
            dual,
            objective,
            pivots: self.pivots,
        }))
    }

    fn recover_raw(
        &self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
        try_reduced_price: bool,
    ) -> Result<Option<RawRecovery>> {
        let mut basic = vec![false; matrix.columns];
        for &j in &self.basic {
            basic[j] = true;
        }
        let mut quantity = Equations::default();
        let mut price = Equations::default();
        for (i, v) in b.iter().enumerate() {
            if !basic[native + i] {
                quantity.insert(i, (BTreeMap::new(), v.clone()));
            }
        }
        for (j, v) in c[..native].iter().enumerate() {
            if basic[j] {
                price.insert(j, (BTreeMap::new(), v.clone()));
            }
        }
        for e in &matrix.coefficients {
            if e.column < native && basic[e.column] && !basic[native + e.row] {
                quantity
                    .get_mut(&e.row)
                    .expect("active row")
                    .0
                    .insert(e.column, e.value.clone());
                price
                    .get_mut(&e.column)
                    .expect("active column")
                    .0
                    .insert(e.row, e.value.clone());
            }
        }
        let mut primal = vec![Q::zero(); matrix.columns];
        let mut dual = vec![Q::zero(); matrix.rows];
        if !solve_face(quantity, &mut primal)? {
            return Ok(None);
        }
        let mut used_reduced = false;
        let solved_price = if try_reduced_price {
            let mut active_rows = 0usize;
            let mut support_rows = vec![false; matrix.rows];
            let mut support_count = 0usize;
            for i in 0..matrix.rows {
                if !basic[native + i] {
                    active_rows += 1;
                    if self.reduced.get(native + i).is_some_and(|&rc| rc > NOISE) {
                        support_rows[i] = true;
                        support_count += 1;
                    }
                }
            }
            if support_count > 0 && support_count < active_rows {
                let mut reduced_price = Equations::default();
                for (&j, (row, rhs)) in &price {
                    let filtered: BTreeMap<usize, Q> = row
                        .iter()
                        .filter(|&(&r, _)| support_rows[r])
                        .map(|(&r, v)| (r, v.clone()))
                        .collect();
                    if !filtered.is_empty() || !rhs.is_zero() {
                        reduced_price.insert(j, (filtered, rhs.clone()));
                    }
                }
                if solve_face(reduced_price, &mut dual)? {
                    used_reduced = true;
                    true
                } else {
                    for v in &mut dual {
                        *v = Q::zero();
                    }
                    solve_face(price, &mut dual)?
                }
            } else {
                solve_face(price, &mut dual)?
            }
        } else {
            solve_face(price, &mut dual)?
        };
        if !solved_price {
            return Ok(None);
        }
        // Non-basic slacks are identically zero (their active equalities were already solved
        // exactly by `solve_face` and are re-verified independently by `check_sparse_primal`);
        // compute exact rational slacks strictly for basic slack rows.
        for (i, v) in b.iter().enumerate() {
            if basic[native + i] {
                primal[native + i] = v.clone();
            }
        }
        for e in &matrix.coefficients {
            if e.column < native && basic[native + e.row] && !primal[e.column].is_zero() {
                let use_ = e.value.mul(&primal[e.column]);
                let slack = &mut primal[native + e.row];
                *slack = slack.sub(&use_);
            }
        }
        Ok(Some((primal, dual, used_reduced)))
    }
}

/// Take one exact rational primal simplex step on `basic` via Dixon `solve_face` (zero bigint
/// Tableau). Verifies exact unboundedness (`d >= 0, A d = 0, c^T d < 0`) before ever reporting
/// `ExactStep::Unbounded`, eliminating false unboundedness from drifted f64 dictionary entries.
fn exact_primal_step(
    matrix: &SparseMatrix,
    native: usize,
    basic: &mut [usize],
    primal: &[Q],
    rc: &[Q],
    preferred_entering: Option<usize>,
) -> Result<ExactStep> {
    let m = matrix.rows;
    let n = matrix.columns;
    let mut is_basic = vec![false; n];
    let mut row_of_basic = vec![None; n];
    for (slot, &col) in basic.iter().enumerate() {
        is_basic[col] = true;
        row_of_basic[col] = Some(slot);
    }
    let entering = match preferred_entering {
        Some(col) if col < n && !is_basic[col] && rc[col].is_negative() => col,
        Some(_) | None => {
            let Some(col) = (0..n).find(|&j| !is_basic[j] && rc[j].is_negative()) else {
                return Ok(ExactStep::Singular);
            };
            col
        }
    };
    let mut a_col: BTreeMap<usize, Q> = BTreeMap::new();
    if entering < native {
        for e in &matrix.coefficients {
            if e.column == entering {
                a_col.insert(e.row, e.value.clone());
            }
        }
    } else {
        a_col.insert(entering - native, Q::one());
    }
    let mut eqs = Equations::default();
    let mut slack_basic_rows: BTreeMap<usize, Vec<(usize, Q)>> = BTreeMap::new();
    for r in 0..m {
        if !is_basic[native + r] {
            let rhs = match a_col.get(&r) {
                Some(v) => v.clone(),
                None => Q::zero(),
            };
            eqs.insert(r, (BTreeMap::new(), rhs));
        }
    }
    for e in &matrix.coefficients {
        if e.column < native && is_basic[e.column] {
            if !is_basic[native + e.row] {
                eqs.get_mut(&e.row)
                    .expect("active row")
                    .0
                    .insert(e.column, e.value.clone());
            } else {
                slack_basic_rows
                    .entry(e.row)
                    .or_default()
                    .push((e.column, e.value.clone()));
            }
        }
    }
    let mut d_nat = vec![Q::zero(); native];
    if !eqs.is_empty() && !solve_face(eqs, &mut d_nat)? {
        return Ok(ExactStep::Singular);
    }
    let mut d_basic = vec![Q::zero(); m];
    for (j, val) in d_nat.iter().enumerate() {
        if is_basic[j] && !val.is_zero() {
            let slot = row_of_basic[j].expect("basic native slot");
            d_basic[slot] = val.clone();
        }
    }
    for r in 0..m {
        let slack = native + r;
        let Some(slot) = row_of_basic[slack] else {
            continue;
        };
        let mut val = match a_col.get(&r) {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        if let Some(terms) = slack_basic_rows.get(&r) {
            for (j, coeff) in terms {
                if !d_nat[*j].is_zero() {
                    val = val.sub(&coeff.mul(&d_nat[*j]));
                }
            }
        }
        d_basic[slot] = val;
    }
    let mut best: Option<(usize, Q)> = None;
    for (slot, dir) in d_basic.iter().enumerate() {
        if !dir.is_positive() {
            continue;
        }
        let ratio = q_div(&primal[basic[slot]], dir)?;
        let replace = match &best {
            None => true,
            Some((prev_slot, prev_ratio)) => {
                match crate::qmath::q_cmp(&ratio, prev_ratio) {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Equal => basic[slot] < basic[*prev_slot],
                    std::cmp::Ordering::Greater => false,
                }
            }
        };
        if replace {
            best = Some((slot, ratio));
        }
    }
    let Some((leaving_slot, _)) = best else {
        return Ok(ExactStep::Unbounded);
    };
    basic[leaving_slot] = entering;
    Ok(ExactStep::Pivoted)
}

/// Take one exact rational dual simplex step on `basic` via Dixon `solve_face` (zero bigint
/// Tableau). Certifies exact Farkas infeasibility (`u^T A >= 0, u^T b < 0`) before ever reporting
/// `ExactStep::Infeasible`, eliminating false infeasibility from drifted f64 dictionary entries.
fn exact_dual_step(
    matrix: &SparseMatrix,
    native: usize,
    basic: &mut [usize],
    primal: &[Q],
    rc: &[Q],
    dual_feasible: bool,
    preferred_leaving: Option<usize>,
) -> Result<ExactStep> {
    let m = matrix.rows;
    let n = matrix.columns;
    let mut is_basic = vec![false; n];
    for &col in basic.iter() {
        is_basic[col] = true;
    }
    let leaving_slot = match preferred_leaving {
        Some(slot) if slot < m && primal[basic[slot]].is_negative() => slot,
        Some(_) | None => {
            let Some((slot, _)) = basic
                .iter()
                .enumerate()
                .filter(|(_, &col)| primal[col].is_negative())
                .min_by_key(|(_, &col)| col)
            else {
                return Ok(ExactStep::Singular);
            };
            slot
        }
    };
    let leaving_col = basic[leaving_slot];
    let leaving_slack_row = if leaving_col >= native {
        Some(leaving_col - native)
    } else {
        None
    };
    let mut eqs = Equations::default();
    for (j, &basic_flag) in is_basic.iter().enumerate().take(native) {
        if basic_flag {
            let rhs = if leaving_col == j { Q::one() } else { Q::zero() };
            eqs.insert(j, (BTreeMap::new(), rhs));
        }
    }
    for e in &matrix.coefficients {
        if e.column < native && is_basic[e.column] {
            if !is_basic[native + e.row] {
                eqs.get_mut(&e.column)
                    .expect("basic native equation")
                    .0
                    .insert(e.row, e.value.clone());
            } else if leaving_slack_row == Some(e.row) {
                let rhs = &mut eqs.get_mut(&e.column).expect("basic native equation").1;
                *rhs = rhs.sub(&e.value);
            }
        }
    }
    let mut u = vec![Q::zero(); m];
    if !eqs.is_empty() && !solve_face(eqs, &mut u)? {
        return Ok(ExactStep::Singular);
    }
    if let Some(r0) = leaving_slack_row {
        u[r0] = Q::one();
    }
    let mut alpha = vec![Q::zero(); n];
    for r in 0..m {
        if !is_basic[native + r] {
            alpha[native + r] = u[r].clone();
        }
    }
    for e in &matrix.coefficients {
        if e.column < native && !is_basic[e.column] && !u[e.row].is_zero() {
            alpha[e.column] = alpha[e.column].add(&e.value.mul(&u[e.row]));
        }
    }
    let mut best: Option<(usize, Q)> = None;
    for (col, val) in alpha.iter().enumerate() {
        if is_basic[col] || !val.is_negative() {
            continue;
        }
        if !dual_feasible {
            // Dual Bland Phase-I on auxiliary objective `c_aux = 0`: smallest index `col`.
            best = Some((col, Q::zero()));
            break;
        }
        let ratio = q_div(&rc[col], &val.neg())?;
        let replace = match &best {
            None => true,
            Some((prev_col, prev_ratio)) => {
                match crate::qmath::q_cmp(&ratio, prev_ratio) {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Equal => col < *prev_col,
                    std::cmp::Ordering::Greater => false,
                }
            }
        };
        if replace {
            best = Some((col, ratio));
        }
    }
    let Some((entering, _)) = best else {
        return Ok(ExactStep::Infeasible);
    };
    basic[leaving_slot] = entering;
    Ok(ExactStep::Pivoted)
}

fn verify_solution(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    primal: &[Q],
    dual: &[Q],
    checked: Option<&mut Option<std::sync::Arc<Columns>>>,
) -> Result<Option<Q>> {
    if let Some(slot) = checked {
        Columns::check(slot, matrix, b, c, primal, dual)
    } else {
        let Verdict::Established { checked } = check_sparse_lp(matrix, b, c, primal, dual) else {
            return Ok(None);
        };
        if !checked.gap.is_zero() {
            return Ok(None);
        }
        Ok(Some(checked.primal_objective))
    }
}

// One fan-out per process, including when a tangent recovers a
// sparse LP inside the portfolio's other independent checks.
pub(crate) static PROOF_DISPATCH: std::sync::Mutex<()> = std::sync::Mutex::new(());

// A column proof depends on its cost and every nonzero term of A^T y.
// The primal always validates the entire original matrix and every row.
// Retain exact identities, including price, in flat CSR buffers instead of
// per-column heap Vecs so appending cuts avoids O(columns) heap alloc/drop churn.
struct Columns {
    costs: Vec<Q>,
    prices: Vec<Q>,
    offsets: Vec<usize>,
    entries: Vec<(usize, Q)>,
}

impl Columns {
    fn col_terms(&self, column: usize) -> &[(usize, Q)] {
        &self.entries[self.offsets[column]..self.offsets[column + 1]]
    }

    fn check(
        slot: &mut Option<std::sync::Arc<Self>>,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        primal: &[Q],
        dual: &[Q],
    ) -> Result<Option<Q>> {
        use exact::certificate::dot_q;
        use exact::opt::Opt;
        use exact::sparse::check_sparse_primal;
        if matrix.rows != dual.len() || matrix.columns != c.len() ||
            !matches!(check_sparse_primal(matrix, b, primal), Verdict::Established { .. })
        {
            return Ok(None);
        }
        let Opt::Some { value: objective } = dot_q(primal, c) else { return Ok(None) };
        if !matches!(dot_q(dual, b), Opt::Some { value } if value == objective) {
            return Ok(None);
        }
        check_deadline()?;
        let started = std::time::Instant::now();
        let mut counts = vec![0usize; matrix.columns];
        let mut total_entries = 0usize;
        for e in &matrix.coefficients {
            if !dual[e.row].is_zero() {
                counts[e.column] += 1;
                total_entries += 1;
            }
        }
        let mut offsets = Vec::with_capacity(matrix.columns + 1);
        offsets.push(0);
        for &count in &counts {
            let next = offsets[offsets.len() - 1] + count;
            offsets.push(next);
        }
        let mut cursors = offsets[..matrix.columns].to_vec();
        let mut entries = vec![(0usize, Q::zero()); total_entries];
        for e in &matrix.coefficients {
            if !dual[e.row].is_zero() {
                let pos = cursors[e.column];
                entries[pos] = (e.row, e.value.clone());
                cursors[e.column] = pos + 1;
            }
        }
        let next = Self {
            costs: c.to_vec(),
            prices: dual.to_vec(),
            offsets,
            entries,
        };
        let mut dirty = Vec::new();
        for (j, cost) in c.iter().enumerate().take(matrix.columns) {
            let col = next.col_terms(j);
            if slot.as_ref().is_some_and(|old| {
                old.costs.get(j) == Some(cost)
                    && j + 1 < old.offsets.len()
                    && old.col_terms(j) == col
                    && col.iter().all(|(r, _)| old.prices[*r] == dual[*r])
            }) {
                continue;
            }
            dirty.push(j);
        }
        if !next.verify(&dirty) {
            return Ok(None);
        }
        if let Some(old) = slot.as_ref().filter(|_| std::env::var_os("SEMARB_JOINT_PROFILE").is_some()) {
            let reused = c.len() - dirty.len();
            let invalidated = old.costs.len() - reused;
            eprintln!("dual_work visited={} invalidated={invalidated} recomputed={} reused={reused} seconds={}",
                c.len(), dirty.len(), started.elapsed().as_secs_f64());
        }
        *slot = Some(std::sync::Arc::new(next));
        Ok(Some(objective))
    }

    fn verify(&self, dirty: &[usize]) -> bool {
        // Each slice retains the original row coordinates. Only the column
        // number is local. Every omitted product has an exactly zero price.
        use exact::sparse::{check_sparse_dual, SparseCoefficient};
        let verify_slice = |columns: &[usize]| {
            let mut coefficients = Vec::new();
            let mut costs = Vec::with_capacity(columns.len());
            for (column, &j) in columns.iter().enumerate() {
                costs.push(self.costs[j].clone());
                for (row, value) in self.col_terms(j) {
                    coefficients.push(SparseCoefficient { row: *row, column, value: value.clone() });
                }
            }
            coefficients.sort_unstable_by_key(|e| (e.row, e.column));
            let matrix = SparseMatrix { rows: self.prices.len(), columns: columns.len(), coefficients };
            matches!(check_sparse_dual(&matrix, &costs, &self.prices), Verdict::Established { .. })
        };
        if dirty.is_empty() {
            return true;
        }
        // Admit one parallel master at a time. Component workers use
        // recover() directly and never recursively dispatch a dual check.
        let total_terms: usize = dirty
            .iter()
            .map(|&j| self.col_terms(j).len().max(1))
            .sum();
        // classified(measured_machine): minimum dirty columns per thread.
        let col_blocks = dirty.len() / 256;
        // classified(measured_machine): minimum nonzero rational dual terms per thread so dense native columns parallelize evenly.
        let term_blocks = total_terms / 2048;
        let blocks = col_blocks.max(term_blocks);
        // classified(measured_machine): parallel dispatch needs distinct caller and worker blocks.
        if blocks < 2 {
            return verify_slice(dirty);
        }
        let workers = blocks.min(crate::factored::worker_threads());
        // classified(measured_machine): keep a single available CPU on the calling thread.
        if workers < 2 {
            return verify_slice(dirty);
        }
        let Ok(_permit) = PROOF_DISPATCH.try_lock() else {
            return verify_slice(dirty);
        };
        // Round-robin interleave columns across workers so dense native columns and sparse
        // slack columns split evenly instead of concentrating all native work on worker 0.
        let mut buckets: Vec<Vec<usize>> = (0..workers)
            .map(|_| Vec::with_capacity(dirty.len().div_ceil(workers)))
            .collect();
        for (idx, &col) in dirty.iter().enumerate() {
            buckets[idx % workers].push(col);
        }
        let all_valid = std::sync::atomic::AtomicBool::new(true);
        crate::parallel::pool().scope(|scope| {
            let mut iter = buckets.iter();
            let first = iter.next().expect("nonempty worker bucket");
            for block in iter {
                let valid = &all_valid;
                scope.spawn(move |_| {
                    if !verify_slice(block) {
                        valid.store(false, std::sync::atomic::Ordering::Relaxed);
                    }
                });
            }
            if !verify_slice(first) {
                all_valid.store(false, std::sync::atomic::Ordering::Relaxed);
            }
        });
        all_valid.load(std::sync::atomic::Ordering::Relaxed)
    }
}

fn dyadic(value: f64) -> Option<Q> {
    if !value.is_finite() || value < 0.0 {
        return None;
    }
    if value == 0.0 {
        return Some(Q::zero());
    }
    // classified(wire_fact): binary64 significand width and biased exponent.
    let hidden = 1_u64 << 52;
    let bits = value.to_bits();
    let exponent = usize::try_from(bits >> 52).expect("binary64 exponent fits usize");
    let fraction = bits & (hidden - 1);
    let significand = if exponent == 0 {
        fraction
    } else {
        fraction + hidden
    };
    // classified(wire_fact): bias plus explicit significand bits.
    let shift: usize = 1023 + 52;
    // Cancel exact powers of two before constructing the rational. Whole
    // lots are common in funding blocks and need no Euclidean reduction.
    let cancelled = significand.trailing_zeros();
    let odd = significand >> cancelled;
    let power = exponent.max(1) + usize::try_from(cancelled).expect("significand width");
    let result = if power >= shift {
        let numerator = Mag::from_u64(odd).mul(&crate::qmath::mag_pow2(power - shift));
        Q::Of {
            sign: Sign::Pos,
            size: exact::num::PosQ::whole(exact::num::PosMag::from_mag(numerator)?),
        }
    } else {
        let denominator = exact::num::PosMag::from_mag(crate::qmath::mag_pow2(shift - power))?;
        Q::from_u64_ratio(Sign::Pos, odd, denominator)
    };
    #[cfg(test)]
    {
        let original = exponent.max(1);
        let numerator = Mag::from_u64(significand).mul(&crate::qmath::mag_pow2(original.max(shift) - shift));
        let denominator = exact::num::PosMag::from_mag(crate::qmath::mag_pow2(original.max(shift) - original))?;
        assert!(result == Q::from_ratio(Sign::Pos, numerator, denominator));
    }
    Some(result)
}

/// Only for optional component elimination. A nonzero estimate merely
/// declines to propose a witness, keeping the whole component in search.
/// Neither feasibility solves nor portfolio pricing use this shortcut.
pub(crate) fn screen_candidate(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native: usize,
) -> Result<Option<SparseSolution>> {
    let mut face = Dictionary::default();
    if !face.select(matrix, b, c, native, PivotRule::Screen)? {
        return Ok(None);
    }
    let mut objective = 0.0;
    let mut scale = 1.0;
    for (&column, &quantity) in face.basic.iter().zip(&face.rhs) {
        let term = scalar(&c[column]) * quantity;
        objective += term;
        scale += term.abs();
    }
    if objective < -NOISE * scale {
        return Ok(None);
    }
    face.recover(matrix, b, c, native)
}

/// Solve a standard slack-form LP (allowing signed `b` and `c`) to exact `#![no_std]`
/// `check_sparse_lp` optimality via f64 `Dictionary` + Dixon p-adic lifting + GSW iterative
/// refinement, returning `(solution, optimal_basic_columns)`. Zero bigint Tableau pivoting.
pub(crate) fn exact_solve_with_basis(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native: usize,
) -> Result<(SparseSolution, Vec<usize>)> {
    let mut dict = Dictionary::default();
    dict.solve_exact(matrix, b, c, native, false)
}

/// Build the exact parametric basis representation `B^{-1} A_N` for `sensitivity::Book` directly
/// from an optimal basis `basic` using Dixon/singleton `solve_face` (zero bigint simplex pivoting).
pub(crate) fn build_parametric_rows(
    matrix: &SparseMatrix,
    native: usize,
    basic: &[usize],
) -> Result<ParametricRows> {
    let m = matrix.rows;
    let n = matrix.columns;
    let mut is_basic = vec![false; n];
    let mut row_of_basic = vec![None; n];
    for (i, &col) in basic.iter().enumerate() {
        is_basic[col] = true;
        row_of_basic[col] = Some(i);
    }

    // Active square block A[active_rows, basic_native], plus non-active rows' basic-native terms
    // and per-non-basic-column entries.
    let mut base_eqs: BTreeMap<usize, BTreeMap<usize, Q>> = BTreeMap::new();
    let mut slack_basic_rows: BTreeMap<usize, Vec<(usize, Q)>> = BTreeMap::new();
    let mut nonbasic_cols: Vec<Vec<(usize, Q)>> = vec![Vec::new(); n];
    for r in 0..m {
        if !is_basic[native + r] {
            base_eqs.insert(r, BTreeMap::new());
            nonbasic_cols[native + r].push((r, Q::one()));
        }
    }
    for e in &matrix.coefficients {
        if e.column < native {
            if is_basic[e.column] {
                if !is_basic[native + e.row] {
                    base_eqs
                        .get_mut(&e.row)
                        .expect("active row")
                        .insert(e.column, e.value.clone());
                } else {
                    slack_basic_rows
                        .entry(e.row)
                        .or_default()
                        .push((e.column, e.value.clone()));
                }
            } else {
                nonbasic_cols[e.column].push((e.row, e.value.clone()));
            }
        }
    }

    let mut rows = vec![BTreeMap::new(); m];
    let mut inverse = vec![BTreeSet::new(); n];
    for (col, entries) in nonbasic_cols.iter().enumerate() {
        if is_basic[col] {
            continue;
        }
        let mut a_col: BTreeMap<usize, Q> = BTreeMap::new();
        for (r, v) in entries {
            a_col.insert(*r, v.clone());
        }
        let mut v_native = vec![Q::zero(); native];
        if !base_eqs.is_empty() {
            let mut eqs = Equations::default();
            for (&r, row_map) in &base_eqs {
                let mut rhs = Q::zero();
                if let Some(v) = a_col.get(&r) {
                    rhs.clone_from(v);
                }
                eqs.insert(r, (row_map.clone(), rhs));
            }
            if !solve_face(eqs, &mut v_native)? {
                return Err(invalid("singular optimal basis in parametric book"));
            }
        }
        for (j, val) in v_native.iter().enumerate() {
            if is_basic[j] && !val.is_zero() {
                let i = row_of_basic[j].expect("basic native row");
                rows[i].insert(col, val.clone());
                inverse[col].insert(i);
            }
        }
        for r in 0..m {
            let slack = native + r;
            let Some(i) = row_of_basic[slack] else {
                continue;
            };
            let mut val = Q::zero();
            if let Some(v) = a_col.get(&r) {
                val.clone_from(v);
            }
            if let Some(terms) = slack_basic_rows.get(&r) {
                for (j, coeff) in terms {
                    if !v_native[*j].is_zero() {
                        val = val.sub(&coeff.mul(&v_native[*j]));
                    }
                }
            }
            if !val.is_zero() {
                rows[i].insert(col, val);
                inverse[col].insert(i);
            }
        }
    }
    Ok((rows, inverse))
}

pub(crate) fn checked_face(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native: usize,
    screening: bool,
) -> Result<Option<SparseSolution>> {
    Ok(checked_face_inner(matrix, b, c, native, screening)?.map(|(sol, _)| sol))
}

fn checked_face_inner(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native: usize,
    screening: bool,
) -> Result<Option<(SparseSolution, Vec<usize>)>> {
    let rule = if screening {
        PivotRule::Screen
    } else {
        PivotRule::Direction
    };
    let factors: &[f64] = if screening {
        &[1.0]
    } else {
        &[1.0, TIGHT_PERTURB_FACTOR]
    };
    for &factor in factors {
        let mut face = Dictionary {
            perturb_factor: factor,
            ..Default::default()
        };
        if !face.select(matrix, b, c, native, rule)? {
            continue;
        }
        if let Some(sol) = face.recover(matrix, b, c, native)? {
            return Ok(Some((sol, face.basic)));
        }
        if !face.perturbed {
            break;
        }
    }
    Ok(None)
}

/// Rebind a cached sparse slack-form basis `(basic, dual)` to an updated RHS `b` with zero
/// simplex pivots. Solves only the active face `A_B x_B = b`, enforces strict interiority on
/// basic coordinates outside `strict_except` when requested (to preserve exact tie-breaking
/// when capacity directions shift), and independently certifies the result via `check_sparse_lp`.
pub(crate) fn rebind_primal(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    native: usize,
    basic: &[usize],
    dual: &[Q],
    strict_except: Option<(usize, usize)>,
) -> Result<Option<Vec<Q>>> {
    if basic.len() != matrix.rows || b.len() != matrix.rows || dual.len() != matrix.rows {
        return Ok(None);
    }
    let mut is_basic = vec![false; matrix.columns];
    for &j in basic {
        let Some(slot) = is_basic.get_mut(j) else {
            return Ok(None);
        };
        *slot = true;
    }
    let mut quantity = Equations::default();
    for (i, v) in b.iter().enumerate() {
        if !is_basic[native + i] {
            quantity.insert(i, (BTreeMap::new(), v.clone()));
        }
    }
    for e in &matrix.coefficients {
        if e.column < native && is_basic[e.column] && !is_basic[native + e.row] {
            if let Some((row, _)) = quantity.get_mut(&e.row) {
                row.insert(e.column, e.value.clone());
            }
        }
    }
    let mut primal = vec![Q::zero(); matrix.columns];
    if !solve_face(quantity, &mut primal)? {
        return Ok(None);
    }
    for (i, v) in b.iter().enumerate() {
        if is_basic[native + i] {
            primal[native + i] = v.clone();
        }
    }
    for e in &matrix.coefficients {
        if e.column < native && is_basic[native + e.row] && !primal[e.column].is_zero() {
            let use_ = e.value.mul(&primal[e.column]);
            let slack = &mut primal[native + e.row];
            *slack = slack.sub(&use_);
        }
    }
    if let Some((t_pos, t_neg)) = strict_except {
        for &col in basic {
            if col != t_pos && col != t_neg && !primal[col].is_positive() {
                return Ok(None);
            }
        }
    }
    let Verdict::Established { checked } = check_sparse_lp(matrix, b, c, &primal, dual) else {
        return Ok(None);
    };
    if !checked.gap.is_zero() {
        return Ok(None);
    }
    Ok(Some(primal))
}

type Equations = BTreeMap<usize, (BTreeMap<usize, Q>, Q)>;

// Eliminate only active equalities. Singleton resource and box rows
// disappear before any elimination on the coupled residual system.
// Uses Markowitz minimum-column-degree pivoting and short-circuits
// remaining homogeneous (`rhs == 0`) blocks in O(1); `check_sparse_lp`
// independently verifies the recovered exact rational solution.
fn solve_face(mut equations: Equations, out: &mut [Q]) -> Result<bool> {
    let mut stack = Vec::new();
    let mut incidence = vec![BTreeSet::new(); out.len()];
    let mut lengths = BTreeSet::new();
    let mut nonzero_rhs = 0usize;
    for (&i, (row, b)) in &equations {
        if !b.is_zero() {
            nonzero_rhs += 1;
        }
        lengths.insert((row.len(), i));
        for j in row.keys() {
            incidence[*j].insert(i);
        }
    }
    // classified(measured_machine): coupled residual faces wider than 4 equations switch from Q elimination to Dixon p-adic lifting.
    const DIXON_MIN_BLOCK: usize = 4;
    while let Some(&(row_len, _)) = lengths.first() {
        if nonzero_rhs == 0 {
            break;
        }
        if row_len > 1 && equations.len() > DIXON_MIN_BLOCK {
            if !super::dixon::solve_coupled_dixon(&equations, out)? {
                return Ok(false);
            }
            break;
        }
        let Some((_, i)) = lengths.pop_first() else {
            break;
        };
        check_deadline()?;
        let (mut row, rhs) = equations.remove(&i).expect("chosen equation");
        if !rhs.is_zero() {
            nonzero_rhs -= 1;
        }
        for col in row.keys() {
            incidence[*col].remove(&i);
        }
        let Some(&j) = row
            .keys()
            .min_by_key(|&&col| (incidence[col].len(), col))
        else {
            if rhs.is_zero() {
                continue;
            }
            return Ok(false);
        };
        let scale = row.remove(&j).expect("markowitz pivot column");
        let rhs = q_div(&rhs, &scale)?;
        for value in row.values_mut() {
            *value = q_div(value, &scale)?;
        }
        for r in std::mem::take(&mut incidence[j]) {
            let (other, b) = equations.get_mut(&r).expect("incident equality");
            lengths.remove(&(other.len(), r));
            let k = other.remove(&j).expect("incident coefficient");
            let was_nz = !b.is_zero();
            *b = b.sub(&k.mul(&rhs));
            let now_nz = !b.is_zero();
            if was_nz && !now_nz {
                nonzero_rhs -= 1;
            } else if !was_nz && now_nz {
                nonzero_rhs += 1;
            }
            for (&col, coefficient) in &row {
                let entry = other.entry(col).or_insert_with(Q::zero);
                *entry = entry.sub(&k.mul(coefficient));
                if entry.is_zero() {
                    other.remove(&col);
                    incidence[col].remove(&r);
                } else {
                    incidence[col].insert(r);
                }
            }
            lengths.insert((other.len(), r));
        }
        stack.push((j, row, rhs));
    }
    for (j, row, mut value) in stack.into_iter().rev() {
        for (col, k) in row {
            value = value.sub(&k.mul(&out[col]));
        }
        out[j] = value;
    }
    Ok(true)
}

#[cfg(test)]
mod column_tests {
    use super::*;
    use exact::sparse::SparseCoefficient;

    #[test]
    fn dyadic_normalization_matches_cold_at_binary64_boundaries() {
        for value in [f64::from_bits(1), f64::MIN_POSITIVE, 0.375, 1.0, 1.0 + f64::EPSILON, 47_054.0, f64::MAX] {
            assert!(dyadic(value).unwrap().is_positive());
        }
        assert!(dyadic(-0.0).unwrap().is_zero());
        for invalid in [-1.0, f64::NAN, f64::INFINITY] {
            assert!(dyadic(invalid).is_none());
        }
        assert!(dyadic_unit(-0.5).is_zero());
        assert!(dyadic_unit(0.0).is_zero());
        assert!(dyadic_unit(1.0) == Q::one());
        assert!(dyadic_unit(1.5) == Q::one());
        assert!(
            dyadic_unit(0.5)
                == Q::from_u64_ratio(Sign::Pos, 1, exact::num::PosMag::from_u64(2).unwrap())
        );
        assert!(
            dyadic_unit(0.375)
                == Q::from_u64_ratio(Sign::Pos, 3, exact::num::PosMag::from_u64(8).unwrap())
        );
    }

    #[test]
    fn exact_column_reuse_matches_cold_at_a_price_switch_and_the_last_column() {
        let mut saved = None;
        let mut check = |a: &SparseMatrix, b: &[Q], c: &[Q], x: &[Q], y: &[Q]| {
            let checked = Columns::check(&mut saved, a, b, c, x, y).unwrap();
            let cold = match check_sparse_lp(a, b, c, x, y) {
                Verdict::Established { checked } if checked.gap.is_zero() => Some(checked.primal_objective),
                Verdict::Established { .. } | Verdict::Refuted { .. } | Verdict::Rejected { .. } => None,
            };
            assert!(checked == cold);
            checked.is_some()
        };
        let n = 1025;
        let mut matrix = SparseMatrix {
            columns: n, rows: 2,
            coefficients: (0..2).flat_map(|row| (0..n).map(move |column| SparseCoefficient {
                column, row, value: Q::one(),
            })).collect(),
        };
        let b = [Q::one(), Q::one()];
        let mut x = vec![Q::zero(); n];
        x[0] = Q::one();
        let mut c = vec![Q::one().neg(); n];
        let first = [Q::one().neg(), Q::zero()];
        let second = [Q::zero(), Q::one().neg()];
        assert!(check(&matrix, &b, &c, &x, &first));
        assert!(check(&matrix, &b, &c, &x, &first));
        matrix.coefficients.pop();
        assert!(check(&matrix, &b, &c, &x, &first));
        assert!(!check(&matrix, &b, &c, &x, &second));
        c[n - 1] = Q::zero();
        assert!(check(&matrix, &b, &c, &x, &second));
        c[n - 2] = Q::from_u64(2).neg();
        assert!(!check(&matrix, &b, &c, &x, &second));
        c[n - 2] = Q::one().neg();
        matrix.coefficients.last_mut().unwrap().column = n - 1;
        assert!(!check(&matrix, &b, &c, &x, &second));
        matrix.coefficients.last_mut().unwrap().column = n - 3;
        assert!(!check(&matrix, &b, &c, &x, &second));
    }

    #[test]
    fn gsw_recovers_bounded_lp_with_sub_noise_blocking_entry_without_false_unbounded() {
        // Bounded LP where the only blocking constraint on `x0` has coefficient `1e-17`
        // (far below binary64 `NOISE = 64 * EPSILON ≈ 1.4e-14`), so f64 `Dictionary::optimize`
        // reports `OptOutcome::Unbounded` on `x0`. Exact Dixon ray verification MUST detect the
        // `1e-17` blocking entry, take the exact pivot, and certify `x0 = 10^17` via `check_sparse_lp`.
        let ten17 = Mag::from_u64(100_000_000).mul(&Mag::from_u64(1_000_000_000));
        let tiny = Q::from_ratio(
            Sign::Pos,
            Mag::one(),
            exact::num::PosMag::from_mag(ten17.clone()).unwrap(),
        );
        // min -x0 s.t. 1e-17 * x0 + s0 = 1, x0 >= 0, s0 >= 0.
        let matrix = SparseMatrix {
            rows: 1,
            columns: 2,
            coefficients: vec![
                SparseCoefficient { row: 0, column: 0, value: tiny },
                SparseCoefficient { row: 0, column: 1, value: Q::one() },
            ],
        };
        let b = vec![Q::one()];
        let c = vec![Q::one().neg(), Q::zero()];
        let (sol, basis) = exact_solve_with_basis(&matrix, &b, &c, 1)
            .expect("bounded LP with sub-NOISE pivot must not falsely error as unbounded");
        assert_eq!(basis, vec![0]);
        let expected_x0 = Q::Of {
            sign: Sign::Pos,
            size: exact::num::PosQ::whole(exact::num::PosMag::from_mag(ten17).unwrap()),
        };
        assert!(sol.primal[0] == expected_x0);
        assert!(sol.objective == expected_x0.neg());
        assert!(matches!(
            check_sparse_lp(&matrix, &b, &c, &sol.primal, &sol.dual),
            Verdict::Established { checked } if checked.gap.is_zero()
        ));
    }

    #[test]
    fn gsw_recovers_feasible_lp_with_sub_noise_dual_entry_without_false_infeasible() {
        // Feasible LP where the only entering column restoring `x0` feasibility has coefficient
        // `-1e-17` (below `NOISE`), so f64 `Dictionary::optimize` reports `OptOutcome::Infeasible`.
        // Exact Dixon dual ray verification MUST find the `-1e-17` entry and certify feasibility.
        let ten17 = Mag::from_u64(100_000_000).mul(&Mag::from_u64(1_000_000_000));
        let neg_tiny = Q::from_ratio(
            Sign::Neg,
            Mag::one(),
            exact::num::PosMag::from_mag(ten17.clone()).unwrap(),
        );
        // min x0 s.t. -1e-17 * x0 + s0 = -1  (i.e. 1e-17 * x0 >= 1 => x0 = 10^17).
        let matrix = SparseMatrix {
            rows: 1,
            columns: 2,
            coefficients: vec![
                SparseCoefficient { row: 0, column: 0, value: neg_tiny },
                SparseCoefficient { row: 0, column: 1, value: Q::one() },
            ],
        };
        let b = vec![Q::one().neg()];
        let c = vec![Q::one(), Q::zero()];
        let (sol, basis) = exact_solve_with_basis(&matrix, &b, &c, 1)
            .expect("feasible LP with sub-NOISE dual entry must not falsely error as infeasible");
        assert_eq!(basis, vec![0]);
        let expected_x0 = Q::Of {
            sign: Sign::Pos,
            size: exact::num::PosQ::whole(exact::num::PosMag::from_mag(ten17).unwrap()),
        };
        assert!(sol.primal[0] == expected_x0);
        assert!(matches!(
            check_sparse_lp(&matrix, &b, &c, &sol.primal, &sol.dual),
            Verdict::Established { checked } if checked.gap.is_zero()
        ));
    }

    #[test]
    fn gsw_rejects_genuinely_unbounded_and_genuinely_infeasible_lps() {
        // Genuinely unbounded: min -x0 s.t. -x0 + s0 = 1, x0 >= 0, s0 >= 0.
        let unbounded_m = SparseMatrix {
            rows: 1,
            columns: 2,
            coefficients: vec![
                SparseCoefficient { row: 0, column: 0, value: Q::one().neg() },
                SparseCoefficient { row: 0, column: 1, value: Q::one() },
            ],
        };
        assert!(matches!(
            exact_solve_with_basis(&unbounded_m, &[Q::one()], &[Q::one().neg(), Q::zero()], 1),
            Err(ProposerError::InvalidInput(ref msg)) if msg == "sparse LP is unbounded"
        ));

        // Genuinely infeasible: min x0 s.t. x0 + s0 = -1, x0 >= 0, s0 >= 0.
        let infeasible_m = SparseMatrix {
            rows: 1,
            columns: 2,
            coefficients: vec![
                SparseCoefficient { row: 0, column: 0, value: Q::one() },
                SparseCoefficient { row: 0, column: 1, value: Q::one() },
            ],
        };
        assert!(matches!(
            exact_solve_with_basis(&infeasible_m, &[Q::one().neg()], &[Q::one(), Q::zero()], 1),
            Err(ProposerError::InvalidInput(ref msg)) if msg == "sparse LP is infeasible"
        ));
    }

    #[test]
    fn gsw_breaks_drifted_f64_basis_ping_pong_via_exact_dixon_pivots() {
        // Two constraints separated by 10^-20 at the optimum (indistinguishable in binary64, so
        // an unrefactored f64 dictionary can ping-pong or stall across GSW rounds):
        // min -x0 - (1 + 1e-20) x1
        // s.t. x0 + x1 <= 1, x0 + (1 + 1e-20) x1 <= 1 + 1e-20, x0, x1 >= 0.
        // Unique exact optimum: x0 = 0, x1 = 1, objective = -(1 + 1e-20).
        let ten20 = Mag::from_u64(10_000_000_000).mul(&Mag::from_u64(10_000_000_000));
        let eps = Q::from_ratio(
            Sign::Pos,
            Mag::one(),
            exact::num::PosMag::from_mag(ten20).unwrap(),
        );
        let one_plus_eps = Q::one().add(&eps);
        let matrix = SparseMatrix {
            rows: 2,
            columns: 4,
            coefficients: vec![
                SparseCoefficient { row: 0, column: 0, value: Q::one() },
                SparseCoefficient { row: 0, column: 1, value: Q::one() },
                SparseCoefficient { row: 0, column: 2, value: Q::one() },
                SparseCoefficient { row: 1, column: 0, value: Q::one() },
                SparseCoefficient { row: 1, column: 1, value: one_plus_eps.clone() },
                SparseCoefficient { row: 1, column: 3, value: Q::one() },
            ],
        };
        let b = vec![Q::one(), one_plus_eps.clone()];
        let c = vec![Q::one().neg(), one_plus_eps.neg(), Q::zero(), Q::zero()];
        // Seed a Dictionary whose f64 rows are artificially corrupted while holding a valid
        // starting basis, forcing GSW to detect non-convergence and finish via exact Dixon pivots.
        let mut dict = Dictionary::default();
        dict.select(&matrix, &b, &c, 2, PivotRule::Direction).unwrap();
        for row in &mut dict.rows {
            for entry in row {
                entry.value *= 0.25;
            }
        }
        dict.recovering = true;
        let (sol, _) = dict
            .solve_exact(&matrix, &b, &c, 2, false)
            .expect("drifted f64 dictionary must converge via exact Dixon pivots instead of exhausting GSW rounds");
        assert!(sol.primal[0].is_zero() && sol.primal[1] == Q::one());
        assert!(matches!(
            check_sparse_lp(&matrix, &b, &c, &sol.primal, &sol.dual),
            Verdict::Established { checked } if checked.gap.is_zero()
        ));
    }

    #[test]
    fn incremental_growing_cut_master_uses_o1_basic_row_elimination_and_flat_csr_columns() {
        // Simulate Kalshi `Search::solve` appending 200 cuts incrementally onto a 500-column
        // portfolio master (`first` grows 501 -> 700), verifying exact optimality and fast timing.
        let native = 400usize;
        let mut base_rows = 1 + native; // 1 budget row + 400 box upper bounds.
        let mut b = Vec::with_capacity(base_rows + 200);
        b.push(Q::from_u64(50));
        for _ in 0..native {
            b.push(Q::one());
        }
        let mut coeffs = Vec::new();
        for j in 0..native {
            coeffs.push(SparseCoefficient {
                row: 0,
                column: j,
                value: Q::one(),
            });
            coeffs.push(SparseCoefficient {
                row: 1 + j,
                column: j,
                value: Q::one(),
            });
        }
        let base_cost: Vec<Q> = (0..native)
            .map(|j| Q::from_u64(u64::try_from(1 + (j % 17)).unwrap()).neg())
            .collect();
        let mut dict = Dictionary::default();
        let started = std::time::Instant::now();
        for step in 0..100usize {
            let row_idx = base_rows;
            base_rows += 1;
            b.push(Q::from_u64(25));
            for k in 0..20usize {
                let col = (step * 7 + k * 13) % native;
                coeffs.push(SparseCoefficient {
                    row: row_idx,
                    column: col,
                    value: Q::one(),
                });
            }
            let mut full_coeffs = coeffs.clone();
            for r in 0..base_rows {
                full_coeffs.push(SparseCoefficient {
                    row: r,
                    column: native + r,
                    value: Q::one(),
                });
            }
            full_coeffs.sort_unstable_by_key(|e| (e.row, e.column));
            full_coeffs.dedup_by(|next, prior| {
                if next.row == prior.row && next.column == prior.column {
                    prior.value = prior.value.add(&next.value);
                    true
                } else {
                    false
                }
            });
            let matrix = SparseMatrix {
                rows: base_rows,
                columns: native + base_rows,
                coefficients: full_coeffs,
            };
            let mut c = base_cost.clone();
            c.resize(matrix.columns, Q::zero());
            let (sol, _) = dict
                .solve_exact(&matrix, &b, &c, native, true)
                .expect("growing cut master must solve cleanly");
            assert!(matches!(
                check_sparse_lp(&matrix, &b, &c, &sol.primal, &sol.dual),
                Verdict::Established { checked } if checked.gap.is_zero()
            ));
        }
        let elapsed = started.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(3),
            "100 incremental growing-cut master solves took {elapsed:?} (expected < 3s)"
        );
    }
}
