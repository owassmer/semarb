//! A floating point dictionary selects the active face. Only its column
//! indices survive. Recover native quantities and row prices on that face,
//! then require the original sparse kernel to accept both, with zero gap.
use super::{check_sparse_lp, invalid, q_div, ProposerError, SparseMatrix, SparseSolution};
use crate::factored::check_deadline;
use exact::certificate::Verdict;
use exact::num::{Mag, Sign, Q};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, ProposerError>;
type Row = BTreeMap<usize, f64>;

// A rejected basis goes back to exact polishing, even for one ulp.
// classified(measured_machine): pivot noise relative to one in binary64.
const NOISE: f64 = 64.0 * f64::EPSILON;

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

fn eliminate(row: &mut Row, pivot: &Row, multiple: f64) {
    for (&j, &a) in pivot {
        let value = row.entry(j).or_default();
        *value -= multiple * a;
        if value.abs() <= NOISE {
            row.remove(&j);
        }
    }
}

#[derive(Default)]
pub(super) struct Dictionary {
    rows: Vec<Row>,
    rhs: Vec<f64>,
    basic: Vec<usize>,
    reduced: Row,
    pivots: usize,
    incidence: Vec<BTreeSet<usize>>,
    infeasible: BTreeSet<(usize, usize)>,
}

impl Dictionary {
    fn pivot(&mut self, leaving: usize, entering: usize) -> bool {
        let mut row = std::mem::take(&mut self.rows[leaving]);
        let Some(d) = row.remove(&entering) else {
            return false;
        };
        row.insert(self.basic[leaving], 1.0);
        for value in row.values_mut() {
            *value /= d;
        }
        self.basic[leaving] = entering;
        let at = self.rhs[leaving] / d;
        self.rhs[leaving] = at;
        let affected = std::mem::take(&mut self.incidence[entering]);
        for i in affected {
            if i == leaving {
                continue;
            }
            let other = &mut self.rows[i];
            let k = other.remove(&entering).expect("pivot incidence");
            self.rhs[i] -= k * at;
            if self.rhs[i] < -NOISE {
                self.infeasible.insert((self.basic[i], i));
            } else {
                self.infeasible.remove(&(self.basic[i], i));
            }
            eliminate(other, &row, k);
            for j in row.keys() {
                if other.contains_key(j) {
                    self.incidence[*j].insert(i);
                } else {
                    self.incidence[*j].remove(&i);
                }
            }
        }
        self.infeasible.retain(|&(_, i)| i != leaving);
        if at < -NOISE {
            self.infeasible.insert((entering, leaving));
        }
        for j in row.keys() {
            self.incidence[*j].insert(leaving);
        }
        if let Some(k) = self.reduced.remove(&entering) {
            eliminate(&mut self.reduced, &row, k);
        }
        self.rows[leaving] = row;
        self.pivots += 1;
        at.is_finite()
    }

    fn optimize(&mut self) -> Result<bool> {
        // Bland tie breaks. Floating point cycling is a reason to repair
        // this face exactly, never an economic stopping condition.
        // Brent's cycle detector keeps one basis rather than the entire
        // sequence. An apparent repetition only requests exact repair.
        let mut checkpoint = self.basic.clone();
        let mut period = 0usize;
        let mut power = 1usize;
        loop {
            check_deadline()?;
            let next = if let Some(&(_, i)) = self.infeasible.first() {
                let cost = |j: &usize| match self.reduced.get(j) {
                    Some(cost) => *cost,
                    None => 0.0,
                };
                self.rows[i]
                    .iter()
                    .filter(|(_, v)| **v < -NOISE)
                    .map(|(&j, &v)| (j, cost(&j) / -v))
                    .min_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)))
                    .map(|(j, _)| (i, j))
            } else if let Some((&j, _)) = self.reduced.iter().find(|(_, v)| **v < -NOISE) {
                self.incidence[j]
                    .iter()
                    .filter_map(|&i| {
                        let a = self.rows[i][&j];
                        (a > NOISE).then_some((i, self.rhs[i].max(0.0) / a))
                    })
                    .min_by(|a, b| {
                        a.1.total_cmp(&b.1)
                            .then(self.basic[a.0].cmp(&self.basic[b.0]))
                    })
                    .map(|(i, _)| (i, j))
            } else {
                return Ok(true);
            };
            let Some((i, j)) = next else {
                return Ok(false);
            };
            if !self.pivot(i, j) {
                return Ok(false);
            }
            period += 1;
            if self.basic == checkpoint {
                return Ok(false);
            }
            if period == power {
                checkpoint.clone_from(&self.basic);
                period = 0;
                power = power.checked_mul(2).ok_or_else(|| invalid("pivot count overflow"))?;
            }
        }
    }

    pub(super) fn solve(
        &mut self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
    ) -> Result<Option<SparseSolution>> {
        if matrix.rows != b.len()
            || matrix.columns != c.len()
            || matrix.columns != native + matrix.rows
            || matrix.rows < self.rows.len()
        {
            return Err(invalid("numerical basis dimension mismatch"));
        }
        if self.rows.is_empty() {
            self.reduced = c[..native]
                .iter()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .map(|(j, v)| (j, scalar(v)))
                .collect();
        }
        self.incidence.resize_with(matrix.columns, BTreeSet::new);
        let first = self.rows.len();
        let mut cursor = matrix.coefficients.partition_point(|e| e.row < first);
        for (i, bound) in b.iter().enumerate().skip(first) {
            let mut rhs = scalar(bound);
            let mut row = Row::new();
            while let Some(e) = matrix.coefficients.get(cursor).filter(|e| e.row == i) {
                if e.column < native {
                    row.insert(e.column, scalar(&e.value));
                }
                cursor += 1;
            }
            if first != 0 {
                for r in 0..first {
                    if let Some(k) = row.remove(&self.basic[r]) {
                        rhs -= k * self.rhs[r];
                        eliminate(&mut row, &self.rows[r], k);
                    }
                }
            }
            if rhs < -NOISE {
                self.infeasible.insert((native + i, i));
            }
            for j in row.keys() {
                self.incidence[*j].insert(i);
            }
            self.basic.push(native + i);
            self.rhs.push(rhs);
            self.rows.push(row);
        }
        if !self.optimize()? {
            return Ok(None);
        }
        self.recover(matrix, b, c, native)
    }

    fn recover(
        &self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        native: usize,
    ) -> Result<Option<SparseSolution>> {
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
        if !solve_face(quantity, &mut primal)? || !solve_face(price, &mut dual)? {
            return Ok(None);
        }
        primal[native..].clone_from_slice(b);
        for e in &matrix.coefficients {
            if e.column < native && !primal[e.column].is_zero() {
                let use_ = e.value.mul(&primal[e.column]);
                let slack = &mut primal[native + e.row];
                *slack = slack.sub(&use_);
            }
        }
        let Verdict::Established { checked } = check_sparse_lp(matrix, b, c, &primal, &dual) else {
            return Ok(None);
        };
        if !checked.gap.is_zero() {
            return Ok(None);
        }
        Ok(Some(SparseSolution {
            primal,
            dual,
            objective: checked.primal_objective,
            pivots: self.pivots,
        }))
    }
}

type Equations = BTreeMap<usize, (BTreeMap<usize, Q>, Q)>;

// Eliminate only active equalities. Singleton resource and box rows
// disappear before any elimination on the coupled residual system.
fn solve_face(mut equations: Equations, out: &mut [Q]) -> Result<bool> {
    let mut stack = Vec::new();
    let mut incidence = vec![BTreeSet::new(); out.len()];
    let mut lengths = BTreeSet::new();
    for (&i, (row, _)) in &equations {
        lengths.insert((row.len(), i));
        for j in row.keys() {
            incidence[*j].insert(i);
        }
    }
    while let Some((_, i)) = lengths.pop_first() {
        check_deadline()?;
        let (mut row, rhs) = equations.remove(&i).expect("chosen equation");
        for col in row.keys() {
            incidence[*col].remove(&i);
        }
        let Some((j, scale)) = row.pop_first() else {
            return Ok(false);
        };
        let rhs = q_div(&rhs, &scale)?;
        for value in row.values_mut() {
            *value = q_div(value, &scale)?;
        }
        for r in std::mem::take(&mut incidence[j]) {
            let (other, b) = equations.get_mut(&r).expect("incident equality");
            lengths.remove(&(other.len(), r));
            let k = other.remove(&j).expect("incident coefficient");
            *b = b.sub(&k.mul(&rhs));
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
