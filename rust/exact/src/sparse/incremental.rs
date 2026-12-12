//! Sealed, exact sparse LP certificates. Only the kernel builds the two
//! incidence indexes. An update names replacement values, never the rows or
//! columns it claims are affected. The matrix and its coordinate system are
//! immutable; a change to either requires a new initial certificate.
//!
//! For min c·x with Ax=b and x≥0, maintain (point, price, margin):
//!   columns (x, c, c−Aᵀy), rows (y, b, b−Ax).
//! Each changed point scatters through *all* of its edges on the opposite
//! axis. Each changed price affects its own margin directly. Check the two
//! complete objective changes independently; a nonzero gap never commits.
use super::{
    check_sparse_lp, sparse_transpose_vector, RejectReason, SparseMatrix, Verdict, WitnessKind,
    WitnessLoc,
};
use crate::num::Q;
use crate::opt::Opt;
use alloc::vec::Vec;

/// Absolute replacements in strictly increasing coordinate order. The
/// evidence producer owns bounds and costs. Only the witnesses are proposed.
pub struct Delta<'a> {
    pub from: u64,
    pub to: u64,
    pub bounds: &'a [(usize, Q)],
    pub costs: &'a [(usize, Q)],
    pub primal: &'a [(usize, Q)],
    pub dual: &'a [(usize, Q)],
}

struct Axis {
    point: Vec<Q>,
    price: Vec<Q>,
    margin: Vec<Q>,
    edges: Vec<Vec<(usize, Q)>>,
    // Reverse index into the *current* patch. Stale offsets cannot refer
    // to a different coordinate: slot checks the forward identity too.
    slots: Vec<usize>,
}

struct Change {
    index: usize,
    point: Q,
    price: Q,
    margin: Q,
}

struct Patch {
    changes: Vec<Change>,
    objective: Q,
}

/// Cold creation proves the full LP. No external construction, deserialization
/// or mutable access to the certified values, residuals or incidence indexes.
pub struct Certified {
    matrix: SparseMatrix,
    rows: Axis,
    columns: Axis,
    revision: u64,
    objective: Q,
}

fn ordered(edits: &[(usize, Q)], len: usize) -> bool {
    let mut i = 0;
    while i < edits.len() {
        if edits[i].0 >= len || (i > 0 && edits[i - 1].0 >= edits[i].0) {
            return false;
        }
        i += 1;
    }
    true
}

/// Update a single contribution *after* both point and price changes. In
/// particular Δprice·Δpoint is included exactly once.
fn revalue(total: &Q, old_point: &Q, old_price: &Q, new_point: &Q, new_price: &Q) -> Q {
    total
        .sub(&old_point.mul(old_price))
        .add(&new_point.mul(new_price))
}

fn scatter(margin: &Q, coefficient: &Q, delta: &Q) -> Q {
    margin.sub(&coefficient.mul(delta))
}

impl Axis {
    fn new(point: Vec<Q>, price: Vec<Q>, margin: Vec<Q>) -> Self {
        let mut edges = Vec::new();
        let mut slots = Vec::new();
        let mut i = 0;
        while i < point.len() {
            edges.push(Vec::new());
            slots.push(0);
            i += 1;
        }
        Self {
            point,
            price,
            margin,
            edges,
            slots,
        }
    }

    fn slot(&mut self, changes: &mut Vec<Change>, index: usize) -> usize {
        let k = self.slots[index];
        if k < changes.len() && changes[k].index == index {
            return k;
        }
        let next = changes.len();
        changes.push(Change {
            index,
            point: self.point[index].clone(),
            price: self.price[index].clone(),
            margin: self.margin[index].clone(),
        });
        self.slots[index] = next;
        next
    }

    fn stage(
        &mut self,
        points: &[(usize, Q)],
        prices: &[(usize, Q)],
        other: &Axis,
        moves: &[(usize, Q)],
    ) -> Vec<Change> {
        let mut changes = Vec::new();
        let mut i = 0;
        while i < points.len() {
            let k = self.slot(&mut changes, points[i].0);
            changes[k].point = points[i].1.clone();
            i += 1;
        }
        i = 0;
        while i < prices.len() {
            let j = prices[i].0;
            let k = self.slot(&mut changes, j);
            let delta = prices[i].1.sub(&self.price[j]);
            changes[k].price = prices[i].1.clone();
            changes[k].margin = changes[k].margin.add(&delta);
            i += 1;
        }
        i = 0;
        while i < moves.len() {
            let j = moves[i].0;
            let delta = moves[i].1.sub(&other.point[j]);
            if !delta.is_zero() {
                let edges = &other.edges[j];
                let mut h = 0;
                while h < edges.len() {
                    let k = self.slot(&mut changes, edges[h].0);
                    changes[k].margin = scatter(&changes[k].margin, &edges[h].1, &delta);
                    h += 1;
                }
            }
            i += 1;
        }
        changes
    }

    fn check(&self, changes: Vec<Change>, columns: bool, total: &Q) -> Verdict<Patch> {
        let mut objective = total.clone();
        let mut i = 0;
        while i < changes.len() {
            let cell = &changes[i];
            let j = cell.index;
            if columns {
                if cell.point.is_negative() {
                    return Verdict::Refuted {
                        kind: WitnessKind::LpPrimalNegative,
                        loc: WitnessLoc::Index { index: j },
                        violation: cell.point.neg(),
                    };
                }
                if cell.margin.is_negative() {
                    return Verdict::Refuted {
                        kind: WitnessKind::LpDualInfeasible,
                        loc: WitnessLoc::Index { index: j },
                        violation: cell.margin.neg(),
                    };
                }
            } else if !cell.margin.is_zero() {
                return Verdict::Refuted {
                    kind: WitnessKind::LpPrimalEquality,
                    loc: WitnessLoc::Index { index: j },
                    violation: cell.margin.abs(),
                };
            }
            objective = revalue(
                &objective,
                &self.point[j],
                &self.price[j],
                &cell.point,
                &cell.price,
            );
            i += 1;
        }
        Verdict::Established {
            checked: Patch { changes, objective },
        }
    }

    fn commit(&mut self, changes: &[Change]) {
        let mut i = 0;
        while i < changes.len() {
            let cell = &changes[i];
            let j = cell.index;
            self.point[j] = cell.point.clone();
            self.price[j] = cell.price.clone();
            self.margin[j] = cell.margin.clone();
            i += 1;
        }
    }
}

impl Certified {
    pub fn start(
        matrix: SparseMatrix,
        b: Vec<Q>,
        c: Vec<Q>,
        primal: Vec<Q>,
        dual: Vec<Q>,
        revision: u64,
    ) -> Verdict<Self> {
        let checked = match check_sparse_lp(&matrix, &b, &c, &primal, &dual) {
            Verdict::Established { checked } => checked,
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                return Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                }
            }
        };
        if !checked.gap.is_zero() {
            return Verdict::Refuted {
                kind: WitnessKind::LpDualityGap,
                loc: WitnessLoc::Index { index: 0 },
                violation: checked.gap,
            };
        }
        let mut margin = match sparse_transpose_vector(&matrix, &dual) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                }
            }
        };
        let mut i = 0;
        while i < c.len() {
            margin[i] = c[i].sub(&margin[i]);
            i += 1;
        }
        let mut columns = Axis::new(primal, c, margin);
        let mut rows = Axis::new(dual, b, super::zeros(matrix.rows));
        i = 0;
        while i < matrix.coefficients.len() {
            let e = &matrix.coefficients[i];
            columns.edges[e.column].push((e.row, e.value.clone()));
            rows.edges[e.row].push((e.column, e.value.clone()));
            i += 1;
        }
        Verdict::Established {
            checked: Self {
                matrix,
                rows,
                columns,
                revision,
                objective: checked.primal_objective,
            },
        }
    }

    /// Transactional check. Rejected/refuted batches can only change scratch
    /// offsets, never the mathematical state, revision or accepted witness.
    pub fn advance(&mut self, d: &Delta<'_>) -> Verdict<Q> {
        if self.revision != d.from || d.to <= d.from {
            return Verdict::Rejected {
                reason: RejectReason::InvalidContinuation,
            };
        }
        if !ordered(d.primal, self.matrix.columns)
            || !ordered(d.costs, self.matrix.columns)
            || !ordered(d.dual, self.matrix.rows)
            || !ordered(d.bounds, self.matrix.rows)
        {
            return Verdict::Rejected {
                reason: RejectReason::SparseCoordinateOrder,
            };
        }
        let pending = self.rows.stage(d.dual, d.bounds, &self.columns, d.primal);
        let rows = match self.rows.check(pending, false, &self.objective) {
            Verdict::Established { checked } => checked,
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                return Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                }
            }
        };
        let pending = self.columns.stage(d.primal, d.costs, &self.rows, d.dual);
        let columns = match self.columns.check(pending, true, &self.objective) {
            Verdict::Established { checked } => checked,
            Verdict::Rejected { reason } => return Verdict::Rejected { reason },
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                return Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                }
            }
        };
        let gap = columns.objective.sub(&rows.objective);
        if !gap.is_zero() {
            return Verdict::Refuted {
                kind: WitnessKind::LpDualityGap,
                loc: WitnessLoc::Index { index: 0 },
                violation: gap.abs(),
            };
        }
        self.columns.commit(&columns.changes);
        self.rows.commit(&rows.changes);
        self.revision = d.to;
        self.objective = columns.objective;
        Verdict::Established {
            checked: self.objective.clone(),
        }
    }

    pub fn matrix(&self) -> &SparseMatrix {
        &self.matrix
    }
    pub fn bounds(&self) -> &[Q] {
        &self.rows.price
    }
    pub fn costs(&self) -> &[Q] {
        &self.columns.price
    }
    pub fn primal(&self) -> &[Q] {
        &self.columns.point
    }
    pub fn dual(&self) -> &[Q] {
        &self.rows.point
    }
    pub fn revision(&self) -> u64 {
        self.revision
    }
    pub fn objective(&self) -> &Q {
        &self.objective
    }
}
