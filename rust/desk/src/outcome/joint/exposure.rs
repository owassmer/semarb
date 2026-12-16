//! Reverse incidence for the retained native columns of one funding cut.
//! Matrix entries are immutable. Link them as the builder retains them,
//! without allocating a second copy of their exact coefficients.
use super::{Column, Joint};
use exact::{
    certificate::Verdict,
    num::{Cmp, Q},
    sparse::{check_sparse_primal, SparseCoefficient, SparseMatrix},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, Weak},
};

pub(super) struct ExposureIndex {
    pub(super) matrix: Arc<SparseMatrix>,
    head: Vec<usize>,
    next: Vec<usize>,
    held: BTreeSet<usize>,
    proceeds: bool,
}

impl ExposureIndex {
    pub(super) fn new(columns: &[Column], mut matrix: SparseMatrix) -> Self {
        let mut head = vec![usize::MAX; columns.len()];
        let mut next = Vec::with_capacity(matrix.coefficients.len());
        let mut held = BTreeSet::new();
        let mut proceeds = false;
        matrix.coefficients.retain(|entry| {
            if entry.value.is_zero() {
                return false;
            }
            let mut previous = usize::MAX;
            if let Some(link) = head.get_mut(entry.column) {
                proceeds |= entry.value.is_negative();
                if columns[entry.column].hold.is_positive() {
                    held.insert(entry.column);
                }
                previous = *link;
                *link = next.len();
            }
            next.push(previous);
            true
        });
        Self {
            matrix: Arc::new(matrix),
            head,
            next,
            held,
            proceeds,
        }
    }

    fn terms(&self, column: usize) -> impl Iterator<Item = &SparseCoefficient> {
        let mut at = self.head[column];
        std::iter::from_fn(move || {
            if at == usize::MAX {
                return None;
            }
            let term = &self.matrix.coefficients[at];
            at = self.next[at];
            Some(term)
        })
    }

    pub(super) fn remaining(
        &self,
        added: &BTreeMap<usize, Q>,
        bounds: &proposer::factored::Bounds,
    ) -> Result<BTreeMap<usize, Q>, String> {
        if self.proceeds || bounds.len() != self.matrix.rows {
            return Err("invalid armed funding cut".into());
        }
        let mut remaining = BTreeMap::new();
        for (&column, units) in added {
            if column >= self.head.len() || !units.is_positive() {
                return Err("invalid added reservation".into());
            }
            for term in self.terms(column) {
                // Several armed orders can draw on one pool or depth row.
                // Only its first charge reads the original bound.
                let previous = match remaining.get(&term.row) {
                    Some(value) => value,
                    None => &bounds[term.row],
                };
                let slack = previous.sub(&term.value.mul(units));
                if slack.is_negative() {
                    return Err("armed reservation exceeds portfolio row".into());
                }
                remaining.insert(term.row, slack);
            }
        }
        Ok(remaining)
    }
}

/// Only the original published cut can identify a search. A cash revision
/// can share the matrix while changing the original funding limits. Weak identities prevent
/// address reuse without retaining the old matrix or market inventory.
pub struct ExposureKey {
    version: Weak<()>,
    exposure: Weak<ExposureIndex>,
    columns: Weak<Vec<Column>>,
    matrix: Weak<SparseMatrix>,
    depth: Weak<super::depth::Depth>,
}

impl ExposureKey {
    pub fn matches(&self, joint: &Joint) -> bool {
        self.version.as_ptr() == Arc::as_ptr(&joint.version)
            && self.exposure.as_ptr() == Arc::as_ptr(&joint.exposure)
            && self.columns.as_ptr() == Arc::as_ptr(&joint.columns)
            && self.matrix.as_ptr() == Arc::as_ptr(&joint.problem.portfolio_a)
            && self.depth.as_ptr() == Arc::as_ptr(&joint.depth)
    }
}

impl Joint {
    pub fn exposure_key(&self) -> ExposureKey {
        ExposureKey {
            version: Arc::downgrade(&self.version),
            exposure: Arc::downgrade(&self.exposure),
            columns: Arc::downgrade(&self.columns),
            matrix: Arc::downgrade(&self.problem.portfolio_a),
            depth: Arc::downgrade(&self.depth),
        }
    }

    pub fn shares_exposure(&self, other: &Self) -> bool {
        self.exposure_key().matches(other)
    }

    pub fn require_debits(&self) -> Result<(), String> {
        if self.exposure.proceeds {
            return Err("a portfolio row credits unexecuted contingent proceeds".into());
        }
        Ok(())
    }

    /// A pending cancellation leaves the working position fully reserved.
    /// The support is the union of those positions and every armed entry.
    /// A row outside its incidence has zero use and the nonnegative bound
    /// constructed by Rows::row as its unique slack.
    pub fn can_arm(&self, entries: &BTreeMap<usize, Q>) -> Result<bool, String> {
        self.require_debits()?;
        let mut rows = BTreeMap::<usize, Vec<(usize, &Q)>>::new();
        let mut point = Vec::with_capacity(entries.len() + self.exposure.held.len());
        for (&column, units) in entries.iter().chain(
            self.exposure
                .held
                .iter()
                .map(|column| (column, &self.columns[*column].hold)),
        ) {
            let native = self.columns.get(column).ok_or("unknown armed column")?;
            if !units.is_positive()
                || units.compare(&native.units) == Cmp::Greater
                || (native.hold.is_positive() && entries.contains_key(&column))
            {
                return Ok(false);
            }
            for coefficient in self.exposure.terms(column) {
                rows.entry(coefficient.row)
                    .or_default()
                    .push((point.len(), &coefficient.value));
            }
            point.push(units.clone());
        }
        let mut matrix = SparseMatrix {
            rows: rows.len(),
            columns: point.len() + rows.len(),
            coefficients: Vec::new(),
        };
        let mut bounds = Vec::with_capacity(rows.len());
        for (row, (source, terms)) in rows.into_iter().enumerate() {
            let bound = &self.problem.portfolio_b[source];
            let mut slack = bound.clone();
            for (column, value) in terms {
                slack = slack.sub(&value.mul(&point[column]));
                matrix.coefficients.push(SparseCoefficient {
                    row,
                    column,
                    value: value.clone(),
                });
            }
            matrix.coefficients.push(SparseCoefficient {
                row,
                column: point.len(),
                value: Q::one(),
            });
            point.push(slack);
            bounds.push(bound.clone());
        }
        match check_sparse_primal(&matrix, &bounds, &point) {
            Verdict::Established { checked: true } => self
                .depth
                .conflict_sparse(entries)
                .map(|conflict| !conflict)
                .map_err(|e| e.to_string()),
            Verdict::Refuted { .. } | Verdict::Established { checked: false } => Ok(false),
            Verdict::Rejected { .. } => Err("invalid contingent funding certificate".into()),
        }
    }
}

// Search bounds only. Publication requires Joint::can_arm on the entire
// chosen set against the original matrix and exact shared liquidity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Limit {
    Column(usize),
    Row(usize),
    Route(u64),
    Resource(u64),
}

#[derive(Default)]
struct Headroom {
    slack: BTreeMap<Limit, Q>,
    undo: Vec<(Limit, Option<Q>)>,
}

impl Headroom {
    fn charge(&mut self, key: Limit, bound: &Q, amount: &Q) {
        let remaining = match self.slack.get(&key) {
            Some(slack) => slack,
            None => bound,
        }
        .sub(amount);
        self.undo.push((key, self.slack.insert(key, remaining)));
    }

    fn rewind(&mut self, mark: usize) {
        for (key, previous) in self.undo.drain(mark..).rev() {
            if let Some(value) = previous {
                self.slack.insert(key, value);
            } else {
                self.slack.remove(&key);
            }
        }
    }
}

pub struct Admissions<'a> {
    joint: &'a Joint,
    limits: Headroom,
    marks: Vec<usize>,
}

impl Joint {
    pub fn admissions(&self, base: &BTreeMap<usize, Q>) -> Result<Admissions<'_>, String> {
        self.require_debits()?;
        let mut search = Admissions {
            joint: self,
            limits: Headroom::default(),
            marks: Vec::new(),
        };
        for &column in &self.exposure.held {
            search.debit(column, &self.columns[column].hold);
        }
        if !search.include(base, true, 0)? {
            return Err("infeasible standing exposure".into());
        }
        search.limits.undo.clear();
        Ok(search)
    }
}

impl Admissions<'_> {
    fn debit(&mut self, column: usize, units: &Q) {
        for term in self.joint.exposure.terms(column) {
            self.limits.charge(
                Limit::Row(term.row),
                &self.joint.problem.portfolio_b[term.row],
                &term.value.mul(units),
            );
        }
    }

    fn include(
        &mut self,
        entries: &BTreeMap<usize, Q>,
        standing: bool,
        mark: usize,
    ) -> Result<bool, String> {
        for (&column, units) in entries {
            let native = self
                .joint
                .columns
                .get(column)
                .ok_or("unknown armed column")?;
            if native.hold.is_positive()
                || !units.is_positive()
                || units.compare(&native.units) == Cmp::Greater
            {
                return Ok(false);
            }
            self.limits
                .charge(Limit::Column(column), &Q::one(), &Q::one());
            self.debit(column, units);
        }
        self.joint
            .depth
            .charges(entries, standing, |key, bound, amount| {
                self.limits.charge(key, bound, amount);
            })?;
        Ok(self.limits.undo[mark..]
            .iter()
            .all(|(key, _)| !self.limits.slack[key].is_negative()))
    }

    pub fn push(&mut self, entries: &BTreeMap<usize, Q>) -> Result<bool, String> {
        let mark = self.limits.undo.len();
        self.marks.push(mark);
        let result = self.include(entries, false, mark);
        if !matches!(result, Ok(true)) {
            self.pop();
        }
        result
    }

    pub fn pop(&mut self) {
        self.limits
            .rewind(self.marks.pop().expect("one mark per admitted bid"));
    }
}
