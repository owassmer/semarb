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
    sync::Arc,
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
        bounds: &[Q],
    ) -> Result<Vec<Q>, String> {
        if self.proceeds || bounds.len() != self.matrix.rows {
            return Err("invalid armed funding cut".into());
        }
        let mut remaining = bounds.to_vec();
        for (&column, units) in added {
            if column >= self.head.len() || !units.is_positive() {
                return Err("invalid added reservation".into());
            }
            for term in self.terms(column) {
                let slack = &mut remaining[term.row];
                *slack = slack.sub(&term.value.mul(units));
                if slack.is_negative() {
                    return Err("armed reservation exceeds portfolio row".into());
                }
            }
        }
        Ok(remaining)
    }
}

impl Joint {
    /// Every branch must refer to the same retained native projection.
    pub fn shares_exposure(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.exposure, &other.exposure)
            && Arc::ptr_eq(&self.columns, &other.columns)
            && Arc::ptr_eq(&self.problem.portfolio_a, &other.problem.portfolio_a)
            && Arc::ptr_eq(&self.depth, &other.depth)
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
