//! Bounds over an implicit family, not an ordering of standalone trades.
//! For each surviving settlement law, one feasible completion of the
//! intervention set is enough for an upper bound on its infimum. In the
//! native horizon model with only a lower bound on completion probability,
//! completion with probability one is such a witness. The caller must NOT
//! use it when additional restrictions can exclude that distribution.
use crate::qmath::{q_cmp, q_div, q_dot, ProposerError};
use crate::sparse_portfolio::solve_with_slack_basis;
use exact::growth_certificate::probability_law;
use exact::num::Q;
use exact::sparse::{SparseCoefficient, SparseMatrix};
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, ProposerError>;
fn invalid(s: &str) -> ProposerError {
    ProposerError::InvalidInput(s.into())
}

/// Columns are upper bounds on NET signed contributions in each joint
/// grade. They may include a relaxation over physical route assignments.
/// Each law is common to all legs. There is no multiplication of marginals.
pub struct Completion {
    columns: Vec<Vec<Q>>,
    separator: Vec<Q>,
    scale: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Bound {
    pub weights: Vec<Q>,
    pub upper: Q,
}

impl Completion {
    pub fn new(opening: &Q, elapsed: &Q, net: &[Vec<Q>], laws: &[Vec<Q>]) -> Result<Self> {
        if !opening.is_positive()
            || !elapsed.is_positive()
            || net.is_empty()
            || laws.is_empty()
            || laws.iter().any(|row| !probability_law(row))
        {
            return Err(invalid("incomplete native growth relaxation"));
        }
        let columns = net
            .iter()
            .map(|col| {
                laws.iter()
                    .map(|law| q_dot(col, law))
                    .collect::<Result<Vec<_>>>()
            })
            .collect::<Result<Vec<_>>>()?;
        let separator = mixture(&columns, laws.len())?;
        Ok(Self {
            columns,
            separator,
            scale: opening.mul(elapsed),
        })
    }

    /// log(1+g/W) <= g/W pointwise, with no assumption on the sign of g.
    /// For every law mixture, maximize its weighted tangent over the box of
    /// remaining tickets. The optional decision is made AFTER mixing laws,
    /// not independently within each grade. Ignore shared capacity here;
    /// dropping a constraint relaxes, it never licenses an activation.
    fn price(&self, bounds: &[(usize, Q, Q)], weights: &[Q]) -> Result<Q> {
        if !probability_law(weights) {
            return Err(invalid("invalid separating measure"));
        }
        let mut seen = BTreeSet::new();
        let mut total = Q::zero();
        for (i, lo, hi) in bounds {
            if !seen.insert(i)
                || lo.is_negative()
                || q_cmp(lo, hi).is_gt()
                || q_cmp(hi, &Q::one()).is_gt()
            {
                return Err(invalid("invalid ticket box"));
            }
            let col = self
                .columns
                .get(*i)
                .ok_or_else(|| invalid("foreign growth column"))?;
            let v = q_dot(col, weights)?;
            total = total.add(&v.mul(if v.is_negative() { lo } else { hi }));
        }
        q_div(&total, &self.scale)
    }

    pub fn verify_box(&self, bounds: &[(usize, Q, Q)], w: &Bound) -> Result<()> {
        if self.price(bounds, &w.weights)? != w.upper {
            return Err(invalid("wrong branch ceiling"));
        }
        Ok(())
    }
    /// Each coordinate ranges over a fraction of one reference order.
    /// The caller must supply upper columns valid at *every* such size.
    /// A proportional share of a rounded fee is not such a column.
    pub fn bound_box(&self, bounds: &[(usize, Q, Q)]) -> Result<Bound> {
        let mut upper = self.price(bounds, &self.separator)?;
        let mut weights = self.separator.clone();
        for i in 0..weights.len() {
            let mut total = Q::zero();
            for (j, lo, hi) in bounds {
                let v = &self.columns[*j][i];
                total = total.add(&v.mul(if v.is_negative() { lo } else { hi }));
            }
            let value = q_div(&total, &self.scale)?;
            if q_cmp(&value, &upper).is_lt() {
                upper = value;
                weights.fill(Q::zero());
                weights[i] = Q::one();
            }
        }
        Ok(Bound { upper, weights })
    }
    fn tickets(selected: &[usize], optional: &[usize]) -> Vec<(usize, Q, Q)> {
        selected
            .iter()
            .map(|&i| (i, Q::one(), Q::one()))
            .chain(optional.iter().map(|&i| (i, Q::zero(), Q::one())))
            .collect()
    }
    pub fn verify(&self, selected: &[usize], optional: &[usize], w: &Bound) -> Result<()> {
        self.verify_box(&Self::tickets(selected, optional), w)
    }
    pub fn bound(&self, selected: &[usize], optional: &[usize]) -> Result<Bound> {
        self.bound_box(&Self::tickets(selected, optional))
    }
}

/// Solve once for a separating distribution across the whole family. Its
/// validity below does not rely on optimality of the proposed separator.
fn mixture(columns: &[Vec<Q>], laws: usize) -> Result<Vec<Q>> {
    if laws == 1 {
        return Ok(vec![Q::one()]);
    }
    let n = columns.len();
    let rows = laws + n;
    let native = n + 1;
    let mut a = SparseMatrix {
        rows,
        columns: native + rows,
        coefficients: vec![],
    };
    let mut b = vec![Q::zero(); rows];
    let mut c = vec![Q::zero(); a.columns];
    c[n] = Q::one().neg();
    for (row, rhs) in b.iter_mut().enumerate() {
        let mut add = |column, value: Q| {
            if !value.is_zero() {
                a.coefficients
                    .push(SparseCoefficient { row, column, value });
            }
        };
        if row < laws {
            for (j, x) in columns.iter().enumerate() {
                add(j, x[row].neg());
            }
            add(n, Q::one());
        } else {
            add(row - laws, Q::one());
            *rhs = Q::one();
        }
        add(native + row, Q::one());
    }
    let solution = solve_with_slack_basis(&a, &b, &c, native)?;
    let total = solution.dual[..laws]
        .iter()
        .fold(Q::zero(), |x, y| x.sub(y));
    if !total.is_positive() {
        return Err(invalid("missing dual separator"));
    }
    solution.dual[..laws]
        .iter()
        .map(|x| q_div(&x.neg(), &total))
        .collect()
}
