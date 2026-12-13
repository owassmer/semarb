//! Separation across physical tickets, convex settlement hypotheses and
//! dependent recovery. A dual certificate is a weighted set of admissible
//! losing witnesses. It never grants a licence to mix distinct hypotheses
//! inside the response law of a single intervention.
use super::{invalid, probability_law, q_cmp, q_div, q_dot, Result, Q};
use crate::sparse_portfolio::solve_with_slack_basis;
use exact::conservation::sum_postings;
use exact::sparse::{SparseCoefficient, SparseMatrix};
use std::collections::BTreeMap;

/// One fully sized ticket. A fraction of it may be chosen only when
/// the debit lower bound and the grade credits scale to that fraction.
pub struct Column {
    pub book: usize,
    pub debit: Q,
    pub credit: Vec<Q>,
}

pub struct Exposure<'a> {
    pub columns: &'a [Column],
    /// Each hypothesis is the convex hull of its own vertices.
    pub hypotheses: &'a [&'a [Vec<Q>]],
}

/// Joint weights, normalized once across the competing hypotheses.
/// Each row's paid measure must meet its own completion constraint.
#[derive(Clone, PartialEq, Eq)]
pub struct Coupling {
    pub weights: Vec<Vec<Q>>,
    pub paid: Vec<Vec<Q>>,
    pub upper: Q,
}

#[derive(Default)]
struct Rows {
    b: Vec<Q>,
    entries: Vec<SparseCoefficient>,
}

impl Rows {
    fn add(&mut self, column: usize, value: Q) {
        if !value.is_zero() {
            self.entries.push(SparseCoefficient {
                row: self.b.len(),
                column,
                value,
            });
        }
    }

    fn close(&mut self, n: usize, limit: Q) {
        self.add(n + self.b.len(), Q::one());
        self.b.push(limit);
    }

    /// The primal chooses nonnegative fractions, at most one full
    /// ticket across all aliases of a book. The exact sparse verifier
    /// checks both sides before the dual becomes a proposed witness.
    fn solve(mut self, n: usize, books: &[usize], vertices: usize) -> Result<Vec<Q>> {
        let mut groups = BTreeMap::<_, Vec<usize>>::new();
        for (i, &book) in books.iter().enumerate() {
            groups.entry(book).or_default().push(i);
        }
        for group in groups.into_values() {
            for i in group {
                self.add(i, Q::one());
            }
            self.close(n, Q::one());
        }
        let a = SparseMatrix {
            rows: self.b.len(),
            columns: n + self.b.len(),
            coefficients: self.entries,
        };
        let mut objective = vec![Q::zero(); a.columns];
        objective[books.len()] = Q::one().neg();
        let result = solve_with_slack_basis(&a, &self.b, &objective, n)?;
        let total = sum_postings(&result.dual[..vertices]);
        if !total.is_negative() {
            return Err(invalid("missing dual separator"));
        }
        result.dual.iter().map(|x| q_div(x, &total)).collect()
    }
}

/// At certain completion all grade auxiliaries disappear. This also
/// handles the selector's signed net columns and unconstrained boxes.
pub(super) fn mixture(columns: &[Vec<Q>], laws: usize, books: &[usize]) -> Result<Vec<Q>> {
    if laws == 1 {
        return Ok(vec![Q::one()]);
    }
    let mut rows = Rows::default();
    let n = columns.len() + 1;
    for v in 0..laws {
        for (i, col) in columns.iter().enumerate() {
            rows.add(i, col[v].neg());
        }
        rows.add(columns.len(), Q::one());
        rows.close(n, Q::zero());
    }
    let mut weights = rows.solve(n, books, laws)?;
    weights.truncate(laws);
    if !probability_law(&weights) {
        return Err(invalid("invalid normalized separator"));
    }
    Ok(weights)
}

impl Exposure<'_> {
    fn validate(&self, mass: &Q) -> Result<usize> {
        let n = self
            .columns
            .first()
            .ok_or_else(|| invalid("empty ticket family"))?
            .credit
            .len();
        if mass.is_negative()
            || q_cmp(mass, &Q::one()).is_gt()
            || self.hypotheses.is_empty()
            || n == 0
            || self.columns.iter().any(|x| {
                x.debit.is_negative() || x.credit.len() != n || x.credit.iter().any(Q::is_negative)
            })
            || self
                .hypotheses
                .iter()
                .any(|h| h.is_empty() || h.iter().any(|p| p.len() != n || !probability_law(p)))
        {
            return Err(invalid("inconsistent family exposure"));
        }
        Ok(n)
    }

    /// For fractions x let C_g be the basket credit in grade g. The
    /// minimum credit over paid submeasures of mass m is the maximum
    /// over y ≥ 0 of m y − max_v Σ p_vg (y − C_g)₊. One y per
    /// hypothesis keeps *all* its vertices in the same optimization.
    fn partial(&self, mass: &Q, grades: usize, books: &[usize]) -> Result<Vec<Q>> {
        let mut rows = Rows::default();
        let target = books.len();
        let rate = |h: usize| target + 1 + h * (grades + 1);
        let n = rate(self.hypotheses.len());
        for (h, vertices) in self.hypotheses.iter().enumerate() {
            for p in *vertices {
                for (i, col) in self.columns.iter().enumerate() {
                    rows.add(i, col.debit.clone());
                }
                rows.add(target, Q::one());
                rows.add(rate(h), mass.neg());
                for (g, weight) in p.iter().enumerate() {
                    rows.add(rate(h) + 1 + g, weight.clone());
                }
                rows.close(n, Q::zero());
            }
        }
        let vertices = rows.b.len();
        for h in 0..self.hypotheses.len() {
            for g in 0..grades {
                for (i, col) in self.columns.iter().enumerate() {
                    rows.add(i, col.credit[g].neg());
                }
                rows.add(rate(h), Q::one());
                rows.add(rate(h) + 1 + g, Q::one().neg());
                rows.close(n, Q::zero());
            }
        }
        rows.solve(n, books, vertices)
    }

    pub fn separate(&self, mass: &Q) -> Result<Coupling> {
        let grades = self.validate(mass)?;
        let books = self.columns.iter().map(|x| x.book).collect::<Vec<_>>();
        let vertices = self.hypotheses.iter().map(|h| h.len()).sum();
        let full = *mass == Q::one();
        let dual = if full {
            let columns = self
                .columns
                .iter()
                .map(|x| {
                    self.hypotheses
                        .iter()
                        .flat_map(|h| h.iter())
                        .map(|p| Ok(q_dot(&x.credit, p)?.sub(&x.debit)))
                        .collect::<Result<Vec<_>>>()
                })
                .collect::<Result<Vec<_>>>()?;
            mixture(&columns, vertices, &books)?
        } else {
            self.partial(mass, grades, &books)?
        };
        let mut cut = Coupling {
            weights: Vec::new(),
            paid: Vec::new(),
            upper: Q::zero(),
        };
        let mut i = 0;
        let mut j = vertices;
        for family in self.hypotheses {
            let weights = dual[i..i + family.len()].to_vec();
            i += family.len();
            let paid = if full {
                marginal(family, &weights, grades)
            } else {
                let row = dual[j..j + grades].to_vec();
                j += grades;
                row
            };
            cut.weights.push(weights);
            cut.paid.push(paid);
        }
        cut.upper = self.ceiling(&cut.paid)?;
        self.verify(mass, &cut)?;
        Ok(cut)
    }

    fn ceiling(&self, paid: &[Vec<Q>]) -> Result<Q> {
        let mut books = BTreeMap::new();
        for col in self.columns {
            let mut gain = col.debit.neg();
            for row in paid {
                gain = gain.add(&q_dot(row, &col.credit)?);
            }
            let best = books.entry(col.book).or_insert_with(Q::zero);
            *best = best.max(&gain);
        }
        Ok(sum_postings(&books.into_values().collect::<Vec<_>>()))
    }

    /// Verification uses only dimensions, normalization, witness
    /// feasibility and a maximum per physical book. No simplex rerun.
    pub fn verify(&self, mass: &Q, cut: &Coupling) -> Result<()> {
        let grades = self.validate(mass)?;
        if cut.weights.len() != self.hypotheses.len() || cut.paid.len() != self.hypotheses.len() {
            return Err(invalid("incomplete execution witness"));
        }
        let mut total = Q::zero();
        for ((family, w), x) in self.hypotheses.iter().zip(&cut.weights).zip(&cut.paid) {
            if w.len() != family.len()
                || w.iter().any(Q::is_negative)
                || x.len() != grades
                || x.iter().any(Q::is_negative)
            {
                return Err(invalid("invalid execution measure"));
            }
            let weight = sum_postings(w);
            if sum_postings(x).sub(&mass.mul(&weight)).is_negative()
                || x.iter()
                    .zip(marginal(family, w, grades))
                    .any(|(a, b)| a.sub(&b).is_positive())
            {
                return Err(invalid("recovery violates the joint law"));
            }
            total = total.add(&weight);
        }
        if total != Q::one() || self.ceiling(&cut.paid)? != cut.upper {
            return Err(invalid("incorrect family ceiling"));
        }
        Ok(())
    }
}

fn marginal(family: &[Vec<Q>], weights: &[Q], grades: usize) -> Vec<Q> {
    let mut result = vec![Q::zero(); grades];
    for (p, w) in family.iter().zip(weights) {
        for (m, v) in result.iter_mut().zip(p) {
            *m = m.add(&w.mul(v));
        }
    }
    result
}
