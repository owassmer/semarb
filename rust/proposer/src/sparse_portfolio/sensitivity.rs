//! Parametric simplex on a fixed sparse matrix with identity slacks. The
//! active region is x_B + B⁻¹ Δb ≥ 0 and r_N + Δc_N − Δc_B B⁻¹ A_N ≥ 0.
//! No second inverse: B⁻¹ is already indexed by the original slack columns.
//! `advance` visits only the affected dictionary entries and never pivots.
//! The exact kernel binds and certifies each replacement against its own
//! fixed incidence indexes. A certified LP is not authorization to trade.
use super::{invalid, ProposerError, SparseMatrix, SparseSolution, Tableau};
use crate::qmath::verdict_to_result;
use exact::num::Q;
use exact::sparse::incremental::{Certified, Delta};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, ProposerError>;
type Patch = BTreeMap<usize, Q>;

/// Absolute replacement values in strictly increasing coordinate order.
/// The caller's revision covers the entire fixed ordering, units, eligibility
/// and evidence cut. A change of incidence or interpretation needs a new book.
pub struct Update<'a> {
    pub from: u64,
    pub to: u64,
    pub bounds: &'a [(usize, Q)],
    pub costs: &'a [(usize, Q)],
}

#[derive(Clone, PartialEq, Eq)]
pub enum Region {
    /// Updated exact optimum, including the mixed Δc_B B⁻¹ Δb term.
    Inside {
        objective: Q,
    },
    /// No mutation. This basis lost feasibility, not necessarily the LP.
    PrimalExit {
        column: usize,
        value: Q,
    },
    DualExit {
        column: usize,
        reduced_cost: Q,
    },
}

struct Basis {
    table: Tableau,
    row: Vec<Option<usize>>,
}

impl Basis {
    fn index(table: Tableau) -> Self {
        let mut row = vec![None; table.inverse.len()];
        for (i, &j) in table.basic.iter().enumerate() {
            row[j] = Some(i);
        }
        Self { table, row }
    }

    fn rhs(&self, native: usize, b: &[Q], changes: &[(usize, Q)]) -> Patch {
        let mut next = Patch::new();
        for (r, value) in changes {
            let delta = value.sub(&b[*r]);
            let slack = native + r;
            let mut add = |i, v: &Q| {
                let entry = next.entry(i).or_insert_with(|| self.table.rhs[i].clone());
                *entry = entry.add(v);
            };
            if let Some(i) = self.row[slack] {
                add(i, &delta);
            } else {
                for &i in &self.table.inverse[slack] {
                    add(i, &delta.mul(&self.table.rows[i][&slack]));
                }
            }
        }
        next
    }

    fn costs(&self, c: &[Q], changes: &[(usize, Q)]) -> Patch {
        let mut next = Patch::new();
        let mut add = |j, v: &Q| {
            let entry = next
                .entry(j)
                .or_insert_with(|| match self.table.reduced.get(&j) {
                    Some(v) => v.clone(),
                    None => Q::zero(),
                });
            *entry = entry.add(v);
        };
        for (j, value) in changes {
            let delta = value.sub(&c[*j]);
            if let Some(i) = self.row[*j] {
                for (&k, a) in &self.table.rows[i] {
                    add(k, &delta.mul(a).neg());
                }
            } else {
                add(*j, &delta);
            }
        }
        next
    }

    fn install(&mut self, prices: Patch) {
        // Called only from a dual-feasible dictionary with no negative costs.
        for (j, v) in prices {
            if v.is_negative() {
                self.table.negative.insert(j);
            }
            if v.is_zero() {
                self.table.reduced.remove(&j);
            } else {
                self.table.reduced.insert(j, v);
            }
        }
    }
}

pub struct Book {
    certificate: Certified,
    basis: Basis,
    native: usize,
}

fn replacements(old: &[Q], new: &[Q]) -> Vec<(usize, Q)> {
    old.iter()
        .zip(new)
        .enumerate()
        .filter(|(_, (a, b))| a != b)
        .map(|(j, (_, v))| (j, v.clone()))
        .collect()
}

fn valid(changes: &[(usize, Q)], length: usize) -> bool {
    changes.last().is_none_or(|(j, _)| *j < length) && changes.windows(2).all(|p| p[0].0 < p[1].0)
}

impl Book {
    /// Minimize c'x. The last m columns must be zero-cost identity slacks.
    /// Negative right-hand sides are allowed: restore feasibility at zero
    /// cost before applying prices, so dual simplex has a feasible start.
    pub fn compile(matrix: SparseMatrix, b: Vec<Q>, c: Vec<Q>, revision: u64) -> Result<Self> {
        let native = matrix
            .columns
            .checked_sub(matrix.rows)
            .ok_or_else(|| invalid("missing slacks"))?;
        if matrix.rows != b.len()
            || matrix.columns != c.len()
            || c[native..].iter().any(|q| !q.is_zero())
        {
            return Err(invalid(
                "inconsistent parametric LP dimensions or slack prices",
            ));
        }
        let mut t = if b.iter().any(Q::is_negative) {
            let zero = vec![Q::zero(); c.len()];
            let mut t = Tableau::new(&matrix, &zero[..b.len()], &zero, native)?;
            t.rhs.clone_from(&b);
            t.dual()?;
            let mut basis = Basis::index(t);
            let changes: Vec<_> = c
                .iter()
                .cloned()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .collect();
            basis.install(basis.costs(&zero, &changes));
            basis.table
        } else {
            Tableau::new(&matrix, &b, &c, native)?
        };
        t.primal()?;
        let (x, y) = t.witness(&matrix);
        let certificate = verdict_to_result(Certified::start(matrix, b, c, x, y, revision))?;
        Ok(Self {
            certificate,
            basis: Basis::index(t),
            native,
        })
    }

    /// Borrow the full certificate at this cut without reconstructing vectors.
    pub fn certified(&self) -> &Certified {
        &self.certificate
    }

    pub fn solution(&self) -> SparseSolution {
        SparseSolution {
            primal: self.certificate.primal().to_vec(),
            dual: self.certificate.dual().to_vec(),
            objective: self.certificate.objective().clone(),
            pivots: self.basis.table.pivots,
        }
    }

    fn validate(&self, u: &Update<'_>) -> Result<()> {
        if u.from != self.certificate.revision()
            || u.to <= u.from
            || !valid(u.bounds, self.certificate.bounds().len())
            || !valid(u.costs, self.native)
        {
            return Err(invalid(
                "stale revision, unordered or foreign price/capacity edit",
            ));
        }
        Ok(())
    }

    fn check(&mut self, u: &Update<'_>, primal: &[(usize, Q)], dual: &[(usize, Q)]) -> Result<Q> {
        verdict_to_result(self.certificate.advance(&Delta {
            from: u.from,
            to: u.to,
            bounds: u.bounds,
            costs: u.costs,
            primal,
            dual,
        }))
    }

    /// No full scans or pivots. A batch is simultaneous, never a sequence of
    /// intermediate economic cuts. An exit retains the prior basis unchanged.
    pub fn advance(&mut self, u: &Update<'_>) -> Result<Region> {
        self.validate(u)?;
        let rhs = self
            .basis
            .rhs(self.native, self.certificate.bounds(), u.bounds);
        let t = &self.basis.table;
        let mut primal = Vec::with_capacity(rhs.len());
        for (&i, x) in &rhs {
            let j = t.basic[i];
            if x.is_negative() {
                return Ok(Region::PrimalExit {
                    column: j,
                    value: x.clone(),
                });
            }
            if *x != t.rhs[i] {
                primal.push((j, x.clone()));
            }
        }
        primal.sort_unstable_by_key(|(j, _)| *j);
        let prices = self.basis.costs(self.certificate.costs(), u.costs);
        let mut dual = Vec::new();
        for (&j, v) in &prices {
            if v.is_negative() {
                return Ok(Region::DualExit {
                    column: j,
                    reduced_cost: v.clone(),
                });
            }
        }
        // Zero-cost slack j is the identity column for row j−native.
        // Its reduced cost equals minus that row's dual variable.
        for (&j, v) in prices.range(self.native..) {
            let y = v.neg();
            let i = j - self.native;
            if y != self.certificate.dual()[i] {
                dual.push((i, y));
            }
        }
        let value = self.check(u, &primal, &dual)?;
        for (i, x) in rhs {
            self.basis.table.rhs[i] = x;
        }
        self.basis.install(prices);
        self.basis.table.pivots = 0;
        Ok(Region::Inside { objective: value })
    }

    /// Off the hot path. First restore the RHS under old prices (dual),
    /// then change prices on the NEW basis (primal). Commit only after
    /// independent verification. Failed repairs leave the old cut intact.
    pub fn repair(&mut self, u: &Update<'_>) -> Result<SparseSolution> {
        self.validate(u)?;
        let mut t = self.basis.table.clone();
        t.pivots = 0;
        for (i, x) in self
            .basis
            .rhs(self.native, self.certificate.bounds(), u.bounds)
        {
            t.rhs[i] = x;
        }
        t.dual()?;
        let mut next = Basis::index(t);
        next.install(next.costs(self.certificate.costs(), u.costs));
        next.table.primal()?;
        let (primal, dual) = next.table.witness(self.certificate.matrix());
        let dx = replacements(self.certificate.primal(), &primal);
        let dy = replacements(self.certificate.dual(), &dual);
        let objective = self.check(u, &dx, &dy)?;
        let pivots = next.table.pivots;
        self.basis = Basis::index(next.table);
        Ok(SparseSolution {
            primal,
            dual,
            objective,
            pivots,
        })
    }

    /// Require the caller's complete reconstruction, including untouched rows.
    pub fn certify(
        &self,
        matrix: &SparseMatrix,
        b: &[Q],
        c: &[Q],
        revision: u64,
    ) -> Result<SparseSolution> {
        let cert = &self.certificate;
        if revision != cert.revision()
            || matrix != cert.matrix()
            || b != cert.bounds()
            || c != cert.costs()
        {
            return Err(invalid("current LP differs from compiled cut"));
        }
        let sol = self.basis.table.solution(matrix, b, c)?;
        if sol.objective != *cert.objective()
            || sol.primal != cert.primal()
            || sol.dual != cert.dual()
        {
            return Err(ProposerError::VerificationFailed(
                "incremental witness differs".into(),
            ));
        }
        Ok(sol)
    }
}
