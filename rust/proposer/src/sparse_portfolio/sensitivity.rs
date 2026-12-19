//! Parametric simplex on a fixed sparse matrix with identity slacks. The
//! active region is x_B + B⁻¹ Δb ≥ 0 and r_N + Δc_N − Δc_B B⁻¹ A_N ≥ 0.
//! No second inverse: B⁻¹ is already indexed by the original slack columns.
//! `advance` visits only the affected dictionary entries and never pivots.
//! `compile` and `repair` solve strictly via GSW rational iterative refinement
//! and Dixon p-adic exact basis recovery (zero bigint Tableau pivoting).
//! The exact kernel binds and certifies each replacement against its own
//! fixed incidence indexes. A certified LP is not authorization to trade.
use super::{invalid, numerical, validate_slack_structure, ProposerError, SparseMatrix, SparseSolution};
use crate::qmath::verdict_to_result;
use exact::num::Q;
use exact::sparse::incremental::{Certified, Delta};
use std::collections::{BTreeMap, BTreeSet};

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

struct OptimalBasis {
    rows: Vec<BTreeMap<usize, Q>>,
    inverse: Vec<BTreeSet<usize>>,
    rhs: Vec<Q>,
    basic: Vec<usize>,
    reduced: BTreeMap<usize, Q>,
    row: Vec<Option<usize>>,
    pivots: usize,
}

impl OptimalBasis {
    fn build(
        matrix: &SparseMatrix,
        c: &[Q],
        native: usize,
        sol: &SparseSolution,
        basic: Vec<usize>,
    ) -> Result<Self> {
        let (rows, inverse) = numerical::build_parametric_rows(matrix, native, &basic)?;
        let mut row = vec![None; matrix.columns];
        let mut rhs = Vec::with_capacity(basic.len());
        for (i, &col) in basic.iter().enumerate() {
            row[col] = Some(i);
            rhs.push(sol.primal[col].clone());
        }
        let mut rc = c.to_vec();
        for e in &matrix.coefficients {
            if !sol.dual[e.row].is_zero() {
                rc[e.column] = rc[e.column].sub(&e.value.mul(&sol.dual[e.row]));
            }
        }
        let mut reduced = BTreeMap::new();
        for (j, val) in rc.into_iter().enumerate() {
            if row[j].is_none() && !val.is_zero() {
                reduced.insert(j, val);
            }
        }
        Ok(Self {
            rows,
            inverse,
            rhs,
            basic,
            reduced,
            row,
            pivots: sol.pivots,
        })
    }

    fn rhs(&self, native: usize, b: &[Q], changes: &[(usize, Q)]) -> Patch {
        let mut next = Patch::new();
        for (r, value) in changes {
            let delta = value.sub(&b[*r]);
            let slack = native + r;
            let mut add = |i, v: &Q| {
                let entry = next.entry(i).or_insert_with(|| self.rhs[i].clone());
                *entry = entry.add(v);
            };
            if let Some(i) = self.row[slack] {
                add(i, &delta);
            } else {
                for &i in &self.inverse[slack] {
                    add(i, &delta.mul(&self.rows[i][&slack]));
                }
            }
        }
        next
    }

    fn costs(&self, c: &[Q], changes: &[(usize, Q)]) -> Patch {
        let mut next = Patch::new();
        let mut add = |j, v: &Q| {
            let entry = next.entry(j).or_insert_with(|| {
                let mut cur = Q::zero();
                if let Some(existing) = self.reduced.get(&j) {
                    cur.clone_from(existing);
                }
                cur
            });
            *entry = entry.add(v);
        };
        for (j, value) in changes {
            let delta = value.sub(&c[*j]);
            if let Some(i) = self.row[*j] {
                for (&k, a) in &self.rows[i] {
                    add(k, &delta.mul(a).neg());
                }
            } else {
                add(*j, &delta);
            }
        }
        next
    }

    fn install(&mut self, prices: Patch) {
        for (j, v) in prices {
            if v.is_zero() {
                self.reduced.remove(&j);
            } else {
                self.reduced.insert(j, v);
            }
        }
    }
}

pub struct Book {
    certificate: Certified,
    basis: OptimalBasis,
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
    /// Negative right-hand sides are allowed and resolved via two-phase f64 + GSW + Dixon.
    pub fn compile(matrix: SparseMatrix, b: Vec<Q>, c: Vec<Q>, revision: u64) -> Result<Self> {
        let native = matrix
            .columns
            .checked_sub(matrix.rows)
            .ok_or_else(|| invalid("missing slacks"))?;
        validate_slack_structure(&matrix, &b, &c, native, false)?;
        let (sol, basic) = numerical::exact_solve_with_basis(&matrix, &b, &c, native)?;
        let basis = OptimalBasis::build(&matrix, &c, native, &sol, basic)?;
        let certificate =
            verdict_to_result(Certified::start(matrix, b, c, sol.primal, sol.dual, revision))?;
        Ok(Self {
            certificate,
            basis,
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
            pivots: self.basis.pivots,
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
        let mut primal = Vec::with_capacity(rhs.len());
        for (&i, x) in &rhs {
            let j = self.basis.basic[i];
            if x.is_negative() {
                return Ok(Region::PrimalExit {
                    column: j,
                    value: x.clone(),
                });
            }
            if *x != self.basis.rhs[i] {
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
            self.basis.rhs[i] = x;
        }
        self.basis.install(prices);
        self.basis.pivots = 0;
        Ok(Region::Inside { objective: value })
    }

    /// Off the hot path. Re-solve the updated cut via GSW rational iterative refinement
    /// and Dixon p-adic lifting (zero bigint Tableau pivoting) and commit only after
    /// independent kernel verification. Failed repairs leave the old cut intact.
    pub fn repair(&mut self, u: &Update<'_>) -> Result<SparseSolution> {
        self.validate(u)?;
        let matrix = self.certificate.matrix().clone();
        let mut b = self.certificate.bounds().to_vec();
        let mut c = self.certificate.costs().to_vec();
        for (r, value) in u.bounds {
            b[*r].clone_from(value);
        }
        for (j, value) in u.costs {
            c[*j].clone_from(value);
        }
        let (sol, basic) = numerical::exact_solve_with_basis(&matrix, &b, &c, self.native)?;
        let next_basis = OptimalBasis::build(&matrix, &c, self.native, &sol, basic)?;
        let dx = replacements(self.certificate.primal(), &sol.primal);
        let dy = replacements(self.certificate.dual(), &sol.dual);
        let objective = self.check(u, &dx, &dy)?;
        self.basis = next_basis;
        Ok(SparseSolution {
            primal: sol.primal,
            dual: sol.dual,
            objective,
            pivots: sol.pivots,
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
        let checked = verdict_to_result(exact::sparse::check_sparse_lp(
            matrix,
            b,
            c,
            cert.primal(),
            cert.dual(),
        ))?;
        if !checked.gap.is_zero() || checked.primal_objective != *cert.objective() {
            return Err(ProposerError::VerificationFailed(
                "incremental witness differs".into(),
            ));
        }
        Ok(self.solution())
    }
}
