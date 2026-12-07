//! Engine 1a: Exact rational linear programming over Lean-proved `exact::num::Q`.
//!
//! Solves canonical standard-form linear programs:
//!
//!   minimize    c^T x
//!   subject to  A x = b,   x >= 0
//!
//! with:
//! 1. **Structural row reduction (`RA = 0`):** exact Gauss-Jordan elimination detects redundant
//!    equalities (lifting reduced duals by zero-padding) or emits a 0-pivot exact Farkas ray
//!    whenever a structural identity is violated (`Rb != 0`);
//! 2. **Two-phase exact rational simplex with Bland's anti-cycling rule:** finite termination,
//!    zero float tolerances, exact strong duality (`c^T x* = b^T y*`), exact Farkas rays;
//! 3. **Persistent exact basis-region reuse (`BasisCache`):** checks `B^{-1} b' >= 0` across quote
//!    updates in exact `Q` for 0-pivot optimality certification;
//! 4. **Self-verifying certificates (`verify_lp_solution`):** independently checks primal
//!    feasibility, dual feasibility, strong duality, or Farkas infeasibility directly on `(A, b, c)`.

use exact::num::Q;

use crate::qmath::{q_div, q_dot, q_gt, q_is_nonneg, q_le, q_lt, ProposerError};

/// Canonical standard-form LP `min c^T x  s.t.  A x = b, x >= 0`.
#[derive(Clone, PartialEq, Eq)]
pub struct StandardFormLp {
    pub num_rows: usize,
    pub num_cols: usize,
    /// Row-major `num_rows x num_cols` constraint matrix `A`.
    pub a: Vec<Vec<Q>>,
    /// Right-hand side `b` of length `num_rows`.
    pub b: Vec<Q>,
    /// Objective vector `c` of length `num_cols`.
    pub c: Vec<Q>,
}

impl StandardFormLp {
    pub fn build(a: Vec<Vec<Q>>, b: Vec<Q>, c: Vec<Q>) -> Result<Self, ProposerError> {
        let num_rows = a.len();
        let num_cols = c.len();
        if b.len() != num_rows {
            return Err(ProposerError::DimensionMismatch {
                expected: num_rows,
                actual: b.len(),
            });
        }
        for row in &a {
            if row.len() != num_cols {
                return Err(ProposerError::DimensionMismatch {
                    expected: num_cols,
                    actual: row.len(),
                });
            }
        }
        Ok(StandardFormLp {
            num_rows,
            num_cols,
            a,
            b,
            c,
        })
    }
}

/// Retained certified basis `(kept_rows, basis_cols, B^{-1}, dual_y, dependency_rows)` enabling
/// 0-pivot re-certification on new right-hand-side vectors `b'`.
#[derive(Clone, PartialEq, Eq)]
pub struct CertifiedBasis {
    pub kept_rows: Vec<usize>,
    pub basis_cols: Vec<usize>,
    /// Exact inverse of the `m_kept x m_kept` basis submatrix `B = A[kept_rows, basis_cols]`.
    pub b_inv: Vec<Vec<Q>>,
    /// Optimal full-space dual `y*` (`A^T y* <= c`).
    pub dual: Vec<Q>,
    /// Linearly dependent row combinations `r` satisfying `r^T A = 0` (must satisfy `r^T b' = 0`
    /// for a new RHS `b'` to remain in the reduced subspace).
    pub null_row_identities: Vec<Vec<Q>>,
}

/// Complete, self-witnessing outcome of solving a `StandardFormLp`.
#[derive(Clone, PartialEq, Eq)]
pub enum LpSolution {
    Optimal {
        primal: Vec<Q>,
        dual: Vec<Q>,
        objective: Q,
        basis: CertifiedBasis,
        pivots: usize,
    },
    Infeasible {
        /// Exact Farkas ray `y` satisfying `A^T y >= 0` and `b^T y < 0`.
        farkas_ray: Vec<Q>,
        /// True if caught directly by structural row reduction (`RA = 0, Rb != 0`) in 0 pivots.
        from_structural_reduction: bool,
    },
    Unbounded {
        /// Feasible point `x >= 0` with `A x = b`.
        point: Vec<Q>,
        /// Recession ray `d >= 0` with `A d = 0` and `c^T d < 0`.
        ray: Vec<Q>,
    },
}

/// Outcome of structural row reduction `RA = 0`.
enum RowReduction {
    Reduced {
        kept_rows: Vec<usize>,
        null_row_identities: Vec<Vec<Q>>,
    },
    Inconsistent {
        farkas_ray: Vec<Q>,
    },
}

/// Exact Gauss-Jordan row reduction on `[A | I_m | b]` in `exact::num::Q`.
fn reduce_rows(lp: &StandardFormLp) -> Result<RowReduction, ProposerError> {
    let m = lp.num_rows;
    let n = lp.num_cols;
    let mut mat: Vec<Vec<Q>> = Vec::with_capacity(m);
    let mut track: Vec<Vec<Q>> = Vec::with_capacity(m);
    let mut rhs: Vec<Q> = lp.b.clone();
    let mut i: usize = 0;
    while i < m {
        mat.push(lp.a[i].clone());
        let mut t = vec![Q::zero(); m];
        t[i] = Q::one();
        track.push(t);
        i += 1;
    }

    let mut pivot_row: usize = 0;
    let mut kept_rows: Vec<usize> = Vec::new();
    let mut col: usize = 0;
    while col < n && pivot_row < m {
        let mut found: Option<usize> = None;
        let mut r = pivot_row;
        while r < m {
            if !mat[r][col].is_zero() {
                found = Some(r);
                break;
            }
            r += 1;
        }
        let p = match found {
            Some(row_idx) => row_idx,
            None => {
                col += 1;
                continue;
            }
        };
        if p != pivot_row {
            mat.swap(p, pivot_row);
            track.swap(p, pivot_row);
            rhs.swap(p, pivot_row);
        }
        let piv = mat[pivot_row][col].clone();
        let mut j = col;
        while j < n {
            mat[pivot_row][j] = q_div(&mat[pivot_row][j], &piv)?;
            j += 1;
        }
        let mut k: usize = 0;
        while k < m {
            track[pivot_row][k] = q_div(&track[pivot_row][k], &piv)?;
            k += 1;
        }
        rhs[pivot_row] = q_div(&rhs[pivot_row], &piv)?;

        let mut r2: usize = 0;
        while r2 < m {
            if r2 != pivot_row && !mat[r2][col].is_zero() {
                let factor = mat[r2][col].clone();
                let mut j2 = col;
                while j2 < n {
                    let delta = factor.mul(&mat[pivot_row][j2]);
                    mat[r2][j2] = mat[r2][j2].sub(&delta);
                    j2 += 1;
                }
                let mut k2: usize = 0;
                while k2 < m {
                    let delta = factor.mul(&track[pivot_row][k2]);
                    track[r2][k2] = track[r2][k2].sub(&delta);
                    k2 += 1;
                }
                let delta_b = factor.mul(&rhs[pivot_row]);
                rhs[r2] = rhs[r2].sub(&delta_b);
            }
            r2 += 1;
        }
        pivot_row += 1;
        col += 1;
    }

    // Check zero rows: if any zero row has rhs != 0, orient `track[r]` into a 0-pivot Farkas ray.
    let mut null_identities: Vec<Vec<Q>> = Vec::new();
    let mut r = pivot_row;
    while r < m {
        if !rhs[r].is_zero() {
            let mut ray = track[r].clone();
            if rhs[r].is_positive() {
                for entry in &mut ray {
                    *entry = entry.neg();
                }
            }
            return Ok(RowReduction::Inconsistent { farkas_ray: ray });
        }
        null_identities.push(track[r].clone());
        r += 1;
    }

    // Identify an independent subset of original rows of size `pivot_row` via exact row rank.
    // Re-scan original rows in order using incremental elimination to pick canonical kept indices.
    let mut basis_rows: Vec<Vec<Q>> = Vec::new();
    let mut basis_pivots: Vec<usize> = Vec::new();
    let mut orig: usize = 0;
    while orig < m && kept_rows.len() < pivot_row {
        let mut v = lp.a[orig].clone();
        let mut bi: usize = 0;
        while bi < basis_rows.len() {
            let pcol = basis_pivots[bi];
            if !v[pcol].is_zero() {
                let factor = v[pcol].clone();
                let mut j: usize = 0;
                while j < n {
                    let d = factor.mul(&basis_rows[bi][j]);
                    v[j] = v[j].sub(&d);
                    j += 1;
                }
            }
            bi += 1;
        }
        let mut first_nz: Option<usize> = None;
        let mut j: usize = 0;
        while j < n {
            if !v[j].is_zero() {
                first_nz = Some(j);
                break;
            }
            j += 1;
        }
        if let Some(pcol) = first_nz {
            let piv = v[pcol].clone();
            let mut j2 = pcol;
            while j2 < n {
                v[j2] = q_div(&v[j2], &piv)?;
                j2 += 1;
            }
            basis_rows.push(v);
            basis_pivots.push(pcol);
            kept_rows.push(orig);
        }
        orig += 1;
    }

    Ok(RowReduction::Reduced {
        kept_rows,
        null_row_identities: null_identities,
    })
}

/// Exact inverse of a square `k x k` matrix over `exact::num::Q` via Gauss-Jordan elimination.
pub fn invert_matrix(mat: &[Vec<Q>]) -> Result<Vec<Vec<Q>>, ProposerError> {
    let k = mat.len();
    let mut left: Vec<Vec<Q>> = Vec::with_capacity(k);
    let mut right: Vec<Vec<Q>> = Vec::with_capacity(k);
    let mut i: usize = 0;
    while i < k {
        if mat[i].len() != k {
            return Err(ProposerError::DimensionMismatch {
                expected: k,
                actual: mat[i].len(),
            });
        }
        left.push(mat[i].clone());
        let mut id = vec![Q::zero(); k];
        id[i] = Q::one();
        right.push(id);
        i += 1;
    }

    let mut col: usize = 0;
    while col < k {
        let mut piv_row: Option<usize> = None;
        let mut r = col;
        while r < k {
            if !left[r][col].is_zero() {
                piv_row = Some(r);
                break;
            }
            r += 1;
        }
        let pr = match piv_row {
            Some(row_idx) => row_idx,
            None => {
                return Err(ProposerError::InvalidInput(
                    "singular basis matrix".to_owned(),
                ));
            }
        };
        if pr != col {
            left.swap(pr, col);
            right.swap(pr, col);
        }
        let piv = left[col][col].clone();
        let mut j: usize = 0;
        while j < k {
            left[col][j] = q_div(&left[col][j], &piv)?;
            right[col][j] = q_div(&right[col][j], &piv)?;
            j += 1;
        }
        let mut r2: usize = 0;
        while r2 < k {
            if r2 != col && !left[r2][col].is_zero() {
                let f = left[r2][col].clone();
                let mut j2: usize = 0;
                while j2 < k {
                    let dl = f.mul(&left[col][j2]);
                    left[r2][j2] = left[r2][j2].sub(&dl);
                    let dr = f.mul(&right[col][j2]);
                    right[r2][j2] = right[r2][j2].sub(&dr);
                    j2 += 1;
                }
            }
            r2 += 1;
        }
        col += 1;
    }
    Ok(right)
}

/// Perform one exact Gauss-Jordan simplex pivot at `(leave_row, enter_col)` on tableau rows +
/// objective row `obj` and objective RHS `obj_rhs` (where `obj[j] = c_j - c_B^T B^{-1} A_j`).
fn tableau_pivot(
    rows: &mut [Vec<Q>],
    rhs: &mut [Q],
    obj: &mut [Q],
    obj_rhs: &mut Q,
    leave_row: usize,
    enter_col: usize,
) -> Result<(), ProposerError> {
    let m = rows.len();
    let total_cols = obj.len();
    let piv = rows[leave_row][enter_col].clone();
    let mut j: usize = 0;
    while j < total_cols {
        rows[leave_row][j] = q_div(&rows[leave_row][j], &piv)?;
        j += 1;
    }
    rhs[leave_row] = q_div(&rhs[leave_row], &piv)?;

    let mut r: usize = 0;
    while r < m {
        if r != leave_row && !rows[r][enter_col].is_zero() {
            let factor = rows[r][enter_col].clone();
            let mut j2: usize = 0;
            while j2 < total_cols {
                let d = factor.mul(&rows[leave_row][j2]);
                rows[r][j2] = rows[r][j2].sub(&d);
                j2 += 1;
            }
            let db = factor.mul(&rhs[leave_row]);
            rhs[r] = rhs[r].sub(&db);
        }
        r += 1;
    }

    if !obj[enter_col].is_zero() {
        let factor = obj[enter_col].clone();
        let mut j3: usize = 0;
        while j3 < total_cols {
            let d = factor.mul(&rows[leave_row][j3]);
            obj[j3] = obj[j3].sub(&d);
            j3 += 1;
        }
        let db = factor.mul(&rhs[leave_row]);
        *obj_rhs = obj_rhs.sub(&db);
    }
    Ok(())
}

/// Run Bland's rule simplex pivots on `(rows, rhs, basis, obj, obj_rhs)` over active columns `0..active_cols`.
/// Returns `Ok(None)` when optimal, or `Ok(Some(enter_col))` when unbounded along `enter_col`.
fn run_bland_phase(
    rows: &mut [Vec<Q>],
    rhs: &mut [Q],
    basis: &mut [usize],
    obj: &mut [Q],
    obj_rhs: &mut Q,
    active_cols: usize,
    pivots: &mut usize,
) -> Result<Option<usize>, ProposerError> {
    let m = rows.len();
    loop {
        // Bland entering rule: smallest column index with strictly negative reduced cost.
        let mut enter_opt: Option<usize> = None;
        let mut j: usize = 0;
        while j < active_cols {
            if obj[j].is_negative() {
                enter_opt = Some(j);
                break;
            }
            j += 1;
        }
        let enter_col = match enter_opt {
            Some(c) => c,
            None => return Ok(None),
        };

        // Bland leaving rule: minimize `rhs[r] / rows[r][enter_col]` over `rows[r][enter_col] > 0`,
        // breaking ties by smallest `basis[r]`.
        let mut best_row: Option<(usize, Q, usize)> = None;
        let mut r: usize = 0;
        while r < m {
            if rows[r][enter_col].is_positive() {
                let ratio = q_div(&rhs[r], &rows[r][enter_col])?;
                let take = match &best_row {
                    None => true,
                    Some((_, best_ratio, best_bvar)) => {
                        if q_lt(&ratio, best_ratio) {
                            true
                        } else if ratio == *best_ratio {
                            basis[r] < *best_bvar
                        } else {
                            false
                        }
                    }
                };
                if take {
                    best_row = Some((r, ratio, basis[r]));
                }
            }
            r += 1;
        }
        let leave_row = match best_row {
            Some((lr, _, _)) => lr,
            None => return Ok(Some(enter_col)),
        };
        tableau_pivot(rows, rhs, obj, obj_rhs, leave_row, enter_col)?;
        basis[leave_row] = enter_col;
        *pivots += 1;
    }
}

/// Solve `min c^T x  s.t.  A x = b, x >= 0` exactly over `exact::num::Q`.
pub fn solve_standard_form(lp: &StandardFormLp) -> Result<LpSolution, ProposerError> {
    let m_orig = lp.num_rows;
    let n = lp.num_cols;

    if m_orig == 0 {
        // No equality constraints: bounded iff every c_j >= 0.
        let mut j: usize = 0;
        while j < n {
            if lp.c[j].is_negative() {
                let mut ray = vec![Q::zero(); n];
                ray[j] = Q::one();
                return Ok(LpSolution::Unbounded {
                    point: vec![Q::zero(); n],
                    ray,
                });
            }
            j += 1;
        }
        return Ok(LpSolution::Optimal {
            primal: vec![Q::zero(); n],
            dual: Vec::new(),
            objective: Q::zero(),
            basis: CertifiedBasis {
                kept_rows: Vec::new(),
                basis_cols: Vec::new(),
                b_inv: Vec::new(),
                dual: Vec::new(),
                null_row_identities: Vec::new(),
            },
            pivots: 0,
        });
    }

    // 1. Structural row reduction `RA = 0`.
    let (kept_rows, null_row_identities) = match reduce_rows(lp)? {
        RowReduction::Inconsistent { farkas_ray } => {
            return Ok(LpSolution::Infeasible {
                farkas_ray,
                from_structural_reduction: true,
            });
        }
        RowReduction::Reduced {
            kept_rows,
            null_row_identities,
        } => (kept_rows, null_row_identities),
    };

    let m = kept_rows.len();
    if m == 0 {
        // All rows were zero rows with b = 0.
        let mut j: usize = 0;
        while j < n {
            if lp.c[j].is_negative() {
                let mut ray = vec![Q::zero(); n];
                ray[j] = Q::one();
                return Ok(LpSolution::Unbounded {
                    point: vec![Q::zero(); n],
                    ray,
                });
            }
            j += 1;
        }
        return Ok(LpSolution::Optimal {
            primal: vec![Q::zero(); n],
            dual: vec![Q::zero(); m_orig],
            objective: Q::zero(),
            basis: CertifiedBasis {
                kept_rows,
                basis_cols: Vec::new(),
                b_inv: Vec::new(),
                dual: vec![Q::zero(); m_orig],
                null_row_identities,
            },
            pivots: 0,
        });
    }

    // 2. Build Phase-I tableau with row signs ensuring b_i >= 0 and artificial columns `n..n+m`.
    let total_cols = n + m;
    let mut row_flipped: Vec<bool> = vec![false; m];
    let mut rows: Vec<Vec<Q>> = Vec::with_capacity(m);
    let mut rhs: Vec<Q> = Vec::with_capacity(m);
    let mut basis: Vec<usize> = Vec::with_capacity(m);

    let mut i: usize = 0;
    while i < m {
        let orig_r = kept_rows[i];
        let flip = lp.b[orig_r].is_negative();
        row_flipped[i] = flip;
        let mut row = vec![Q::zero(); total_cols];
        let mut j: usize = 0;
        while j < n {
            row[j] = if flip {
                lp.a[orig_r][j].neg()
            } else {
                lp.a[orig_r][j].clone()
            };
            j += 1;
        }
        row[n + i] = Q::one();
        rows.push(row);
        rhs.push(if flip {
            lp.b[orig_r].neg()
        } else {
            lp.b[orig_r].clone()
        });
        basis.push(n + i);
        i += 1;
    }

    // Phase-I objective: minimize sum of artificials `sum_{i=0..m} x_{n+i}`.
    // Initial reduced costs: `obj[j] = c_I[j] - sum_{i=0..m} rows[i][j]`, `obj_rhs = -sum rhs[i]`.
    let mut obj: Vec<Q> = vec![Q::zero(); total_cols];
    let mut obj_rhs = Q::zero();
    let mut i2: usize = 0;
    while i2 < m {
        let mut j: usize = 0;
        while j < n {
            obj[j] = obj[j].sub(&rows[i2][j]);
            j += 1;
        }
        obj_rhs = obj_rhs.sub(&rhs[i2]);
        i2 += 1;
    }

    let mut pivots: usize = 0;
    if run_bland_phase(
        &mut rows,
        &mut rhs,
        &mut basis,
        &mut obj,
        &mut obj_rhs,
        total_cols,
        &mut pivots,
    )?
    .is_some()
    {
        return Err(ProposerError::VerificationFailed(
            "Phase I objective is bounded below by 0 and cannot be unbounded".to_owned(),
        ));
    }

    // Optimal Phase-I value is `-obj_rhs` (since `obj_rhs = c_I^T x_0 - z`).
    let phase1_val = obj_rhs.neg();
    if phase1_val.is_positive() {
        // Extract exact Farkas ray from artificial columns `n..n+m` of Phase-I reduced cost row:
        // `obj[n + i] = 1 - y_red[i]`, so `y_red[i] = 1 - obj[n + i]` satisfies
        // `A_signed^T y_red <= 0` and `b_signed^T y_red = phase1_val > 0`.
        // Negating gives `y_farkas` with `A^T y_farkas >= 0` and `b^T y_farkas = -phase1_val < 0`.
        let mut farkas_ray = vec![Q::zero(); m_orig];
        let mut r: usize = 0;
        while r < m {
            let y_red = Q::one().sub(&obj[n + r]);
            // Undo sign flip and negate so `A^T y >= 0, b^T y < 0`.
            let y_orig = if row_flipped[r] { y_red } else { y_red.neg() };
            farkas_ray[kept_rows[r]] = y_orig;
            r += 1;
        }
        return Ok(LpSolution::Infeasible {
            farkas_ray,
            from_structural_reduction: false,
        });
    }

    // Drive out any remaining degenerate (zero-valued) artificial variables from the basis.
    let mut r_drive: usize = 0;
    while r_drive < m {
        if basis[r_drive] >= n {
            let mut enter_real: Option<usize> = None;
            let mut j: usize = 0;
            while j < n {
                if !rows[r_drive][j].is_zero() {
                    enter_real = Some(j);
                    break;
                }
                j += 1;
            }
            if let Some(ec) = enter_real {
                tableau_pivot(&mut rows, &mut rhs, &mut obj, &mut obj_rhs, r_drive, ec)?;
                basis[r_drive] = ec;
                pivots += 1;
            }
        }
        r_drive += 1;
    }

    // Keep only rows whose basis variable is a real variable (`< n`).
    let mut active_rows: Vec<Vec<Q>> = Vec::with_capacity(m);
    let mut active_rhs: Vec<Q> = Vec::with_capacity(m);
    let mut active_basis: Vec<usize> = Vec::with_capacity(m);
    let mut active_kept_orig: Vec<usize> = Vec::with_capacity(m);
    let mut r_keep: usize = 0;
    while r_keep < m {
        if basis[r_keep] < n {
            active_rows.push(rows[r_keep][0..n].to_vec());
            active_rhs.push(rhs[r_keep].clone());
            active_basis.push(basis[r_keep]);
            active_kept_orig.push(kept_rows[r_keep]);
        }
        r_keep += 1;
    }
    let m2 = active_rows.len();

    // 3. Phase II: initialize reduced costs from `lp.c` using the current feasible real basis.
    let mut obj2 = lp.c.clone();
    let mut obj2_rhs = Q::zero();
    let mut r2: usize = 0;
    while r2 < m2 {
        let cb = lp.c[active_basis[r2]].clone();
        if !cb.is_zero() {
            let mut j: usize = 0;
            while j < n {
                let d = cb.mul(&active_rows[r2][j]);
                obj2[j] = obj2[j].sub(&d);
                j += 1;
            }
            let db = cb.mul(&active_rhs[r2]);
            obj2_rhs = obj2_rhs.sub(&db);
        }
        r2 += 1;
    }

    if let Some(unbounded_col) = run_bland_phase(
        &mut active_rows,
        &mut active_rhs,
        &mut active_basis,
        &mut obj2,
        &mut obj2_rhs,
        n,
        &mut pivots,
    )? {
        let mut point = vec![Q::zero(); n];
        let mut ray = vec![Q::zero(); n];
        ray[unbounded_col] = Q::one();
        let mut r3: usize = 0;
        while r3 < m2 {
            point[active_basis[r3]] = active_rhs[r3].clone();
            ray[active_basis[r3]] = active_rows[r3][unbounded_col].neg();
            r3 += 1;
        }
        return Ok(LpSolution::Unbounded { point, ray });
    }

    // 4. Extract optimal primal, exact basis inverse `B^{-1}`, and exact full-space dual `y*`.
    let mut primal = vec![Q::zero(); n];
    let mut r4: usize = 0;
    while r4 < m2 {
        primal[active_basis[r4]] = active_rhs[r4].clone();
        r4 += 1;
    }

    // Build `B = A[active_kept_orig, active_basis]` directly from original `lp.a` and invert exactly.
    let mut b_mat: Vec<Vec<Q>> = Vec::with_capacity(m2);
    let mut bi: usize = 0;
    while bi < m2 {
        let mut row = Vec::with_capacity(m2);
        let mut bj: usize = 0;
        while bj < m2 {
            row.push(lp.a[active_kept_orig[bi]][active_basis[bj]].clone());
            bj += 1;
        }
        b_mat.push(row);
        bi += 1;
    }
    let b_inv = invert_matrix(&b_mat)?;

    // `y_kept = B^{-T} c_B`, lifted to full `m_orig` by zero-padding dropped redundant rows.
    let mut dual = vec![Q::zero(); m_orig];
    let mut ki: usize = 0;
    while ki < m2 {
        let mut sum = Q::zero();
        let mut kj: usize = 0;
        while kj < m2 {
            let cb = &lp.c[active_basis[kj]];
            sum = sum.add(&cb.mul(&b_inv[kj][ki]));
            kj += 1;
        }
        dual[active_kept_orig[ki]] = sum;
        ki += 1;
    }

    let objective = q_dot(&lp.c, &primal)?;
    let cert_basis = CertifiedBasis {
        kept_rows: active_kept_orig,
        basis_cols: active_basis,
        b_inv,
        dual: dual.clone(),
        null_row_identities,
    };

    Ok(LpSolution::Optimal {
        primal,
        dual,
        objective,
        basis: cert_basis,
        pivots,
    })
}

/// **Persistent basis-region 0-pivot certification:** Given a previously certified `basis` for
/// `(A, c)` and a new right-hand-side vector `b'`, verifies `R b' = 0` on every redundant row
/// identity and checks `x_B' = B^{-1} b'_kept >= 0`. If feasible, returns an exact `Optimal`
/// solution with **0 simplex pivots**; otherwise returns `None` (caller falls back to a full solve).
pub fn try_reuse_basis(
    lp: &StandardFormLp,
    basis: &CertifiedBasis,
) -> Result<Option<LpSolution>, ProposerError> {
    if lp.b.len() != basis.dual.len() {
        return Ok(None);
    }
    for ident in &basis.null_row_identities {
        let check = q_dot(ident, &lp.b)?;
        if !check.is_zero() {
            return Ok(None);
        }
    }
    let m2 = basis.kept_rows.len();
    let mut primal = vec![Q::zero(); lp.num_cols];
    let mut i: usize = 0;
    while i < m2 {
        let mut val = Q::zero();
        let mut j: usize = 0;
        while j < m2 {
            val = val.add(&basis.b_inv[i][j].mul(&lp.b[basis.kept_rows[j]]));
            j += 1;
        }
        if val.is_negative() {
            return Ok(None);
        }
        primal[basis.basis_cols[i]] = val;
        i += 1;
    }

    // Verify dual feasibility `A^T y <= c` in case `c` also changed (0-pivot check).
    let mut col: usize = 0;
    while col < lp.num_cols {
        let mut aty = Q::zero();
        let mut row: usize = 0;
        while row < lp.num_rows {
            aty = aty.add(&lp.a[row][col].mul(&basis.dual[row]));
            row += 1;
        }
        if q_gt(&aty, &lp.c[col]) {
            return Ok(None);
        }
        col += 1;
    }

    // Verify full equality `A x = b` across all rows (covers any dropped rows).
    let mut r: usize = 0;
    while r < lp.num_rows {
        let ax = q_dot(&lp.a[r], &primal)?;
        if ax != lp.b[r] {
            return Ok(None);
        }
        r += 1;
    }

    let objective = q_dot(&lp.c, &primal)?;
    let dual_obj = q_dot(&lp.b, &basis.dual)?;
    if objective != dual_obj {
        return Ok(None);
    }
    Ok(Some(LpSolution::Optimal {
        primal,
        dual: basis.dual.clone(),
        objective,
        basis: basis.clone(),
        pivots: 0,
    }))
}

/// Independent deterministic witness verifier for any `LpSolution` over `(A, b, c)` in exact `Q`.
pub fn verify_lp_solution(lp: &StandardFormLp, sol: &LpSolution) -> Result<(), ProposerError> {
    match sol {
        LpSolution::Optimal {
            primal,
            dual,
            objective,
            basis: _,
            pivots: _,
        } => {
            if primal.len() != lp.num_cols || dual.len() != lp.num_rows {
                return Err(ProposerError::VerificationFailed(
                    "primal/dual length mismatch".to_owned(),
                ));
            }
            for x in primal {
                if !q_is_nonneg(x) {
                    return Err(ProposerError::VerificationFailed(
                        "primal variable is negative".to_owned(),
                    ));
                }
            }
            let mut r: usize = 0;
            while r < lp.num_rows {
                if q_dot(&lp.a[r], primal)? != lp.b[r] {
                    return Err(ProposerError::VerificationFailed(format!(
                        "primal equality violated at row {r}"
                    )));
                }
                r += 1;
            }
            let mut j: usize = 0;
            while j < lp.num_cols {
                let mut aty = Q::zero();
                let mut r2: usize = 0;
                while r2 < lp.num_rows {
                    aty = aty.add(&lp.a[r2][j].mul(&dual[r2]));
                    r2 += 1;
                }
                if !q_le(&aty, &lp.c[j]) {
                    return Err(ProposerError::VerificationFailed(format!(
                        "dual feasibility violated at col {j}"
                    )));
                }
                j += 1;
            }
            let p_obj = q_dot(&lp.c, primal)?;
            let d_obj = q_dot(&lp.b, dual)?;
            if p_obj != *objective || d_obj != *objective {
                return Err(ProposerError::VerificationFailed(
                    "strong duality gap is non-zero".to_owned(),
                ));
            }
            Ok(())
        }
        LpSolution::Infeasible {
            farkas_ray,
            from_structural_reduction: _,
        } => {
            if farkas_ray.len() != lp.num_rows {
                return Err(ProposerError::VerificationFailed(
                    "Farkas ray length mismatch".to_owned(),
                ));
            }
            let mut j: usize = 0;
            while j < lp.num_cols {
                let mut aty = Q::zero();
                let mut r: usize = 0;
                while r < lp.num_rows {
                    aty = aty.add(&lp.a[r][j].mul(&farkas_ray[r]));
                    r += 1;
                }
                if !q_is_nonneg(&aty) {
                    return Err(ProposerError::VerificationFailed(format!(
                        "Farkas ray fails A^T y >= 0 at col {j}"
                    )));
                }
                j += 1;
            }
            let bty = q_dot(&lp.b, farkas_ray)?;
            if !bty.is_negative() {
                return Err(ProposerError::VerificationFailed(
                    "Farkas ray fails b^T y < 0".to_owned(),
                ));
            }
            Ok(())
        }
        LpSolution::Unbounded { point, ray } => {
            if point.len() != lp.num_cols || ray.len() != lp.num_cols {
                return Err(ProposerError::VerificationFailed(
                    "unbounded witness length mismatch".to_owned(),
                ));
            }
            for x in point {
                if !q_is_nonneg(x) {
                    return Err(ProposerError::VerificationFailed(
                        "unbounded base point negative".to_owned(),
                    ));
                }
            }
            for d in ray {
                if !q_is_nonneg(d) {
                    return Err(ProposerError::VerificationFailed(
                        "unbounded ray negative".to_owned(),
                    ));
                }
            }
            let mut r: usize = 0;
            while r < lp.num_rows {
                if q_dot(&lp.a[r], point)? != lp.b[r] {
                    return Err(ProposerError::VerificationFailed(
                        "unbounded base point fails Ax = b".to_owned(),
                    ));
                }
                if !q_dot(&lp.a[r], ray)?.is_zero() {
                    return Err(ProposerError::VerificationFailed(
                        "unbounded ray fails Ad = 0".to_owned(),
                    ));
                }
                r += 1;
            }
            if !q_dot(&lp.c, ray)?.is_negative() {
                return Err(ProposerError::VerificationFailed(
                    "unbounded ray fails c^T d < 0".to_owned(),
                ));
            }
            Ok(())
        }
    }
}
