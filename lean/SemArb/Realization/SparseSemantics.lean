import SemArb.Realization.SparseModel
import SemArb.Realization.SparseLinear

/-! Composition of the actual sparse LP admission proof with the finite World LP theorem. -/

set_option autoImplicit false

namespace SemArb.Realization.Sparse

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCertificate

theorem sparse_primal_dense (matrix : sparse.SparseMatrix) (b primal : Slice num.Q)
    (hshape : b.val.length = matrix.rows.val) (hstructure : SparseStructure matrix)
    (hprimal : SparseRowEquations matrix b primal) :
    RowEquations (matrixSlice (denseMatrix matrix)) b primal := by
  intro i hi
  rw [denseMatrix_row_dot matrix primal i (by omega) hstructure]
  exact hprimal i hi

theorem sparse_dual_dense (matrix : sparse.SparseMatrix) (c dual : Slice num.Q)
    (hshape : c.val.length = matrix.columns.val) (hstructure : SparseStructure matrix)
    (hdual : SparseDualFeasible matrix c dual) :
    DualFeasible (matrixSlice (denseMatrix matrix)) c dual := by
  intro j hj
  rw [denseMatrix_column_dot matrix dual j (by omega) hstructure]
  exact hdual j hj

noncomputable abbrev sparseMatrixAbs (matrix : sparse.SparseMatrix) :=
  absMatrix (matrixSlice (denseMatrix matrix)) matrix.rows.val matrix.columns.val

structure SparseLpEconomics (matrix : sparse.SparseMatrix) (b c primal dual : Slice num.Q)
    (checked : sparse.CheckedSparseLp) : Prop where
  primalFeasible : SemArb.World.LinearCertificates.PrimalFeasible (sparseMatrixAbs matrix)
    (absVector b matrix.rows.val) (absVector primal matrix.columns.val)
  dualFeasible : SemArb.World.LinearCertificates.DualFeasible (sparseMatrixAbs matrix)
    (absVector c matrix.columns.val) (absVector dual matrix.rows.val)
  primalObjective : absQ checked.primal_objective = dot c primal
  dualObjective : absQ checked.dual_objective = dot b dual
  exactGap : absQ checked.gap = absQ checked.primal_objective - absQ checked.dual_objective
  globalGapBound : ∀ quantity : Fin matrix.columns.val → ℚ,
    SemArb.World.LinearCertificates.PrimalFeasible (sparseMatrixAbs matrix)
      (absVector b matrix.rows.val) quantity →
    absQ checked.primal_objective ≤ SemArb.World.LinearCertificates.dot
      (absVector c matrix.columns.val) quantity + absQ checked.gap

theorem sparse_lp_economics (matrix : sparse.SparseMatrix) (b c primal dual : Slice num.Q)
    (checked : sparse.CheckedSparseLp)
    (hbshape : b.val.length = matrix.rows.val) (hcshape : c.val.length = matrix.columns.val)
    (hpshape : primal.val.length = matrix.columns.val) (hdshape : dual.val.length = matrix.rows.val)
    (e : SparseLpEvidence matrix b c primal dual checked) :
    SparseLpEconomics matrix b c primal dual checked := by
  have hp' : SemArb.World.LinearCertificates.PrimalFeasible (sparseMatrixAbs matrix)
      (absVector b matrix.rows.val) (absVector primal matrix.columns.val) := by
    refine ⟨?_, ?_⟩
    · intro j
      exact e.nonnegative j.val (by rw [hpshape]; exact j.isLt)
    · intro i
      have hrow := sparse_primal_dense matrix b primal hbshape e.coordinates e.primalFeasible
        i.val (by rw [hbshape]; exact i.isLt)
      have hrowlen : (rowAt (matrixSlice (denseMatrix matrix)) i.val).val.length = matrix.columns.val := by
        simp [rowAt, matrixSlice, denseMatrix, denseRow, alloc.vec.Vec.deref, i.isLt]
      rw [dot_fin _ primal matrix.columns.val hrowlen] at hrow
      exact hrow
  have hd' : SemArb.World.LinearCertificates.DualFeasible (sparseMatrixAbs matrix)
      (absVector c matrix.columns.val) (absVector dual matrix.rows.val) := by
    intro j
    have hcolumn := sparse_dual_dense matrix c dual hcshape e.coordinates e.dualFeasible
      j.val (by rw [hcshape]; exact j.isLt)
    rw [columnDot_fin _ dual matrix.rows.val matrix.columns.val j (denseMatrix_shape matrix).1] at hcolumn
    exact hcolumn
  have hpvalue := dot_fin c primal matrix.columns.val hcshape
  have hdvalue : dot b dual = SemArb.World.LinearCertificates.dot
      (absVector dual matrix.rows.val) (absVector b matrix.rows.val) := by
    rw [dot_fin b dual matrix.rows.val hbshape]
    unfold SemArb.World.LinearCertificates.dot
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨hp', hd', e.primalObjective, e.dualObjective, ?_, ?_⟩
  · rw [e.primalObjective, e.dualObjective]
    exact e.gapValue
  · intro quantity hquantity
    have bound := SemArb.World.LinearCertificates.objective_gap_bound
      (sparseMatrixAbs matrix) (absVector b matrix.rows.val) (absVector dual matrix.rows.val)
      (absVector c matrix.columns.val) (absVector primal matrix.columns.val) hd' (absQ checked.gap)
      (by rw [← hpvalue, ← hdvalue]; exact le_of_eq e.gapValue.symm) quantity hquantity
    simpa [← hpvalue, e.primalObjective] using bound

/-- A zero admitted gap proves global optimality over every declared column. -/
theorem sparse_zero_gap_optimal (matrix : sparse.SparseMatrix) (b c primal dual : Slice num.Q)
    (checked : sparse.CheckedSparseLp) (e : SparseLpEconomics matrix b c primal dual checked)
    (hgap : absQ checked.gap = 0) :
    ∀ quantity : Fin matrix.columns.val → ℚ,
      SemArb.World.LinearCertificates.PrimalFeasible (sparseMatrixAbs matrix)
        (absVector b matrix.rows.val) quantity →
      absQ checked.primal_objective ≤ SemArb.World.LinearCertificates.dot
        (absVector c matrix.columns.val) quantity := by
  intro quantity hquantity
  simpa [hgap] using e.globalGapBound quantity hquantity

/-- Success of the actual extracted sparse LP checker yields a complete finite-dimensional
World certificate and a global objective bound, with no omitted-column assumption. -/
theorem check_sparse_lp_sound (matrix : sparse.SparseMatrix) (b c primal dual : Slice num.Q)
    (B : Nat) (hbshape : b.val.length = matrix.rows.val)
    (hcshape : c.val.length = matrix.columns.val)
    (hpshape : primal.val.length = matrix.columns.val)
    (hdshape : dual.val.length = matrix.rows.val)
    (hwf : SparseWF matrix B) (hb : SliceWF b B) (hc : SliceWF c B)
    (hp : SliceWF primal B) (hd : SliceWF dual B)
    (hindex : matrix.coefficients.val.length < Usize.max)
    (hrows : matrix.rows.val < Usize.max) (hcolumns : matrix.columns.val < Usize.max)
    (hcap : 2 * (matrix.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (hrowCap : 2 * (matrix.rows.val * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (hcolumnCap : 2 * (matrix.columns.val * (2 * B + 1) + 2 * B) + 4 < Usize.max)
    (hgapCap : 2 * ((matrix.rows.val + matrix.columns.val) * (2 * B + 1)) + 4 < Usize.max) :
    sparse.check_sparse_lp matrix b c primal dual ⦃ verdict => EstablishedClaim verdict
      (SparseLpEconomics matrix b c primal dual) ⦄ := by
  refine spec_mono (check_sparse_lp_spec matrix b c primal dual B hbshape hcshape hpshape hdshape
    hwf hb hc hp hd hindex hrows hcolumns hcap hrowCap hcolumnCap hgapCap) ?_
  intro verdict h
  cases verdict with
  | Rejected reason => trivial
  | Refuted kind loc violation => trivial
  | Established checked =>
    exact sparse_lp_economics matrix b c primal dual checked hbshape hcshape hpshape hdshape h

end SemArb.Realization.Sparse
