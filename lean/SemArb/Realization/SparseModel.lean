import SemArb.Realization.SparseProduct
import SemArb.Realization.GrowthCertificateFacts

/-! A proof-only dense interpretation of the finite sparse matrix. The runtime checker never
allocates it. Every coefficient is represented exactly once, and every absent coordinate is zero. -/

set_option autoImplicit false

namespace SemArb.Realization.Sparse

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCertificate

private theorem coordinateLt_trans {a b c : sparse.SparseCoefficient}
    (hab : CoordinateLt a b) (hbc : CoordinateLt b c) : CoordinateLt a c := by
  rcases hab with hab | ⟨hab, habc⟩ <;> rcases hbc with hbc | ⟨hbc, hbcc⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem coordinates_strictly_ordered (matrix : sparse.SparseMatrix) (hstructure : SparseStructure matrix)
    (i j : Nat) (hij : i < j) (hj : j < matrix.coefficients.val.length) :
    CoordinateLt (coefficientAt matrix i) (coefficientAt matrix j) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have hadjacent := (hstructure (j + 1) hj).2.2 (by omega)
    have hadjacent' : CoordinateLt (coefficientAt matrix j) (coefficientAt matrix (j + 1)) := by
      simpa using hadjacent
    by_cases heq : i = j
    · simpa [heq] using hadjacent'
    · exact coordinateLt_trans (ih i (by omega) (by omega)) hadjacent'

theorem coordinate_unique (matrix : sparse.SparseMatrix) (hstructure : SparseStructure matrix)
    (i j : Nat) (hi : i < matrix.coefficients.val.length) (hj : j < matrix.coefficients.val.length)
    (hr : (coefficientAt matrix i).row.val = (coefficientAt matrix j).row.val)
    (hc : (coefficientAt matrix i).column.val = (coefficientAt matrix j).column.val) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have h := coordinates_strictly_ordered matrix hstructure i j hij hj
    rcases h with h | ⟨_, h⟩ <;> omega
  · exact hij
  · have h := coordinates_strictly_ordered matrix hstructure j i hij hi
    rcases h with h | ⟨_, h⟩ <;> omega

def entry (matrix : sparse.SparseMatrix) (row column : Nat) : ℚ :=
  ∑ k ∈ Finset.range matrix.coefficients.val.length,
    if (coefficientAt matrix k).row.val = row ∧ (coefficientAt matrix k).column.val = column
    then absQ (coefficientAt matrix k).value else 0

noncomputable def coordinateQ (matrix : sparse.SparseMatrix) (row column : Nat) : num.Q := by
  classical
  exact if h : ∃ k, k < matrix.coefficients.val.length ∧
      (coefficientAt matrix k).row.val = row ∧ (coefficientAt matrix k).column.val = column
  then (coefficientAt matrix h.choose).value else .Zero

theorem coordinateQ_wf (matrix : sparse.SparseMatrix) (B row column : Nat) (hwf : SparseWF matrix B) :
    QWF (coordinateQ matrix row column) ∧ qLimbs (coordinateQ matrix row column) ≤ B := by
  classical
  unfold coordinateQ
  split
  · rename_i h
    have hk := h.choose_spec.1
    rw [coefficientAt_get matrix h.choose hk]
    exact hwf _ (List.getElem_mem hk)
  · simp [QWF, qLimbs]

theorem coordinateQ_value (matrix : sparse.SparseMatrix) (row column : Nat)
    (hstructure : SparseStructure matrix) :
    absQ (coordinateQ matrix row column) = entry matrix row column := by
  classical
  unfold coordinateQ entry
  split
  · rename_i h
    have hk := h.choose_spec
    symm
    rw [Finset.sum_eq_single h.choose]
    · simp [hk.2.1, hk.2.2]
    · intro j hj hne
      have hnot : ¬ ((coefficientAt matrix j).row.val = row ∧
          (coefficientAt matrix j).column.val = column) := by
        intro hmatch
        have heq := coordinate_unique matrix hstructure j h.choose
          (Finset.mem_range.mp hj) hk.1 (hmatch.1.trans hk.2.1.symm) (hmatch.2.trans hk.2.2.symm)
        exact hne heq
      simp [hnot]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk.1))
  · rename_i h
    have hz : ∀ k ∈ Finset.range matrix.coefficients.val.length,
        ¬ ((coefficientAt matrix k).row.val = row ∧ (coefficientAt matrix k).column.val = column) := by
      intro k hk hmatch
      exact h ⟨k, Finset.mem_range.mp hk, hmatch⟩
    simp only [absQ]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    simp [hz k hk]

noncomputable def denseRow (matrix : sparse.SparseMatrix) (row : Nat) : alloc.vec.Vec num.Q :=
  alloc.vec.Vec.from (List.ofFn fun column : Fin matrix.columns.val => coordinateQ matrix row column.val)
    (by simp; scalar_tac)

noncomputable def denseMatrix (matrix : sparse.SparseMatrix) : alloc.vec.Vec (alloc.vec.Vec num.Q) :=
  alloc.vec.Vec.from (List.ofFn fun row : Fin matrix.rows.val => denseRow matrix row.val)
    (by simp; scalar_tac)

theorem denseMatrix_shape (matrix : sparse.SparseMatrix) :
    MatrixShape (matrixSlice (denseMatrix matrix)) matrix.rows.val matrix.columns.val := by
  refine ⟨by simp [matrixSlice, denseMatrix, alloc.vec.Vec.deref], ?_⟩
  intro row hrow
  have hrow' : row ∈ List.ofFn (fun i : Fin matrix.rows.val => denseRow matrix i.val) := by
    simpa [matrixSlice, denseMatrix, alloc.vec.Vec.deref] using hrow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow'
  simp [denseRow]

theorem denseMatrix_wf (matrix : sparse.SparseMatrix) (B : Nat) (hwf : SparseWF matrix B) :
    MatrixWF (matrixSlice (denseMatrix matrix)) B := by
  intro row hrow
  have hrow' : row ∈ List.ofFn (fun i : Fin matrix.rows.val => denseRow matrix i.val) := by
    simpa [matrixSlice, denseMatrix, alloc.vec.Vec.deref] using hrow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow'
  intro q hq
  have hq' : q ∈ List.ofFn (fun j : Fin matrix.columns.val => coordinateQ matrix i.val j.val) := by
    simpa [denseRow, alloc.vec.Vec.deref] using hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
  exact coordinateQ_wf matrix B i.val j.val hwf

theorem denseMatrix_coordinate (matrix : sparse.SparseMatrix) (row column : Nat)
    (hr : row < matrix.rows.val) (hc : column < matrix.columns.val) :
    (rowAt (matrixSlice (denseMatrix matrix)) row).val.getD column .Zero =
      coordinateQ matrix row column := by
  simp [rowAt, matrixSlice, denseMatrix, denseRow, alloc.vec.Vec.deref,
    List.getD_eq_getElem, hr, hc]

theorem productValue_row (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (row : Nat) (hstructure : SparseStructure matrix) :
    productValue matrix values false row =
      ∑ column ∈ Finset.range matrix.columns.val, entry matrix row column * absQ (values.val.getD column .Zero) := by
  classical
  unfold productValue productPrefix
  simp only [outputIndex, inputIndex, Bool.false_eq_true, ↓reduceIte]
  calc
    _ = ∑ k ∈ Finset.range matrix.coefficients.val.length,
        ∑ column ∈ Finset.range matrix.columns.val,
          (if (coefficientAt matrix k).row.val = row ∧ (coefficientAt matrix k).column.val = column
          then absQ (coefficientAt matrix k).value else 0) * absQ (values.val.getD column .Zero) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hcolumn := (hstructure k (Finset.mem_range.mp hk)).2.1
      rw [Finset.sum_eq_single (coefficientAt matrix k).column.val]
      · by_cases hrow : (coefficientAt matrix k).row.val = row <;> simp [hrow]
      · intro j hj hne
        have hne' : (coefficientAt matrix k).column.val ≠ j := Ne.symm hne
        simp [hne']
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hcolumn))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro column _
      simp only [entry, Finset.sum_mul]

theorem productValue_column (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (column : Nat) (hstructure : SparseStructure matrix) :
    productValue matrix values true column =
      ∑ row ∈ Finset.range matrix.rows.val, entry matrix row column * absQ (values.val.getD row .Zero) := by
  classical
  unfold productValue productPrefix
  simp only [outputIndex, inputIndex, ↓reduceIte]
  calc
    _ = ∑ k ∈ Finset.range matrix.coefficients.val.length,
        ∑ row ∈ Finset.range matrix.rows.val,
          (if (coefficientAt matrix k).row.val = row ∧ (coefficientAt matrix k).column.val = column
          then absQ (coefficientAt matrix k).value else 0) * absQ (values.val.getD row .Zero) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hrow := (hstructure k (Finset.mem_range.mp hk)).1
      rw [Finset.sum_eq_single (coefficientAt matrix k).row.val]
      · by_cases hcolumn : (coefficientAt matrix k).column.val = column <;> simp [hcolumn]
      · intro j hj hne
        have hne' : (coefficientAt matrix k).row.val ≠ j := Ne.symm hne
        simp [hne']
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hrow))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro row _
      simp only [entry, Finset.sum_mul]

theorem denseMatrix_row_dot (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (row : Nat) (hr : row < matrix.rows.val) (hstructure : SparseStructure matrix) :
    dot (rowAt (matrixSlice (denseMatrix matrix)) row) values = productValue matrix values false row := by
  have hrowlen : (rowAt (matrixSlice (denseMatrix matrix)) row).val.length = matrix.columns.val := by
    simp [rowAt, matrixSlice, denseMatrix, denseRow, alloc.vec.Vec.deref, List.getD_eq_getElem, hr]
  rw [productValue_row matrix values row hstructure]
  unfold dot dotPrefix
  rw [hrowlen]
  apply Finset.sum_congr rfl
  intro j hj
  rw [denseMatrix_coordinate matrix row j hr (Finset.mem_range.mp hj), coordinateQ_value matrix row j hstructure]

theorem denseMatrix_column_dot (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (column : Nat) (hc : column < matrix.columns.val) (hstructure : SparseStructure matrix) :
    columnDot (matrixSlice (denseMatrix matrix)) values column = productValue matrix values true column := by
  rw [productValue_column matrix values column hstructure]
  unfold columnDot columnPrefix
  have hrows : (matrixSlice (denseMatrix matrix)).val.length = matrix.rows.val := (denseMatrix_shape matrix).1
  rw [hrows]
  apply Finset.sum_congr rfl
  intro i hi
  rw [denseMatrix_coordinate matrix i column (Finset.mem_range.mp hi) hc, coordinateQ_value matrix i column hstructure]

noncomputable abbrev denseProblem (problem : sparse.SparseGrowthProblem) : growth_certificate.GrowthProblem where
  portfolio_a := denseMatrix problem.portfolio_a
  portfolio_b := problem.portfolio_b
  credal := problem.credal
  bankroll := problem.bankroll
  base_cash := problem.base_cash
  fixed_cost := problem.fixed_cost
  cash_flow := problem.cash_flow
  unit_cost := problem.unit_cost
  continuation := problem.continuation

/-- Only portfolio storage changes. The executable after-cost normalization is definitionally
identical, including all fixed costs, unit costs, bankroll scaling and continuation values. -/
theorem after_cost_affine_eq (problem : sparse.SparseGrowthProblem) (columns : Std.Usize) :
    sparse.after_cost_affine problem columns =
      growth_certificate.after_cost_affine (denseProblem problem) columns := by
  rfl

end SemArb.Realization.Sparse
