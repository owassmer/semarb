import SemArb.Realization.GrowthCertificate

/-! Exact sparse coordinates and storage primitives of the extracted certificate kernel. -/

set_option autoImplicit false

namespace SemArb.Realization.Sparse

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCertificate

theorem vectorResult_set (out : alloc.vec.Vec num.Q) (index : Std.Usize)
    (value : num.Q) (n B C : Nat) (f : Nat → ℚ)
    (h : VectorResult out n f B) (hBC : B ≤ C)
    (hwf : QWF value) (hsize : qLimbs value ≤ C) :
    VectorResult (out.set index value) n (fun j => if index.val = j then absQ value else f j) C := by
  have hlen := h.1
  refine ⟨by simp [alloc.vec.Vec.set_val_eq, hlen], ?_, ?_⟩
  · intro q hq
    have hmem : q ∈ out.val.set index.val value := by
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.set_val_eq] using hq
    rcases List.mem_or_eq_of_mem_set hmem with hqold | rfl
    · have hold := h.2.1 q (by simpa [alloc.vec.Vec.deref] using hqold)
      exact ⟨hold.1, le_trans hold.2 hBC⟩
    · exact ⟨hwf, hsize⟩
  · intro j hj
    have hjold : j < out.val.length := by omega
    have hjnew : j < (out.set index value).val.length := by
      simpa [alloc.vec.Vec.set_val_eq] using hjold
    rw [List.getD_eq_getElem _ _ hjnew]
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
    by_cases heq : index.val = j
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      simpa only [List.getD_eq_getElem _ _ hjold] using h.2.2 j hj

theorem vector_index_mut (values : alloc.vec.Vec num.Q) (index : Std.Usize)
    (hi : index.val < values.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice num.Q) values index =
      ok (values.val[index.val]'hi, values.set index) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have h := alloc.vec.Vec.index_mut_usize_spec values index hi
  obtain ⟨⟨value, back⟩, hok, hvalue, hback⟩ := exists_ok_of_spec h
  rw [hok, hvalue, hback]

theorem sparse_zeros_spec (length : Std.Usize) (hindex : length.val < Usize.max) :
    sparse.zeros length ⦃ values =>
      VectorResult values length.val (fun _ => 0) 0 ⦄ := by
  unfold sparse.zeros sparse.zeros_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => length.val - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ length.val ∧ VectorResult st.1 st.2.val (fun _ => 0) 0)
  · rintro ⟨values, index⟩ ⟨hile, hvalues⟩
    dsimp only at *
    unfold sparse.zeros_loop.body
    by_cases hlt : index < length
    · rw [ite_eq_left hlt]
      have hi : index.val < length.val := hlt
      apply WP.spec_bind q_zero_spec
      intro zero ⟨hz, hzw, hzl⟩
      have hvlen := hvalues.1
      apply WP.spec_bind (alloc.vec.Vec.push_spec values zero (by omega))
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro j hj
      have hjv : j.val = index.val + 1 := by simpa using hj
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hjv]
      exact vectorResult_append values next zero index.val 0 _ hvalues hn hzw (by omega) hz
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = length.val := by have : ¬ index.val < length.val := hlt; omega
      simpa [hi] using hvalues
  · exact ⟨by simp, vectorResult_empty _ _⟩

def coefficientAt (matrix : sparse.SparseMatrix) (i : Nat) : sparse.SparseCoefficient :=
  matrix.coefficients.val.getD i { row := 0#usize, column := 0#usize, value := .Zero }

def CoordinateLt (left right : sparse.SparseCoefficient) : Prop :=
  left.row.val < right.row.val ∨
    (left.row.val = right.row.val ∧ left.column.val < right.column.val)

def StructurePrefix (matrix : sparse.SparseMatrix) (count : Nat) : Prop :=
  ∀ i, i < count →
    (coefficientAt matrix i).row.val < matrix.rows.val ∧
    (coefficientAt matrix i).column.val < matrix.columns.val ∧
    (0 < i → CoordinateLt (coefficientAt matrix (i - 1)) (coefficientAt matrix i))

def SparseStructure (matrix : sparse.SparseMatrix) : Prop :=
  StructurePrefix matrix matrix.coefficients.val.length

def SparseWF (matrix : sparse.SparseMatrix) (B : Nat) : Prop :=
  ∀ coefficient ∈ matrix.coefficients.val, QWF coefficient.value ∧ qLimbs coefficient.value ≤ B

theorem coefficientAt_get (matrix : sparse.SparseMatrix) (i : Nat)
    (hi : i < matrix.coefficients.val.length) :
    coefficientAt matrix i = matrix.coefficients.val[i]'hi := by
  unfold coefficientAt
  rw [List.getD_eq_getElem _ _ hi]

private theorem structure_advance (matrix : sparse.SparseMatrix) (i next : Std.Usize)
    (hile : i.val < matrix.coefficients.val.length)
    (hprev : StructurePrefix matrix i.val)
    (hrow : (coefficientAt matrix i.val).row.val < matrix.rows.val)
    (hcolumn : (coefficientAt matrix i.val).column.val < matrix.columns.val)
    (horder : 0 < i.val → CoordinateLt (coefficientAt matrix (i.val - 1))
      (coefficientAt matrix i.val))
    (hnext : next.val = i.val + 1) :
    (next.val ≤ matrix.coefficients.val.length ∧ StructurePrefix matrix next.val) ∧
      matrix.coefficients.val.length - next.val < matrix.coefficients.val.length - i.val := by
  refine ⟨⟨by omega, ?_⟩, by omega⟩
  intro j hj
  by_cases hji : j < i.val
  · exact hprev j hji
  · have hji : j = i.val := by omega
    subst j
    exact ⟨hrow, hcolumn, horder⟩

/-- The actual source-coordinate scan establishes bounds and strict row-major order.
No semantic feasibility is assumed about the supplied matrix. -/
theorem check_sparse_structure_spec (matrix : sparse.SparseMatrix)
    (hindex : matrix.coefficients.val.length < Usize.max) :
    sparse.check_sparse_structure matrix ⦃ verdict =>
      EstablishedClaim verdict (fun checked => checked = true ∧ SparseStructure matrix) ⦄ := by
  unfold sparse.check_sparse_structure sparse.check_sparse_structure_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => matrix.coefficients.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ matrix.coefficients.val.length ∧
      StructurePrefix matrix i.val)
  · intro i ⟨hile, hprev⟩
    unfold sparse.check_sparse_structure_loop.body
    by_cases hlt : i < alloc.vec.Vec.len matrix.coefficients
    · rw [ite_eq_left hlt]
      have hi : i.val < matrix.coefficients.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec matrix.coefficients i hi)]
      simp only [ok_bind]
      rw [← coefficientAt_get matrix i.val hi]
      by_cases hrow : (coefficientAt matrix i.val).row ≥ matrix.rows
      · rw [ite_eq_left hrow]
        simp [EstablishedClaim]
      · rw [ite_eq_right hrow]
        have hr : (coefficientAt matrix i.val).row.val < matrix.rows.val := Nat.lt_of_not_ge hrow
        by_cases hcolumn : (coefficientAt matrix i.val).column ≥ matrix.columns
        · rw [ite_eq_left hcolumn]
          simp [EstablishedClaim]
        · rw [ite_eq_right hcolumn]
          have hc : (coefficientAt matrix i.val).column.val < matrix.columns.val := Nat.lt_of_not_ge hcolumn
          by_cases hpositive : i > 0#usize
          · rw [ite_eq_left hpositive]
            have hi0 : 0 < i.val := hpositive
            apply WP.spec_bind (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
            intro previousIndex hp
            have hpv : previousIndex.val = i.val - 1 := by simpa using hp.1
            have hpi : previousIndex.val < matrix.coefficients.val.length := by omega
            rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec matrix.coefficients previousIndex hpi)]
            simp only [ok_bind]
            rw [← coefficientAt_get matrix previousIndex.val hpi, hpv]
            by_cases hrlt : (coefficientAt matrix i.val).row < (coefficientAt matrix (i.val - 1)).row
            · rw [ite_eq_left hrlt]
              simp [EstablishedClaim]
            · rw [ite_eq_right hrlt]
              by_cases hreq : (coefficientAt matrix i.val).row = (coefficientAt matrix (i.val - 1)).row
              · rw [ite_eq_left hreq]
                by_cases hcle : (coefficientAt matrix i.val).column ≤ (coefficientAt matrix (i.val - 1)).column
                · rw [ite_eq_left hcle]
                  simp [EstablishedClaim]
                · rw [ite_eq_right hcle]
                  apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                  intro next hn
                  rw [spec_ok]
                  apply structure_advance matrix i next hi hprev hr hc
                  · intro _
                    exact Or.inr ⟨congrArg UScalar.val hreq.symm, Nat.lt_of_not_ge hcle⟩
                  · simpa using hn
              · rw [ite_eq_right hreq]
                apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                intro next hn
                rw [spec_ok]
                apply structure_advance matrix i next hi hprev hr hc
                · intro _
                  apply Or.inl
                  have hne : (coefficientAt matrix i.val).row.val ≠ (coefficientAt matrix (i.val - 1)).row.val :=
                    fun h => hreq (UScalar.eq_of_val_eq h)
                  have hnotlt : ¬ (coefficientAt matrix i.val).row.val <
                      (coefficientAt matrix (i.val - 1)).row.val := hrlt
                  omega
                · simpa using hn
          · rw [ite_eq_right hpositive]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro next hn
            rw [spec_ok]
            apply structure_advance matrix i next hi hprev hr hc
            · intro h
              exact False.elim (hpositive h)
            · simpa using hn
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = matrix.coefficients.val.length := by
        have : ¬ i.val < matrix.coefficients.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨rfl, by simpa [SparseStructure, hi] using hprev⟩
  · exact ⟨by simp, by simp [StructurePrefix]⟩

end SemArb.Realization.Sparse
