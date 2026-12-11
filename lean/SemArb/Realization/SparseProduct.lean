import SemArb.Realization.SparseStructure

/-! Refinement of the actual sparse scatter accumulation. Every declared output coordinate
starts at zero and every supplied coefficient is consumed, in both Ax and Aᵀy. -/

set_option autoImplicit false

namespace SemArb.Realization.Sparse

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCertificate

def inputIndex (coefficient : sparse.SparseCoefficient) (transposed : Bool) : Std.Usize :=
  if transposed then coefficient.row else coefficient.column

def outputIndex (coefficient : sparse.SparseCoefficient) (transposed : Bool) : Std.Usize :=
  if transposed then coefficient.column else coefficient.row

def inputLength (matrix : sparse.SparseMatrix) (transposed : Bool) : Std.Usize :=
  if transposed then matrix.rows else matrix.columns

def outputLength (matrix : sparse.SparseMatrix) (transposed : Bool) : Std.Usize :=
  if transposed then matrix.columns else matrix.rows

def productPrefix (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (transposed : Bool) (count coordinate : Nat) : ℚ :=
  ∑ k ∈ Finset.range count,
    if (outputIndex (coefficientAt matrix k) transposed).val = coordinate
    then absQ (coefficientAt matrix k).value *
      absQ (values.val.getD (inputIndex (coefficientAt matrix k) transposed).val .Zero)
    else 0

def productValue (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (transposed : Bool) : Nat → ℚ :=
  productPrefix matrix values transposed matrix.coefficients.val.length

private theorem choose_input (coefficient : sparse.SparseCoefficient) (transposed : Bool) :
    (if transposed then ok coefficient.row else ok coefficient.column) =
      ok (inputIndex coefficient transposed) := by cases transposed <;> rfl

private theorem choose_output (coefficient : sparse.SparseCoefficient) (transposed : Bool) :
    (if transposed then ok coefficient.column else ok coefficient.row) =
      ok (outputIndex coefficient transposed) := by cases transposed <;> rfl

theorem sparse_product_loop_spec (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (transposed : Bool) (out : alloc.vec.Vec num.Q) (B : Nat)
    (hstructure : SparseStructure matrix) (hwf : SparseWF matrix B)
    (hvalues : SliceWF values B)
    (hshape : values.val.length = (inputLength matrix transposed).val)
    (hinitial : VectorResult out (outputLength matrix transposed).val (fun _ => 0) 0)
    (hindex : matrix.coefficients.val.length < Usize.max)
    (hcap : 2 * (matrix.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    sparse.sparse_product_loop matrix.coefficients values transposed out 0#usize ⦃ result =>
      VectorResult result (outputLength matrix transposed).val (productValue matrix values transposed)
        (matrix.coefficients.val.length * (2 * B + 1)) ⦄ := by
  unfold sparse.sparse_product_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => matrix.coefficients.val.length - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ matrix.coefficients.val.length ∧
      VectorResult st.1 (outputLength matrix transposed).val
        (productPrefix matrix values transposed st.2.val) (st.2.val * (2 * B + 1)))
  · rintro ⟨result, i⟩ ⟨hile, hresult⟩
    dsimp only at *
    unfold sparse.sparse_product_loop.body
    by_cases hlt : i < alloc.vec.Vec.len matrix.coefficients
    · rw [ite_eq_left hlt]
      have hi : i.val < matrix.coefficients.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hci := hstructure i.val hi
      have hcwf := hwf _ (List.getElem_mem hi)
      rw [← coefficientAt_get matrix i.val hi] at hcwf
      have hfrom : (inputIndex (coefficientAt matrix i.val) transposed).val < values.val.length := by
        rw [hshape]
        cases transposed <;> simp only [inputIndex, inputLength, ↓reduceIte]
        · exact hci.2.1
        · exact hci.1
      have hto : (outputIndex (coefficientAt matrix i.val) transposed).val <
          (outputLength matrix transposed).val := by
        cases transposed <;> simp only [outputIndex, outputLength, ↓reduceIte]
        · exact hci.1
        · exact hci.2.1
      have htoResult : (outputIndex (coefficientAt matrix i.val) transposed).val < result.val.length := by
        simpa [hresult.1] using hto
      have hfromwf := hvalues _ (List.getElem_mem hfrom)
      have htowf := hresult.2.1 _ (show result.val[(outputIndex (coefficientAt matrix i.val) transposed).val]'htoResult ∈
          (alloc.vec.Vec.deref result).val from by simpa [alloc.vec.Vec.deref] using List.getElem_mem htoResult)
      have hgrowth : i.val * (2 * B + 1) ≤ matrix.coefficients.val.length * (2 * B + 1) :=
        Nat.mul_le_mul_right _ hile
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec matrix.coefficients i hi)]
      simp only [ok_bind]
      rw [← coefficientAt_get matrix i.val hi]
      simp only [choose_input, choose_output, ok_bind]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec values
        (inputIndex (coefficientAt matrix i.val) transposed) hfrom)]
      simp only [ok_bind]
      apply WP.spec_bind (q_mul_spec _ _ hcwf.1 hfromwf.1 (by omega))
      intro product ⟨hproduct, hproductwf, hproductsize⟩
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec result
        (outputIndex (coefficientAt matrix i.val) transposed) htoResult)]
      simp only [ok_bind]
      apply WP.spec_bind (q_add_spec _ product htowf.1 hproductwf (by omega))
      intro total ⟨htotal, htotalwf, htotalsize⟩
      rw [vector_index_mut result (outputIndex (coefficientAt matrix i.val) transposed) htoResult]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro next hn
      have hnv : next.val = i.val + 1 := by simpa using hn
      have htotalValue : absQ total =
          productPrefix matrix values transposed i.val (outputIndex (coefficientAt matrix i.val) transposed).val +
          absQ (coefficientAt matrix i.val).value *
            absQ (values.val.getD (inputIndex (coefficientAt matrix i.val) transposed).val .Zero) := by
        rw [htotal, hproduct, List.getD_eq_getElem _ _ hfrom]
        have hold := hresult.2.2 _ hto
        rw [List.getD_eq_getElem _ _ htoResult] at hold
        rw [hold]
      have hset := vectorResult_set result (outputIndex (coefficientAt matrix i.val) transposed)
        total (outputLength matrix transposed).val (i.val * (2 * B + 1))
        ((i.val + 1) * (2 * B + 1)) (productPrefix matrix values transposed i.val) hresult
        (Nat.mul_le_mul_right _ (Nat.le_succ _)) htotalwf (by rw [Nat.add_mul, Nat.one_mul]; omega)
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hnv]
      refine ⟨hset.1, hset.2.1, ?_⟩
      intro coordinate hcoordinate
      rw [hset.2.2 coordinate hcoordinate]
      rw [productPrefix, Finset.sum_range_succ]
      by_cases heq : (outputIndex (coefficientAt matrix i.val) transposed).val = coordinate
      · simp only [heq, ↓reduceIte]
        simpa [heq, productPrefix] using htotalValue
      · simp only [heq, ↓reduceIte, add_zero]
        rfl
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = matrix.coefficients.val.length := by
        have : ¬ i.val < matrix.coefficients.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa [productValue, hi] using hresult
  · refine ⟨by simp, ?_⟩
    have hz : productPrefix matrix values transposed 0 = (fun _ => 0) := by
      funext coordinate
      simp [productPrefix]
    simpa [hz] using hinitial

/-- A successful product establishes its own full dimension and valid source coordinates.
Rejected malformed matrices cannot manufacture any accepted numerical result. -/
theorem sparse_product_spec (matrix : sparse.SparseMatrix) (values : Slice num.Q)
    (transposed : Bool) (B : Nat) (hwf : SparseWF matrix B) (hvalues : SliceWF values B)
    (hindex : matrix.coefficients.val.length < Usize.max)
    (hrows : matrix.rows.val < Usize.max) (hcolumns : matrix.columns.val < Usize.max)
    (hcap : 2 * (matrix.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    sparse.sparse_product matrix values transposed ⦃ result =>
      match result with
      | .None => True
      | .Some out => SparseStructure matrix ∧
          values.val.length = (inputLength matrix transposed).val ∧
          VectorResult out (outputLength matrix transposed).val (productValue matrix values transposed)
            (matrix.coefficients.val.length * (2 * B + 1)) ⦄ := by
  unfold sparse.sparse_product
  have hinput : (if transposed then ok matrix.rows else ok matrix.columns) =
      ok (inputLength matrix transposed) := by cases transposed <;> rfl
  have houtput : (if transposed then ok matrix.columns else ok matrix.rows) =
      ok (outputLength matrix transposed) := by cases transposed <;> rfl
  rw [hinput, houtput]
  simp only [ok_bind]
  by_cases hshape : Slice.len values = inputLength matrix transposed
  · simp only [hshape, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (check_sparse_structure_spec matrix hindex)
    intro verdict hstructure
    cases verdict with
    | Rejected reason => simp
    | Refuted kind loc violation => simp
    | Established checked =>
      obtain ⟨_, hstructure⟩ := hstructure
      have houtputIndex : (outputLength matrix transposed).val < Usize.max := by
        cases transposed <;> simp only [outputLength, ↓reduceIte]
        · exact hrows
        · exact hcolumns
      apply WP.spec_bind (sparse_zeros_spec (outputLength matrix transposed) houtputIndex)
      intro zero hzero
      have hshapeValue : values.val.length = (inputLength matrix transposed).val := by
        simpa [Slice.len] using congrArg UScalar.val hshape
      apply WP.spec_bind (sparse_product_loop_spec matrix values transposed zero B
        hstructure hwf hvalues hshapeValue hzero hindex hcap)
      intro result hresult
      rw [spec_ok]
      exact ⟨hstructure, hshapeValue, hresult⟩
  · simp only [bne_iff_ne]
    rw [ite_eq_left hshape, spec_ok]
    trivial

end SemArb.Realization.Sparse
