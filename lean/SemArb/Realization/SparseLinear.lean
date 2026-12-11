import SemArb.Realization.SparseProduct

/-! Exact sparse primal, dual and objective admission over the complete matrix dimension. -/

set_option autoImplicit false

namespace SemArb.Realization.Sparse

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear SemArb.Realization.GrowthCertificate

def SparseRowEquations (matrix : sparse.SparseMatrix) (b primal : Slice num.Q) : Prop :=
  ∀ i, i < b.val.length → productValue matrix primal false i = absQ (b.val.getD i .Zero)

def SparseDualFeasible (matrix : sparse.SparseMatrix) (c dual : Slice num.Q) : Prop :=
  ∀ j, j < c.val.length → productValue matrix dual true j ≤ absQ (c.val.getD j .Zero)

theorem sparse_le_spec (a b : num.Q) (ha : QWF a) (hb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) :
    sparse.le a b ⦃ accepted => accepted = true ↔ absQ a ≤ absQ b ⦄ := by
  unfold sparse.le
  apply WP.spec_bind (q_compare_spec a b ha hb hcap)
  intro comparison hcomparison
  cases comparison <;> simp only [spec_ok, cmpRel] at *
  · exact ⟨fun _ => le_of_lt hcomparison, fun _ => trivial⟩
  · exact ⟨fun _ => le_of_eq hcomparison, fun _ => trivial⟩
  · simp only [Bool.false_eq_true, false_iff]
    exact not_le_of_gt hcomparison

theorem check_sparse_equal_spec (activity b : Slice num.Q) (A B : Nat)
    (hshape : activity.val.length = b.val.length)
    (ha : SliceWF activity A) (hb : SliceWF b B)
    (hindex : b.val.length < Usize.max) (hcap : 2 * (A + B) + 4 < Usize.max) :
    sparse.check_sparse_equal activity b ⦃ verdict => EstablishedClaim verdict
      (fun checked => checked = true ∧ ∀ i, i < b.val.length →
        absQ (activity.val.getD i .Zero) = absQ (b.val.getD i .Zero)) ⦄ := by
  unfold sparse.check_sparse_equal sparse.check_sparse_equal_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => b.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ b.val.length ∧ ∀ j, j < i.val →
      absQ (activity.val.getD j .Zero) = absQ (b.val.getD j .Zero))
  · intro i ⟨hile, hprev⟩
    unfold sparse.check_sparse_equal_loop.body
    by_cases hlt : i < Slice.len b
    · rw [ite_eq_left hlt]
      have hi : i.val < b.val.length := by simpa [Slice.len] using hlt
      have hia : i.val < activity.val.length := by omega
      have hai := ha _ (List.getElem_mem hia)
      have hbi := hb _ (List.getElem_mem hi)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec activity i hia)]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec b i hi)]
      simp only [ok_bind]
      apply WP.spec_bind (q_sub_spec _ _ hai.1 hbi.1 (by omega))
      intro difference ⟨hdifference, hdifferencewf, _⟩
      apply WP.spec_bind (q_is_zero_spec difference hdifferencewf)
      intro zero hzero
      by_cases hz : zero = true
      · rw [ite_eq_left hz]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprev j hji
        · have hji : j = i.val := by omega
          subst j
          rw [List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hi]
          have hzvalue := hzero.mp hz
          linarith
      · rw [ite_eq_right hz]
        apply WP.spec_bind (q_abs_spec difference hdifferencewf)
        intro violation _
        simp [EstablishedClaim]
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = b.val.length := by
        have : ¬ i.val < b.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨rfl, fun j hj => hprev j (by omega)⟩
  · simp

theorem check_sparse_primal_spec (matrix : sparse.SparseMatrix) (b primal : Slice num.Q)
    (B : Nat) (hbshape : b.val.length = matrix.rows.val)
    (hpshape : primal.val.length = matrix.columns.val)
    (hwf : SparseWF matrix B) (hb : SliceWF b B) (hp : SliceWF primal B)
    (hindex : matrix.coefficients.val.length < Usize.max)
    (hrows : matrix.rows.val < Usize.max) (hcolumns : matrix.columns.val < Usize.max)
    (hcap : 2 * (matrix.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    sparse.check_sparse_primal matrix b primal ⦃ verdict => EstablishedClaim verdict
      (fun checked => checked = true ∧ SparseStructure matrix ∧ Nonnegative primal ∧
        SparseRowEquations matrix b primal) ⦄ := by
  unfold sparse.check_sparse_primal
  have hbeq : Slice.len b = matrix.rows := UScalar.eq_of_val_eq (by simpa [Slice.len] using hbshape)
  have hpeq : Slice.len primal = matrix.columns := UScalar.eq_of_val_eq (by simpa [Slice.len] using hpshape)
  simp only [hbeq, hpeq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (check_lp_primal_nonneg_spec primal B hp (by omega))
  intro nonnegative hnonnegative
  cases nonnegative with
  | Rejected reason => simp [EstablishedClaim]
  | Refuted kind loc violation => simp [EstablishedClaim]
  | Established checked =>
    obtain ⟨_, hnonnegative⟩ := hnonnegative
    unfold sparse.sparse_matrix_vector
    apply WP.spec_bind (sparse_product_spec matrix primal false B hwf hp hindex hrows hcolumns hcap)
    intro activity hactivity
    cases activity with
    | None => simp [EstablishedClaim]
    | Some activity =>
      obtain ⟨hstructure, _, hactivity⟩ := hactivity
      have hlen : activity.val.length = b.val.length := by
        simpa [outputLength, hbshape] using hactivity.1
      refine spec_mono (check_sparse_equal_spec (alloc.vec.Vec.deref activity) b
        (matrix.coefficients.val.length * (2 * B + 1)) B
        (by simpa [alloc.vec.Vec.deref] using hlen) hactivity.2.1 hb
        (by omega) (by omega)) ?_
      intro verdict hverdict
      cases verdict with
      | Rejected reason => trivial
      | Refuted kind loc violation => trivial
      | Established checked =>
        refine ⟨hverdict.1, hstructure, hnonnegative, ?_⟩
        intro i hi
        have hvalue := hactivity.2.2 i (by simpa [outputLength, ← hbshape] using hi)
        have hequal := hverdict.2 i hi
        simp only [alloc.vec.Vec.deref, Slice.from_val] at hequal
        rw [hvalue] at hequal
        exact hequal

theorem check_sparse_dual_loop_spec (c : Slice num.Q) (activity : alloc.vec.Vec num.Q)
    (A B : Nat) (hshape : activity.val.length = c.val.length)
    (ha : SliceWF (alloc.vec.Vec.deref activity) A) (hc : SliceWF c B)
    (hindex : c.val.length < Usize.max) (hcap : 2 * (A + B) + 4 < Usize.max) :
    sparse.check_sparse_dual_loop c activity 0#usize ⦃ verdict => EstablishedClaim verdict
      (fun checked => checked = true ∧ ∀ j, j < c.val.length →
        absQ (activity.val.getD j .Zero) ≤ absQ (c.val.getD j .Zero)) ⦄ := by
  unfold sparse.check_sparse_dual_loop
  apply loop.spec_decr_nat
    (measure := fun j : Std.Usize => c.val.length - j.val)
    (inv := fun j : Std.Usize => j.val ≤ c.val.length ∧ ∀ k, k < j.val →
      absQ (activity.val.getD k .Zero) ≤ absQ (c.val.getD k .Zero))
  · intro j ⟨hjle, hprev⟩
    unfold sparse.check_sparse_dual_loop.body
    by_cases hlt : j < Slice.len c
    · rw [ite_eq_left hlt]
      have hj : j.val < c.val.length := by simpa [Slice.len] using hlt
      have hja : j.val < activity.val.length := by omega
      have haj := ha (activity.val[j.val]'hja)
        (by simpa [alloc.vec.Vec.deref] using List.getElem_mem hja)
      have hcj := hc _ (List.getElem_mem hj)
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec activity j hja)]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec c j hj)]
      simp only [ok_bind]
      apply WP.spec_bind (sparse_le_spec _ _ haj.1 hcj.1 (by omega))
      intro accepted haccepted
      by_cases hacceptedTrue : accepted = true
      · rw [ite_eq_left hacceptedTrue]
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = j.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkj : k < j.val
        · exact hprev k hkj
        · have hkj : k = j.val := by omega
          subst k
          rw [List.getD_eq_getElem _ _ hja, List.getD_eq_getElem _ _ hj]
          exact haccepted.mp hacceptedTrue
      · rw [ite_eq_right hacceptedTrue]
        apply WP.spec_bind (q_sub_spec _ _ haj.1 hcj.1 (by omega))
        intro violation _
        simp [EstablishedClaim]
    · rw [ite_eq_right hlt, spec_ok]
      have hj : j.val = c.val.length := by
        have : ¬ j.val < c.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨rfl, fun k hk => hprev k (by omega)⟩
  · simp

theorem check_sparse_dual_spec (matrix : sparse.SparseMatrix) (c dual : Slice num.Q)
    (B : Nat) (hcshape : c.val.length = matrix.columns.val)
    (hdshape : dual.val.length = matrix.rows.val)
    (hwf : SparseWF matrix B) (hc : SliceWF c B) (hd : SliceWF dual B)
    (hindex : matrix.coefficients.val.length < Usize.max)
    (hrows : matrix.rows.val < Usize.max) (hcolumns : matrix.columns.val < Usize.max)
    (hcap : 2 * (matrix.coefficients.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    sparse.check_sparse_dual matrix c dual ⦃ verdict => EstablishedClaim verdict
      (fun checked => checked = true ∧ SparseStructure matrix ∧ SparseDualFeasible matrix c dual) ⦄ := by
  unfold sparse.check_sparse_dual
  have hceq : Slice.len c = matrix.columns := UScalar.eq_of_val_eq (by simpa [Slice.len] using hcshape)
  have hdeq : Slice.len dual = matrix.rows := UScalar.eq_of_val_eq (by simpa [Slice.len] using hdshape)
  simp only [hceq, hdeq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold sparse.sparse_transpose_vector
  apply WP.spec_bind (sparse_product_spec matrix dual true B hwf hd hindex hrows hcolumns hcap)
  intro activity hactivity
  cases activity with
  | None => simp [EstablishedClaim]
  | Some activity =>
    obtain ⟨hstructure, _, hactivity⟩ := hactivity
    have hlen : activity.val.length = c.val.length := by
      simpa [outputLength, hcshape] using hactivity.1
    refine spec_mono (check_sparse_dual_loop_spec c activity
      (matrix.coefficients.val.length * (2 * B + 1)) B hlen hactivity.2.1 hc
      (by omega) (by omega)) ?_
    intro verdict hverdict
    cases verdict with
    | Rejected reason => trivial
    | Refuted kind loc violation => trivial
    | Established checked =>
      refine ⟨hverdict.1, hstructure, ?_⟩
      intro j hj
      have hvalue := hactivity.2.2 j (by simpa [outputLength, ← hcshape] using hj)
      have hequal := hverdict.2 j hj
      rw [hvalue] at hequal
      exact hequal

structure SparseLpEvidence (matrix : sparse.SparseMatrix) (b c primal dual : Slice num.Q)
    (checked : sparse.CheckedSparseLp) : Prop where
  coordinates : SparseStructure matrix
  nonnegative : Nonnegative primal
  primalFeasible : SparseRowEquations matrix b primal
  dualFeasible : SparseDualFeasible matrix c dual
  primalObjective : absQ checked.primal_objective = dot c primal
  dualObjective : absQ checked.dual_objective = dot b dual
  primalWF : QWF checked.primal_objective
  dualWF : QWF checked.dual_objective
  gapWF : QWF checked.gap
  gapValue : absQ checked.gap = dot c primal - dot b dual
  weakDuality : dot b dual ≤ dot c primal

/-- The executable checker establishes both complete feasible systems and the two actual
objectives. Exact optimality is the admitted special case of a zero returned gap. -/
theorem check_sparse_lp_spec (matrix : sparse.SparseMatrix) (b c primal dual : Slice num.Q)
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
      (SparseLpEvidence matrix b c primal dual) ⦄ := by
  unfold sparse.check_sparse_lp
  apply WP.spec_bind (check_sparse_primal_spec matrix b primal B hbshape hpshape hwf hb hp
    hindex hrows hcolumns hcap)
  intro primalVerdict hprimal
  cases primalVerdict with
  | Rejected reason => simp [EstablishedClaim]
  | Refuted kind loc violation => simp [EstablishedClaim]
  | Established checkedPrimal =>
    obtain ⟨_, hstructure, hnonnegative, hprimal⟩ := hprimal
    apply WP.spec_bind (check_sparse_dual_spec matrix c dual B hcshape hdshape hwf hc hd
      hindex hrows hcolumns hcap)
    intro dualVerdict hdual
    cases dualVerdict with
    | Rejected reason => simp [EstablishedClaim]
    | Refuted kind loc violation => simp [EstablishedClaim]
    | Established checkedDual =>
      obtain ⟨_, _, hdual⟩ := hdual
      apply WP.spec_bind (dot_q_spec c primal B hc hp (by omega) (by omega)
        (by simpa [hcshape] using hcolumnCap))
      intro primalOption hprimalValue
      cases primalOption with
      | None => exact False.elim hprimalValue
      | Some primalValue =>
        obtain ⟨hprimalValue, hprimalWF, hprimalSize⟩ := hprimalValue
        apply WP.spec_bind (dot_q_spec b dual B hb hd (by omega) (by omega)
          (by simpa [hbshape] using hrowCap))
        intro dualOption hdualValue
        cases dualOption with
        | None => exact False.elim hdualValue
        | Some dualValue =>
          obtain ⟨hdualValue, hdualWF, hdualSize⟩ := hdualValue
          apply WP.spec_bind (q_sub_spec primalValue dualValue hprimalWF hdualWF
            (by rw [hcshape] at hprimalSize; rw [hbshape] at hdualSize
                rw [Nat.add_mul] at hgapCap; omega))
          intro gap ⟨hgap, hgapWF, _⟩
          apply WP.spec_bind (q_is_negative_spec gap hgapWF)
          intro negative hnegative
          by_cases hn : negative = true
          · rw [ite_eq_left hn]
            simp [EstablishedClaim]
          · rw [ite_eq_right hn, spec_ok]
            have hgapNonnegative : 0 ≤ absQ gap := le_of_not_gt (fun h => hn (hnegative.mpr h))
            refine ⟨hstructure, hnonnegative, hprimal, hdual, hprimalValue, hdualValue,
              hprimalWF, hdualWF, hgapWF, ?_, ?_⟩
            · simpa [hprimalValue, hdualValue] using hgap
            · rw [hprimalValue, hdualValue] at hgap
              linarith

end SemArb.Realization.Sparse
