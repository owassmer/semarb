import SemArb.Realization.LinearKernel

/-!
# Executable growth-domain linear algebra

Refinements for the matrix, projection, and probability checks used by the
two-sided growth certificate. Dimensions and canonical rational representations
are explicit; projected auxiliary coordinates are never interpreted as outcomes.
-/

set_option autoImplicit false

namespace SemArb.Realization.GrowthLinear

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel

def VectorResult (out : alloc.vec.Vec num.Q) (n : Nat) (f : Nat → ℚ) (B : Nat) : Prop :=
  out.val.length = n ∧ SliceWF (alloc.vec.Vec.deref out) B ∧
    ∀ j, j < n → absQ (out.val.getD j .Zero) = f j

theorem vectorResult_empty (f : Nat → ℚ) (B : Nat) :
    VectorResult (alloc.vec.Vec.new num.Q) 0 f B := by
  simp [VectorResult, SliceWF, alloc.vec.Vec.deref]

theorem vectorResult_append (out next : alloc.vec.Vec num.Q) (q : num.Q)
    (n B : Nat) (f : Nat → ℚ) (h : VectorResult out n f B)
    (hnext : next.val = out.val ++ [q]) (hq : QWF q)
    (hsize : qLimbs q ≤ B) (hvalue : absQ q = f n) :
    VectorResult next (n + 1) f B := by
  have hlen := h.1
  refine ⟨by simp [hnext, h.1], ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ out.val ++ [q] := by simpa [alloc.vec.Vec.deref, hnext] using hx
    rcases List.mem_append.mp hx' with hold | hnew
    · exact h.2.1 x (by simpa [alloc.vec.Vec.deref] using hold)
    · have hxeq : x = q := by simpa using hnew
      subst x
      exact ⟨hq, hsize⟩
  · intro j hj
    rw [hnext]
    by_cases hjn : j < n
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact h.2.2 j hjn
    · have hjeq : j = n := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by omega), h.1]
      simpa using hvalue

theorem matrix_vector_spec (a : Slice (alloc.vec.Vec num.Q)) (x : Slice num.Q)
    (B : Nat) (hshape : MatrixShape a a.val.length x.val.length)
    (ha : MatrixWF a B) (hx : SliceWF x B)
    (hm : a.val.length < Usize.max) (hn : x.val.length < Usize.max)
    (hcap : 2 * (x.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    growth_certificate.matrix_vector a x ⦃ result =>
      match result with
      | .None => False
      | .Some out => VectorResult out a.val.length (fun i => dot (rowAt a i) x)
          (x.val.length * (2 * B + 1)) ⦄ := by
  unfold growth_certificate.matrix_vector growth_certificate.matrix_vector_loop
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec num.Q × Std.Usize) => a.val.length - s.2.val)
    (inv := fun (s : alloc.vec.Vec num.Q × Std.Usize) => s.2.val ≤ a.val.length ∧
      VectorResult s.1 s.2.val (fun i => dot (rowAt a i) x) (x.val.length * (2 * B + 1)))
  · rintro ⟨out, i⟩ ⟨hile, hout⟩
    unfold growth_certificate.matrix_vector_loop.body
    dsimp only at *
    by_cases hlt : i < Slice.len a
    · rw [ite_eq_left hlt]
      have hi : i.val < a.val.length := by simpa [Slice.len] using hlt
      have hrowlen : (alloc.vec.Vec.deref (a.val[i.val]'hi)).val.length = x.val.length := by
        simpa [alloc.vec.Vec.deref] using hshape.2 _ (List.getElem_mem hi)
      have hrowwf := ha _ (List.getElem_mem hi)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec a i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      apply WP.spec_bind (dot_q_spec (alloc.vec.Vec.deref (a.val[i.val]'hi)) x B hrowwf hx
        hrowlen (by omega) (by simpa [hrowlen] using hcap))
      intro value hvalue
      cases value with
      | None => exact False.elim hvalue
      | Some value =>
        dsimp only
        have hlen := hout.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec out value (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi1v]
        apply vectorResult_append out next value i.val _ _ hout hnext hvalue.2.1
          (by simpa [hrowlen] using hvalue.2.2)
        simpa [rowAt, hi] using hvalue.1
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = a.val.length := by
        have : ¬ i.val < a.val.length := by simpa [Slice.len] using hlt
        omega
      simpa [hieq] using hout
  · exact ⟨by simp, by simpa using vectorResult_empty (fun i => dot (rowAt a i) x) _⟩

def sumPrefix (p : Slice num.Q) (n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n, absQ (p.val.getD i .Zero)

def Probability (p : Slice num.Q) : Prop :=
  Nonnegative p ∧ sumPrefix p p.val.length = 1

theorem probability_law_spec (p : Slice num.Q) (B : Nat)
    (hp : SliceWF p B) (hlen : p.val.length < Usize.max)
    (hcap : 2 * (p.val.length * (B + 1) + B) + 6 < Usize.max) :
    growth_certificate.probability_law p ⦃ accepted => accepted = true ↔ Probability p ⦄ := by
  unfold growth_certificate.probability_law
  apply WP.spec_bind (core.slice.Slice.is_empty_spec p)
  intro empty hempty
  by_cases he : empty = true
  · rw [ite_eq_left he, spec_ok]
    have hzero : p.val.length = 0 := by
      rw [hempty] at he
      simpa [Slice.length] using he
    simp [Probability, sumPrefix, hzero]
  · rw [ite_eq_right he]
    apply WP.spec_bind q_zero_spec
    intro z ⟨hz, hzwf, hzlimbs⟩
    unfold growth_certificate.probability_law_loop
    apply loop.spec_decr_nat
      (measure := fun (s : num.Q × Std.Usize) => p.val.length - s.2.val)
      (inv := fun (s : num.Q × Std.Usize) => s.2.val ≤ p.val.length ∧
        QWF s.1 ∧ absQ s.1 = sumPrefix p s.2.val ∧ qLimbs s.1 ≤ s.2.val * (B + 1) ∧
        ∀ j, j < s.2.val → 0 ≤ absQ (p.val.getD j .Zero))
    · rintro ⟨total, i⟩ ⟨hile, hwf, hvalue, hsize, hprev⟩
      unfold growth_certificate.probability_law_loop.body
      dsimp only at *
      have himul : i.val * (B + 1) ≤ p.val.length * (B + 1) :=
        Nat.mul_le_mul_right _ hile
      by_cases hlt : i < Slice.len p
      · rw [ite_eq_left hlt]
        have hi : i.val < p.val.length := by simpa [Slice.len] using hlt
        have hpi := hp _ (List.getElem_mem hi)
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec p i (by simpa [Slice.length] using hi))]
        simp only [ok_bind]
        apply WP.spec_bind (q_is_negative_spec _ hpi.1)
        intro negative hnegative
        by_cases hneg : negative = true
        · rw [ite_eq_left hneg, spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          intro claim
          have hnn := claim.1 i.val hi
          rw [List.getD_eq_getElem _ _ hi] at hnn
          exact not_lt_of_ge hnn (hnegative.mp hneg)
        · rw [ite_eq_right hneg]
          apply WP.spec_bind (q_add_spec total _ hwf hpi.1 (by omega))
          intro next ⟨hnext, hnextwf, hnextlimbs⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          dsimp only
          refine ⟨⟨by omega, hnextwf, ?_, ?_, ?_⟩, by omega⟩
          · rw [hi1v, sumPrefix, Finset.sum_range_succ, List.getD_eq_getElem _ _ hi]
            simpa only [sumPrefix, hvalue] using hnext
          · rw [hi1v, Nat.add_mul, Nat.one_mul]
            omega
          · intro j hj
            by_cases hji : j < i.val
            · exact hprev j hji
            · have hjeq : j = i.val := by omega
              subst j
              rw [List.getD_eq_getElem _ _ hi]
              exact le_of_not_gt (fun hn => hneg (hnegative.mpr hn))
      · rw [ite_eq_right hlt]
        have hieq : i.val = p.val.length := by
          have : ¬ i.val < p.val.length := by simpa [Slice.len] using hlt
          omega
        have hnn : Nonnegative p := fun j hj => hprev j (by omega)
        apply WP.spec_bind q_one_spec
        intro one ⟨hone, honewf, honelimbs⟩
        apply WP.spec_bind (q_compare_spec total one hwf honewf (by omega))
        intro comparison hcomparison
        have htotal : absQ total = sumPrefix p p.val.length := by simpa [hieq] using hvalue
        cases comparison <;> simp only [cmpRel] at hcomparison <;>
          simp only [spec_ok, true_iff, Bool.false_eq_true, false_iff]
        · intro claim
          have := claim.2
          linarith
        · exact ⟨hnn, by linarith⟩
        · intro claim
          have := claim.2
          linarith
    · simpa [sumPrefix] using (show 0 ≤ p.val.length ∧ QWF z ∧ absQ z = 0 ∧
          qLimbs z ≤ 0 ∧ (∀ j : Nat, j < 0 → 0 ≤ absQ (p.val.getD j .Zero)) from
        ⟨Nat.zero_le _, hzwf, hz, by omega, by simp⟩)

theorem transpose_column_spec (a : Slice (alloc.vec.Vec num.Q)) (x : Slice num.Q)
    (columns column : Std.Usize) (B : Nat)
    (hshape : MatrixShape a x.val.length columns.val)
    (ha : MatrixWF a B) (hx : SliceWF x B)
    (hcol : column.val < columns.val) (hm : a.val.length < Usize.max)
    (hcap : 2 * (a.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    growth_certificate.transpose_column a x columns column ⦃ result =>
      match result with
      | .None => False
      | .Some q => absQ q = columnDot a x column.val ∧ QWF q ∧
          qLimbs q ≤ a.val.length * (2 * B + 1) ⦄ := by
  have hlength := hshape.1
  unfold growth_certificate.transpose_column
  have heq : Slice.len a = Slice.len x :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hshape.1)
  have hnotge : ¬ column ≥ columns := by simpa using Nat.not_le.mpr hcol
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnotge]
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzwf, hzlimbs⟩
  unfold growth_certificate.transpose_column_loop
  apply loop.spec_decr_nat
    (measure := fun (s : num.Q × Std.Usize) => a.val.length - s.2.val)
    (inv := fun (s : num.Q × Std.Usize) =>
      s.2.val ≤ a.val.length ∧ QWF s.1 ∧
      absQ s.1 = columnPrefix a x column.val s.2.val ∧
      qLimbs s.1 ≤ s.2.val * (2 * B + 1))
  · rintro ⟨total, i⟩ ⟨hile, hwf, hvalue, hsize⟩
    unfold growth_certificate.transpose_column_loop.body
    dsimp only at *
    by_cases hlt : i < Slice.len a
    · rw [ite_eq_left hlt]
      have hia : i.val < a.val.length := by simpa [Slice.len] using hlt
      have hix : i.val < x.val.length := by omega
      have hrowlen := hshape.2 _ (List.getElem_mem hia)
      have hicol : column.val < (a.val[i.val]'hia).val.length := by omega
      have hrowwf := ha _ (List.getElem_mem hia)
      have hcell := hrowwf ((a.val[i.val]'hia).val[column.val]'hicol)
        (by simp [alloc.vec.Vec.deref])
      have hxi := hx _ (List.getElem_mem hix)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec a i (by simpa [Slice.length] using hia))]
      simp only [ok_bind]
      have hrow : alloc.vec.Vec.len (a.val[i.val]'hia) = columns :=
        UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hrowlen)
      simp only [hrow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (a.val[i.val]'hia) column
        (by simpa [alloc.vec.Vec.length] using hicol))]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec x i (by simpa [Slice.length] using hix))]
      simp only [ok_bind]
      apply WP.spec_bind (q_mul_spec _ _ hcell.1 hxi.1 (by omega))
      intro product ⟨hproduct, hproductwf, hproductlimbs⟩
      have himul : i.val * (2 * B + 1) ≤ a.val.length * (2 * B + 1) :=
        Nat.mul_le_mul_right _ hile
      apply WP.spec_bind (q_add_spec total product hwf hproductwf (by omega))
      intro next ⟨hnext, hnextwf, hnextlimbs⟩
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, hnextwf, ?_, ?_⟩, by omega⟩
      · have hentry : absQ ((rowAt a i.val).val.getD column.val .Zero) *
              absQ (x.val.getD i.val .Zero) =
            absQ ((a.val[i.val]'hia).val[column.val]'hicol) * absQ (x.val[i.val]'hix) := by
          simp [rowAt, alloc.vec.Vec.deref, hia, hicol, hix]
        rw [hi1v, columnPrefix, Finset.sum_range_succ, hentry]
        simpa only [columnPrefix] using
          hnext.trans (congrArg₂ (· + ·) hvalue hproduct)
      · rw [hi1v, Nat.add_mul, Nat.one_mul]
        omega
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = a.val.length := by
        have : ¬ i.val < a.val.length := by simpa [Slice.len] using hlt
        omega
      exact ⟨by simpa [columnDot, hieq] using hvalue, hwf, by simpa [hieq] using hsize⟩
  · simpa [columnPrefix] using (show 0 ≤ a.val.length ∧ QWF z ∧ absQ z = 0 ∧ qLimbs z ≤ 0 from
      ⟨Nat.zero_le _, hzwf, hz, by omega⟩)

theorem transpose_vector_spec (a : Slice (alloc.vec.Vec num.Q)) (x : Slice num.Q)
    (columns : Std.Usize) (B : Nat) (hshape : MatrixShape a x.val.length columns.val)
    (ha : MatrixWF a B) (hx : SliceWF x B)
    (hm : a.val.length < Usize.max) (hn : columns.val < Usize.max)
    (hcap : 2 * (a.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    growth_certificate.transpose_vector a x columns ⦃ result =>
      match result with
      | .None => False
      | .Some out => VectorResult out columns.val (columnDot a x)
          (a.val.length * (2 * B + 1)) ⦄ := by
  unfold growth_certificate.transpose_vector
  have heq : Slice.len a = Slice.len x :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hshape.1)
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold growth_certificate.transpose_vector_loop
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec num.Q × Std.Usize) => columns.val - s.2.val)
    (inv := fun (s : alloc.vec.Vec num.Q × Std.Usize) => s.2.val ≤ columns.val ∧
      VectorResult s.1 s.2.val (columnDot a x) (a.val.length * (2 * B + 1)))
  · rintro ⟨out, i⟩ ⟨hile, hout⟩
    unfold growth_certificate.transpose_vector_loop.body
    dsimp only at *
    by_cases hlt : i < columns
    · rw [ite_eq_left hlt]
      have hi : i.val < columns.val := by simpa using hlt
      apply WP.spec_bind (transpose_column_spec a x columns i B hshape ha hx hi hm hcap)
      intro result hresult
      cases result with
      | None => exact False.elim hresult
      | Some value =>
        dsimp only
        have hlen := hout.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec out value (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi1v]
        exact vectorResult_append out next value i.val _ _ hout hnext
          hresult.2.1 hresult.2.2 hresult.1
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = columns.val := by
        have : ¬ i.val < columns.val := by simpa using hlt
        omega
      simpa [hieq] using hout
  · exact ⟨by simp, by simpa using vectorResult_empty (columnDot a x) _⟩

end SemArb.Realization.GrowthLinear
