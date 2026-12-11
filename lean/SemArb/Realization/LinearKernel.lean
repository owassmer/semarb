import SemArb.Realization.Numbers
import SemArb.World.LinearCertificates

/-!
# Exact linear-algebra refinement

Refinement of the extracted rational operations used by the certificate kernel.
The resource hypotheses bound machine indices and rational limb growth; the
postconditions describe the rational calculation, independently of its encoding.
-/

set_option autoImplicit false

namespace SemArb.Realization.LinearKernel

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers

def SliceWF (a : Slice num.Q) (B : Nat) : Prop :=
  ∀ q ∈ a.val, QWF q ∧ qLimbs q ≤ B

def dotPrefix (a b : List num.Q) (n : Nat) : ℚ :=
  ∑ j ∈ Finset.range n, absQ (a.getD j .Zero) * absQ (b.getD j .Zero)

def dot (a b : Slice num.Q) : ℚ := dotPrefix a.val b.val a.val.length

theorem dot_q_spec (a b : Slice num.Q) (B : Nat)
    (ha : SliceWF a B) (hb : SliceWF b B)
    (hlen : a.val.length = b.val.length)
    (hindex : a.val.length < Usize.max)
    (hcap : 2 * (a.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    certificate.dot_q a b ⦃ res =>
      match res with
      | .None => False
      | .Some q => absQ q = dot a b ∧ QWF q ∧
          qLimbs q ≤ a.val.length * (2 * B + 1) ⦄ := by
  unfold certificate.dot_q
  have heq : Slice.len a = Slice.len b := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlen
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzwf, hzlimbs⟩
  apply WP.spec_bind (Pₘ := fun q => absQ q = dot a b ∧ QWF q ∧
      qLimbs q ≤ a.val.length * (2 * B + 1))
  · unfold certificate.dot_q_loop
    apply loop.spec_decr_nat
      (measure := fun (s : num.Q × Std.Usize) => a.val.length - s.2.val)
      (inv := fun (s : num.Q × Std.Usize) =>
        s.2.val ≤ a.val.length ∧ QWF s.1 ∧
        absQ s.1 = dotPrefix a.val b.val s.2.val ∧
        qLimbs s.1 ≤ s.2.val * (2 * B + 1))
    · rintro ⟨acc, i⟩ ⟨hile, hwf, hvalue, hsize⟩
      unfold certificate.dot_q_loop.body
      dsimp only at *
      by_cases hlt : i < Slice.len a
      · rw [ite_eq_left hlt]
        have hia : i.val < a.val.length := by simpa [Slice.len] using hlt
        have hib : i.val < b.val.length := by omega
        have hai := ha (a.val[i.val]'hia) (List.getElem_mem hia)
        have hbi := hb (b.val[i.val]'hib) (List.getElem_mem hib)
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec a i (by simpa [Slice.length] using hia))]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec b i (by simpa [Slice.length] using hib))]
        simp only [ok_bind]
        apply WP.spec_bind (q_mul_spec _ _ hai.1 hbi.1 (by omega))
        intro product ⟨hproduct, hproductwf, hproductlimbs⟩
        have himul : i.val * (2 * B + 1) ≤ a.val.length * (2 * B + 1) :=
          Nat.mul_le_mul_right _ hile
        apply WP.spec_bind (q_add_spec acc product hwf hproductwf (by omega))
        intro next ⟨hnext, hnextwf, hnextlimbs⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hnextwf, ?_, ?_⟩, by omega⟩
        · rw [hi1v, dotPrefix, Finset.sum_range_succ]
          rw [List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hib]
          simpa only [dotPrefix] using hnext.trans (congrArg₂ (· + ·) hvalue hproduct)
        · rw [hi1v, Nat.add_mul, Nat.one_mul]
          omega
      · rw [ite_eq_right hlt, spec_ok]
        have hieq : i.val = a.val.length := by
          have : ¬i.val < a.val.length := by simpa [Slice.len] using hlt
          omega
        exact ⟨by simpa [dot, hieq] using hvalue, hwf, by simpa [hieq] using hsize⟩
    · simpa [dotPrefix] using (show 0 ≤ a.val.length ∧ QWF z ∧ absQ z = 0 ∧ qLimbs z ≤ 0 from
        ⟨Nat.zero_le _, hzwf, hz, by omega⟩)
  · intro q hq
    simpa only [spec_ok] using hq

def Nonnegative (a : Slice num.Q) : Prop :=
  ∀ j, j < a.val.length → 0 ≤ absQ (a.val.getD j .Zero)

def BoolVerdict (verdict : certificate.Verdict Bool) (claim : Prop) : Prop :=
  match verdict with
  | .Established checked => checked = true ∧ claim
  | .Refuted _ _ _ | .Rejected _ => ¬claim

theorem BoolVerdict.established_iff {verdict : certificate.Verdict Bool} {claim : Prop}
    (h : BoolVerdict verdict claim) : verdict = .Established true ↔ claim := by
  cases verdict with
  | Established checked => obtain ⟨rfl, hc⟩ := h; simp [hc]
  | Refuted kind loc violation => simp [BoolVerdict] at h; simp [h]
  | Rejected reason => simp [BoolVerdict] at h; simp [h]

/-- Acceptance is equivalent to componentwise nonnegativity, including the empty vector. -/
theorem check_lp_primal_nonneg_spec (a : Slice num.Q) (B : Nat)
    (ha : SliceWF a B) (hlen : a.val.length < Usize.max) :
    certificate.check_lp_primal_nonneg a ⦃ verdict =>
      BoolVerdict verdict (Nonnegative a) ⦄ := by
  unfold certificate.check_lp_primal_nonneg certificate.check_lp_primal_nonneg_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => a.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ a.val.length ∧
      ∀ j, j < i.val → 0 ≤ absQ (a.val.getD j .Zero))
  · intro i ⟨hile, hprev⟩
    unfold certificate.check_lp_primal_nonneg_loop.body
    by_cases hlt : i < Slice.len a
    · rw [ite_eq_left hlt]
      have hi : i.val < a.val.length := by simpa [Slice.len] using hlt
      have hwf := (ha _ (List.getElem_mem hi)).1
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec a i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec _ hwf)
      intro negative hnegative
      by_cases hneg : negative = true
      · rw [ite_eq_left hneg]
        simp only [certificate.idx_loc, ok_bind]
        apply WP.spec_bind (q_neg_spec _ hwf)
        intro violation _
        rw [spec_ok]
        change ¬ Nonnegative a
        intro h
        have hn := h i.val hi
        rw [List.getD_eq_getElem _ _ hi] at hn
        have hn' := hnegative.mp hneg
        linarith
      · rw [ite_eq_right hneg]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprev j hji
        · have hjeq : j = i.val := by omega
          subst j
          rw [List.getD_eq_getElem _ _ hi]
          exact le_of_not_gt (fun hn => hneg (hnegative.mpr hn))
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = a.val.length := by
        have : ¬ i.val < a.val.length := by simpa [Slice.len] using hlt
        omega
      refine ⟨rfl, ?_⟩
      intro j hj
      exact hprev j (by omega)
  · simp

def MatrixShape (a : Slice (alloc.vec.Vec num.Q)) (m n : Nat) : Prop :=
  a.val.length = m ∧ ∀ row ∈ a.val, row.val.length = n

def MatrixWF (a : Slice (alloc.vec.Vec num.Q)) (B : Nat) : Prop :=
  ∀ row ∈ a.val, SliceWF (alloc.vec.Vec.deref row) B

theorem validate_lp_dims_valid (a : Slice (alloc.vec.Vec num.Q)) (b c : Slice num.Q)
    (hshape : MatrixShape a b.val.length c.val.length)
    (hlen : a.val.length < Usize.max) :
    certificate.validate_lp_dims a b c ⦃ verdict => verdict = .Ok true ⦄ := by
  have hlength := hshape.1
  unfold certificate.validate_lp_dims
  have heq : Slice.len a = Slice.len b :=
    UScalar.eq_of_val_eq (by simpa [Slice.len] using hshape.1)
  simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold certificate.validate_lp_dims_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => a.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ a.val.length)
  · intro i hile
    unfold certificate.validate_lp_dims_loop.body
    by_cases hlt : i < Slice.len b
    · rw [ite_eq_left hlt]
      have hi : i.val < a.val.length := by
        have : i.val < b.val.length := by simpa [Slice.len] using hlt
        omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec a i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      have hrow : alloc.vec.Vec.len (a.val[i.val]'hi) = Slice.len c :=
        UScalar.eq_of_val_eq (by
          simpa [alloc.vec.Vec.len, Slice.len] using hshape.2 _ (List.getElem_mem hi))
      simp only [hrow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      exact ⟨by omega, by omega⟩
    · simp [hlt]
  · simp

def rowAt (a : Slice (alloc.vec.Vec num.Q)) (i : Nat) : Slice num.Q :=
  alloc.vec.Vec.deref (a.val.getD i (alloc.vec.Vec.new num.Q))

def RowEquations (a : Slice (alloc.vec.Vec num.Q)) (b x : Slice num.Q) : Prop :=
  ∀ i, i < b.val.length → dot (rowAt a i) x = absQ (b.val.getD i .Zero)

theorem check_lp_primal_eq_spec (a : Slice (alloc.vec.Vec num.Q))
    (b x : Slice num.Q) (B : Nat)
    (hshape : MatrixShape a b.val.length x.val.length)
    (ha : MatrixWF a B) (hb : SliceWF b B) (hx : SliceWF x B)
    (hm : a.val.length < Usize.max) (hn : x.val.length < Usize.max)
    (hcap : 2 * (x.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    certificate.check_lp_primal_eq a b x ⦃ verdict =>
      BoolVerdict verdict (RowEquations a b x) ⦄ := by
  have hlength := hshape.1
  unfold certificate.check_lp_primal_eq certificate.check_lp_primal_eq_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => b.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ b.val.length ∧
      ∀ j, j < i.val → dot (rowAt a j) x = absQ (b.val.getD j .Zero))
  · intro i ⟨hile, hprev⟩
    unfold certificate.check_lp_primal_eq_loop.body
    by_cases hlt : i < Slice.len b
    · rw [ite_eq_left hlt]
      have hib : i.val < b.val.length := by simpa [Slice.len] using hlt
      have hia : i.val < a.val.length := by omega
      have hrow := hshape.2 _ (List.getElem_mem hia)
      have hrowwf := ha _ (List.getElem_mem hia)
      have hrowlen : (alloc.vec.Vec.deref (a.val[i.val]'hia)).val.length = x.val.length := by
        simpa [alloc.vec.Vec.deref] using hrow
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec a i (by simpa [Slice.length] using hia))]
      simp only [ok_bind]
      apply WP.spec_bind (dot_q_spec (alloc.vec.Vec.deref (a.val[i.val]'hia)) x B
        hrowwf hx hrowlen (by omega) (by simpa [hrowlen] using hcap))
      intro result hresult
      cases result with
      | None => exact False.elim hresult
      | Some value =>
        obtain ⟨hvalue, hvaluewf, hvaluelimbs⟩ := hresult
        dsimp only
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec b i (by simpa [Slice.length] using hib))]
        simp only [ok_bind]
        have hbi := hb _ (List.getElem_mem hib)
        apply WP.spec_bind (q_sub_spec value _ hvaluewf hbi.1 (by rw [hrowlen] at hvaluelimbs; omega))
        intro diff ⟨hdiff, hdiffwf, _⟩
        apply WP.spec_bind (q_is_zero_spec diff hdiffwf)
        intro equal hequal
        have hsem : absQ diff = dot (rowAt a i.val) x - absQ (b.val.getD i.val .Zero) := by
          rw [rowAt, List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hib]
          simpa [hvalue] using hdiff
        by_cases heq : equal = true
        · rw [ite_eq_left heq]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
          intro i1 hi1
          have hi1v : i1.val = i.val + 1 := by simpa using hi1
          rw [spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro j hj
          by_cases hji : j < i.val
          · exact hprev j hji
          · have hjeq : j = i.val := by omega
            subst j
            have hzero := hequal.mp heq
            linarith
        · rw [ite_eq_right heq]
          simp only [certificate.idx_loc, ok_bind]
          apply WP.spec_bind (q_abs_spec diff hdiffwf)
          intro violation _
          rw [spec_ok]
          change ¬ RowEquations a b x
          intro hrows
          have hzero : absQ diff = 0 := by rw [hsem, hrows i.val hib]; ring
          exact heq (hequal.mpr hzero)
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = b.val.length := by
        have : ¬ i.val < b.val.length := by simpa [Slice.len] using hlt
        omega
      refine ⟨rfl, ?_⟩
      intro j hj
      exact hprev j (by omega)
  · simp

def columnPrefix (a : Slice (alloc.vec.Vec num.Q)) (y : Slice num.Q)
    (col n : Nat) : ℚ :=
  ∑ r ∈ Finset.range n,
    absQ ((rowAt a r).val.getD col .Zero) * absQ (y.val.getD r .Zero)

def columnDot (a : Slice (alloc.vec.Vec num.Q)) (y : Slice num.Q) (col : Nat) : ℚ :=
  columnPrefix a y col a.val.length

theorem col_dot_dual_spec (a : Slice (alloc.vec.Vec num.Q))
    (col : Std.Usize) (y : Slice num.Q) (width B : Nat)
    (hshape : MatrixShape a y.val.length width)
    (ha : MatrixWF a B) (hy : SliceWF y B)
    (hcol : col.val < width) (hm : a.val.length < Usize.max)
    (hcap : 2 * (a.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    certificate.col_dot_dual a col y ⦃ value =>
      absQ value = columnDot a y col.val ∧ QWF value ∧
      qLimbs value ≤ a.val.length * (2 * B + 1) ⦄ := by
  have hlength := hshape.1
  unfold certificate.col_dot_dual
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzwf, hzlimbs⟩
  unfold certificate.col_dot_dual_loop
  apply loop.spec_decr_nat
    (measure := fun (s : num.Q × Std.Usize) => a.val.length - s.2.val)
    (inv := fun (s : num.Q × Std.Usize) =>
      s.2.val ≤ a.val.length ∧ QWF s.1 ∧
      absQ s.1 = columnPrefix a y col.val s.2.val ∧
      qLimbs s.1 ≤ s.2.val * (2 * B + 1))
  · rintro ⟨acc, i⟩ ⟨hile, hwf, hvalue, hsize⟩
    unfold certificate.col_dot_dual_loop.body
    dsimp only at *
    by_cases hlt : i < Slice.len a
    · rw [ite_eq_left hlt]
      have hia : i.val < a.val.length := by simpa [Slice.len] using hlt
      have hiy : i.val < y.val.length := by omega
      have hrowlen := hshape.2 _ (List.getElem_mem hia)
      have hicol : col.val < (a.val[i.val]'hia).val.length := by omega
      have hrowwf := ha _ (List.getElem_mem hia)
      have hcell := hrowwf ((a.val[i.val]'hia).val[col.val]'hicol)
        (by simp [alloc.vec.Vec.deref])
      have hyi := hy _ (List.getElem_mem hiy)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec a i (by simpa [Slice.length] using hia))]
      simp only [ok_bind, alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (a.val[i.val]'hia) col
        (by simpa [alloc.vec.Vec.length] using hicol))]
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec y i (by simpa [Slice.length] using hiy))]
      simp only [ok_bind]
      apply WP.spec_bind (q_mul_spec _ _ hcell.1 hyi.1 (by omega))
      intro product ⟨hproduct, hproductwf, hproductlimbs⟩
      have himul : i.val * (2 * B + 1) ≤ a.val.length * (2 * B + 1) :=
        Nat.mul_le_mul_right _ hile
      apply WP.spec_bind (q_add_spec acc product hwf hproductwf (by omega))
      intro next ⟨hnext, hnextwf, hnextlimbs⟩
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, hnextwf, ?_, ?_⟩, by omega⟩
      · have hentry : absQ ((rowAt a i.val).val.getD col.val .Zero) *
              absQ (y.val.getD i.val .Zero) =
            absQ ((a.val[i.val]'hia).val[col.val]'hicol) * absQ (y.val[i.val]'hiy) := by
          simp [rowAt, alloc.vec.Vec.deref, hia, hicol, hiy]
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

theorem gt_q_spec (a b : num.Q) (ha : QWF a) (hb : QWF b)
    (hcap : qLimbs a + qLimbs b < Usize.max) :
    certificate.gt_q a b ⦃ greater => greater = true ↔ absQ b < absQ a ⦄ := by
  unfold certificate.gt_q
  apply WP.spec_bind (q_compare_spec a b ha hb hcap)
  intro c hc
  cases c <;> simp only [cmpRel] at hc <;> simp only [spec_ok, true_iff, Bool.false_eq_true, false_iff]
  · linarith
  · linarith
  · exact hc

def DualFeasible (a : Slice (alloc.vec.Vec num.Q)) (c y : Slice num.Q) : Prop :=
  ∀ j, j < c.val.length → columnDot a y j ≤ absQ (c.val.getD j .Zero)

theorem check_lp_dual_feasible_spec (a : Slice (alloc.vec.Vec num.Q))
    (c y : Slice num.Q) (B : Nat)
    (hshape : MatrixShape a y.val.length c.val.length)
    (ha : MatrixWF a B) (hc : SliceWF c B) (hy : SliceWF y B)
    (hm : a.val.length < Usize.max) (hn : c.val.length < Usize.max)
    (hcap : 2 * (a.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max) :
    certificate.check_lp_dual_feasible a c y ⦃ verdict =>
      BoolVerdict verdict (DualFeasible a c y) ⦄ := by
  unfold certificate.check_lp_dual_feasible certificate.check_lp_dual_feasible_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => c.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ c.val.length ∧
      ∀ j, j < i.val → columnDot a y j ≤ absQ (c.val.getD j .Zero))
  · intro i ⟨hile, hprev⟩
    unfold certificate.check_lp_dual_feasible_loop.body
    by_cases hlt : i < Slice.len c
    · rw [ite_eq_left hlt]
      have hi : i.val < c.val.length := by simpa [Slice.len] using hlt
      apply WP.spec_bind (col_dot_dual_spec a i y c.val.length B hshape ha hy hi hm hcap)
      intro value ⟨hvalue, hvaluewf, hvaluelimbs⟩
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec c i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      have hci := hc _ (List.getElem_mem hi)
      apply WP.spec_bind (gt_q_spec value _ hvaluewf hci.1 (by omega))
      intro greater hgreater
      have hsem : greater = true ↔ absQ (c.val.getD i.val .Zero) < columnDot a y i.val := by
        rw [List.getD_eq_getElem _ _ hi, ← hvalue]
        exact hgreater
      by_cases hgt : greater = true
      · rw [ite_eq_left hgt]
        simp only [certificate.idx_loc, ok_bind]
        apply WP.spec_bind (q_sub_spec value _ hvaluewf hci.1 (by omega))
        intro violation _
        rw [spec_ok]
        change ¬ DualFeasible a c y
        intro hdual
        exact not_lt_of_ge (hdual i.val hi) (hsem.mp hgt)
      · rw [ite_eq_right hgt]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprev j hji
        · have hjeq : j = i.val := by omega
          subst j
          exact le_of_not_gt (fun hn => hgt (hsem.mpr hn))
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = c.val.length := by
        have : ¬ i.val < c.val.length := by simpa [Slice.len] using hlt
        omega
      refine ⟨rfl, ?_⟩
      intro j hj
      exact hprev j (by omega)
  · simp

def absVector (a : Slice num.Q) (n : Nat) : Fin n → ℚ :=
  fun j => absQ (a.val.getD j.val .Zero)

def absMatrix (a : Slice (alloc.vec.Vec num.Q)) (m n : Nat) : Fin m → Fin n → ℚ :=
  fun i j => absQ ((rowAt a i.val).val.getD j.val .Zero)

theorem dot_fin (a b : Slice num.Q) (n : Nat) (hlen : a.val.length = n) :
    dot a b = SemArb.World.LinearCertificates.dot (absVector a n) (absVector b n) := by
  simp only [dot, dotPrefix, SemArb.World.LinearCertificates.dot, absVector]
  rw [hlen]
  exact (Fin.sum_univ_eq_sum_range
    (fun j => absQ (a.val.getD j .Zero) * absQ (b.val.getD j .Zero)) n).symm

theorem columnDot_fin (a : Slice (alloc.vec.Vec num.Q)) (y : Slice num.Q)
    (m n : Nat) (j : Fin n) (hlen : a.val.length = m) :
    columnDot a y j.val = SemArb.World.LinearCertificates.columnValue
      (absMatrix a m n) (absVector y m) j := by
  simp only [columnDot, columnPrefix, SemArb.World.LinearCertificates.columnValue,
    absMatrix, absVector]
  rw [hlen]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => absQ ((rowAt a i).val.getD j.val .Zero) * absQ (y.val.getD i .Zero)) m).symm

theorem primal_fin (a : Slice (alloc.vec.Vec num.Q)) (b x : Slice num.Q)
    (hshape : MatrixShape a b.val.length x.val.length)
    (h : Nonnegative x ∧ RowEquations a b x) :
    SemArb.World.LinearCertificates.PrimalFeasible
      (absMatrix a b.val.length x.val.length)
      (absVector b b.val.length) (absVector x x.val.length) := by
  refine ⟨fun j => h.1 j.val j.isLt, ?_⟩
  intro i
  have hi : i.val < a.val.length := by have := hshape.1; omega
  have hrowlen : (rowAt a i.val).val.length = x.val.length := by
    simpa [rowAt, hi, alloc.vec.Vec.deref] using hshape.2 _ (List.getElem_mem hi)
  have heq := h.2 i.val i.isLt
  rw [dot_fin (rowAt a i.val) x x.val.length hrowlen] at heq
  exact heq

theorem dual_fin (a : Slice (alloc.vec.Vec num.Q)) (c y : Slice num.Q)
    (hshape : MatrixShape a y.val.length c.val.length) (h : DualFeasible a c y) :
    SemArb.World.LinearCertificates.DualFeasible
      (absMatrix a y.val.length c.val.length)
      (absVector c c.val.length) (absVector y y.val.length) := by
  intro j
  have hj := h j.val j.isLt
  rw [columnDot_fin a y y.val.length c.val.length j hshape.1] at hj
  exact hj

end SemArb.Realization.LinearKernel
