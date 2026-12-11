import SemArb.Realization.GrowthLinear

/-! Exact after-cost cash normalization used by the executable portfolio certificate. -/

set_option autoImplicit false

namespace SemArb.Realization.GrowthCash

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel SemArb.Realization.GrowthLinear

def normalizedCash (cash cost : Slice num.Q) (bankroll : num.PosQ) (i : Nat) : ℚ :=
  (absQ (cash.val.getD i .Zero) - absQ (cost.val.getD i .Zero)) / absPosQ bankroll

theorem after_cost_row_spec (cash cost : Slice num.Q) (bankroll : num.PosQ)
    (columns : Std.Usize) (B : Nat)
    (hc : SliceWF cash B) (hf : SliceWF cost B) (hw : PosQWF bankroll)
    (hlw : posQLimbs bankroll ≤ B)
    (hclen : cash.val.length = columns.val) (hflen : cost.val.length = columns.val)
    (hlen : columns.val < Usize.max) (hcap : 8 * B + 16 < Usize.max) :
    growth_certificate.after_cost_row cash cost bankroll columns ⦃ result =>
      match result with
      | .None => False
      | .Some row => VectorResult row columns.val (normalizedCash cash cost bankroll) (3 * B + 1) ⦄ := by
  unfold growth_certificate.after_cost_row
  have hceq : Slice.len cash = columns := UScalar.eq_of_val_eq (by simpa [Slice.len] using hclen)
  have hfeq : Slice.len cost = columns := UScalar.eq_of_val_eq (by simpa [Slice.len] using hflen)
  simp only [hceq, hfeq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (Pₘ := fun row => VectorResult row columns.val
    (normalizedCash cash cost bankroll) (3 * B + 1))
  · unfold growth_certificate.after_cost_row_loop
    apply loop.spec_decr_nat
      (measure := fun (s : alloc.vec.Vec num.Q × Std.Usize) => columns.val - s.2.val)
      (inv := fun (s : alloc.vec.Vec num.Q × Std.Usize) => s.2.val ≤ columns.val ∧
        VectorResult s.1 s.2.val (normalizedCash cash cost bankroll) (3 * B + 1))
    · rintro ⟨out, i⟩ ⟨hile, hout⟩
      unfold growth_certificate.after_cost_row_loop.body
      dsimp only at *
      by_cases hlt : i < columns
      · rw [ite_eq_left hlt]
        have hi : i.val < columns.val := by simpa using hlt
        have hic : i.val < cash.val.length := by omega
        have hif : i.val < cost.val.length := by omega
        have hci := hc _ (List.getElem_mem hic)
        have hfi := hf _ (List.getElem_mem hif)
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec cash i (by simpa [Slice.length] using hic))]
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec cost i (by simpa [Slice.length] using hif))]
        simp only [ok_bind]
        apply WP.spec_bind (q_sub_spec _ _ hci.1 hfi.1 (by omega))
        intro net ⟨hnet, hnetwf, hnetlimbs⟩
        apply WP.spec_bind (q_over_spec net .Pos bankroll hnetwf hw (by omega))
        intro value ⟨hvalue, hvaluewf, hvaluelimbs⟩
        have houtlen := hout.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec out value (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hi1v]
        apply vectorResult_append out next value i.val _ _ hout hnext hvaluewf (by omega)
        rw [normalizedCash, List.getD_eq_getElem _ _ hic, List.getD_eq_getElem _ _ hif]
        simpa [absSignQ, hnet] using hvalue
      · rw [ite_eq_right hlt, spec_ok]
        have hieq : i.val = columns.val := by
          have : ¬ i.val < columns.val := by simpa using hlt
          omega
        simpa [hieq] using hout
    · exact ⟨by simp, by simpa using vectorResult_empty (normalizedCash cash cost bankroll) _⟩
  · intro row hrow
    simpa only [spec_ok] using hrow

theorem negate_vector_spec (x : Slice num.Q) (B : Nat)
    (hx : SliceWF x B) (hlen : x.val.length < Usize.max) :
    growth_certificate.negate_vector x ⦃ out =>
      VectorResult out x.val.length (fun i => -absQ (x.val.getD i .Zero)) B ⦄ := by
  unfold growth_certificate.negate_vector growth_certificate.negate_vector_loop
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec num.Q × Std.Usize) => x.val.length - s.2.val)
    (inv := fun (s : alloc.vec.Vec num.Q × Std.Usize) => s.2.val ≤ x.val.length ∧
      VectorResult s.1 s.2.val (fun i => -absQ (x.val.getD i .Zero)) B)
  · rintro ⟨out, i⟩ ⟨hile, hout⟩
    unfold growth_certificate.negate_vector_loop.body
    dsimp only at *
    by_cases hlt : i < Slice.len x
    · rw [ite_eq_left hlt]
      have hi : i.val < x.val.length := by simpa [Slice.len] using hlt
      have hxi := hx _ (List.getElem_mem hi)
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec x i (by simpa [Slice.length] using hi))]
      simp only [ok_bind]
      apply WP.spec_bind (q_neg_spec _ hxi.1)
      intro value ⟨hvalue, hvaluewf, hvaluelimbs⟩
      have houtlen := hout.1
      apply WP.spec_bind (alloc.vec.Vec.push_spec out value (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro i1 hi1
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi1v]
      apply vectorResult_append out next value i.val _ _ hout hnext hvaluewf (by omega)
      simpa only [List.getD_eq_getElem _ _ hi] using hvalue
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = x.val.length := by
        have : ¬ i.val < x.val.length := by simpa [Slice.len] using hlt
        omega
      simpa [hieq] using hout
  · exact ⟨by simp, by simpa using vectorResult_empty (fun i => -absQ (x.val.getD i .Zero)) _⟩

def MatrixResult (out : alloc.vec.Vec (alloc.vec.Vec num.Q)) (m n : Nat)
    (f : Nat → Nat → ℚ) (B : Nat) : Prop :=
  out.val.length = m ∧ ∀ i, i < m →
    VectorResult (out.val.getD i (alloc.vec.Vec.new num.Q)) n (f i) B

theorem matrixResult_empty (n B : Nat) (f : Nat → Nat → ℚ) :
    MatrixResult (alloc.vec.Vec.new (alloc.vec.Vec num.Q)) 0 n f B := by
  simp [MatrixResult]

theorem matrixResult_append (out next : alloc.vec.Vec (alloc.vec.Vec num.Q))
    (row : alloc.vec.Vec num.Q) (m n B : Nat) (f : Nat → Nat → ℚ)
    (h : MatrixResult out m n f B) (hnext : next.val = out.val ++ [row])
    (hrow : VectorResult row n (f m) B) : MatrixResult next (m + 1) n f B := by
  have hlen := h.1
  refine ⟨by simp [hnext, hlen], ?_⟩
  intro i hi
  rw [hnext]
  by_cases him : i < m
  · rw [List.getD_append _ _ _ _ (by omega)]
    exact h.2 i him
  · have hieq : i = m := by omega
    subst i
    rw [List.getD_append_right _ _ _ _ (by omega), hlen]
    simpa using hrow

structure CashShape (problem : growth_certificate.GrowthProblem) (columns : Std.Usize) : Prop where
  nonempty : 0 < problem.base_cash.val.length
  fixed : problem.fixed_cost.val.length = problem.base_cash.val.length
  flows : problem.cash_flow.val.length = problem.base_cash.val.length
  costs : problem.unit_cost.val.length = problem.base_cash.val.length
  continuation : problem.continuation.val.length = problem.base_cash.val.length
  flowRows : ∀ row ∈ problem.cash_flow.val, row.val.length = columns.val
  costRows : ∀ row ∈ problem.unit_cost.val, row.val.length = columns.val

structure CashWF (problem : growth_certificate.GrowthProblem) (B : Nat) : Prop where
  bankroll : PosQWF problem.bankroll
  bankrollSize : posQLimbs problem.bankroll ≤ B
  base : SliceWF (alloc.vec.Vec.deref problem.base_cash) B
  fixed : SliceWF (alloc.vec.Vec.deref problem.fixed_cost) B
  flows : MatrixWF (alloc.vec.Vec.deref problem.cash_flow) B
  costs : MatrixWF (alloc.vec.Vec.deref problem.unit_cost) B

def baseValue (problem : growth_certificate.GrowthProblem) : Nat → ℚ :=
  normalizedCash (alloc.vec.Vec.deref problem.base_cash)
    (alloc.vec.Vec.deref problem.fixed_cost) problem.bankroll

def exposureValue (problem : growth_certificate.GrowthProblem) (i : Nat) : Nat → ℚ :=
  normalizedCash (rowAt (alloc.vec.Vec.deref problem.cash_flow) i)
    (rowAt (alloc.vec.Vec.deref problem.unit_cost) i) problem.bankroll

theorem after_cost_affine_spec (problem : growth_certificate.GrowthProblem)
    (columns : Std.Usize) (B : Nat) (hshape : CashShape problem columns) (hwf : CashWF problem B)
    (hm : problem.base_cash.val.length < Usize.max) (hn : columns.val < Usize.max)
    (hcap : 8 * B + 16 < Usize.max) :
    growth_certificate.after_cost_affine problem columns ⦃ result =>
      match result with
      | .None => False
      | .Some result =>
        VectorResult result.1 problem.base_cash.val.length (baseValue problem) (3 * B + 1) ∧
        MatrixResult result.2 problem.base_cash.val.length columns.val (exposureValue problem) (3 * B + 1) ⦄ := by
  have hfixed := hshape.fixed
  have hflows := hshape.flows
  have hcosts := hshape.costs
  have hnonzero : alloc.vec.Vec.len problem.base_cash ≠ 0#usize := by
    intro h
    have hv : problem.base_cash.val.length = 0 := by
      simpa [alloc.vec.Vec.len] using congrArg UScalar.val h
    exact (Nat.ne_of_gt hshape.nonempty) hv
  have hfeq : alloc.vec.Vec.len problem.fixed_cost = alloc.vec.Vec.len problem.base_cash :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hshape.fixed)
  have hxeq : alloc.vec.Vec.len problem.cash_flow = alloc.vec.Vec.len problem.base_cash :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hshape.flows)
  have hueq : alloc.vec.Vec.len problem.unit_cost = alloc.vec.Vec.len problem.base_cash :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hshape.costs)
  have hceq : alloc.vec.Vec.len problem.continuation = alloc.vec.Vec.len problem.base_cash :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using hshape.continuation)
  unfold growth_certificate.after_cost_affine
  simp only [hnonzero, ↓reduceIte, hfeq, hxeq, hueq, hceq, bne_self_eq_false, Bool.false_eq_true]
  unfold growth_certificate.after_cost_affine_loop
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec num.Q × alloc.vec.Vec (alloc.vec.Vec num.Q) × Std.Usize) =>
      problem.base_cash.val.length - s.2.2.val)
    (inv := fun (s : alloc.vec.Vec num.Q × alloc.vec.Vec (alloc.vec.Vec num.Q) × Std.Usize) =>
      s.2.2.val ≤ problem.base_cash.val.length ∧
      VectorResult s.1 s.2.2.val (baseValue problem) (3 * B + 1) ∧
      MatrixResult s.2.1 s.2.2.val columns.val (exposureValue problem) (3 * B + 1))
  · rintro ⟨base, exposure, i⟩ ⟨hile, hbase, hexposure⟩
    unfold growth_certificate.after_cost_affine_loop.body
    dsimp only at *
    by_cases hlt : i < alloc.vec.Vec.len problem.base_cash
    · rw [ite_eq_left hlt]
      have hi : i.val < problem.base_cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hif : i.val < problem.fixed_cost.val.length := by omega
      have hix : i.val < problem.cash_flow.val.length := by omega
      have hiu : i.val < problem.unit_cost.val.length := by omega
      have hflowwf := hwf.flows (problem.cash_flow.val[i.val]'hix)
        (by simp [alloc.vec.Vec.deref])
      have hcostwf := hwf.costs (problem.unit_cost.val[i.val]'hiu)
        (by simp [alloc.vec.Vec.deref])
      have hflowlen : (alloc.vec.Vec.deref (problem.cash_flow.val[i.val]'hix)).val.length = columns.val := by
        simpa [alloc.vec.Vec.deref] using hshape.flowRows _ (List.getElem_mem hix)
      have hcostlen : (alloc.vec.Vec.deref (problem.unit_cost.val[i.val]'hiu)).val.length = columns.val := by
        simpa [alloc.vec.Vec.deref] using hshape.costRows _ (List.getElem_mem hiu)
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec problem.cash_flow i
        (by simpa [alloc.vec.Vec.length] using hix))]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec problem.unit_cost i
        (by simpa [alloc.vec.Vec.length] using hiu))]
      simp only [ok_bind]
      apply WP.spec_bind (after_cost_row_spec _ _ problem.bankroll columns B hflowwf hcostwf
        hwf.bankroll hwf.bankrollSize hflowlen hcostlen hn hcap)
      intro row hrow
      cases row with
      | None => exact False.elim hrow
      | Some row =>
        dsimp only
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec problem.base_cash i
          (by simpa [alloc.vec.Vec.length] using hi))]
        rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec problem.fixed_cost i
          (by simpa [alloc.vec.Vec.length] using hif))]
        simp only [ok_bind]
        have hbi := hwf.base (problem.base_cash.val[i.val]'hi)
          (by simp [alloc.vec.Vec.deref])
        have hfi := hwf.fixed (problem.fixed_cost.val[i.val]'hif)
          (by simp [alloc.vec.Vec.deref])
        apply WP.spec_bind (q_sub_spec _ _ hbi.1 hfi.1 (by omega))
        intro net ⟨hnet, hnetwf, hnetlimbs⟩
        have hbankrollSize := hwf.bankrollSize
        apply WP.spec_bind (q_over_spec net .Pos problem.bankroll hnetwf hwf.bankroll (by omega))
        intro value ⟨hvalue, hvaluewf, hvaluelimbs⟩
        have hbaselen := hbase.1
        have hexposurelen := hexposure.1
        apply WP.spec_bind (alloc.vec.Vec.push_spec base value (by omega))
        intro base1 hbase1
        apply WP.spec_bind (alloc.vec.Vec.push_spec exposure row (by omega))
        intro exposure1 hexposure1
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro i1 hi1
        have hi1v : i1.val = i.val + 1 := by simpa using hi1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hi1v]
          apply vectorResult_append base base1 value i.val _ _ hbase hbase1 hvaluewf (by omega)
          simpa [baseValue, normalizedCash, alloc.vec.Vec.deref, hi, hif, absSignQ, hnet] using hvalue
        · rw [hi1v]
          apply matrixResult_append exposure exposure1 row i.val columns.val _ _ hexposure hexposure1
          simpa [exposureValue, rowAt, alloc.vec.Vec.deref, hix, hiu] using hrow
    · rw [ite_eq_right hlt, spec_ok]
      have hieq : i.val = problem.base_cash.val.length := by
        have : ¬ i.val < problem.base_cash.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨by simpa [hieq] using hbase, by simpa [hieq] using hexposure⟩
  · exact ⟨by simp, by simpa using vectorResult_empty (baseValue problem) _,
      by simpa using matrixResult_empty columns.val _ (exposureValue problem)⟩

end SemArb.Realization.GrowthCash
