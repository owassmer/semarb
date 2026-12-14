import SemArb.Realization.Conservation

/-!
# The balance an act is funded from

Refinements of the three extracted functions the funding law reads its balance through
(ACCEPTANCE B2): the debits among postings a statement may not yet reflect, the balance less
those debits, and the lesser of the established balance and the keeper's latest statement.
-/

set_option autoImplicit false

namespace SemArb.Realization.FundingBalance

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers
open SemArb.Realization.Conservation

/-- The debits among signed postings: the negative amounts, summed. -/
def debits (postings : List ℚ) : ℚ := ((postings.filter (fun q => decide (q < 0)))).sum

theorem debits_nil : debits [] = 0 := by simp [debits]

theorem debits_append (xs ys : List ℚ) : debits (xs ++ ys) = debits xs + debits ys := by
  simp [debits, List.filter_append, List.sum_append]

/-- Debits never raise a figure. -/
theorem debits_nonpos (postings : List ℚ) : debits postings ≤ 0 := by
  induction postings with
  | nil => simp [debits]
  | cons q rest ih =>
    unfold debits at ih ⊢
    by_cases h : q < 0
    · have hcons : (List.filter (fun q => decide (q < 0)) (q :: rest)).sum =
          q + (List.filter (fun q => decide (q < 0)) rest).sum := by
        simp [h]
      rw [hcons]
      linarith
    · have hcons : List.filter (fun q => decide (q < 0)) (q :: rest) =
          List.filter (fun q => decide (q < 0)) rest := by
        simp [h]
      rw [hcons]
      exact ih

/-- The extracted loop sums exactly the negative postings, each once, from zero. -/
theorem sum_debits_spec (postings : Slice num.Q) (B : Nat)
    (hwf : ∀ q ∈ postings.val, QWF q) (hresources : SumResources postings B) :
    funding.sum_debits postings ⦃ total =>
      QWF total ∧ absQ total = debits (postings.val.map absQ) ∧
      qLimbs total ≤ postings.val.length * (B + 1) ⦄ := by
  obtain ⟨hlen, hbounds, hcap⟩ := hresources
  unfold funding.sum_debits
  apply WP.spec_bind q_zero_spec
  intro z ⟨hz, hzwf, hzlimbs⟩
  unfold funding.sum_debits_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => postings.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ postings.val.length ∧ QWF st.1 ∧
      absQ st.1 = debits ((postings.val.take st.2.val).map absQ) ∧
      qLimbs st.1 ≤ st.2.val * (B + 1))
  · rintro ⟨total, i⟩ ⟨hile, htwf, ht, htl⟩
    dsimp only at *
    unfold funding.sum_debits_loop.body
    by_cases hi : i < Slice.len postings
    · rw [ite_eq_left hi]
      have hit : i.val < postings.val.length := by simpa [Slice.len] using hi
      have hidx : Slice.index_usize postings i = ok (postings.val[i.val]'hit) :=
        eq_ok_of_spec_eq (Slice.index_usize_spec postings i (by simpa [Slice.length] using hit))
      rw [hidx]; simp only [ok_bind]
      have hw := hwf _ (List.getElem_mem hit)
      have hb := hbounds _ (List.getElem_mem hit)
      have hm : (i.val + 1) * (B + 1) ≤ (postings.val.length + 1) * (B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hid : (i.val + 1) * (B + 1) = i.val * (B + 1) + B + 1 := by ring
      have hstep : debits ((postings.val.take (i.val + 1)).map absQ) =
          debits ((postings.val.take i.val).map absQ) +
            debits [absQ (postings.val[i.val]'hit)] := by
        rw [List.take_succ_eq_append_getElem hit, List.map_append, debits_append]
        simp
      apply WP.spec_bind (q_is_negative_spec (postings.val[i.val]'hit) hw)
      intro negative hnegative
      by_cases hneg : negative = true
      · subst hneg
        simp only [ite_true]
        have hlt : absQ (postings.val[i.val]'hit) < 0 := hnegative.mp rfl
        apply WP.spec_bind (q_add_spec total (postings.val[i.val]'hit) htwf hw (by omega))
        intro next ⟨hn, hnwf, hnl⟩
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, hnwf, ?_, by rw [hjv]; omega⟩, by omega⟩
        rw [hn, ht, hjv, hstep]
        simp [debits, hlt]
      · have hfalse : negative = false := by simpa using hneg
        subst hfalse
        simp only [Bool.false_eq_true, ite_false, ok_bind]
        have hge : ¬ absQ (postings.val[i.val]'hit) < 0 := fun h => by
          have := hnegative.mpr h
          simp at this
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro j hj
        have hjv : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, htwf, ?_, by rw [hjv]; omega⟩, by omega⟩
        rw [ht, hjv, hstep]
        simp [debits, hge]
    · rw [ite_eq_right hi, spec_ok]
      have hieq : i.val = postings.val.length := by
        have : ¬ i.val < postings.val.length := by simpa [Slice.len] using hi
        omega
      exact ⟨htwf, by simpa [hieq] using ht, by simpa [hieq] using htl⟩
  · exact ⟨by simp, hzwf, by simp [hz, debits], by simp [hzlimbs]⟩

/-- A balance less the debits it may not yet reflect: missing where the balance is missing, and
otherwise the balance plus the (non-positive) sum of the negative postings, so never above it. -/
theorem less_debits_spec (balance : opt.Opt num.Q) (postings : Slice num.Q) (B : Nat)
    (hb : ∀ value, balance = opt.Opt.Some value → QWF value)
    (hwf : ∀ q ∈ postings.val, QWF q) (hresources : SumResources postings B)
    (hcap : ∀ value, balance = opt.Opt.Some value →
      2 * (qLimbs value + postings.val.length * (B + 1)) + 4 < Usize.max) :
    funding.less_debits balance postings ⦃ result =>
      match balance, result with
      | opt.Opt.None, opt.Opt.None => True
      | opt.Opt.Some value, opt.Opt.Some left =>
        QWF left ∧ absQ left = absQ value + debits (postings.val.map absQ) ∧
        absQ left ≤ absQ value
      | _, _ => False ⦄ := by
  unfold funding.less_debits
  cases balance with
  | None => simp [spec_ok]
  | Some value =>
    have hv := hb value rfl
    apply WP.spec_bind (sum_debits_spec postings B hwf hresources)
    intro total ⟨htwf, ht, htl⟩
    apply WP.spec_bind (q_add_spec value total hv htwf (by have := hcap value rfl; omega))
    intro left ⟨hl, hlwf, _⟩
    rw [spec_ok]
    refine ⟨hlwf, by rw [hl, ht], ?_⟩
    rw [hl, ht]
    linarith [debits_nonpos (postings.val.map absQ)]

/-- The balance an act is funded from: missing where either figure is missing, and otherwise the
lesser of the established balance and the keeper's latest statement. -/
theorem established_or_lower_spec (established latest : opt.Opt num.Q)
    (he : ∀ held, established = opt.Opt.Some held → QWF held)
    (hl : ∀ stated, latest = opt.Opt.Some stated → QWF stated)
    (hcap : ∀ held stated, established = opt.Opt.Some held → latest = opt.Opt.Some stated →
      qLimbs held + qLimbs stated < Usize.max) :
    funding.established_or_lower established latest ⦃ result =>
      match established, latest, result with
      | opt.Opt.Some held, opt.Opt.Some stated, opt.Opt.Some funded =>
        QWF funded ∧ absQ funded = min (absQ held) (absQ stated)
      | opt.Opt.Some _, opt.Opt.Some _, opt.Opt.None => False
      | _, _, opt.Opt.None => True
      | _, _, opt.Opt.Some _ => False ⦄ := by
  unfold funding.established_or_lower
  cases established with
  | None => simp [spec_ok]
  | Some held =>
    cases latest with
    | None => simp [spec_ok]
    | Some stated =>
      apply WP.spec_bind (q_min_spec held stated (he held rfl) (hl stated rfl)
        (hcap held stated rfl rfl))
      intro funded ⟨hf, hfwf, _⟩
      rw [spec_ok]
      exact ⟨hfwf, hf⟩

end SemArb.Realization.FundingBalance
