import SemArb.Realization.PolicyEconomics

/-!
# Extracted law-moment primitives

The probability scan returns an actual negative coordinate or proves every coordinate
nonnegative. Zero initialization and law identity checks are refined independently of
financial feasibility and expected gains.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.GrowthLinear

private theorem first_negative_scan_spec (values : Slice num.Q)
    (hwf : ∀ q ∈ values.val, QWF q) (hindex : values.val.length < Usize.max) :
    policy_certificate.first_negative values ⦃ result =>
      match result with
      | .None => Nonnegative values
      | .Some index => index.val < values.val.length ∧ absQ (values.val.getD index.val .Zero) < 0 ⦄ := by
  unfold policy_certificate.first_negative policy_certificate.first_negative_loop
  apply loop.spec_decr_nat
    (measure := fun index : Std.Usize => values.val.length - index.val)
    (inv := fun index : Std.Usize => index.val ≤ values.val.length ∧
      ∀ j, j < index.val → 0 ≤ absQ (values.val.getD j .Zero))
  · intro index ⟨hile, hprior⟩
    unfold policy_certificate.first_negative_loop.body
    by_cases hlt : index < Slice.len values
    · rw [ite_eq_left hlt]
      have hi : index.val < values.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec values index hi)]
      simp only [ok_bind]
      apply WP.spec_bind (q_is_negative_spec (values.val[index.val]'hi) (hwf _ (List.getElem_mem hi)))
      intro negative hnegative
      by_cases hneg : negative = true
      · rw [ite_eq_left hneg, spec_ok]
        exact ⟨hi, by rw [List.getD_eq_getElem _ _ hi]; exact hnegative.mp hneg⟩
      · rw [ite_eq_right hneg]
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < index.val
        · exact hprior j hji
        · have hji : j = index.val := by omega
          subst j
          rw [List.getD_eq_getElem _ _ hi]
          exact le_of_not_gt (fun h => hneg (hnegative.mpr h))
    · rw [ite_eq_right hlt, spec_ok]
      have hi : index.val = values.val.length := by
        have : ¬ index.val < values.val.length := by simpa [Slice.len] using hlt
        omega
      intro j hj
      exact hprior j (by omega)
  · simp

/-- Both directions: a nonnegative vector produces None, and every Some carries a negative
coordinate within the actual source vector. -/
theorem first_negative_spec (values : Slice num.Q)
    (hwf : ∀ q ∈ values.val, QWF q) (hindex : values.val.length < Usize.max) :
    policy_certificate.first_negative values ⦃ result =>
      (result = .None ↔ Nonnegative values) ∧
      match result with
      | .None => True
      | .Some index => index.val < values.val.length ∧ absQ (values.val.getD index.val .Zero) < 0 ⦄ := by
  refine spec_mono (first_negative_scan_spec values hwf hindex) ?_
  intro result hresult
  cases result with
  | None => exact ⟨⟨fun _ => hresult, fun _ => rfl⟩, trivial⟩
  | Some index =>
    refine ⟨?_, hresult⟩
    constructor
    · intro h
      cases h
    · intro hnonnegative
      exact False.elim ((not_lt_of_ge (hnonnegative index.val hresult.1)) hresult.2)

/-- The actual zero-vector loop produces the requested number of canonical exact zeros. -/
theorem policy_zeros_spec (length : Std.Usize) (hindex : length.val < Usize.max) :
    policy_certificate.policy_zeros length ⦃ values =>
      VectorResult values length.val (fun _ => 0) 0 ⦄ := by
  unfold policy_certificate.policy_zeros policy_certificate.policy_zeros_loop
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec num.Q × Std.Usize => length.val - st.2.val)
    (inv := fun st : alloc.vec.Vec num.Q × Std.Usize =>
      st.2.val ≤ length.val ∧ VectorResult st.1 st.2.val (fun _ => 0) 0)
  · rintro ⟨values, index⟩ ⟨hile, hvalues⟩
    dsimp only at *
    unfold policy_certificate.policy_zeros_loop.body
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

def lawAt (model : policy_certificate.PolicyModel) (i : Nat) : policy_certificate.PolicyLaw :=
  model.laws.val.getD i { law_id := 0#u64, domain := { constraints := { rows := 0#usize, columns := 0#usize, coefficients := alloc.vec.Vec.new _ }, rhs := alloc.vec.Vec.new _, probability := { rows := 0#usize, columns := 0#usize, coefficients := alloc.vec.Vec.new _ }, occupation := { rows := 0#usize, columns := 0#usize, coefficients := alloc.vec.Vec.new _ } } }

/-- Law identity remains fixed across the whole action table; repeated IDs are detected exactly. -/
theorem law_is_duplicate_spec (model : policy_certificate.PolicyModel) (law : Std.Usize)
    (hl : law.val < model.laws.val.length) (hindex : model.laws.val.length < Usize.max) :
    policy_certificate.law_is_duplicate model law ⦃ duplicate =>
      duplicate = true ↔ ∃ j, j < law.val ∧ (lawAt model j).law_id = (lawAt model law.val).law_id ⦄ := by
  unfold policy_certificate.law_is_duplicate policy_certificate.law_is_duplicate_loop
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => law.val - i.val)
    (inv := fun i : Std.Usize => i.val ≤ law.val ∧
      ∀ j, j < i.val → (lawAt model j).law_id ≠ (lawAt model law.val).law_id)
  · intro i ⟨hile, hprior⟩
    unfold policy_certificate.law_is_duplicate_loop.body
    by_cases hlt : i < law
    · rw [ite_eq_left hlt]
      have hi : i.val < law.val := hlt
      have hil : i.val < model.laws.val.length := by omega
      have hlget : lawAt model law.val = model.laws.val[law.val]'hl := by
        unfold lawAt; rw [List.getD_eq_getElem _ _ hl]
      have higet : lawAt model i.val = model.laws.val[i.val]'hil := by
        unfold lawAt; rw [List.getD_eq_getElem _ _ hil]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.laws i hil)]
      simp only [ok_bind]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec model.laws law hl)]
      simp only [ok_bind]
      by_cases heq : (model.laws.val[i.val]'hil).law_id = (model.laws.val[law.val]'hl).law_id
      · rw [ite_eq_left heq, spec_ok]
        exact ⟨fun _ => ⟨i.val, hi, by simpa [higet, hlget] using heq⟩, fun _ => rfl⟩
      · rw [ite_eq_right heq]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hn
        have hnv : next.val = i.val + 1 := by simpa using hn
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprior j hji
        · have hji : j = i.val := by omega
          subst j
          simpa [higet, hlget] using heq
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = law.val := by have : ¬ i.val < law.val := hlt; omega
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨j, hj, heq⟩
      exact hprior j (by omega) heq
  · simp

end SemArb.Realization.PolicyCertificate
