import Exact.Funs

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact

theorem identity_result_value {T : Type} (computation : Result T) (claim : T → Prop)
    (h : computation ⦃ value => claim value ⦄) :
    ∃ value, computation = ok value ∧ claim value := by
  cases hvalue : computation <;> simp_all

theorem identity_eq_of_spec_eq {T : Type} {computation : Result T} {value : T}
    (h : computation ⦃ result => result = value ⦄) : computation = ok value := by
  obtain ⟨result, heq, hresult⟩ := identity_result_value _ _ h
  simpa only [hresult] using heq

universe u

@[simp] theorem identity_ok_bind {α β : Type u} (value : α) (next : α → Result β) :
    (do let result ← ok value; next result) = next value := Aeneas.Std.bind_tc_ok value next

def IdentityVerdict (verdict : certificate.Verdict Unit) (claim : Prop) : Prop :=
  match verdict with
  | .Established _ => claim
  | .Refuted _ _ _ | .Rejected _ => ¬ claim

def allItemsBody {α : Type} (values : alloc.vec.Vec α) (test : α → Result Bool)
    (i : Std.Usize) : Result (ControlFlow Std.Usize Bool) := do
  if i < alloc.vec.Vec.len values then
    let value ← alloc.vec.Vec.index_usize values i
    let accepted ← test value
    if accepted then
      let next ← i + 1#usize
      ok (.cont next)
    else ok (.done false)
  else ok (.done true)

def allItems {α : Type} (values : alloc.vec.Vec α) (test : α → Result Bool) : Result Bool :=
  loop (allItemsBody values test) 0#usize

theorem allItems_spec {α : Type} (values : alloc.vec.Vec α) (test : α → Result Bool)
    (claim : α → Prop) (hlen : values.val.length < Usize.max)
    (htest : ∀ value ∈ values.val, test value ⦃ accepted => accepted = true ↔ claim value ⦄) :
    allItems values test ⦃ accepted => accepted = true ↔ ∀ value ∈ values.val, claim value ⦄ := by
  unfold allItems
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => values.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ values.val.length ∧
      ∀ (j : Nat) (hj : j < values.val.length), j < i.val → claim (values.val[j]'hj))
  · intro i ⟨hile, hprevious⟩
    unfold allItemsBody
    by_cases hlt : i < alloc.vec.Vec.len values
    · rw [ite_eq_left hlt]
      have hi : i.val < values.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [identity_eq_of_spec_eq (alloc.vec.Vec.index_usize_spec values i hi)]
      simp only [identity_ok_bind]
      apply WP.spec_bind (htest _ (List.getElem_mem hi))
      intro accepted haccepted
      by_cases haccept : accepted = true
      · rw [ite_eq_left haccept]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjn
        by_cases hold : j < i.val
        · exact hprevious j hj hold
        · have heq : j = i.val := by omega
          subst j
          exact haccepted.mp haccept
      · rw [ite_eq_right haccept, spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        exact haccept (haccepted.mpr (hall _ (List.getElem_mem hi)))
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = values.val.length := by
        have : ¬ i.val < values.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      constructor
      · intro _ value hmember
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmember
        subst value
        exact hprevious j hj (by omega)
      · intro _; rfl
  · simp

def allVerdictsBody {α : Type} (values : alloc.vec.Vec α)
    (test : α → Result (certificate.Verdict Unit)) (i : Std.Usize) :
    Result (ControlFlow Std.Usize (certificate.Verdict Unit)) := do
  if i < alloc.vec.Vec.len values then
    let value ← alloc.vec.Vec.index_usize values i
    let result ← test value
    match result with
    | .Established _ =>
      let next ← i + 1#usize
      ok (.cont next)
    | .Refuted kind loc violation =>
      let failed ← policy_certificate.refuted Unit kind loc violation
      ok (.done failed)
    | .Rejected reason =>
      let failed ← policy_certificate.rejected Unit reason
      ok (.done failed)
  else ok (.done (.Established ()))

def allVerdicts {α : Type} (values : alloc.vec.Vec α)
    (test : α → Result (certificate.Verdict Unit)) : Result (certificate.Verdict Unit) :=
  loop (allVerdictsBody values test) 0#usize

theorem allVerdicts_spec {α : Type} (values : alloc.vec.Vec α)
    (test : α → Result (certificate.Verdict Unit)) (claim : α → Prop)
    (hlen : values.val.length < Usize.max)
    (htest : ∀ value ∈ values.val, test value ⦃ verdict => IdentityVerdict verdict (claim value) ⦄) :
    allVerdicts values test ⦃ verdict => IdentityVerdict verdict (∀ value ∈ values.val, claim value) ⦄ := by
  unfold allVerdicts
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => values.val.length - i.val)
    (inv := fun i : Std.Usize => i.val ≤ values.val.length ∧
      ∀ (j : Nat) (hj : j < values.val.length), j < i.val → claim (values.val[j]'hj))
  · intro i ⟨hile, hprevious⟩
    unfold allVerdictsBody
    by_cases hlt : i < alloc.vec.Vec.len values
    · rw [ite_eq_left hlt]
      have hi : i.val < values.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [identity_eq_of_spec_eq (alloc.vec.Vec.index_usize_spec values i hi)]
      simp only [identity_ok_bind]
      apply WP.spec_bind (htest _ (List.getElem_mem hi))
      intro result hresult
      cases result with
      | Established checked =>
        dsimp only
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        intro next hnext
        have hn : next.val = i.val + 1 := by simpa using hnext
        rw [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjn
        by_cases hold : j < i.val
        · exact hprevious j hj hold
        · have heq : j = i.val := by omega
          subst j
          exact hresult
      | Refuted kind loc violation =>
        simp only [policy_certificate.refuted, identity_ok_bind, spec_ok, IdentityVerdict]
        exact fun hall => hresult (hall _ (List.getElem_mem hi))
      | Rejected reason =>
        simp only [policy_certificate.rejected, identity_ok_bind, spec_ok, IdentityVerdict]
        exact fun hall => hresult (hall _ (List.getElem_mem hi))
    · rw [ite_eq_right hlt, spec_ok]
      have hi : i.val = values.val.length := by
        have : ¬ i.val < values.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      intro value hmember
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmember
      subst value
      exact hprevious j hj (by omega)
  · simp

end SemArb.Realization.PolicyCertificate
