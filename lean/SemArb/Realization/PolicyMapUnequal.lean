import SemArb.Realization.PolicyMapLookup

/-! The arbitrary-cell case retains every native key inequality. It ranges over all keys
outside the selected access list and does not supply a finite financial-state cover. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapUnequal

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicySubstitution
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapAlias SemArb.Realization.PolicyMapLookup

noncomputable def templateKey (schema : policy_map.MapSchema) (env : Std.Usize → ℚ) : List ℚ :=
  schema.key.val.map env

theorem template_key_values (schema : policy_map.MapSchema) (env : Std.Usize → ℚ) :
    keyValues (schema.key.val.map amount.ScalarExpr.Input) env = templateKey schema env := by
  simp only [keyValues, List.map_map, templateKey]
  apply List.map_congr_left
  intro coordinate _
  simp [expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem template_key_inputs_spec (schema : policy_map.MapSchema)
    (hlen : schema.key.val.length < Usize.max) :
    policy_map.map_unequal_constraints_loop0 schema (alloc.vec.Vec.new Expression) 0#usize
      ⦃ result => result.val = schema.key.val.map amount.ScalarExpr.Input ⦄ := by
  let access : policy_map.MapAccess :=
    ⟨alloc.vec.Vec.new Expression, schema.key, alloc.vec.Vec.new Expression⟩
  have heq : policy_map.map_unequal_constraints_loop0 schema (alloc.vec.Vec.new Expression) 0#usize =
      policy_map.values_at access := rfl
  rw [heq]
  exact values_at_spec access hlen

def UnequalRow (schema : policy_map.MapSchema) (B : Nat) (access : policy_map.MapAccess)
    (expression : Expression) : Prop :=
  Represents expression (fun env => -(if templateKey schema env = keyValues access.key.val env then 1 else 0)) ∧
    expressionCost B expression ≤ keyComparisonCost B (schema.key.val.map amount.ScalarExpr.Input)
      access.key.val schema.key.val.length + 1

theorem map_unequal_constraints_spec (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (B : Nat) (hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val)
    (hkeylen : schema.key.val.length < Usize.max) (hlen : accesses.val.length < Usize.max) :
    policy_map.map_unequal_constraints schema accesses ⦃ result => match result with
      | .None => True
      | .Some output => List.Forall₂ (UnequalRow schema B) accesses.val output.val ⦄ := by
  unfold policy_map.map_unequal_constraints
  apply WP.spec_bind (template_key_inputs_spec schema hkeylen)
  intro key hkey
  have hkeyWf : InputsWF key.val := by
    intro expression hmem
    rw [hkey] at hmem
    obtain ⟨coordinate, _, rfl⟩ := List.mem_map.mp hmem
    trivial
  have hkeyLength : key.val.length = schema.key.val.length := by simp only [hkey, List.length_map]
  unfold policy_map.map_unequal_constraints_loop1
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => accesses.val.length - s.2.val)
    (inv := fun s : alloc.vec.Vec Expression × Std.Usize => s.2.val ≤ accesses.val.length ∧
      List.Forall₂ (UnequalRow schema B) (accesses.val.take s.2.val) s.1.val)
  · rintro ⟨output, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_unequal_constraints_loop1.body
    by_cases hlt : index < Slice.len accesses
    · rw [ite_eq_left hlt]
      have hi : index.val < accesses.val.length := by simpa [Slice.len] using hlt
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec accesses index hi), ok_bind]
      apply WP.spec_bind (map_key_equal_spec (alloc.vec.Vec.deref key)
        (alloc.vec.Vec.deref (accesses.val[index.val]'hi).key) B
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeyWf)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeys _ (List.getElem_mem hi))
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hkeyLength] using hkeylen))
      intro comparison hcomparison
      cases comparison with
      | None => simp
      | Some same =>
        have houtputlen : output.val.length = index.val := by
          have h := hbefore.length_eq
          simp only [List.length_take] at h
          omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec output (.Neg same) (by omega))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro index1 hindex1
        have hv : index1.val = index.val + 1 := by simpa using hindex1
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hv, List.take_succ_eq_append_getElem hi, hnext]
        apply List.rel_append hbefore
        refine List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil
        · refine ⟨hcomparison.2.1.1, ?_⟩
          intro env
          simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hcomparison.2.1.2 env,
            alloc.vec.Vec.deref, Slice.from_val, hkey, template_key_values]
        · have hc := hcomparison.2.2
          simp only [alloc.vec.Vec.deref, Slice.from_val, hkey, List.length_map] at hc
          simp only [expressionCost]
          omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = accesses.val.length := by
        have : ¬index.val < accesses.val.length := by simpa [Slice.len] using hlt
        omega
      simpa only [hend, List.take_length] using hbefore
  · simp

theorem unequal_rows_wf (schema : policy_map.MapSchema) (B : Nat)
    (accesses : List policy_map.MapAccess) (expressions : List Expression)
    (rows : List.Forall₂ (UnequalRow schema B) accesses expressions) : InputsWF expressions := by
  induction rows with
  | nil => simp [InputsWF]
  | @cons access expression accesses expressions hhead _ ih =>
    intro value hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hhead.1.1
    · exact ih value hm

theorem unequal_rows_hold_iff (schema : policy_map.MapSchema) (B : Nat)
    (accesses : List policy_map.MapAccess) (expressions : List Expression)
    (rows : List.Forall₂ (UnequalRow schema B) accesses expressions) (env : Std.Usize → ℚ) :
    ExpressionsHold expressions env ↔
      ∀ access ∈ accesses, templateKey schema env ≠ keyValues access.key.val env := by
  induction rows with
  | nil => simp [ExpressionsHold]
  | @cons access expression accesses expressions hhead _ ih =>
    rw [expressions_hold_cons, represents_value expression _ hhead.1 env, ih]
    by_cases same : templateKey schema env = keyValues access.key.val env
    · simp [same]
    · simp [same]

end SemArb.Realization.PolicyMapUnequal
