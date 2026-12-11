import SemArb.Realization.PolicyMapInitial
import SemArb.Realization.PolicyMapUnequal

/-! A default cell is licensed only outside the complete original key inventory. The
constructor retains one exact inequality for every original key, without discretizing the
arbitrary key or replacing expression-valued amounts by observed point values. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapInitialDefault

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapUnequal
open SemArb.Realization.PolicyMapLookup

attribute [local instance] Classical.propDecidable

theorem default_key_inputs_spec (schema : policy_map.MapSchema)
    (hcapacity : schema.key.val.length < Usize.max) :
    policy_map.map_default_constraints_loop0 schema (alloc.vec.Vec.new Expression) 0#usize
      ⦃ output => output.1 = schema.initial ∧
        output.2.val = schema.key.val.map amount.ScalarExpr.Input ⦄ := by
  unfold policy_map.map_default_constraints_loop0
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => schema.key.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ schema.key.val.length ∧
      s.1.val = (schema.key.val.take s.2.val).map amount.ScalarExpr.Input)
  · rintro ⟨current, index⟩ ⟨hile, hcurrent⟩
    dsimp only at *
    unfold policy_map.map_default_constraints_loop0.body
    by_cases hlt : index < alloc.vec.Vec.len schema.key
    · rw [ite_eq_left hlt]
      have hi : index.val < schema.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec schema.key index hi)]
      simp only [ok_bind, input_eq]
      have hlength : current.val.length = index.val := by
        simp only [hcurrent, List.length_map, List.length_take, Nat.min_eq_left hile]
      apply WP.spec_bind (alloc.vec.Vec.push_spec current (.Input (schema.key.val[index.val]'hi))
        (by omega))
      intro next hnext
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro index1 hindex1
      have hv : index1.val = index.val + 1 := by simpa using hindex1
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [hnext, hcurrent, hv, List.take_succ_eq_append_getElem hi,
        List.map_append, List.map_singleton]
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = schema.key.val.length := by
        have : ¬index.val < schema.key.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      exact ⟨rfl, by simpa only [hend, List.take_length] using hcurrent⟩
  · simp

theorem constant_key_values (values : List num.Q) (hwf : ∀ value ∈ values, QWF value)
    (env : Std.Usize → ℚ) : keyValues (values.map amount.ScalarExpr.Const) env = values.map absQ := by
  simp only [keyValues, List.map_map]
  apply List.map_congr_left
  intro value member
  simp [expressionValue, ScalarExprWF, hwf value member, absScalarExpr, SemArb.World.ScalarExpr.eval]

def DefaultRow (schema : policy_map.MapSchema) (B : Nat) (cell : policy_map.MapCell)
    (expression : Expression) : Prop :=
  Represents expression (fun env => -(if templateKey schema env = cell.key.val.map absQ then 1 else 0)) ∧
    expressionCost B expression ≤ keyComparisonCost B (schema.key.val.map amount.ScalarExpr.Input)
      (cell.key.val.map amount.ScalarExpr.Const) schema.key.val.length + 1

/-- The returned vector has exactly one negative equality indicator for each original
source row. An equal retained key violates its premise; every other native key is allowed. -/
theorem map_default_constraints_spec (schema : policy_map.MapSchema) (B : Nat)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (hkeycapacity : schema.key.val.length < Usize.max)
    (hcapacity : schema.initial.val.length < Usize.max) :
    policy_map.map_default_constraints schema ⦃ result => match result with
      | .None => False
      | .Some output => List.Forall₂ (DefaultRow schema B) schema.initial.val output.val ⦄ := by
  unfold policy_map.map_default_constraints
  apply WP.spec_bind (default_key_inputs_spec schema hkeycapacity)
  rintro ⟨cells, key⟩ ⟨rfl, hkey⟩
  dsimp only at hkey ⊢
  have hkeyWf : InputsWF key.val := by
    intro expression member
    rw [hkey] at member
    obtain ⟨coordinate, _, rfl⟩ := List.mem_map.mp member
    trivial
  have hkeyLength : key.val.length = schema.key.val.length := by simp only [hkey, List.length_map]
  unfold policy_map.map_default_constraints_loop1
  apply loop.spec_decr_nat
    (measure := fun s : alloc.vec.Vec Expression × Std.Usize => schema.initial.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ schema.initial.val.length ∧
      List.Forall₂ (DefaultRow schema B) (schema.initial.val.take s.2.val) s.1.val)
  · rintro ⟨current, index⟩ ⟨hile, hbefore⟩
    dsimp only at *
    unfold policy_map.map_default_constraints_loop1.body
    by_cases hlt : index < alloc.vec.Vec.len schema.initial
    · rw [ite_eq_left hlt]
      have hi : index.val < schema.initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [alloc.vec.Vec.index_slice_index]
      rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec schema.initial index hi), ok_bind]
      have shape : (schema.initial.val[index.val]'hi).key.val.length = schema.key.val.length := by
        simpa only [initialCellAt, List.getD_eq_getElem _ _ hi] using (valid.2.2.2 index.val hi).1
      apply WP.spec_bind (constants_spec (alloc.vec.Vec.deref (schema.initial.val[index.val]'hi).key)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val, shape] using hkeycapacity))
      intro nativeKey hnativeKey
      have hnativeWf : InputsWF nativeKey.val := by
        rw [hnativeKey]
        apply constant_inputs_wf
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using (source.2 _ (List.getElem_mem hi)).1
      apply WP.spec_bind (map_key_equal_spec (alloc.vec.Vec.deref key) (alloc.vec.Vec.deref nativeKey) B
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hkeyWf)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hnativeWf)
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val, hkeyLength] using hkeycapacity))
      intro comparison hcomparison
      cases comparison with
      | None =>
        have equal : (alloc.vec.Vec.deref key).val.length = (alloc.vec.Vec.deref nativeKey).val.length := by
          simp only [alloc.vec.Vec.deref, Slice.from_val, hkeyLength, hnativeKey, List.length_map, shape]
        exact False.elim (hcomparison equal)
      | Some same =>
        have hcurrentLength : current.val.length = index.val := by
          have h := hbefore.length_eq
          simp only [List.length_take] at h
          omega
        apply WP.spec_bind (alloc.vec.Vec.push_spec current (.Neg same) (by omega))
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
            alloc.vec.Vec.deref, Slice.from_val, hkey, hnativeKey, template_key_values,
            constant_key_values _ (source.2 _ (List.getElem_mem hi)).1]
        · have hc := hcomparison.2.2
          simp only [alloc.vec.Vec.deref, Slice.from_val, hkey, hnativeKey, List.length_map] at hc
          simp only [expressionCost]
          omega
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = schema.initial.val.length := by
        have : ¬index.val < schema.initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simpa only [hend, List.take_length] using hbefore
  · simp

theorem default_rows_wf (schema : policy_map.MapSchema) (B : Nat)
    (cells : List policy_map.MapCell) (expressions : List Expression)
    (rows : List.Forall₂ (DefaultRow schema B) cells expressions) : InputsWF expressions := by
  induction rows with
  | nil => simp [InputsWF]
  | @cons cell expression cells expressions hhead _ ih =>
    intro value member
    rcases List.mem_cons.mp member with rfl | hm
    · exact hhead.1.1
    · exact ih value hm

theorem default_rows_hold_iff (schema : policy_map.MapSchema) (B : Nat)
    (cells : List policy_map.MapCell) (expressions : List Expression)
    (rows : List.Forall₂ (DefaultRow schema B) cells expressions) (env : Std.Usize → ℚ) :
    ExpressionsHold expressions env ↔
      ∀ cell ∈ cells, templateKey schema env ≠ cell.key.val.map absQ := by
  induction rows with
  | nil => simp [ExpressionsHold]
  | @cons cell expression cells expressions hhead _ ih =>
    rw [expressions_hold_cons, represents_value expression _ hhead.1 env, ih]
    by_cases same : templateKey schema env = cell.key.val.map absQ
    · simp [same]
    · simp [same]

theorem default_inventory_exclusion (schema : policy_map.MapSchema) (B : Nat)
    (expressions : List Expression)
    (rows : List.Forall₂ (DefaultRow schema B) schema.initial.val expressions) (env : Std.Usize → ℚ) :
    ExpressionsHold expressions env ↔ templateKey schema env ∉ initialKeys schema := by
  rw [default_rows_hold_iff schema B schema.initial.val expressions rows env]
  simp only [initialKeys, List.mem_map, not_exists, not_and]
  constructor
  · intro excluded cell member same
    exact excluded cell member same.symm
  · intro excluded cell member same
    exact excluded cell member same.symm

theorem initial_cells_keys (schema : policy_map.MapSchema) (env : Std.Usize → ℚ) :
    (initialCells schema env).map Prod.fst = initialKeys schema := by
  simp only [initialCells, initialKeys, List.map_map]
  rfl

theorem initial_map_default (schema : policy_map.MapSchema) (env : Std.Usize → ℚ)
    (key : List ℚ) (absent : key ∉ initialKeys schema) :
    initialMap schema env key = initialDefault schema := by
  apply World.PolicyMap.source_map_default
  simpa only [initial_cells_keys] using absent

/-- Every native key of the declared shape is covered by the retained source cells or
the original default. The premise is a complete source inventory, not a finite key grid. -/
theorem initial_map_invariant (schema : policy_map.MapSchema) (env : Std.Usize → ℚ)
    (predicate : List ℚ → (Fin schema.values.val.length → ℚ) → Prop)
    (retained : ∀ cell ∈ initialCells schema env, NativeKeyShape schema cell.1 → predicate cell.1 cell.2)
    (missing : ∀ key ∉ initialKeys schema, NativeKeyShape schema key → predicate key (initialDefault schema)) :
    ∀ key, NativeKeyShape schema key → predicate key (initialMap schema env key) := by
  apply World.PolicyMap.source_map_invariant (initialCells schema env) (initialDefault schema)
    (fun key values => NativeKeyShape schema key → predicate key values) retained
  intro key absent
  exact missing key (by simpa only [initial_cells_keys] using absent)

end SemArb.Realization.PolicyMapInitialDefault
