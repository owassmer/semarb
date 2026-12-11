import SemArb.Realization.PolicyMapSemantics
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.GetD

/-! The arbitrary native cell used by induction changes only its template coordinates.
Original source expressions, lookups, bounds and global coordinates retain their meaning.
There is no added box on the native key or cell amount. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapEmbedding

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyMapSemantics

theorem expression_free_value (expression : Expression) (coordinate : Std.Usize)
    (free : CoordinateFree coordinate expression) (env : Std.Usize → ℚ) (value : ℚ) :
    expressionValue expression (coordinateEnv env coordinate value) = expressionValue expression env := by
  unfold expressionValue
  split
  · rename_i wellformed
    exact coordinate_free_eval expression coordinate wellformed free env value
  · rfl

theorem independent_override_values (expression : Expression) (coordinates : List Std.Usize)
    (free : ExpressionIndependent coordinates expression) (values : Nat → ℚ)
    (env : Std.Usize → ℚ) (count : Nat) (inside : count ≤ coordinates.length) :
    expressionValue expression (overrideValues coordinates values env count) = expressionValue expression env := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hc : count < coordinates.length := by omega
    have member : coordinates.getD count 0#usize ∈ coordinates := by
      rw [List.getD_eq_getElem _ _ hc]
      exact List.getElem_mem hc
    change expressionValue expression
      (coordinateEnv (overrideValues coordinates values env count) (coordinates.getD count 0#usize) (values count)) = _
    rw [expression_free_value expression _ (free _ member)]
    exact ih (by omega)

theorem cell_independent_value (expression : Expression) (schema : policy_map.MapSchema)
    (free : ExpressionIndependent (schema.key.val ++ schema.values.val) expression)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) :
    expressionValue expression (cellEnvironment schema key values env) = expressionValue expression env := by
  unfold cellEnvironment
  rw [independent_override_values expression schema.values.val
    (fun coordinate member => free coordinate (List.mem_append_right _ member)) values _ _ (le_refl _)]
  exact independent_override_values expression schema.key.val
    (fun coordinate member => free coordinate (List.mem_append_left _ member)) key _ _ (le_refl _)

theorem override_values_outside (coordinates : List Std.Usize) (values : Nat → ℚ)
    (env : Std.Usize → ℚ) (count : Nat) (inside : count ≤ coordinates.length)
    (coordinate : Std.Usize) (outside : coordinate ∉ coordinates) :
    overrideValues coordinates values env count coordinate = env coordinate := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hc : count < coordinates.length := by omega
    have different : coordinate ≠ coordinates.getD count 0#usize := by
      rw [List.getD_eq_getElem _ _ hc]
      intro same
      exact outside (same ▸ List.getElem_mem hc)
    simp only [overrideValues, ite_eq_right different, ih (by omega)]

theorem cell_environment_outside (schema : policy_map.MapSchema) (key values : Nat → ℚ)
    (env : Std.Usize → ℚ) (coordinate : Std.Usize)
    (outside : coordinate ∉ schema.key.val ++ schema.values.val) :
    cellEnvironment schema key values env coordinate = env coordinate := by
  have hk : coordinate ∉ schema.key.val := fun member => outside (List.mem_append_left _ member)
  have hv : coordinate ∉ schema.values.val := fun member => outside (List.mem_append_right _ member)
  simp only [cellEnvironment, override_values_outside _ _ _ _ (le_refl _) coordinate hv,
    override_values_outside _ _ _ _ (le_refl _) coordinate hk]

theorem override_values_at (coordinates : List Std.Usize) (unique : coordinates.Nodup)
    (values : Nat → ℚ) (env : Std.Usize → ℚ) (count : Nat) (inside : count ≤ coordinates.length)
    (index : Nat) (selected : index < count) :
    overrideValues coordinates values env count (coordinates.getD index 0#usize) = values index := by
  induction count with
  | zero => omega
  | succ count ih =>
    have hc : count < coordinates.length := by omega
    have hi : index < coordinates.length := by omega
    by_cases same : index = count
    · subst index
      simp only [overrideValues, ite_true]
    · have different : coordinates.getD index 0#usize ≠ coordinates.getD count 0#usize := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hc]
        exact fun equal => same (unique.getElem_inj_iff.mp equal)
      simp only [overrideValues, ite_eq_right different]
      exact ih (by omega) (by omega)

theorem cell_environment_key (schema : policy_map.MapSchema)
    (unique : schema.key.val.Nodup)
    (separate : List.Disjoint schema.key.val schema.values.val)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) (index : Nat)
    (inside : index < schema.key.val.length) :
    cellEnvironment schema key values env (schema.key.val.getD index 0#usize) = key index := by
  have member : schema.key.val.getD index 0#usize ∈ schema.key.val := by
    rw [List.getD_eq_getElem _ _ inside]
    exact List.getElem_mem inside
  have outside : schema.key.val.getD index 0#usize ∉ schema.values.val := separate member
  rw [cellEnvironment, override_values_outside _ _ _ _ (le_refl _) _ outside]
  exact override_values_at schema.key.val unique key env _ (le_refl _) index inside

theorem cell_environment_value (schema : policy_map.MapSchema)
    (unique : schema.values.val.Nodup) (key values : Nat → ℚ) (env : Std.Usize → ℚ)
    (index : Nat) (inside : index < schema.values.val.length) :
    cellEnvironment schema key values env (schema.values.val.getD index 0#usize) = values index := by
  exact override_values_at schema.values.val unique values _ _ (le_refl _) index inside

theorem cell_box_preserved (bounds : Slice Bound) (schema : policy_map.MapSchema)
    (unbounded : ∀ coordinate ∈ schema.key.val ++ schema.values.val,
      bounds.val.getD coordinate.val .None = .None)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains bounds env) :
    PolicyInterval.BoxContains bounds (cellEnvironment schema key values env) := by
  intro coordinate inside
  by_cases member : coordinate ∈ schema.key.val ++ schema.values.val
  · have free := unbounded coordinate member
    rw [List.getD_eq_getElem _ _ inside] at free
    simp only [free]
  · simpa only [cell_environment_outside schema key values env coordinate member] using box coordinate inside

theorem state_prefix_nodup (dimension : Std.Usize) (state : Slice Std.Usize)
    (valid : StatePrefix dimension state state.val.length) : state.val.Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro left right same
  apply Fin.ext
  rcases lt_trichotomy left.val right.val with before | equal | after
  · have different := (valid right.val right.isLt).2 left.val before
    rw [List.getD_eq_getElem _ _ right.isLt, List.getD_eq_getElem _ _ left.isLt] at different
    exact False.elim (different same.symm)
  · exact equal
  · have different := (valid left.val left.isLt).2 right.val after
    rw [List.getD_eq_getElem _ _ left.isLt, List.getD_eq_getElem _ _ right.isLt] at different
    exact False.elim (different same)

structure TemplateEmbedding (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) : Prop where
  key_unique : schema.key.val.Nodup
  value_unique : schema.values.val.Nodup
  separate : List.Disjoint schema.key.val schema.values.val
  global_separate : List.Disjoint program.state.val (schema.key.val ++ schema.values.val)
  key_bound : ∀ coordinate ∈ schema.key.val, coordinate.val < program.dimension.val
  value_bound : ∀ coordinate ∈ schema.values.val, coordinate.val < program.dimension.val
  global_bound : ∀ coordinate ∈ program.state.val, coordinate.val < program.dimension.val
  unbounded : ∀ coordinate ∈ schema.key.val ++ schema.values.val,
    program.bounds.val.getD coordinate.val .None = .None

/-- Separation, dimensional and unboundedness facts come from the executable layout
and claim-state guards. They concern source encoding, not financial-value restrictions. -/
theorem claim_state_embedding (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (state : alloc.vec.Vec Std.Usize) (claims : ClaimStateEstablished program schema accesses state) :
    TemplateEmbedding program schema := by
  have unique : ((program.state.val ++ (schema.key.val ++ schema.values.val)) ++ lookupCoordinates accesses.val).Nodup := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val, claims.coordinates.layout, mapLayout, List.append_assoc] using
      state_prefix_nodup program.dimension state.deref
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using claims.coordinates.state_valid)
  have withoutLookup := (List.nodup_append.mp unique).1
  have templateUnique : (schema.key.val ++ schema.values.val).Nodup :=
    (List.nodup_append.mp withoutLookup).2.1
  have globalSeparate : List.Disjoint program.state.val (schema.key.val ++ schema.values.val) := by
    intro coordinate left right
    exact (List.nodup_append.mp withoutLookup).2.2 coordinate left coordinate right rfl
  have templateSeparate : List.Disjoint schema.key.val schema.values.val := by
    intro coordinate left right
    exact (List.nodup_append.mp templateUnique).2.2 coordinate left coordinate right rfl
  refine ⟨(List.nodup_append.mp templateUnique).1, (List.nodup_append.mp templateUnique).2.1,
    templateSeparate, globalSeparate, ?_, ?_, ?_, ?_⟩
  · intro coordinate member
    apply coordinates_member_bound program.dimension program.state.deref schema accesses state claims.coordinates coordinate
    simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, member]
  · intro coordinate member
    apply coordinates_member_bound program.dimension program.state.deref schema accesses state claims.coordinates coordinate
    simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, member]
  · intro coordinate member
    apply coordinates_member_bound program.dimension program.state.deref schema accesses state claims.coordinates coordinate
    simp [mapLayout, alloc.vec.Vec.deref, Slice.from_val, member]
  · intro coordinate member
    obtain ⟨index, inside, equal⟩ := List.mem_iff_getElem.mp member
    have small : index < schema.key.val.length + schema.values.val.length := by
      simpa only [List.length_append] using inside
    have size : state.val.length = program.state.val.length + schema.key.val.length +
        schema.values.val.length + (lookupCoordinates accesses.val).length := by
      simp only [claims.coordinates.layout, mapLayout, alloc.vec.Vec.deref, Slice.from_val, List.length_append]
    have position : program.state.val.length + index < state.val.length := by omega
    have atD : state.val.getD (program.state.val.length + index) 0#usize = coordinate := by
      rw [claims.coordinates.layout]
      have regroup : mapLayout program.state.val schema accesses.val =
          (program.state.val ++ (schema.key.val ++ schema.values.val)) ++ lookupCoordinates accesses.val := by
        simp only [mapLayout, List.append_assoc]
      simp only [alloc.vec.Vec.deref, Slice.from_val, regroup]
      rw [List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ inside]
      exact equal
    have atPosition : state.val[program.state.val.length + index]'position = coordinate := by
      simpa only [List.getD_eq_getElem _ _ position] using atD
    simpa only [atPosition] using claims.unrestricted (program.state.val.length + index) position (by omega) position

theorem cell_global_coordinates (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (embedding : TemplateEmbedding program schema) (key values : Nat → ℚ)
    (env : Std.Usize → ℚ) (coordinate : Std.Usize) (member : coordinate ∈ program.state.val) :
    cellEnvironment schema key values env coordinate = env coordinate :=
  cell_environment_outside schema key values env coordinate (embedding.global_separate member)

theorem state_expression_value_congr (expression : Expression) (state : List Std.Usize)
    (available : StateExpression state expression) (left right : Std.Usize → ℚ)
    (same : ∀ coordinate ∈ state, left coordinate = right coordinate) :
    expressionValue expression left = expressionValue expression right := by
  unfold expressionValue
  split
  · rename_i wellformed
    exact state_expression_nonanticipating expression state wellformed available left right same
  · rfl

theorem constraint_cell_value (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (embedding : TemplateEmbedding program schema) (constraint : policy_invariant.StateConstraint)
    (free : ExpressionIndependent (schema.key.val ++ schema.values.val) constraint.remainder)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) :
    constraintValue program.state.val constraint (cellEnvironment schema key values env) =
      constraintValue program.state.val constraint env := by
  unfold constraintValue
  rw [cell_independent_value constraint.remainder schema free key values env]
  congr 1
  unfold linearPrefix
  apply Finset.sum_congr rfl
  intro index inside
  have hi := Finset.mem_range.mp inside
  rw [cell_global_coordinates program schema embedding key values env (program.state.val.getD index 0#usize)
    (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)]

end SemArb.Realization.PolicyMapEmbedding
