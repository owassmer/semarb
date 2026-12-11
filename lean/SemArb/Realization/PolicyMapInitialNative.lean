import SemArb.Realization.PolicyMapInitialAggregate

/-! The initial aggregate is the value of the complete original source map. Exact key
ordering earns uniqueness; unknown amounts remain functions of the original environment.
The declared value width is the only restriction on cell coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapInitialNative

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapInitialDefault
open SemArb.Realization.PolicyMapInitialAggregate SemArb.Realization.PolicyMapAggregate
open scoped BigOperators

attribute [local instance] Classical.propDecidable

theorem retained_source_map {Key Coordinate : Type} [DecidableEq Key]
    (cells : List (Key × (Coordinate → ℚ))) (default : Coordinate → ℚ)
    (entry : Key × (Coordinate → ℚ)) (unique : (cells.map Prod.fst).Nodup) (member : entry ∈ cells) :
    World.PolicyMap.sourceMap cells default entry.1 = entry.2 := by
  induction cells with
  | nil => simp at member
  | cons head rest ih =>
    have hu := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | member
    · subst entry
      exact World.PolicyMap.source_map_head head.1 head.2 default rest
    · have different : head.1 ≠ entry.1 := by
        intro same
        apply hu.1
        rw [same]
        exact List.mem_map.mpr ⟨entry, member, rfl⟩
      simpa only [World.PolicyMap.sourceMap, ite_eq_right different] using ih hu.2 member

theorem initial_map_retained (schema : policy_map.MapSchema) (env : Std.Usize → ℚ)
    (valid : InitialValid schema) (cell : policy_map.MapCell) (member : cell ∈ schema.initial.val) :
    initialMap schema env (cell.key.val.map absQ) =
      fun coordinate : Fin schema.values.val.length => expressionValue (expressionAt cell.values.val coordinate.val) env := by
  apply retained_source_map (initialCells schema env) (initialDefault schema)
    (cell.key.val.map absQ, fun coordinate => expressionValue (expressionAt cell.values.val coordinate.val) env)
  · simpa only [initial_cells_keys] using initial_keys_nodup schema valid
  · exact List.mem_map.mpr ⟨cell, member, rfl⟩

/-- The extension outside the declared value width is a storage convention. Every native
contribution reads only the declared coordinates, and no source amount is defaulted there. -/
noncomputable def initialNativeMap (schema : policy_map.MapSchema) (env : Std.Usize → ℚ) :
    World.PolicyMap.State (List ℚ) Nat :=
  fun key component => if h : component < schema.values.val.length then
    initialMap schema env key ⟨component, h⟩ else 0

noncomputable def initialNativeDefault (schema : policy_map.MapSchema) : Nat → ℚ :=
  fun component => if h : component < schema.values.val.length then
    initialDefault schema ⟨component, h⟩ else 0

theorem initial_native_retained (schema : policy_map.MapSchema) (env : Std.Usize → ℚ)
    (valid : InitialValid schema) (cell : policy_map.MapCell) (member : cell ∈ schema.initial.val)
    (component : Nat) (hcomponent : component < schema.values.val.length) :
    initialNativeMap schema env (cell.key.val.map absQ) component =
      expressionValue (expressionAt cell.values.val component) env := by
  simp only [initialNativeMap, dite_eq_left hcomponent, initial_map_retained schema env valid cell member]

theorem initial_native_default (schema : policy_map.MapSchema) (env : Std.Usize → ℚ)
    (key : List ℚ) (absent : key ∉ initialKeys schema) :
    initialNativeMap schema env key = initialNativeDefault schema := by
  funext component
  simp only [initialNativeMap, initialNativeDefault, initial_map_default schema env key absent]

def initialKeyAt (schema : policy_map.MapSchema) (index : Nat) : List ℚ :=
  (initialCellAt schema.initial.val index).key.val.map absQ

noncomputable def initialKeySet (schema : policy_map.MapSchema) : Finset (List ℚ) :=
  (Finset.range schema.initial.val.length).image (initialKeyAt schema)

theorem initial_key_set_membership (schema : policy_map.MapSchema) (key : List ℚ) :
    key ∈ initialKeySet schema ↔ key ∈ initialKeys schema := by
  constructor
  · intro member
    obtain ⟨index, hi, equal⟩ := Finset.mem_image.mp member
    have hin := Finset.mem_range.mp hi
    apply List.mem_map.mpr
    exact ⟨schema.initial.val[index]'hin, List.getElem_mem hin,
      by simpa only [initialKeyAt, initialCellAt, List.getD_eq_getElem _ _ hin] using equal⟩
  · intro member
    obtain ⟨cell, hc, equal⟩ := List.mem_map.mp member
    obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    apply Finset.mem_image.mpr
    exact ⟨index, Finset.mem_range.mpr hi,
      by simpa only [initialKeyAt, initialCellAt, List.getD_eq_getElem _ _ hi] using equal⟩

theorem initial_key_injective (schema : policy_map.MapSchema) (valid : InitialValid schema)
    (left right : Nat) (hl : left < schema.initial.val.length) (hr : right < schema.initial.val.length)
    (same : initialKeyAt schema left = initialKeyAt schema right) : left = right := by
  rcases lt_trichotomy left right with before | equal | after
  · exact False.elim (key_less_native_distinct _ _
      (initial_prefix_ordered _ _ _ valid.2.2.2 left right before hr) same)
  · exact equal
  · exact False.elim (key_less_native_distinct _ _
      (initial_prefix_ordered _ _ _ valid.2.2.2 right left after hl) same.symm)

theorem initial_environment_native (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (env : Std.Usize → ℚ) (valid : InitialValid schema) (source : InitialSourceWF schema)
    (index : Nat) (hi : index < schema.initial.val.length) :
    boundInitialEnvironment dimension schema
      ((initialCellAt schema.initial.val index).key.val.map amount.ScalarExpr.Const)
      (initialCellAt schema.initial.val index).values.val env =
    cellEnvironment schema (fun component => (initialKeyAt schema index).getD component 0)
      (initialNativeMap schema env (initialKeyAt schema index)) (dimensionEnvironment dimension env) := by
  unfold boundInitialEnvironment
  apply cell_environment_congr
  · intro component hc
    have shape := (valid.2.2.2 index hi).1
    rw [key_value_component _ env component (by simpa only [List.length_map, shape] using hc)]
    rw [constant_key_values _ (by
      simpa only [initialCellAt, List.getD_eq_getElem _ _ hi] using (source.2 _ (List.getElem_mem hi)).1)]
    rfl
  · intro component hc
    have member : initialCellAt schema.initial.val index ∈ schema.initial.val := by
      simpa only [initialCellAt, List.getD_eq_getElem _ _ hi] using List.getElem_mem hi
    exact (initial_native_retained schema env valid _ member component hc).symm

/-- Every original source cell contributes once to the unique native-key sum. -/
theorem initial_aggregate_native (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (contribution : Expression) (env : Std.Usize → ℚ) (valid : InitialValid schema) (source : InitialSourceWF schema) :
    initialAggregateValue dimension schema contribution schema.initial.val.length env =
      ∑ key ∈ initialKeySet schema, cellContribution schema contribution (dimensionEnvironment dimension env)
        key (initialNativeMap schema env key) := by
  unfold initialAggregateValue initialKeySet
  rw [Finset.sum_image (fun left hl right hr same => initial_key_injective schema valid left right
    (Finset.mem_range.mp hl) (Finset.mem_range.mp hr) same)]
  apply Finset.sum_congr rfl
  intro index hi
  unfold initialContributionAt cellContribution
  rw [initial_environment_native dimension schema env valid source index (Finset.mem_range.mp hi)]

/-- The independently established default contribution extends the initial aggregate to
any finite owned universe containing the original cells. No unobserved owned value is
discarded merely because it was absent from a snapshot. -/
theorem initial_aggregate_complete (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (contribution : Expression) (env : Std.Usize → ℚ) (valid : InitialValid schema) (source : InitialSourceWF schema)
    (owned : Finset (List ℚ)) (included : initialKeySet schema ⊆ owned)
    (native : ∀ key ∈ owned, NativeKeyShape schema key)
    (default_zero : ∀ key, NativeKeyShape schema key → key ∉ initialKeys schema →
      cellContribution schema contribution (dimensionEnvironment dimension env) key (initialNativeDefault schema) = 0) :
    initialAggregateValue dimension schema contribution schema.initial.val.length env =
      ∑ key ∈ owned, cellContribution schema contribution (dimensionEnvironment dimension env)
        key (initialNativeMap schema env key) := by
  rw [initial_aggregate_native dimension schema contribution env valid source]
  apply Finset.sum_subset included
  intro key member absent
  have outside : key ∉ initialKeys schema := by
    simpa only [← initial_key_set_membership] using absent
  rw [initial_native_default schema env key outside]
  exact default_zero key (native key member) outside

end SemArb.Realization.PolicyMapInitialNative
