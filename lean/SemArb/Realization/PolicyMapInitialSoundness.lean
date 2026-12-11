import SemArb.Realization.PolicyMapEmbedding
import SemArb.Realization.PolicyMapInitialSource
import SemArb.Realization.PolicyMapIndependence

/-! Checked initial groups cover the complete native map. Retained amounts are evaluated
in the original source environment. The default group covers every other key of the
declared shape, without a box on the native key or the native cell amount. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapInitialSoundness

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyExpression SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapInitial
open SemArb.Realization.PolicyMapInitialClaims SemArb.Realization.PolicyMapInitialDefault
open SemArb.Realization.PolicyMapInitialNative SemArb.Realization.PolicyMapInitialSource
open SemArb.Realization.PolicyMapIndependence SemArb.Realization.PolicyMapLookup
open SemArb.Realization.PolicyMapUnequal SemArb.Realization.PolicyMapAggregate
open SemArb.Realization.PolicyMapSemantics SemArb.Realization.PolicyMapEmbedding
open SemArb.Realization.PolicyMapVerification

theorem initial_support_cell (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (independent : SourceIndependent program (schema.key.val ++ schema.values.val))
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) (support : InitialSupport program env) :
    InitialSupport program (cellEnvironment schema key values env) := by
  constructor
  · intro constraint member
    rw [constraint_cell_value program schema embedding constraint
      (independent.2.1 constraint member) key values env]
    exact support.1 constraint member
  · intro constraint member
    rw [constraint_cell_value program schema embedding constraint
      (independent.2.2 constraint member) key values env]
    exact support.2 constraint member

theorem template_key_cell (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (key : List ℚ) (shape : NativeKeyShape schema key) (values : Nat → ℚ)
    (env : Std.Usize → ℚ) :
    templateKey schema (cellEnvironment schema (fun component => key.getD component 0) values env) = key := by
  apply List.ext_getElem
  · simpa only [templateKey, List.length_map] using shape.symm
  · intro index left right
    have inside : index < schema.key.val.length := by simpa only [templateKey, List.length_map] using left
    have result := cell_environment_key schema embedding.key_unique embedding.separate
      (fun component => key.getD component 0) values env index inside
    simpa only [templateKey, List.getElem_map, List.getD_eq_getElem _ _ inside,
      List.getD_eq_getElem _ _ right] using result

theorem initial_default_environment (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (valid : InitialValid schema) (source : InitialSourceWF schema) (env : Std.Usize → ℚ) :
    initialEnvironment dimension schema .None env =
      cellEnvironment schema (fun component => env (schema.key.val.getD component 0#usize))
        (initialNativeDefault schema) (dimensionEnvironment dimension env) := by
  unfold initialEnvironment boundInitialEnvironment
  apply cell_environment_congr
  · intro component inside
    change expressionValue (expressionAt (schema.key.val.map amount.ScalarExpr.Input) component) env = _
    have inputInside : component < (schema.key.val.map amount.ScalarExpr.Input).length := by
      simpa only [List.length_map] using inside
    rw [expressionAt, List.getD_eq_getElem _ _ inputInside, List.getElem_map,
      List.getD_eq_getElem _ _ inside]
    simp [expressionValue, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]
  · intro component inside
    have defaultInside : component < schema.default_values.val.length := by
      rw [valid.2.2.1]
      exact inside
    change expressionValue (expressionAt (schema.default_values.val.map amount.ScalarExpr.Const) component) env = _
    have inputInside : component < (schema.default_values.val.map (amount.ScalarExpr.Const : num.Q → Expression)).length := by
      simpa only [List.length_map] using defaultInside
    have wellformed := source.1 _ (List.getElem_mem defaultInside)
    rw [expressionAt, List.getD_eq_getElem _ _ inputInside, List.getElem_map]
    simp only [initialNativeDefault, dite_eq_left inside, initialDefault,
      List.getD_eq_getElem _ _ defaultInside]
    simp [expressionValue, ScalarExprWF, wellformed, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem cell_dimension_rebind (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (key values previous : Nat → ℚ) (env : Std.Usize → ℚ) :
    cellEnvironment schema key values
        (dimensionEnvironment program.dimension (cellEnvironment schema key previous env)) =
      cellEnvironment schema key values (dimensionEnvironment program.dimension env) := by
  funext coordinate
  by_cases inKey : coordinate ∈ schema.key.val
  · obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp inKey
    have left := cell_environment_key schema embedding.key_unique embedding.separate key values
      (dimensionEnvironment program.dimension (cellEnvironment schema key previous env)) index inside
    have right := cell_environment_key schema embedding.key_unique embedding.separate key values
      (dimensionEnvironment program.dimension env) index inside
    simp only [List.getD_eq_getElem _ _ inside, atIndex] at left right
    exact left.trans right.symm
  · by_cases inValue : coordinate ∈ schema.values.val
    · obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp inValue
      have left := cell_environment_value schema embedding.value_unique key values
        (dimensionEnvironment program.dimension (cellEnvironment schema key previous env)) index inside
      have right := cell_environment_value schema embedding.value_unique key values
        (dimensionEnvironment program.dimension env) index inside
      simp only [List.getD_eq_getElem _ _ inside, atIndex] at left right
      exact left.trans right.symm
    · have outside : coordinate ∉ schema.key.val ++ schema.values.val := by
        simpa only [List.mem_append, not_or] using And.intro inKey inValue
      rw [cell_environment_outside schema key values _ coordinate outside,
        cell_environment_outside schema key values _ coordinate outside]
      simp only [dimensionEnvironment, cell_environment_outside schema key previous env coordinate outside]

theorem retained_initial_cell (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (predicates : Slice Expression)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (index : Std.Usize) (inside : index.val < schema.initial.val.length)
    (group : policy_map.MapClaimGroup)
    (meaning : InitialGroupEstablished program schema predicates (.Some index) group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : InitialSupport program env) :
    ExpressionsHold predicates.val
      (cellEnvironment schema (fun component => (initialKeyAt schema index.val).getD component 0)
        (initialNativeMap schema env (initialKeyAt schema index.val)) (dimensionEnvironment program.dimension env)) := by
  have holds := initial_cell_established program schema predicates (.Some index) group meaning checked env box support trivial
  simpa only [initialEnvironment, initialKeyExpressions, initialValueExpressions,
    initial_environment_native program.dimension schema env valid source index.val inside] using holds

theorem default_initial_cell (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (predicates : Slice Expression)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (independent : SourceIndependent program (schema.key.val ++ schema.values.val))
    (group : policy_map.MapClaimGroup)
    (meaning : InitialGroupEstablished program schema predicates .None group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : InitialSupport program env) (key : List ℚ) (shape : NativeKeyShape schema key)
    (absent : key ∉ initialKeys schema) :
    ExpressionsHold predicates.val
      (cellEnvironment schema (fun component => key.getD component 0)
        (initialNativeMap schema env key) (dimensionEnvironment program.dimension env)) := by
  let embedding := claim_state_embedding program schema _ group.state meaning.state
  let bound := cellEnvironment schema (fun component => key.getD component 0) (initialNativeDefault schema) env
  have outside : DefaultSupport schema .None bound := by
    simpa only [DefaultSupport, bound, template_key_cell program schema embedding key shape] using absent
  have holds := initial_cell_established program schema predicates .None group meaning checked bound
    (cell_box_preserved program.bounds.deref schema
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using embedding.unbounded) _ _ env box)
    (initial_support_cell program schema embedding independent _ _ env support) outside
  rw [initial_default_environment program.dimension schema valid source bound] at holds
  have keys : ∀ component, component < schema.key.val.length →
      bound (schema.key.val.getD component 0#usize) = key.getD component 0 := by
    intro component inside
    exact cell_environment_key schema embedding.key_unique embedding.separate _ _ env component inside
  rw [cell_environment_congr schema _ (fun component => key.getD component 0) _ _ _ keys (fun _ _ => rfl),
    show dimensionEnvironment program.dimension bound =
      dimensionEnvironment program.dimension (cellEnvironment schema (fun component => key.getD component 0)
        (initialNativeDefault schema) env) from rfl,
    cell_dimension_rebind program schema embedding] at holds
  simpa only [initial_native_default schema env key absent] using holds

/-- The complete checked source inventory and the checked default branch establish the
native predicate for every well-formed key, not only a finite selected key set. -/
theorem checked_initial_native_predicates (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (predicates : Slice Expression)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (capacity : schema.initial.val.length < Usize.max)
    (independent : SourceIndependent program (schema.key.val ++ schema.values.val))
    (retained : ∀ (index : Std.Usize), index.val < schema.initial.val.length →
      ∃ group : policy_map.MapClaimGroup,
        InitialGroupEstablished program schema predicates (.Some index) group ∧
        GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (defaultGroup : policy_map.MapClaimGroup)
    (defaultMeaning : InitialGroupEstablished program schema predicates .None defaultGroup)
    (defaultChecked : GroupThrough defaultGroup.state.deref defaultGroup.claims defaultGroup.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : InitialSupport program env) :
    NativePredicates schema predicates.val (dimensionEnvironment program.dimension env) (initialNativeMap schema env) := by
  classical
  intro key shape
  by_cases present : key ∈ initialKeys schema
  · obtain ⟨cell, member, same⟩ := List.mem_map.mp present
    obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp member
    have small : index < 2 ^ UScalarTy.Usize.numBits := by
      have h := lt_trans inside capacity
      rw [Usize.max, Usize.numBits] at h
      omega
    let selected : Std.Usize := UScalar.ofNatCore index small
    have selectedValue : selected.val = index := rfl
    obtain ⟨group, meaning, checked⟩ := retained selected (by simpa only [selectedValue] using inside)
    have holds := retained_initial_cell program schema predicates valid source selected
      (by simpa only [selectedValue] using inside) group meaning checked env box support
    have keyEqual : initialKeyAt schema selected.val = key := by
      simpa only [initialKeyAt, initialCellAt, selectedValue, List.getD_eq_getElem _ _ inside, atIndex] using same
    simpa only [keyEqual] using holds
  · exact default_initial_cell program schema predicates valid source independent defaultGroup defaultMeaning
      defaultChecked env box support key shape present

end SemArb.Realization.PolicyMapInitialSoundness
