import SemArb.Realization.PolicyMapJointSemantics
import SemArb.Realization.PolicyMapNativeStep
import SemArb.Realization.PolicyMapInitialSoundness

/-! A checked joint event preserves every native map cell. The unequal-cell case binds
an arbitrary original cell while preserving all source conditions and every map's lookup
premises. The selected cases use the same simultaneous native updates. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapEventSoundness

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapPremises
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapInitialSoundness
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapUnequal
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSupport
open SemArb.Realization.PolicyMapSemantics SemArb.Realization.PolicyMapEmbedding
open SemArb.Realization.PolicyMapNativeStep SemArb.Realization.PolicyMapAggregate
open SemArb.Realization.PolicyMapJointResources SemArb.Realization.PolicyMapJointSemantics
open SemArb.Realization.PolicyMapVerification SemArb.Realization.PolicyMapFrame

abbrev NativeMaps := Nat → World.PolicyMap.State (List ℚ) Nat

def JointNativePredicates (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (original : NativeMaps) (env : Std.Usize → ℚ) : Prop :=
  ∀ (index : Nat) (inside : index < maps.maps.val.length),
    NativePredicates (maps.maps.val[index]'inside).schema (predicatesAt witness index).val
      (dimensionEnvironment program.dimension env) (original index)

def JointLookupCorrespondence (maps : policy_map_program.MapProgram)
    (native : policy_map_program.MapEvent) (original : NativeMaps) (env : Std.Usize → ℚ) : Prop :=
  ∀ (index : Nat), index < maps.maps.val.length →
    LookupCorrespondence (original index) (accessesAt native index).val env

/-- These are source encoding and scope facts earned by admission and the original
claim constructors. No field states that a successor cell or an aggregate is invariant. -/
structure CellSourceScope (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (schema : policy_map.MapSchema) (wf : TransitionWF source.transition) : Prop where
  embedding : TemplateEmbedding program schema
  embeddings : ∀ (index : Nat) (inside : index < maps.maps.val.length),
    TemplateEmbedding program (maps.maps.val[index]'inside).schema
  predicates : ∀ (index : Nat) (inside : index < maps.maps.val.length),
    ∀ predicate ∈ (predicatesAt witness index).val,
      TemplateEstablished program (maps.maps.val[index]'inside).schema predicate
  shapes : ∀ (index : Nat) (inside : index < maps.maps.val.length), ∀ access ∈ (accessesAt native index).val,
    PolicyMapCoordinates.AccessShape (maps.maps.val[index]'inside).schema.key (maps.maps.val[index]'inside).schema.values access
  keys : ∀ (index : Nat), index < maps.maps.val.length → ∀ access ∈ (accessesAt native index).val,
    ∀ expression ∈ access.key.val, ExpressionIndependent (schema.key.val ++ schema.values.val) expression
  lookup_coordinates : ∀ (index : Nat), index < maps.maps.val.length → ∀ access ∈ (accessesAt native index).val,
    ∀ coordinate ∈ access.values.val, coordinate ∉ schema.key.val ++ schema.values.val
  premises : ∀ constraint ∈ program.premises.val,
    ExpressionIndependent (schema.key.val ++ schema.values.val) constraint.remainder
  invariants : ∀ constraint ∈ invariantList program witness.global,
    ExpressionIndependent (schema.key.val ++ schema.values.val) constraint.remainder
  support : ∀ expression ∈ source.transition.constraints.val,
    ExpressionIndependent (schema.key.val ++ schema.values.val) expression
  successor : ∃ substitution : alloc.vec.Vec Expression,
    OriginalSuccessorResult program source wf (.Some substitution) ∧
    ∀ coordinate ∈ program.state.val,
      ExpressionIndependent (schema.key.val ++ schema.values.val) (expressionAt substitution.val coordinate.val)

theorem key_values_cell (schema : policy_map.MapSchema) (expressions : List Expression)
    (independent : ∀ expression ∈ expressions, ExpressionIndependent (schema.key.val ++ schema.values.val) expression)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) :
    keyValues expressions (cellEnvironment schema key values env) = keyValues expressions env := by
  unfold keyValues
  apply List.map_congr_left
  intro expression member
  exact cell_independent_value expression schema (independent expression member) key values env

theorem lookup_correspondence_cell (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess)
    (original : World.PolicyMap.State (List ℚ) Nat)
    (keys : ∀ access ∈ accesses, ∀ expression ∈ access.key.val,
      ExpressionIndependent (schema.key.val ++ schema.values.val) expression)
    (coordinates : ∀ access ∈ accesses, ∀ coordinate ∈ access.values.val,
      coordinate ∉ schema.key.val ++ schema.values.val)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) (lookup : LookupCorrespondence original accesses env) :
    LookupCorrespondence original accesses (cellEnvironment schema key values env) := by
  intro access member component inside
  have coordinateMember : access.values.val.getD component 0#usize ∈ access.values.val := by
    rw [List.getD_eq_getElem _ _ inside]
    exact List.getElem_mem inside
  rw [cell_environment_outside schema key values env _ (coordinates access member _ coordinateMember),
    key_values_cell schema access.key.val (keys access member) key values env]
  exact lookup access member component inside

theorem joint_lookup_conditions_native (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original : NativeMaps) (env : Std.Usize → ℚ)
    (shapes : ∀ (index : Nat) (inside : index < maps.maps.val.length), ∀ access ∈ (accessesAt native index).val,
      PolicyMapCoordinates.AccessShape (maps.maps.val[index]'inside).schema.key (maps.maps.val[index]'inside).schema.values access)
    (prior : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps native original env) :
    JointLookupConditions program maps witness native env := by
  intro index inside
  exact native_lookup_conditions program _ _ _ (original index) env (shapes index inside)
    (lookup index inside) (prior index inside)

theorem source_support_cell (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (schema : policy_map.MapSchema) (wf : TransitionWF source.transition)
    (scope : CellSourceScope program maps witness source native schema wf)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ)
    (support : SourceSupport program witness.global source env) :
    SourceSupport program witness.global source (cellEnvironment schema key values env) := by
  refine ⟨?_, ?_, ?_⟩
  · intro constraint member
    rw [constraint_cell_value program schema scope.embedding constraint (scope.premises constraint member) key values env]
    exact support.1 constraint member
  · intro constraint member
    rw [constraint_cell_value program schema scope.embedding constraint (scope.invariants constraint member) key values env]
    exact support.2.1 constraint member
  · intro expression member
    rw [cell_independent_value expression schema (scope.support expression member) key values env]
    exact support.2.2 expression member

theorem joint_lookups_cell (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (schema : policy_map.MapSchema) (wf : TransitionWF source.transition)
    (scope : CellSourceScope program maps witness source native schema wf)
    (original : NativeMaps) (key values : Nat → ℚ) (env : Std.Usize → ℚ)
    (prior : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps native original env) :
    JointLookupConditions program maps witness native (cellEnvironment schema key values env) := by
  apply joint_lookup_conditions_native program maps witness native original _ scope.shapes
  · intro index inside
    apply native_predicates_globals_congr program _ (scope.embeddings index inside) _
      (scope.predicates index inside) (original index) (dimensionEnvironment program.dimension env)
      (dimensionEnvironment program.dimension (cellEnvironment schema key values env))
    · intro coordinate member
      simp only [dimensionEnvironment, cell_global_coordinates program schema scope.embedding key values env coordinate member]
    · exact prior index inside
  · intro index inside
    exact lookup_correspondence_cell schema _ (original index) (scope.keys index inside)
      (scope.lookup_coordinates index inside) key values env (lookup index inside)

theorem original_cell_predicates (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (predicates : List Expression) (scope : ∀ predicate ∈ predicates, TemplateEstablished program schema predicate)
    (original : World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (prior : NativePredicates schema predicates (dimensionEnvironment program.dimension env) original)
    (key : List ℚ) (shape : NativeKeyShape schema key) :
    ExpressionsHold predicates (cellEnvironment schema (fun component => key.getD component 0) (original key) env) := by
  intro predicate member
  rw [← template_expression_globals_congr program schema embedding predicate (scope predicate member).2
    (fun component => key.getD component 0) (original key) (dimensionEnvironment program.dimension env) env
    (fun coordinate coordinateMember => by simp only [dimensionEnvironment, ite_eq_left (embedding.global_bound coordinate coordinateMember)])]
  exact prior key shape predicate member

theorem native_update_keys (accesses : List policy_map.MapAccess) (env : Std.Usize → ℚ) :
    (nativeUpdates accesses env).map Prod.fst = accesses.map (fun access => keyValues access.key.val env) := by
  simp only [nativeUpdates, List.map_map, Function.comp_def]

theorem original_cell_unequal (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (accesses : List policy_map.MapAccess) (predicates : List Expression)
    (predicateScope : ∀ predicate ∈ predicates, TemplateEstablished program schema predicate)
    (keys : ∀ access ∈ accesses, ∀ expression ∈ access.key.val,
      ExpressionIndependent (schema.key.val ++ schema.values.val) expression)
    (original : World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (prior : NativePredicates schema predicates (dimensionEnvironment program.dimension env) original)
    (key : List ℚ) (shape : NativeKeyShape schema key)
    (absent : key ∉ (nativeUpdates accesses env).map Prod.fst) :
    UnequalSupport schema accesses predicates .None
      (cellEnvironment schema (fun component => key.getD component 0) (original key) env) := by
  refine ⟨?_, original_cell_predicates program schema embedding predicates predicateScope original env prior key shape⟩
  intro access member
  rw [template_key_cell program schema embedding key shape,
    key_values_cell schema access.key.val (keys access member)]
  intro same
  apply absent
  rw [native_update_keys]
  exact List.mem_map.mpr ⟨access, member, same.symm⟩

section Event

variable (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
  (witness : policy_map_program.MapInvariantWitness) (event map : Std.Usize)
  (hevent : event.val < program.events.val.length) (hnative : event.val < maps.events.val.length)
  (hmap : map.val < maps.maps.val.length)
  (wf : TransitionWF (program.events.val[event.val]'hevent).transition)

local notation "source" => program.events.val[event.val]'hevent
local notation "native" => maps.events.val[event.val]'hnative
local notation "schema" => policy_map_program.MapDeclaration.schema (maps.maps.val[map.val]'hmap)
local notation "accesses" => accessesAt native map.val
local notation "predicates" => predicatesAt witness map.val

theorem checked_untouched_native_cell
    (scope : CellSourceScope program maps witness source native schema wf)
    (group : policy_map.MapClaimGroup)
    (origin : CellEventOrigin program maps witness event map hevent hnative hmap wf .None group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (original : NativeMaps) (env : Std.Usize → ℚ)
    (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global source env)
    (prior : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps native original env)
    (key : List ℚ) (shape : NativeKeyShape schema key)
    (absent : key ∉ (nativeUpdates (accesses).val env).map Prod.fst) :
    ExpressionsHold (predicates).val
      (cellEnvironment schema (fun component => key.getD component 0) (original map.val key)
        (nativeEnvironment program.dimension source wf env)) := by
  let bound := cellEnvironment schema (fun component => key.getD component 0) (original map.val key) env
  have holds := joint_cell_established program maps witness event map hevent hnative hmap wf .None group origin checked bound
    (cell_box_preserved program.bounds.deref schema
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using scope.embedding.unbounded) _ _ env box)
    (source_support_cell program maps witness source native schema wf scope _ _ env support)
    (joint_lookups_cell program maps witness source native schema wf scope original _ _ env prior lookup)
    (original_cell_unequal program schema scope.embedding (accesses).val (predicates).val (scope.predicates map.val hmap)
      (scope.keys map.val hmap) (original map.val) env (prior map.val hmap) key shape absent)
  obtain ⟨substitution, actual, independent⟩ := scope.successor
  intro predicate member
  have result := holds predicate member
  simpa only [eventEnvironment, bound, template_successor_cell program source wf schema scope.embedding
    substitution actual independent predicate (scope.predicates map.val hmap predicate member).2] using result

theorem checked_selected_native_cell
    (scope : CellSourceScope program maps witness source native schema wf)
    (selected : Std.Usize) (inside : selected.val < (accesses).val.length)
    (group : policy_map.MapClaimGroup)
    (origin : CellEventOrigin program maps witness event map hevent hnative hmap wf (.Some selected) group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (original : NativeMaps) (env : Std.Usize → ℚ)
    (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global source env)
    (prior : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps native original env) :
    ExpressionsHold (predicates).val
      (cellEnvironment schema
        (fun component => (keyValues ((accesses).val[selected.val]'inside).key.val env).getD component 0)
        (World.PolicyMap.next (original map.val) (nativeUpdates (accesses).val env)
          (keyValues ((accesses).val[selected.val]'inside).key.val env))
        (nativeEnvironment program.dimension source wf env)) := by
  have holds := joint_cell_established program maps witness event map hevent hnative hmap wf (.Some selected)
    group origin checked env box support
    (joint_lookup_conditions_native program maps witness native original env scope.shapes prior lookup) trivial
  simp only [eventEnvironment, dite_eq_left inside] at holds
  rw [successor_environment_native program.dimension source wf schema (accesses).val
    ((accesses).val[selected.val]'inside) (original map.val) env (List.getElem_mem inside)
    (scope.shapes map.val hmap _ (List.getElem_mem inside)) (lookup map.val hmap)] at holds
  exact holds

/-- The actual joint frame group supplies the unchanged contribution for an arbitrary
untouched native key, including the change in global state. -/
theorem checked_native_frame
    (scope : CellSourceScope program maps witness source native schema wf)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup)
    (origin : JointFrameOrigin program maps witness event map hevent hnative hmap wf aggregate group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (original : NativeMaps) (env : Std.Usize → ℚ)
    (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global source env)
    (prior : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps native original env)
    (key : List ℚ) (shape : NativeKeyShape schema key)
    (absent : key ∉ (nativeUpdates (accesses).val env).map Prod.fst) :
    cellContribution schema aggregate.contribution (nativeEnvironment program.dimension source wf env)
      key (original map.val key) =
    cellContribution schema aggregate.contribution (dimensionEnvironment program.dimension env)
      key (original map.val key) := by
  let bound := cellEnvironment schema (fun component => key.getD component 0) (original map.val key) env
  have frame := joint_frame_established program maps witness event map hevent hnative hmap wf aggregate group origin checked bound
    (cell_box_preserved program.bounds.deref schema
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using scope.embedding.unbounded) _ _ env box)
    (source_support_cell program maps witness source native schema wf scope _ _ env support)
    (joint_lookups_cell program maps witness source native schema wf scope original _ _ env prior lookup)
    (original_cell_unequal program schema scope.embedding (accesses).val (predicates).val (scope.predicates map.val hmap)
      (scope.keys map.val hmap) (original map.val) env (prior map.val hmap) key shape absent)
  obtain ⟨base, _executed, meaning, _appended, _supportMeaning⟩ := origin
  obtain ⟨substitution, actual, independent⟩ := scope.successor
  change expressionValue aggregate.contribution (nativeEnvironment program.dimension source wf
      (cellEnvironment schema (fun component => key.getD component 0) (original map.val key) env)) =
    expressionValue aggregate.contribution
      (cellEnvironment schema (fun component => key.getD component 0) (original map.val key) env) at frame
  rw [template_successor_cell program source wf schema scope.embedding substitution actual independent
    aggregate.contribution meaning.template.2,
    template_expression_globals_congr program schema scope.embedding aggregate.contribution meaning.template.2
      (fun component => key.getD component 0) (original map.val key) env (dimensionEnvironment program.dimension env)
      (fun coordinate member => by simp only [dimensionEnvironment, ite_eq_left (scope.embedding.global_bound coordinate member)])] at frame
  exact frame

theorem checked_native_frame_next
    (scope : CellSourceScope program maps witness source native schema wf)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup)
    (origin : JointFrameOrigin program maps witness event map hevent hnative hmap wf aggregate group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (original : NativeMaps) (env : Std.Usize → ℚ)
    (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global source env)
    (prior : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps native original env)
    (key : List ℚ) (shape : NativeKeyShape schema key)
    (absent : key ∉ (nativeUpdates (accesses).val env).map Prod.fst) :
    cellContribution schema aggregate.contribution (nativeEnvironment program.dimension source wf env)
      key (World.PolicyMap.next (original map.val) (nativeUpdates (accesses).val env) key) =
    cellContribution schema aggregate.contribution (dimensionEnvironment program.dimension env)
      key (original map.val key) := by
  rw [World.PolicyMap.next_unselected (original map.val) (nativeUpdates (accesses).val env) key absent]
  exact checked_native_frame program maps witness event map hevent hnative hmap wf scope aggregate group
    origin checked original env box support prior lookup key shape absent

/-- Every original access and the arbitrary unequal-key group are consumed. Aliased
accesses share one native old cell and their increments add before the invariant is read. -/
theorem checked_event_native_predicates
    (scope : CellSourceScope program maps witness source native schema wf)
    (capacity : (accesses).val.length < Usize.max)
    (selectedGroups : ∀ (selected : Std.Usize), selected.val < (accesses).val.length →
      ∃ group : policy_map.MapClaimGroup,
        CellEventOrigin program maps witness event map hevent hnative hmap wf (.Some selected) group ∧
        GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (untouchedGroup : policy_map.MapClaimGroup)
    (untouchedOrigin : CellEventOrigin program maps witness event map hevent hnative hmap wf .None untouchedGroup)
    (untouchedChecked : GroupThrough untouchedGroup.state.deref untouchedGroup.claims untouchedGroup.claims.targets.val.length)
    (original : NativeMaps) (env : Std.Usize → ℚ)
    (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global source env)
    (prior : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps native original env) :
    NativePredicates schema (predicates).val (nativeEnvironment program.dimension source wf env)
      (World.PolicyMap.next (original map.val) (nativeUpdates (accesses).val env)) := by
  classical
  intro key shape
  by_cases present : key ∈ (nativeUpdates (accesses).val env).map Prod.fst
  · rw [native_update_keys] at present
    obtain ⟨access, member, same⟩ := List.mem_map.mp present
    obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp member
    have small : index < 2 ^ UScalarTy.Usize.numBits := by
      have h := lt_trans inside capacity
      rw [Usize.max, Usize.numBits] at h
      omega
    let selected : Std.Usize := UScalar.ofNatCore index small
    have selectedValue : selected.val = index := rfl
    have selectedInside : selected.val < (accesses).val.length := by simpa only [selectedValue] using inside
    obtain ⟨group, origin, checked⟩ := selectedGroups selected selectedInside
    have holds := checked_selected_native_cell program maps witness event map hevent hnative hmap wf scope
      selected selectedInside group origin checked original env box support prior lookup
    simpa only [selectedValue, atIndex, same] using holds
  · rw [World.PolicyMap.next_unselected (original map.val) (nativeUpdates (accesses).val env) key present]
    exact checked_untouched_native_cell program maps witness event map hevent hnative hmap wf scope
      untouchedGroup untouchedOrigin untouchedChecked original env box support prior lookup key shape present

end Event

end SemArb.Realization.PolicyMapEventSoundness
