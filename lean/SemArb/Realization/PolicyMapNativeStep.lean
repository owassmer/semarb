import SemArb.Realization.PolicyMapEmbedding

/-! Binding an arbitrary native cell commutes with the original global successor on
every coordinate an admitted map predicate can read. The selected and unselected cases
then refer to one simultaneous native map transition. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapNativeStep

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyMapSemantics
open SemArb.Realization.PolicyMapEmbedding SemArb.Realization.PolicyMapLookup
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapEventClaims
open SemArb.Realization.PolicyMapUnequal

theorem original_coordinate_value (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (wf : TransitionWF source.transition)
    (substitution : alloc.vec.Vec Expression)
    (original : OriginalSuccessorResult program source wf (.Some substitution))
    (env : Std.Usize → ℚ) (coordinate : Std.Usize) (inside : coordinate.val < program.dimension.val) :
    expressionValue (expressionAt substitution.val coordinate.val) env =
      nativeEnvironment program.dimension source wf env coordinate := by
  have stored : coordinate.val < substitution.val.length := by rw [original.2.2.2.1]; exact inside
  rw [expressionAt, List.getD_eq_getElem _ _ stored]
  simpa only [nativeEnvironment, ite_eq_left inside] using
    represents_value _ _ (original.2.2.2.2.2.1 coordinate stored) env

theorem global_successor_cell_independent (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (wf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (substitution : alloc.vec.Vec Expression)
    (original : OriginalSuccessorResult program source wf (.Some substitution))
    (independent : ∀ coordinate ∈ program.state.val,
      ExpressionIndependent (schema.key.val ++ schema.values.val)
        (expressionAt substitution.val coordinate.val))
    (key values : Nat → ℚ) (env : Std.Usize → ℚ)
    (coordinate : Std.Usize) (member : coordinate ∈ program.state.val) :
    nativeEnvironment program.dimension source wf (cellEnvironment schema key values env) coordinate =
      nativeEnvironment program.dimension source wf env coordinate := by
  rw [← original_coordinate_value program source wf substitution original _ coordinate
      (embedding.global_bound coordinate member),
    ← original_coordinate_value program source wf substitution original env coordinate
      (embedding.global_bound coordinate member)]
  exact cell_independent_value _ schema (independent coordinate member) key values env

theorem template_successor_frame (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (wf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (updated : ∀ coordinate ∈ source.updated.val, coordinate ∈ program.state.val)
    (env : Std.Usize → ℚ) (coordinate : Std.Usize)
    (member : coordinate ∈ schema.key.val ++ schema.values.val) :
    nativeEnvironment program.dimension source wf env coordinate = env coordinate := by
  have inside : coordinate.val < program.dimension.val := by
    rcases List.mem_append.mp member with key | value
    · exact embedding.key_bound coordinate key
    · exact embedding.value_bound coordinate value
  have outside : coordinate ∉ source.updated.val := by
    intro inUpdated
    exact embedding.global_separate (updated coordinate inUpdated) member
  simp only [nativeEnvironment, ite_eq_left inside]
  exact nativeNext_frame source.updated.val source.transition wf source.updated.val.length (le_refl _) coordinate outside env

theorem cell_environment_globals_congr (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (key values : Nat → ℚ) (left right : Std.Usize → ℚ)
    (globals : ∀ coordinate ∈ program.state.val, left coordinate = right coordinate)
    (coordinate : Std.Usize) (member : coordinate ∈ templateCoordinates program schema) :
    cellEnvironment schema key values left coordinate = cellEnvironment schema key values right coordinate := by
  simp only [templateCoordinates, List.mem_append] at member
  rcases member with (global | keyMember) | valueMember
  · rw [cell_global_coordinates program schema embedding key values left coordinate global,
      cell_global_coordinates program schema embedding key values right coordinate global, globals coordinate global]
  · obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp keyMember
    have hl := cell_environment_key schema embedding.key_unique embedding.separate key values left index inside
    have hr := cell_environment_key schema embedding.key_unique embedding.separate key values right index inside
    simp only [List.getD_eq_getElem _ _ inside, atIndex] at hl hr
    exact hl.trans hr.symm
  · obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp valueMember
    have hl := cell_environment_value schema embedding.value_unique key values left index inside
    have hr := cell_environment_value schema embedding.value_unique key values right index inside
    simp only [List.getD_eq_getElem _ _ inside, atIndex] at hl hr
    exact hl.trans hr.symm

theorem template_expression_globals_congr (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (expression : Expression) (scope : StateExpression (templateCoordinates program schema) expression)
    (key values : Nat → ℚ) (left right : Std.Usize → ℚ)
    (globals : ∀ coordinate ∈ program.state.val, left coordinate = right coordinate) :
    expressionValue expression (cellEnvironment schema key values left) =
      expressionValue expression (cellEnvironment schema key values right) := by
  exact state_expression_value_congr expression _ scope _ _
    (cell_environment_globals_congr program schema embedding key values left right globals)

theorem template_successor_cell (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (wf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (substitution : alloc.vec.Vec Expression)
    (original : OriginalSuccessorResult program source wf (.Some substitution))
    (independent : ∀ coordinate ∈ program.state.val,
      ExpressionIndependent (schema.key.val ++ schema.values.val)
        (expressionAt substitution.val coordinate.val))
    (expression : Expression) (scope : StateExpression (templateCoordinates program schema) expression)
    (key values : Nat → ℚ) (env : Std.Usize → ℚ) :
    expressionValue expression (nativeEnvironment program.dimension source wf (cellEnvironment schema key values env)) =
      expressionValue expression (cellEnvironment schema key values (nativeEnvironment program.dimension source wf env)) := by
  apply state_expression_value_congr expression _ scope
  intro coordinate member
  simp only [templateCoordinates, List.mem_append] at member
  rcases member with (global | keyMember) | valueMember
  · rw [global_successor_cell_independent program source wf schema embedding substitution original independent
      key values env coordinate global,
      cell_global_coordinates program schema embedding key values _ coordinate global]
  · rw [template_successor_frame program source wf schema embedding original.1 _ coordinate
      (List.mem_append_left _ keyMember)]
    obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp keyMember
    have hl := cell_environment_key schema embedding.key_unique embedding.separate key values env index inside
    have hr := cell_environment_key schema embedding.key_unique embedding.separate key values
      (nativeEnvironment program.dimension source wf env) index inside
    simp only [List.getD_eq_getElem _ _ inside, atIndex] at hl hr
    exact hl.trans hr.symm
  · rw [template_successor_frame program source wf schema embedding original.1 _ coordinate
      (List.mem_append_right _ valueMember)]
    obtain ⟨index, inside, atIndex⟩ := List.mem_iff_getElem.mp valueMember
    have hl := cell_environment_value schema embedding.value_unique key values env index inside
    have hr := cell_environment_value schema embedding.value_unique key values
      (nativeEnvironment program.dimension source wf env) index inside
    simp only [List.getD_eq_getElem _ _ inside, atIndex] at hl hr
    exact hl.trans hr.symm

theorem native_predicates_globals_congr (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (embedding : TemplateEmbedding program schema)
    (predicates : List Expression) (scope : ∀ predicate ∈ predicates, TemplateEstablished program schema predicate)
    (native : World.PolicyMap.State (List ℚ) Nat) (left right : Std.Usize → ℚ)
    (globals : ∀ coordinate ∈ program.state.val, left coordinate = right coordinate)
    (invariant : NativePredicates schema predicates left native) :
    NativePredicates schema predicates right native := by
  intro key shape predicate member
  rw [← template_expression_globals_congr program schema embedding predicate (scope predicate member).2
    (fun component => key.getD component 0) (native key) left right globals]
  exact invariant key shape predicate member

end SemArb.Realization.PolicyMapNativeStep
