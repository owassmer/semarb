import SemArb.Realization.PolicyMapAdmission
import SemArb.Realization.PolicyMapEventSoundness

/-! The native cell scope is earned by the executable admission and claim constructors.
Template bounds come from claim_state, global predicate scope from invariant_constraints,
and every event independence and lookup separation from map_program_valid. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapCellSource

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyExpression
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapCollections
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapPremises
open SemArb.Realization.PolicyMapIndependence SemArb.Realization.PolicyMapAccessScope
open SemArb.Realization.PolicyMapAdmission SemArb.Realization.PolicyMapSupport
open SemArb.Realization.PolicyMapEmbedding SemArb.Realization.PolicyMapJointResources
open SemArb.Realization.PolicyMapEventSoundness

theorem state_expression_free (expression : Expression) (state : List Std.Usize)
    (scope : StateExpression state expression) (coordinate : Std.Usize) (outside : coordinate ∉ state) :
    CoordinateFree coordinate expression := by
  induction expression with
  | Const => trivial
  | Input index =>
    intro equal
    subst index
    exact outside scope
  | Add left right ihl ihr | Mul left right ihl ihr | Least left right ihl ihr | Greatest left right ihl ihr =>
    exact ⟨ihl scope.1, ihr scope.2⟩
  | Neg value ih | Round _ _ value ih => exact ih scope
  | DivOr left right fallback ihl ihr ihf => exact ⟨ihl scope.1, ihr scope.2.1, ihf scope.2.2⟩
  | IfLe left right yes no ihl ihr ihy ihn =>
    exact ⟨ihl scope.1, ihr scope.2.1, ihy scope.2.2.1, ihn scope.2.2.2⟩

theorem native_template_member (maps : policy_map_program.MapProgram)
    (index : Nat) (inside : index < maps.maps.val.length) (coordinate : Std.Usize)
    (member : coordinate ∈ (maps.maps.val[index]'inside).schema.key.val ++
      (maps.maps.val[index]'inside).schema.values.val) :
    coordinate ∈ programTemplateCoordinates maps := by
  exact List.mem_flatMap.mpr ⟨maps.maps.val[index]'inside, List.getElem_mem inside, member⟩

theorem coordinates_valid_nodup (dimension : Std.Usize) (coordinates : List Std.Usize)
    (valid : CoordinatesValid dimension coordinates) : coordinates.Nodup := by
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

theorem accesses_at_eq (native : policy_map_program.MapEvent) (index : Nat)
    (inside : index < native.accesses.val.length) :
    accessesAt native index = (native.accesses.val[index]'inside).deref := by
  simp only [accessesAt, List.getD_eq_getElem _ _ inside]

theorem admitted_predicate_scope (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (admitted : MapProgramEstablished program maps witness)
    (index : Nat) (inside : index < maps.maps.val.length)
    (predicate : Expression) (member : predicate ∈ (predicatesAt witness index).val) :
    TemplateEstablished program (maps.maps.val[index]'inside).schema predicate := by
  have hp : index < witness.predicates.val.length := by rw [admitted.predicates_shape]; exact inside
  have scope := (admitted.declarations.declarations index inside hp inside).2.1
  apply scope predicate
  simpa only [predicatesAt, List.getD_eq_getElem _ _ hp, alloc.vec.Vec.deref, Slice.from_val] using member

theorem native_lookup_member (native : policy_map_program.MapEvent)
    (index : Nat) (inside : index < native.accesses.val.length)
    (access : policy_map.MapAccess) (member : access ∈ (accessesAt native index).val)
    (coordinate : Std.Usize) (atAccess : coordinate ∈ access.values.val) :
    coordinate ∈ eventLookupCoordinates native := by
  apply List.mem_flatMap.mpr
  refine ⟨native.accesses.val[index]'inside, List.getElem_mem inside, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨access, ?_, atAccess⟩
  simpa only [accesses_at_eq native index inside, alloc.vec.Vec.deref, Slice.from_val] using member

/-- Global invariants are state-only expressions checked by the actual global claim
constructor. Since native templates are disjoint from that state, they cannot alter an
invariant remainder. This is a syntactic scope result, not an assumed invariant value. -/
theorem global_invariants_independent (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (schema : policy_map.MapSchema)
    (embedding : TemplateEmbedding program schema)
    (invariants : alloc.vec.Vec policy_invariant.StateConstraint)
    (original : ConstraintSetResult program witness (.Some invariants)) :
    ∀ constraint ∈ invariantList program witness,
      ExpressionIndependent (schema.key.val ++ schema.values.val) constraint.remainder := by
  rcases original with ⟨_, _, _, _, _, same, scopes⟩
  intro constraint member coordinate template
  apply state_expression_free constraint.remainder program.state.val
    (scopes constraint (by simpa only [same, invariantList] using member)).2 coordinate
  intro global
  exact embedding.global_separate global template

theorem cell_source_scope (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (admitted : MapProgramEstablished program maps witness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (wf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (claimStates : ∀ (index : Nat) (inside : index < maps.maps.val.length),
      ∃ state : alloc.vec.Vec Std.Usize,
        ClaimStateEstablished program (maps.maps.val[index]'inside).schema
          (accessesAt (maps.events.val[event.val]'hnative) index) state)
    (invariants : alloc.vec.Vec policy_invariant.StateConstraint)
    (global : ConstraintSetResult program witness.global (.Some invariants))
    (substitution : alloc.vec.Vec Expression)
    (successor : OriginalSuccessorResult program (program.events.val[event.val]'hevent) wf (.Some substitution)) :
    CellSourceScope program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hnative) (maps.maps.val[map.val]'hmap).schema wf := by
  let native := maps.events.val[event.val]'hnative
  let schema := (maps.maps.val[map.val]'hmap).schema
  have eventValid := admitted.events event.val hnative hevent hnative
  have allEmbeddings : ∀ (index : Nat) (inside : index < maps.maps.val.length),
      TemplateEmbedding program (maps.maps.val[index]'inside).schema := by
    intro index inside
    obtain ⟨state, actual⟩ := claimStates index inside
    exact claim_state_embedding program _ _ state actual
  have embedding : TemplateEmbedding program schema := allEmbeddings map.val hmap
  have included : ∀ coordinate ∈ schema.key.val ++ schema.values.val,
      coordinate ∈ programTemplateCoordinates maps := native_template_member maps map.val hmap
  have separate : ∀ coordinate ∈ programTemplateCoordinates maps,
      coordinate ∈ eventLookupCoordinates native → False := by
    have unique := coordinates_valid_nodup program.dimension _ eventValid.coordinates
    intro coordinate template lookup
    exact (List.nodup_append.mp unique).2.2 coordinate (List.mem_append_right _ template) coordinate lookup rfl
  obtain ⟨eventWf, independent⟩ := eventValid.original
  have eventIndependent : EventIndependent program (program.events.val[event.val]'hevent)
      (programTemplateCoordinates maps) wf := independent
  refine ⟨embedding, allEmbeddings, admitted_predicate_scope program maps witness admitted, ?_, ?_, ?_, ?_,
    global_invariants_independent program witness.global schema embedding invariants global, ?_, ?_⟩
  · intro index inside access member
    have ha : index < native.accesses.val.length := by rw [eventValid.shape]; exact inside
    obtain ⟨coordinates, actual⟩ := eventValid.maps_valid index inside ha inside
    apply actual.access_shapes access
    change access ∈ (accessesAt native index).val at member
    simpa only [accesses_at_eq native index ha, alloc.vec.Vec.deref, Slice.from_val] using member
  · intro index inside access member expression expressionMember coordinate template
    have ha : index < native.accesses.val.length := by rw [eventValid.shape]; exact inside
    change access ∈ (accessesAt native index).val at member
    have keys := (eventValid.lookups (native.accesses.val[index]'ha) (List.getElem_mem ha) access
      (by simpa only [accesses_at_eq native index ha, alloc.vec.Vec.deref, Slice.from_val] using member)).1
    exact (keys expression expressionMember).1 coordinate (included coordinate template)
  · intro index inside access member coordinate atAccess template
    have ha : index < native.accesses.val.length := by rw [eventValid.shape]; exact inside
    exact separate coordinate (included coordinate template)
      (native_lookup_member native index ha access member coordinate atAccess)
  · intro constraint member coordinate template
    exact admitted.source.2.2 constraint member coordinate (included coordinate template)
  · intro expression member coordinate template
    exact eventIndependent.support expression member coordinate (included coordinate template)
  · obtain ⟨update, actual, free⟩ := eventIndependent.update
    have represented : (program.events.val[event.val]'hevent).transition.coordinates.val.length =
          (program.events.val[event.val]'hevent).updated.val.length ∧
        StatePrefix program.dimension (program.events.val[event.val]'hevent).updated.deref
          (program.events.val[event.val]'hevent).updated.val.length ∧
        SubstitutionsThrough program.dimension (program.events.val[event.val]'hevent).updated.val
          (program.events.val[event.val]'hevent).transition wf
          (program.events.val[event.val]'hevent).updated.val.length update.substitution := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using
        And.intro actual.1 (And.intro actual.2.1 actual.2.2.1)
    refine ⟨update.substitution, ⟨successor.1, represented.1, represented.2.1, represented.2.2⟩, ?_⟩
    intro coordinate member template atTemplate
    exact free coordinate member template (included template atTemplate)

/-- An actual joint cell constructor supplies every claim-state post, and the actual
global initial constructor supplies global predicate scope. No caller supplies a free
coordinate, a box restriction, or a native invariant as an extra admission premise. -/
theorem cell_source_scope_of_origins (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (admitted : MapProgramEstablished program maps witness) (capacity : maps.maps.val.length < Usize.max)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (wf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (origins : ∀ (index : Std.Usize) (inside : index.val < maps.maps.val.length),
      ∃ group : policy_map.MapClaimGroup,
        CellEventOrigin program maps witness event index hevent hnative inside wf .None group)
    (initial : policy_invariant.InvariantClaimGroup)
    (global : InitialClaimsResult program witness.global (.Some initial))
    (substitution : alloc.vec.Vec Expression)
    (successor : OriginalSuccessorResult program (program.events.val[event.val]'hevent) wf (.Some substitution)) :
    CellSourceScope program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hnative) (maps.maps.val[map.val]'hmap).schema wf := by
  apply cell_source_scope program maps witness admitted event map hevent hnative hmap wf
    ?_ initial.targets global.1 substitution successor
  intro index inside
  have small : index < 2 ^ UScalarTy.Usize.numBits := by
    have h := lt_trans inside capacity
    rw [Usize.max, Usize.numBits] at h
    omega
  let selected : Std.Usize := UScalar.ofNatCore index small
  have selectedValue : selected.val = index := rfl
  obtain ⟨group, base, _executed, meaning, _appended, _support⟩ := origins selected
    (by simpa only [selectedValue] using inside)
  exact ⟨base.state, by simpa only [selectedValue] using meaning.state⟩

end SemArb.Realization.PolicyMapCellSource
