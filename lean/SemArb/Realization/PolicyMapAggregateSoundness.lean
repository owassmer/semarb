import SemArb.Realization.PolicyMapAggregateResources
import SemArb.Realization.PolicyMapSemantics

/-! A checked aggregate equality binds the original global coordinate to the actual
simultaneous native-map change. Full owned-value correspondence additionally consumes
the prior correspondence and the checked contribution frame for untouched owned keys. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapAggregateSoundness

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyEvent SemArb.Realization.PolicyEventUpdate
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapAggregate SemArb.Realization.PolicyMapAggregateResources
open SemArb.Realization.PolicyMapProgramClaims SemArb.Realization.PolicyMapSemantics
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSupport
open SemArb.Realization.PolicyMapGlobalResources
open scoped BigOperators

theorem touched_native_key_iff (accesses : List policy_map.MapAccess) (env : Std.Usize → ℚ)
    (key : List ℚ) :
    key ∈ (Finset.range accesses.length).image (nativeKeyAt accesses env) ↔
      key ∈ (nativeUpdates accesses env).map Prod.fst := by
  simp only [nativeUpdates, List.map_map, Function.comp_def]
  constructor
  · intro touched
    obtain ⟨index, member, equal⟩ := Finset.mem_image.mp touched
    have inside := Finset.mem_range.mp member
    apply List.mem_map.mpr
    refine ⟨accesses[index]'inside, List.getElem_mem inside, ?_⟩
    simpa only [nativeKeyAt, dite_eq_left inside] using equal
  · intro member
    obtain ⟨access, member, equal⟩ := List.mem_map.mp member
    obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp member
    apply Finset.mem_image.mpr
    refine ⟨index, Finset.mem_range.mpr inside, ?_⟩
    simpa only [nativeKeyAt, dite_eq_left inside] using equal

theorem aggregate_difference_value (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (wf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (aggregate : policy_map.MapAggregate) (update : policy_invariant.EventUpdate) (change : Expression)
    (coordinate : aggregate.coordinate.val < program.dimension.val)
    (updated : EventUpdateResult program.dimension source.updated.deref source.transition wf (.Some update))
    (changed : AggregateResult program source wf schema accesses aggregate.contribution 0 (.Some change))
    (env : Std.Usize → ℚ) :
    expressionValue (aggregateDifference update aggregate.coordinate change) env =
      nativeEnvironment program.dimension source wf env aggregate.coordinate - env aggregate.coordinate -
        aggregatePrefixValue program.dimension source wf schema accesses.val aggregate.contribution
          accesses.val.length env := by
  have substitutions := updated.2.2.1
  have inside : aggregate.coordinate.val < update.substitution.val.length := by
    rw [substitutions.1]
    exact coordinate
  have nextMeaning := substitutions.2.2.1 aggregate.coordinate inside
  have inputMeaning : Represents (.Input aggregate.coordinate) (fun env => env aggregate.coordinate) :=
    ⟨trivial, fun _ => rfl⟩
  have difference := represents_subtract _ _ _ _
    (represents_subtract _ _ _ _ nextMeaning inputMeaning) changed.2.1
  have original := represents_value _ _ difference env
  simpa only [aggregateDifference, expressionAt, List.getD_eq_getElem _ _ inside,
    alloc.vec.Vec.deref, Slice.from_val, nativeEnvironment, ite_eq_left coordinate] using original

/-- The equality is applied under all original source and joint lookup premises.
Its global update and unique-key change both use the same original environment. -/
theorem aggregate_coordinate_established (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (B C D L : Nat)
    (budget : GlobalEventBudget program maps witness
      (program.events.val[event.val]'hevent) (maps.events.val[event.val]'hnative) B C D L)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup)
    (origin : AggregateEventOrigin program maps witness event (program.events.val[event.val]'hevent)
      budget.transition schema accesses aggregate group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global (program.events.val[event.val]'hevent) env)
    (lookups : JointLookupConditions program maps witness (maps.events.val[event.val]'hnative) env) :
    nativeEnvironment program.dimension (program.events.val[event.val]'hevent) budget.transition env
        aggregate.coordinate =
      env aggregate.coordinate + aggregatePrefixValue program.dimension
        (program.events.val[event.val]'hevent) budget.transition schema accesses.val aggregate.contribution
        accesses.val.length env := by
  obtain ⟨base, update, change, coordinate, baseRun, _updateRun, updated,
    _changeRun, changed, _equalityRun, equality⟩ := origin
  have baseMeaning := map_global_event_claims_spec program maps witness event hevent hnative
    budget.transition budget.maintenance B C L D budget.original budget.support.map_length
    budget.support.access_shape budget.support.predicate_shape budget.support.lookups
    budget.support.lookup_count budget.support.group.premise_length
  rw [baseRun, spec_ok] at baseMeaning
  have targets := map_group_holds group checked env
    (by simpa only [equality.bounds, baseMeaning.bounds] using box)
    (by simpa only [equality.state, equality.premises, baseMeaning.state] using
      baseMeaning.premises env support lookups)
  have zero := (equality_targets_hold_iff base (aggregateDifference update aggregate.coordinate change)
    0 group equality env).mp targets
  rw [aggregate_difference_value program _ budget.transition schema accesses aggregate update change
    coordinate updated changed env] at zero
  linarith

/-- Native aggregate correspondence includes every owned key. The frame is explicit:
unchanged cell storage alone does not imply an unchanged contribution when globals move. -/
theorem aggregate_owned_correspondence (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (B C D L : Nat)
    (budget : GlobalEventBudget program maps witness
      (program.events.val[event.val]'hevent) (maps.events.val[event.val]'hnative) B C D L)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup)
    (origin : AggregateEventOrigin program maps witness event (program.events.val[event.val]'hevent)
      budget.transition schema accesses aggregate group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (original : SemArb.World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (owned : Finset (List ℚ)) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global (program.events.val[event.val]'hevent) env)
    (lookups : JointLookupConditions program maps witness (maps.events.val[event.val]'hnative) env)
    (nativeLookup : LookupCorrespondence original accesses.val env)
    (included : (Finset.range accesses.val.length).image (nativeKeyAt accesses.val env) ⊆ owned)
    (prior : env aggregate.coordinate =
      ∑ key ∈ owned, cellContribution schema aggregate.contribution (dimensionEnvironment program.dimension env)
        key (original key))
    (frame : ∀ key ∈ owned,
      key ∉ (Finset.range accesses.val.length).image (nativeKeyAt accesses.val env) →
      cellContribution schema aggregate.contribution
          (nativeEnvironment program.dimension (program.events.val[event.val]'hevent) budget.transition env)
          key (SemArb.World.PolicyMap.next original (nativeUpdates accesses.val env) key) =
        cellContribution schema aggregate.contribution (dimensionEnvironment program.dimension env) key (original key)) :
    nativeEnvironment program.dimension (program.events.val[event.val]'hevent) budget.transition env
        aggregate.coordinate =
      ∑ key ∈ owned, cellContribution schema aggregate.contribution
        (nativeEnvironment program.dimension (program.events.val[event.val]'hevent) budget.transition env)
        key (SemArb.World.PolicyMap.next original (nativeUpdates accesses.val env) key) := by
  have coordinate := aggregate_coordinate_established program maps witness event hevent hnative B C D L
    budget schema accesses aggregate group origin checked env box support lookups
  obtain ⟨_base, _update, _change, _inside, _baseRun, _updateRun, _updated,
    _changeRun, changed, _equalityRun, _equality⟩ := origin
  obtain ⟨coordinates, shape⟩ := changed.1
  have prefixMeaning := aggregate_prefix_native program.dimension (program.events.val[event.val]'hevent)
    budget.transition schema accesses.val aggregate.contribution original env shape.access_shapes nativeLookup
  have whole := SemArb.World.PolicyMap.aggregate_change owned
    ((Finset.range accesses.val.length).image (nativeKeyAt accesses.val env)) included
    (fun key => cellContribution schema aggregate.contribution (dimensionEnvironment program.dimension env)
      key (original key))
    (fun key => cellContribution schema aggregate.contribution
      (nativeEnvironment program.dimension (program.events.val[event.val]'hevent) budget.transition env)
      key (SemArb.World.PolicyMap.next original (nativeUpdates accesses.val env) key)) frame
  rw [prior, prefixMeaning, ← whole] at coordinate
  linarith

end SemArb.Realization.PolicyMapAggregateSoundness
