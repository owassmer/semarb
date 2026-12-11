import SemArb.Realization.PolicyMapAggregateSoundness
import SemArb.Realization.PolicyMapEventSoundness

/-! The aggregate induction consumes both actual checked groups: the coordinate-change
equality and the arbitrary untouched-cell contribution frame. The source scope supplies
the coordinate independence used to apply that frame to each original owned key. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace SemArb.Realization.PolicyMapCheckedAggregate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapAggregate
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSupport
open SemArb.Realization.PolicyMapGlobalResources SemArb.Realization.PolicyMapJointResources
open SemArb.Realization.PolicyMapAggregateResources SemArb.Realization.PolicyMapAggregateSoundness
open SemArb.Realization.PolicyMapEventSoundness
open scoped BigOperators

theorem checked_aggregate_owned_correspondence (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (B C D L : Nat)
    (budget : GlobalEventBudget program maps witness
      (program.events.val[event.val]'hevent) (maps.events.val[event.val]'hnative) B C D L)
    (scope : CellSourceScope program maps witness
      (program.events.val[event.val]'hevent) (maps.events.val[event.val]'hnative)
      (maps.maps.val[map.val]'hmap).schema budget.transition)
    (aggregate : policy_map.MapAggregate) (aggregateGroup frameGroup : policy_map.MapClaimGroup)
    (aggregateOrigin : AggregateEventOrigin program maps witness event
      (program.events.val[event.val]'hevent) budget.transition (maps.maps.val[map.val]'hmap).schema
      (accessesAt (maps.events.val[event.val]'hnative) map.val) aggregate aggregateGroup)
    (aggregateChecked : GroupThrough aggregateGroup.state.deref aggregateGroup.claims aggregateGroup.claims.targets.val.length)
    (frameOrigin : JointFrameOrigin program maps witness event map hevent hnative hmap budget.transition aggregate frameGroup)
    (frameChecked : GroupThrough frameGroup.state.deref frameGroup.claims frameGroup.claims.targets.val.length)
    (original : NativeMaps) (env : Std.Usize → ℚ) (owned : Finset (List ℚ))
    (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global (program.events.val[event.val]'hevent) env)
    (predicates : JointNativePredicates program maps witness original env)
    (lookup : JointLookupCorrespondence maps (maps.events.val[event.val]'hnative) original env)
    (keyShapes : ∀ key ∈ owned, NativeKeyShape (maps.maps.val[map.val]'hmap).schema key)
    (included : (Finset.range (accessesAt (maps.events.val[event.val]'hnative) map.val).val.length).image
      (nativeKeyAt (accessesAt (maps.events.val[event.val]'hnative) map.val).val env) ⊆ owned)
    (prior : env aggregate.coordinate =
      ∑ key ∈ owned, cellContribution (maps.maps.val[map.val]'hmap).schema aggregate.contribution
        (dimensionEnvironment program.dimension env) key (original map.val key)) :
    nativeEnvironment program.dimension (program.events.val[event.val]'hevent) budget.transition env
        aggregate.coordinate =
      ∑ key ∈ owned, cellContribution (maps.maps.val[map.val]'hmap).schema aggregate.contribution
        (nativeEnvironment program.dimension (program.events.val[event.val]'hevent) budget.transition env)
        key (World.PolicyMap.next (original map.val)
          (nativeUpdates (accessesAt (maps.events.val[event.val]'hnative) map.val).val env) key) := by
  apply aggregate_owned_correspondence program maps witness event hevent hnative B C D L budget
    (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
    aggregate aggregateGroup aggregateOrigin aggregateChecked (original map.val) env owned box support
    (joint_lookup_conditions_native program maps witness (maps.events.val[event.val]'hnative)
      original env scope.shapes predicates lookup)
    (lookup map.val hmap) included prior
  intro key member absent
  apply checked_native_frame_next program maps witness event map hevent hnative hmap budget.transition
    scope aggregate frameGroup frameOrigin frameChecked original env box support predicates lookup key (keyShapes key member)
  intro present
  exact absent ((touched_native_key_iff (accessesAt (maps.events.val[event.val]'hnative) map.val).val env key).mpr present)

end SemArb.Realization.PolicyMapCheckedAggregate
