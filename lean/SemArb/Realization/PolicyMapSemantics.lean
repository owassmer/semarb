import SemArb.Realization.PolicyMapTrace
import SemArb.Realization.PolicyMapInitialNative
import SemArb.Realization.PolicyMapFrame

/-! Checked native groups imply their original initial, induction and aggregate-frame
claims. Lookup premises follow from the same original map; they do not add restrictions
to the source event support. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapSemantics

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyProgram
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyMapVerification SemArb.Realization.PolicyMapTrace
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapAlias
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSupport
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapInitialClaims
open SemArb.Realization.PolicyMapAggregate SemArb.Realization.PolicyMapFrame


theorem map_group_holds (group : policy_map.MapClaimGroup)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains group.claims.bounds.deref env)
    (premises : ConstraintsHold group.state.val group.claims.premises.val env) :
    ConstraintsHold group.state.val group.claims.targets.val env := by
  simpa only [alloc.vec.Vec.deref, Slice.from_val] using
    group_through_holds group.state.deref group.claims checked env box
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using premises)

theorem initial_cell_established (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (predicates : Slice Expression) (selected : opt.Opt Std.Usize)
    (group : policy_map.MapClaimGroup)
    (meaning : InitialGroupEstablished program schema predicates selected group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : InitialSupport program env) (outside : DefaultSupport schema selected env) :
    ExpressionsHold predicates.val (initialEnvironment program.dimension schema selected env) := by
  apply (meaning.targets env).mp
  apply map_group_holds group checked env
  · simpa only [meaning.bounds] using box
  · exact (meaning.premises env).mpr ⟨support, outside⟩

theorem event_cell_established (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (selected : opt.Opt Std.Usize) (group : policy_map.MapClaimGroup)
    (meaning : EventGroupEstablished program witness source hwf schema accesses predicates selected group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness source env)
    (lookups : LookupConditions program schema accesses.val predicates.val env)
    (outside : UnequalSupport schema accesses.val predicates.val selected env) :
    ExpressionsHold predicates.val (eventEnvironment program.dimension source hwf schema accesses.val selected env) := by
  apply (meaning.targets env).mp
  apply map_group_holds group checked env
  · simpa only [meaning.bounds] using box
  · exact meaning.premises env support lookups outside

theorem aggregate_frame_established (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup)
    (meaning : FrameGroupEstablished program witness source hwf schema accesses predicates aggregate group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness source env)
    (lookups : LookupConditions program schema accesses.val predicates.val env)
    (outside : UnequalSupport schema accesses.val predicates.val .None env) :
    expressionValue aggregate.contribution (nativeEnvironment program.dimension source hwf env) =
      expressionValue aggregate.contribution env := by
  apply (meaning.targets env).mp
  apply map_group_holds group checked env
  · simpa only [meaning.bounds] using box
  · exact meaning.premises env support lookups outside

theorem global_event_established (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (hwf : TransitionWF source.transition)
    (hm : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (group : policy_map.MapClaimGroup)
    (meaning : GlobalEventGroupEstablished program maps witness source native hwf hm group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global source env)
    (lookups : JointLookupConditions program maps witness native env) :
    ConstraintsHold program.state.val (invariantList program witness.global)
      (PolicyEventClaims.eventNext source hwf env) ∧
    ∀ (j : Nat) (hj : j < source.cash.val.length),
      PolicyEventClaims.CashMaintained source hwf (source.cash.val[j]'hj) (hm _ (List.getElem_mem hj)) env := by
  apply meaning.targets env
  · have holds := map_group_holds group checked env
      (by simpa only [meaning.bounds] using box)
      (by simpa only [meaning.state] using meaning.premises env support lookups)
    simpa only [meaning.state] using holds
  · exact support.2.1

def NativePredicates (schema : policy_map.MapSchema) (predicates : List Expression)
    (global : Std.Usize → ℚ) (native : World.PolicyMap.State (List ℚ) Nat) : Prop :=
  ∀ key, NativeKeyShape schema key → ExpressionsHold predicates
    (cellEnvironment schema (fun component => key.getD component 0) (native key) global)

/-- All lookup instances are consequences of one native map predicate. Repeated keys
refer to that same map cell, so their equalities need no extra market assumption. -/
theorem native_lookup_conditions (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (accesses : List policy_map.MapAccess) (predicates : List Expression)
    (original : World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (shapes : ∀ access ∈ accesses, AccessShape schema.key schema.values access)
    (lookup : LookupCorrespondence original accesses env)
    (invariant : NativePredicates schema predicates (dimensionEnvironment program.dimension env) original) :
    LookupConditions program schema accesses predicates env := by
  refine ⟨lookup_correspondence_aliases accesses original env lookup, ?_⟩
  intro access member
  rw [lookup_environment_native program.dimension schema accesses access original env member
    (shapes access member) lookup]
  apply invariant
  simpa only [NativeKeyShape, keyValues, List.length_map] using (shapes access member).1

theorem selected_native_cell (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (index : Std.Usize) (inside : index.val < accesses.val.length) (group : policy_map.MapClaimGroup)
    (meaning : EventGroupEstablished program witness source hwf schema accesses predicates (.Some index) group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (original : World.PolicyMap.State (List ℚ) Nat) (env : Std.Usize → ℚ)
    (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness source env)
    (shapes : ∀ access ∈ accesses.val, AccessShape schema.key schema.values access)
    (lookup : LookupCorrespondence original accesses.val env)
    (invariant : NativePredicates schema predicates.val (dimensionEnvironment program.dimension env) original) :
    ExpressionsHold predicates.val
      (cellEnvironment schema
        (fun component => (keyValues (accesses.val[index.val]'inside).key.val env).getD component 0)
        (World.PolicyMap.next original (nativeUpdates accesses.val env)
          (keyValues (accesses.val[index.val]'inside).key.val env))
        (nativeEnvironment program.dimension source hwf env)) := by
  have result := event_cell_established program witness source hwf schema accesses predicates (.Some index)
    group meaning checked env box support
    (native_lookup_conditions program schema accesses.val predicates.val original env shapes lookup invariant)
    trivial
  simp only [eventEnvironment, dite_eq_left inside] at result
  rw [successor_environment_native program.dimension source hwf schema accesses.val
    (accesses.val[index.val]'inside) original env (List.getElem_mem inside)
    (shapes _ (List.getElem_mem inside)) lookup] at result
  exact result

end SemArb.Realization.PolicyMapSemantics
