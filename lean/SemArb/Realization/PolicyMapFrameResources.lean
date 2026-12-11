import SemArb.Realization.PolicyMapEventResources

/-! The aggregate frame's two inequality rows inherit storage from the original
successor and contribution expressions. The arbitrary native key remains unbounded. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapFrameResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgramResources SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapEventResources
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapFrame

structure MapFrameBudget (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (aggregate : policy_map.MapAggregate) (B C D F : Nat) : Prop where
  event : MapEventBudget program witness source proofs schema accesses predicates .None B C D
  contribution_wf : ScalarExprWF aggregate.contribution
  source_cost : frameSourceCost source accesses.val aggregate.contribution ≤ F
  coefficients : F + 1 ≤ B
  remainders : (B + 1) * (3 * F + 3) ≤ C
  group : GroupBudget (mapLayout program.state.val schema accesses.val).length 2
    (mapPremiseBound program witness source accesses.val predicates.val) program.bounds.val.length proofs.val.length B C proofs.val

theorem frame_group_resources (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition)
    (hm : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup) (B C D F : Nat)
    (hr : MapFrameBudget program witness source proofs schema accesses predicates aggregate B C D F)
    (hg : FrameGroupEstablished program witness source hwf schema accesses predicates aggregate group) :
    GroupResources group.state.deref group.claims proofs B C := by
  have hp := event_premises_storage program witness source hwf hm proofs schema accesses predicates .None
    group.state group.claims.premises B C D hr.event hg.state hg.premise_origin
  obtain ⟨expression, positive, negative, _hwf, hcost, htargets, hforms⟩ := hg.target_origin
  have ht : ConstraintsStorage B C group.claims.targets.val := by
    rw [htargets]
    exact equality_forms_storage group.state.val expression positive negative B C F hforms
      (le_trans hcost hr.source_cost) hr.coefficients hr.remainders
  apply group_resources_of_budget group.state.deref group.claims proofs
    (mapLayout program.state.val schema accesses.val).length 2
    (mapPremiseBound program witness source accesses.val predicates.val)
    program.bounds.val.length proofs.val.length B C hr.group ht hp.2
    (by simpa only [hg.bounds] using hr.event.bounds) hr.event.proof_resources
  · have hstate := hg.state.coordinates.layout
    simpa only [alloc.vec.Vec.deref, Slice.from_val, hstate] using
      (le_refl (mapLayout program.state.val schema accesses.val).length)
  · exact le_of_eq hg.target_count
  · exact hp.1
  · exact le_of_eq (congrArg (fun bounds => bounds.val.length) hg.bounds)
  · exact le_refl _

theorem map_value_frame_resources_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (hm : ∀ cash ∈ (program.events.val[event.val]'hevent).cash.val, InputsWF cash.required.deref.val)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (aggregate : policy_map.MapAggregate) (B C D F : Nat)
    (hr : MapFrameBudget program witness (program.events.val[event.val]'hevent)
      proofs schema accesses predicates aggregate B C D F) :
    policy_map.map_value_frame program witness schema accesses predicates event aggregate ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ := by
  apply spec_mono (map_value_frame_spec program witness event hevent hwf hm proofs schema accesses predicates
    aggregate B C D hr.event.toMapEventSourceStorage hr.contribution_wf (by
      have := hr.source_cost
      have := hr.coefficients
      have := hr.event.coefficient_capacity
      have := hr.event.coefficient_bound
      omega))
  intro result hresult
  cases result with
  | None => trivial
  | Some group =>
    exact frame_group_resources program witness _ hwf hm proofs schema accesses predicates
      aggregate group B C D F hr hresult

end SemArb.Realization.PolicyMapFrameResources
