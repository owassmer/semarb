import SemArb.Realization.PolicyMapGlobalResources

/-! The aggregate claim compares the original simultaneous global increment with
the change over unique native keys. Its retained constructor lineage is also used by
the semantic aggregate correspondence, not merely by the storage proof. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace SemArb.Realization.PolicyMapAggregateResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgramResources SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyEventUpdate SemArb.Realization.PolicyGrowthResources
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapGlobalResources
open SemArb.Realization.PolicyMapAggregate SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapProgramClaims
open SemArb.Realization.PolicyMapSupport

def aggregateDifference (update : policy_invariant.EventUpdate) (coordinate : Std.Usize)
    (change : Expression) : Expression :=
  .Add (.Add (PolicyMapSubstitution.expressionAt update.substitution.val coordinate.val) (.Neg (.Input coordinate)))
    (.Neg change)

def aggregateDifferenceCost (source : policy_invariant.InvariantEvent)
    (accesses : List policy_map.MapAccess) (contribution : Expression) : Nat :=
  updateSourceCost 0 source.transition source.updated.val.length +
    aggregateSourceCost 0 source accesses contribution accesses.length + 5

structure AggregateEventBudget (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (map : Std.Usize) (hmap : map.val < maps.maps.val.length) (aggregate : policy_map.MapAggregate)
    (B C D L F : Nat) : Prop where
  original : GlobalEventBudget program maps witness source native B C D L
  contribution_wf : ScalarExprWF aggregate.contribution
  access_representation : ∀ access ∈ (accessesAt native map.val).val,
    AccessRepresentation access
  layout_length : (mapLayout program.state.val (maps.maps.val[map.val]'hmap).schema
    (accessesAt native map.val).val).length < Usize.max
  source_cost : aggregateDifferenceCost source (accessesAt native map.val).val aggregate.contribution ≤ F
  coefficients : F + 1 ≤ B
  remainders : (B + 1) * (3 * F + 3) ≤ C
  group : GroupBudget program.state.val.length 2 (jointPremiseBound program maps witness.global source L)
    program.bounds.val.length witness.global.proofs.val.length B C witness.global.proofs.val

def AggregateEventOrigin (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : Slice policy_map.MapAccess)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup) : Prop :=
  ∃ base update change,
    aggregate.coordinate.val < program.dimension.val ∧
    policy_map_program.map_global_event_claims program maps witness event = ok (.Some base) ∧
    policy_invariant.event_update program.dimension source.updated.deref source.transition = ok (.Some update) ∧
    EventUpdateResult program.dimension source.updated.deref source.transition hwf (.Some update) ∧
    policy_map.map_aggregate_change program event schema accesses aggregate.contribution = ok (.Some change) ∧
    AggregateResult program source hwf schema accesses aggregate.contribution 0 (.Some change) ∧
    policy_map_program.equality_targets base (aggregateDifference update aggregate.coordinate change) = ok group ∧
    EqualityTargetsEstablished base (aggregateDifference update aggregate.coordinate change) 0 group

theorem event_aggregate_claims_resources_at (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map aggregate : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (haggregate : aggregate.val < (maps.maps.val[map.val]'hmap).aggregates.val.length)
    (B C D L F : Nat)
    (hr : AggregateEventBudget program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hnative) map hmap
      ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate) B C D L F) :
    policy_map_program.event_aggregate_claims program maps witness event map aggregate ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ∧
          AggregateEventOrigin program maps witness event (program.events.val[event.val]'hevent) hr.original.transition
            (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
            ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate) group ⦄ := by
  have hm : ¬map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hmap
  have he : ¬event >= maps.events.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hnative
  have hg : ¬aggregate >= (maps.maps.val[map.val]'hmap).aggregates.len := by
    simpa [alloc.vec.Vec.len] using not_le.mpr haggregate
  have ha : map.val < (maps.events.val[event.val]'hnative).accesses.val.length := by
    rw [hr.original.support.access_shape]
    exact hmap
  unfold policy_map_program.event_aggregate_claims
  rw [ite_eq_right hm, ite_eq_right he, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hmap), ok_bind,
    ite_eq_right hg, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (maps.maps.val[map.val]'hmap).aggregates aggregate haggregate), ok_bind]
  let item := (maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate
  by_cases hbad : item.coordinate >= program.dimension
  · simp only [item, hbad, ↓reduceIte, spec_ok]
  · rw [ite_eq_right hbad]
    have hcoordinate : item.coordinate.val < program.dimension.val := by
      have : ¬item.coordinate.val ≥ program.dimension.val := hbad
      omega
    apply WP.spec_bind (spec_with_eq _ _ (map_global_event_resources_spec program maps witness event hevent hnative
      B C D L hr.original))
    intro baseResult hbase
    cases baseResult with
    | None => simp
    | Some base =>
      obtain ⟨hbaseRun, hbaseResources, hbaseCount, hbaseState, hbaseBounds⟩ := hbase
      dsimp only
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec program.events event hevent), ok_bind]
      apply WP.spec_bind (spec_with_eq _ _ (event_update_spec program.dimension
        (program.events.val[event.val]'hevent).updated.deref (program.events.val[event.val]'hevent).transition
        hr.original.transition hr.original.original.dimension
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hr.original.original.updated_length)
        (fun path hp => by have := hr.original.original.posting_length path hp; omega)))
      intro updateResult hupdate
      cases updateResult with
      | None => simp
      | Some update =>
        obtain ⟨hupdateRun, hupdate⟩ := hupdate
        dsimp only
        rw [alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events event hnative), ok_bind,
          alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (maps.events.val[event.val]'hnative).accesses map ha), ok_bind]
        have hae : accessesAt (maps.events.val[event.val]'hnative) map.val =
            ((maps.events.val[event.val]'hnative).accesses.val[map.val]'ha).deref := by
          simp only [accessesAt, List.getD_eq_getElem _ _ ha]
        rw [← hae]
        apply WP.spec_bind (spec_with_eq _ _ (map_aggregate_change_spec program event hevent hr.original.transition
          (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
          item.contribution 0 hr.contribution_wf hr.access_representation hr.original.original.dimension
          (hr.original.support.lookups map.val hmap).access_length hr.layout_length
          hr.original.original.updated_length (fun path hp => by have := hr.original.original.posting_length path hp; omega)))
        intro changeResult hchange
        cases changeResult with
        | None => simp
        | Some change =>
          obtain ⟨hchangeRun, hchange⟩ := hchange
          dsimp only
          have hindex : item.coordinate.val < update.substitution.val.length := by
            rw [hupdate.2.2.1.1]
            exact hcoordinate
          rw [alloc.vec.Vec.index_slice_index,
            eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec update.substitution item.coordinate hindex), ok_bind]
          simp only [subtract_expression_eq, ok_bind]
          have hexpression : aggregateDifference update item.coordinate change =
              .Add (.Add (update.substitution.val[item.coordinate.val]'hindex) (.Neg (.Input item.coordinate)))
                (.Neg change) := by
            simp only [aggregateDifference, PolicyMapSubstitution.expressionAt, List.getD_eq_getElem _ _ hindex]
          rw [← hexpression]
          have hdiffWF : ScalarExprWF (aggregateDifference update item.coordinate change) := by
            rw [hexpression]
            exact ⟨⟨hupdate.2.2.1.2.1 _ (List.getElem_mem hindex), trivial⟩, hchange.2.1.1⟩
          have hdiffCost : expressionCost 0 (aggregateDifference update item.coordinate change) ≤ F := by
            have hs := hupdate.2.2.1.2.2.2 0 _ (List.getElem_mem hindex)
            have hc := hchange.2.2
            have hf := hr.source_cost
            rw [hexpression]
            simp only [expressionCost]
            unfold aggregateDifferenceCost at hf
            simp only [item, alloc.vec.Vec.deref, Slice.from_val] at hs hc ⊢
            nlinarith
          have hform := form_cap_from_syntax (aggregateDifference update item.coordinate change)
          apply WP.spec_bind (spec_with_eq _ _ (equality_targets_spec base
            (aggregateDifference update item.coordinate change) 0 hdiffWF
            (by simpa only [hbaseState] using hr.original.original.state_length)
            (by have := hr.coefficients; have := hr.original.original.coefficient_capacity
                have := hr.original.original.coefficient_bound; omega)))
          intro output ⟨houtputRun, houtput⟩
          rw [spec_ok]
          refine ⟨?_, base, update, change, hcoordinate, hbaseRun, hupdateRun, hupdate,
            hchangeRun, hchange, houtputRun, houtput⟩
          obtain ⟨positive, negative, htargets, hforms⟩ := houtput.forms
          apply group_resources_of_budget output.state.deref output.claims witness.global.proofs.deref
            program.state.val.length 2 (jointPremiseBound program maps witness.global (program.events.val[event.val]'hevent) L)
            program.bounds.val.length witness.global.proofs.val.length B C hr.group
            (by
              rw [htargets]
              exact equality_forms_storage base.state.val _ positive negative B C F
                hforms hdiffCost hr.coefficients hr.remainders)
            (by
              rw [houtput.premises]
              exact fun row hrow => ⟨hbaseResources.premises row hrow, hbaseResources.premise_cost row hrow⟩)
            (by simpa only [houtput.bounds] using hbaseResources.bounds) hbaseResources.proof_resources
          · simp only [alloc.vec.Vec.deref, Slice.from_val, houtput.state, hbaseState, le_refl]
          · simp only [htargets, List.length_cons, List.length_nil, le_refl]
          · simpa only [houtput.premises] using hbaseCount
          · simp only [houtput.bounds, hbaseBounds, le_refl]
          · simp only [alloc.vec.Vec.deref, Slice.from_val, le_refl]

end SemArb.Realization.PolicyMapAggregateResources
