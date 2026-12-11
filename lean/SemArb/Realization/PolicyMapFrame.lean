import SemArb.Realization.PolicyMapEventClaims
import SemArb.Realization.PolicyMapAggregate

/-! The native-map aggregate frame is an equality under the original event support.
Its arbitrary cell remains untouched while every original order-global update occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyMapFrame

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapLookup
open SemArb.Realization.PolicyMapPremises SemArb.Realization.PolicyEventClaims

def frameSourceCost (source : policy_invariant.InvariantEvent) (accesses : List policy_map.MapAccess)
    (contribution : Expression) : Nat :=
  eventPredicateCost 0 source accesses .None contribution + expressionCost 0 contribution + 2

structure FrameGroupEstablished (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup) : Prop where
  state : ClaimStateEstablished program schema accesses group.state
  bounds : group.claims.bounds = program.bounds
  coordinate : aggregate.coordinate ∈ program.state.val
  template : TemplateEstablished program schema aggregate.contribution
  scope : ExpressionIndependent (schema.key.val ++ schema.values.val) source.transition.elapsed ∧
    ∀ expression ∈ source.transition.constraints.val,
      ExpressionIndependent (schema.key.val ++ schema.values.val) expression
  target_count : group.claims.targets.val.length = 2
  premises : ∀ env, SourceSupport program witness source env →
    LookupConditions program schema accesses.val predicates.val env →
    UnequalSupport schema accesses.val predicates.val .None env →
    ConstraintsHold group.state.val group.claims.premises.val env
  targets : ∀ env, ConstraintsHold group.state.val group.claims.targets.val env ↔
    expressionValue aggregate.contribution
        (eventEnvironment program.dimension source hwf schema accesses.val .None env) =
      expressionValue aggregate.contribution env
  target_origin : ∃ expression positive negative,
    ScalarExprWF expression ∧ expressionCost 0 expression ≤ frameSourceCost source accesses.val aggregate.contribution ∧
    group.claims.targets.val = [positive, negative] ∧
    EqualityForms group.state.val expression 0 positive negative
  premise_origin : EventPremiseOrigin program witness source schema accesses predicates group.state .None
    group.claims.premises

/-- The actual constructor retains the original premises/bounds and emits both signs of
the full successor-minus-original value. Source AST lengths supply all storage bounds. -/
theorem map_value_frame_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (hm : ∀ cash ∈ (program.events.val[event.val]'hevent).cash.val,
      InputsWF (alloc.vec.Vec.deref cash.required).val)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression)
    (aggregate : policy_map.MapAggregate) (B C D : Nat)
    (hr : MapEventSourceStorage program witness (program.events.val[event.val]'hevent)
      proofs schema accesses predicates .None B C D)
    (hcontribution : ScalarExprWF aggregate.contribution)
    (hcapacity : 2 * (frameSourceCost (program.events.val[event.val]'hevent)
      accesses.val aggregate.contribution + 2) + 4 < Usize.max) :
    policy_map.map_value_frame program witness schema accesses predicates event aggregate
      ⦃ result => match result with
        | .None => True
        | .Some group => FrameGroupEstablished program witness (program.events.val[event.val]'hevent)
            hwf schema accesses predicates aggregate group ⦄ := by
  have hlayout : program.state.val.length + schema.key.val.length + schema.values.val.length +
      (lookupCoordinates accesses.val).length < Usize.max := by
    simpa only [mapLayout, List.length_append] using hr.layout_length
  unfold policy_map.map_value_frame
  apply WP.spec_bind (contains_spec (alloc.vec.Vec.deref program.state) aggregate.coordinate
    (by simpa [alloc.vec.Vec.deref] using hr.state_length))
  intro member hmember
  cases member with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    have hcoordinate : aggregate.coordinate ∈ program.state.val := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using hmember.mp rfl
    apply WP.spec_bind (map_template_valid_spec program schema aggregate.contribution
      (by simp only [templateCoordinates, List.length_append]; omega))
    intro valid hvalid
    cases valid with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have htemplate := hvalid rfl
      apply WP.spec_bind (map_event_claims_spec program witness event hevent hwf hm proofs schema accesses
        predicates .None B C D hr)
      intro groupResult hgroup
      cases groupResult with
      | None => simp
      | Some group =>
        apply WP.spec_bind (map_event_predicate_spec program event hevent hwf schema accesses .None
          aggregate.contribution 0 hcontribution hr.access_representation hr.dimension hr.access_length
          hr.layout_length hr.updated_length (fun path hpath => by
            have := hr.posting_length path hpath
            omega))
        intro successorResult hsuccessor
        cases successorResult with
        | None => simp
        | Some successor =>
          have hrepresentation := hsuccessor.2.2.2.1
          have hcost := hsuccessor.2.2.2.2
          simp only [subtract_expression_eq, ok_bind]
          have hdiff := represents_subtract successor aggregate.contribution _ _ hrepresentation
            (expression_represents _ hcontribution)
          have hstateLength : group.state.val.length < Usize.max := by
            have hshape := hgroup.state.coordinates.layout
            simp only [alloc.vec.Vec.deref, Slice.from_val] at hshape
            rw [hshape]
            exact hr.layout_length
          apply WP.spec_bind (append_equality_spec (alloc.vec.Vec.deref group.state)
            (alloc.vec.Vec.new policy_invariant.StateConstraint)
            (.Add successor (.Neg aggregate.contribution)) 0 hdiff.1
            (by simpa [alloc.vec.Vec.deref] using hstateLength)
            (by simp; have := hr.form_capacity; omega)
            (by
              have hform := form_limb_cap_le_cost (.Add successor (.Neg aggregate.contribution)) 0
              simp only [expressionCost] at hform
              unfold frameSourceCost at hcapacity
              omega))
          rintro targets ⟨positive, negative, htargets, hforms⟩
          rw [spec_ok]
          refine ⟨hgroup.state, hgroup.bounds, hcoordinate, htemplate, hgroup.scope,
            ?_, hgroup.premises, ?_, ?_, hgroup.premise_origin⟩
          · simp [htargets]
          · intro env
            have hiff := equality_forms_iff (alloc.vec.Vec.deref group.state).val
              (.Add successor (.Neg aggregate.contribution)) 0 positive negative hforms env
            simp only [alloc.vec.Vec.deref, Slice.from_val] at hiff
            have hvalue := represents_value _ _ hdiff env
            simpa [htargets, alloc.vec.Vec.new, ConstraintsHold, hvalue, sub_eq_zero] using hiff
          · refine ⟨.Add successor (.Neg aggregate.contribution), positive, negative, hdiff.1, ?_, ?_, ?_⟩
            · simp only [expressionCost, frameSourceCost]
              omega
            · simpa [alloc.vec.Vec.new] using htargets
            · simpa only [alloc.vec.Vec.deref, Slice.from_val] using hforms

end SemArb.Realization.PolicyMapFrame
