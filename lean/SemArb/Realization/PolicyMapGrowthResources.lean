import SemArb.Realization.PolicyMapGlobalResources
import SemArb.Realization.PolicyMapGrowth

/-! Joint Bellman verification uses the original native-map lookup support as well as
the original event premises. Its residual and elapsed-time capacities follow those
source expressions and certificate records, never the size of a returned claim group. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapGrowthResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgramResources SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicySourceBellman SemArb.Realization.PolicyGrowth
open SemArb.Realization.PolicyGrowthResources SemArb.Realization.PolicyMapGrowth
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapGlobalResources

theorem certificate_budget_counts_mono (states states' premises premises' : Nat)
    (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (S D M B C L N : Nat) (hs : states ≤ states') (hp : premises ≤ premises')
    (budget : CertificateBudget states' premises' witness terms S D M B C L N) :
    CertificateBudget states premises witness terms S D M B C L N := by
  cases witness with
  | Implication proof =>
    refine ⟨⟨budget.1.scalar_form, budget.1.scalar_remainder, budget.1.coefficient_size,
      budget.1.argument_capacity, budget.1.logarithm_capacity, budget.1.endpoint_capacity,
      budget.1.count_capacity, ?_, budget.1.arithmetic⟩, budget.2⟩
    exact le_trans (normalization_storage_mono _ _
      (residual_cost_counts_mono states states' premises premises' B C hs hp)) budget.1.scalar_capacity
  | LogBounds logarithms proof => exact budget
  | LogComparisons comparisons logarithms proof => exact budget

/-- A source budget for one original joint event and its Bellman certificate. The
lookup count is a count of retained proof syntax, not a bound on future native keys. -/
structure OriginalMapEventStorage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C A P K D L N : Nat) : Prop where
  claims : GlobalEventBudget program maps invariant
    (program.events.val[index.val]'hi) (maps.events.val[index.val]'hm) B C A P
  bellman : BellmanResources program parameters.bias parameters.rate
    moments.features.deref witness.moment_multipliers.deref 0 K D
  elapsed_form : expressionCost 0 (program.events.val[index.val]'hi).transition.elapsed ≤ B
  elapsed_remainder :
    3 * (B + 1) * expressionCost 0 (program.events.val[index.val]'hi).transition.elapsed ≤ C
  elapsed_proof : ImplicationProofResources B witness.elapsed_nonnegative
  residual_budget : CertificateBudget program.state.val.length
    (jointPremiseBound program maps invariant.global (program.events.val[index.val]'hi) P)
    witness.residual parameters.log_terms
    (eventScalarCost (program.events.val[index.val]'hi) parameters moments witness K)
    D (2 + 2 * parameters.bias.logarithms.val.length) B C L N

theorem original_map_event_resources (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (B C A P : Nat)
    (source : GlobalEventBudget program maps invariant
      (program.events.val[index.val]'hi) (maps.events.val[index.val]'hm) B C A P) :
    MapEventResources program maps invariant index hi hm B C P A :=
  ⟨source.transition, source.maintenance, source.original, source.support.map_length,
    source.support.access_shape, source.support.predicate_shape, source.support.lookups,
    source.support.lookup_count, source.support.group.premise_length⟩

theorem original_map_claim_storage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (direction : policy_bellman.BellmanDirection)
    (moments : policy_growth.ConditionalMoments) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.EventBellmanWitness) (B C A P K D L N : Nat)
    (source : OriginalMapEventStorage program maps invariant index hi hm moments parameters witness B C A P K D L N)
    (group : policy_map.MapClaimGroup)
    (constructed : policy_map_program.map_global_event_claims program maps invariant index = ok (.Some group)) :
    BellmanClaimStorage program index direction moments parameters witness group.claims := by
  let event := program.events.val[index.val]'hi
  have member : event ∈ program.events.val := List.getElem_mem hi
  have checked := map_global_event_resources_spec program maps invariant index hi hm B C A P source.claims
  rw [constructed, spec_ok] at checked
  have resources : GroupResources program.state.deref group.claims invariant.global.proofs.deref B C := by
    simpa only [checked.2.2.1] using checked.1
  have support := group_support program.state.deref group.claims invariant.global.proofs.deref B C resources
  refine ⟨?_, ?_⟩
  · intro residual constructedResidual
    have original := build_bellman_residual_spec program index parameters.bias parameters.rate direction
      moments.features.deref witness.moment_multipliers.deref 0 K D source.bellman
    rw [constructedResidual, spec_ok] at original
    obtain ⟨_, _, _, _, _, _, _, _, wf, cost, length, logarithms, _⟩ := original
    have hsyntax : ResidualSyntax residual (eventScalarCost event parameters moments witness K)
        D (2 + 2 * parameters.bias.logarithms.val.length) :=
      ⟨wf.1, cost, logarithms, le_of_eq length⟩
    have budget : CertificateBudget program.state.deref.val.length group.claims.premises.deref.val.length
        witness.residual parameters.log_terms (eventScalarCost event parameters moments witness K)
        D (2 + 2 * parameters.bias.logarithms.val.length) B C L N := by
      apply certificate_budget_counts_mono _ program.state.val.length _
        (jointPremiseBound program maps invariant.global event P) witness.residual parameters.log_terms
        (eventScalarCost event parameters moments witness K) D
        (2 + 2 * parameters.bias.logarithms.val.length) B C L N
      · simp only [alloc.vec.Vec.deref, Slice.from_val, le_refl]
      · simpa only [alloc.vec.Vec.deref, Slice.from_val] using checked.2.1
      · exact source.residual_budget
    exact ⟨B, C, L, N, D, 3 * (B + 1) * D,
      certificate_resources_from_syntax program.state.deref residual group.claims.premises.deref
        group.claims.bounds.deref witness.residual parameters.log_terms
        (eventScalarCost event parameters moments witness K) D
        (2 + 2 * parameters.bias.logarithms.val.length) B C L N hsyntax support budget⟩
  · intro hi' claim constructedClaim
    have formBound : formLimbCap event.transition.elapsed ≤ B :=
      le_trans (form_cap_from_syntax event.transition.elapsed) source.elapsed_form
    have original := state_form_storage_spec program.state.deref event.transition.elapsed B
      (source.bellman.elapsed_wf event member)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using source.claims.original.state_length)
      (by have := source.claims.original.coefficient_capacity
          have := source.claims.original.coefficient_bound
          omega)
    rw [constructedClaim, spec_ok] at original
    have form := formRep_mono program.state.deref.val (expressionValue event.transition.elapsed)
      (formLimbCap event.transition.elapsed) B claim original.1 formBound
    exact ⟨B, C, support, form.2.1,
      le_trans original.2 (le_trans (remainder_cost_from_syntax event.transition.elapsed B) source.elapsed_remainder),
      source.elapsed_proof⟩

/-- The intermediate contract is earned from the exact joint constructor and the
original source budgets. Its output equations introduce no assumed economic fact. -/
theorem original_map_event_construction_storage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C A P K D L N : Nat)
    (source : OriginalMapEventStorage program maps invariant index hi hm moments parameters witness B C A P K D L N) :
    MapEventConstructionStorage program maps invariant index moments parameters witness :=
  ⟨fun group constructed => original_map_claim_storage program maps invariant index hi hm .Lower
    moments parameters witness B C A P K D L N source group constructed⟩

theorem map_bellman_event_source_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C A P K D L N : Nat)
    (source : OriginalMapEventStorage program maps invariant index hi hm moments parameters witness B C A P K D L N) :
    policy_map_program.map_global_event_claims program maps invariant index ⦃ result => match result with
      | .None => True
      | .Some group =>
        policy_growth.check_bellman_claim_group program index .Lower moments parameters witness group.claims
          ⦃ result => match result with
            | .Established _ => MapBellmanEstablished program maps invariant index hi hm source.claims.transition
                moments parameters witness
            | .Rejected _ | .Refuted _ _ _ => True ⦄ ⦄ := by
  apply map_bellman_event_spec program maps invariant index hi hm moments parameters witness B C P A 0 K D
    (original_map_event_resources program maps invariant index hi hm B C A P source.claims) source.bellman
  · have form := form_cap_from_syntax (program.events.val[index.val]'hi).transition.elapsed
    have cost := source.elapsed_form
    have capacity := source.claims.original.coefficient_capacity
    have coefficient := source.claims.original.coefficient_bound
    omega
  · exact original_map_event_construction_storage program maps invariant index hi hm moments parameters witness
      B C A P K D L N source

end SemArb.Realization.PolicyMapGrowthResources
