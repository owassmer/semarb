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
open SemArb.Realization.PolicyLogBound
open SemArb.Realization.PolicyMapAggregateSupport

theorem certificate_capacity_counts_mono (states states' premises premises' B C : Nat)
    (witness : policy_log_bound.ResidualCertificate) (hs : states ≤ states') (hp : premises ≤ premises')
    (capacity : CertificateCapacity states' premises' B C witness) :
    CertificateCapacity states premises B C witness := by
  have implication : ∀ proof, ImplicationCapacity states' premises' B C proof →
      ImplicationCapacity states premises B C proof := by
    intro proof prior
    exact implication_capacity_mono states' premises' states premises B C C proof proof prior
      hs (Nat.add_le_add_right hp _) (Nat.le_refl _)
  have logarithm : ∀ logarithm, WitnessProofCapacity states' premises' B C logarithm →
      WitnessProofCapacity states premises B C logarithm := by
    intro logarithm prior
    cases logarithm with
    | Monotone floor proof => exact implication proof prior
    | Tangent floor proof anchor => exact implication proof prior
    | Secant floor lower ceiling upper => exact ⟨implication lower prior.1, implication upper prior.2⟩
  have comparison : ∀ comparison, ComparisonProofCapacity states' premises' B C comparison →
      ComparisonProofCapacity states premises B C comparison := by
    intro comparison prior
    exact ⟨implication _ prior.1, implication _ prior.2⟩
  have ratio : ∀ ratio, RatioProofCapacity states' premises' B C ratio →
      RatioProofCapacity states premises B C ratio := by
    intro ratio prior
    exact ⟨implication _ prior.1, implication _ prior.2.1,
      implication _ prior.2.2.1, implication _ prior.2.2.2⟩
  cases witness with
  | Implication proof => exact implication proof capacity
  | LogBounds logarithms proof =>
    exact ⟨fun witness member => logarithm witness (capacity.1 witness member), implication proof capacity.2⟩
  | LogComparisons comparisons logarithms proof =>
    exact ⟨fun witness member => comparison witness (capacity.1 witness member),
      fun witness member => logarithm witness (capacity.2.1 witness member), implication proof capacity.2.2⟩
  | LogRatios ratios comparisons logarithms proof =>
    exact ⟨fun witness member => ratio witness (capacity.1 witness member),
      fun witness member => comparison witness (capacity.2.1 witness member),
      fun witness member => logarithm witness (capacity.2.2.1 witness member), implication proof capacity.2.2.2⟩

theorem certificate_budget_counts_mono (states states' premises premises' : Nat)
    (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (S D M B C L N : Nat) (hs : states ≤ states') (hp : premises ≤ premises')
    (budget : CertificateBudget states' premises' witness terms S D M B C L N) :
    CertificateBudget states premises witness terms S D M B C L N := by
  obtain ⟨budget, capacity⟩ := budget
  refine ⟨?_, certificate_capacity_counts_mono states states' premises premises' B C witness hs hp capacity⟩
  cases witness with
  | Implication proof =>
    refine ⟨⟨budget.1.scalar_form, budget.1.scalar_remainder, budget.1.coefficient_size,
      budget.1.argument_capacity, budget.1.logarithm_capacity, budget.1.endpoint_capacity,
      budget.1.count_capacity, ?_, budget.1.arithmetic⟩, budget.2⟩
    exact le_trans (normalization_storage_mono _ _
      (residual_cost_counts_mono states states' premises premises' B C hs hp)) budget.1.scalar_capacity
  | LogBounds logarithms proof => exact budget
  | LogComparisons comparisons logarithms proof => exact budget
  | LogRatios ratios comparisons logarithms proof => exact budget

/-- A source budget for one original joint event and its Bellman certificate. The
lookup count is a count of retained proof syntax, not a bound on future native keys. -/
structure OriginalMapEventStorage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C A P K D L N Q R : Nat) : Prop where
  claims : GlobalAggregateBudget program maps invariant
    (program.events.val[index.val]'hi) (maps.events.val[index.val]'hm) B C A P Q R
  bellman : BellmanResources program parameters.bias parameters.rate
    moments.features.deref witness.moment_multipliers.deref 0 K D
  elapsed_form : expressionCost 0 (program.events.val[index.val]'hi).transition.elapsed ≤ B
  elapsed_remainder :
    3 * (B + 1) * expressionCost 0 (program.events.val[index.val]'hi).transition.elapsed ≤ C
  elapsed_proof : ImplicationProofResources B witness.elapsed_nonnegative
  elapsed_capacity : ImplicationCapacity program.state.val.length
    (globalAggregatePremiseBound program maps invariant (program.events.val[index.val]'hi) P Q)
    B C witness.elapsed_nonnegative
  residual_budget : CertificateBudget program.state.val.length
    (globalAggregatePremiseBound program maps invariant (program.events.val[index.val]'hi) P Q)
    witness.residual parameters.log_terms
    (eventScalarCost (program.events.val[index.val]'hi) parameters moments witness K)
    D (2 + 2 * parameters.bias.logarithms.val.length) B C L N

theorem original_map_event_resources (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (B C A P Q R : Nat)
    (source : GlobalAggregateBudget program maps invariant
      (program.events.val[index.val]'hi) (maps.events.val[index.val]'hm) B C A P Q R) :
    MapEventResources program maps invariant index hi hm B C P A Q R := source

theorem original_map_claim_storage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (direction : policy_bellman.BellmanDirection)
    (moments : policy_growth.ConditionalMoments) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.EventBellmanWitness) (B C A P K D L N Q R : Nat)
    (source : OriginalMapEventStorage program maps invariant index hi hm moments parameters witness B C A P K D L N Q R)
    (group : policy_map.MapClaimGroup)
    (constructed : policy_map_program.map_global_event_claims_with_aggregates program maps invariant index = ok (.Some group)) :
    BellmanClaimStorage program index direction moments parameters witness group.claims := by
  let event := program.events.val[index.val]'hi
  have member : event ∈ program.events.val := List.getElem_mem hi
  have checked := map_global_event_with_aggregates_resources_spec program maps invariant index hi hm B C A P Q R source.claims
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
        (globalAggregatePremiseBound program maps invariant event P Q) witness.residual parameters.log_terms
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
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using source.claims.base.original.state_length)
      (by have := source.claims.base.original.coefficient_capacity
          have := source.claims.base.original.coefficient_bound
          omega)
    rw [constructedClaim, spec_ok] at original
    have form := formRep_mono program.state.deref.val (expressionValue event.transition.elapsed)
      (formLimbCap event.transition.elapsed) B claim original.1 formBound
    exact ⟨B, C, support, form.2.1,
      le_trans original.2 (le_trans (remainder_cost_from_syntax event.transition.elapsed B) source.elapsed_remainder),
      source.elapsed_proof, ?_⟩
    apply implication_capacity_mono program.state.val.length
      (globalAggregatePremiseBound program maps invariant event P Q) program.state.val.length
      group.claims.premises.val.length B C C witness.elapsed_nonnegative witness.elapsed_nonnegative
      source.elapsed_capacity (Nat.le_refl _) (Nat.add_le_add_right checked.2.1 _) (Nat.le_refl _)

/-- The intermediate contract is earned from the exact joint constructor and the
original source budgets. Its output equations introduce no assumed economic fact. -/
theorem original_map_event_construction_storage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C A P K D L N Q R : Nat)
    (source : OriginalMapEventStorage program maps invariant index hi hm moments parameters witness B C A P K D L N Q R) :
    MapEventConstructionStorage program maps invariant index moments parameters witness :=
  ⟨fun group constructed => original_map_claim_storage program maps invariant index hi hm .Lower
    moments parameters witness B C A P K D L N Q R source group constructed⟩

theorem map_bellman_event_source_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C A P K D L N Q R : Nat)
    (source : OriginalMapEventStorage program maps invariant index hi hm moments parameters witness B C A P K D L N Q R) :
    policy_map_program.map_global_event_claims_with_aggregates program maps invariant index ⦃ result => match result with
      | .None => True
      | .Some group =>
        policy_growth.check_bellman_claim_group program index .Lower moments parameters witness group.claims
          ⦃ result => match result with
            | .Established _ => MapBellmanEstablished program maps invariant index hi hm source.claims.base.transition
                moments parameters witness
            | .Rejected _ | .Refuted _ _ _ => True ⦄ ⦄ := by
  apply map_bellman_event_spec program maps invariant index hi hm moments parameters witness B C P A Q R 0 K D
    (original_map_event_resources program maps invariant index hi hm B C A P Q R source.claims) source.bellman
  · have form := form_cap_from_syntax (program.events.val[index.val]'hi).transition.elapsed
    have cost := source.elapsed_form
    have capacity := source.claims.base.original.coefficient_capacity
    have coefficient := source.claims.base.original.coefficient_bound
    omega
  · exact original_map_event_construction_storage program maps invariant index hi hm moments parameters witness
      B C A P K D L N Q R source

end SemArb.Realization.PolicyMapGrowthResources
