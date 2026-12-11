import SemArb.Realization.PolicyMapResources

/-! Source-only storage closure for joint map event claims. Constructor provenance
connects the original event, native lookup expressions and exact normalized rows. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000

namespace SemArb.Realization.PolicyMapEventResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyGrowthResources SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapSupport SemArb.Realization.PolicyMapStorage
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapUnequal
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapFrame

def mapPremiseBound (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (accesses : List policy_map.MapAccess) (predicates : List Expression) : Nat :=
  eventPremiseCount program witness source + lookupCount accesses predicates + accesses.length + predicates.length

structure MapEventBudget (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (mapPredicates : Slice Expression)
    (selected : opt.Opt Std.Usize) (B C D : Nat) : Prop extends
    MapEventSourceStorage program witness source proofs schema accesses mapPredicates selected B C D where
  normalized_coefficients : D ≤ B
  normalized_remainders : 3 * (B + 1) * D ≤ C
  group : GroupBudget (mapLayout program.state.val schema accesses.val).length mapPredicates.val.length
    (mapPremiseBound program witness source accesses.val mapPredicates.val) program.bounds.val.length proofs.val.length B C proofs.val

theorem event_target_rows_storage (state : List Std.Usize) (program : policy_invariant.InvariantProgram)
    (source : policy_invariant.InvariantEvent) (hwf : TransitionWF source.transition)
    (schema : policy_map.MapSchema) (accesses : List policy_map.MapAccess) (selected : opt.Opt Std.Usize)
    (predicates : List Expression) (targets : List policy_invariant.StateConstraint) (B C D : Nat)
    (rows : List.Forall₂ (TargetRow state program source hwf schema accesses selected) predicates targets)
    (hcost : ∀ predicate ∈ predicates, eventPredicateCost 0 source accesses selected predicate ≤ D)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C) : ConstraintsStorage B C targets := by
  induction rows with
  | nil => simp [ConstraintsStorage]
  | @cons predicate target predicates targets hrow hrows ih =>
    intro row hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst row
      exact event_target_row_storage state program source hwf schema accesses selected predicate target B C D hrow
        (hcost predicate (by simp)) hcoefficient hremainder
    · exact ih (fun expression he => hcost expression (List.mem_cons_of_mem _ he)) row htail

theorem event_premises_storage (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition)
    (hm : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression) (selected : opt.Opt Std.Usize)
    (state : alloc.vec.Vec Std.Usize) (premises : alloc.vec.Vec policy_invariant.StateConstraint)
    (B C D : Nat)
    (hr : MapEventBudget program witness source proofs schema accesses predicates selected B C D)
    (hstate : ClaimStateEstablished program schema accesses state)
    (origin : EventPremiseOrigin program witness source schema accesses predicates state selected premises) :
    premises.val.length ≤ mapPremiseBound program witness source accesses.val predicates.val ∧
    ConstraintsStorage B C premises.val := by
  obtain ⟨event, hevent, original, lifted, lookups, lookupPremises, hsource,
    horiginalRun, hliftedRun, hlookupsRun, hlookupPremisesRun, htail⟩ := origin
  have hstateLayout : state.val = mapLayout program.state.val schema accesses.val := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstate.coordinates.layout
  have hstateLength : state.val.length < Usize.max := by simpa only [hstateLayout] using hr.layout_length
  have hlayout : program.state.val.length + schema.key.val.length + schema.values.val.length +
      (lookupCoordinates accesses.val).length < Usize.max := by
    simpa only [mapLayout, List.length_append] using hr.layout_length
  have htemplate : (templateCoordinates program schema).length < Usize.max := by
    simp only [templateCoordinates, List.length_append]
    omega
  have hkeys : ∀ access ∈ accesses.val, InputsWF access.key.val :=
    fun access ha => (hr.access_representation access ha).1
  have hcapacity : mapPremiseBound program witness source accesses.val predicates.val < Usize.max :=
    hr.group.premise_length
  have hlookupcap : lookupCount accesses.val predicates.val < Usize.max := by
    unfold mapPremiseBound at hcapacity
    omega
  have harithmetic : 2 * (B + 1) + 4 < Usize.max := by
    have := hr.coefficient_capacity
    have := hr.coefficient_bound
    omega
  have hforms (expression : Expression) (hc : expressionCost 0 expression ≤ D) :
      formLimbCap expression ≤ B :=
    le_trans (form_cap_from_syntax expression) (le_trans hc hr.normalized_coefficients)
  have hcosts (expression : Expression) (hc : expressionCost 0 expression ≤ D) :
      remainderCost B expression ≤ C :=
    le_trans (remainder_cost_from_syntax expression B)
      (le_trans (Nat.mul_le_mul_left (3 * (B + 1)) hc) hr.normalized_remainders)
  have horiginal := event_claims_storage_and_count_spec program witness event hevent source hsource hwf hm
    proofs B C hr.toMapEventSourceStorage.toEventSourceStorage
  rw [horiginalRun, spec_ok] at horiginal
  have hlifted := lift_constraints_spec program.state.len state.len original.premises.deref
    (by simpa [alloc.vec.Vec.len] using hstateLength)
    (by simpa [alloc.vec.Vec.deref, Slice.from_val] using horiginal.1.premise_length)
  rw [hliftedRun, spec_ok] at hlifted
  have hliftedCount : lifted.val.length = eventPremiseCount program witness source := by
    have hl := hlifted.2.length_eq
    simpa only [alloc.vec.Vec.deref, Slice.from_val, horiginal.2] using hl.symm
  have hliftedStorage : ConstraintsStorage B C lifted.val :=
    lifted_constraints_storage program.state.len.val state.len.val B C original.premises.deref.val lifted.val
      hlifted.2 (by
        intro row hrow
        exact ⟨horiginal.1.premises row (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hrow),
          horiginal.1.premise_cost row (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hrow)⟩)
  have hlookup := conjoin_spec _ _ _
    (map_lookup_constraints_spec program schema accesses predicates hr.predicate_representation hkeys
      hstate.coordinates.access_shapes hr.dimension htemplate hr.access_length hr.predicate_length hlookupcap)
    (map_lookup_cost_spec program schema accesses predicates 0 D hr.predicate_representation hkeys
      hstate.coordinates.access_shapes hr.dimension htemplate hr.access_length hr.predicate_length hlookupcap
      hr.alias_cost hr.lookup_cost)
  rw [hlookupsRun, spec_ok] at hlookup
  have hlookupsCount : lookups.val.length = lookupCount accesses.val predicates.val := hlookup.1.1
  have hlookupStorage := append_predicates_storage_spec state.deref lifted lookups.deref B C
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstateLength)
    (by simp only [alloc.vec.Vec.deref, Slice.from_val, hliftedCount, hlookupsCount]
        unfold mapPremiseBound at hcapacity; omega)
    hliftedStorage (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hlookup.1.2.1)
    (fun expression he => hforms expression (hlookup.2 expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using he)))
    (fun expression he => hcosts expression (hlookup.2 expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using he)))
    harithmetic
  rw [hlookupPremisesRun, spec_ok] at hlookupStorage
  have hprefixCount : lookupPremises.val.length = eventPremiseCount program witness source +
      lookupCount accesses.val predicates.val := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val, hliftedCount, hlookupsCount] using hlookupStorage.1
  cases selected with
  | Some selected =>
    change premises = lookupPremises at htail
    subst premises
    exact ⟨by simp only [hprefixCount, mapPremiseBound]; omega, hlookupStorage.2⟩
  | None =>
    obtain ⟨unequal, unequalPremises, hunequalRun, hunequalPremisesRun, hfinalRun⟩ := htail
    have hunequal := map_unequal_constraints_spec schema accesses 0 hkeys (by omega) hr.access_length
    rw [hunequalRun, spec_ok] at hunequal
    have hunequalCount : unequal.val.length = accesses.val.length := hunequal.length_eq.symm
    have hunequalCost := unequal_rows_cost schema 0 D accesses.val unequal.val hunequal hr.unequal_cost
    have hunequalWF := unequal_rows_wf schema 0 accesses.val unequal.val hunequal
    have hunequalStorage := append_predicates_storage_spec state.deref lookupPremises unequal.deref B C
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstateLength)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val, hprefixCount, hunequalCount]
          unfold mapPremiseBound at hcapacity; omega)
      hlookupStorage.2 (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hunequalWF)
      (fun expression he => hforms expression (hunequalCost expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using he)))
      (fun expression he => hcosts expression (hunequalCost expression (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using he)))
      harithmetic
    rw [hunequalPremisesRun, spec_ok] at hunequalStorage
    have hfinal := append_predicates_storage_spec state.deref unequalPremises predicates B C
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstateLength)
      (by simp only [hunequalStorage.1, alloc.vec.Vec.deref, Slice.from_val, hprefixCount, hunequalCount]
          exact hcapacity)
      hunequalStorage.2 hr.predicate_representation
      (fun expression he => hforms expression (hr.predicate_cost expression he))
      (fun expression he => hcosts expression (hr.predicate_cost expression he)) harithmetic
    rw [hfinalRun, spec_ok] at hfinal
    refine ⟨?_, hfinal.2⟩
    simp only [hfinal.1, hunequalStorage.1, alloc.vec.Vec.deref, Slice.from_val,
      hprefixCount, hunequalCount, mapPremiseBound]
    exact le_refl _

theorem event_group_resources (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (source : policy_invariant.InvariantEvent)
    (hwf : TransitionWF source.transition)
    (hm : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression) (selected : opt.Opt Std.Usize)
    (group : policy_map.MapClaimGroup) (B C D : Nat)
    (hr : MapEventBudget program witness source proofs schema accesses predicates selected B C D)
    (hg : EventGroupEstablished program witness source hwf schema accesses predicates selected group) :
    GroupResources group.state.deref group.claims proofs B C := by
  have hp := event_premises_storage program witness source hwf hm proofs schema accesses predicates selected
    group.state group.claims.premises B C D hr hg.state hg.premise_origin
  apply group_resources_of_budget group.state.deref group.claims proofs
    (mapLayout program.state.val schema accesses.val).length predicates.val.length
    (mapPremiseBound program witness source accesses.val predicates.val)
    program.bounds.val.length proofs.val.length B C hr.group
    (event_target_rows_storage group.state.val program source hwf schema accesses.val selected predicates.val
      group.claims.targets.val B C D hg.target_rows hr.event_predicate_cost hr.normalized_coefficients hr.normalized_remainders)
    hp.2 (by simpa only [hg.bounds] using hr.bounds) hr.proof_resources
  · have hstate := hg.state.coordinates.layout
    simpa only [alloc.vec.Vec.deref, Slice.from_val, hstate] using
      (le_refl (mapLayout program.state.val schema accesses.val).length)
  · exact le_of_eq hg.target_count
  · exact hp.1
  · exact le_of_eq (congrArg (fun bounds => bounds.val.length) hg.bounds)
  · exact le_refl _

theorem map_event_claims_resources_spec (program : policy_invariant.InvariantProgram)
    (witness : policy_invariant.InvariantWitness) (event : Std.Usize)
    (hevent : event.val < program.events.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (hm : ∀ cash ∈ (program.events.val[event.val]'hevent).cash.val, InputsWF cash.required.deref.val)
    (proofs : Slice policy_invariant.ImplicationProof) (schema : policy_map.MapSchema)
    (accesses : Slice policy_map.MapAccess) (predicates : Slice Expression) (selected : opt.Opt Std.Usize)
    (B C D : Nat) (hr : MapEventBudget program witness (program.events.val[event.val]'hevent)
      proofs schema accesses predicates selected B C D) :
    policy_map.map_event_claims program witness schema accesses predicates event selected ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ := by
  apply spec_mono (map_event_claims_spec program witness event hevent hwf hm proofs schema accesses predicates
    selected B C D hr.toMapEventSourceStorage)
  intro result hresult
  cases result with
  | None => trivial
  | Some group =>
    exact event_group_resources program witness _ hwf hm proofs schema accesses predicates
      selected group B C D hr hresult

end SemArb.Realization.PolicyMapEventResources
