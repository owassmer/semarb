import SemArb.Realization.PolicyMapSupport
import SemArb.Realization.PolicyMapVerification
import SemArb.Realization.PolicyGrowthResources

/-! The joint map growth entry consumes the same source events as the invariant
checker. Native lookup facts are supplied by the checked map constructor, and every
Bellman residual is evaluated under those facts and the original source conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapGrowth

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapSupport
open SemArb.Realization.PolicyMapVerification SemArb.Realization.PolicyGrowth
open SemArb.Realization.PolicySourceBellman SemArb.Realization.PolicyState
open SemArb.Realization.PolicyStateCost

/-- Original event, map-declaration and witness syntax capacities. These bounds
concern the exact constructors' representation, not the financial state domain. -/
structure MapEventResources (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length) (B C L D : Nat) : Prop where
  transition : TransitionWF (program.events.val[index.val]'hi).transition
  maintenance : ∀ cash ∈ (program.events.val[index.val]'hi).cash.val,
    InputsWF (alloc.vec.Vec.deref cash.required).val
  original : EventSourceStorage program invariant.global (program.events.val[index.val]'hi)
    (alloc.vec.Vec.deref invariant.global.proofs) B C
  map_length : maps.maps.val.length < Usize.max
  access_shape : (maps.events.val[index.val]'hm).accesses.val.length = maps.maps.val.length
  predicate_shape : invariant.predicates.val.length = maps.maps.val.length
  lookups : ∀ (j : Nat) (hj : j < maps.maps.val.length),
    LookupSourceStorage program (maps.maps.val[j]'hj).schema
      (accessesAt (maps.events.val[index.val]'hm) j) (predicatesAt invariant j) D
  lookup_count : ∀ (j : Nat) (_hj : j < maps.maps.val.length),
    lookupCount (accessesAt (maps.events.val[index.val]'hm) j).val
      (predicatesAt invariant j).val ≤ L
  premise_capacity : eventPremiseCount program invariant.global (program.events.val[index.val]'hi) +
    maps.maps.val.length * L < Usize.max

/-- An intermediate representation contract. The source-only resource wrapper
derives it from the original program and witness syntax. -/
structure MapEventConstructionStorage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness) : Prop where
  claims : ∀ group,
    policy_map_program.map_global_event_claims program maps invariant index = ok (.Some group) →
    BellmanClaimStorage program index .Lower moments parameters witness group.claims

def MapBellmanEstablished (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length)
    (hwf : TransitionWF (program.events.val[index.val]'hi).transition)
    (moments : policy_growth.ConditionalMoments) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.EventBellmanWitness) : Prop :=
  ObservableBias program.state.val parameters.bias ∧
  moments.features.val.length = witness.moment_multipliers.val.length ∧
  MomentPrefix program.dimension (alloc.vec.Vec.deref moments.features)
    (alloc.vec.Vec.deref witness.moment_multipliers) moments.features.val.length ∧
  ∀ env, PolicyInterval.BoxContains (alloc.vec.Vec.deref program.bounds) env →
    SourceSupport program invariant.global (program.events.val[index.val]'hi) env →
    JointLookupConditions program maps invariant (maps.events.val[index.val]'hm) env →
    0 ≤ expressionValue (program.events.val[index.val]'hi).transition.elapsed env ∧
    0 ≤ sourceBellmanValue program (program.events.val[index.val]'hi) hwf
      parameters.bias parameters.rate .Lower (alloc.vec.Vec.deref moments.features)
      (alloc.vec.Vec.deref witness.moment_multipliers) env

/-- The actual constructor earns the premises used by the shared local checker.
The post is the exact nested command executed by the map-growth event loop. -/
theorem map_bellman_event_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (index : Std.Usize) (hi : index.val < program.events.val.length)
    (hm : index.val < maps.events.val.length)
    (moments : policy_growth.ConditionalMoments) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.EventBellmanWitness) (B C L D RB RC RD : Nat)
    (source : MapEventResources program maps invariant index hi hm B C L D)
    (bellman : BellmanResources program parameters.bias parameters.rate
      (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers) RB RC RD)
    (elapsedCapacity : 2 * (formLimbCap (program.events.val[index.val]'hi).transition.elapsed + 1) + 4 < Usize.max)
    (storage : MapEventConstructionStorage program maps invariant index moments parameters witness) :
    policy_map_program.map_global_event_claims program maps invariant index ⦃ result => match result with
      | .None => True
      | .Some group =>
        policy_growth.check_bellman_claim_group program index .Lower moments parameters witness group.claims
          ⦃ result => match result with
            | .Established _ => MapBellmanEstablished program maps invariant index hi hm source.transition
                moments parameters witness
            | .Rejected _ | .Refuted _ _ _ => True ⦄ ⦄ := by
  apply spec_mono (spec_with_eq _ _ (map_global_event_claims_spec program maps invariant index hi hm
    source.transition source.maintenance B C L D source.original source.map_length
    source.access_shape source.predicate_shape source.lookups source.lookup_count source.premise_capacity))
  intro result hresult
  cases result with
  | None => trivial
  | Some group =>
    obtain ⟨hgroupRun, hgroup⟩ := hresult
    apply spec_mono (check_bellman_claim_group_spec program index hi .Lower moments parameters witness
      group.claims RB RC RD bellman elapsedCapacity (storage.claims group hgroupRun))
    intro checked hchecked
    cases checked with
    | Rejected reason => trivial
    | Refuted kind location violation => trivial
    | Established checkedUnit =>
      refine ⟨hchecked.1, hchecked.2.1, hchecked.2.2.1, ?_⟩
      intro env hbox hsource hlookup
      exact hchecked.2.2.2 env (by simpa only [hgroup.bounds] using hbox)
        (hgroup.premises env hsource hlookup)

theorem check_map_growth_events_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (moments : Slice policy_growth.ConditionalMoments) (parameters : policy_growth.BellmanParameters)
    (witnesses : alloc.vec.Vec policy_growth.EventBellmanWitness) (property : Std.Usize → Prop)
    (hm : moments.val.length = program.events.val.length)
    (hw : witnesses.val.length = program.events.val.length)
    (hlen : program.events.val.length < Usize.max)
    (hevent : ∀ (index : Std.Usize) (hi : index.val < program.events.val.length),
      policy_map_program.map_global_event_claims program maps invariant index ⦃ result => match result with
        | .None => True
        | .Some group =>
          policy_growth.check_bellman_claim_group program index .Lower
            (moments.val[index.val]'(by omega)) parameters (witnesses.val[index.val]'(by omega)) group.claims
            ⦃ result => match result with
              | .Established _ => property index
              | .Rejected _ | .Refuted _ _ _ => True ⦄ ⦄) :
    policy_map_program.check_map_policy_growth_loop program.dimension program.state program.initial
      program.bounds program.premises program.events program.wealth maps invariant.global
      invariant.predicates moments parameters witnesses 0#usize true (.Established ())
      ⦃ result => match result with
        | .Established _ => EventsThrough program property program.events.val.length
        | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_map_program.check_map_policy_growth_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.Usize × Bool × certificate.Verdict Unit => program.events.val.length - s.1.val)
    (inv := fun s : Std.Usize × Bool × certificate.Verdict Unit =>
      s.1.val ≤ program.events.val.length ∧
      (s.2.1 = true → s.2.2 = .Established () ∧ EventsThrough program property s.1.val) ∧
      (s.2.1 = false → s.2.2 ≠ .Established ()))
  · rintro ⟨index, valid, status⟩ ⟨hile, hactive, hinactive⟩
    dsimp only at *
    unfold policy_map_program.check_map_policy_growth_loop.body
    by_cases hlt : index < alloc.vec.Vec.len program.events
    · rw [ite_eq_left hlt]
      have hi : index.val < program.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        cases status with
        | Rejected _ => trivial
        | Refuted _ _ _ => trivial
        | Established checkedUnit => exact False.elim (hinactive rfl (by cases checkedUnit; rfl))
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hstatus, hbefore⟩ := hactive rfl
        rw [hstatus]
        apply WP.spec_bind (hevent index hi)
        intro group hgroup
        cases group with
        | None =>
          simp only [ok_bind]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
          intro next hnext
          have hnextv : next.val = index.val + 1 := by simpa using hnext
          rw [spec_ok]
          dsimp only
          exact ⟨⟨by omega, by simp, by simp⟩, by omega⟩
        | Some group =>
          dsimp only
          rw [eq_ok_of_spec_eq (Slice.index_usize_spec moments index (by simpa [Slice.length, hm] using hi)), ok_bind,
            alloc.vec.Vec.index_slice_index,
            eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witnesses index (by simpa [alloc.vec.Vec.length, hw] using hi)), ok_bind]
          simp only [Aeneas.Std.bind_assoc]
          apply WP.spec_bind hgroup
          intro checked hchecked
          cases checked with
          | Rejected reason =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = index.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            exact ⟨⟨by omega, by simp, by simp⟩, by omega⟩
          | Refuted kind location violation =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = index.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            exact ⟨⟨by omega, by simp, by simp⟩, by omega⟩
          | Established checkedUnit =>
            simp only [ok_bind]
            apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
            intro next hnext
            have hnextv : next.val = index.val + 1 := by simpa using hnext
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, ?_, by simp⟩, by omega⟩
            intro _
            refine ⟨rfl, ?_⟩
            intro j hj hjcount
            by_cases heq : j.val = index.val
            · have hji : j = index := UScalar.eq_of_val_eq heq
              subst j
              exact hchecked
            · exact hbefore j hj (by omega)
    · rw [ite_eq_right hlt, spec_ok]
      have hend : index.val = program.events.val.length := by
        have : ¬index.val < program.events.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      cases valid with
      | false =>
        cases status with
        | Rejected _ => trivial
        | Refuted _ _ _ => trivial
        | Established checkedUnit => exact False.elim (hinactive rfl (by cases checkedUnit; rfl))
      | true =>
        obtain ⟨rfl, hcomplete⟩ := hactive rfl
        simpa only [hend] using hcomplete
  · exact ⟨by simp, by simp [EventsThrough], by simp⟩

/-- Composition of the actual joint-map entry point. The source resource layer
supplies the cursor and constructor representation contracts; every successful
financial conclusion comes from the executed invariant and Bellman checks. -/
theorem check_map_policy_growth_composition_spec {Rank : Type} [WellFoundedRelation Rank]
    (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (invariant : policy_map_program.MapInvariantWitness) (moments : Slice policy_growth.ConditionalMoments)
    (witness : policy_growth.PolicyGrowthWitness) (rank : policy_map_program.MapClaimCursor → Rank)
    (cursor : CursorStorage program maps invariant rank)
    (hlen : program.events.val.length < Usize.max)
    (biasSource : BiasSourceResources program invariant.global witness.parameters witness.bias_bounds)
    (biasStorage : BiasConstructionStorage program invariant.global witness.parameters witness.bias_bounds)
    (property : Std.Usize → Prop)
    (hevent : ∀ (hm : moments.val.length = program.events.val.length)
      (hw : witness.events.val.length = program.events.val.length)
      (index : Std.Usize) (hi : index.val < program.events.val.length),
      policy_map_program.map_global_event_claims program maps invariant index ⦃ result => match result with
        | .None => True
        | .Some group =>
          policy_growth.check_bellman_claim_group program index .Lower
            (moments.val[index.val]'(by omega)) witness.parameters
            (witness.events.val[index.val]'(by omega)) group.claims
            ⦃ result => match result with
              | .Established _ => property index
              | .Rejected _ | .Refuted _ _ _ => True ⦄ ⦄) :
    policy_map_program.check_map_policy_growth program maps invariant moments witness ⦃ result => match result with
      | .Established _ =>
          program.events.val ≠ [] ∧ moments.val.length = program.events.val.length ∧
          witness.events.val.length = program.events.val.length ∧
          ProgramTraceEstablished program maps invariant ∧
          BiasEstablished program invariant.global witness.parameters witness.bias_bounds ∧
          EventsThrough program property program.events.val.length
      | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  unfold policy_map_program.check_map_policy_growth
  simp only [alloc.vec.Vec.is_empty, ok_bind]
  by_cases hempty : program.events.val = []
  · simp [hempty]
  · have hne : program.events.val.length ≠ 0 := by
      intro hz
      cases hlist : program.events.val with
      | nil => exact hempty hlist
      | cons head tail => simp [hlist] at hz
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hbadMoments : Slice.len moments != alloc.vec.Vec.len program.events
    · simp [hbadMoments]
    · rw [ite_eq_right hbadMoments]
      have hm : moments.val.length = program.events.val.length := by
        simpa [Slice.len, alloc.vec.Vec.len] using hbadMoments
      by_cases hbadWitnesses : alloc.vec.Vec.len witness.events != alloc.vec.Vec.len program.events
      · simp [hbadWitnesses]
      · rw [ite_eq_right hbadWitnesses]
        have hw : witness.events.val.length = program.events.val.length := by
          simpa [alloc.vec.Vec.len] using hbadWitnesses
        apply WP.spec_bind (check_map_program_trace_spec program maps invariant rank cursor)
        intro hard hhard
        cases hard with
        | Rejected reason => simp
        | Refuted kind location violation => simp
        | Established checkedUnit =>
          have htrace : ProgramTraceEstablished program maps invariant := hhard (by cases checkedUnit; rfl)
          apply WP.spec_bind (check_bias_bounds_spec program invariant.global witness.parameters witness.bias_bounds
            biasSource biasStorage)
          intro boundary hboundary
          cases boundary with
          | Rejected reason => simp
          | Refuted kind location violation => simp
          | Established checkedUnit =>
            apply spec_mono (check_map_growth_events_spec program maps invariant moments witness.parameters
              witness.events property hm hw hlen (hevent hm hw))
            intro checked hchecked
            cases checked with
            | Rejected reason => trivial
            | Refuted kind location violation => trivial
            | Established checkedUnit => exact ⟨hempty, hm, hw, htrace, hboundary, hchecked⟩

end SemArb.Realization.PolicyMapGrowth
