import SemArb.Realization.PolicyMapSoundness
import SemArb.Realization.PolicyMapGrowthResources

/-! The complete joint-map growth checker consumes only original source and witness
representation budgets. Successful execution earns source admission, the complete
checked claim trace, bias bounds, and the Bellman inequality for every source event. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapGrowthSoundness

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyMapAdmission SemArb.Realization.PolicyMapProgramResources
open SemArb.Realization.PolicyMapCursor SemArb.Realization.PolicyMapVerification
open SemArb.Realization.PolicyMapTrace SemArb.Realization.PolicyMapSoundness
open SemArb.Realization.PolicyGrowth SemArb.Realization.PolicyGrowthResources
open SemArb.Realization.PolicyMapGrowth SemArb.Realization.PolicyMapGrowthResources

/-- Financial conclusions are outputs of the original executable checker. The
capacities below concern finite source expressions and exact proof representations;
they impose no cap on wealth, positions, future keys, or the time horizon. -/
theorem check_map_policy_growth_source_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (invariant : policy_map_program.MapInvariantWitness)
    (moments : Slice policy_growth.ConditionalMoments) (witness : policy_growth.PolicyGrowthWitness)
    (hm : moments.val.length = program.events.val.length)
    (hw : witness.events.val.length = program.events.val.length)
    (admissionStorage : AdmissionStorage program maps invariant)
    (sourceStorage : OriginalMapStorage program maps invariant)
    (bias : ∃ B C D L N,
      OriginalBiasStorage program invariant.global witness.parameters witness.bias_bounds B C D L N)
    (events : ∀ (index : Std.Usize) (hi : index.val < program.events.val.length)
      (hn : index.val < maps.events.val.length),
      ∃ B C A P K D L N Q R, OriginalMapEventStorage program maps invariant index hi hn
        (moments.val[index.val]'(by omega)) witness.parameters
        (witness.events.val[index.val]'(by omega)) B C A P K D L N Q R) :
    policy_map_program.check_map_policy_growth program maps invariant moments witness
      ⦃ result => match result with
        | .Established _ => program.events.val ≠ [] ∧
            PolicyMapSoundness.Established program maps invariant ∧
            BiasEstablished program invariant.global witness.parameters witness.bias_bounds ∧
            ∀ (index : Std.Usize) (hi : index.val < program.events.val.length)
              (hn : index.val < maps.events.val.length),
              MapBellmanEstablished program maps invariant index hi hn
                (admissionStorage.event_wf _ (List.getElem_mem hi))
                (moments.val[index.val]'(by omega)) witness.parameters
                (witness.events.val[index.val]'(by omega))
        | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  obtain ⟨valid, executed, admitted⟩ := exists_ok_of_spec
    (map_program_valid_spec program maps invariant admissionStorage)
  cases valid with
  | false =>
    simp only [policy_map_program.check_map_policy_growth, policy_map_program.check_map_program,
      executed, alloc.vec.Vec.is_empty, ok_bind]
    split <;> simp [hm, hw]
  | true =>
    have admission := admitted rfl
    have shape := admitted_source_shape program maps invariant admissionStorage admission
    have cursor := original_cursor_storage program maps invariant shape
      (constructor_storage program maps invariant shape sourceStorage)
      (by rw [executed, spec_ok]; trivial)
    obtain ⟨BB, BC, BD, BL, BN, biasSource⟩ := bias
    let property := fun index : Std.Usize =>
      ∀ (hi : index.val < program.events.val.length) (hn : index.val < maps.events.val.length),
        MapBellmanEstablished program maps invariant index hi hn
          (admissionStorage.event_wf _ (List.getElem_mem hi))
          (moments.val[index.val]'(by omega)) witness.parameters
          (witness.events.val[index.val]'(by omega))
    have composition := check_map_policy_growth_composition_spec program maps invariant moments witness
      (cursorRank program maps) cursor shape.events_length
      (original_bias_source_resources program invariant.global witness.parameters witness.bias_bounds
        BB BC BD BL BN biasSource)
      (original_bias_construction_storage program invariant.global witness.parameters witness.bias_bounds
        BB BC BD BL BN biasSource) property
    apply spec_mono (composition (by
      intro _hm _hw index hi
      have hn : index.val < maps.events.val.length := by simpa only [shape.events] using hi
      obtain ⟨EB, EC, EA, EP, EK, ED, EL, EN, EQ, ER, eventSource⟩ := events index hi hn
      apply spec_mono (map_bellman_event_source_spec program maps invariant index hi hn
        (moments.val[index.val]'(by omega)) witness.parameters
        (witness.events.val[index.val]'(by omega)) EB EC EA EP EK ED EL EN EQ ER eventSource)
      intro group checkedGroup
      cases group with
      | None => trivial
      | Some group =>
        apply spec_mono checkedGroup
        intro checked established
        cases checked with
        | Rejected reason => trivial
        | Refuted kind location violation => trivial
        | Established checkedUnit =>
          intro hi' hn'
          exact established))
    intro checked established
    cases checked with
    | Rejected reason => trivial
    | Refuted kind location violation => trivial
    | Established checkedUnit =>
      have trace := established.2.2.2.1
      refine ⟨established.1, ⟨admission, trace, accepted_source_claims program maps invariant trace⟩,
        established.2.2.2.2.1, ?_⟩
      intro index hi hn
      exact established.2.2.2.2.2 index hi hi hi hn

end SemArb.Realization.PolicyMapGrowthSoundness
