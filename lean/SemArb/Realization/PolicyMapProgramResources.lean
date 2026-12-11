import SemArb.Realization.PolicyMapInitialResources
import SemArb.Realization.PolicyMapJointResources
import SemArb.Realization.PolicyMapAggregateResources
import SemArb.Realization.PolicyMapCursor
import SemArb.Realization.PolicyMapAggregateSupport

/-! Every emitted native-map claim inherits its representation capacity from the
original source and witness syntax. The native cursor's progression and the executable
source-admission guard are separate from these constructor budgets. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapProgramResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyMapInitialResources SemArb.Realization.PolicyMapGlobalResources
open SemArb.Realization.PolicyMapJointResources SemArb.Realization.PolicyMapAggregateResources
open SemArb.Realization.PolicyMapSupport SemArb.Realization.PolicyMapVerification
open SemArb.Realization.PolicyMapCursor
open SemArb.Realization.PolicyMapAggregateSupport

/-- Bounds on the original finite expressions, rational representations and proof
records. No field assumes a returned claim's size, value or validity. -/
structure OriginalMapStorage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness) : Prop where
  initial : ∃ B C, InitialSourceStorage program witness.global witness.global.proofs.deref B C
  initial_cell : ∀ (map : Std.Usize) (hi : map.val < maps.maps.val.length) (selected : opt.Opt Std.Usize),
    ∃ B C D, InitialCellBudget program (maps.maps.val[map.val]'hi).schema
      (predicatesAt witness map.val) selected witness.global.proofs.deref B C D
  initial_aggregate : ∀ (map : Std.Usize) (hi : map.val < maps.maps.val.length),
    ∃ B C D, InitialAggregateBudget program (maps.maps.val[map.val]'hi) witness.global
      witness.global.proofs.deref B C D
  default_value : ∀ (map : Std.Usize) (hi : map.val < maps.maps.val.length),
    ∃ B C D, DefaultValueBudget program (maps.maps.val[map.val]'hi) witness.global.proofs.deref B C D
  global_event : ∀ (event : Std.Usize) (he : event.val < program.events.val.length)
      (hn : event.val < maps.events.val.length),
    ∃ B C D L A E, GlobalAggregateBudget program maps witness
      (program.events.val[event.val]'he) (maps.events.val[event.val]'hn) B C D L A E
  event_cell : ∀ (event map : Std.Usize) (he : event.val < program.events.val.length)
      (hn : event.val < maps.events.val.length) (hm : map.val < maps.maps.val.length)
      (selected : opt.Opt Std.Usize),
    ∃ B C D E L, CellEventBudget program maps witness
      (program.events.val[event.val]'he) (maps.events.val[event.val]'hn) map hm selected B C D E L
  event_frame : ∀ (event map aggregate : Std.Usize) (he : event.val < program.events.val.length)
      (hn : event.val < maps.events.val.length) (hm : map.val < maps.maps.val.length)
      (ha : aggregate.val < (maps.maps.val[map.val]'hm).aggregates.val.length),
    ∃ B C D F E L, JointFrameBudget program maps witness
      (program.events.val[event.val]'he) (maps.events.val[event.val]'hn) map hm
      ((maps.maps.val[map.val]'hm).aggregates.val[aggregate.val]'ha) B C D F E L
  event_aggregate : ∀ (event map aggregate : Std.Usize) (he : event.val < program.events.val.length)
      (hn : event.val < maps.events.val.length) (hm : map.val < maps.maps.val.length)
      (ha : aggregate.val < (maps.maps.val[map.val]'hm).aggregates.val.length),
    ∃ B C D L F, AggregateEventBudget program maps witness
      (program.events.val[event.val]'he) (maps.events.val[event.val]'hn) map hm
      ((maps.maps.val[map.val]'hm).aggregates.val[aggregate.val]'ha) B C D L F

private theorem constructed_group_spec (witness : policy_map_program.MapInvariantWitness)
    (command : Result (opt.Opt policy_map.MapClaimGroup)) (B C : Nat)
    (checked : command ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ⦄) :
    command ⦃ ConstructedGroup witness ⦄ := by
  apply spec_mono checked
  intro result established
  cases result with
  | None => trivial
  | Some group => exact ⟨B, C, established⟩

theorem global_event_storage_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (shape : SourceShape program maps witness) (source : OriginalMapStorage program maps witness)
    (event : Std.Usize) :
    policy_map_program.map_global_event_claims_with_aggregates program maps witness event ⦃ ConstructedGroup witness ⦄ := by
  by_cases he : event.val < program.events.val.length
  · have hn : event.val < maps.events.val.length := by simpa only [shape.events] using he
    obtain ⟨B, C, D, L, A, E, budget⟩ := source.global_event event he hn
    apply spec_mono (map_global_event_with_aggregates_resources_spec program maps witness event he hn B C D L A E budget)
    intro result established
    cases result with
    | None => trivial
    | Some group => exact ⟨B, C, established.1⟩
  · have outside : event >= program.events.len := by
      simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt he
    simp only [policy_map_program.map_global_event_claims_with_aggregates,
      policy_map_program.map_global_event_claims, policy_invariant.event_claims,
      ite_eq_left outside, ok_bind, spec_ok, ConstructedGroup]

theorem cell_event_storage_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (shape : SourceShape program maps witness) (source : OriginalMapStorage program maps witness)
    (event map : Std.Usize) (selected : opt.Opt Std.Usize) :
    policy_map_program.cell_event_claims program maps witness event map selected
      ⦃ ConstructedGroup witness ⦄ := by
  by_cases hm : map.val < maps.maps.val.length
  · have insideMap : ¬map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hm
    by_cases hn : event.val < maps.events.val.length
    · have he : event.val < program.events.val.length := by simpa only [shape.events] using hn
      obtain ⟨B, C, D, E, L, budget⟩ := source.event_cell event map he hn hm selected
      exact constructed_group_spec witness _ B C
        (cell_event_claims_resources_at program maps witness event map he hn hm selected B C D E L budget)
    · have outside : event >= maps.events.len := by simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt hn
      simp only [policy_map_program.cell_event_claims, ite_eq_right insideMap,
        ite_eq_left outside, spec_ok, ConstructedGroup]
  · have outside : map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt hm
    simp only [policy_map_program.cell_event_claims, ite_eq_left outside, spec_ok, ConstructedGroup]

theorem frame_storage_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (shape : SourceShape program maps witness) (source : OriginalMapStorage program maps witness)
    (event map aggregate : Std.Usize) :
    policy_map_program.frame_claims program maps witness event map aggregate
      ⦃ ConstructedGroup witness ⦄ := by
  by_cases hm : map.val < maps.maps.val.length
  · have insideMap : ¬map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hm
    by_cases hn : event.val < maps.events.val.length
    · have insideEvent : ¬event >= maps.events.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hn
      have he : event.val < program.events.val.length := by simpa only [shape.events] using hn
      by_cases ha : aggregate.val < (maps.maps.val[map.val]'hm).aggregates.val.length
      · obtain ⟨B, C, D, F, E, L, budget⟩ := source.event_frame event map aggregate he hn hm ha
        exact constructed_group_spec witness _ B C
          (frame_claims_resources_at program maps witness event map aggregate he hn hm ha B C D F E L budget)
      · have outside : aggregate >= (maps.maps.val[map.val]'hm).aggregates.len := by
          simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt ha
        simp only [policy_map_program.frame_claims, ite_eq_right insideMap, ite_eq_right insideEvent,
          alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hm), ok_bind,
          ite_eq_left outside, spec_ok, ConstructedGroup]
    · have outside : event >= maps.events.len := by simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt hn
      simp only [policy_map_program.frame_claims, ite_eq_right insideMap, ite_eq_left outside,
        spec_ok, ConstructedGroup]
  · have outside : map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt hm
    simp only [policy_map_program.frame_claims, ite_eq_left outside, spec_ok, ConstructedGroup]

theorem aggregate_event_storage_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (shape : SourceShape program maps witness) (source : OriginalMapStorage program maps witness)
    (event map aggregate : Std.Usize) :
    policy_map_program.event_aggregate_claims program maps witness event map aggregate
      ⦃ ConstructedGroup witness ⦄ := by
  by_cases hm : map.val < maps.maps.val.length
  · have insideMap : ¬map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hm
    by_cases hn : event.val < maps.events.val.length
    · have insideEvent : ¬event >= maps.events.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hn
      have he : event.val < program.events.val.length := by simpa only [shape.events] using hn
      by_cases ha : aggregate.val < (maps.maps.val[map.val]'hm).aggregates.val.length
      · obtain ⟨B, C, D, L, F, budget⟩ := source.event_aggregate event map aggregate he hn hm ha
        apply spec_mono (event_aggregate_claims_resources_at program maps witness event map aggregate
          he hn hm ha B C D L F budget)
        intro result established
        cases result with
        | None => trivial
        | Some group => exact ⟨B, C, established.1⟩
      · have outside : aggregate >= (maps.maps.val[map.val]'hm).aggregates.len := by
          simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt ha
        simp only [policy_map_program.event_aggregate_claims, ite_eq_right insideMap, ite_eq_right insideEvent,
          alloc.vec.Vec.index_slice_index,
          eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hm), ok_bind,
          ite_eq_left outside, spec_ok, ConstructedGroup]
    · have outside : event >= maps.events.len := by simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt hn
      simp only [policy_map_program.event_aggregate_claims, ite_eq_right insideMap, ite_eq_left outside,
        spec_ok, ConstructedGroup]
  · have outside : map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using Nat.le_of_not_lt hm
    simp only [policy_map_program.event_aggregate_claims, ite_eq_left outside, spec_ok, ConstructedGroup]

/-- The source budgets discharge every actual cursor constructor. No capacity
premise refers to a constructed claim group. -/
theorem constructor_storage (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (shape : SourceShape program maps witness) (source : OriginalMapStorage program maps witness) :
    ConstructorStorage program maps witness := by
  refine ⟨?_, ?_, ?_, ?_, global_event_storage_spec program maps witness shape source,
    cell_event_storage_spec program maps witness shape source,
    frame_storage_spec program maps witness shape source,
    aggregate_event_storage_spec program maps witness shape source⟩
  · obtain ⟨B, C, budget⟩ := source.initial
    apply spec_mono (initial_claims_resources_spec program witness.global witness.global.proofs.deref B C budget)
    intro result established
    cases result with
    | None => trivial
    | Some group => exact ⟨B, C, established⟩
  · intro map hi selected
    obtain ⟨B, C, D, budget⟩ := source.initial_cell map hi selected
    exact constructed_group_spec witness _ B C
      (initial_cell_budget_spec program (maps.maps.val[map.val]'hi).schema (predicatesAt witness map.val)
        selected witness.global.proofs.deref B C D budget)
  · intro map hi aggregate
    obtain ⟨B, C, D, budget⟩ := source.initial_aggregate map hi
    exact constructed_group_spec witness _ B C
      (initial_aggregate_budget_spec program (maps.maps.val[map.val]'hi) witness.global aggregate
        witness.global.proofs.deref B C D budget)
  · intro map hi aggregate
    obtain ⟨B, C, D, budget⟩ := source.default_value map hi
    exact constructed_group_spec witness _ B C
      (default_value_budget_spec program (maps.maps.val[map.val]'hi) aggregate
        witness.global.proofs.deref B C D budget)

end SemArb.Realization.PolicyMapProgramResources
