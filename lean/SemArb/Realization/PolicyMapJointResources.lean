import SemArb.Realization.PolicyMapGlobalResources

/-! Native-cell and aggregate-frame constructors share the same original support
appender. Their storage bounds include every other map's retained lookup facts. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapJointResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyProgramVerification
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapEventResources
open SemArb.Realization.PolicyMapFrameResources SemArb.Realization.PolicyMapGlobalResources
open SemArb.Realization.PolicyMapEventClaims SemArb.Realization.PolicyMapFrame
open SemArb.Realization.PolicyMapSupport SemArb.Realization.PolicyMapCoordinates

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

structure CellEventBudget (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (map : Std.Usize) (hmap : map.val < maps.maps.val.length) (selected : opt.Opt Std.Usize)
    (B C D E L : Nat) : Prop where
  transition : TransitionWF source.transition
  maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val
  original : MapEventBudget program witness.global source witness.global.proofs.deref
    (maps.maps.val[map.val]'hmap).schema (accessesAt native map.val) (predicatesAt witness map.val) selected B C D
  support : JointSupportBudget program maps witness native B C E L
    (mapLayout program.state.val (maps.maps.val[map.val]'hmap).schema (accessesAt native map.val).val).length
    (predicatesAt witness map.val).val.length
    (mapPremiseBound program witness.global source (accessesAt native map.val).val (predicatesAt witness map.val).val)
    program.bounds.val.length witness.global.proofs.val.length witness.global.proofs.val

def CellEventOrigin (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (selected : opt.Opt Std.Usize) (output : policy_map.MapClaimGroup) : Prop :=
  ∃ base,
    policy_map.map_event_claims program witness.global (maps.maps.val[map.val]'hmap).schema
      (accessesAt (maps.events.val[event.val]'hnative) map.val) (predicatesAt witness map.val)
      event selected = ok (.Some base) ∧
    EventGroupEstablished program witness.global (program.events.val[event.val]'hevent) hwf
      (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
      (predicatesAt witness map.val) selected base ∧
    policy_map_program.append_map_support program maps witness event (.Some map) base = ok (true, output) ∧
    JointSupportEstablished program maps witness (maps.events.val[event.val]'hnative) base output

theorem cell_event_claims_origin_at (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (selected : opt.Opt Std.Usize) (B C D E L : Nat)
    (hr : CellEventBudget program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hnative) map hmap selected B C D E L) :
    policy_map_program.cell_event_claims program maps witness event map selected ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ∧
          CellEventOrigin program maps witness event map hevent hnative hmap hr.transition selected group ⦄ := by
  have hm : ¬map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hmap
  have he : ¬event >= maps.events.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hnative
  have ha : map.val < (maps.events.val[event.val]'hnative).accesses.val.length := by
    rw [hr.support.access_shape]
    exact hmap
  have hp : map.val < witness.predicates.val.length := by rw [hr.support.predicate_shape]; exact hmap
  have hna : ¬map >= (maps.events.val[event.val]'hnative).accesses.len := by
    simpa [alloc.vec.Vec.len] using not_le.mpr ha
  have hnp : ¬map >= witness.predicates.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hp
  unfold policy_map_program.cell_event_claims
  rw [ite_eq_right hm, ite_eq_right he, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events event hnative), ok_bind,
    ite_eq_right hna, ite_eq_right hnp, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hmap), ok_bind,
    alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (maps.events.val[event.val]'hnative).accesses map ha), ok_bind,
    alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.predicates map hp), ok_bind]
  have hae : (accessesAt (maps.events.val[event.val]'hnative) map.val) =
      ((maps.events.val[event.val]'hnative).accesses.val[map.val]'ha).deref := by
    simp only [accessesAt, List.getD_eq_getElem _ _ ha]
  have hpe : predicatesAt witness map.val = (witness.predicates.val[map.val]'hp).deref := by
    simp only [predicatesAt, List.getD_eq_getElem _ _ hp]
  rw [← hae, ← hpe]
  apply WP.spec_bind (spec_with_eq _ _ (conjoin_spec _ _ _
    (map_event_claims_resources_spec program witness.global event hevent hr.transition hr.maintenance
      witness.global.proofs.deref (maps.maps.val[map.val]'hmap).schema
      (accessesAt (maps.events.val[event.val]'hnative) map.val) (predicatesAt witness map.val)
      selected B C D hr.original)
    (map_event_claims_spec program witness.global event hevent hr.transition hr.maintenance witness.global.proofs.deref
      (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
      (predicatesAt witness map.val) selected B C D hr.original.toMapEventSourceStorage)))
  intro baseResult hbase
  cases baseResult with
  | None => simp
  | Some base =>
    obtain ⟨hbaseRun, hbase⟩ := hbase
    have hpres := event_premises_storage program witness.global _ hr.transition hr.maintenance witness.global.proofs.deref
      (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
      (predicatesAt witness map.val) selected base.state base.claims.premises B C D hr.original
      hbase.2.state hbase.2.premise_origin
    apply bind_pair_spec (spec_with_eq _ _ (append_support_source_resources_spec program maps witness event hnative (.Some map)
      base witness.global.proofs.deref B C E L _ _ _ _ _ hr.support hbase.1
      (by have hs := hbase.2.state.coordinates.layout
          simpa only [alloc.vec.Vec.deref, Slice.from_val, hs] using le_refl
            (mapLayout program.state.val (maps.maps.val[map.val]'hmap).schema
              (accessesAt (maps.events.val[event.val]'hnative) map.val).val).length)
      (le_of_eq hbase.2.target_count) hpres.1
      (by simpa only [hbase.2.bounds] using le_refl program.bounds.val.length)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val, le_refl])))
    intro valid output ⟨houtputRun, houtput⟩
    cases valid with
    | false => simp
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨houtput.1, base, hbaseRun, hbase.2, houtputRun, houtput.2.2⟩

theorem cell_event_claims_resources_at (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (selected : opt.Opt Std.Usize) (B C D E L : Nat)
    (hr : CellEventBudget program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hnative) map hmap selected B C D E L) :
    policy_map_program.cell_event_claims program maps witness event map selected ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ⦄ := by
  apply spec_mono (cell_event_claims_origin_at program maps witness event map hevent hnative hmap
    selected B C D E L hr)
  intro result checked
  cases result with
  | None => trivial
  | Some group => exact checked.1

structure JointFrameBudget (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (map : Std.Usize) (hmap : map.val < maps.maps.val.length) (aggregate : policy_map.MapAggregate)
    (B C D F E L : Nat) : Prop where
  transition : TransitionWF source.transition
  maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val
  original : MapFrameBudget program witness.global source witness.global.proofs.deref
    (maps.maps.val[map.val]'hmap).schema (accessesAt native map.val) (predicatesAt witness map.val) aggregate B C D F
  support : JointSupportBudget program maps witness native B C E L
    (mapLayout program.state.val (maps.maps.val[map.val]'hmap).schema (accessesAt native map.val).val).length 2
    (mapPremiseBound program witness.global source (accessesAt native map.val).val (predicatesAt witness map.val).val)
    program.bounds.val.length witness.global.proofs.val.length witness.global.proofs.val

def JointFrameOrigin (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (hwf : TransitionWF (program.events.val[event.val]'hevent).transition)
    (aggregate : policy_map.MapAggregate) (output : policy_map.MapClaimGroup) : Prop :=
  ∃ base,
    policy_map.map_value_frame program witness.global (maps.maps.val[map.val]'hmap).schema
      (accessesAt (maps.events.val[event.val]'hnative) map.val) (predicatesAt witness map.val)
      event aggregate = ok (.Some base) ∧
    FrameGroupEstablished program witness.global (program.events.val[event.val]'hevent) hwf
      (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
      (predicatesAt witness map.val) aggregate base ∧
    policy_map_program.append_map_support program maps witness event (.Some map) base = ok (true, output) ∧
    JointSupportEstablished program maps witness (maps.events.val[event.val]'hnative) base output

theorem frame_claims_origin_at (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map aggregate : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (haggregate : aggregate.val < (maps.maps.val[map.val]'hmap).aggregates.val.length)
    (B C D F E L : Nat)
    (hr : JointFrameBudget program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hnative) map hmap
      ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate) B C D F E L) :
    policy_map_program.frame_claims program maps witness event map aggregate ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ∧
          JointFrameOrigin program maps witness event map hevent hnative hmap hr.transition
            ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate) group ⦄ := by
  have hm : ¬map >= maps.maps.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hmap
  have he : ¬event >= maps.events.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hnative
  have hg : ¬aggregate >= (maps.maps.val[map.val]'hmap).aggregates.len := by
    simpa [alloc.vec.Vec.len] using not_le.mpr haggregate
  have ha : map.val < (maps.events.val[event.val]'hnative).accesses.val.length := by
    rw [hr.support.access_shape]
    exact hmap
  have hp : map.val < witness.predicates.val.length := by rw [hr.support.predicate_shape]; exact hmap
  have hna : ¬map >= (maps.events.val[event.val]'hnative).accesses.len := by
    simpa [alloc.vec.Vec.len] using not_le.mpr ha
  have hnp : ¬map >= witness.predicates.len := by simpa [alloc.vec.Vec.len] using not_le.mpr hp
  unfold policy_map_program.frame_claims
  rw [ite_eq_right hm, ite_eq_right he, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hmap), ok_bind,
    ite_eq_right hg, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events event hnative), ok_bind,
    ite_eq_right hna, ite_eq_right hnp, alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (maps.events.val[event.val]'hnative).accesses map ha), ok_bind,
    alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.predicates map hp), ok_bind,
    alloc.vec.Vec.index_slice_index,
    eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (maps.maps.val[map.val]'hmap).aggregates aggregate haggregate), ok_bind]
  have hae : accessesAt (maps.events.val[event.val]'hnative) map.val =
      ((maps.events.val[event.val]'hnative).accesses.val[map.val]'ha).deref := by
    simp only [accessesAt, List.getD_eq_getElem _ _ ha]
  have hpe : predicatesAt witness map.val = (witness.predicates.val[map.val]'hp).deref := by
    simp only [predicatesAt, List.getD_eq_getElem _ _ hp]
  rw [← hae, ← hpe]
  have hcap : 2 * (frameSourceCost (program.events.val[event.val]'hevent)
      (accessesAt (maps.events.val[event.val]'hnative) map.val).val
      ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate).contribution + 2) + 4 < Usize.max := by
    have := hr.original.source_cost
    have := hr.original.coefficients
    have := hr.original.event.coefficient_bound
    have := hr.original.event.coefficient_capacity
    omega
  apply WP.spec_bind (spec_with_eq _ _ (conjoin_spec _ _ _
    (map_value_frame_resources_spec program witness.global event hevent hr.transition hr.maintenance
      witness.global.proofs.deref (maps.maps.val[map.val]'hmap).schema
      (accessesAt (maps.events.val[event.val]'hnative) map.val) (predicatesAt witness map.val)
      ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate) B C D F hr.original)
    (map_value_frame_spec program witness.global event hevent hr.transition hr.maintenance witness.global.proofs.deref
      (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
      (predicatesAt witness map.val) ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate)
      B C D hr.original.event.toMapEventSourceStorage hr.original.contribution_wf hcap)))
  intro baseResult hbase
  cases baseResult with
  | None => simp
  | Some base =>
    obtain ⟨hbaseRun, hbase⟩ := hbase
    have hpres := event_premises_storage program witness.global _ hr.transition hr.maintenance witness.global.proofs.deref
      (maps.maps.val[map.val]'hmap).schema (accessesAt (maps.events.val[event.val]'hnative) map.val)
      (predicatesAt witness map.val) .None base.state base.claims.premises B C D hr.original.event
      hbase.2.state hbase.2.premise_origin
    apply bind_pair_spec (spec_with_eq _ _ (append_support_source_resources_spec program maps witness event hnative (.Some map)
      base witness.global.proofs.deref B C E L _ _ _ _ _ hr.support hbase.1
      (by have hs := hbase.2.state.coordinates.layout
          simpa only [alloc.vec.Vec.deref, Slice.from_val, hs] using le_refl
            (mapLayout program.state.val (maps.maps.val[map.val]'hmap).schema
              (accessesAt (maps.events.val[event.val]'hnative) map.val).val).length)
      (le_of_eq hbase.2.target_count) hpres.1
      (by simpa only [hbase.2.bounds] using le_refl program.bounds.val.length)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val, le_refl])))
    intro valid output ⟨houtputRun, houtput⟩
    cases valid with
    | false => simp
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨houtput.1, base, hbaseRun, hbase.2, houtputRun, houtput.2.2⟩

theorem frame_claims_resources_at (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event map aggregate : Std.Usize) (hevent : event.val < program.events.val.length)
    (hnative : event.val < maps.events.val.length) (hmap : map.val < maps.maps.val.length)
    (haggregate : aggregate.val < (maps.maps.val[map.val]'hmap).aggregates.val.length)
    (B C D F E L : Nat)
    (hr : JointFrameBudget program maps witness (program.events.val[event.val]'hevent)
      (maps.events.val[event.val]'hnative) map hmap
      ((maps.maps.val[map.val]'hmap).aggregates.val[aggregate.val]'haggregate) B C D F E L) :
    policy_map_program.frame_claims program maps witness event map aggregate ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ⦄ := by
  apply spec_mono (frame_claims_origin_at program maps witness event map aggregate hevent hnative hmap
    haggregate B C D F E L hr)
  intro result checked
  cases result with
  | None => trivial
  | Some group => exact checked.1

end SemArb.Realization.PolicyMapJointResources
