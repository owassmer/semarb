import SemArb.Realization.PolicyMapVerification
import SemArb.Realization.PolicyMapProgramClaims
import SemArb.Realization.PolicyMapSupport

/-! The claim cursor traverses the original finite declarations. Its progress is ordered
lexicographically by phase, remaining events, maps, cell/aggregate phase, remaining rows
and equality side. These counters describe proof syntax, never financial states. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace SemArb.Realization.PolicyMapCursor

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyMapVerification SemArb.Realization.PolicyMapProgramClaims
open SemArb.Realization.PolicyMapSupport

abbrev Rank := Nat × Nat × Nat × Nat × Nat × Nat

def initialCount (maps : policy_map_program.MapProgram) (map : Nat) : Nat :=
  (maps.maps.val.map (fun declaration => declaration.schema.initial.val.length)).getD map 0

def aggregateCount (maps : policy_map_program.MapProgram) (map : Nat) : Nat :=
  (maps.maps.val.map (fun declaration => declaration.aggregates.val.length)).getD map 0

def accessCount (maps : policy_map_program.MapProgram) (event map : Nat) : Nat :=
  ((maps.events.val.getD event ⟨alloc.vec.Vec.new (alloc.vec.Vec policy_map.MapAccess)⟩).accesses.val.map
    (fun accesses => accesses.val.length)).getD map 0

def cursorRank (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram) :
    policy_map_program.MapClaimCursor → Rank
  | .GlobalInitial => (3, 0, 0, 0, 0, 0)
  | .InitialCell map cell => (2, 0, maps.maps.val.length - map.val, 2, initialCount maps map.val - cell.val, 0)
  | .InitialAggregate map aggregate default =>
      (2, 0, maps.maps.val.length - map.val, 1, aggregateCount maps map.val - aggregate.val,
        if default then 0 else 1)
  | .GlobalEvent event => (1, program.events.val.length - event.val, maps.maps.val.length + 1, 3, 0, 0)
  | .EventCell event map access =>
      (1, program.events.val.length - event.val, maps.maps.val.length - map.val, 2,
        accessCount maps event.val map.val - access.val, 0)
  | .EventAggregate event map aggregate frame =>
      (1, program.events.val.length - event.val, maps.maps.val.length - map.val, 1,
        aggregateCount maps map.val - aggregate.val, if frame then 1 else 0)
  | .Complete => (0, 0, 0, 0, 0, 0)

inductive CursorProgress (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram) :
    policy_map_program.MapClaimCursor → policy_map_program.MapClaimCursor → Prop
  | globalInitial : CursorProgress program maps .GlobalInitial (.InitialCell 0#usize 0#usize)
  | initialNext (map cell next : Std.Usize)
      (inside : cell.val < initialCount maps map.val) (successor : next.val = cell.val + 1) :
      CursorProgress program maps (.InitialCell map cell) (.InitialCell map next)
  | initialDefault (map cell : Std.Usize) :
      CursorProgress program maps (.InitialCell map cell) (.InitialAggregate map 0#usize false)
  | initialAggregateSide (map aggregate : Std.Usize) :
      CursorProgress program maps (.InitialAggregate map aggregate false) (.InitialAggregate map aggregate true)
  | initialAggregateNext (map aggregate next : Std.Usize)
      (inside : aggregate.val < aggregateCount maps map.val) (successor : next.val = aggregate.val + 1) :
      CursorProgress program maps (.InitialAggregate map aggregate true) (.InitialAggregate map next false)
  | initialMapNext (map next aggregate : Std.Usize)
      (inside : map.val < maps.maps.val.length) (successor : next.val = map.val + 1) :
      CursorProgress program maps (.InitialAggregate map aggregate false) (.InitialCell next 0#usize)
  | initialFinished (map cell : Std.Usize) :
      CursorProgress program maps (.InitialCell map cell) (.GlobalEvent 0#usize)
  | globalEvent (event : Std.Usize) :
      CursorProgress program maps (.GlobalEvent event) (.EventCell event 0#usize 0#usize)
  | eventNext (event next map access : Std.Usize)
      (inside : event.val < program.events.val.length) (successor : next.val = event.val + 1) :
      CursorProgress program maps (.EventCell event map access) (.GlobalEvent next)
  | eventCellNext (event map access next : Std.Usize)
      (inside : access.val < accessCount maps event.val map.val) (successor : next.val = access.val + 1) :
      CursorProgress program maps (.EventCell event map access) (.EventCell event map next)
  | eventDefault (event map access : Std.Usize) :
      CursorProgress program maps (.EventCell event map access) (.EventAggregate event map 0#usize true)
  | eventAggregateSide (event map aggregate : Std.Usize) :
      CursorProgress program maps (.EventAggregate event map aggregate true) (.EventAggregate event map aggregate false)
  | eventAggregateNext (event map aggregate next : Std.Usize)
      (inside : aggregate.val < aggregateCount maps map.val) (successor : next.val = aggregate.val + 1) :
      CursorProgress program maps (.EventAggregate event map aggregate false) (.EventAggregate event map next true)
  | eventMapNext (event map next aggregate : Std.Usize)
      (inside : map.val < maps.maps.val.length) (successor : next.val = map.val + 1) :
      CursorProgress program maps (.EventAggregate event map aggregate true) (.EventCell event next 0#usize)
  | finished (event : Std.Usize) : CursorProgress program maps (.GlobalEvent event) .Complete

private theorem nat_less {a b : Nat} (h : a < b) : WellFoundedRelation.rel a b := h

theorem progress_decreases (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (before after : policy_map_program.MapClaimCursor) (progress : CursorProgress program maps before after) :
    WellFoundedRelation.rel (cursorRank program maps after) (cursorRank program maps before) := by
  cases progress with
  | globalInitial => exact Prod.Lex.left _ _ (by apply nat_less; decide)
  | initialNext map cell next inside successor =>
    apply Prod.Lex.right 2
    apply Prod.Lex.right 0
    apply Prod.Lex.right _
    apply Prod.Lex.right 2
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | initialDefault map cell =>
    apply Prod.Lex.right 2
    apply Prod.Lex.right 0
    apply Prod.Lex.right _
    exact Prod.Lex.left _ _ (by apply nat_less; decide)
  | initialAggregateSide map aggregate =>
    apply Prod.Lex.right 2
    apply Prod.Lex.right 0
    apply Prod.Lex.right _
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    apply nat_less
    decide
  | initialAggregateNext map aggregate next inside successor =>
    apply Prod.Lex.right 2
    apply Prod.Lex.right 0
    apply Prod.Lex.right _
    apply Prod.Lex.right 1
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | initialMapNext map next aggregate inside successor =>
    apply Prod.Lex.right 2
    apply Prod.Lex.right 0
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | initialFinished map cell => exact Prod.Lex.left _ _ (by apply nat_less; decide)
  | globalEvent event =>
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | eventNext event next map access inside successor =>
    apply Prod.Lex.right 1
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | eventCellNext event map access next inside successor =>
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    apply Prod.Lex.right _
    apply Prod.Lex.right 2
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | eventDefault event map access =>
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    apply Prod.Lex.right _
    exact Prod.Lex.left _ _ (by apply nat_less; decide)
  | eventAggregateSide event map aggregate =>
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    apply Prod.Lex.right _
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    apply nat_less
    decide
  | eventAggregateNext event map aggregate next inside successor =>
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    apply Prod.Lex.right _
    apply Prod.Lex.right 1
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | eventMapNext event map next aggregate inside successor =>
    apply Prod.Lex.right 1
    apply Prod.Lex.right _
    exact Prod.Lex.left _ _ (by apply nat_less; omega)
  | finished event => exact Prod.Lex.left _ _ (by apply nat_less; decide)

theorem initial_count_at (maps : policy_map_program.MapProgram) (index : Nat) (hi : index < maps.maps.val.length) :
    initialCount maps index = (maps.maps.val[index]'hi).schema.initial.val.length := by
  unfold initialCount
  rw [List.getD_eq_getElem (maps.maps.val.map (fun declaration => declaration.schema.initial.val.length)) 0
    (by simpa only [List.length_map] using hi), List.getElem_map]

theorem aggregate_count_at (maps : policy_map_program.MapProgram) (index : Nat) (hi : index < maps.maps.val.length) :
    aggregateCount maps index = (maps.maps.val[index]'hi).aggregates.val.length := by
  unfold aggregateCount
  rw [List.getD_eq_getElem (maps.maps.val.map (fun declaration => declaration.aggregates.val.length)) 0
    (by simpa only [List.length_map] using hi), List.getElem_map]

theorem access_count_at (maps : policy_map_program.MapProgram) (event map : Nat)
    (he : event < maps.events.val.length) (hm : map < (maps.events.val[event]'he).accesses.val.length) :
    accessCount maps event map = ((maps.events.val[event]'he).accesses.val[map]'hm).val.length := by
  unfold accessCount
  rw [List.getD_eq_getElem maps.events.val _ he]
  rw [List.getD_eq_getElem ((maps.events.val[event]'he).accesses.val.map (fun accesses => accesses.val.length)) 0
    (by simpa only [List.length_map] using hm), List.getElem_map]

structure SourceShape (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) : Prop where
  predicates : witness.predicates.val.length = maps.maps.val.length
  events : maps.events.val.length = program.events.val.length
  accesses : ∀ source ∈ maps.events.val, source.accesses.val.length = maps.maps.val.length
  maps_length : maps.maps.val.length < Usize.max
  events_length : program.events.val.length < Usize.max
  initial_length : ∀ declaration ∈ maps.maps.val, declaration.schema.initial.val.length < Usize.max
  aggregate_length : ∀ declaration ∈ maps.maps.val, declaration.aggregates.val.length < Usize.max
  access_length : ∀ source ∈ maps.events.val, ∀ accesses ∈ source.accesses.val, accesses.val.length < Usize.max

def ConstructedGroup (witness : policy_map_program.MapInvariantWitness) : opt.Opt policy_map.MapClaimGroup → Prop
  | .None => True
  | .Some group => GroupStorage witness group

/-- These per-constructor storage contracts are discharged by original source syntax.
They contain no assumed implication, invariant, aggregate equality or growth claim. -/
structure ConstructorStorage (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) : Prop where
  initial : policy_invariant.initial_claims program witness.global ⦃ result => match result with
    | .None => True
    | .Some claims => GroupStorage witness ⟨program.state, claims⟩ ⦄
  initial_cell : ∀ (map : Std.Usize) (hi : map.val < maps.maps.val.length) (selected : opt.Opt Std.Usize),
    policy_map.map_initial_claims program (maps.maps.val[map.val]'hi).schema
      (predicatesAt witness map.val) selected ⦃ ConstructedGroup witness ⦄
  initial_aggregate : ∀ (map : Std.Usize) (hi : map.val < maps.maps.val.length) (aggregate : Std.Usize),
    policy_map_program.initial_aggregate_claims program (maps.maps.val[map.val]'hi) witness.global aggregate
      ⦃ ConstructedGroup witness ⦄
  default_value : ∀ (map : Std.Usize) (hi : map.val < maps.maps.val.length) (aggregate : Std.Usize),
    policy_map_program.default_value_claims program (maps.maps.val[map.val]'hi) aggregate
      ⦃ ConstructedGroup witness ⦄
  global_event : ∀ event, policy_map_program.map_global_event_claims_with_aggregates program maps witness event
    ⦃ ConstructedGroup witness ⦄
  event_cell : ∀ event map selected, policy_map_program.cell_event_claims program maps witness event map selected
    ⦃ ConstructedGroup witness ⦄
  event_frame : ∀ event map aggregate, policy_map_program.frame_claims program maps witness event map aggregate
    ⦃ ConstructedGroup witness ⦄
  event_aggregate : ∀ event map aggregate, policy_map_program.event_aggregate_claims program maps witness event map aggregate
    ⦃ ConstructedGroup witness ⦄

def StepResult (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (cursor : policy_map_program.MapClaimCursor) :
    opt.Opt policy_map_program.MapClaimStep → Prop
  | .None => True
  | .Some step => CursorProgress program maps cursor step.next ∧ ConstructedGroup witness step.group

theorem step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (cursor next : policy_map_program.MapClaimCursor)
    (group : policy_map.MapClaimGroup) (hp : CursorProgress program maps cursor next)
    (hg : GroupStorage witness group) :
    policy_map_program.step next group ⦃ StepResult program maps witness cursor ⦄ := by
  simp only [policy_map_program.step, spec_ok, StepResult, ConstructedGroup]
  exact ⟨hp, hg⟩

theorem advance_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (cursor next : policy_map_program.MapClaimCursor)
    (hp : CursorProgress program maps cursor next) :
    policy_map_program.advance next ⦃ StepResult program maps witness cursor ⦄ := by
  simp only [policy_map_program.advance, spec_ok, StepResult, ConstructedGroup]
  exact ⟨hp, trivial⟩

theorem global_initial_step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (storage : ConstructorStorage program maps witness) :
    policy_map_program.map_claim_step program maps witness .GlobalInitial
      ⦃ StepResult program maps witness .GlobalInitial ⦄ := by
  simp only [policy_map_program.map_claim_step]
  apply WP.spec_bind storage.initial
  intro result hresult
  cases result with
  | None => simp [StepResult]
  | Some group =>
    simp only [global_group_eq, ok_bind]
    exact step_spec program maps witness .GlobalInitial _ _ .globalInitial hresult

theorem global_event_step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (storage : ConstructorStorage program maps witness)
    (event : Std.Usize) :
    policy_map_program.map_claim_step program maps witness (.GlobalEvent event)
      ⦃ StepResult program maps witness (.GlobalEvent event) ⦄ := by
  simp only [policy_map_program.map_claim_step]
  by_cases hend : event = alloc.vec.Vec.len program.events
  · rw [ite_eq_left hend]
    exact advance_spec program maps witness _ _ (.finished event)
  · rw [ite_eq_right hend]
    apply WP.spec_bind (storage.global_event event)
    intro result hresult
    cases result with
    | None => simp [StepResult]
    | Some group => exact step_spec program maps witness _ _ group (.globalEvent event) hresult

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

theorem initial_cell_step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (shape : SourceShape program maps witness)
    (storage : ConstructorStorage program maps witness) (map cell : Std.Usize) :
    policy_map_program.map_claim_step program maps witness (.InitialCell map cell)
      ⦃ StepResult program maps witness (.InitialCell map cell) ⦄ := by
  simp only [policy_map_program.map_claim_step]
  by_cases hmap : map < alloc.vec.Vec.len maps.maps
  · have hi : map.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using hmap
    have hnotEnd : map ≠ alloc.vec.Vec.len maps.maps := ne_of_lt hmap
    have hnotBad : ¬map >= alloc.vec.Vec.len maps.maps := not_le.mpr hmap
    have hp : map.val < witness.predicates.val.length := by rw [shape.predicates]; exact hi
    have hnotPred : ¬map >= alloc.vec.Vec.len witness.predicates := by simpa [alloc.vec.Vec.len] using not_le.mpr hp
    rw [ite_eq_right hnotEnd, ite_eq_right hnotBad, ite_eq_right hnotPred,
      alloc.vec.Vec.index_slice_index, eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hi), ok_bind]
    by_cases hbad : cell > alloc.vec.Vec.len (maps.maps.val[map.val]'hi).schema.initial
    · simp [hbad, StepResult]
    · rw [ite_eq_right hbad]
      have hc : cell.val ≤ (maps.maps.val[map.val]'hi).schema.initial.val.length := by
        simpa [alloc.vec.Vec.len] using not_lt.mp hbad
      have hchoose : (if cell = alloc.vec.Vec.len (maps.maps.val[map.val]'hi).schema.initial then
            ok (opt.Opt.None, policy_map_program.MapClaimCursor.InitialAggregate map 0#usize false)
          else do
            let next ← SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add cell 1#usize
            ok (opt.Opt.Some cell, policy_map_program.MapClaimCursor.InitialCell map next))
          ⦃ result => CursorProgress program maps (.InitialCell map cell) result.2 ⦄ := by
        split
        · rw [spec_ok]
          exact .initialDefault map cell
        · rename_i hnotLast
          have hcLt : cell.val < (maps.maps.val[map.val]'hi).schema.initial.val.length := by
            have hne : cell.val ≠ (maps.maps.val[map.val]'hi).schema.initial.val.length := by
              simpa [alloc.vec.Vec.len] using hnotLast
            omega
          apply WP.spec_bind (Usize.add_spec (x := cell) (y := 1#usize) (by
            have := shape.initial_length _ (List.getElem_mem hi)
            simp; omega))
          intro next hnext
          rw [spec_ok]
          exact .initialNext map cell next (by simpa only [initial_count_at maps map.val hi] using hcLt)
            (by simpa using hnext)
      apply bind_pair_spec hchoose
      intro selected next hnext
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.predicates map hp), ok_bind]
      have hs := storage.initial_cell map hi selected
      simp only [predicatesAt, List.getD_eq_getElem _ _ hp] at hs
      apply WP.spec_bind hs
      intro result hresult
      cases result with
      | None => simp [StepResult]
      | Some group => exact step_spec program maps witness _ _ group hnext hresult
  · have hbad : map >= alloc.vec.Vec.len maps.maps := le_of_not_gt hmap
    by_cases hend : map = alloc.vec.Vec.len maps.maps
    · rw [ite_eq_left hend]
      by_cases hzero : cell = 0#usize
      · rw [ite_eq_left hzero]
        exact advance_spec program maps witness _ _ (.initialFinished map cell)
      · simp [hzero, hbad, StepResult]
    · simp [hend, hbad, StepResult]

theorem initial_aggregate_step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (shape : SourceShape program maps witness)
    (storage : ConstructorStorage program maps witness) (map aggregate : Std.Usize) (default : Bool) :
    policy_map_program.map_claim_step program maps witness (.InitialAggregate map aggregate default)
      ⦃ StepResult program maps witness (.InitialAggregate map aggregate default) ⦄ := by
  simp only [policy_map_program.map_claim_step]
  by_cases hbadMap : map >= alloc.vec.Vec.len maps.maps
  · simp [hbadMap, StepResult]
  · rw [ite_eq_right hbadMap]
    have hi : map.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using not_le.mp hbadMap
    rw [alloc.vec.Vec.index_slice_index, eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hi), ok_bind]
    by_cases hlast : aggregate = alloc.vec.Vec.len (maps.maps.val[map.val]'hi).aggregates
    · rw [ite_eq_left hlast]
      cases default with
      | true => simp [hlast, StepResult]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (Usize.add_spec (x := map) (y := 1#usize) (by have := shape.maps_length; simp; omega))
        intro next hnext
        exact advance_spec program maps witness _ _ (.initialMapNext map next aggregate hi (by simpa using hnext))
    · rw [ite_eq_right hlast]
      by_cases hbadAggregate : aggregate >= alloc.vec.Vec.len (maps.maps.val[map.val]'hi).aggregates
      · simp [hbadAggregate, StepResult]
      · rw [ite_eq_right hbadAggregate]
        have ha : aggregate.val < (maps.maps.val[map.val]'hi).aggregates.val.length := by
          simpa [alloc.vec.Vec.len] using not_le.mp hbadAggregate
        cases default with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [Aeneas.Std.bind_assoc, ok_bind]
          apply WP.spec_bind (storage.initial_aggregate map hi aggregate)
          intro result hresult
          cases result with
          | None => simp [StepResult]
          | Some group => exact step_spec program maps witness _ _ group (.initialAggregateSide map aggregate) hresult
        | true =>
          simp only [↓reduceIte]
          simp only [Aeneas.Std.bind_assoc, ok_bind]
          apply WP.spec_bind (storage.default_value map hi aggregate)
          intro result hresult
          apply WP.spec_bind (Usize.add_spec (x := aggregate) (y := 1#usize) (by
            have := shape.aggregate_length _ (List.getElem_mem hi)
            simp; omega))
          intro next hnext
          cases result with
          | None => simp [StepResult]
          | Some group =>
            exact step_spec program maps witness _ _ group (.initialAggregateNext map aggregate next
              (by simpa only [aggregate_count_at maps map.val hi] using ha) (by simpa using hnext)) hresult

theorem event_cell_step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (shape : SourceShape program maps witness)
    (storage : ConstructorStorage program maps witness) (event map access : Std.Usize) :
    policy_map_program.map_claim_step program maps witness (.EventCell event map access)
      ⦃ StepResult program maps witness (.EventCell event map access) ⦄ := by
  simp only [policy_map_program.map_claim_step]
  by_cases hbadEvent : event >= alloc.vec.Vec.len maps.events
  · simp [hbadEvent, StepResult]
  · rw [ite_eq_right hbadEvent]
    have he : event.val < maps.events.val.length := by simpa [alloc.vec.Vec.len] using not_le.mp hbadEvent
    have hpe : event.val < program.events.val.length := by simpa only [shape.events] using he
    by_cases hmap : map < alloc.vec.Vec.len maps.maps
    · have hi : map.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using hmap
      have hnotEnd : map ≠ alloc.vec.Vec.len maps.maps := ne_of_lt hmap
      have hnotBad : ¬map >= alloc.vec.Vec.len maps.maps := not_le.mpr hmap
      rw [ite_eq_right hnotEnd, ite_eq_right hnotBad, alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events event he), ok_bind]
      have hm : map.val < (maps.events.val[event.val]'he).accesses.val.length := by
        rw [shape.accesses _ (List.getElem_mem he)]
        exact hi
      have hnotAccess : ¬map >= alloc.vec.Vec.len (maps.events.val[event.val]'he).accesses := by
        simpa [alloc.vec.Vec.len] using not_le.mpr hm
      rw [ite_eq_right hnotAccess, alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec (maps.events.val[event.val]'he).accesses map hm), ok_bind]
      by_cases hbad : access > alloc.vec.Vec.len ((maps.events.val[event.val]'he).accesses.val[map.val]'hm)
      · simp [hbad, StepResult]
      · rw [ite_eq_right hbad]
        have ha : access.val ≤ ((maps.events.val[event.val]'he).accesses.val[map.val]'hm).val.length := by
          simpa [alloc.vec.Vec.len] using not_lt.mp hbad
        have hchoose : (if access = alloc.vec.Vec.len ((maps.events.val[event.val]'he).accesses.val[map.val]'hm) then
              ok (opt.Opt.None, policy_map_program.MapClaimCursor.EventAggregate event map 0#usize true)
            else do
              let next ← SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add access 1#usize
              ok (opt.Opt.Some access, policy_map_program.MapClaimCursor.EventCell event map next))
            ⦃ result => CursorProgress program maps (.EventCell event map access) result.2 ⦄ := by
          split
          · rw [spec_ok]
            exact .eventDefault event map access
          · rename_i hnotLast
            have haLt : access.val < ((maps.events.val[event.val]'he).accesses.val[map.val]'hm).val.length := by
              have hne : access.val ≠ ((maps.events.val[event.val]'he).accesses.val[map.val]'hm).val.length := by
                simpa [alloc.vec.Vec.len] using hnotLast
              omega
            apply WP.spec_bind (Usize.add_spec (x := access) (y := 1#usize) (by
              have := shape.access_length _ (List.getElem_mem he) _ (List.getElem_mem hm)
              simp; omega))
            intro next hnext
            rw [spec_ok]
            exact .eventCellNext event map access next
              (by simpa only [access_count_at maps event.val map.val he hm] using haLt) (by simpa using hnext)
        apply bind_pair_spec hchoose
        intro selected next hnext
        apply WP.spec_bind (storage.event_cell event map selected)
        intro result hresult
        cases result with
        | None => simp [StepResult]
        | Some group => exact step_spec program maps witness _ _ group hnext hresult
    · have hbad : map >= alloc.vec.Vec.len maps.maps := le_of_not_gt hmap
      by_cases hend : map = alloc.vec.Vec.len maps.maps
      · rw [ite_eq_left hend]
        by_cases hzero : access = 0#usize
        · rw [ite_eq_left hzero]
          apply WP.spec_bind (Usize.add_spec (x := event) (y := 1#usize) (by
            have := shape.events_length
            simp; omega))
          intro next hnext
          exact advance_spec program maps witness _ _ (.eventNext event next map access hpe (by simpa using hnext))
        · simp [hzero, hbad, StepResult]
      · simp [hend, hbad, StepResult]

theorem event_aggregate_step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (shape : SourceShape program maps witness)
    (storage : ConstructorStorage program maps witness) (event map aggregate : Std.Usize) (frame : Bool) :
    policy_map_program.map_claim_step program maps witness (.EventAggregate event map aggregate frame)
      ⦃ StepResult program maps witness (.EventAggregate event map aggregate frame) ⦄ := by
  simp only [policy_map_program.map_claim_step]
  by_cases hbadEvent : event >= alloc.vec.Vec.len maps.events
  · simp [hbadEvent, StepResult]
  · rw [ite_eq_right hbadEvent]
    by_cases hbadMap : map >= alloc.vec.Vec.len maps.maps
    · simp [hbadMap, StepResult]
    · rw [ite_eq_right hbadMap]
      have hi : map.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using not_le.mp hbadMap
      rw [alloc.vec.Vec.index_slice_index, eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps map hi), ok_bind]
      by_cases hlast : aggregate = alloc.vec.Vec.len (maps.maps.val[map.val]'hi).aggregates
      · rw [ite_eq_left hlast]
        cases frame with
        | false => simp [hlast, StepResult]
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (Usize.add_spec (x := map) (y := 1#usize) (by have := shape.maps_length; simp; omega))
          intro next hnext
          exact advance_spec program maps witness _ _ (.eventMapNext event map next aggregate hi (by simpa using hnext))
      · rw [ite_eq_right hlast]
        by_cases hbadAggregate : aggregate >= alloc.vec.Vec.len (maps.maps.val[map.val]'hi).aggregates
        · simp [hbadAggregate, StepResult]
        · rw [ite_eq_right hbadAggregate]
          have ha : aggregate.val < (maps.maps.val[map.val]'hi).aggregates.val.length := by
            simpa [alloc.vec.Vec.len] using not_le.mp hbadAggregate
          cases frame with
          | true =>
            simp only [↓reduceIte]
            simp only [Aeneas.Std.bind_assoc, ok_bind]
            apply WP.spec_bind (storage.event_frame event map aggregate)
            intro result hresult
            cases result with
            | None => simp [StepResult]
            | Some group => exact step_spec program maps witness _ _ group (.eventAggregateSide event map aggregate) hresult
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [Aeneas.Std.bind_assoc, ok_bind]
            apply WP.spec_bind (storage.event_aggregate event map aggregate)
            intro result hresult
            apply WP.spec_bind (Usize.add_spec (x := aggregate) (y := 1#usize) (by
              have := shape.aggregate_length _ (List.getElem_mem hi)
              simp; omega))
            intro next hnext
            cases result with
            | None => simp [StepResult]
            | Some group =>
              exact step_spec program maps witness _ _ group (.eventAggregateNext event map aggregate next
                (by simpa only [aggregate_count_at maps map.val hi] using ha) (by simpa using hnext)) hresult

theorem map_claim_step_spec (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (shape : SourceShape program maps witness)
    (storage : ConstructorStorage program maps witness) (cursor : policy_map_program.MapClaimCursor) :
    policy_map_program.map_claim_step program maps witness cursor ⦃ StepResult program maps witness cursor ⦄ := by
  cases cursor with
  | GlobalInitial => exact global_initial_step_spec program maps witness storage
  | InitialCell map cell => exact initial_cell_step_spec program maps witness shape storage map cell
  | InitialAggregate map aggregate default => exact initial_aggregate_step_spec program maps witness shape storage map aggregate default
  | GlobalEvent event => exact global_event_step_spec program maps witness storage event
  | EventCell event map access => exact event_cell_step_spec program maps witness shape storage event map access
  | EventAggregate event map aggregate frame => exact event_aggregate_step_spec program maps witness shape storage event map aggregate frame
  | Complete => simp [policy_map_program.map_claim_step, StepResult]

theorem original_cursor_storage (program : policy_invariant.InvariantProgram) (maps : policy_map_program.MapProgram)
    (witness : policy_map_program.MapInvariantWitness) (shape : SourceShape program maps witness)
    (storage : ConstructorStorage program maps witness)
    (hvalidity : policy_map_program.map_program_valid program maps witness ⦃ fun _ => True ⦄) :
    CursorStorage program maps witness (cursorRank program maps) := by
  refine ⟨hvalidity, ?_⟩
  intro cursor _
  apply spec_mono (map_claim_step_spec program maps witness shape storage cursor)
  intro result hresult
  cases result with
  | None => trivial
  | Some step =>
    exact ⟨progress_decreases program maps cursor step.next hresult.1, hresult.2⟩

end SemArb.Realization.PolicyMapCursor
