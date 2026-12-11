import SemArb.Realization.PolicyMapAggregateBound
import SemArb.Realization.PolicyMapControlLayout

/-! Global claims may use aggregate coverage only in the original lookup
environment. Every appended row records its original map contribution and the
checked scalar lowering; its truth follows from the current owned native sum. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000

namespace SemArb.Realization.PolicyMapAggregateSupport

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyProgramResources
open SemArb.Realization.PolicyProgramVerification SemArb.Realization.PolicyState
open SemArb.Realization.PolicyStateCost SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSupport SemArb.Realization.PolicyMapGlobalResources
open SemArb.Realization.PolicyMapResources SemArb.Realization.PolicyMapControlLayout
open SemArb.Realization.PolicyMapAggregateBound SemArb.Realization.PolicyMapSemantics
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapAggregate
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapSuccessor
open SemArb.Realization.PolicySourceConstraints
open scoped BigOperators

def globalAggregatePremiseBound (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (L A : Nat) : Nat :=
  jointPremiseBound program maps witness.global source L + maps.maps.val.length * A

structure GlobalAggregateBudget (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (B C D L A E : Nat) : Prop where
  base : GlobalEventBudget program maps witness source native B C D L
  aggregate_count : ∀ declaration ∈ maps.maps.val, declaration.aggregates.val.length ≤ A
  aggregate_length : ∀ declaration ∈ maps.maps.val, declaration.aggregates.val.length < Usize.max
  aggregate_wf : ∀ declaration ∈ maps.maps.val, ∀ aggregate ∈ declaration.aggregates.val,
    ScalarExprWF aggregate.contribution
  layout_length : ∀ (index : Nat) (inside : index < maps.maps.val.length),
    (mapLayout program.state.val (maps.maps.val[index]'inside).schema (accessesAt native index).val).length < Usize.max
  aggregate_cost : ∀ (index : Nat) (inside : index < maps.maps.val.length),
    ∀ aggregate ∈ (maps.maps.val[index]'inside).aggregates.val,
      aggregateLookupCost 0 (accessesAt native index).val aggregate.contribution
        (accessesAt native index).val.length + 3 ≤ E
  coefficients : E ≤ B
  remainders : 3 * (B + 1) * E ≤ C
  group : GroupBudget program.state.val.length (globalTargetBound witness.global source)
    (globalAggregatePremiseBound program maps witness source L A) program.bounds.val.length
    witness.global.proofs.val.length B C witness.global.proofs.val

/-- Each declaration uses one shared native map and one current owned set for all
of its aggregates. The equalities concern that concrete map, not a proposed
inequality or an event guard. -/
def JointAggregateConditions (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (env : Std.Usize → ℚ) : Prop :=
  ∀ (index : Nat) (inside : index < maps.maps.val.length),
    ∃ (original : World.PolicyMap.State (List ℚ) Nat) (owned : Finset (List ℚ)),
      LookupCorrespondence original (accessesAt native index).val env ∧
      NativePredicates (maps.maps.val[index]'inside).schema (predicatesAt witness index).val
        (dimensionEnvironment program.dimension env) original ∧
      (∀ key ∈ owned, NativeKeyShape (maps.maps.val[index]'inside).schema key) ∧
      (∀ aggregate ∈ (maps.maps.val[index]'inside).aggregates.val,
        env aggregate.coordinate = ∑ key ∈ owned,
          cellContribution (maps.maps.val[index]'inside).schema aggregate.contribution
            (dimensionEnvironment program.dimension env) key (original key)) ∧
      (∀ aggregate ∈ (maps.maps.val[index]'inside).aggregates.val,
        ∀ key ∈ (Finset.range (accessesAt native index).val.length).image
          (nativeKeyAt (accessesAt native index).val env), key ∉ owned →
          cellContribution (maps.maps.val[index]'inside).schema aggregate.contribution
            (dimensionEnvironment program.dimension env) key (original key) = 0)

def AggregateRow (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (row : policy_invariant.StateConstraint) : Prop :=
  ∃ (index : Nat) (inside : index < maps.maps.val.length)
    (aggregate : policy_map.MapAggregate), aggregate ∈ (maps.maps.val[index]'inside).aggregates.val ∧
    ∃ expression : Expression,
      AggregateBoundResult program (maps.maps.val[index]'inside).schema (accessesAt native index)
        aggregate (predicatesAt witness index) 0 (.Some expression) ∧
      FormRep program.state.val (expressionValue expression) (formLimbCap expression) row

theorem aggregate_row_nonnegative (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (row : policy_invariant.StateConstraint)
    (origin : AggregateRow program maps witness native row) (env : Std.Usize → ℚ)
    (current : JointAggregateConditions program maps witness native env) :
    0 ≤ constraintValue program.state.val row env := by
  obtain ⟨index, inside, aggregate, member, expression, bound, representation⟩ := origin
  obtain ⟨original, owned, lookup, predicates, shapes, aggregates, defaults⟩ := current index inside
  rw [representation.2.2 env]
  exact aggregate_bound_native_nonnegative program _ _ aggregate _ 0 expression bound original owned env
    lookup predicates shapes (aggregates aggregate member) (defaults aggregate member)

structure AggregateAppended (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup)
    (B C count : Nat) : Prop where
  state : output.state = original.state
  bounds : output.claims.bounds = original.claims.bounds
  targets : output.claims.targets = original.claims.targets
  premise_count : output.claims.premises.val.length ≤ original.claims.premises.val.length + count
  storage : ConstraintsStorage B C output.claims.premises.val
  layout : ∃ suffix : List policy_invariant.StateConstraint,
    output.claims.premises.val = original.claims.premises.val ++ suffix ∧
    ∀ row ∈ suffix, AggregateRow program maps witness native row

theorem aggregate_appended_start (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original : policy_map.MapClaimGroup) (B C : Nat)
    (storage : ConstraintsStorage B C original.claims.premises.val) :
    AggregateAppended program maps witness native original original B C 0 := by
  exact ⟨rfl, rfl, rfl, by simp, storage, [], by simp, by simp⟩

theorem aggregate_appended_mono (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup)
    (B C before after : Nat) (origin : AggregateAppended program maps witness native original output B C before)
    (count : before ≤ after) : AggregateAppended program maps witness native original output B C after :=
  ⟨origin.state, origin.bounds, origin.targets,
    le_trans origin.premise_count (Nat.add_le_add_left count _), origin.storage, origin.layout⟩

theorem aggregate_appended_push (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original current : policy_map.MapClaimGroup)
    (B C count : Nat) (origin : AggregateAppended program maps witness native original current B C count)
    (row : policy_invariant.StateConstraint) (rowOrigin : AggregateRow program maps witness native row)
    (rowStorage : ConstraintStorage B C row) (next : alloc.vec.Vec policy_invariant.StateConstraint)
    (appended : next.val = current.claims.premises.val ++ [row]) :
    AggregateAppended program maps witness native original
      { current with claims := { current.claims with premises := next } } B C (count + 1) := by
  refine ⟨origin.state, origin.bounds, origin.targets, ?_, ?_, ?_⟩
  · simp only [appended, List.length_append, List.length_singleton]
    have := origin.premise_count
    omega
  · rw [appended]
    apply constraints_storage_append B C _ _ origin.storage
    intro value member
    simpa only [List.mem_singleton.mp member] using rowStorage
  · obtain ⟨suffix, layout, rows⟩ := origin.layout
    refine ⟨suffix ++ [row], ?_, ?_⟩
    · simp only [appended, layout, List.append_assoc]
    · intro value member
      rcases List.mem_append.mp member with previous | added
      · exact rows value previous
      · simpa only [List.mem_singleton.mp added] using rowOrigin

theorem aggregate_appended_premises (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (native : policy_map_program.MapEvent) (original output : policy_map.MapClaimGroup)
    (B C count : Nat) (origin : AggregateAppended program maps witness native original output B C count)
    (env : Std.Usize → ℚ) (current : JointAggregateConditions program maps witness native env)
    (premises : ConstraintsHold program.state.val original.claims.premises.val env) :
    ConstraintsHold program.state.val output.claims.premises.val env := by
  obtain ⟨suffix, layout, rows⟩ := origin.layout
  rw [layout, constraints_hold_append]
  exact ⟨premises, fun row member => aggregate_row_nonnegative program maps witness native row (rows row member) env current⟩

private theorem bind_pair_spec {A B C : Type} {command : Result (A × B)}
    {next : A → B → Result C} {before : A × B → Prop} {after : C → Prop}
    (hcommand : command ⦃ before ⦄) (hnext : ∀ a b, before (a, b) → next a b ⦃ after ⦄) :
    (do let (a, b) ← command; next a b) ⦃ after ⦄ :=
  WP.spec_bind hcommand (fun ⟨a, b⟩ hab => hnext a b hab)

theorem aggregate_declaration_loop_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (event : Std.Usize)
    (eventInside : event.val < maps.events.val.length) (map : Std.Usize)
    (mapInside : map.val < maps.maps.val.length) (B C D L A E : Nat)
    (budget : GlobalAggregateBudget program maps witness source (maps.events.val[event.val]'eventInside) B C D L A E)
    (original current : policy_map.MapClaimGroup) (originalState : original.state = program.state)
    (originalCount : original.claims.premises.val.length ≤ jointPremiseBound program maps witness.global source L)
    (prior : AggregateAppended program maps witness (maps.events.val[event.val]'eventInside)
      original current B C (map.val * A)) :
    policy_map_program.map_global_event_claims_with_aggregates_loop0_loop0 program maps.events witness event
      current map (maps.maps.val[map.val]'mapInside) 0#usize ⦃ result =>
        result.1 = witness ∧ AggregateAppended program maps witness (maps.events.val[event.val]'eventInside)
          original result.2 B C (map.val * A + (maps.maps.val[map.val]'mapInside).aggregates.val.length) ⦄ := by
  let native := maps.events.val[event.val]'eventInside
  let declaration := maps.maps.val[map.val]'mapInside
  have declarationMember : declaration ∈ maps.maps.val := List.getElem_mem mapInside
  have aggregateLength := budget.aggregate_length declaration declarationMember
  have aggregateCount := budget.aggregate_count declaration declarationMember
  have accessInside : map.val < native.accesses.val.length := by
    rw [budget.base.support.access_shape]
    exact mapInside
  have predicateInside : map.val < witness.predicates.val.length := by
    rw [budget.base.support.predicate_shape]
    exact mapInside
  have accessEqual : accessesAt native map.val = (native.accesses.val[map.val]'accessInside).deref := by
    simp only [accessesAt, List.getD_eq_getElem _ _ accessInside]
  have predicateEqual : predicatesAt witness map.val = (witness.predicates.val[map.val]'predicateInside).deref := by
    simp only [predicatesAt, List.getD_eq_getElem _ _ predicateInside]
  have lookup := budget.base.support.lookups map.val mapInside
  unfold policy_map_program.map_global_event_claims_with_aggregates_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : policy_map.MapClaimGroup × Std.Usize => declaration.aggregates.val.length - s.2.val)
    (inv := fun s : policy_map.MapClaimGroup × Std.Usize => s.2.val ≤ declaration.aggregates.val.length ∧
      AggregateAppended program maps witness native original s.1 B C (map.val * A + s.2.val))
  · rintro ⟨group, index⟩ ⟨through, origin⟩
    dsimp only at *
    unfold policy_map_program.map_global_event_claims_with_aggregates_loop0_loop0.body
    by_cases scan : index < declaration.aggregates.len
    · rw [ite_eq_left scan]
      have inside : index.val < declaration.aggregates.val.length := by simpa [alloc.vec.Vec.len] using scan
      have countCapacity : group.claims.premises.val.length < Usize.max := by
        have rowCount := origin.premise_count
        have totalCapacity := budget.group.premise_length
        have mapCount := Nat.mul_le_mul_right A (show map.val + 1 ≤ maps.maps.val.length by omega)
        simp only [Nat.add_mul, Nat.one_mul] at mapCount
        unfold globalAggregatePremiseBound at totalCapacity
        omega
      have stateEqual : group.state = program.state := origin.state.trans originalState
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.events event eventInside), ok_bind,
        alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec native.accesses map accessInside), ok_bind,
        alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec declaration.aggregates index inside), ok_bind,
        alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec witness.predicates map predicateInside), ok_bind]
      rw [← accessEqual, ← predicateEqual]
      apply WP.spec_bind (map_aggregate_bound_spec program declaration.schema (accessesAt native map.val)
        (declaration.aggregates.val[index.val]'inside) (predicatesAt witness map.val) 0
        (budget.aggregate_wf declaration declarationMember _ (List.getElem_mem inside))
        lookup.keys lookup.dimension lookup.access_length lookup.predicate_length (budget.layout_length map.val mapInside))
      intro bound boundMeaning
      have step : (match bound with
          | .None => ok group
          | .Some expression => do
            let row ← policy_state.state_form group.state.deref expression
            let premises ← alloc.vec.Vec.push group.claims.premises row
            ok { group with claims := { group.claims with premises := premises } }) ⦃ next =>
              AggregateAppended program maps witness native original next B C (map.val * A + (index.val + 1)) ⦄ := by
        cases bound with
        | None =>
          rw [spec_ok]
          exact aggregate_appended_mono program maps witness native original group B C _ _ origin (by omega)
        | Some expression =>
          have sourceCost : expressionCost 0 expression ≤ E :=
            le_trans boundMeaning.2.2.2.2.2 (by
              simpa only [Nat.add_zero] using budget.aggregate_cost map.val mapInside _ (List.getElem_mem inside))
          have formSize : formLimbCap expression ≤ B :=
            le_trans (form_cap_from_syntax expression) (le_trans sourceCost budget.coefficients)
          have formCapacity : 2 * (formLimbCap expression + 1) + 4 < Usize.max := by
            have := budget.group.coefficient_capacity
            have := budget.group.coefficient_bound
            omega
          apply WP.spec_bind (state_form_storage_spec group.state.deref expression B boundMeaning.2.2.2.2.1.1
            (by simpa only [alloc.vec.Vec.deref, Slice.from_val, stateEqual] using budget.base.original.state_length)
            formCapacity)
          intro row rowMeaning
          have originalForm : FormRep program.state.val (expressionValue expression) (formLimbCap expression) row := by
            simpa only [alloc.vec.Vec.deref, Slice.from_val, stateEqual] using rowMeaning.1
          have rowOrigin : AggregateRow program maps witness native row :=
            ⟨map.val, mapInside, declaration.aggregates.val[index.val]'inside, List.getElem_mem inside,
              expression, boundMeaning, originalForm⟩
          have rowStorage : ConstraintStorage B C row :=
            ⟨(formRep_mono program.state.val _ _ B row originalForm formSize).2.1,
              le_trans rowMeaning.2 (le_trans (remainder_cost_from_syntax expression B)
                (le_trans (Nat.mul_le_mul_left (3 * (B + 1)) sourceCost) budget.remainders))⟩
          apply WP.spec_bind (alloc.vec.Vec.push_spec group.claims.premises row countCapacity)
          intro next appended
          rw [spec_ok]
          simpa only [Nat.add_assoc] using
            aggregate_appended_push program maps witness native original group B C (map.val * A + index.val)
              origin row rowOrigin rowStorage next appended
      apply WP.spec_bind step
      intro next nextOrigin
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro advanced hadvanced
      have advancedValue : advanced.val = index.val + 1 := by simpa using hadvanced
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simpa only [advancedValue] using nextOrigin
    · rw [ite_eq_right scan, spec_ok]
      have finished : index.val = declaration.aggregates.val.length := by
        have : ¬index.val < declaration.aggregates.val.length := by simpa [alloc.vec.Vec.len] using scan
        omega
      exact ⟨rfl, by simpa only [finished] using origin⟩
  · exact ⟨by simp, by simpa using prior⟩

theorem aggregate_maps_loop_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (event : Std.Usize)
    (eventInside : event.val < maps.events.val.length) (B C D L A E : Nat)
    (budget : GlobalAggregateBudget program maps witness source (maps.events.val[event.val]'eventInside) B C D L A E)
    (original : policy_map.MapClaimGroup) (originalState : original.state = program.state)
    (originalCount : original.claims.premises.val.length ≤ jointPremiseBound program maps witness.global source L)
    (storage : ConstraintsStorage B C original.claims.premises.val) :
    policy_map_program.map_global_event_claims_with_aggregates_loop0 program maps witness event original 0#usize ⦃ output =>
      AggregateAppended program maps witness (maps.events.val[event.val]'eventInside)
        original output B C (maps.maps.val.length * A) ⦄ := by
  unfold policy_map_program.map_global_event_claims_with_aggregates_loop0
  apply loop.spec_decr_nat
    (measure := fun s : policy_map_program.MapInvariantWitness × policy_map.MapClaimGroup × Std.Usize =>
      maps.maps.val.length - s.2.2.val)
    (inv := fun s : policy_map_program.MapInvariantWitness × policy_map.MapClaimGroup × Std.Usize =>
      s.1 = witness ∧ s.2.2.val ≤ maps.maps.val.length ∧
      AggregateAppended program maps witness (maps.events.val[event.val]'eventInside)
        original s.2.1 B C (s.2.2.val * A))
  · rintro ⟨currentWitness, group, index⟩ ⟨rfl, through, origin⟩
    dsimp only at *
    unfold policy_map_program.map_global_event_claims_with_aggregates_loop0.body
    by_cases scan : index < maps.maps.len
    · rw [ite_eq_left scan]
      have inside : index.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using scan
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec maps.maps index inside), ok_bind]
      apply bind_pair_spec (aggregate_declaration_loop_spec program maps witness source event eventInside
        index inside B C D L A E budget original group originalState originalCount origin)
      intro nextWitness next nextOrigin
      obtain ⟨rfl, nextOrigin⟩ := nextOrigin
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize)
        (by have := budget.base.support.map_length; simp; omega))
      intro advanced hadvanced
      have advancedValue : advanced.val = index.val + 1 := by simpa using hadvanced
      rw [spec_ok]
      dsimp only
      refine ⟨⟨rfl, by omega, ?_⟩, by omega⟩
      apply aggregate_appended_mono program maps witness _ original next B C _ _ nextOrigin
      rw [advancedValue, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (budget.aggregate_count _ (List.getElem_mem inside)) _
    · rw [ite_eq_right scan, spec_ok]
      have finished : index.val = maps.maps.val.length := by
        have : ¬index.val < maps.maps.val.length := by simpa [alloc.vec.Vec.len] using scan
        omega
      simpa only [finished] using origin
  · refine ⟨rfl, by simp, ?_⟩
    simpa using
      aggregate_appended_start program maps witness (maps.events.val[event.val]'eventInside) original B C storage

theorem aggregate_group_resources (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (B C D L A E : Nat) (budget : GlobalAggregateBudget program maps witness source native B C D L A E)
    (original output : policy_map.MapClaimGroup) (originalState : original.state = program.state)
    (originalCount : original.claims.premises.val.length ≤ jointPremiseBound program maps witness.global source L)
    (resources : GroupResources original.state.deref original.claims witness.global.proofs.deref B C)
    (origin : AggregateAppended program maps witness native original output B C (maps.maps.val.length * A)) :
    GroupResources output.state.deref output.claims witness.global.proofs.deref B C := by
  have outputState : output.state = program.state := origin.state.trans originalState
  have outputCount : output.claims.premises.val.length ≤ globalAggregatePremiseBound program maps witness source L A :=
    le_trans origin.premise_count (Nat.add_le_add_right originalCount _)
  refine ⟨?_, ?_, ?_, ?_, ?_, resources.proof_resources, ?_, ?_, ?_, ?_,
    resources.proof_length, resources.coefficient_bound, resources.expression_bound, ?_, ?_, ?_⟩
  · simpa only [origin.targets] using resources.targets
  · exact fun row member => (origin.storage row member).1
  · simpa only [origin.targets] using resources.target_cost
  · exact fun row member => (origin.storage row member).2
  · simpa only [origin.bounds] using resources.bounds
  · simpa only [origin.state] using resources.state_length
  · simpa only [origin.targets] using resources.target_length
  · exact lt_of_le_of_lt outputCount budget.group.premise_length
  · simpa only [origin.bounds] using resources.bounds_length
  · have count := Nat.mul_le_mul_right (2 * B + 1) outputCount
    have capacity := budget.group.coefficient_capacity
    omega
  · apply lt_of_le_of_lt (normalization_storage_mono _ _
      (residual_cost_counts_mono output.state.val.length program.state.val.length
        output.claims.premises.val.length (globalAggregatePremiseBound program maps witness source L A)
        B C (by rw [outputState]) outputCount)) budget.group.expression_capacity
  · intro proof member
    exact implication_capacity_mono program.state.val.length
      (globalAggregatePremiseBound program maps witness source L A)
      output.state.val.length output.claims.premises.val.length B C C proof proof
      (budget.group.proof_capacity proof member) (by rw [outputState])
      (Nat.add_le_add_right outputCount _) (Nat.le_refl _)

def AggregateGlobalOrigin (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (B C A : Nat) (group : policy_map.MapClaimGroup) : Prop :=
  ∃ original : policy_map.MapClaimGroup,
    GlobalEventGroupEstablished program maps witness source native wf maintenance original ∧
    GlobalEventPremisesLayout program maps witness source native B original ∧
    AggregateAppended program maps witness native original group B C (maps.maps.val.length * A)

theorem map_global_event_with_aggregates_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (eventInside : event.val < program.events.val.length)
    (nativeInside : event.val < maps.events.val.length) (B C D L A E : Nat)
    (budget : GlobalAggregateBudget program maps witness (program.events.val[event.val]'eventInside)
      (maps.events.val[event.val]'nativeInside) B C D L A E) :
    policy_map_program.map_global_event_claims_with_aggregates program maps witness event ⦃ result => match result with
      | .None => True
      | .Some group =>
        (GroupResources group.state.deref group.claims witness.global.proofs.deref B C ∧
          group.claims.premises.val.length ≤ globalAggregatePremiseBound program maps witness
            (program.events.val[event.val]'eventInside) L A ∧
          group.state = program.state ∧ group.claims.bounds = program.bounds) ∧
        AggregateGlobalOrigin program maps witness (program.events.val[event.val]'eventInside)
          (maps.events.val[event.val]'nativeInside) budget.base.transition budget.base.maintenance B C A group ⦄ := by
  unfold policy_map_program.map_global_event_claims_with_aggregates
  apply WP.spec_bind (conjoin_spec _ _ _
    (map_global_event_resources_spec program maps witness event eventInside nativeInside B C D L budget.base)
    (conjoin_spec _ _ _
      (map_global_event_claims_spec program maps witness event eventInside nativeInside
        budget.base.transition budget.base.maintenance B C L D budget.base.original
        budget.base.support.map_length budget.base.support.access_shape budget.base.support.predicate_shape
        budget.base.support.lookups budget.base.support.lookup_count budget.base.support.group.premise_length)
      (map_global_event_layout_spec program maps witness event eventInside nativeInside B C D L budget.base)))
  intro base baseMeaning
  cases base with
  | None => simp
  | Some original =>
    have storage : ConstraintsStorage B C original.claims.premises.val := by
      intro row member
      exact ⟨baseMeaning.1.1.premises row member, baseMeaning.1.1.premise_cost row member⟩
    apply WP.spec_bind (aggregate_maps_loop_spec program maps witness _ event nativeInside B C D L A E budget
      original baseMeaning.1.2.2.1 baseMeaning.1.2.1 storage)
    intro output outputMeaning
    rw [spec_ok]
    refine ⟨⟨aggregate_group_resources program maps witness _ _ B C D L A E budget original output
      baseMeaning.1.2.2.1 baseMeaning.1.2.1 baseMeaning.1.1 outputMeaning, ?_, ?_, ?_⟩,
      original, baseMeaning.2.1, baseMeaning.2.2, outputMeaning⟩
    · exact le_trans outputMeaning.premise_count (Nat.add_le_add_right baseMeaning.1.2.1 _)
    · exact outputMeaning.state.trans baseMeaning.1.2.2.1
    · exact outputMeaning.bounds.trans baseMeaning.1.2.2.2

theorem map_global_event_with_aggregates_resources_spec (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (event : Std.Usize) (eventInside : event.val < program.events.val.length)
    (nativeInside : event.val < maps.events.val.length) (B C D L A E : Nat)
    (budget : GlobalAggregateBudget program maps witness (program.events.val[event.val]'eventInside)
      (maps.events.val[event.val]'nativeInside) B C D L A E) :
    policy_map_program.map_global_event_claims_with_aggregates program maps witness event ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims witness.global.proofs.deref B C ∧
          group.claims.premises.val.length ≤ globalAggregatePremiseBound program maps witness
            (program.events.val[event.val]'eventInside) L A ∧
          group.state = program.state ∧ group.claims.bounds = program.bounds ⦄ := by
  apply spec_mono (map_global_event_with_aggregates_spec program maps witness event eventInside nativeInside B C D L A E budget)
  intro result established
  cases result with
  | None => trivial
  | Some group => exact established.1

theorem aggregate_global_premises (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (B C A : Nat) (group : policy_map.MapClaimGroup)
    (origin : AggregateGlobalOrigin program maps witness source native wf maintenance B C A group)
    (env : Std.Usize → ℚ) (support : SourceSupport program witness.global source env)
    (lookup : JointLookupConditions program maps witness native env)
    (aggregates : JointAggregateConditions program maps witness native env) :
    ConstraintsHold program.state.val group.claims.premises.val env := by
  obtain ⟨original, originalMeaning, _, appended⟩ := origin
  exact aggregate_appended_premises program maps witness native original group B C _ appended env aggregates
    (originalMeaning.premises env support lookup)

theorem aggregate_global_event_established (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (B C A : Nat) (group : policy_map.MapClaimGroup)
    (origin : AggregateGlobalOrigin program maps witness source native wf maintenance B C A group)
    (checked : GroupThrough group.state.deref group.claims group.claims.targets.val.length)
    (env : Std.Usize → ℚ) (box : PolicyInterval.BoxContains program.bounds.deref env)
    (support : SourceSupport program witness.global source env)
    (lookup : JointLookupConditions program maps witness native env)
    (aggregates : JointAggregateConditions program maps witness native env) :
    ConstraintsHold program.state.val (invariantList program witness.global)
      (PolicyEventClaims.eventNext source wf env) ∧
    ∀ (index : Nat) (inside : index < source.cash.val.length),
      PolicyEventClaims.CashMaintained source wf (source.cash.val[index]'inside)
        (maintenance _ (List.getElem_mem inside)) env := by
  have premises := aggregate_global_premises program maps witness source native wf maintenance B C A group
    origin env support lookup aggregates
  obtain ⟨original, originalMeaning, _, appended⟩ := origin
  have stateEqual := appended.state.trans originalMeaning.state
  have boundsEqual := appended.bounds.trans originalMeaning.bounds
  have targets := map_group_holds group checked env (by simpa only [boundsEqual] using box)
    (by simpa only [stateEqual] using premises)
  apply originalMeaning.targets env
  · simpa only [stateEqual, appended.targets] using targets
  · exact support.2.1

theorem original_source_range (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (B : Nat) (group : policy_map.MapClaimGroup)
    (layout : GlobalEventPremisesLayout program maps witness source native B group) :
    sourceStart program witness.global + source.transition.constraints.val.length ≤ group.claims.premises.val.length := by
  obtain ⟨_, conditions, suffix, sourceForms, premises, _⟩ := layout
  rw [premises]
  have prefixLength := source_prefix_length program witness.global
  simp only [List.length_append] at prefixLength ⊢
  rw [sourceForms.1]
  omega

theorem aggregate_global_original_condition_value (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (B C A : Nat) (group : policy_map.MapClaimGroup)
    (origin : AggregateGlobalOrigin program maps witness source native wf maintenance B C A group)
    (index : Nat) (inside : index < source.transition.constraints.val.length) (env : Std.Usize → ℚ) :
    constraintValue program.state.val
        (formAt group.claims.premises.val (sourceStart program witness.global + index)) env =
      expressionValue (sourceAt source.transition.constraints.val index) env := by
  obtain ⟨original, _, layout, appended⟩ := origin
  obtain ⟨suffix, prefix, _⟩ := appended.layout
  have sourceRange := original_source_range program maps witness source native B original layout
  rw [prefix, formAt_append_left _ _ _ (by omega)]
  exact original_condition_value program maps witness source native B original layout index inside env

theorem aggregate_global_other_premise_nonnegative (program : policy_invariant.InvariantProgram)
    (maps : policy_map_program.MapProgram) (witness : policy_map_program.MapInvariantWitness)
    (source : policy_invariant.InvariantEvent) (native : policy_map_program.MapEvent)
    (wf : TransitionWF source.transition)
    (maintenance : ∀ cash ∈ source.cash.val, InputsWF cash.required.deref.val)
    (B C A : Nat) (group : policy_map.MapClaimGroup)
    (origin : AggregateGlobalOrigin program maps witness source native wf maintenance B C A group)
    (env : Std.Usize → ℚ)
    (base : ConstraintsHold program.state.val program.premises.val env)
    (invariant : ConstraintsHold program.state.val (invariantList program witness.global) env)
    (lookup : JointLookupConditions program maps witness native env)
    (aggregates : JointAggregateConditions program maps witness native env)
    (index : Nat) (inside : index < group.claims.premises.val.length)
    (outside : index < sourceStart program witness.global ∨
      sourceStart program witness.global + source.transition.constraints.val.length ≤ index) :
    0 ≤ constraintValue program.state.val (formAt group.claims.premises.val index) env := by
  obtain ⟨original, _, layout, appended⟩ := origin
  obtain ⟨suffix, prefix, rows⟩ := appended.layout
  by_cases earlier : index < original.claims.premises.val.length
  · rw [prefix, formAt_append_left _ _ _ earlier]
    exact other_premise_nonnegative program maps witness source native B original layout env base invariant
      lookup index earlier outside
  · have totalLength := congrArg List.length prefix
    simp only [List.length_append] at totalLength
    have offsetInside : index - original.claims.premises.val.length < suffix.length := by omega
    have offset : index = original.claims.premises.val.length + (index - original.claims.premises.val.length) := by omega
    rw [prefix, offset, formAt_append_right]
    apply aggregate_row_nonnegative program maps witness native _ (rows _ ?_) env aggregates
    unfold formAt
    rw [List.getD_eq_getElem _ _ offsetInside]
    exact List.getElem_mem offsetInside

end SemArb.Realization.PolicyMapAggregateSupport
