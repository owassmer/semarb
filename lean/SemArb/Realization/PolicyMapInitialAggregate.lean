import SemArb.Realization.PolicyMapInitialClaims
import SemArb.Realization.PolicyMapProgramClaims
import SemArb.Realization.PolicyMapAggregate

/-! The initial aggregate sums the original expression-valued source cells. A separate
universal default claim proves zero contribution outside their complete native key inventory;
it does not assume that an absent holding has zero value. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyMapInitialAggregate

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyExpression SemArb.Realization.PolicyEvent
open SemArb.Realization.PolicyProgram SemArb.Realization.PolicyState
open SemArb.Realization.PolicyMapCoordinates SemArb.Realization.PolicyMapSubstitution
open SemArb.Realization.PolicyMapSuccessor SemArb.Realization.PolicyMapClaims
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapInitialDefault
open SemArb.Realization.PolicyMapInitialClaims SemArb.Realization.PolicyMapProgramClaims
open SemArb.Realization.PolicyMapLookup SemArb.Realization.PolicyMapUnequal
open SemArb.Realization.PolicyMapAlias
open SemArb.Realization.PolicyMapEventClaims (form_limb_cap_le_cost)
open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable def initialContributionAt (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (contribution : Expression) (index : Nat) (env : Std.Usize → ℚ) : ℚ :=
  expressionValue contribution (boundInitialEnvironment dimension schema
    ((initialCellAt schema.initial.val index).key.val.map amount.ScalarExpr.Const)
    (initialCellAt schema.initial.val index).values.val env)

noncomputable def initialAggregateValue (dimension : Std.Usize) (schema : policy_map.MapSchema)
    (contribution : Expression) (count : Nat) (env : Std.Usize → ℚ) : ℚ :=
  ∑ index ∈ Finset.range count, initialContributionAt dimension schema contribution index env

def initialContributionCost (B : Nat) (schema : policy_map.MapSchema) (contribution : Expression)
    (index : Nat) : Nat :=
  expressionCost (initialBindingCost B
    ((initialCellAt schema.initial.val index).key.val.map amount.ScalarExpr.Const)
    (initialCellAt schema.initial.val index).values.val) contribution

def initialAggregateCost (B : Nat) (schema : policy_map.MapSchema) (contribution : Expression)
    (count : Nat) : Nat :=
  1 + ∑ index ∈ Finset.range count, (initialContributionCost B schema contribution index + 1)

structure InitialAggregateEstablished (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (witness : policy_invariant.InvariantWitness)
    (aggregate : policy_map.MapAggregate) (group : policy_map.MapClaimGroup) : Prop where
  state : group.state = program.state
  bounds : group.claims.bounds = program.bounds
  original : ∃ targets, ConstraintSetResult program witness (opt.Opt.Some targets)
  premises : group.claims.premises.val = program.initial.val ++ program.premises.val
  target_count : group.claims.targets.val.length = 2
  targets : ∀ env, ConstraintsHold group.state.val group.claims.targets.val env ↔
    env aggregate.coordinate = initialAggregateValue program.dimension schema aggregate.contribution schema.initial.val.length env
  target_origin : ∃ total,
    Represents total (initialAggregateValue program.dimension schema aggregate.contribution schema.initial.val.length) ∧
    expressionCost 0 total ≤ initialAggregateCost 0 schema aggregate.contribution schema.initial.val.length ∧
    ∃ positive negative, group.claims.targets.val = [positive, negative] ∧
      EqualityForms program.state.val (.Add (.Input aggregate.coordinate) (.Neg total)) 0 positive negative

theorem initial_aggregate_loop_spec (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (witness : policy_invariant.InvariantWitness)
    (aggregate : policy_map.MapAggregate) (zero : num.Q)
    (hzero : absQ zero = 0) (hzwf : QWF zero) (hzsize : qLimbs zero = 0)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (hcontribution : ScalarExprWF aggregate.contribution) (hfloor : QWF witness.positive_wealth_floor)
    (hdimension : program.dimension.val < Usize.max)
    (hlayout : (templateCoordinates program schema).length < Usize.max)
    (hcells : schema.initial.val.length < Usize.max)
    (hinvariants : witness.invariants.val.length + 1 < Usize.max)
    (hpremises : program.initial.val.length + program.premises.val.length < Usize.max)
    (hcapacity : 2 * (initialAggregateCost 0 schema aggregate.contribution schema.initial.val.length + 5) + 4 < Usize.max) :
    policy_map_program.initial_aggregate_claims_loop program schema witness aggregate (.Const zero) 0#usize
      ⦃ result => match result with
        | .None => True
        | .Some group => InitialAggregateEstablished program schema witness aggregate group ⦄ := by
  have hstate : program.state.val.length < Usize.max := by
    have h := hlayout
    simp only [templateCoordinates, List.length_append] at h
    omega
  unfold policy_map_program.initial_aggregate_claims_loop
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize => schema.initial.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ schema.initial.val.length ∧
      Represents s.1 (initialAggregateValue program.dimension schema aggregate.contribution s.2.val) ∧
      expressionCost 0 s.1 ≤ initialAggregateCost 0 schema aggregate.contribution s.2.val)
  · rintro ⟨total, index⟩ ⟨hile, htotal, hcost⟩
    dsimp only at *
    unfold policy_map_program.initial_aggregate_claims_loop.body
    by_cases hlt : index < alloc.vec.Vec.len schema.initial
    · rw [ite_eq_left hlt]
      have hi : index.val < schema.initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (map_initial_predicate_spec program schema (.Some index) aggregate.contribution 0
        valid source hcontribution hdimension hlayout)
      intro result hresult
      cases result with
      | None => simp
      | Some contribution =>
        simp only [add_expression_eq, ok_bind]
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
        intro next hn
        have hv : next.val = index.val + 1 := by simpa using hn
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · apply represents_congr _ _ _ (represents_add _ _ _ _ htotal hresult.2.2.1)
          intro env
          simp only [hv, initialAggregateValue, Finset.sum_range_succ, initialContributionAt,
            initialEnvironment, initialKeyExpressions, initialValueExpressions]
        · have hc := hresult.2.2.2
          rw [hv]
          simp only [expressionCost, initialAggregateCost, Finset.sum_range_succ,
            initialContributionCost, initialKeyExpressions, initialValueExpressions] at *
          omega
    · rw [ite_eq_right hlt]
      have hend : index.val = schema.initial.val.length := by
        have : ¬index.val < schema.initial.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      apply WP.spec_bind (initial_claims_spec program witness hfloor hstate hinvariants hpremises)
      intro original horiginal
      cases original with
      | None => simp
      | Some original =>
        simp only [global_group_eq, ok_bind, subtract_expression_eq]
        have difference : Represents (.Add (.Input aggregate.coordinate) (.Neg total))
            (fun env => env aggregate.coordinate - initialAggregateValue program.dimension schema
              aggregate.contribution schema.initial.val.length env) := by
          apply represents_subtract _ _ _ _ (input_represents aggregate.coordinate)
          simpa only [hend] using htotal
        apply WP.spec_bind (equality_targets_spec ⟨program.state, original⟩
          (.Add (.Input aggregate.coordinate) (.Neg total)) 0 difference.1 hstate (by
            have hlimb := form_limb_cap_le_cost (.Add (.Input aggregate.coordinate) (.Neg total)) 0
            simp only [expressionCost, hend] at hcost hlimb
            omega))
        intro group hgroup
        rw [spec_ok]
        refine ⟨hgroup.state, hgroup.bounds.trans horiginal.2.2,
          ⟨original.targets, horiginal.1⟩, ?_, equality_targets_count _ _ _ _ hgroup, ?_, ?_⟩
        · simpa only [hgroup.premises] using horiginal.2.1
        · intro env
          rw [equality_targets_hold_iff _ _ _ _ hgroup env, represents_value _ _ difference env]
          exact sub_eq_zero
        · refine ⟨total, ?_, ?_, ?_⟩
          · simpa only [hend] using htotal
          · simpa only [hend] using hcost
          · exact hgroup.forms
  · refine ⟨by simp, ?_, ?_⟩
    · apply represents_congr _ _ _ (FeeExpression.represents_constant zero hzwf)
      intro env
      simp [initialAggregateValue, hzero]
    · simp [expressionCost, initialAggregateCost, hzsize]

theorem initial_aggregate_claims_spec (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (witness : policy_invariant.InvariantWitness)
    (selected : Std.Usize) (hselected : selected.val < declaration.aggregates.val.length)
    (valid : InitialValid declaration.schema) (source : InitialSourceWF declaration.schema)
    (hcontribution : ScalarExprWF (declaration.aggregates.val[selected.val]'hselected).contribution)
    (hfloor : QWF witness.positive_wealth_floor) (hdimension : program.dimension.val < Usize.max)
    (hlayout : (templateCoordinates program declaration.schema).length < Usize.max)
    (hcells : declaration.schema.initial.val.length < Usize.max)
    (hinvariants : witness.invariants.val.length + 1 < Usize.max)
    (hpremises : program.initial.val.length + program.premises.val.length < Usize.max)
    (hcapacity : 2 * (initialAggregateCost 0 declaration.schema
      (declaration.aggregates.val[selected.val]'hselected).contribution declaration.schema.initial.val.length + 5) + 4 < Usize.max) :
    policy_map_program.initial_aggregate_claims program declaration witness selected
      ⦃ result => match result with
        | .None => True
        | .Some group => InitialAggregateEstablished program declaration.schema witness
            (declaration.aggregates.val[selected.val]'hselected) group ⦄ := by
  unfold policy_map_program.initial_aggregate_claims
  have hgood : ¬selected >= alloc.vec.Vec.len declaration.aggregates := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hselected
  rw [ite_eq_right hgood]
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec declaration.aggregates selected hselected), ok_bind]
  apply WP.spec_bind q_zero_spec
  rintro zero ⟨hzero, hzwf, hzsize⟩
  simp only [constant_expression_eq, ok_bind]
  exact initial_aggregate_loop_spec program declaration.schema witness _ zero hzero hzwf hzsize
    valid source hcontribution hfloor hdimension hlayout hcells hinvariants hpremises hcapacity

theorem opposite_predicates_hold_iff (expression : Expression) (hwf : ScalarExprWF expression)
    (env : Std.Usize → ℚ) : ExpressionsHold [expression, .Neg expression] env ↔
      expressionValue expression env = 0 := by
  rw [expressions_hold_cons, expressions_hold_cons, negation_value expression hwf env]
  simp only [ExpressionsHold, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨positive, negative⟩
    linarith
  · intro zero
    simp [zero]

structure DefaultValueEstablished (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (contribution : Expression) (group : policy_map.MapClaimGroup) : Prop where
  state : ClaimStateEstablished program schema (Std.Array.empty policy_map.MapAccess).to_slice group.state
  bounds : group.claims.bounds = program.bounds
  target_count : group.claims.targets.val.length = 2
  premise_count : group.claims.premises.val.length = initialPremiseCount program schema opt.Opt.None
  premises : ∀ env, ConstraintsHold group.state.val group.claims.premises.val env ↔
    InitialSupport program env ∧ templateKey schema env ∉ initialKeys schema
  targets : ∀ env, ConstraintsHold group.state.val group.claims.targets.val env ↔
    expressionValue contribution (initialEnvironment program.dimension schema opt.Opt.None env) = 0
  derivation : ∃ predicates : Slice Expression,
    predicates.val = [contribution, .Neg contribution] ∧
    InitialGroupEstablished program schema predicates opt.Opt.None group

theorem default_value_claims_spec (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (selected : Std.Usize)
    (hselected : selected.val < declaration.aggregates.val.length) (D : Nat)
    (valid : InitialValid declaration.schema) (source : InitialSourceWF declaration.schema)
    (hcontribution : ScalarExprWF (declaration.aggregates.val[selected.val]'hselected).contribution)
    (hdimension : program.dimension.val < Usize.max)
    (hlayout : (templateCoordinates program declaration.schema).length < Usize.max)
    (hpremises : program.initial.val.length + program.premises.val.length + declaration.schema.initial.val.length < Usize.max)
    (hcost : expressionCost (initialBindingCost 0 (initialKeyExpressions declaration.schema opt.Opt.None)
      (initialValueExpressions declaration.schema opt.Opt.None))
      (declaration.aggregates.val[selected.val]'hselected).contribution + 1 ≤ D)
    (hdefault : ∀ cell ∈ declaration.schema.initial.val,
      keyComparisonCost 0 (declaration.schema.key.val.map amount.ScalarExpr.Input)
        (cell.key.val.map amount.ScalarExpr.Const) declaration.schema.key.val.length + 1 ≤ D)
    (hcapacity : 2 * (D + 1) + 4 < Usize.max) :
    policy_map_program.default_value_claims program declaration selected ⦃ result => match result with
      | .None => True
      | .Some group => DefaultValueEstablished program declaration.schema
          (declaration.aggregates.val[selected.val]'hselected).contribution group ⦄ := by
  unfold policy_map_program.default_value_claims
  have hgood : ¬selected >= alloc.vec.Vec.len declaration.aggregates := by
    simpa [alloc.vec.Vec.len] using not_le.mpr hselected
  rw [ite_eq_right hgood]
  simp only [alloc.vec.Vec.index_slice_index]
  rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec declaration.aggregates selected hselected), ok_bind]
  simp only [expression_clone_eq, ok_bind]
  apply WP.spec_bind (append_expression_spec (alloc.vec.Vec.new Expression)
    (declaration.aggregates.val[selected.val]'hselected).contribution (by change 0 < Usize.max; omega))
  intro first hfirst
  apply WP.spec_bind (append_expression_spec first
    (.Neg (declaration.aggregates.val[selected.val]'hselected).contribution) (by
      simpa [hfirst] using (show 1 < Usize.max by omega)))
  intro predicates hpredicates
  have hp : predicates.val = [(declaration.aggregates.val[selected.val]'hselected).contribution,
      .Neg (declaration.aggregates.val[selected.val]'hselected).contribution] := by
    simpa [hfirst] using hpredicates
  have storage : InitialClaimSourceStorage program declaration.schema (alloc.vec.Vec.deref predicates) opt.Opt.None D := by
    refine ⟨hdimension, hlayout, ?_, hpremises, ?_, ?_, hdefault, hcapacity⟩
    · simp only [alloc.vec.Vec.deref, Slice.from_val, hp, List.length_cons, List.length_nil]
      omega
    · intro expression member
      simp only [alloc.vec.Vec.deref, Slice.from_val, hp, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact hcontribution
    · intro expression member
      simp only [alloc.vec.Vec.deref, Slice.from_val, hp, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · omega
      · simpa only [expressionCost] using hcost
  apply spec_mono (map_initial_claims_spec program declaration.schema (alloc.vec.Vec.deref predicates) opt.Opt.None
    D valid source storage)
  intro result hresult
  cases result with
  | None => trivial
  | Some group =>
    refine ⟨hresult.state, hresult.bounds, ?_, hresult.premise_count, hresult.premises, ?_, ?_⟩
    · simpa only [alloc.vec.Vec.deref, Slice.from_val, hp, List.length_cons, List.length_nil] using hresult.target_count
    · intro env
      rw [hresult.targets env]
      simpa only [alloc.vec.Vec.deref, Slice.from_val, hp] using opposite_predicates_hold_iff
        (declaration.aggregates.val[selected.val]'hselected).contribution hcontribution
        (initialEnvironment program.dimension declaration.schema opt.Opt.None env)
    · exact ⟨alloc.vec.Vec.deref predicates, by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hp, hresult⟩

end SemArb.Realization.PolicyMapInitialAggregate
