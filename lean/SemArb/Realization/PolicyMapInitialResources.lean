import SemArb.Realization.PolicyMapInitialAggregate
import SemArb.Realization.PolicyMapResources

/-! Storage closure for the initial native map claims. The budgets count the original
keys, expressions, premises and proof records; they impose no cap on economic state. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000

namespace SemArb.Realization.PolicyMapInitialResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyInvariantProgram
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyProgramResources SemArb.Realization.PolicyGrowthResources
open SemArb.Realization.PolicyMapInitial SemArb.Realization.PolicyMapInitialDefault
open SemArb.Realization.PolicyMapInitialClaims SemArb.Realization.PolicyMapInitialAggregate
open SemArb.Realization.PolicyMapClaims SemArb.Realization.PolicyMapCoordinates
open SemArb.Realization.PolicyMapSubstitution SemArb.Realization.PolicyMapUnequal
open SemArb.Realization.PolicyMapResources

theorem initial_target_rows_storage (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) (state : List Std.Usize) (predicates : List Expression)
    (targets : List policy_invariant.StateConstraint) (B C D : Nat)
    (rows : List.Forall₂ (InitialTargetRow state program schema selected) predicates targets)
    (source : ∀ predicate ∈ predicates,
      expressionCost (initialBindingCost 0 (initialKeyExpressions schema selected)
        (initialValueExpressions schema selected)) predicate ≤ D)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C) : ConstraintsStorage B C targets := by
  induction rows with
  | nil => simp [ConstraintsStorage]
  | @cons predicate target predicates targets row rows ih =>
    intro value member
    rcases List.mem_cons.mp member with same | member
    · subst value
      obtain ⟨_, expression, _, cost, form, remainder⟩ := row
      exact normalized_row_storage state expression target B C D form remainder
        (le_trans cost (source _ (by simp))) hcoefficient hremainder
    · exact ih (fun predicate member => source predicate (List.mem_cons_of_mem _ member)) value member

theorem initial_group_layout (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize) (group : policy_map.MapClaimGroup)
    (established : InitialGroupEstablished program schema predicates selected group) :
    group.state.val = templateCoordinates program schema := by
  simpa [mapLayout, lookupCoordinates, Std.Array.to_slice, Std.Array.empty,
    alloc.vec.Vec.deref, Slice.from_val, templateCoordinates] using established.state.coordinates.layout

theorem initial_premises_storage (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (selected : opt.Opt Std.Usize) (state : alloc.vec.Vec Std.Usize)
    (premises : alloc.vec.Vec policy_invariant.StateConstraint) (B C D : Nat)
    (origin : InitialPremiseOrigin program schema selected state premises)
    (hinitial : ConstraintsStorage B C program.initial.val)
    (hsource : ConstraintsStorage B C program.premises.val)
    (hstate : state.val.length < Usize.max)
    (hcount : initialPremiseCount program schema selected < Usize.max)
    (hdefault : ∀ cell ∈ schema.initial.val,
      keyComparisonCost 0 (schema.key.val.map amount.ScalarExpr.Input)
        (cell.key.val.map amount.ScalarExpr.Const) schema.key.val.length + 1 ≤ D)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C)
    (harithmetic : 2 * (B + 1) + 4 < Usize.max) : ConstraintsStorage B C premises.val := by
  obtain ⟨initial, original, initialRows, sourceRows, extra⟩ := origin
  have initialStorage := lifted_constraints_storage program.state.val.length state.val.length B C
    program.initial.val initial.val initialRows hinitial
  have sourceStorage := lifted_constraints_storage program.state.val.length state.val.length B C
    program.premises.val original.val sourceRows hsource
  have joined := constraints_storage_append B C initial.val original.val initialStorage sourceStorage
  cases selected with
  | Some value =>
    change premises.val = initial.val ++ original.val at extra
    rw [extra]
    exact joined
  | None =>
    obtain ⟨outside, support, rows, supportValue, appendRun⟩ := extra
    have costs := default_rows_cost schema 0 D schema.initial.val outside.val rows hdefault
    have hsupport : ConstraintsStorage B C support.val := by simpa only [supportValue] using joined
    have initialCount := initialRows.length_eq
    have sourceCount := sourceRows.length_eq
    have outsideCount := rows.length_eq
    have hcapacity : support.val.length + outside.val.length < Usize.max := by
      rw [supportValue, List.length_append, ← initialCount, ← sourceCount, ← outsideCount]
      exact hcount
    have checked := append_predicates_storage_spec state.deref support outside.deref B C
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hstate)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hcapacity) hsupport
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using default_rows_wf schema 0 _ _ rows)
      (by
        intro expression member
        simp only [alloc.vec.Vec.deref, Slice.from_val] at member
        exact le_trans (form_cap_from_syntax expression) (le_trans (costs expression member) hcoefficient))
      (by
        intro expression member
        simp only [alloc.vec.Vec.deref, Slice.from_val] at member
        exact le_trans (remainder_cost_from_syntax expression B)
          (le_trans (Nat.mul_le_mul_left (3 * (B + 1)) (costs expression member)) hremainder)) harithmetic
    rw [appendRun, spec_ok] at checked
    exact checked.2

theorem initial_group_resources (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize) (group : policy_map.MapClaimGroup)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (established : InitialGroupEstablished program schema predicates selected group)
    (hsource : ∀ predicate ∈ predicates.val,
      expressionCost (initialBindingCost 0 (initialKeyExpressions schema selected)
        (initialValueExpressions schema selected)) predicate ≤ D)
    (hdefault : ∀ cell ∈ schema.initial.val,
      keyComparisonCost 0 (schema.key.val.map amount.ScalarExpr.Input)
        (cell.key.val.map amount.ScalarExpr.Const) schema.key.val.length + 1 ≤ D)
    (hinitial : ConstraintsStorage B C program.initial.val) (hpremises : ConstraintsStorage B C program.premises.val)
    (hbounds : PolicyInterval.BoundsRepresentation program.bounds.deref B)
    (hproofs : ∀ proof ∈ proofs.val, ImplicationProofResources B proof)
    (budget : GroupBudget (templateCoordinates program schema).length predicates.val.length
      (initialPremiseCount program schema selected) program.bounds.val.length proofs.val.length B C proofs.val)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C) :
    GroupResources group.state.deref group.claims proofs B C := by
  have layout := initial_group_layout program schema predicates selected group established
  have hstate : group.state.val.length < Usize.max := by simpa only [layout] using budget.state_length
  have harithmetic : 2 * (B + 1) + 4 < Usize.max := by
    have := budget.coefficient_capacity
    have := budget.coefficient_bound
    omega
  have targetStorage := initial_target_rows_storage program schema selected group.state.val predicates.val
    group.claims.targets.val B C D established.target_rows hsource hcoefficient hremainder
  have premiseStorage := initial_premises_storage program schema selected group.state group.claims.premises
    B C D established.premise_origin hinitial hpremises hstate budget.premise_length hdefault hcoefficient hremainder harithmetic
  apply group_resources_of_budget group.state.deref group.claims proofs
    (templateCoordinates program schema).length predicates.val.length (initialPremiseCount program schema selected)
    program.bounds.val.length proofs.val.length B C budget targetStorage premiseStorage
    (by simpa only [established.bounds] using hbounds) hproofs
  · simp only [alloc.vec.Vec.deref, Slice.from_val, layout, le_refl]
  · exact le_of_eq established.target_count
  · exact le_of_eq established.premise_count
  · simp only [established.bounds, le_refl]
  · exact le_refl _

theorem map_initial_claims_resources_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (valid : InitialValid schema) (source : InitialSourceWF schema)
    (representation : InitialClaimSourceStorage program schema predicates selected D)
    (hinitial : ConstraintsStorage B C program.initial.val) (hpremises : ConstraintsStorage B C program.premises.val)
    (hbounds : PolicyInterval.BoundsRepresentation program.bounds.deref B)
    (hproofs : ∀ proof ∈ proofs.val, ImplicationProofResources B proof)
    (budget : GroupBudget (templateCoordinates program schema).length predicates.val.length
      (initialPremiseCount program schema selected) program.bounds.val.length proofs.val.length B C proofs.val)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C) :
    policy_map.map_initial_claims program schema predicates selected ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ := by
  apply spec_mono (map_initial_claims_spec program schema predicates selected D valid source representation)
  intro result established
  cases result with
  | None => trivial
  | Some group =>
    exact initial_group_resources program schema predicates selected group proofs B C D established
      representation.predicate_cost representation.default_cost hinitial hpremises hbounds hproofs budget hcoefficient hremainder

theorem initial_aggregate_group_resources (program : policy_invariant.InvariantProgram)
    (schema : policy_map.MapSchema) (witness : policy_invariant.InvariantWitness) (aggregate : policy_map.MapAggregate)
    (group : policy_map.MapClaimGroup) (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (established : InitialAggregateEstablished program schema witness aggregate group)
    (hcost : initialAggregateCost 0 schema aggregate.contribution schema.initial.val.length + 3 ≤ D)
    (hinitial : ConstraintsStorage B C program.initial.val) (hpremises : ConstraintsStorage B C program.premises.val)
    (hbounds : PolicyInterval.BoundsRepresentation program.bounds.deref B)
    (hproofs : ∀ proof ∈ proofs.val, ImplicationProofResources B proof)
    (budget : GroupBudget program.state.val.length 2 (program.initial.val.length + program.premises.val.length)
      program.bounds.val.length proofs.val.length B C proofs.val)
    (hcoefficient : D + 1 ≤ B) (hremainder : (B + 1) * (3 * D + 3) ≤ C) :
    GroupResources group.state.deref group.claims proofs B C := by
  obtain ⟨total, _meaning, totalCost, positive, negative, targets, forms⟩ := established.target_origin
  have targetStorage : ConstraintsStorage B C group.claims.targets.val := by
    rw [targets]
    apply equality_forms_storage program.state.val (.Add (.Input aggregate.coordinate) (.Neg total))
      positive negative B C D forms _ hcoefficient hremainder
    simp only [expressionCost]
    omega
  have premiseStorage : ConstraintsStorage B C group.claims.premises.val := by
    rw [established.premises]
    exact constraints_storage_append B C program.initial.val program.premises.val hinitial hpremises
  apply group_resources_of_budget group.state.deref group.claims proofs program.state.val.length 2
    (program.initial.val.length + program.premises.val.length) program.bounds.val.length proofs.val.length B C proofs.val
    budget targetStorage premiseStorage (by simpa only [established.bounds] using hbounds) hproofs
  · simp only [alloc.vec.Vec.deref, Slice.from_val, established.state, le_refl]
  · exact le_of_eq established.target_count
  · simp only [established.premises, List.length_append, le_refl]
  · simp only [established.bounds, le_refl]
  · exact le_refl _

theorem initial_aggregate_claims_resources_spec (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (witness : policy_invariant.InvariantWitness)
    (selected : Std.Usize) (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (valid : InitialValid declaration.schema) (source : InitialSourceWF declaration.schema)
    (hcontribution : ∀ aggregate ∈ declaration.aggregates.val, ScalarExprWF aggregate.contribution)
    (hcost : ∀ aggregate ∈ declaration.aggregates.val,
      initialAggregateCost 0 declaration.schema aggregate.contribution declaration.schema.initial.val.length + 3 ≤ D)
    (hfloor : QWF witness.positive_wealth_floor) (hdimension : program.dimension.val < Usize.max)
    (hlayout : (templateCoordinates program declaration.schema).length < Usize.max)
    (hcells : declaration.schema.initial.val.length < Usize.max)
    (hinvariants : witness.invariants.val.length + 1 < Usize.max)
    (hinitial : ConstraintsStorage B C program.initial.val) (hpremises : ConstraintsStorage B C program.premises.val)
    (hbounds : PolicyInterval.BoundsRepresentation program.bounds.deref B)
    (hproofs : ∀ proof ∈ proofs.val, ImplicationProofResources B proof)
    (budget : GroupBudget program.state.val.length 2 (program.initial.val.length + program.premises.val.length)
      program.bounds.val.length proofs.val.length B C proofs.val)
    (hcoefficient : D + 1 ≤ B) (hremainder : (B + 1) * (3 * D + 3) ≤ C) :
    policy_map_program.initial_aggregate_claims program declaration witness selected
      ⦃ result => match result with
        | .None => True
        | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ := by
  by_cases selectedInside : selected.val < declaration.aggregates.val.length
  · have member := List.getElem_mem selectedInside
    have harithmetic : 2 * (initialAggregateCost 0 declaration.schema
        (declaration.aggregates.val[selected.val]'selectedInside).contribution declaration.schema.initial.val.length + 5) + 4 < Usize.max := by
      have := hcost _ member
      have := budget.coefficient_capacity
      omega
    apply spec_mono (initial_aggregate_claims_spec program declaration witness selected selectedInside valid source
      (hcontribution _ member) hfloor hdimension hlayout hcells hinvariants budget.premise_length harithmetic)
    intro result established
    cases result with
    | None => trivial
    | Some group =>
      exact initial_aggregate_group_resources program declaration.schema witness
        (declaration.aggregates.val[selected.val]'selectedInside) group proofs B C D established (hcost _ member)
        hinitial hpremises hbounds hproofs budget hcoefficient hremainder
  · have outside : selected >= alloc.vec.Vec.len declaration.aggregates := by simpa [alloc.vec.Vec.len] using selectedInside
    simp [policy_map_program.initial_aggregate_claims, outside]

theorem default_value_claims_resources_spec (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (selected : Std.Usize)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (valid : InitialValid declaration.schema) (source : InitialSourceWF declaration.schema)
    (hcontribution : ∀ aggregate ∈ declaration.aggregates.val, ScalarExprWF aggregate.contribution)
    (hdimension : program.dimension.val < Usize.max)
    (hlayout : (templateCoordinates program declaration.schema).length < Usize.max)
    (hcost : ∀ aggregate ∈ declaration.aggregates.val,
      expressionCost (initialBindingCost 0 (initialKeyExpressions declaration.schema opt.Opt.None)
        (initialValueExpressions declaration.schema opt.Opt.None)) aggregate.contribution + 1 ≤ D)
    (hdefault : ∀ cell ∈ declaration.schema.initial.val,
      keyComparisonCost 0 (declaration.schema.key.val.map amount.ScalarExpr.Input)
        (cell.key.val.map amount.ScalarExpr.Const) declaration.schema.key.val.length + 1 ≤ D)
    (hinitial : ConstraintsStorage B C program.initial.val) (hpremises : ConstraintsStorage B C program.premises.val)
    (hbounds : PolicyInterval.BoundsRepresentation program.bounds.deref B)
    (hproofs : ∀ proof ∈ proofs.val, ImplicationProofResources B proof)
    (budget : GroupBudget (templateCoordinates program declaration.schema).length 2
      (initialPremiseCount program declaration.schema opt.Opt.None) program.bounds.val.length proofs.val.length B C proofs.val)
    (hcoefficient : D ≤ B) (hremainder : 3 * (B + 1) * D ≤ C) :
    policy_map_program.default_value_claims program declaration selected
      ⦃ result => match result with
        | .None => True
        | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ := by
  by_cases selectedInside : selected.val < declaration.aggregates.val.length
  · have member := List.getElem_mem selectedInside
    have harithmetic : 2 * (D + 1) + 4 < Usize.max := by
      have := budget.coefficient_capacity
      have := budget.coefficient_bound
      omega
    apply spec_mono (default_value_claims_spec program declaration selected selectedInside D valid source
      (hcontribution _ member) hdimension hlayout budget.premise_length (hcost _ member) hdefault harithmetic)
    intro result established
    cases result with
    | None => trivial
    | Some group =>
      obtain ⟨predicates, predicateValues, checked⟩ := established.derivation
      have sourceCost : ∀ predicate ∈ predicates.val,
          expressionCost (initialBindingCost 0 (initialKeyExpressions declaration.schema opt.Opt.None)
            (initialValueExpressions declaration.schema opt.Opt.None)) predicate ≤ D := by
        intro predicate member
        rw [predicateValues] at member
        rcases List.mem_cons.mp member with equal | member
        · subst predicate
          have := hcost _ (List.getElem_mem selectedInside)
          omega
        · have equal := List.mem_singleton.mp member
          subst predicate
          simpa only [expressionCost] using hcost _ (List.getElem_mem selectedInside)
      apply initial_group_resources program declaration.schema predicates opt.Opt.None group proofs B C D checked
        sourceCost hdefault hinitial hpremises hbounds hproofs _ hcoefficient hremainder
      simpa only [predicateValues, List.length_cons, List.length_nil] using budget
  · have outside : selected >= alloc.vec.Vec.len declaration.aggregates := by simpa [alloc.vec.Vec.len] using selectedInside
    simp [policy_map_program.default_value_claims, outside]

structure InitialCellBudget (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat) : Prop where
  initial_valid : InitialValid schema
  source : InitialSourceWF schema
  representation : InitialClaimSourceStorage program schema predicates selected D
  initial : ConstraintsStorage B C program.initial.val
  premises : ConstraintsStorage B C program.premises.val
  bounds : PolicyInterval.BoundsRepresentation program.bounds.deref B
  proof_representation : ∀ proof ∈ proofs.val, ImplicationProofResources B proof
  counts : GroupBudget (templateCoordinates program schema).length predicates.val.length
    (initialPremiseCount program schema selected) program.bounds.val.length proofs.val.length B C proofs.val
  coefficient : D ≤ B
  remainder : 3 * (B + 1) * D ≤ C

theorem initial_cell_budget_spec (program : policy_invariant.InvariantProgram) (schema : policy_map.MapSchema)
    (predicates : Slice Expression) (selected : opt.Opt Std.Usize)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (budget : InitialCellBudget program schema predicates selected proofs B C D) :
    policy_map.map_initial_claims program schema predicates selected ⦃ result => match result with
      | .None => True
      | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ :=
  map_initial_claims_resources_spec program schema predicates selected proofs B C D budget.initial_valid
    budget.source budget.representation budget.initial budget.premises budget.bounds budget.proof_representation budget.counts
    budget.coefficient budget.remainder

structure InitialAggregateBudget (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (witness : policy_invariant.InvariantWitness)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat) : Prop where
  initial_valid : InitialValid declaration.schema
  source : InitialSourceWF declaration.schema
  contribution : ∀ aggregate ∈ declaration.aggregates.val, ScalarExprWF aggregate.contribution
  contribution_cost : ∀ aggregate ∈ declaration.aggregates.val,
    initialAggregateCost 0 declaration.schema aggregate.contribution declaration.schema.initial.val.length + 3 ≤ D
  floor : QWF witness.positive_wealth_floor
  dimension : program.dimension.val < Usize.max
  layout : (templateCoordinates program declaration.schema).length < Usize.max
  cells : declaration.schema.initial.val.length < Usize.max
  invariants : witness.invariants.val.length + 1 < Usize.max
  initial : ConstraintsStorage B C program.initial.val
  premises : ConstraintsStorage B C program.premises.val
  bounds : PolicyInterval.BoundsRepresentation program.bounds.deref B
  proof_representation : ∀ proof ∈ proofs.val, ImplicationProofResources B proof
  counts : GroupBudget program.state.val.length 2 (program.initial.val.length + program.premises.val.length)
    program.bounds.val.length proofs.val.length B C proofs.val
  coefficient : D + 1 ≤ B
  remainder : (B + 1) * (3 * D + 3) ≤ C

theorem initial_aggregate_budget_spec (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (witness : policy_invariant.InvariantWitness)
    (selected : Std.Usize) (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (budget : InitialAggregateBudget program declaration witness proofs B C D) :
    policy_map_program.initial_aggregate_claims program declaration witness selected
      ⦃ result => match result with
        | .None => True
        | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ :=
  initial_aggregate_claims_resources_spec program declaration witness selected proofs B C D budget.initial_valid
    budget.source budget.contribution budget.contribution_cost budget.floor budget.dimension budget.layout budget.cells
    budget.invariants budget.initial budget.premises budget.bounds budget.proof_representation budget.counts budget.coefficient budget.remainder

structure DefaultValueBudget (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat) : Prop where
  initial_valid : InitialValid declaration.schema
  source : InitialSourceWF declaration.schema
  contribution : ∀ aggregate ∈ declaration.aggregates.val, ScalarExprWF aggregate.contribution
  dimension : program.dimension.val < Usize.max
  layout : (templateCoordinates program declaration.schema).length < Usize.max
  contribution_cost : ∀ aggregate ∈ declaration.aggregates.val,
    expressionCost (initialBindingCost 0 (initialKeyExpressions declaration.schema opt.Opt.None)
      (initialValueExpressions declaration.schema opt.Opt.None)) aggregate.contribution + 1 ≤ D
  default_cost : ∀ cell ∈ declaration.schema.initial.val,
    keyComparisonCost 0 (declaration.schema.key.val.map amount.ScalarExpr.Input)
      (cell.key.val.map amount.ScalarExpr.Const) declaration.schema.key.val.length + 1 ≤ D
  initial : ConstraintsStorage B C program.initial.val
  premises : ConstraintsStorage B C program.premises.val
  bounds : PolicyInterval.BoundsRepresentation program.bounds.deref B
  proof_representation : ∀ proof ∈ proofs.val, ImplicationProofResources B proof
  counts : GroupBudget (templateCoordinates program declaration.schema).length 2
    (initialPremiseCount program declaration.schema opt.Opt.None) program.bounds.val.length proofs.val.length B C proofs.val
  coefficient : D ≤ B
  remainder : 3 * (B + 1) * D ≤ C

theorem default_value_budget_spec (program : policy_invariant.InvariantProgram)
    (declaration : policy_map_program.MapDeclaration) (selected : Std.Usize)
    (proofs : Slice policy_invariant.ImplicationProof) (B C D : Nat)
    (budget : DefaultValueBudget program declaration proofs B C D) :
    policy_map_program.default_value_claims program declaration selected
      ⦃ result => match result with
        | .None => True
        | .Some group => GroupResources group.state.deref group.claims proofs B C ⦄ :=
  default_value_claims_resources_spec program declaration selected proofs B C D budget.initial_valid budget.source
    budget.contribution budget.dimension budget.layout budget.contribution_cost budget.default_cost budget.initial
    budget.premises budget.bounds budget.proof_representation budget.counts budget.coefficient budget.remainder

end SemArb.Realization.PolicyMapInitialResources
