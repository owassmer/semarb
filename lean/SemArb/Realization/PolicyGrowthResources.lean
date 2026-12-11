import SemArb.Realization.PolicyLogBound
import SemArb.Realization.PolicyGrowth

/-! Growth certificate capacities follow the original source and witness syntax. Input
storage and syntax size are counted separately, so an unbounded financial state does not
require either an invented wealth ceiling or a circular expression-size hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyGrowthResources

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost
open SemArb.Realization.PolicyResidual SemArb.Realization.PolicySourceBellman
open SemArb.Realization.PolicyResidualImplication SemArb.Realization.PolicyLogBound
open SemArb.Realization.PolicyLogComparison
open SemArb.Realization.PolicyLogRatio
open SemArb.Realization.PolicyInvariantProgram SemArb.Realization.PolicyProgram
open SemArb.Realization.PolicyProgramResources SemArb.Realization.PolicyGrowth

theorem form_cap_by_cost (expression : Expression) (B : Nat) :
    formLimbCap expression ≤ expressionCost B expression := by
  induction expression with
  | Mul a b iha ihb =>
    cases a <;> cases b <;> simp only [formLimbCap, expressionCost] at * <;> omega
  | _ => simp only [formLimbCap, expressionCost] at *; omega

theorem remainder_cost_by_cost (expression : Expression) (B : Nat) :
    remainderCost B expression ≤ 3 * expressionCost B expression := by
  induction expression with
  | Mul a b iha ihb =>
    cases a <;> cases b <;> simp only [remainderCost, expressionCost] at * <;> omega
  | _ => simp only [remainderCost, expressionCost] at *; omega

/-- The zero-input-limb metric counts the original syntax. The actual input representation
is charged afterward; this is a machine-storage estimate, not a coordinate-value bound. -/
theorem expression_cost_from_syntax (expression : Expression) (B : Nat) :
    expressionCost B expression ≤ (B + 1) * expressionCost 0 expression := by
  induction expression <;> simp only [expressionCost] at * <;> nlinarith

theorem form_cap_from_syntax (expression : Expression) :
    formLimbCap expression ≤ expressionCost 0 expression := form_cap_by_cost expression 0

theorem remainder_cost_from_syntax (expression : Expression) (B : Nat) :
    remainderCost B expression ≤ 3 * (B + 1) * expressionCost 0 expression := by
  have h := remainder_cost_by_cost expression B
  have hc := expression_cost_from_syntax expression B
  nlinarith

theorem interval_capacity_from_syntax (expression : Expression) (B : Nat) :
    PolicyInterval.intervalLimbCap B expression ≤
      2 * (B + 1) * expressionCost 0 expression + 10 := by
  have h := (expression_storage_bound B expression).2
  have hc := expression_cost_from_syntax expression B
  nlinarith

theorem log_storage_mono (A B n : Nat) (h : A ≤ B) :
    Logarithm.logStorage A n ≤ Logarithm.logStorage B n := by
  unfold Logarithm.logStorage
  apply Nat.mul_le_mul_left
  omega

theorem endpoint_storage_mono (A B : Nat) (terms : Std.U64) (h : A ≤ B) :
    endpointStorage A terms ≤ endpointStorage B terms := by
  have := log_storage_mono A B terms.val h
  unfold endpointStorage
  omega

theorem weighted_capacity_mono (n m C : Nat) (h : n ≤ m) :
    weightedCap n C ≤ weightedCap m C := by
  unfold weightedCap
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (C + 1) h) C

theorem residual_capacity_mono (n m C : Nat) (h : n ≤ m) :
    residualCap n C ≤ residualCap m C := by
  have hw := weighted_capacity_mono n m C h
  unfold residualCap
  exact Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_right hw 1)) C

structure ResidualSyntax (target : policy_residual.PolicyResidual) (S D M : Nat) : Prop where
  scalar_wf : ScalarExprWF target.scalar
  scalar_cost : expressionCost 0 target.scalar ≤ S
  logarithms : LogTermsResources target.logarithms.val 0 D
  logarithm_length : target.logarithms.val.length ≤ M

def argumentCapacity (B D : Nat) : Nat := 2 * (B + 1) * D + 10

structure DirectBudget (stateCount premiseCount : Nat) (terms : Std.U64)
    (S D M B C L : Nat) : Prop where
  scalar_form : S ≤ B
  scalar_remainder : 3 * (B + 1) * S ≤ C
  coefficient_size : D ≤ L
  argument_capacity : argumentCapacity B D < Usize.max
  logarithm_capacity : 1024 * Logarithm.logStorage (argumentCapacity B D) terms.val + 4096 < Usize.max
  endpoint_capacity : endpointStorage (argumentCapacity B D) terms ≤ L
  count_capacity : M < Usize.max
  scalar_capacity : PolicyNormalization.normalizationStorage
    (residualCost stateCount premiseCount B C) ≤ L
  arithmetic : 2 * (residualCap M L + weightedCap M L + L + 1) + 4 < Usize.max

def logFormStep (terms : Std.U64) (D M N : Nat) : Nat := M * (N + 1) + slopeStorage N terms + D + 4

def logRemainderStep (terms : Std.U64) (D M B N : Nat) : Nat :=
  3 * (B + 1) * D + 2 * (M * (N + 1)) + endpointStorage N terms + 2 * slopeStorage N terms + 10

structure LogBudget (witnesses : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (S D M B C N : Nat) : Prop where
  witnesses_wf : ∀ witness ∈ witnesses.val,
    WitnessRepresentation N witness ∧ WitnessProofResources B witness
  witness_length : witnesses.val.length < Usize.max
  count_capacity : M < Usize.max
  coefficient_size : D ≤ N
  floor_form : D + 2 ≤ B
  floor_remainder : 3 * (B + 1) * D + N + 5 ≤ C
  lower_form : S + M * logFormStep terms D M N ≤ B
  lower_remainder : 3 * (B + 1) * S + M * logRemainderStep terms D M B N ≤ C
  coefficient_arithmetic : 2 * (M * (N + 1) + N + 1) + 4 < Usize.max
  logarithm_arithmetic : 1024 * Logarithm.logStorage N terms.val + 4096 < Usize.max
  contribution_arithmetic : 2 * (M * (N + 1) + slopeStorage N terms) + 4 < Usize.max

structure ComparisonBudget (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (witnesses : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (S D M B C L N : Nat) : Prop where
  comparison_witnesses : ∀ witness ∈ comparisons.val, ComparisonRepresentation N witness ∧
    ImplicationProofResources B witness.floor_proof ∧ ImplicationProofResources B witness.comparison_proof
  log_witnesses : ∀ witness ∈ witnesses.val,
    WitnessRepresentation L witness ∧ WitnessProofResources B witness
  comparison_length : comparisons.val.length < Usize.max
  witness_length : witnesses.val.length < Usize.max
  count_capacity : M < Usize.max
  coefficient_size : D ≤ N
  reduced_coefficients : (M + comparisons.val.length) * (N + 1) ≤ L
  number_capacity : N ≤ L
  floor_form : D + 2 ≤ B
  floor_remainder : 3 * (B + 1) * D + L + 5 ≤ C
  comparison_form : 2 * D + N + 2 ≤ B
  comparison_remainder : 2 * (3 * (B + 1) * D) + N + 6 ≤ C
  lower_form : S + comparisons.val.length + M * (M * (L + 1) + slopeStorage L terms + D + 4) ≤ B
  lower_remainder : 3 * (B + 1) * S + comparisons.val.length * comparisonScalarStep N terms +
    M * (3 * (B + 1) * D + 2 * (M * (L + 1)) + endpointStorage L terms + 2 * slopeStorage L terms + 10) ≤ C
  reduction_arithmetic : 2 * (L + N + 1) + 4 < Usize.max
  ratio_logarithm : 1024 * Logarithm.logStorage N terms.val + 4096 < Usize.max
  ratio_contribution : 2 * (N + endpointStorage N terms) + 4 < Usize.max
  lower_coefficients : 2 * (M * (L + 1) + L + 1) + 4 < Usize.max
  lower_logarithm : 1024 * Logarithm.logStorage L terms.val + 4096 < Usize.max
  lower_contribution : 2 * (M * (L + 1) + slopeStorage L terms) + 4 < Usize.max

structure RatioBudget (ratios : Slice policy_log_bound.LogRatioWitness)
    (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (S D M B C L N K : Nat) : Prop where
  coefficient_size : D ≤ N
  ratio_witnesses : ∀ witness ∈ ratios.val, RatioWitnessResources witness B N D
  total_length : M + ratios.val.length < Usize.max
  floor_form : D + 2 ≤ B
  floor_remainder : 3 * (B + 1) * D + N + 5 ≤ C
  product_form : 3 * D + 6 ≤ B
  product_remainder : 3 * (B + 1) * (3 * D + 6) ≤ C
  coefficient_arithmetic : 2 * ((M + ratios.val.length) * (N + 1) + N + 1) + 4 < Usize.max
  normalized_size : (M + ratios.val.length) * (N + 1) + N ≤ K
  followup : RatioFollowupBudget comparisons logarithms terms S (3 * (B + 1) * S)
    (M + ratios.val.length) B C L K D (3 * (B + 1) * D)

def CertificateSourceBudget (stateCount premiseCount : Nat)
    (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (S D M B C L N : Nat) : Prop :=
  match witness with
  | .Implication proof =>
      DirectBudget stateCount premiseCount terms S D M B C L ∧ ImplicationProofResources B proof
  | .LogBounds logarithms proof =>
      LogBudget (alloc.vec.Vec.deref logarithms) terms S D M B C N ∧ ImplicationProofResources B proof
  | .LogComparisons comparisons logarithms proof =>
      ComparisonBudget (alloc.vec.Vec.deref comparisons) (alloc.vec.Vec.deref logarithms)
        terms S D M B C L N ∧ ImplicationProofResources B proof
  | .LogRatios ratios comparisons logarithms proof =>
      ∃ K, RatioBudget (alloc.vec.Vec.deref ratios) (alloc.vec.Vec.deref comparisons)
        (alloc.vec.Vec.deref logarithms) terms S D M B C L N K ∧ ImplicationProofResources B proof

def CertificateBudget (stateCount premiseCount : Nat)
    (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (S D M B C L N : Nat) : Prop :=
  CertificateSourceBudget stateCount premiseCount witness terms S D M B C L N ∧
  CertificateCapacity stateCount premiseCount B C witness

/-- A direct enclosure receives its argument and scalar capacities from original source.
The bound is independent of the number or magnitude of financial states in the support. -/
theorem direct_resources_from_syntax (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (terms : Std.U64) (S D M B C L : Nat) (source : ResidualSyntax target S D M)
    (budget : DirectBudget state.val.length premises.val.length terms S D M B C L) :
    ResidualResources state target premises terms B C L := by
  refine ⟨source.scalar_wf, ?_, ?_, ?_, ?_, ?_, ?_, budget.scalar_capacity, ?_⟩
  · exact le_trans (form_cap_from_syntax target.scalar) (le_trans source.scalar_cost budget.scalar_form)
  · have h := remainder_cost_from_syntax target.scalar B
    have hc := Nat.mul_le_mul_left (3 * (B + 1)) source.scalar_cost
    exact le_trans h (le_trans hc budget.scalar_remainder)
  · intro term hterm
    exact (source.logarithms term hterm).1.2
  · intro term hterm
    have ht := source.logarithms term hterm
    exact ⟨ht.1.1, le_trans ht.2.1 budget.coefficient_size⟩
  · intro term hterm
    have ht := source.logarithms term hterm
    have hi : PolicyInterval.intervalLimbCap B term.argument ≤ argumentCapacity B D := by
      have h := interval_capacity_from_syntax term.argument B
      have hc := Nat.mul_le_mul_left (2 * (B + 1)) ht.2.2
      unfold argumentCapacity
      omega
    refine ⟨lt_of_le_of_lt hi budget.argument_capacity, ?_, ?_⟩
    · have hlog := log_storage_mono _ _ terms.val hi
      have hcap := budget.logarithm_capacity
      omega
    · exact le_trans (endpoint_storage_mono _ _ terms hi) budget.endpoint_capacity
  · exact lt_of_le_of_lt source.logarithm_length budget.count_capacity
  · have hw := weighted_capacity_mono _ M L source.logarithm_length
    have hr := residual_capacity_mono _ M L source.logarithm_length
    have hcap := budget.arithmetic
    omega

/-- The complete log-certificate environment is derived before executing the lower-bound
constructor. Its capacities use only source AST sizes, witness numbers and original lists. -/
theorem log_resources_from_syntax (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (witnesses : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (S D M B C N : Nat) (source : ResidualSyntax target S D M)
    (support : SupportResources state premises bounds B C)
    (budget : LogBudget witnesses terms S D M B C N) :
    LogSourceResources state target premises bounds witnesses terms B C N D (3 * (B + 1) * D) := by
  have hcoefficient : coefficientStorage target N ≤ M * (N + 1) :=
    Nat.mul_le_mul_right (N + 1) source.logarithm_length
  have hform : formLimbCap target.scalar ≤ S :=
    le_trans (form_cap_from_syntax target.scalar) source.scalar_cost
  have hremainder : remainderCost B target.scalar ≤ 3 * (B + 1) * S :=
    le_trans (remainder_cost_from_syntax target.scalar B)
      (Nat.mul_le_mul_left (3 * (B + 1)) source.scalar_cost)
  refine ⟨support, source.scalar_wf, ?_, ?_, ?_, ?_, budget.witnesses_wf,
    lt_of_le_of_lt source.logarithm_length budget.count_capacity, budget.witness_length,
    budget.floor_form, budget.floor_remainder, ?_, ?_, ?_, budget.logarithm_arithmetic, ?_⟩
  · intro term hterm
    exact (source.logarithms term hterm).1.2
  · intro term hterm
    have ht := source.logarithms term hterm
    exact ⟨ht.1.1, le_trans ht.2.1 budget.coefficient_size⟩
  · intro term hterm
    exact le_trans (form_cap_from_syntax term.argument) (source.logarithms term hterm).2.2
  · intro term hterm
    exact le_trans (remainder_cost_from_syntax term.argument B)
      (Nat.mul_le_mul_left (3 * (B + 1)) (source.logarithms term hterm).2.2)
  · have hstep : formStepStorage target terms N D ≤ logFormStep terms D M N := by
      unfold formStepStorage logFormStep
      omega
    exact le_trans (Nat.add_le_add hform (Nat.mul_le_mul source.logarithm_length hstep)) budget.lower_form
  · have hstep : remainderStepStorage target terms N (3 * (B + 1) * D) ≤
        logRemainderStep terms D M B N := by
      unfold remainderStepStorage logRemainderStep
      omega
    exact le_trans (Nat.add_le_add hremainder (Nat.mul_le_mul source.logarithm_length hstep))
      budget.lower_remainder
  · have := budget.coefficient_arithmetic
    omega
  · have := budget.contribution_arithmetic
    omega

theorem comparison_resources_from_syntax (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (comparisons : Slice policy_log_bound.LogComparisonWitness)
    (logarithms : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (S D M B C L N : Nat) (source : ResidualSyntax target S D M)
    (support : SupportResources state premises bounds B C)
    (budget : ComparisonBudget comparisons logarithms terms S D M B C L N) :
    ComparisonSourceResources state target premises bounds comparisons logarithms terms
      B C L N D (3 * (B + 1) * D) := by
  have hlen := source.logarithm_length
  have hcount : target.logarithms.val.length * (L + 1) ≤ M * (L + 1) :=
    Nat.mul_le_mul_right (L + 1) hlen
  have hformStep : target.logarithms.val.length * (L + 1) + slopeStorage L terms + D + 4 ≤
      M * (L + 1) + slopeStorage L terms + D + 4 := by omega
  have hformTotal := Nat.mul_le_mul hlen hformStep
  have hremStep : 3 * (B + 1) * D + 2 * (target.logarithms.val.length * (L + 1)) +
      endpointStorage L terms + 2 * slopeStorage L terms + 10 ≤
      3 * (B + 1) * D + 2 * (M * (L + 1)) + endpointStorage L terms + 2 * slopeStorage L terms + 10 := by omega
  have hremTotal := Nat.mul_le_mul hlen hremStep
  have hscalarForm := le_trans (form_cap_from_syntax target.scalar) source.scalar_cost
  have hscalarRem : remainderCost B target.scalar ≤ 3 * (B + 1) * S :=
    le_trans (remainder_cost_from_syntax target.scalar B)
      (Nat.mul_le_mul_left (3 * (B + 1)) source.scalar_cost)
  refine ⟨support, source.scalar_wf, ?_, ?_, ?_, ?_,
    budget.comparison_witnesses, budget.log_witnesses,
    lt_of_le_of_lt hlen budget.count_capacity, budget.comparison_length, budget.witness_length,
    ?_, budget.number_capacity, budget.floor_form, budget.floor_remainder,
    budget.comparison_form, budget.comparison_remainder, ?_, ?_,
    budget.reduction_arithmetic, budget.ratio_logarithm, budget.ratio_contribution,
    ?_, budget.lower_logarithm, ?_⟩
  · intro term hterm
    exact (source.logarithms term hterm).1.2
  · intro term hterm
    have ht := source.logarithms term hterm
    exact ⟨ht.1.1, le_trans ht.2.1 budget.coefficient_size⟩
  · intro term hterm
    exact le_trans (form_cap_from_syntax term.argument) (source.logarithms term hterm).2.2
  · intro term hterm
    exact le_trans (remainder_cost_from_syntax term.argument B)
      (Nat.mul_le_mul_left (3 * (B + 1)) (source.logarithms term hterm).2.2)
  · unfold comparisonCoefficientCap
    have hcountN := Nat.mul_le_mul_right (N + 1) hlen
    have hbudget := budget.reduced_coefficients
    rw [Nat.add_mul] at hbudget
    omega
  · have := budget.lower_form
    omega
  · have := budget.lower_remainder
    omega
  · have := budget.lower_coefficients
    omega
  · have := budget.lower_contribution
    omega

theorem certificate_resources_from_syntax (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (witness : policy_log_bound.ResidualCertificate) (terms : Std.U64)
    (S D M B C L N : Nat) (source : ResidualSyntax target S D M)
    (support : SupportResources state premises bounds B C)
    (budget : CertificateBudget state.val.length premises.val.length witness terms S D M B C L N) :
    CertificateResources state target premises bounds witness terms B C L N D (3 * (B + 1) * D) := by
  obtain ⟨budget, capacity⟩ := budget
  refine ⟨?_, capacity⟩
  cases witness with
  | Implication proof =>
    exact ⟨support, direct_resources_from_syntax state target premises terms S D M B C L
      source budget.1, budget.2⟩
  | LogBounds logarithms proof =>
    exact ⟨log_resources_from_syntax state target premises bounds (alloc.vec.Vec.deref logarithms)
      terms S D M B C N source support budget.1, budget.2⟩
  | LogComparisons comparisons logarithms proof =>
    exact ⟨comparison_resources_from_syntax state target premises bounds
      (alloc.vec.Vec.deref comparisons) (alloc.vec.Vec.deref logarithms) terms S D M B C L N
      source support budget.1, budget.2⟩
  | LogRatios ratios comparisons logarithms proof =>
    obtain ⟨K, budget, hproof⟩ := budget
    have hcount : target.logarithms.val.length + (alloc.vec.Vec.deref ratios).val.length ≤
        M + (alloc.vec.Vec.deref ratios).val.length := by have := source.logarithm_length; omega
    have hcoefficient := Nat.mul_le_mul_right (N + 1) hcount
    simp only [Nat.add_mul] at hcoefficient
    have normalization : RatioSourceResources state target premises bounds (alloc.vec.Vec.deref ratios)
        B C N D := by
      refine ⟨support, source.scalar_wf, ?_, ?_, ?_, budget.ratio_witnesses,
        lt_of_le_of_lt hcount budget.total_length, budget.floor_form, budget.floor_remainder,
        budget.product_form, budget.product_remainder, ?_⟩
      · intro term hterm
        exact (source.logarithms term hterm).1.2
      · intro term hterm
        exact (source.logarithms term hterm).2.2
      · intro term hterm
        have h := source.logarithms term hterm
        exact ⟨h.1.1, le_trans h.2.1 budget.coefficient_size⟩
      · have harithmetic := budget.coefficient_arithmetic
        simp only [Nat.add_mul] at harithmetic
        unfold comparisonCoefficientCap
        omega
    refine ⟨normalization, hproof, S, 3 * (B + 1) * S,
      M + (alloc.vec.Vec.deref ratios).val.length, K, ?_, ?_, hcount, ?_, budget.followup⟩
    · exact le_trans (form_cap_from_syntax target.scalar) source.scalar_cost
    · exact le_trans (remainder_cost_from_syntax target.scalar B)
        (Nat.mul_le_mul_left (3 * (B + 1)) source.scalar_cost)
    · have hsize := budget.normalized_size
      simp only [Nat.add_mul] at hsize
      unfold normalizedCoefficientCap comparisonCoefficientCap
      omega

theorem group_support (state : Slice Std.Usize) (group : policy_invariant.InvariantClaimGroup)
    (proofs : Slice policy_invariant.ImplicationProof) (B C : Nat)
    (resources : GroupResources state group proofs B C) :
    SupportResources state (alloc.vec.Vec.deref group.premises) (alloc.vec.Vec.deref group.bounds) B C := by
  refine ⟨?_, ?_, resources.bounds, resources.state_length,
    ?_, ?_, resources.coefficient_bound, resources.expression_bound, ?_, ?_⟩
  · simpa [alloc.vec.Vec.deref] using resources.premises
  · simpa [alloc.vec.Vec.deref] using resources.premise_cost
  · simpa [alloc.vec.Vec.deref] using resources.premise_length
  · simpa [alloc.vec.Vec.deref] using resources.bounds_length
  · simpa [alloc.vec.Vec.deref] using resources.coefficient_capacity
  · simpa [alloc.vec.Vec.deref] using resources.expression_capacity

def continuingPremiseCount (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) : Nat :=
  program.premises.val.length + invariant.invariants.val.length + 1

structure ContinuingSourceStorage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (B C : Nat) : Prop extends
    SourceStorage program invariant (alloc.vec.Vec.deref invariant.proofs) B C where
  initial_length : program.initial.val.length < Usize.max
  premise_length : continuingPremiseCount program invariant < Usize.max
  coefficient_capacity :
    2 * (B + continuingPremiseCount program invariant * (2 * B + 1) + 2 * B) + 4 < Usize.max
  expression_capacity : PolicyNormalization.normalizationStorage
    (residualCost program.state.val.length (continuingPremiseCount program invariant) B C) < Usize.max

theorem state_premises_support_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (B C : Nat)
    (resources : ContinuingSourceStorage program invariant B C) :
    policy_growth.state_premises program invariant ⦃ result => match result with
      | .None => True
      | .Some premises =>
          SupportResources (alloc.vec.Vec.deref program.state) (alloc.vec.Vec.deref premises)
            (alloc.vec.Vec.deref program.bounds) B C ∧
          premises.val.length = continuingPremiseCount program invariant ⦄ := by
  refine spec_mono (state_premises_spec program invariant resources.floor_wf resources.state_length
    resources.invariant_length resources.initial_length resources.premise_length) ?_
  intro result hresult
  cases result with
  | None => trivial
  | Some premises =>
    change premises.val = program.premises.val ++ invariantList program invariant at hresult
    have hstored : ConstraintsStorage B C premises.val := by
      rw [hresult]
      exact constraints_storage_append B C _ _ resources.premises
        (source_invariants_storage program invariant (alloc.vec.Vec.deref invariant.proofs)
          B C resources.toSourceStorage)
    have hlength : premises.val.length = continuingPremiseCount program invariant := by
      simp [hresult, continuingPremiseCount, invariantList, Nat.add_assoc]
    refine ⟨?_, hlength⟩
    refine ⟨?_, ?_, resources.bounds, ?_, ?_, ?_,
      resources.coefficient_bound, resources.expression_bound, ?_, ?_⟩
    · intro premise hmem
      exact (hstored premise (by simpa [alloc.vec.Vec.deref] using hmem)).1
    · intro premise hmem
      exact (hstored premise (by simpa [alloc.vec.Vec.deref] using hmem)).2
    · simpa [alloc.vec.Vec.deref] using resources.state_length
    · simpa [alloc.vec.Vec.deref, hlength] using resources.premise_length
    · simpa [alloc.vec.Vec.deref] using resources.bounds_length
    · simpa [alloc.vec.Vec.deref, hlength] using resources.coefficient_capacity
    · simpa [alloc.vec.Vec.deref, hlength] using resources.expression_capacity

def biasSourceCost (bias : policy_residual.PolicyResidual) (bound : num.Q) : Nat :=
  expressionCost 0 bias.scalar + qLimbs bound + 3

structure OriginalBiasStorage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) (B C D L N : Nat) : Prop where
  initial : InitialSourceStorage program invariant (alloc.vec.Vec.deref invariant.proofs) B C
  continuing : ContinuingSourceStorage program invariant B C
  scalar_wf : ScalarExprWF parameters.bias.scalar
  logarithms : LogTermsResources parameters.bias.logarithms.val 0 D
  initial_lower_wf : QWF witness.initial_lower
  continuing_upper_wf : QWF witness.continuing_upper
  log_length : parameters.bias.logarithms.val.length < Usize.max
  comparison_capacity : 2 * (qLimbs witness.initial_lower + qLimbs witness.continuing_upper) + 4 < Usize.max
  initial_budget : CertificateBudget program.state.val.length
    (program.initial.val.length + program.premises.val.length)
    witness.initial_lower_proof parameters.log_terms
    (biasSourceCost parameters.bias witness.initial_lower) D parameters.bias.logarithms.val.length B C L N
  continuing_budget : CertificateBudget program.state.val.length
    (continuingPremiseCount program invariant) witness.continuing_upper_proof parameters.log_terms
    (biasSourceCost parameters.bias witness.continuing_upper) D parameters.bias.logarithms.val.length B C L N

theorem original_bias_wf (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) (B C D L N : Nat)
    (source : OriginalBiasStorage program invariant parameters witness B C D L N) :
    ResidualWF parameters.bias :=
  ⟨source.scalar_wf, fun term hmem => (source.logarithms term hmem).1⟩

theorem original_bias_source_resources (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) (B C D L N : Nat)
    (source : OriginalBiasStorage program invariant parameters witness B C D L N) :
    BiasSourceResources program invariant parameters witness :=
  ⟨source.initial.floor_wf, original_bias_wf program invariant parameters witness B C D L N source,
    source.initial_lower_wf, source.continuing_upper_wf, source.initial.state_length,
    source.initial.invariant_length, source.initial.premise_length,
    source.continuing.premise_length, source.log_length, source.comparison_capacity⟩

theorem bias_residual_syntax_spec (bias : policy_residual.PolicyResidual) (bound : num.Q)
    (lower : Bool) (D : Nat) (hb : ResidualWF bias) (hq : QWF bound)
    (hlogs : LogTermsResources bias.logarithms.val 0 D)
    (hlen : bias.logarithms.val.length < Usize.max) :
    policy_growth.bias_bound_residual bias bound lower ⦃ residual =>
      ResidualSyntax residual (biasSourceCost bias bound) D bias.logarithms.val.length ⦄ := by
  refine spec_mono (bias_bound_residual_spec bias bound lower hb hq hlen) ?_
  intro residual hresidual
  exact ⟨hresidual.2.2.1, hresidual.2.2.2.1 0,
    hresidual.2.1 0 D hlogs, le_of_eq hresidual.1⟩

theorem original_bias_construction_storage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) (B C D L N : Nat)
    (source : OriginalBiasStorage program invariant parameters witness B C D L N) :
    BiasConstructionStorage program invariant parameters witness := by
  have hbw := original_bias_wf program invariant parameters witness B C D L N source
  refine ⟨?_, ?_⟩
  · intro group residual hgroup hresidual
    have hg := initial_claims_resources_spec program invariant
      (alloc.vec.Vec.deref invariant.proofs) B C source.initial
    rw [hgroup, spec_ok] at hg
    have hgs := initial_claims_spec program invariant source.initial.floor_wf source.initial.state_length
      source.initial.invariant_length source.initial.premise_length
    rw [hgroup, spec_ok] at hgs
    have hcount : group.premises.val.length = program.initial.val.length + program.premises.val.length := by
      simp [hgs.2.1]
    have hs := bias_residual_syntax_spec parameters.bias witness.initial_lower true D hbw
      source.initial_lower_wf source.logarithms source.log_length
    rw [hresidual, spec_ok] at hs
    have hb : CertificateBudget (alloc.vec.Vec.deref program.state).val.length
        (alloc.vec.Vec.deref group.premises).val.length witness.initial_lower_proof parameters.log_terms
        (biasSourceCost parameters.bias witness.initial_lower) D parameters.bias.logarithms.val.length B C L N := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val, hcount] using source.initial_budget
    refine ⟨B, C, L, N, D, 3 * (B + 1) * D, ?_⟩
    exact certificate_resources_from_syntax (alloc.vec.Vec.deref program.state) residual
      (alloc.vec.Vec.deref group.premises) (alloc.vec.Vec.deref group.bounds)
      witness.initial_lower_proof parameters.log_terms (biasSourceCost parameters.bias witness.initial_lower)
      D parameters.bias.logarithms.val.length B C L N hs
      (group_support (alloc.vec.Vec.deref program.state) group (alloc.vec.Vec.deref invariant.proofs) B C hg) hb
  · intro premises residual hpremises hresidual
    have hp := state_premises_support_spec program invariant B C source.continuing
    rw [hpremises, spec_ok] at hp
    have hs := bias_residual_syntax_spec parameters.bias witness.continuing_upper false D hbw
      source.continuing_upper_wf source.logarithms source.log_length
    rw [hresidual, spec_ok] at hs
    have hb : CertificateBudget (alloc.vec.Vec.deref program.state).val.length
        (alloc.vec.Vec.deref premises).val.length witness.continuing_upper_proof parameters.log_terms
        (biasSourceCost parameters.bias witness.continuing_upper) D parameters.bias.logarithms.val.length B C L N := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val, hp.2] using source.continuing_budget
    exact ⟨B, C, L, N, D, 3 * (B + 1) * D,
      certificate_resources_from_syntax (alloc.vec.Vec.deref program.state) residual
        (alloc.vec.Vec.deref premises) (alloc.vec.Vec.deref program.bounds)
        witness.continuing_upper_proof parameters.log_terms (biasSourceCost parameters.bias witness.continuing_upper)
        D parameters.bias.logarithms.val.length B C L N hs hp.1 hb⟩

def eventScalarCost (event : policy_invariant.InvariantEvent) (parameters : policy_growth.BellmanParameters)
    (moments : policy_growth.ConditionalMoments) (witness : policy_growth.EventBellmanWitness) (K : Nat) : Nat :=
  scalarSourceCost parameters.bias parameters.rate event.transition.elapsed
    (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers) 0 K

structure OriginalEventStorage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (moments : policy_growth.ConditionalMoments)
    (parameters : policy_growth.BellmanParameters) (witness : policy_growth.EventBellmanWitness)
    (B C K D L N : Nat) : Prop where
  claims : EventSourceStorage program invariant (program.events.val[index.val]'hi)
    (alloc.vec.Vec.deref invariant.proofs) B C
  maintenance_wf : ∀ cash ∈ (program.events.val[index.val]'hi).cash.val,
    InputsWF (alloc.vec.Vec.deref cash.required).val
  bellman : BellmanResources program parameters.bias parameters.rate
    (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers) 0 K D
  elapsed_form : expressionCost 0 (program.events.val[index.val]'hi).transition.elapsed ≤ B
  elapsed_remainder :
    3 * (B + 1) * expressionCost 0 (program.events.val[index.val]'hi).transition.elapsed ≤ C
  elapsed_proof : ImplicationProofResources B witness.elapsed_nonnegative
  elapsed_capacity : ImplicationCapacity program.state.val.length
    (eventPremiseCount program invariant (program.events.val[index.val]'hi)) B C witness.elapsed_nonnegative
  residual_budget : CertificateBudget program.state.val.length
    (eventPremiseCount program invariant (program.events.val[index.val]'hi)) witness.residual parameters.log_terms
    (eventScalarCost (program.events.val[index.val]'hi) parameters moments witness K)
    D (2 + 2 * parameters.bias.logarithms.val.length) B C L N

theorem original_event_construction_storage (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (direction : policy_bellman.BellmanDirection)
    (moments : policy_growth.ConditionalMoments) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.EventBellmanWitness) (B C K D L N : Nat)
    (source : OriginalEventStorage program invariant index hi moments parameters witness B C K D L N) :
    EventConstructionStorage program invariant index direction moments parameters witness := by
  let event := program.events.val[index.val]'hi
  have hmember : event ∈ program.events.val := List.getElem_mem hi
  have hclaims := event_claims_storage_and_count_spec program invariant index hi event rfl
    (source.bellman.events_wf event hmember) source.maintenance_wf
    (alloc.vec.Vec.deref invariant.proofs) B C source.claims
  refine ⟨?_, ?_⟩
  · intro group residual hgroup hresidual
    have hg := hclaims
    rw [hgroup, spec_ok] at hg
    have hr := build_bellman_residual_spec program index parameters.bias parameters.rate direction
      (alloc.vec.Vec.deref moments.features) (alloc.vec.Vec.deref witness.moment_multipliers)
      0 K D source.bellman
    rw [hresidual, spec_ok] at hr
    obtain ⟨_, _, _, _, _, _, _, _, hwf, hcost, hlength, hlogs, _⟩ := hr
    have hs : ResidualSyntax residual (eventScalarCost event parameters moments witness K)
        D (2 + 2 * parameters.bias.logarithms.val.length) :=
      ⟨hwf.1, hcost, hlogs, le_of_eq hlength⟩
    have hb : CertificateBudget (alloc.vec.Vec.deref program.state).val.length
        (alloc.vec.Vec.deref group.premises).val.length witness.residual parameters.log_terms
        (eventScalarCost event parameters moments witness K)
        D (2 + 2 * parameters.bias.logarithms.val.length) B C L N := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val, hg.2] using source.residual_budget
    exact ⟨B, C, L, N, D, 3 * (B + 1) * D,
      certificate_resources_from_syntax (alloc.vec.Vec.deref program.state) residual
        (alloc.vec.Vec.deref group.premises) (alloc.vec.Vec.deref group.bounds)
        witness.residual parameters.log_terms (eventScalarCost event parameters moments witness K)
        D (2 + 2 * parameters.bias.logarithms.val.length) B C L N hs
        (group_support (alloc.vec.Vec.deref program.state) group (alloc.vec.Vec.deref invariant.proofs) B C hg.1) hb⟩
  · intro hi' group claim hgroup hclaim
    have hg := hclaims
    rw [hgroup, spec_ok] at hg
    have hform : formLimbCap event.transition.elapsed ≤ B :=
      le_trans (form_cap_from_syntax event.transition.elapsed) source.elapsed_form
    have hr := state_form_storage_spec (alloc.vec.Vec.deref program.state) event.transition.elapsed B
      (source.bellman.elapsed_wf event hmember)
      (by simpa [alloc.vec.Vec.deref] using source.claims.state_length)
      (by
        have := source.claims.coefficient_capacity
        have := source.claims.coefficient_bound
        omega)
    rw [hclaim, spec_ok] at hr
    have hc := formRep_mono (alloc.vec.Vec.deref program.state).val (expressionValue event.transition.elapsed)
      (formLimbCap event.transition.elapsed) B claim hr.1 hform
    exact ⟨B, C, group_support (alloc.vec.Vec.deref program.state) group
      (alloc.vec.Vec.deref invariant.proofs) B C hg.1, hc.2.1,
      le_trans hr.2 (le_trans (remainder_cost_from_syntax event.transition.elapsed B) source.elapsed_remainder),
      source.elapsed_proof, by simpa only [alloc.vec.Vec.deref, Slice.from_val, hg.2] using source.elapsed_capacity⟩

/-- The actual boundary checker needs only the original source and witness representation
premises. Its initial lower and continuing upper conclusions are earned by execution. -/
theorem check_bias_bounds_source_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.BiasBoundsWitness) (B C D L N : Nat)
    (source : OriginalBiasStorage program invariant parameters witness B C D L N) :
    policy_growth.check_bias_bounds program invariant parameters witness
      ⦃ BiasCheckResult program invariant parameters witness ⦄ :=
  check_bias_bounds_spec program invariant parameters witness
    (original_bias_source_resources program invariant parameters witness B C D L N source)
    (original_bias_construction_storage program invariant parameters witness B C D L N source)

/-- Both the original event support and residual capacities follow source syntax. No
generated inequality or successful verdict is an input premise of this refinement. -/
theorem check_bellman_event_source_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (index : Std.Usize)
    (hi : index.val < program.events.val.length) (direction : policy_bellman.BellmanDirection)
    (moments : policy_growth.ConditionalMoments) (parameters : policy_growth.BellmanParameters)
    (witness : policy_growth.EventBellmanWitness) (B C K D L N : Nat)
    (source : OriginalEventStorage program invariant index hi moments parameters witness B C K D L N) :
    policy_growth.check_bellman_event program invariant index direction moments parameters witness
      ⦃ result => match result with
        | .Established _ => BellmanEventEstablished program invariant index hi
            (source.bellman.events_wf _ (List.getElem_mem hi)) direction moments parameters witness
        | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  apply check_bellman_event_spec program invariant index hi direction moments parameters witness
    0 K D B source.bellman
    (event_source_resources program invariant (program.events.val[index.val]'hi)
      (alloc.vec.Vec.deref invariant.proofs) B C source.claims) source.maintenance_wf
  · have hform := form_cap_from_syntax (program.events.val[index.val]'hi).transition.elapsed
    have hcost := source.elapsed_form
    have hcap := source.claims.coefficient_capacity
    have hB := source.claims.coefficient_bound
    omega
  · exact original_event_construction_storage program invariant index hi direction moments parameters
      witness B C K D L N source

/-- The complete growth entry consumes one source program, all original events, and the
actual boundary and Bellman certificates. The source-only representation assumptions
concern machine storage; all financial inequalities are conclusions of the checker. -/
theorem check_policy_growth_source_spec (program : policy_invariant.InvariantProgram)
    (invariant : policy_invariant.InvariantWitness) (moments : Slice policy_growth.ConditionalMoments)
    (witness : policy_growth.PolicyGrowthWitness)
    (hm : moments.val.length = program.events.val.length)
    (hw : witness.events.val.length = program.events.val.length) (B : Nat)
    (source : OriginalProgramStorage program invariant B)
    (bias : ∃ B C D L N,
      OriginalBiasStorage program invariant witness.parameters witness.bias_bounds B C D L N)
    (events : ∀ (index : Std.Usize) (hi : index.val < program.events.val.length),
      ∃ B C K D L N, OriginalEventStorage program invariant index hi
        (moments.val[index.val]'(by omega)) witness.parameters
        (witness.events.val[index.val]'(by omega)) B C K D L N) :
    policy_growth.check_policy_growth program invariant moments witness ⦃ result => match result with
      | .Established _ => program.events.val ≠ [] ∧
          PolicyProgramVerification.ProgramEstablished program invariant B
            (original_program_resources program invariant B source) ∧
          BiasEstablished program invariant witness.parameters witness.bias_bounds ∧
          ∀ (index : Std.Usize) (hi : index.val < program.events.val.length),
            BellmanEventEstablished program invariant index hi (source.event_wf _ (List.getElem_mem hi))
              .Lower (moments.val[index.val]'(by omega)) witness.parameters
              (witness.events.val[index.val]'(by omega))
      | .Rejected _ | .Refuted _ _ _ => True ⦄ := by
  obtain ⟨BB, BC, BD, BL, BN, biasSource⟩ := bias
  let property := fun index : Std.Usize => ∀ hi : index.val < program.events.val.length,
    BellmanEventEstablished program invariant index hi (source.event_wf _ (List.getElem_mem hi))
      .Lower (moments.val[index.val]'(by omega)) witness.parameters
      (witness.events.val[index.val]'(by omega))
  have hcomposition := check_policy_growth_composition_spec program invariant moments witness B source
    (original_bias_source_resources program invariant witness.parameters witness.bias_bounds
      BB BC BD BL BN biasSource)
    (original_bias_construction_storage program invariant witness.parameters witness.bias_bounds
      BB BC BD BL BN biasSource) property
  apply spec_mono (hcomposition (by
    intro _hm _hw index hi
    obtain ⟨EB, EC, EK, ED, EL, EN, eventSource⟩ := events index hi
    apply spec_mono (check_bellman_event_source_spec program invariant index hi .Lower
      (moments.val[index.val]'(by omega)) witness.parameters
      (witness.events.val[index.val]'(by omega)) EB EC EK ED EL EN eventSource)
    intro checked hchecked
    cases checked with
    | Rejected reason => trivial
    | Refuted kind location violation => trivial
    | Established checkedUnit =>
      intro hi'
      exact hchecked))
  intro checked hchecked
  cases checked with
  | Rejected reason => trivial
  | Refuted kind location violation => trivial
  | Established checkedUnit =>
    refine ⟨hchecked.1, hchecked.2.2.2.1, hchecked.2.2.2.2.1, ?_⟩
    intro index hi
    exact hchecked.2.2.2.2.2 index hi hi hi

end SemArb.Realization.PolicyGrowthResources
