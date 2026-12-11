import SemArb.Realization.PolicyLogBoundArithmetic
import SemArb.Realization.PolicyResidualImplication
import SemArb.Realization.PolicyLogCapacity

/-! Source-supported logarithmic lower bounds preserve the original full residual.
Every positive argument floor and the resulting scalar inequality are checked against
unchanged source premises. Proof subdivisions never narrow the financial domain. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyLogBound

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyOperator SemArb.Realization.PolicyInvariant
open SemArb.Realization.PolicyResidual SemArb.Realization.PolicySourceBellman
open SemArb.Realization.PolicyResidualImplication
open SemArb.Realization.PolicyState SemArb.Realization.PolicyStateCost

attribute [local instance] Classical.propDecidable

def witnessProof : policy_log_bound.LogBoundWitness → policy_invariant.ImplicationProof
  | .Monotone _ proof => proof
  | .Tangent _ proof _ => proof
  | .Secant _ proof _ _ => proof

def WitnessProofResources (B : Nat) : policy_log_bound.LogBoundWitness → Prop
  | .Monotone _ proof | .Tangent _ proof _ => ImplicationProofResources B proof
  | .Secant _ proof _ ceilingProof =>
      ImplicationProofResources B proof ∧ ImplicationProofResources B ceilingProof

def FloorResult (state : Slice Std.Usize) (argument : Expression)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound) (floor : num.Q) :
    certificate.Verdict Unit → Prop
  | .Established _ =>
      0 < absQ floor ∧
      ∀ env, PolicyInterval.BoxContains bounds env →
        (∀ j, j < premises.val.length →
          0 ≤ constraintValue state.val (constraintAt premises j) env) →
        absQ floor ≤ expressionValue argument env
  | .Rejected _ | .Refuted _ _ _ => True

def LogFloorResult (state : Slice Std.Usize) (argument : Expression)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.LogBoundWitness) : certificate.Verdict Unit → Prop
  | .Established checked =>
      FloorResult state argument premises bounds (witnessFloor witness) (.Established checked) ∧
      ∀ env, PolicyInterval.BoxContains bounds env →
        (∀ j, j < premises.val.length →
          0 ≤ constraintValue state.val (constraintAt premises j) env) →
        WitnessCeiling witness (expressionValue argument env)
  | .Rejected _ | .Refuted _ _ _ => True

structure SupportResources (state : Slice Std.Usize)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (B C : Nat) : Prop where
  premises_wf : ∀ premise ∈ premises.val, ConstraintResources premise B
  premises_cost : ∀ premise ∈ premises.val, expressionCost B premise.remainder ≤ C
  bounds_representation : PolicyInterval.BoundsRepresentation bounds B
  state_length : state.val.length < Usize.max
  premise_length : premises.val.length < Usize.max
  bounds_length : bounds.val.length < Usize.max
  coefficient_capacity : 1 ≤ B
  remainder_capacity : 2 * B + 6 ≤ C
  arithmetic : 2 * (B + premises.val.length * (2 * B + 1) + 2 * B) + 4 < Usize.max
  normalization : PolicyNormalization.normalizationStorage
    (residualCost state.val.length premises.val.length B C) < Usize.max

/-- A positive floor is an actual consequence of unchanged source premises. An interval
endpoint supplied by a witness is never accepted as its own proof of source support. -/
theorem check_argument_floor_spec (state : Slice Std.Usize) (argument : Expression)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (floor : num.Q) (proof : policy_invariant.ImplicationProof) (B C : Nat)
    (ha : ScalarExprWF argument) (hf : QWF floor)
    (hform : formLimbCap argument + 2 ≤ B)
    (hcost : remainderCost B argument + qLimbs floor + 5 ≤ C)
    (resources : SupportResources state premises bounds B C)
    (hproof : ImplicationProofResources B proof)
    (hcapacity : ImplicationCapacity state.val.length premises.val.length B C proof) :
    policy_log_bound.check_argument_floor state argument premises bounds floor proof ⦃ result =>
      FloorResult state argument premises bounds floor result ⦄ := by
  unfold policy_log_bound.check_argument_floor
  apply WP.spec_bind (q_is_positive_spec floor hf)
  intro positive hpositive
  cases positive with
  | false => simp [FloorResult]
  | true =>
    simp only [↓reduceIte,
      constant_expression_eq, subtract_expression_eq, ok_bind]
    apply WP.spec_bind (floor_form_spec state argument floor B ha hf hform resources.state_length
      (by have := resources.arithmetic; omega))
    rintro claim ⟨hclaim, hclaimCost, hclaimValue⟩
    refine spec_mono (check_implication_spec state claim premises bounds proof B C hclaim
      resources.premises_wf (le_trans hclaimCost hcost) resources.premises_cost
      resources.bounds_representation hproof resources.state_length resources.premise_length resources.bounds_length
      resources.coefficient_capacity resources.remainder_capacity hcapacity.1 hcapacity.2) ?_
    intro result hresult
    cases result with
    | Rejected reason => trivial
    | Refuted kind location violation => trivial
    | Established checked =>
      refine ⟨hpositive.mp rfl, ?_⟩
      intro env hbox hpremises
      have h := hresult env hbox hpremises
      rw [hclaimValue env] at h
      linarith

theorem check_log_floor_spec (state : Slice Std.Usize) (argument : Expression)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witness : policy_log_bound.LogBoundWitness) (B C N : Nat)
    (ha : ScalarExprWF argument) (hw : WitnessRepresentation N witness)
    (hform : formLimbCap argument + 2 ≤ B)
    (hcost : remainderCost B argument + N + 5 ≤ C)
    (resources : SupportResources state premises bounds B C)
    (hproof : WitnessProofResources B witness)
    (hcapacity : WitnessProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.check_log_floor state argument premises bounds witness ⦃ result =>
      LogFloorResult state argument premises bounds witness result ⦄ := by
  cases witness with
  | Monotone floor proof =>
    obtain ⟨hfw, hfs⟩ := hw
    simp only [policy_log_bound.check_log_floor, ok_bind]
    refine spec_mono (check_argument_floor_spec state argument premises bounds floor proof B C ha hfw hform
        (by omega) resources hproof hcapacity) ?_
    intro result hresult
    cases result <;> simp only [LogFloorResult, witnessFloor, WitnessCeiling]
    · exact ⟨hresult, by intros; trivial⟩
    all_goals trivial
  | Tangent floor proof anchor =>
    obtain ⟨hfw, hfs, _⟩ := hw
    simp only [policy_log_bound.check_log_floor, ok_bind]
    refine spec_mono (check_argument_floor_spec state argument premises bounds floor proof B C ha hfw hform
        (by omega) resources hproof hcapacity) ?_
    intro result hresult
    cases result <;> simp only [LogFloorResult, witnessFloor, WitnessCeiling]
    · exact ⟨hresult, by intros; trivial⟩
    all_goals trivial
  | Secant floor proof ceiling ceilingProof =>
    obtain ⟨hfw, hfs, hcw, hcs⟩ := hw
    obtain ⟨hfp, hcp⟩ := hproof
    obtain ⟨hfcap, hccap⟩ := hcapacity
    simp only [policy_log_bound.check_log_floor, ok_bind]
    apply WP.spec_bind (check_argument_floor_spec state argument premises bounds floor proof B C
      ha hfw hform (by omega) resources hfp hfcap)
    intro result hresult
    cases result with
    | Rejected reason => simp [LogFloorResult]
    | Refuted kind loc violation => simp [LogFloorResult]
    | Established checked =>
      simp only [constant_expression_eq, subtract_expression_eq, ok_bind]
      apply WP.spec_bind (ceiling_form_spec state argument ceiling B ha hcw hform resources.state_length
        (by have := resources.arithmetic; omega))
      rintro claim ⟨hclaim, hclaimCost, hclaimValue⟩
      refine spec_mono (check_implication_spec state claim premises bounds ceilingProof B C hclaim
        resources.premises_wf (by omega) resources.premises_cost resources.bounds_representation hcp
        resources.state_length resources.premise_length resources.bounds_length
        resources.coefficient_capacity resources.remainder_capacity hccap.1 hccap.2) ?_
      intro final hfinal
      cases final with
      | Rejected reason => trivial
      | Refuted kind loc violation => trivial
      | Established finalChecked =>
        refine ⟨hresult, ?_⟩
        intro env hbox hpremises
        have h := hfinal env hbox hpremises
        rw [hclaimValue env] at h
        change expressionValue argument env ≤ absQ ceiling
        linarith

def coefficientStorage (target : policy_residual.PolicyResidual) (N : Nat) : Nat :=
  target.logarithms.val.length * (N + 1)

def formStepStorage (target : policy_residual.PolicyResidual) (terms : Std.U64) (N F : Nat) : Nat :=
  coefficientStorage target N + slopeStorage N terms + F + 4

def remainderStepStorage (target : policy_residual.PolicyResidual)
    (terms : Std.U64) (N R : Nat) : Nat :=
  R + 2 * coefficientStorage target N + endpointStorage N terms + 2 * slopeStorage N terms + 10

/-- All capacities concern the original source expressions, witness numbers and machine
representation. No returned expression, successful check, or bounded financial state is
assumed. Floors are checked consequences of the original support at runtime. -/
structure LogSourceResources (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witnesses : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (B C N F R : Nat) : Prop where
  support : SupportResources state premises bounds B C
  scalar_wf : ScalarExprWF target.scalar
  arguments_wf : LogArgumentsWF target.logarithms.val
  coefficients : ∀ term ∈ target.logarithms.val, QWF term.coefficient ∧ qLimbs term.coefficient ≤ N
  argument_form : ∀ term ∈ target.logarithms.val, formLimbCap term.argument ≤ F
  argument_remainder : ∀ term ∈ target.logarithms.val, remainderCost B term.argument ≤ R
  witness_representation : ∀ witness ∈ witnesses.val,
    WitnessRepresentation N witness ∧ WitnessProofResources B witness
  logarithm_length : target.logarithms.val.length < Usize.max
  witness_length : witnesses.val.length < Usize.max
  floor_form : F + 2 ≤ B
  floor_remainder : R + N + 5 ≤ C
  lower_form : formLimbCap target.scalar +
    target.logarithms.val.length * formStepStorage target terms N F ≤ B
  lower_remainder : remainderCost B target.scalar +
    target.logarithms.val.length * remainderStepStorage target terms N R ≤ C
  coefficient_arithmetic : 2 * (coefficientStorage target N + N + 1) + 4 < Usize.max
  logarithm_arithmetic : 1024 * Logarithm.logStorage N terms.val + 4096 < Usize.max
  contribution_arithmetic :
    2 * (coefficientStorage target N + slopeStorage N terms) + 4 < Usize.max

def LowerResult (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witnesses : Slice policy_log_bound.LogBoundWitness) (B C : Nat) :
    certificate.Verdict Expression → Prop
  | .Established expression =>
      ScalarExprWF expression ∧ formLimbCap expression ≤ B ∧
      remainderCost B expression ≤ C ∧
      witnessCount target.logarithms.val target.logarithms.val.length = witnesses.val.length ∧
      ∀ env, PolicyInterval.BoxContains bounds env →
        (∀ j, j < premises.val.length →
          0 ≤ constraintValue state.val (constraintAt premises j) env) →
        (expressionValue expression env : ℝ) ≤ value target env
  | .Rejected _ | .Refuted _ _ _ => True

structure LowerPrefix (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (arguments : LogArgumentsWF target.logarithms.val) (terms : Std.U64)
    (B N F R : Nat) (scalar : Expression) (index next : Nat) : Prop where
  index_bound : index ≤ target.logarithms.val.length
  witness_count : next = witnessCount target.logarithms.val index
  scalar_wf : ScalarExprWF scalar
  form : formLimbCap scalar ≤ formLimbCap target.scalar + index * formStepStorage target terms N F
  remainder : remainderCost B scalar ≤ remainderCost B target.scalar +
    index * remainderStepStorage target terms N R
  value : ∀ env, PolicyInterval.BoxContains bounds env →
    (∀ j, j < premises.val.length →
      0 ≤ constraintValue state.val (constraintAt premises j) env) →
    (expressionValue scalar env : ℝ) ≤ (expressionValue target.scalar env : ℝ) +
      groupedPrefix target.logarithms.val arguments env index

theorem LowerPrefix.skip {state : Slice Std.Usize} {target : policy_residual.PolicyResidual}
    {premises : Slice policy_invariant.StateConstraint} {bounds : Slice Bound}
    {arguments : LogArgumentsWF target.logarithms.val} {terms : Std.U64}
    {B N F R : Nat} {scalar : Expression} {index next : Nat}
    (haccum : LowerPrefix state target premises bounds arguments terms B N F R scalar index next)
    (hi : index < target.logarithms.val.length)
    (hinactive : ¬needsWitness target.logarithms.val index) :
    LowerPrefix state target premises bounds arguments terms B N F R scalar (index + 1) next := by
  refine ⟨by omega, ?_, haccum.scalar_wf, ?_, ?_, ?_⟩
  · simpa only [witnessCount_succ, ite_eq_right hinactive, add_zero] using haccum.witness_count
  · have := haccum.form
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have := haccum.remainder
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro env hbox hpremises
    simpa only [groupedPrefix, Finset.sum_range_succ,
      groupedTerm_inactive _ arguments env index hinactive, add_zero]
      using haccum.value env hbox hpremises

/-- The executable scan consumes one witness for each first, nonzero combined argument,
and no witness for an exact cancellation. Its accumulating scalar bounds the complete
original weighted log expansion at every valuation of the unchanged source domain. -/
theorem log_lower_residual_spec (state : Slice Std.Usize) (target : policy_residual.PolicyResidual)
    (premises : Slice policy_invariant.StateConstraint) (bounds : Slice Bound)
    (witnesses : Slice policy_log_bound.LogBoundWitness) (terms : Std.U64)
    (B C N F R : Nat)
    (resources : LogSourceResources state target premises bounds witnesses terms B C N F R)
    (capacities : ∀ witness ∈ witnesses.val,
      WitnessProofCapacity state.val.length premises.val.length B C witness) :
    policy_log_bound.log_lower_residual state target premises bounds witnesses terms ⦃ result =>
      LowerResult state target premises bounds witnesses B C result ⦄ := by
  have hderef : (alloc.vec.Vec.deref target.logarithms).val = target.logarithms.val := by
    simp [alloc.vec.Vec.deref]
  unfold policy_log_bound.log_lower_residual
  rw [expression_clone_eq]
  simp only [ok_bind]
  unfold policy_log_bound.log_lower_residual_loop
  apply loop.spec_decr_nat
    (measure := fun s : Expression × Std.Usize × Std.Usize =>
      target.logarithms.val.length - s.2.1.val)
    (inv := fun s => LowerPrefix state target premises bounds resources.arguments_wf terms
      B N F R s.1 s.2.1.val s.2.2.val)
  · rintro ⟨scalar, index, next⟩ haccum
    dsimp only at *
    unfold policy_log_bound.log_lower_residual_loop.body
    by_cases hlt : index < alloc.vec.Vec.len target.logarithms
    · rw [ite_eq_left hlt]
      have hit : index.val < target.logarithms.val.length := by
        simpa [alloc.vec.Vec.len] using hlt
      apply WP.spec_bind (earlier_argument_spec (alloc.vec.Vec.deref target.logarithms) index
        (by simpa [alloc.vec.Vec.deref] using hit)
        (by simpa [alloc.vec.Vec.deref] using resources.logarithm_length))
      intro earlier hearlier
      simp only [hderef] at hearlier
      cases earlier with
      | true =>
        simp only [↓reduceIte]
        have hinactive : ¬needsWitness target.logarithms.val index.val := by
          simp only [needsWitness, dite_eq_left hit]
          exact fun h => h.1 (hearlier.mp rfl)
        apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize)
          (by have := resources.logarithm_length; simp; omega))
        intro index' hindex'
        have hv : index'.val = index.val + 1 := by simpa using hindex'
        rw [spec_ok]
        dsimp only
        refine ⟨?_, by omega⟩
        simpa only [hv] using haccum.skip hit hinactive
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hunseen : ¬∃ j, j < index.val ∧
            argumentAt target.logarithms.val j = argumentAt target.logarithms.val index.val :=
          fun h => Bool.false_ne_true (hearlier.mpr h)
        apply WP.spec_bind (argument_coefficient_spec (alloc.vec.Vec.deref target.logarithms)
          index N (by simpa [alloc.vec.Vec.deref] using hit)
          (by simpa [alloc.vec.Vec.deref] using resources.logarithm_length)
          (by simpa [alloc.vec.Vec.deref] using resources.coefficients)
          (by simpa only [hderef, coefficientStorage] using resources.coefficient_arithmetic))
        rintro coefficient ⟨hcwf, hcvalue, hcsize⟩
        simp only [hderef] at hcvalue hcsize
        apply WP.spec_bind (q_is_zero_spec coefficient hcwf)
        intro isZero hzero
        cases isZero with
        | true =>
          simp only [↓reduceIte]
          have hczero : coefficientSum target.logarithms.val
              (target.logarithms.val[index.val]'hit).argument target.logarithms.val.length = 0 :=
            hcvalue.symm.trans (hzero.mp rfl)
          have hinactive : ¬needsWitness target.logarithms.val index.val := by
            simp only [needsWitness, dite_eq_left hit, hczero, ne_self_iff_false, and_false, not_false_eq_true]
          apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize)
            (by have := resources.logarithm_length; simp; omega))
          intro index' hindex'
          have hv : index'.val = index.val + 1 := by simpa using hindex'
          rw [spec_ok]
          dsimp only
          refine ⟨?_, by omega⟩
          simpa only [hv] using haccum.skip hit hinactive
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hactive : needsWitness target.logarithms.val index.val := by
            simp only [needsWitness, dite_eq_left hit]
            refine ⟨hunseen, ?_⟩
            intro hzeroValue
            exact Bool.false_ne_true (hzero.mpr (hcvalue.trans hzeroValue))
          by_cases hfull : next ≥ Slice.len witnesses
          · rw [ite_eq_left hfull, spec_ok]
            trivial
          · rw [ite_eq_right hfull]
            have hn : next.val < witnesses.val.length := by
              have : ¬witnesses.val.length ≤ next.val := by simpa [Slice.len] using hfull
              omega
            simp only [alloc.vec.Vec.index_slice_index]
            rw [eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec target.logarithms index hit)]
            simp only [ok_bind]
            rw [eq_ok_of_spec_eq (Slice.index_usize_spec witnesses next hn)]
            simp only [ok_bind]
            have hargwf := resources.arguments_wf _ (List.getElem_mem hit)
            have hargform := resources.argument_form _ (List.getElem_mem hit)
            have hargremainder := resources.argument_remainder _ (List.getElem_mem hit)
            have hwitness := resources.witness_representation _ (List.getElem_mem hn)
            apply WP.spec_bind (check_log_floor_spec state _ premises bounds _ B C N
              hargwf hwitness.1 (by have := resources.floor_form; omega)
              (by have := resources.floor_remainder; omega) resources.support hwitness.2
              (capacities _ (List.getElem_mem hn)))
            intro floorVerdict hfloor
            cases floorVerdict with
            | Rejected reason => simp [LowerResult]
            | Refuted kind location violation => simp [LowerResult]
            | Established checked =>
              apply WP.spec_bind (log_bound_expression_spec coefficient _ _ terms B
                (coefficientStorage target N) N hcwf hcsize hargwf hwitness.1
                resources.logarithm_arithmetic resources.contribution_arithmetic)
              intro contribution hcontribution
              cases contribution with
              | None => simp [LowerResult]
              | Some contribution =>
                obtain ⟨hstorage, hcontributionValue⟩ := hcontribution
                simp only [add_expression_eq, ok_bind]
                apply WP.spec_bind (Usize.add_spec (x := next) (y := 1#usize)
                  (by have := resources.witness_length; simp; omega))
                intro next' hnext'
                have hnv : next'.val = next.val + 1 := by simpa using hnext'
                apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize)
                  (by have := resources.logarithm_length; simp; omega))
                intro index' hindex'
                have hiv : index'.val = index.val + 1 := by simpa using hindex'
                rw [spec_ok]
                dsimp only
                refine ⟨⟨by omega, ?_, ⟨haccum.scalar_wf, hstorage.1⟩, ?_, ?_, ?_⟩, by omega⟩
                · rw [hiv, witnessCount_succ, ite_eq_left hactive, hnv, haccum.witness_count]
                · have hp := haccum.form
                  have hc := hstorage.2.1
                  simp only [formLimbCap, hiv, Nat.add_mul, Nat.one_mul,
                    formStepStorage, contributionFormCap] at *
                  omega
                · have hp := haccum.remainder
                  have hc := hstorage.2.2.2
                  simp only [remainderCost, hiv, Nat.add_mul, Nat.one_mul,
                    remainderStepStorage, contributionRemainderCost] at *
                  omega
                · intro env hbox hpremises
                  have hprefixValue := haccum.value env hbox hpremises
                  have hboundValue := hcontributionValue env hfloor.1.1
                    (hfloor.1.2 env hbox hpremises) (hfloor.2 env hbox hpremises)
                  rw [hcvalue] at hboundValue
                  rw [← groupedTerm_active _ resources.arguments_wf env index.val hit hactive]
                    at hboundValue
                  rw [represents_value _ _ (represents_add scalar contribution _ _
                    (expression_represents scalar haccum.scalar_wf)
                    (expression_represents contribution hstorage.1)) env, Rat.cast_add]
                  simp only [hiv, groupedPrefix, Finset.sum_range_succ]
                  simpa only [groupedPrefix, add_assoc] using add_le_add hprefixValue hboundValue
    · rw [ite_eq_right hlt]
      have hend : index.val = target.logarithms.val.length := by
        have : ¬index.val < target.logarithms.val.length := by
          simpa [alloc.vec.Vec.len] using hlt
        have := haccum.index_bound
        omega
      by_cases hbad : next != Slice.len witnesses
      · rw [ite_eq_left hbad, spec_ok]
        trivial
      · rw [ite_eq_right hbad, spec_ok]
        have hnext : next.val = witnesses.val.length := by simpa [Slice.len] using hbad
        refine ⟨haccum.scalar_wf, ?_, ?_, ?_, ?_⟩
        · exact le_trans (by simpa only [hend] using haccum.form) resources.lower_form
        · exact le_trans (by simpa only [hend] using haccum.remainder) resources.lower_remainder
        · simpa only [hend, hnext] using haccum.witness_count.symm
        · intro env hbox hpremises
          have hvalue := haccum.value env hbox hpremises
          rw [hend] at hvalue
          have hexpansion := residualValue_eq_value target resources.scalar_wf resources.arguments_wf env
          simp only [residualValue] at hexpansion
          rw [← hexpansion]
          simpa only [expressionValue, dite_eq_left resources.scalar_wf] using hvalue
  · refine ⟨by simp, by simp [witnessCount_zero], resources.scalar_wf, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro env _ _
      simp [groupedPrefix]

theorem check_log_bound_residual_spec (state : Slice Std.Usize)
    (target : policy_residual.PolicyResidual) (premises : Slice policy_invariant.StateConstraint)
    (bounds : Slice Bound) (logarithms : Slice policy_log_bound.LogBoundWitness)
    (proof : policy_invariant.ImplicationProof) (terms : Std.U64) (B C N F R : Nat)
    (source : LogSourceResources state target premises bounds logarithms terms B C N F R)
    (hproof : ImplicationProofResources B proof)
    (capacities : ∀ witness ∈ logarithms.val,
      WitnessProofCapacity state.val.length premises.val.length B C witness)
    (hcapacity : ImplicationCapacity state.val.length premises.val.length B C proof) :
    policy_log_bound.check_log_bound_residual state target premises bounds logarithms proof terms
      ⦃ result => PolicyResidualImplication.ResidualResult state target premises bounds result ⦄ := by
  unfold policy_log_bound.check_log_bound_residual
  apply WP.spec_bind (log_lower_residual_spec state target premises bounds logarithms
    terms B C N F R source capacities)
  intro lower hlower
  cases lower with
  | Rejected reason => simp [PolicyResidualImplication.ResidualResult]
  | Refuted kind location violation => simp [PolicyResidualImplication.ResidualResult]
  | Established lower =>
    obtain ⟨hlwf, hlform, hlcost, _hcount, hlvalue⟩ := hlower
    apply WP.spec_bind (state_form_storage_spec state lower B hlwf source.support.state_length
      (by
        have := source.support.arithmetic
        have := source.support.coefficient_capacity
        omega))
    rintro claim ⟨hclaim, hclaimCost⟩
    have hc := formRep_mono state.val (expressionValue lower) (formLimbCap lower)
      B claim hclaim hlform
    refine spec_mono (check_implication_spec state claim premises bounds proof B C hc.2.1
      source.support.premises_wf (le_trans hclaimCost hlcost) source.support.premises_cost
      source.support.bounds_representation hproof source.support.state_length source.support.premise_length
      source.support.bounds_length source.support.coefficient_capacity
      source.support.remainder_capacity hcapacity.1 hcapacity.2) ?_
    intro result hresult
    cases result with
    | Rejected reason => trivial
    | Refuted kind location violation => trivial
    | Established checked =>
      intro env hbox hpremises
      have hnonnegative := hresult env hbox hpremises
      rw [hc.2.2 env] at hnonnegative
      have hreal : (0 : ℝ) ≤ (expressionValue lower env : ℝ) := by exact_mod_cast hnonnegative
      exact le_trans hreal (hlvalue env hbox hpremises)

end SemArb.Realization.PolicyLogBound
