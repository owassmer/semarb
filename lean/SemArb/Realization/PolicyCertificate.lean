import SemArb.Realization.PolicyAcceptance
import SemArb.Realization.PolicyMomentRows
import SemArb.Realization.PolicySemantics
import SemArb.World.PolicyFinite

/-! # The executable economic policy certificate
The public theorem starts at the actual Rust policy checker. Its assumptions describe
source representation and machine capacity. Probabilities, funding of every structural
outcome, term-derived gains, one shared information policy, flow, unit elapsed time,
all-state Bellman bounds and the requested gap are outputs.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyCertificate
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel

/-- The numerical domain follows from actual computed moment representations together with
canonical witness arrays. None of its fields assumes an economic inequality. -/
theorem family_domain_of_moments (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness)
    (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)) (R : Nat)
    (hmoments : AllMoments model rows R) (hw : WitnessRepresentation model witness R)
    (hfrom : ∀ action ∈ model.actions.val, action.from_state.val < model.states.val.length) :
    FamilyDomain model witness (alloc.vec.Vec.deref rows) R := by
  refine ⟨by simpa [alloc.vec.Vec.deref] using hmoments.length, hw.laws_index, ?_⟩
  intro law hlaw
  have him : law.val < rows.val.length := by rw [hmoments.length]; exact hlaw
  have hrow := hmoments.laws law.val hlaw
  have hoc : law.val < witness.occupancy.val.length := by rw [hw.occupancy_length]; exact hlaw
  have hbi : law.val < witness.lower_bias.val.length := by rw [hw.bias_length]; exact hlaw
  have hocrow := hw.occupancy_rows (witness.occupancy.val[law.val]'hoc) (List.getElem_mem hoc)
  have hbirow := hw.bias_rows (witness.lower_bias.val[law.val]'hbi) (List.getElem_mem hbi)
  have hdomain : LawDomain model witness (alloc.vec.Vec.deref (momentRowAt rows law.val)) law R := by
    refine ⟨by simpa [alloc.vec.Vec.deref] using hrow.length, ?_, hfrom,
      hoc, hbi, hocrow.1, hocrow.2, hbirow.1, hbirow.2, hw.policy_length, hw.policy_wf,
      hw.lower_rate_wf, hw.lower_rate_size, hw.actions_index, hw.states_index⟩
    intro moment hmember
    have hmember' : moment ∈ (momentRowAt rows law.val).val := by
      simpa [alloc.vec.Vec.deref] using hmember
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmember'
    subst moment
    have hf := (hrow.actions i (by rw [← hrow.length]; exact hi)).wf
    simpa only [momentAt, List.getD_eq_getElem _ _ hi] using hf
  simpa only [momentRowAt, alloc.vec.Vec.deref, Slice.from_val,
    List.getD_eq_getElem _ _ him] using hdomain

/-- Complete accepted evidence: the returned rates and policy refer to the same source model,
economic outcomes and persistent law rows used by the executable checker. -/
def EconomicPolicyCertificate (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness) (R : Nat)
    (checked : policy_certificate.CheckedPolicy) : Prop :=
  ∃ rows, DerivedPolicyFacts model rows R ∧
    ∃ h : FamilyDomain model witness (alloc.vec.Vec.deref rows) R, CheckedPolicyFacts h checked

/-- Refinement of the public Rust admission function. No moment, reward, funding or
Bellman-correctness premise is supplied: all are composed from actual extracted checks. -/
theorem check_policy_certificate_spec (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness) (terms : Std.U64)
    (B C T N P L M R : Nat)
    (domain : PolicyDerivationDomain model terms B C T N P L M R)
    (hw : WitnessRepresentation model witness R)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length R + 1) +
      actionLimbCap model.states.val.length R + 4) + 4 < Usize.max) :
    policy_certificate.check_policy_certificate model witness terms ⦃ result =>
      match result with
      | .Established checked => EconomicPolicyCertificate model witness R checked
      | .Refuted _ _ _ | .Rejected _ => True ⦄ := by
  obtain ⟨derived, hevaluated, hderived⟩ := spec_value _ _
    (derive_policy_moments_spec model terms B C T N P L M R domain)
  cases derived with
  | Refuted kind loc violation =>
    unfold policy_certificate.check_policy_certificate
    rw [hevaluated]
    simp [policy_certificate.refuted]
  | Rejected reason =>
    unfold policy_certificate.check_policy_certificate
    rw [hevaluated]
    simp [policy_certificate.rejected]
  | Established rows =>
    have hfrom : ∀ action ∈ model.actions.val, action.from_state.val < model.states.val.length := by
      intro action hmember
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmember
      subst action
      have hf := (domain.actions i hi).from_index
      simpa only [actionAt, List.getD_eq_getElem _ _ hi] using hf
    have hfamily := family_domain_of_moments model witness rows R hderived.moments hw hfrom
    refine spec_mono (check_policy_certificate_after_moments model witness terms rows R hfamily
      hw.toWitnessDomain hevaluated hcap) ?_
    intro result hresult
    cases result with
    | Established checked => exact ⟨rows, hderived, hfamily, hresult⟩
    | Refuted kind loc violation => trivial
    | Rejected reason => trivial

/-- Acceptance of the actual entry point yields the complete economic certificate. -/
theorem check_policy_certificate_sound (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness) (terms : Std.U64)
    (B C T N P L M R : Nat)
    (domain : PolicyDerivationDomain model terms B C T N P L M R)
    (hw : WitnessRepresentation model witness R)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length R + 1) +
      actionLimbCap model.states.val.length R + 4) + 4 < Usize.max)
    (checked : policy_certificate.CheckedPolicy)
    (haccepted : policy_certificate.check_policy_certificate model witness terms = ok (.Established checked)) :
    EconomicPolicyCertificate model witness R checked := by
  have hs := check_policy_certificate_spec model witness terms B C T N P L M R domain hw hcap
  rw [haccepted, spec_ok] at hs
  exact hs

/-- A lower growth-per-time guarantee from every initial state distribution, retaining
the finite-horizon bias correction. The law and candidate policy are held fixed. -/
def CandidateRateBound {S A : Type*} [Fintype S] [Fintype A]
    (control : World.PolicyCertificate.FiniteControl S A) (policy : A → ℝ)
    (bias : S → ℝ) (rate : ℝ) : Prop :=
  ∀ (mass : Nat → S → ℝ) (n : Nat), (∀ s, 0 ≤ mass 0 s) →
    (∀ k, mass (k + 1) = World.PolicyCertificate.nextDistribution control (mass k) policy) →
    0 < (∑ k ∈ Finset.range n,
      World.PolicyCertificate.expectedAction control (mass k) policy control.duration) →
    rate +
      (World.PolicyCertificate.expectedBias (mass 0) bias -
        World.PolicyCertificate.expectedBias (mass n) bias) /
      (∑ k ∈ Finset.range n,
        World.PolicyCertificate.expectedAction control (mass k) policy control.duration) ≤
    (∑ k ∈ Finset.range n,
      World.PolicyCertificate.expectedAction control (mass k) policy control.reward) /
    (∑ k ∈ Finset.range n,
      World.PolicyCertificate.expectedAction control (mass k) policy control.duration)

/-- An upper growth-per-time bound for each time-varying competing policy under one
fixed law. This is a bound on the robust optimum because that law is an actual member
of the family against which every robust candidate must compete. -/
def CompetitorRateBound {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (control : World.PolicyCertificate.FiniteControl S A) (bias : S → ℝ) (rate : ℝ) : Prop :=
  ∀ (policy : Nat → A → ℝ) (mass : Nat → S → ℝ) (n : Nat),
    (∀ k, World.PolicyCertificate.PolicyProbability control.source (policy k)) →
    (∀ s, 0 ≤ mass 0 s) →
    (∀ k, mass (k + 1) = World.PolicyCertificate.nextDistribution control (mass k) (policy k)) →
    0 < (∑ k ∈ Finset.range n,
      World.PolicyCertificate.expectedAction control (mass k) (policy k) control.duration) →
    (∑ k ∈ Finset.range n,
      World.PolicyCertificate.expectedAction control (mass k) (policy k) control.reward) /
    (∑ k ∈ Finset.range n,
      World.PolicyCertificate.expectedAction control (mass k) (policy k) control.duration) ≤
    rate +
      (World.PolicyCertificate.expectedBias (mass 0) bias -
        World.PolicyCertificate.expectedBias (mass n) bias) /
      (∑ k ∈ Finset.range n,
        World.PolicyCertificate.expectedAction control (mass k) (policy k) control.duration)

private theorem action_facts_of_derived (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness)
    (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments)) (R : Nat)
    (hderived : DerivedPolicyFacts model rows R)
    (hfamily : FamilyDomain model witness (alloc.vec.Vec.deref rows) R)
    (law : Std.Usize) (hlaw : law.val < model.laws.val.length) :
    ∀ a : Fin model.actions.val.length, ActionMomentFacts model law.val a.val
      (PolicySemantics.momentFor (hfamily.per_law law hlaw) a) R := by
  intro a
  have hrow := hderived.moments.laws law.val hlaw
  have him : law.val < rows.val.length := by rw [hderived.moments.length]; exact hlaw
  have harow : a.val < (rows.val[law.val]'him).val.length := by
    have hlength : (rows.val[law.val]'him).val.length = model.actions.val.length := by
      simpa only [momentRowAt, List.getD_eq_getElem _ _ him] using hrow.length
    rw [hlength]
    exact a.isLt
  have hf := hrow.actions a.val a.isLt
  simpa only [PolicySemantics.momentFor, momentAt, momentRowAt,
    alloc.vec.Vec.deref, Slice.from_val, List.getD_eq_getElem _ _ him,
    List.getD_eq_getElem _ _ harow] using hf

/-- Acceptance of the actual Rust function implies all-initial-state, bias-corrected
growth-per-time bounds on the term-derived economic process. The lower policy is one
shared information-measurable policy across all laws. The upper law is one actual
member, held fixed over the whole trajectory, and bounds time-varying competitors.

This statement is about the declared finite model and expected log gain per expected
elapsed time. Governing-source/model correspondence is a separate compilation obligation;
an asymptotic rate statement additionally requires its bias correction to vanish. -/
theorem check_policy_certificate_growth_sound (model : policy_certificate.PolicyModel)
    (witness : policy_certificate.PolicyWitness) (terms : Std.U64)
    (B C T N P L M R : Nat)
    (domain : PolicyDerivationDomain model terms B C T N P L M R)
    (hw : WitnessRepresentation model witness R)
    (hcap : 2 * (model.actions.val.length * (actionLimbCap model.states.val.length R + 1) +
      actionLimbCap model.states.val.length R + 4) + 4 < Usize.max)
    (checked : policy_certificate.CheckedPolicy)
    (haccepted : policy_certificate.check_policy_certificate model witness terms = ok (.Established checked)) :
    ∃ (rows : alloc.vec.Vec (alloc.vec.Vec policy_certificate.PolicyActionMoments))
      (hfamily : FamilyDomain model witness (alloc.vec.Vec.deref rows) R),
      DerivedPolicyFacts model rows R ∧ CheckedPolicyFacts hfamily checked ∧
      (∀ (law : Std.Usize) (hlaw : law.val < model.laws.val.length),
        CandidateRateBound (PolicySemantics.finiteControl (hfamily.per_law law hlaw))
          (PolicySemantics.policyReal model witness)
          (PolicySemantics.lowerBias (hfamily.per_law law hlaw)) (absQ checked.lower_rate : ℝ)) ∧
      CompetitorRateBound
        (PolicySemantics.finiteControl (hfamily.per_law witness.upper_law hw.upper_law_index))
        (PolicySemantics.upperBias model witness) (absQ checked.upper_rate : ℝ) := by
  obtain ⟨rows, hderived, hfamily, hchecked⟩ :=
    check_policy_certificate_sound model witness terms B C T N P L M R domain hw hcap checked haccepted
  refine ⟨rows, hfamily, hderived, hchecked, ?_, ?_⟩
  · intro law hlaw mass n hinitial hflow htime
    rw [hchecked.2.1]
    exact PolicySemantics.finite_horizon_rate_lower (hfamily.per_law law hlaw)
      (hchecked.1.2.1 law hlaw) hchecked.1.1
      (action_facts_of_derived model witness rows R hderived hfamily law hlaw)
      mass n hinitial hflow htime
  · intro policy mass n hpolicy hinitial hflow htime
    have him : witness.upper_law.val < rows.val.length := by
      rw [hderived.moments.length]
      exact hw.upper_law_index
    have hupper : UpperInequalities model witness
        (alloc.vec.Vec.deref ((alloc.vec.Vec.deref rows).val[witness.upper_law.val]'
          (by simpa [alloc.vec.Vec.deref] using him))) := by
      simpa only [upperMoments, alloc.vec.Vec.deref, Slice.from_val,
        List.getD_eq_getElem _ _ him] using hchecked.1.2.2.1
    rw [hchecked.2.2.1]
    exact PolicySemantics.finite_horizon_rate_upper
      (hfamily.per_law witness.upper_law hw.upper_law_index) hupper
      (action_facts_of_derived model witness rows R hderived hfamily witness.upper_law hw.upper_law_index)
      policy mass n hpolicy hinitial hflow htime

end SemArb.Realization.PolicyCertificate
