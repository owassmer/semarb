import SemArb.Realization.PolicyBellman
import SemArb.Realization.PolicyInformation
import SemArb.Realization.PolicyMoments
import SemArb.World.PolicyFinite

/-! Finite-horizon consequences of the actual policy certificate.

The reward is the expected real logarithm of term-derived after-cost wealth. Probability
and occupation rows are explicit inputs; the caller binds them to one retained point in
the joint law. Successor probabilities and elapsed time agree with the checked moment rows.
The candidate uses one shared information policy; the upper bound allows time-varying
competing policies under the selected persistent law.
Finite-horizon rate bounds retain their initial/final bias correction.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicySemantics

open scoped BigOperators
open Aeneas Aeneas.Std exact
open SemArb.Realization.Numbers SemArb.Realization.LinearKernel
open SemArb.Realization.PolicyCertificate


variable {model : policy_certificate.PolicyModel} {witness : policy_certificate.PolicyWitness}
variable {moments : Slice policy_certificate.PolicyActionMoments} {law : Std.Usize} {B R : Nat}

def momentFor (h : LawDomain model witness moments law B) (a : Fin model.actions.val.length) :
    policy_certificate.PolicyActionMoments :=
  moments.val[a.val]'(by rw [h.moments_length]; exact a.isLt)

def sourceOf (h : LawDomain model witness moments law B) (a : Fin model.actions.val.length) :
    Fin model.states.val.length :=
  ⟨(model.actions.val[a.val]'a.isLt).from_state.val, h.action_states _ (List.getElem_mem a.isLt)⟩

noncomputable def finiteControl (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q) :
    World.PolicyCertificate.FiniteControl (Fin model.states.val.length) (Fin model.actions.val.length) where
  source := sourceOf h
  transition := fun a s => (absQ ((momentFor h a).next_state_probability.val.getD s.val .Zero) : ℝ)
  reward := fun a => expectedEconomicGain model a.val (probabilities a)
  duration := fun a => (expectedDuration (occupation a) : ℝ)

noncomputable def policyReal (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (a : Fin model.actions.val.length) : ℝ :=
  (absQ (witness.action_probability.val.getD a.val .Zero) : ℝ)

noncomputable def lowerBias (h : LawDomain model witness moments law B) (s : Fin model.states.val.length) : ℝ :=
  (absQ ((witness.lower_bias.val[law.val]'h.bias_index).val.getD s.val .Zero) : ℝ)

noncomputable def upperBias (model : policy_certificate.PolicyModel) (witness : policy_certificate.PolicyWitness)
    (s : Fin model.states.val.length) : ℝ :=
  (absQ (witness.upper_bias.val.getD s.val .Zero) : ℝ)

def lowerActionExcess (h : LawDomain model witness moments law B)
    (a : Fin model.actions.val.length) : ℚ :=
  World.PolicyCertificate.bellmanExcess (absQ (momentFor h a).gain_lower)
    (dot (alloc.vec.Vec.deref (momentFor h a).next_state_probability)
      (alloc.vec.Vec.deref (witness.lower_bias.val[law.val]'h.bias_index)))
    (absQ ((witness.lower_bias.val[law.val]'h.bias_index).val.getD (sourceOf h a).val .Zero))
    (absQ witness.lower_rate) (absQ (momentFor h a).duration)

theorem source_eq_iff (h : LawDomain model witness moments law B)
    (a : Fin model.actions.val.length) (s : Fin model.states.val.length) :
    sourceOf h a = s ↔ (model.actions.val[a.val]'a.isLt).from_state = indexOfFin h.states_index s := by
  constructor
  · intro heq
    apply UScalar.eq_of_val_eq
    simpa [sourceOf] using congrArg Fin.val heq
  · intro heq
    apply Fin.ext
    simpa [sourceOf] using congrArg UScalar.val heq

theorem sumPrefix_all {n : Nat} (f : Fin n → ℚ) :
    PolicyCertificate.sumPrefix f n = ∑ a : Fin n, f a := by
  unfold PolicyCertificate.sumPrefix
  rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < n then f ⟨j, hj⟩ else 0) n]
  apply Finset.sum_congr rfl
  intro a _
  exact dite_eq_left a.isLt

theorem real_dot (probabilities bias : alloc.vec.Vec num.Q) (n : Nat)
    (hlen : probabilities.val.length = n) :
    (dot (alloc.vec.Vec.deref probabilities) (alloc.vec.Vec.deref bias) : ℝ) =
      ∑ s : Fin n, (absQ (probabilities.val.getD s.val .Zero) : ℝ) *
        (absQ (bias.val.getD s.val .Zero) : ℝ) := by
  rw [dot_fin (alloc.vec.Vec.deref probabilities) (alloc.vec.Vec.deref bias) n
    (by simpa [alloc.vec.Vec.deref] using hlen)]
  simp [SemArb.World.LinearCertificates.dot, absVector, alloc.vec.Vec.deref]

theorem state_weight_real (h : LawDomain model witness moments law B)
    (state : Fin model.states.val.length) (a : Fin model.actions.val.length) :
    (statePolicyWeight model (alloc.vec.Vec.deref witness.action_probability)
      (indexOfFin h.states_index state) a.val : ℝ) =
      if sourceOf h a = state then policyReal model witness a else 0 := by
  unfold statePolicyWeight
  rw [dite_eq_left a.isLt]
  by_cases hs : sourceOf h a = state
  · have hfrom := (source_eq_iff h a state).mp hs
    simp [hfrom, hs, policyReal, alloc.vec.Vec.deref]
  · have hfrom : (model.actions.val[a.val]'a.isLt).from_state ≠ indexOfFin h.states_index state :=
      fun heq => hs ((source_eq_iff h a state).mpr heq)
    simp [hfrom, hs]

theorem policy_probability (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (information : InformationPolicy model (alloc.vec.Vec.deref witness.action_probability)) :
    World.PolicyCertificate.PolicyProbability (finiteControl h probabilities occupation).source (policyReal model witness) := by
  refine ⟨?_, ?_⟩
  · intro a
    have hnonnegative := information.1 a.val
      (by simp [alloc.vec.Vec.deref, h.policy_length])
    have hq : 0 ≤ absQ (witness.action_probability.val.getD a.val .Zero) := by
      simpa [alloc.vec.Vec.deref] using hnonnegative
    change (0 : ℝ) ≤ (absQ (witness.action_probability.val.getD a.val .Zero) : ℝ)
    exact_mod_cast hq
  · intro state
    have hstate := (information.2 (indexOfFin h.states_index state) (by simp)).1
    have hfin : (∑ a : Fin model.actions.val.length,
        statePolicyWeight model (alloc.vec.Vec.deref witness.action_probability)
          (indexOfFin h.states_index state) a.val) = 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact hstate
    have hreal : (∑ a : Fin model.actions.val.length,
        (statePolicyWeight model (alloc.vec.Vec.deref witness.action_probability)
          (indexOfFin h.states_index state) a.val : ℝ)) = 1 := by exact_mod_cast hfin
    calc
      _ = ∑ a : Fin model.actions.val.length,
          (statePolicyWeight model (alloc.vec.Vec.deref witness.action_probability)
            (indexOfFin h.states_index state) a.val : ℝ) := by
        unfold World.PolicyCertificate.stateActionSum
        apply Finset.sum_congr rfl
        intro a _
        rw [state_weight_real h state a]
        simp [finiteControl]
      _ = 1 := hreal

theorem transition_nonnegative (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R) :
    ∀ a state, 0 ≤ (finiteControl h probabilities occupation).transition a state := by
  intro a state
  have hnonnegative := (facts a).transition_nonnegative state.val
    (by simp [alloc.vec.Vec.deref, (facts a).wf.transition_length])
  have hq : 0 ≤ absQ ((momentFor h a).next_state_probability.val.getD state.val .Zero) := by
    simpa [alloc.vec.Vec.deref] using hnonnegative
  change (0 : ℝ) ≤ (absQ ((momentFor h a).next_state_probability.val.getD state.val .Zero) : ℝ)
  exact_mod_cast hq

theorem transition_probability (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (a : Fin model.actions.val.length) :
    (∀ state, 0 ≤ (finiteControl h probabilities occupation).transition a state) ∧
      (∑ state : Fin model.states.val.length, (finiteControl h probabilities occupation).transition a state) = 1 := by
  refine ⟨transition_nonnegative h probabilities occupation facts a, ?_⟩
  have hsum : (∑ state : Fin model.states.val.length,
      absQ ((momentFor h a).next_state_probability.val.getD state.val .Zero)) = 1 := by
    calc
      _ = ∑ j ∈ Finset.range model.states.val.length,
          absQ ((momentFor h a).next_state_probability.val.getD j .Zero) :=
        Fin.sum_univ_eq_sum_range
          (fun j => absQ ((momentFor h a).next_state_probability.val.getD j .Zero)) _
      _ = 1 := by
        simpa [GrowthLinear.sumPrefix, alloc.vec.Vec.deref, (facts a).wf.transition_length] using
          (facts a).transition_mass
  change (∑ state : Fin model.states.val.length,
    (absQ ((momentFor h a).next_state_probability.val.getD state.val .Zero) : ℝ)) = 1
  exact_mod_cast hsum

theorem transition_from_outcomes (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (a : Fin model.actions.val.length) (state : Fin model.states.val.length) :
    (finiteControl h probabilities occupation).transition a state =
      (transitionPrefix (actionAt model a.val).outcomes (probabilities a)
        (actionAt model a.val).outcomes.val.length state.val : ℝ) := by
  change (absQ ((momentFor h a).next_state_probability.val.getD state.val .Zero) : ℝ) = _
  exact_mod_cast (facts a).transitions state.val state.isLt

theorem duration_from_outcomes (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (a : Fin model.actions.val.length) :
    (finiteControl h probabilities occupation).duration a = (expectedDuration (occupation a) : ℝ) ∧
      0 < (finiteControl h probabilities occupation).duration a := by
  constructor
  · rfl
  · change (0 : ℝ) < (expectedDuration (occupation a) : ℝ)
    rw [← (facts a).duration_eq]
    exact_mod_cast (facts a).duration_positive

theorem lower_action_bound (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (a : Fin model.actions.val.length) :
    (lowerActionExcess h a : ℝ) ≤
      World.PolicyCertificate.actionExcess (finiteControl h probabilities occupation) (lowerBias h) (absQ witness.lower_rate : ℝ) a := by
  unfold lowerActionExcess World.PolicyCertificate.bellmanExcess
  push_cast
  rw [real_dot _ _ _ (facts a).wf.transition_length]
  simp only [World.PolicyCertificate.actionExcess, finiteControl, lowerBias]
  rw [← (facts a).duration_eq]
  linarith [(facts a).gain_lower]

theorem upper_action_bound (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (a : Fin model.actions.val.length) :
    World.PolicyCertificate.actionExcess (finiteControl h probabilities occupation) (upperBias model witness) (absQ witness.upper_rate : ℝ) a ≤
      (actionUpperExcess (model.actions.val[a.val]'a.isLt) (momentFor h a)
        witness.upper_bias witness.upper_rate : ℝ) := by
  unfold actionUpperExcess World.PolicyCertificate.bellmanExcess
  push_cast
  rw [real_dot _ _ _ (facts a).wf.transition_length]
  simp only [World.PolicyCertificate.actionExcess, finiteControl, upperBias, sourceOf]
  rw [← (facts a).duration_eq]
  linarith [(facts a).gain_upper]

theorem lower_term_real (h : LawDomain model witness moments law B)
    (state : Fin model.states.val.length) (a : Fin model.actions.val.length) :
    (lowerTerm h (indexOfFin h.states_index state) a : ℝ) =
      if sourceOf h a = state then policyReal model witness a * (lowerActionExcess h a : ℝ) else 0 := by
  have hip : a.val < witness.action_probability.val.length := by rw [h.policy_length]; exact a.isLt
  by_cases hs : sourceOf h a = state
  · have hfrom := (source_eq_iff h a state).mp hs
    simp only [lowerTerm, actionLowerContribution, hfrom, ↓reduceIte,
      lowerActionExcess, policyReal, momentFor, sourceOf, indexOfFin_val, Rat.cast_mul]
    rw [List.getD_eq_getElem _ _ hip]
  · have hfrom : (model.actions.val[a.val]'a.isLt).from_state ≠ indexOfFin h.states_index state :=
      fun heq => hs ((source_eq_iff h a state).mpr heq)
    simp [lowerTerm, actionLowerContribution, hfrom, hs]

/-- The candidate lower certificate holds in every state, including unvisited classes. -/
theorem candidate_bellman_lower (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (certificate : LawCertificate h)
    (information : InformationPolicy model (alloc.vec.Vec.deref witness.action_probability))
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R) :
    ∀ state, 0 ≤ World.PolicyCertificate.stateActionSum (finiteControl h probabilities occupation).source (policyReal model witness)
      (World.PolicyCertificate.actionExcess (finiteControl h probabilities occupation) (lowerBias h) (absQ witness.lower_rate : ℝ)) state := by
  intro state
  have hchecked := (certificate.2 (indexOfFin h.states_index state) (by simp)).2.1
  rw [sumPrefix_all] at hchecked
  have hreal : (0 : ℝ) ≤ ∑ a : Fin model.actions.val.length,
      (lowerTerm h (indexOfFin h.states_index state) a : ℝ) := by exact_mod_cast hchecked
  apply le_trans hreal
  unfold World.PolicyCertificate.stateActionSum
  apply Finset.sum_le_sum
  intro a _
  rw [lower_term_real h state a]
  by_cases hs : sourceOf h a = state
  · simp only [finiteControl, hs, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (lower_action_bound h probabilities occupation facts a)
      ((policy_probability h probabilities occupation information).1 a)
  · simp [finiteControl, hs]

theorem competitor_bellman_upper (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (upper : UpperInequalities model witness moments)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R) :
    ∀ a, World.PolicyCertificate.actionExcess (finiteControl h probabilities occupation) (upperBias model witness) (absQ witness.upper_rate : ℝ) a ≤ 0 := by
  intro a
  have hup := upper a.val a.isLt (by rw [h.moments_length]; exact a.isLt)
  have hupReal : (actionUpperExcess (model.actions.val[a.val]'a.isLt) (momentFor h a)
      witness.upper_bias witness.upper_rate : ℝ) ≤ 0 := by exact_mod_cast hup
  exact le_trans (upper_action_bound h probabilities occupation facts a) hupReal

theorem finite_horizon_lower (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (certificate : LawCertificate h)
    (information : InformationPolicy model (alloc.vec.Vec.deref witness.action_probability))
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (mass : Nat → Fin model.states.val.length → ℝ) (n : Nat)
    (hinitial : ∀ s, 0 ≤ mass 0 s)
    (hflow : ∀ k, mass (k + 1) = World.PolicyCertificate.nextDistribution
      (finiteControl h probabilities occupation) (mass k) (policyReal model witness)) :
    (absQ witness.lower_rate : ℝ) *
        (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
          (finiteControl h probabilities occupation) (mass k) (policyReal model witness) (finiteControl h probabilities occupation).duration) +
      World.PolicyCertificate.expectedBias (mass 0) (lowerBias h) -
      World.PolicyCertificate.expectedBias (mass n) (lowerBias h) ≤
      ∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
        (finiteControl h probabilities occupation) (mass k) (policyReal model witness) (finiteControl h probabilities occupation).reward := by
  exact World.PolicyCertificate.finite_control_lower (finiteControl h probabilities occupation) (policyReal model witness)
    (lowerBias h) (absQ witness.lower_rate : ℝ) mass n (transition_nonnegative h probabilities occupation facts)
    (policy_probability h probabilities occupation information) hinitial hflow
    (candidate_bellman_lower h probabilities occupation certificate information facts)

theorem finite_horizon_upper (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (upper : UpperInequalities model witness moments)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (policy : Nat → Fin model.actions.val.length → ℝ)
    (mass : Nat → Fin model.states.val.length → ℝ) (n : Nat)
    (hpolicy : ∀ k, World.PolicyCertificate.PolicyProbability (finiteControl h probabilities occupation).source (policy k))
    (hinitial : ∀ s, 0 ≤ mass 0 s)
    (hflow : ∀ k, mass (k + 1) = World.PolicyCertificate.nextDistribution
      (finiteControl h probabilities occupation) (mass k) (policy k)) :
    (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
      (finiteControl h probabilities occupation) (mass k) (policy k) (finiteControl h probabilities occupation).reward) ≤
      (absQ witness.upper_rate : ℝ) *
        (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
          (finiteControl h probabilities occupation) (mass k) (policy k) (finiteControl h probabilities occupation).duration) +
      World.PolicyCertificate.expectedBias (mass 0) (upperBias model witness) -
      World.PolicyCertificate.expectedBias (mass n) (upperBias model witness) := by
  exact World.PolicyCertificate.finite_control_upper (finiteControl h probabilities occupation) policy
    (upperBias model witness) (absQ witness.upper_rate : ℝ) mass n
    (transition_nonnegative h probabilities occupation facts) hpolicy hinitial hflow
    (competitor_bellman_upper h probabilities occupation upper facts)

/-- The finite-horizon gain/time lower bound includes its bias correction. -/
theorem finite_horizon_rate_lower (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (certificate : LawCertificate h)
    (information : InformationPolicy model (alloc.vec.Vec.deref witness.action_probability))
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (mass : Nat → Fin model.states.val.length → ℝ) (n : Nat)
    (hinitial : ∀ s, 0 ≤ mass 0 s)
    (hflow : ∀ k, mass (k + 1) = World.PolicyCertificate.nextDistribution
      (finiteControl h probabilities occupation) (mass k) (policyReal model witness))
    (htime : 0 < ∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
      (finiteControl h probabilities occupation) (mass k) (policyReal model witness) (finiteControl h probabilities occupation).duration) :
    (absQ witness.lower_rate : ℝ) +
      (World.PolicyCertificate.expectedBias (mass 0) (lowerBias h) -
        World.PolicyCertificate.expectedBias (mass n) (lowerBias h)) /
      (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
        (finiteControl h probabilities occupation) (mass k) (policyReal model witness) (finiteControl h probabilities occupation).duration) ≤
      (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
        (finiteControl h probabilities occupation) (mass k) (policyReal model witness) (finiteControl h probabilities occupation).reward) /
      (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
        (finiteControl h probabilities occupation) (mass k) (policyReal model witness) (finiteControl h probabilities occupation).duration) := by
  exact World.PolicyCertificate.time_normalized_lower _ _ _ _ _ htime
    (finite_horizon_lower h probabilities occupation certificate information facts mass n hinitial hflow)

/-- A competing time-varying policy is bounded under the same persistent law, with its bias correction. -/
theorem finite_horizon_rate_upper (h : LawDomain model witness moments law B)
    (probabilities occupation : Fin model.actions.val.length → Slice num.Q)
    (upper : UpperInequalities model witness moments)
    (facts : ∀ a : Fin model.actions.val.length,
      ActionMomentFacts model a.val (probabilities a) (occupation a) (momentFor h a) R)
    (policy : Nat → Fin model.actions.val.length → ℝ)
    (mass : Nat → Fin model.states.val.length → ℝ) (n : Nat)
    (hpolicy : ∀ k, World.PolicyCertificate.PolicyProbability (finiteControl h probabilities occupation).source (policy k))
    (hinitial : ∀ s, 0 ≤ mass 0 s)
    (hflow : ∀ k, mass (k + 1) = World.PolicyCertificate.nextDistribution
      (finiteControl h probabilities occupation) (mass k) (policy k))
    (htime : 0 < ∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
      (finiteControl h probabilities occupation) (mass k) (policy k) (finiteControl h probabilities occupation).duration) :
    (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
      (finiteControl h probabilities occupation) (mass k) (policy k) (finiteControl h probabilities occupation).reward) /
      (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
        (finiteControl h probabilities occupation) (mass k) (policy k) (finiteControl h probabilities occupation).duration) ≤
      (absQ witness.upper_rate : ℝ) +
      (World.PolicyCertificate.expectedBias (mass 0) (upperBias model witness) -
        World.PolicyCertificate.expectedBias (mass n) (upperBias model witness)) /
      (∑ k ∈ Finset.range n, World.PolicyCertificate.expectedAction
        (finiteControl h probabilities occupation) (mass k) (policy k) (finiteControl h probabilities occupation).duration) := by
  exact World.PolicyCertificate.time_normalized_upper _ _ _ _ _ htime
    (finite_horizon_upper h probabilities occupation upper facts policy mass n hpolicy hinitial hflow)

end SemArb.Realization.PolicySemantics
