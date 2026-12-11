import SemArb.World.PolicyCertificate

set_option autoImplicit false

namespace SemArb.World.PolicyCertificate
open scoped BigOperators

section FiniteActions
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Each offered action has one source state. A law fixes its complete transition and
reward row; it is held fixed when this control model is iterated. -/
structure FiniteControl (S A : Type*) where
  source : A → S
  transition : A → S → ℝ
  reward : A → ℝ
  duration : A → ℝ

def stateActionSum (source : A → S) (policy : A → ℝ) (f : A → ℝ) (s : S) : ℝ :=
  ∑ a : A, if source a = s then policy a * f a else 0

def PolicyProbability (source : A → S) (policy : A → ℝ) : Prop :=
  (∀ a, 0 ≤ policy a) ∧ ∀ s, stateActionSum source policy (fun _ => 1) s = 1

def nextDistribution (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ) : S → ℝ :=
  fun next => ∑ a : A, mass (M.source a) * policy a * M.transition a next

def expectedAction (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ)
    (f : A → ℝ) : ℝ := ∑ a : A, mass (M.source a) * policy a * f a

def expectedBias (mass bias : S → ℝ) : ℝ := ∑ s : S, mass s * bias s

def actionExcess (M : FiniteControl S A) (bias : S → ℝ) (rate : ℝ) (a : A) : ℝ :=
  M.reward a + (∑ s : S, M.transition a s * bias s) - bias (M.source a) - rate * M.duration a

theorem group_by_source (source : A → S) (policy f : A → ℝ) (mass : S → ℝ) :
    (∑ s : S, mass s * stateActionSum source policy f s) =
      ∑ a : A, mass (source a) * policy a * f a := by
  unfold stateActionSum
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_assoc]

theorem source_bias (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ)
    (hpolicy : PolicyProbability M.source policy) (bias : S → ℝ) :
    expectedAction M mass policy (fun a => bias (M.source a)) = expectedBias mass bias := by
  rw [expectedAction, ← group_by_source]
  apply Finset.sum_congr rfl
  intro s _
  have hs : stateActionSum M.source policy (fun a => bias (M.source a)) s = bias s := by
    calc
      _ = stateActionSum M.source policy (fun _ => 1) s * bias s := by
        unfold stateActionSum
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : M.source a = s <;> simp [ha]
      _ = bias s := by rw [hpolicy.2 s, one_mul]
  rw [hs]

omit [DecidableEq S] in
theorem next_bias (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ) (bias : S → ℝ) :
    expectedAction M mass policy (fun a => ∑ s : S, M.transition a s * bias s) =
      expectedBias (nextDistribution M mass policy) bias := by
  unfold expectedAction expectedBias nextDistribution
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expected_excess (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ)
    (hpolicy : PolicyProbability M.source policy) (bias : S → ℝ) (rate : ℝ) :
    expectedAction M mass policy (actionExcess M bias rate) =
      expectedAction M mass policy M.reward + expectedBias (nextDistribution M mass policy) bias -
        expectedBias mass bias - rate * expectedAction M mass policy M.duration := by
  have hsplit : expectedAction M mass policy (actionExcess M bias rate) =
      expectedAction M mass policy M.reward +
        expectedAction M mass policy (fun a => ∑ s : S, M.transition a s * bias s) -
        expectedAction M mass policy (fun a => bias (M.source a)) -
        rate * expectedAction M mass policy M.duration := by
    unfold expectedAction actionExcess
    simp_rw [mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsplit, next_bias, source_bias M mass policy hpolicy]

theorem candidate_step_lower (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ)
    (hpolicy : PolicyProbability M.source policy) (hmass : ∀ s, 0 ≤ mass s)
    (bias : S → ℝ) (rate : ℝ)
    (hlower : ∀ s, 0 ≤ stateActionSum M.source policy (actionExcess M bias rate) s) :
    rate * expectedAction M mass policy M.duration + expectedBias mass bias -
      expectedBias (nextDistribution M mass policy) bias ≤ expectedAction M mass policy M.reward := by
  have h := Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => mul_nonneg (hmass s) (hlower s))
  rw [group_by_source, ← expectedAction, expected_excess M mass policy hpolicy bias rate] at h
  linarith

theorem competitor_step_upper (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ)
    (hpolicy : PolicyProbability M.source policy) (hmass : ∀ s, 0 ≤ mass s)
    (bias : S → ℝ) (rate : ℝ) (hupper : ∀ a, actionExcess M bias rate a ≤ 0) :
    expectedAction M mass policy M.reward ≤ rate * expectedAction M mass policy M.duration +
      expectedBias mass bias - expectedBias (nextDistribution M mass policy) bias := by
  have h : expectedAction M mass policy (actionExcess M bias rate) ≤ 0 :=
    Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hmass (M.source a)) (hpolicy.1 a)) (hupper a)
  rw [expected_excess M mass policy hpolicy bias rate] at h
  linarith

omit [Fintype S] [DecidableEq S] in
theorem nextDistribution_nonnegative (M : FiniteControl S A) (mass : S → ℝ) (policy : A → ℝ)
    (htransition : ∀ a s, 0 ≤ M.transition a s) (hmass : ∀ s, 0 ≤ mass s)
    (hpolicy : ∀ a, 0 ≤ policy a) : ∀ s, 0 ≤ nextDistribution M mass policy s :=
  fun s => Finset.sum_nonneg fun a _ => mul_nonneg
    (mul_nonneg (hmass (M.source a)) (hpolicy a)) (htransition a s)

/-- The lower certificate applies from every initial distribution. No occupancy of a
profitable disconnected class can supply this all-state premise. -/
theorem finite_control_lower (M : FiniteControl S A) (policy : A → ℝ) (bias : S → ℝ)
    (rate : ℝ) (mass : ℕ → S → ℝ) (n : Nat)
    (htransition : ∀ a s, 0 ≤ M.transition a s)
    (hpolicy : PolicyProbability M.source policy) (hinitial : ∀ s, 0 ≤ mass 0 s)
    (hflow : ∀ k, mass (k + 1) = nextDistribution M (mass k) policy)
    (hlower : ∀ s, 0 ≤ stateActionSum M.source policy (actionExcess M bias rate) s) :
    rate * (∑ k ∈ Finset.range n, expectedAction M (mass k) policy M.duration) +
      expectedBias (mass 0) bias - expectedBias (mass n) bias ≤
      ∑ k ∈ Finset.range n, expectedAction M (mass k) policy M.reward := by
  have hmass : ∀ k s, 0 ≤ mass k s := by
    intro k
    induction k with
    | zero => exact hinitial
    | succ k ih => rw [hflow k]; exact nextDistribution_nonnegative M (mass k) policy htransition ih hpolicy.1
  apply finite_horizon_lower
    (fun k => expectedAction M (mass k) policy M.reward)
    (fun k => expectedAction M (mass k) policy M.duration)
    (fun k => expectedBias (mass k) bias) rate n
  intro k _
  have h := candidate_step_lower M (mass k) policy hpolicy (hmass k) bias rate hlower
  rw [← hflow k] at h
  linarith

/-- The upper certificate covers each time-varying competitor policy under one fixed
joint law. Its policy may change with time; its transition law cannot switch after
an outcome. State sufficiency is the compiler's declared model obligation. -/
theorem finite_control_upper (M : FiniteControl S A) (policy : ℕ → A → ℝ) (bias : S → ℝ)
    (rate : ℝ) (mass : ℕ → S → ℝ) (n : Nat)
    (htransition : ∀ a s, 0 ≤ M.transition a s)
    (hpolicy : ∀ k, PolicyProbability M.source (policy k)) (hinitial : ∀ s, 0 ≤ mass 0 s)
    (hflow : ∀ k, mass (k + 1) = nextDistribution M (mass k) (policy k))
    (hupper : ∀ a, actionExcess M bias rate a ≤ 0) :
    (∑ k ∈ Finset.range n, expectedAction M (mass k) (policy k) M.reward) ≤
      rate * (∑ k ∈ Finset.range n, expectedAction M (mass k) (policy k) M.duration) +
      expectedBias (mass 0) bias - expectedBias (mass n) bias := by
  have hmass : ∀ k s, 0 ≤ mass k s := by
    intro k
    induction k with
    | zero => exact hinitial
    | succ k ih => rw [hflow k]; exact nextDistribution_nonnegative M (mass k) (policy k) htransition ih (hpolicy k).1
  apply finite_horizon_upper
    (fun k => expectedAction M (mass k) (policy k) M.reward)
    (fun k => expectedAction M (mass k) (policy k) M.duration)
    (fun k => expectedBias (mass k) bias) rate n
  intro k _
  have h := competitor_step_upper M (mass k) (policy k) (hpolicy k) (hmass k) bias rate hupper
  rw [← hflow k] at h
  linarith

end FiniteActions

/-- A finite-horizon rate statement retains the initial/final bias correction. -/
theorem time_normalized_lower (rate time gain initialBias finalBias : ℝ)
    (htime : 0 < time) (hbound : rate * time + initialBias - finalBias ≤ gain) :
    rate + (initialBias - finalBias) / time ≤ gain / time := by
  apply (le_div_iff₀ htime).2
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt htime)]
  linarith

theorem time_normalized_upper (rate time gain initialBias finalBias : ℝ)
    (htime : 0 < time) (hbound : gain ≤ rate * time + initialBias - finalBias) :
    gain / time ≤ rate + (initialBias - finalBias) / time := by
  apply (div_le_iff₀ htime).2
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt htime)]
  linarith

end SemArb.World.PolicyCertificate
