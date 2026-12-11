import SemArb.EndogenousGrowth
import SemArb.World.LogGrowthBounds

/-! # Time-normalized policy certificates
The same information-measurable policy is evaluated under each whole joint law. Lower
Bellman inequalities hold in every state; stationary occupancy alone cannot establish
an initial-state guarantee. The existing semi-Markov weak-duality theorem is reused.
-/

set_option autoImplicit false

namespace SemArb.World.PolicyCertificate
open scoped BigOperators

def bellmanExcess (gain nextBias currentBias rate duration : ℚ) : ℚ :=
  gain + nextBias - currentBias - rate * duration

theorem bellmanExcess_nonpos_iff (gain nextBias currentBias rate duration : ℚ) :
    bellmanExcess gain nextBias currentBias rate duration ≤ 0 ↔
      gain + nextBias - currentBias ≤ rate * duration := by
  unfold bellmanExcess
  constructor <;> intro h <;> linarith

theorem bellmanExcess_nonneg_iff (gain nextBias currentBias rate duration : ℚ) :
    0 ≤ bellmanExcess gain nextBias currentBias rate duration ↔
      rate * duration ≤ gain + nextBias - currentBias := by
  unfold bellmanExcess
  constructor <;> intro h <;> linarith

def flowContribution (occupancy probability : ℚ) (outgoing : Bool) : ℚ :=
  (if outgoing then occupancy else 0) - occupancy * probability

theorem normalized_successor (closing successor wealth successorWealth : ℚ)
    (hw : 0 < wealth) (hs : 0 < successorWealth)
    (hbinding : closing * successorWealth = successor * wealth) :
    closing / wealth = successor / successorWealth := by
  exact (div_eq_div_iff (ne_of_gt hw) (ne_of_gt hs)).2 hbinding

section StationaryPolicy
variable {S A : Type*} [Fintype S] [Fintype A]

def PolicyCompatible (μ policy : S → A → ℝ) : Prop :=
  ∀ s a, μ s a = (∑ b : A, μ s b) * policy s a

def PolicyLower (M : SemArb.SemiMarkovModel S A) (policy : S → A → ℝ)
    (lower : S → A → ℝ) (rate : ℝ) (bias : S → ℝ) : Prop :=
  ∀ s, rate * (∑ a : A, policy s a * M.τ s a) ≤
    ∑ a : A, policy s a *
      (lower s a + (∑ next : S, M.P s a next * bias next) - bias s)

private theorem coupled_sum (μ policy : S → A → ℝ) (h : PolicyCompatible μ policy)
    (f : S → A → ℝ) :
    (∑ s : S, (∑ b : A, μ s b) * (∑ a : A, policy s a * f s a)) =
      ∑ s : S, ∑ a : A, μ s a * f s a := by
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc, ← h s a]

/-- Every occupancy of the same policy satisfies its all-state lower certificate. -/
theorem common_policy_lower
    (M : SemArb.SemiMarkovModel S A) (μ policy : S → A → ℝ)
    (lower : S → A → ℝ) (rate : ℝ) (bias : S → ℝ)
    (hocc : SemArb.IsStationaryOccupancy M μ)
    (hpolicy : PolicyCompatible μ policy)
    (hgain : ∀ s a, lower s a ≤ M.g s a)
    (hlower : PolicyLower M policy lower rate bias) :
    rate ≤ ∑ s : S, ∑ a : A, μ s a * M.g s a := by
  have hmass : ∀ s, 0 ≤ ∑ a : A, μ s a :=
    fun s => Finset.sum_nonneg fun a _ => hocc.1 s a
  have hweighted := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hlower s) (hmass s))
  have htime : (∑ s : S, (∑ b : A, μ s b) *
      (rate * ∑ a : A, policy s a * M.τ s a)) = rate := by
    calc
      _ = rate * (∑ s : S, (∑ b : A, μ s b) *
          (∑ a : A, policy s a * M.τ s a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = rate * (∑ s : S, ∑ a : A, μ s a * M.τ s a) := by
        rw [coupled_sum μ policy hpolicy]
      _ = rate := by rw [hocc.2.2, mul_one]
  rw [htime, coupled_sum μ policy hpolicy] at hweighted
  have hdrift := SemArb.occupancy_bias_drift_zero M μ hocc.2.1 bias
  have hsplit : (∑ s : S, ∑ a : A, μ s a *
      (lower s a + (∑ next : S, M.P s a next * bias next) - bias s)) =
      (∑ s : S, ∑ a : A, μ s a * lower s a) +
      (∑ s : S, ∑ a : A, μ s a * ((∑ next : S, M.P s a next * bias next) - bias s)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsplit, hdrift, add_zero] at hweighted
  exact le_trans hweighted (Finset.sum_le_sum fun s _ =>
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hgain s a) (hocc.1 s a))

theorem upper_from_enclosures
    (M : SemArb.SemiMarkovModel S A) (μ : S → A → ℝ)
    (upper : S → A → ℝ) (rate : ℝ) (bias : S → ℝ)
    (hocc : SemArb.IsStationaryOccupancy M μ)
    (hgain : ∀ s a, M.g s a ≤ upper s a)
    (hupper : ∀ s a, upper s a + (∑ next : S, M.P s a next * bias next) - bias s ≤ rate * M.τ s a) :
    (∑ s : S, ∑ a : A, μ s a * M.g s a) ≤ rate := by
  apply SemArb.semi_markov_weak_duality M μ rate bias hocc
  intro s a
  have h := hupper s a
  have hg := hgain s a
  linarith

/-- A closed finite model of actual native balances cannot compound a transient cash
change indefinitely. When gain is the change in its state wealth potential, stationary
log growth is exactly zero. Wealth-indexed states therefore do not reinterpret a fixed
cash fee or a one-time receipt as a scale-invariant recurring opportunity. -/
theorem native_state_growth_zero
    (M : SemArb.SemiMarkovModel S A) (μ : S → A → ℝ) (logWealth : S → ℝ)
    (hocc : SemArb.IsStationaryOccupancy M μ)
    (hgain : ∀ s a, M.g s a = (∑ next : S, M.P s a next * logWealth next) - logWealth s) :
    (∑ s : S, ∑ a : A, μ s a * M.g s a) = 0 := by
  calc
    _ = ∑ s : S, ∑ a : A, μ s a *
        ((∑ next : S, M.P s a next * logWealth next) - logWealth s) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      rw [hgain s a]
    _ = 0 := SemArb.occupancy_bias_drift_zero M μ hocc.2.1 logWealth

end StationaryPolicy

theorem whole_law_upper {Θ : Type*} (family : Set Θ) (adverse : Θ) (hmember : adverse ∈ family)
    (value : Θ → ℝ) (guarantee upper : ℝ)
    (hguarantee : ∀ θ ∈ family, guarantee ≤ value θ)
    (hupper : value adverse ≤ upper) : guarantee ≤ upper :=
  le_trans (hguarantee adverse hmember) hupper

theorem finite_horizon_upper (gain duration bias : ℕ → ℝ) (rate : ℝ) (n : ℕ)
    (hstep : ∀ k < n, gain k + bias (k + 1) - bias k ≤ rate * duration k) :
    (∑ k ∈ Finset.range n, gain k) ≤
      rate * (∑ k ∈ Finset.range n, duration k) + bias 0 - bias n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun k hk => hstep k (by omega))
    have hs := hstep n (by omega)
    simp only [Finset.sum_range_succ] at *
    nlinarith

theorem finite_horizon_lower (gain duration bias : ℕ → ℝ) (rate : ℝ) (n : ℕ)
    (hstep : ∀ k < n, rate * duration k ≤ gain k + bias (k + 1) - bias k) :
    rate * (∑ k ∈ Finset.range n, duration k) + bias 0 - bias n ≤
      ∑ k ∈ Finset.range n, gain k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun k hk => hstep k (by omega))
    have hs := hstep n (by omega)
    simp only [Finset.sum_range_succ] at *
    nlinarith

end SemArb.World.PolicyCertificate
