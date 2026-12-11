import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SemArb.World.PolicyFinite

/-!
# Generalized-moment Bellman certificates on a joint source law

One measure carries the joint source world. Fill, payout, release, and successor-state
coordinates may all depend on that world; no product decomposition is assumed. A finite
collection of moment features constrains the law without discretizing its support.

The statements below are weak-duality implications. They do not construct a feasible law,
prove strong duality, impose a time horizon, or infer integrability from unbounded support.
-/

set_option autoImplicit false

namespace SemArb.World.PolicyMomentDual

open scoped BigOperators
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- An actual joint probability measure, with its governing support and feature moments. -/
structure JointMomentLaw (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments : J → ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  supported : ∀ᵐ world ∂μ, world ∈ support
  integrable : ∀ j, Integrable (features j) μ
  moment_eq : ∀ j, (∫ world, features j world ∂μ) = moments j

def featureCombination (features : J → Ω → ℝ) (dual : J → ℝ) (world : Ω) : ℝ :=
  ∑ j, dual j * features j world

def dualValue (dual moments : J → ℝ) : ℝ := ∑ j, dual j * moments j

theorem feature_combination_integrable (μ : Measure Ω) (features : J → Ω → ℝ) (dual : J → ℝ)
    (hf : ∀ j, Integrable (features j) μ) : Integrable (featureCombination features dual) μ := by
  unfold featureCombination
  exact integrable_finsetSum Finset.univ (fun j _ => (hf j).const_mul (dual j))

theorem feature_combination_integral (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments dual : J → ℝ)
    (law : JointMomentLaw μ support features moments) :
    (∫ world, featureCombination features dual world ∂μ) = dualValue dual moments := by
  unfold featureCombination dualValue
  rw [integral_finsetSum Finset.univ (fun j _ => (law.integrable j).const_mul (dual j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, law.moment_eq j]

/-- A pointwise lower certificate on the original support bounds every admitted joint law. -/
theorem moment_lower (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments dual : J → ℝ) (payoff : Ω → ℝ)
    (law : JointMomentLaw μ support features moments) (hp : Integrable payoff μ)
    (hpoint : ∀ world ∈ support, featureCombination features dual world ≤ payoff world) :
    dualValue dual moments ≤ ∫ world, payoff world ∂μ := by
  rw [← feature_combination_integral μ support features moments dual law]
  apply integral_mono_ae (feature_combination_integrable μ features dual law.integrable) hp
  filter_upwards [law.supported] with world hworld
  exact hpoint world hworld

/-- The upper certificate uses an actual joint law, not separately chosen coordinate moments. -/
theorem moment_upper (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments dual : J → ℝ) (payoff : Ω → ℝ)
    (law : JointMomentLaw μ support features moments) (hp : Integrable payoff μ)
    (hpoint : ∀ world ∈ support, payoff world ≤ featureCombination features dual world) :
    (∫ world, payoff world ∂μ) ≤ dualValue dual moments := by
  rw [← feature_combination_integral μ support features moments dual law]
  apply integral_mono_ae hp (feature_combination_integrable μ features dual law.integrable)
  filter_upwards [law.supported] with world hworld
  exact hpoint world hworld

def bellmanResidual (gain currentBias nextBias elapsed : Ω → ℝ) (rate : ℝ) (world : Ω) : ℝ :=
  gain world + nextBias world - currentBias world - rate * elapsed world

theorem bellman_residual_integrable (μ : Measure Ω)
    (gain currentBias nextBias elapsed : Ω → ℝ) (rate : ℝ)
    (hg : Integrable gain μ) (hc : Integrable currentBias μ)
    (hn : Integrable nextBias μ) (ht : Integrable elapsed μ) :
    Integrable (bellmanResidual gain currentBias nextBias elapsed rate) μ :=
  ((hg.add hn).sub hc).sub (ht.const_mul rate)

theorem bellman_residual_integral (μ : Measure Ω)
    (gain currentBias nextBias elapsed : Ω → ℝ) (rate : ℝ)
    (hg : Integrable gain μ) (hc : Integrable currentBias μ)
    (hn : Integrable nextBias μ) (ht : Integrable elapsed μ) :
    (∫ world, bellmanResidual gain currentBias nextBias elapsed rate world ∂μ) =
      (∫ world, gain world ∂μ) + (∫ world, nextBias world ∂μ) -
      (∫ world, currentBias world ∂μ) - rate * (∫ world, elapsed world ∂μ) := by
  unfold bellmanResidual
  have houter := integral_sub ((hg.add hn).sub hc) (ht.const_mul rate)
  have hinner := integral_sub (hg.add hn) hc
  simp only [Pi.add_apply, Pi.sub_apply] at houter hinner
  rw [houter, hinner, integral_add hg hn, integral_const_mul]

/-- The complete residual is integrated together. Correlated cash and release coordinates
are never multiplied as if they came from independent laws. -/
theorem bellman_lower (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments dual : J → ℝ)
    (gain currentBias nextBias elapsed : Ω → ℝ) (rate : ℝ)
    (law : JointMomentLaw μ support features moments)
    (hg : Integrable gain μ) (hc : Integrable currentBias μ)
    (hn : Integrable nextBias μ) (ht : Integrable elapsed μ)
    (hpoint : ∀ world ∈ support,
      0 ≤ bellmanResidual gain currentBias nextBias elapsed rate world -
        featureCombination features dual world)
    (hdual : 0 ≤ dualValue dual moments) :
    rate * (∫ world, elapsed world ∂μ) + (∫ world, currentBias world ∂μ) -
      (∫ world, nextBias world ∂μ) ≤ ∫ world, gain world ∂μ := by
  have h := moment_lower μ support features moments dual
    (bellmanResidual gain currentBias nextBias elapsed rate) law
    (bellman_residual_integrable μ gain currentBias nextBias elapsed rate hg hc hn ht)
    (fun world hw => sub_nonneg.mp (hpoint world hw))
  rw [bellman_residual_integral μ gain currentBias nextBias elapsed rate hg hc hn ht] at h
  linarith

theorem bellman_upper (μ : Measure Ω) (support : Set Ω)
    (features : J → Ω → ℝ) (moments dual : J → ℝ)
    (gain currentBias nextBias elapsed : Ω → ℝ) (rate : ℝ)
    (law : JointMomentLaw μ support features moments)
    (hg : Integrable gain μ) (hc : Integrable currentBias μ)
    (hn : Integrable nextBias μ) (ht : Integrable elapsed μ)
    (hpoint : ∀ world ∈ support,
      bellmanResidual gain currentBias nextBias elapsed rate world -
        featureCombination features dual world ≤ 0)
    (hdual : dualValue dual moments ≤ 0) :
    (∫ world, gain world ∂μ) ≤ rate * (∫ world, elapsed world ∂μ) +
      (∫ world, currentBias world ∂μ) - (∫ world, nextBias world ∂μ) := by
  have h := moment_upper μ support features moments dual
    (bellmanResidual gain currentBias nextBias elapsed rate) law
    (bellman_residual_integrable μ gain currentBias nextBias elapsed rate hg hc hn ht)
    (fun world hw => sub_nonpos.mp (hpoint world hw))
  rw [bellman_residual_integral μ gain currentBias nextBias elapsed rate hg hc hn ht] at h
  linarith

omit [MeasurableSpace Ω] in
/-- A proof cover discharges a pointwise inequality on the original support. Its members
are proof domains; this lemma does not identify any two source states. -/
theorem pointwise_of_cover {I : Type*} (support : Set Ω) (regions : I → Set Ω) (residual : Ω → ℝ)
    (hcover : ∀ world ∈ support, ∃ i, world ∈ regions i)
    (hregions : ∀ i world, world ∈ support → world ∈ regions i → 0 ≤ residual world) :
    ∀ world ∈ support, 0 ≤ residual world := by
  intro world hw
  obtain ⟨i, hi⟩ := hcover world hw
  exact hregions i world hw hi

/-- One fixed joint measure is used for all contexts, including every competing action. -/
theorem common_law_upper {C : Type*} (μ : Measure Ω) (support : Set Ω)
    (features : C → J → Ω → ℝ) (moments dual : C → J → ℝ) (payoff : C → Ω → ℝ)
    (laws : ∀ context, JointMomentLaw μ support (features context) (moments context))
    (hp : ∀ context, Integrable (payoff context) μ)
    (hpoint : ∀ context world, world ∈ support →
      payoff context world ≤ featureCombination (features context) (dual context) world) :
    ∀ context, (∫ world, payoff context world ∂μ) ≤ dualValue (dual context) (moments context) := by
  intro context
  exact moment_upper μ support (features context) (moments context) (dual context) (payoff context)
    (laws context) (hp context) (hpoint context)

/-- The source law is fixed over the entire trajectory. The horizon is arbitrary; the
initial/final bias correction remains in the conclusion. -/
theorem finite_horizon_lower (μ : Measure Ω) (support : Set Ω)
    (features : Nat → J → Ω → ℝ) (moments dual : Nat → J → ℝ)
    (gain bias elapsed : Nat → Ω → ℝ) (rate : ℝ) (n : Nat)
    (laws : ∀ k, JointMomentLaw μ support (features k) (moments k))
    (hg : ∀ k, Integrable (gain k) μ) (hb : ∀ k, Integrable (bias k) μ)
    (ht : ∀ k, Integrable (elapsed k) μ)
    (hpoint : ∀ k, k < n → ∀ world ∈ support,
      0 ≤ bellmanResidual (gain k) (bias k) (bias (k + 1)) (elapsed k) rate world -
        featureCombination (features k) (dual k) world)
    (hdual : ∀ k, k < n → 0 ≤ dualValue (dual k) (moments k)) :
    rate * (∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) +
      (∫ world, bias 0 world ∂μ) - (∫ world, bias n world ∂μ) ≤
      ∑ k ∈ Finset.range n, ∫ world, gain k world ∂μ := by
  apply PolicyCertificate.finite_horizon_lower
    (fun k => ∫ world, gain k world ∂μ) (fun k => ∫ world, elapsed k world ∂μ)
    (fun k => ∫ world, bias k world ∂μ) rate n
  intro k hk
  have h := bellman_lower μ support (features k) (moments k) (dual k)
    (gain k) (bias k) (bias (k + 1)) (elapsed k) rate (laws k)
    (hg k) (hb k) (hb (k + 1)) (ht k) (hpoint k hk) (hdual k hk)
  linarith

theorem finite_horizon_upper (μ : Measure Ω) (support : Set Ω)
    (features : Nat → J → Ω → ℝ) (moments dual : Nat → J → ℝ)
    (gain bias elapsed : Nat → Ω → ℝ) (rate : ℝ) (n : Nat)
    (laws : ∀ k, JointMomentLaw μ support (features k) (moments k))
    (hg : ∀ k, Integrable (gain k) μ) (hb : ∀ k, Integrable (bias k) μ)
    (ht : ∀ k, Integrable (elapsed k) μ)
    (hpoint : ∀ k, k < n → ∀ world ∈ support,
      bellmanResidual (gain k) (bias k) (bias (k + 1)) (elapsed k) rate world -
        featureCombination (features k) (dual k) world ≤ 0)
    (hdual : ∀ k, k < n → dualValue (dual k) (moments k) ≤ 0) :
    (∑ k ∈ Finset.range n, ∫ world, gain k world ∂μ) ≤
      rate * (∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) +
      (∫ world, bias 0 world ∂μ) - (∫ world, bias n world ∂μ) := by
  apply PolicyCertificate.finite_horizon_upper
    (fun k => ∫ world, gain k world ∂μ) (fun k => ∫ world, elapsed k world ∂μ)
    (fun k => ∫ world, bias k world ∂μ) rate n
  intro k hk
  have h := bellman_upper μ support (features k) (moments k) (dual k)
    (gain k) (bias k) (bias (k + 1)) (elapsed k) rate (laws k)
    (hg k) (hb k) (hb (k + 1)) (ht k) (hpoint k hk) (hdual k hk)
  linarith

/-- Rate normalization uses actual expected elapsed time and keeps the bias correction. -/
theorem finite_horizon_rate_lower (μ : Measure Ω) (support : Set Ω)
    (features : Nat → J → Ω → ℝ) (moments dual : Nat → J → ℝ)
    (gain bias elapsed : Nat → Ω → ℝ) (rate : ℝ) (n : Nat)
    (laws : ∀ k, JointMomentLaw μ support (features k) (moments k))
    (hg : ∀ k, Integrable (gain k) μ) (hb : ∀ k, Integrable (bias k) μ)
    (ht : ∀ k, Integrable (elapsed k) μ)
    (hpoint : ∀ k, k < n → ∀ world ∈ support,
      0 ≤ bellmanResidual (gain k) (bias k) (bias (k + 1)) (elapsed k) rate world -
        featureCombination (features k) (dual k) world)
    (hdual : ∀ k, k < n → 0 ≤ dualValue (dual k) (moments k))
    (htime : 0 < ∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) :
    rate + ((∫ world, bias 0 world ∂μ) - (∫ world, bias n world ∂μ)) /
        (∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) ≤
      (∑ k ∈ Finset.range n, ∫ world, gain k world ∂μ) /
        (∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) := by
  exact PolicyCertificate.time_normalized_lower _ _ _ _ _ htime
    (finite_horizon_lower μ support features moments dual gain bias elapsed rate n laws hg hb ht hpoint hdual)

theorem finite_horizon_rate_upper (μ : Measure Ω) (support : Set Ω)
    (features : Nat → J → Ω → ℝ) (moments dual : Nat → J → ℝ)
    (gain bias elapsed : Nat → Ω → ℝ) (rate : ℝ) (n : Nat)
    (laws : ∀ k, JointMomentLaw μ support (features k) (moments k))
    (hg : ∀ k, Integrable (gain k) μ) (hb : ∀ k, Integrable (bias k) μ)
    (ht : ∀ k, Integrable (elapsed k) μ)
    (hpoint : ∀ k, k < n → ∀ world ∈ support,
      bellmanResidual (gain k) (bias k) (bias (k + 1)) (elapsed k) rate world -
        featureCombination (features k) (dual k) world ≤ 0)
    (hdual : ∀ k, k < n → dualValue (dual k) (moments k) ≤ 0)
    (htime : 0 < ∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) :
    (∑ k ∈ Finset.range n, ∫ world, gain k world ∂μ) /
        (∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) ≤
      rate + ((∫ world, bias 0 world ∂μ) - (∫ world, bias n world ∂μ)) /
        (∑ k ∈ Finset.range n, ∫ world, elapsed k world ∂μ) := by
  exact PolicyCertificate.time_normalized_upper _ _ _ _ _ htime
    (finite_horizon_upper μ support features moments dual gain bias elapsed rate n laws hg hb ht hpoint hdual)

end SemArb.World.PolicyMomentDual
