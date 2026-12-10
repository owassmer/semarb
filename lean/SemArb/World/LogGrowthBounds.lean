module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

public section

/-!
# Exact rational certificates for joint portfolio log growth

The nonlinear objective is evaluated through rational intervals. The center and radius below
use the atanh series at `(x - 1) / (x + 1)` and are finite rational expressions for rational
`x > 0`. Their correctness theorem refers to the real logarithm; an execution kernel needs
only rational arithmetic to check a submitted interval.

Joint outcome laws remain joint throughout. Terminal wealth includes all cash charges before
taking the logarithm. Continuation utility, when used, is a separate additive quantity already in
log-wealth units. None of these results identifies expected profit with compound growth.
-/

set_option autoImplicit false

namespace SemArb.World

open scoped BigOperators

/-- The finite odd-power series for `log x`, evaluated entirely in rational arithmetic. -/
def logSeriesCenter (x : ℚ) (n : ℕ) : ℚ :=
  let z := (x - 1) / (x + 1)
  2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1)

/-- A rational upper bound for the absolute truncation error. -/
def logSeriesRadius (x : ℚ) (n : ℕ) : ℚ :=
  let z := (x - 1) / (x + 1)
  2 * |z| ^ (2 * n + 1) / (1 - z ^ 2)

/-- A rational enclosure of the real logarithm, valid on both sides of one. -/
theorem logSeries_encloses (x : ℚ) (hx : 0 < x) (n : ℕ) :
    ((logSeriesCenter x n - logSeriesRadius x n : ℚ) : ℝ) ≤ Real.log (x : ℝ) ∧
    Real.log (x : ℝ) ≤ ((logSeriesCenter x n + logSeriesRadius x n : ℚ) : ℝ) := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  let z : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hden : 0 < (x : ℝ) + 1 := by linarith
  have hz : |z| < 1 := by
    rw [abs_lt]
    constructor
    · dsimp [z]
      rw [lt_div_iff₀ hden]
      linarith
    · dsimp [z]
      rw [div_lt_iff₀ hden]
      linarith
  have hid : (1 + z) / (1 - z) = (x : ℝ) := by
    dsimp [z]
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le hz n
  rw [hid] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  unfold logSeriesCenter logSeriesRadius
  push_cast
  change 2 * (∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) -
      2 * |z| ^ (2 * n + 1) / (1 - z ^ 2) ≤ Real.log (x : ℝ) ∧
    Real.log (x : ℝ) ≤ 2 * (∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
      2 * |z| ^ (2 * n + 1) / (1 - z ^ 2)
  simp only [mul_div_assoc]
  constructor <;> linarith

/-- Lower endpoint submitted to an exact verifier. -/
def logLower (x : ℚ) (n : ℕ) : ℚ := logSeriesCenter x n - logSeriesRadius x n

/-- Upper endpoint submitted to an exact verifier. -/
def logUpper (x : ℚ) (n : ℕ) : ℚ := logSeriesCenter x n + logSeriesRadius x n

/-- Any rational outward widening of a computed interval remains sound. -/
theorem log_enclosure_of_rational_checks (x lower upper : ℚ) (hx : 0 < x) (n : ℕ)
    (hl : lower ≤ logLower x n) (hu : logUpper x n ≤ upper) :
    (lower : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (upper : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logSeries_encloses x hx n
  exact ⟨le_trans (by exact_mod_cast hl) hlo, le_trans hhi (by exact_mod_cast hu)⟩

/-- Positive wealth after all cash charges, normalized by the starting bankroll. -/
def wealthFactor (bankroll pnl cost : ℚ) : ℚ := (bankroll + pnl - cost) / bankroll

/-- Strictly positive after-cost terminal wealth is the domain on which log growth is evaluated. -/
theorem wealthFactor_pos (bankroll pnl cost : ℚ)
    (hbankroll : 0 < bankroll) (hsolvent : 0 < bankroll + pnl - cost) :
    0 < wealthFactor bankroll pnl cost := div_pos hsolvent hbankroll

/-- A cash cost belongs once in wealth. Successor continuation is additive in log-wealth units. -/
noncomputable def jointLogUtility {Ω : Type*} [Fintype Ω]
    (law wealth continuation : Ω → ℚ) : ℝ :=
  ∑ w, (law w : ℝ) * (Real.log (wealth w : ℝ) + (continuation w : ℝ))

/-- Exact finite rational lower bound, with an independently chosen series order per outcome. -/
def jointLogLower {Ω : Type*} [Fintype Ω]
    (law wealth continuation : Ω → ℚ) (n : Ω → ℕ) : ℚ :=
  ∑ w, law w * (logLower (wealth w) (n w) + continuation w)

/-- Exact finite rational upper bound. -/
def jointLogUpper {Ω : Type*} [Fintype Ω]
    (law wealth continuation : Ω → ℚ) (n : Ω → ℕ) : ℚ :=
  ∑ w, law w * (logUpper (wealth w) (n w) + continuation w)

/-- Lifting log intervals uses a whole joint law; no marginal product is introduced. -/
theorem jointLog_encloses {Ω : Type*} [Fintype Ω]
    (law wealth continuation : Ω → ℚ) (n : Ω → ℕ)
    (hlaw : ∀ w, 0 ≤ law w) (hwealth : ∀ w, 0 < wealth w) :
    (jointLogLower law wealth continuation n : ℝ) ≤ jointLogUtility law wealth continuation ∧
    jointLogUtility law wealth continuation ≤ (jointLogUpper law wealth continuation n : ℝ) := by
  unfold jointLogLower jointLogUpper jointLogUtility
  push_cast
  constructor
  · apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left
    · have h := (logSeries_encloses (wealth w) (hwealth w) (n w)).1
      change ((logSeriesCenter (wealth w) (n w) - logSeriesRadius (wealth w) (n w) : ℚ) : ℝ) + _ ≤ _
      linarith
    · exact_mod_cast hlaw w
  · apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left
    · have h := (logSeries_encloses (wealth w) (hwealth w) (n w)).2
      change _ ≤ ((logSeriesCenter (wealth w) (n w) + logSeriesRadius (wealth w) (n w) : ℚ) : ℝ) + _
      linarith
    · exact_mod_cast hlaw w

/-- The interval width is an exact weighted sum of local widths. -/
theorem jointLog_width {Ω : Type*} [Fintype Ω]
    (law wealth continuation : Ω → ℚ) (n : Ω → ℕ) :
    jointLogUpper law wealth continuation n - jointLogLower law wealth continuation n =
      2 * ∑ w, law w * logSeriesRadius (wealth w) (n w) := by
  unfold jointLogUpper jointLogLower logUpper logLower
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Each added series term contracts the error radius by an explicitly rational factor. -/
theorem logSeriesRadius_step (x : ℚ) (n : ℕ) :
    logSeriesRadius x (n + 1) = logSeriesRadius x n * ((x - 1) / (x + 1)) ^ 2 := by
  dsimp only [logSeriesRadius]
  have he : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
  rw [he, pow_add, sq_abs]
  ring

/-- The explicit geometric expression permits a rational verifier to select any precision. -/
theorem logSeriesRadius_geometric (x : ℚ) (n : ℕ) :
    logSeriesRadius x n =
      (2 * |(x - 1) / (x + 1)| / (1 - ((x - 1) / (x + 1)) ^ 2)) *
        (((x - 1) / (x + 1)) ^ 2) ^ n := by
  dsimp only [logSeriesRadius]
  rw [pow_succ, pow_mul, sq_abs]
  ring

/-- The series argument is strictly inside its convergence interval for every positive wealth. -/
theorem logSeries_argument (x : ℚ) (hx : 0 < x) :
    |(x - 1) / (x + 1)| < 1 := by
  have hden : 0 < x + 1 := by linarith
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ hden]
    linarith
  · rw [div_lt_iff₀ hden]
    linarith

/-- The radius tends to zero for every strictly positive rational wealth factor. -/
theorem logSeriesRadius_tendsto_zero (x : ℚ) (hx : 0 < x) :
    Filter.Tendsto (logSeriesRadius x) Filter.atTop (nhds 0) := by
  let z : ℚ := (x - 1) / (x + 1)
  have hz : z ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one z).mpr (logSeries_argument x hx)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg z) hz
  have hc := Filter.Tendsto.const_mul (2 * |z| / (1 - z ^ 2)) hp
  change Filter.Tendsto (fun n => logSeriesRadius x n) Filter.atTop (nhds 0)
  simp_rw [logSeriesRadius_geometric]
  simpa only [mul_zero, z] using hc

/-- Every positive requested rational tolerance is eventually achieved. -/
theorem log_enclosure_arbitrary_precision (x epsilon : ℚ) (hx : 0 < x) (he : 0 < epsilon) :
    ∃ n : ℕ, logUpper x n - logLower x n < epsilon := by
  have ht := logSeriesRadius_tendsto_zero x hx
  obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually_lt_const (show 0 < epsilon / 2 by linarith) ht).exists
  refine ⟨n, ?_⟩
  unfold logUpper logLower
  linarith

/-- Dyadic range reduction bounds the contraction factor by `1/9`. -/
theorem logSeries_dyadic_contraction (x : ℚ) (hx : 1 ≤ x) (hx2 : x ≤ 2) :
    0 ≤ ((x - 1) / (x + 1)) ^ 2 ∧ ((x - 1) / (x + 1)) ^ 2 ≤ 1 / 9 := by
  have hden : 0 < x + 1 := by linarith
  have hz0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hden.le
  have hz : (x - 1) / (x + 1) ≤ 1 / 3 := by
    rw [div_le_iff₀ hden]
    linarith
  constructor
  · positivity
  · nlinarith

/-- An exact representation `x = 2^k y` transports log intervals without numerical logarithms. -/
theorem log_dyadic_range_reduction (x y : ℚ) (k : ℤ)
    (hy : 0 < y) (hscale : x = (2 : ℚ) ^ k * y)
    (l2 u2 ly uy : ℚ)
    (h2 : (l2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (u2 : ℝ))
    (hylog : (ly : ℝ) ≤ Real.log (y : ℝ) ∧ Real.log (y : ℝ) ≤ (uy : ℝ)) :
    ((min ((k : ℚ) * l2) ((k : ℚ) * u2) + ly : ℚ) : ℝ) ≤ Real.log (x : ℝ) ∧
    Real.log (x : ℝ) ≤ ((max ((k : ℚ) * l2) ((k : ℚ) * u2) + uy : ℚ) : ℝ) := by
  have hyR : 0 < (y : ℝ) := by exact_mod_cast hy
  have hs : (x : ℝ) = (2 : ℝ) ^ k * (y : ℝ) := by
    rw [hscale]
    norm_num [Rat.cast_mul, Rat.cast_zpow]
  have hlog : Real.log (x : ℝ) = (k : ℝ) * Real.log 2 + Real.log (y : ℝ) := by
    rw [hs, Real.log_mul (by positivity) (ne_of_gt hyR), Real.log_zpow]
  rw [hlog]
  push_cast
  by_cases hk : 0 ≤ k
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · exact add_le_add (le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h2.1 hkR)) hylog.1
    · exact add_le_add (le_trans (mul_le_mul_of_nonneg_left h2.2 hkR) (le_max_right _ _)) hylog.2
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hk))
    constructor
    · exact add_le_add (le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h2.2 hkR)) hylog.1
    · exact add_le_add (le_trans (mul_le_mul_of_nonpos_left h2.1 hkR) (le_max_left _ _)) hylog.2

/-- Concavity gives an upper bound affine in the candidate wealth, at any positive reference. -/
theorem log_tangent_upper (x reference : ℚ) (hx : 0 < x) (hr : 0 < reference) :
    Real.log (x : ℝ) ≤ Real.log (reference : ℝ) + (((x - reference) / reference : ℚ) : ℝ) := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hrR : 0 < (reference : ℝ) := by exact_mod_cast hr
  have h := Real.log_le_sub_one_of_pos (div_pos hxR hrR)
  rw [Real.log_div (ne_of_gt hxR) (ne_of_gt hrR)] at h
  push_cast
  have he : ((x : ℝ) - reference) / reference = (x : ℝ) / reference - 1 := by
    field_simp
  rw [he]
  linarith

/-- Rational tangent objective; maximizing this over feasible wealth gives an upper certificate. -/
def jointLogTangentUpper {Ω : Type*} [Fintype Ω]
    (law reference wealth continuation : Ω → ℚ) (n : Ω → ℕ) : ℚ :=
  ∑ w, law w * (logUpper (reference w) (n w) +
    (wealth w - reference w) / reference w + continuation w)

/-- The tangent certificate applies to every positive attainable wealth vector. -/
theorem jointLog_tangent_upper {Ω : Type*} [Fintype Ω]
    (law reference wealth continuation : Ω → ℚ) (n : Ω → ℕ)
    (hlaw : ∀ w, 0 ≤ law w) (hr : ∀ w, 0 < reference w) (hw : ∀ w, 0 < wealth w) :
    jointLogUtility law wealth continuation ≤
      (jointLogTangentUpper law reference wealth continuation n : ℝ) := by
  unfold jointLogUtility jointLogTangentUpper
  push_cast
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left
  · have ht := log_tangent_upper (wealth w) (reference w) (hw w) (hr w)
    have hu := (logSeries_encloses (reference w) (hr w) (n w)).2
    dsimp only [logUpper]
    push_cast at ht hu ⊢
    linarith
  · exact_mod_cast hlaw w

/-- Robust utility over a finite family of whole joint laws. -/
noncomputable def robustJointLog {Ω Θ : Type*} [Fintype Ω] [Fintype Θ] [Nonempty Θ]
    (laws : Θ → Ω → ℚ) (wealth continuation : Ω → ℚ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun θ => jointLogUtility (laws θ) wealth continuation)

/-- Affine terminal wealth as a function of portfolio positions. Cash charges included in the
base or position coefficients are already paid when this wealth is evaluated. -/
def affineWealth {Ω J : Type*} [Fintype J]
    (base : Ω → ℚ) (returns : Ω → J → ℚ) (position : J → ℚ) (w : Ω) : ℚ :=
  base w + ∑ j, returns w j * position j

/-- Coefficients of the rational tangent objective for an affine portfolio. -/
def logTangentCoefficients {Ω J : Type*} [Fintype Ω]
    (law reference : Ω → ℚ) (returns : Ω → J → ℚ) (j : J) : ℚ :=
  ∑ w, law w * returns w j / reference w

/-- Exact reduction of the nonlinear objective's tangent certificate to a linear objective.
A standard-form LP dual certificate can verify the remaining position-dependent sum. -/
theorem jointLogTangent_affine_identity {Ω J : Type*} [Fintype Ω] [Fintype J]
    (law reference base continuation : Ω → ℚ) (returns : Ω → J → ℚ)
    (position : J → ℚ) (n : Ω → ℕ) :
    jointLogTangentUpper law reference (affineWealth base returns position) continuation n =
      jointLogTangentUpper law reference base continuation n +
        ∑ j, logTangentCoefficients law reference returns j * position j := by
  unfold jointLogTangentUpper affineWealth logTangentCoefficients
  calc
    _ = ∑ w, (law w * (logUpper (reference w) (n w) +
          (base w - reference w) / reference w + continuation w) +
        ∑ j, law w * returns w j / reference w * position j) := by
      apply Finset.sum_congr rfl
      intro w _
      have hrow : law w * (logUpper (reference w) (n w) +
          (base w + ∑ j, returns w j * position j - reference w) / reference w + continuation w) =
          law w * (logUpper (reference w) (n w) + (base w - reference w) / reference w + continuation w) +
          law w / reference w * ∑ j, returns w j * position j := by ring
      rw [hrow, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]

/-- Any verified upper bound on the rational linear objective bounds joint log growth. -/
theorem jointLog_affine_upper {Ω J : Type*} [Fintype Ω] [Fintype J]
    (law reference base continuation : Ω → ℚ) (returns : Ω → J → ℚ)
    (position : J → ℚ) (n : Ω → ℕ) (linearUpper : ℚ)
    (hlaw : ∀ w, 0 ≤ law w) (hr : ∀ w, 0 < reference w)
    (hw : ∀ w, 0 < affineWealth base returns position w)
    (hlinear : (∑ j, logTangentCoefficients law reference returns j * position j) ≤ linearUpper) :
    jointLogUtility law (affineWealth base returns position) continuation ≤
      ((jointLogTangentUpper law reference base continuation n + linearUpper : ℚ) : ℝ) := by
  have h := jointLog_tangent_upper law reference (affineWealth base returns position) continuation n hlaw hr hw
  rw [jointLogTangent_affine_identity] at h
  have hbound : jointLogTangentUpper law reference base continuation n +
      (∑ j, logTangentCoefficients law reference returns j * position j) ≤
      jointLogTangentUpper law reference base continuation n + linearUpper := add_le_add_right hlinear _
  exact le_trans h (by exact_mod_cast hbound)

/-- Checking a rational lower bound under every law certifies the robust candidate value. -/
theorem robustJointLog_lower {Ω Θ : Type*} [Fintype Ω] [Fintype Θ] [Nonempty Θ]
    (laws : Θ → Ω → ℚ) (wealth continuation : Ω → ℚ) (n : Ω → ℕ) (lower : ℚ)
    (hlaw : ∀ θ w, 0 ≤ laws θ w) (hw : ∀ w, 0 < wealth w)
    (hcheck : ∀ θ, lower ≤ jointLogLower (laws θ) wealth continuation n) :
    (lower : ℝ) ≤ robustJointLog laws wealth continuation := by
  apply Finset.le_inf'
  intro θ _
  exact le_trans (by exact_mod_cast hcheck θ) (jointLog_encloses (laws θ) wealth continuation n (hlaw θ) hw).1

/-- One admissible adverse joint law supplies a valid robust upper certificate. -/
theorem robustJointLog_tangent_upper {Ω Θ : Type*} [Fintype Ω] [Fintype Θ] [Nonempty Θ]
    (laws : Θ → Ω → ℚ) (reference wealth continuation : Ω → ℚ) (n : Ω → ℕ)
    (θ : Θ) (upper : ℚ) (hlaw : ∀ w, 0 ≤ laws θ w)
    (hr : ∀ w, 0 < reference w) (hw : ∀ w, 0 < wealth w)
    (hcheck : jointLogTangentUpper (laws θ) reference wealth continuation n ≤ upper) :
    robustJointLog laws wealth continuation ≤ (upper : ℝ) := by
  apply le_trans (Finset.inf'_le _ (Finset.mem_univ θ))
  exact le_trans (jointLog_tangent_upper (laws θ) reference wealth continuation n hlaw hr hw)
    (by exact_mod_cast hcheck)

/-- A rational candidate/upper bracket certifies epsilon optimality over any action set.
The upper check is on a rational tangent objective, so a linear-program dual certificate
can establish it when the attainable wealth constraints are linear. -/
theorem robustJointLog_epsilon_optimal
    {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Nonempty Θ]
    (laws : Θ → Ω → ℚ) (wealth continuation : A → Ω → ℚ)
    (reference : Ω → ℚ) (n : Ω → ℕ) (candidate : A) (adverse : A → Θ)
    (lower upper epsilon : ℚ)
    (hlaw : ∀ θ w, 0 ≤ laws θ w) (hw : ∀ a w, 0 < wealth a w)
    (hr : ∀ w, 0 < reference w)
    (hcandidate : ∀ θ, lower ≤ jointLogLower (laws θ) (wealth candidate) (continuation candidate) n)
    (hupper : ∀ a, jointLogTangentUpper (laws (adverse a)) reference (wealth a) (continuation a) n ≤ upper)
    (hgap : upper - lower ≤ epsilon) :
    ∀ a, robustJointLog laws (wealth a) (continuation a) ≤
      robustJointLog laws (wealth candidate) (continuation candidate) + (epsilon : ℝ) := by
  intro a
  have hl := robustJointLog_lower laws (wealth candidate) (continuation candidate) n lower hlaw
    (hw candidate) hcandidate
  have hu := robustJointLog_tangent_upper laws reference (wealth a) (continuation a) n (adverse a)
    upper (hlaw (adverse a)) hr (hw a) (hupper a)
  have hg : (upper : ℝ) - lower ≤ epsilon := by exact_mod_cast hgap
  linarith

/-- A strict paired interval comparison proves that an information policy improves the baseline.
The policy's state-dependent wealth includes inquiry cost, execution cost and cash outcomes. -/
theorem information_policy_strictly_improves {Ω : Type*} [Fintype Ω]
    (law withInfo baseline contInfo contBase : Ω → ℚ) (nInfo nBase : Ω → ℕ)
    (hlaw : ∀ w, 0 ≤ law w) (hi : ∀ w, 0 < withInfo w) (hb : ∀ w, 0 < baseline w)
    (hcheck : jointLogUpper law baseline contBase nBase < jointLogLower law withInfo contInfo nInfo) :
    jointLogUtility law baseline contBase < jointLogUtility law withInfo contInfo := by
  have hl := (jointLog_encloses law withInfo contInfo nInfo hlaw hi).1
  have hu := (jointLog_encloses law baseline contBase nBase hlaw hb).2
  have hc : (jointLogUpper law baseline contBase nBase : ℝ) <
      (jointLogLower law withInfo contInfo nInfo : ℝ) := by exact_mod_cast hcheck
  linarith

/-- Paired comparisons under every admissible joint law certify robust policy improvement.
The same law evaluates both policies, preserving dependence between information and payoff. -/
theorem robust_information_policy_improves
    {Ω Θ : Type*} [Fintype Ω] [Fintype Θ] [Nonempty Θ]
    (laws : Θ → Ω → ℚ) (withInfo baseline contInfo contBase : Ω → ℚ)
    (nInfo nBase : Ω → ℕ) (gain : ℚ)
    (hlaw : ∀ θ w, 0 ≤ laws θ w) (hi : ∀ w, 0 < withInfo w) (hb : ∀ w, 0 < baseline w)
    (hcheck : ∀ θ, jointLogUpper (laws θ) baseline contBase nBase + gain ≤
      jointLogLower (laws θ) withInfo contInfo nInfo) :
    robustJointLog laws baseline contBase + (gain : ℝ) ≤
      robustJointLog laws withInfo contInfo := by
  apply Finset.le_inf'
  intro θ _
  have hbase : robustJointLog laws baseline contBase ≤ jointLogUtility (laws θ) baseline contBase :=
    Finset.inf'_le _ (Finset.mem_univ θ)
  have hu := (jointLog_encloses (laws θ) baseline contBase nBase (hlaw θ) hb).2
  have hl := (jointLog_encloses (laws θ) withInfo contInfo nInfo (hlaw θ) hi).1
  have hc : (jointLogUpper (laws θ) baseline contBase nBase : ℝ) + gain ≤
      (jointLogLower (laws θ) withInfo contInfo nInfo : ℝ) := by exact_mod_cast hcheck θ
  linarith

/-- A gap is only an upper bound on the value of an inquiry: this rational assignment passes
`claimed <= gap` and `cost < claimed` while the actual net value is negative. -/
theorem optimistic_gap_does_not_certify_information_value :
    (0 : ℚ) ≤ 2 ∧ 2 ≤ 10 ∧ 1 < (2 : ℚ) ∧ (0 : ℚ) ≤ 10 ∧ (0 : ℚ) - 1 < 0 := by
  norm_num

/-- Concrete rational enclosure: an implementation can verify these bounds without `log`. -/
theorem log_two_rational_control :
    (69 / 100 : ℚ) < logLower 2 4 ∧ logUpper 2 4 < (7 / 10 : ℚ) := by
  norm_num [logLower, logUpper, logSeriesCenter, logSeriesRadius, Finset.sum_range_succ]

/-- A positive-growth joint bet is certified from rational interval arithmetic. -/
theorem positive_joint_growth_control :
    (9 / 100 : ℚ) < jointLogLower (Ω := Bool) (fun _ => 1 / 2)
      (fun b => if b then 3 / 2 else 4 / 5) (fun _ => 0) (fun _ => 4) := by
  norm_num [jointLogLower, logLower, logSeriesCenter, logSeriesRadius, Finset.sum_range_succ,
    Fintype.sum_bool]

/-- Positive arithmetic return does not imply positive compound growth. The same whole law
has mean wealth `9/8`, but its verified upper log-growth bound is negative. -/
theorem positive_mean_negative_log_control :
    (∑ b : Bool, (1 / 2 : ℚ) * (if b then 2 else 1 / 4)) = 9 / 8 ∧
    jointLogUpper (Ω := Bool) (fun _ => 1 / 2)
      (fun b => if b then 2 else 1 / 4) (fun _ => 0) (fun _ => 4) < -(3 / 10 : ℚ) := by
  norm_num [jointLogUpper, logUpper, logSeriesCenter, logSeriesRadius, Finset.sum_range_succ,
    Fintype.sum_bool]

/-- Paying for an observation which leaves the action and cash outcome unchanged loses growth. -/
theorem uninformative_paid_read_loses (bankroll cost : ℚ)
    (hc : 0 < cost) (hcb : cost < bankroll) :
    Real.log (wealthFactor bankroll 0 cost : ℝ) < 0 := by
  have hb : 0 < bankroll := lt_trans hc hcb
  have hp : 0 < wealthFactor bankroll 0 cost := wealthFactor_pos bankroll 0 cost hb (by linarith)
  have hlt : wealthFactor bankroll 0 cost < 1 := by
    unfold wealthFactor
    rw [div_lt_iff₀ hb]
    linarith
  exact Real.log_neg (by exact_mod_cast hp) (by exact_mod_cast hlt)

end SemArb.World
