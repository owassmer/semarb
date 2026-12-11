import SemArb.Realization.PolicyLogBoundArithmetic
import SemArb.Realization.PolicyResidualAlgebra

/-! A source comparison controls a pair of logarithms on an unbounded domain. Exact
coefficient accounting retains every unconsumed original term after each comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.PolicyLogComparison

open scoped BigOperators

theorem log_ratio_lower (numerator denominator ratio : ℝ)
    (hdenominator : 0 < denominator) (hratio : 0 < ratio)
    (hcomparison : ratio * denominator ≤ numerator) :
    0 < numerator ∧ Real.log ratio ≤ Real.log numerator - Real.log denominator := by
  have hproduct : 0 < ratio * denominator := mul_pos hratio hdenominator
  have hnumerator : 0 < numerator := lt_of_lt_of_le hproduct hcomparison
  have hlog := Real.log_le_log hproduct hcomparison
  rw [Real.log_mul (ne_of_gt hratio) (ne_of_gt hdenominator)] at hlog
  exact ⟨hnumerator, by linarith⟩

theorem comparison_lower (coefficient numerator denominator ratio lower : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hdenominator : 0 < denominator)
    (hratio : 0 < ratio) (hcomparison : ratio * denominator ≤ numerator)
    (hlower : lower ≤ Real.log ratio) :
    coefficient * lower ≤
      coefficient * (Real.log numerator - Real.log denominator) :=
  mul_le_mul_of_nonneg_left
    (le_trans hlower (log_ratio_lower numerator denominator ratio hdenominator hratio hcomparison).2)
    hcoefficient

def consumeCoefficient (coefficients : Nat → ℝ) (numerator denominator : Nat)
    (amount : ℝ) (index : Nat) : ℝ :=
  if index = numerator then coefficients index - amount
  else if index = denominator then coefficients index + amount
  else coefficients index

theorem consume_numerator (coefficients : Nat → ℝ) (numerator denominator : Nat)
    (amount : ℝ) :
    consumeCoefficient coefficients numerator denominator amount numerator =
      coefficients numerator - amount := by
  simp [consumeCoefficient]

theorem consume_denominator (coefficients : Nat → ℝ) (numerator denominator : Nat)
    (amount : ℝ) (hne : numerator ≠ denominator) :
    consumeCoefficient coefficients numerator denominator amount denominator =
      coefficients denominator + amount := by
  simp [consumeCoefficient, Ne.symm hne]

theorem consume_frame (coefficients : Nat → ℝ) (numerator denominator : Nat)
    (amount : ℝ) (index : Nat) (hn : index ≠ numerator) (hd : index ≠ denominator) :
    consumeCoefficient coefficients numerator denominator amount index = coefficients index := by
  simp [consumeCoefficient, hn, hd]

theorem consume_accounting (coefficients logarithms : Nat → ℝ)
    (count numerator denominator : Nat) (amount : ℝ)
    (hn : numerator < count) (hd : denominator < count) (hne : numerator ≠ denominator) :
    (∑ index ∈ Finset.range count,
      consumeCoefficient coefficients numerator denominator amount index * logarithms index) =
      (∑ index ∈ Finset.range count, coefficients index * logarithms index) -
        amount * (logarithms numerator - logarithms denominator) := by
  have hpoint : ∀ index,
      consumeCoefficient coefficients numerator denominator amount index * logarithms index =
        coefficients index * logarithms index -
          (if index = numerator then amount * logarithms numerator else 0) +
          (if index = denominator then amount * logarithms denominator else 0) := by
    intro index
    by_cases hn' : index = numerator
    · subst index
      simp only [consumeCoefficient, ↓reduceIte, hne]
      ring
    · by_cases hd' : index = denominator
      · subst index
        simp only [consumeCoefficient, hn', ↓reduceIte, sub_zero]
        ring
      · simp [consumeCoefficient, hn', hd']
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_range, hn, hd, ↓reduceIte]
  ring

/-- The lower scalar receives exactly the logarithm mass removed from the original
arguments. The equality is independent of signs; the executable guard additionally
requires positive remaining numerator mass and negative remaining denominator mass. -/
theorem comparison_step_lower (coefficients arguments : Nat → ℝ)
    (count numerator denominator : Nat) (scalar amount ratio lower : ℝ)
    (hn : numerator < count) (hd : denominator < count) (hne : numerator ≠ denominator)
    (ha : 0 ≤ amount) (hv : 0 < arguments denominator) (hr : 0 < ratio)
    (hc : ratio * arguments denominator ≤ arguments numerator)
    (hl : lower ≤ Real.log ratio) :
    (scalar + amount * lower) +
      (∑ index ∈ Finset.range count,
        consumeCoefficient coefficients numerator denominator amount index * Real.log (arguments index)) ≤
      scalar + (∑ index ∈ Finset.range count, coefficients index * Real.log (arguments index)) := by
  rw [consume_accounting coefficients (fun index => Real.log (arguments index))
    count numerator denominator amount hn hd hne]
  have h := comparison_lower amount (arguments numerator) (arguments denominator) ratio lower
    ha hv hr hc hl
  linarith

theorem consume_capacity (numerator denominator amount : ℝ)
    (ha : 0 < amount)
    (hleft : 0 ≤ numerator - amount) (hright : denominator + amount ≤ 0) :
    0 < amount ∧ amount ≤ numerator ∧ amount ≤ -denominator ∧
      0 ≤ numerator - amount ∧ denominator + amount ≤ 0 := by
  exact ⟨ha, by linarith, by linarith, hleft, hright⟩

end SemArb.Realization.PolicyLogComparison
