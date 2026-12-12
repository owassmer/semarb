import Mathlib

/-!
# Threshold combinations: algebra, positive recurrences, and graded counterexamples

Independent mathematical primitives. It does not assert that a venue contract always follows its normal payout
formula, nor that a probability measure inferred from prices is a physical law.
-/

set_option autoImplicit false

namespace SemArb.ThresholdCombo

open Finset

/-- The integer-basis expression evaluated at a state containing `s` successes.
The threshold is `l + 1`. Terms beyond `s - (l + 1)` vanish automatically. -/
def integerBasis (s l : ℕ) : ℤ :=
  ∑ t ∈ range (s + 1), (-1 : ℤ) ^ t * ((l + t).choose l : ℤ) *
    (s.choose (l + t + 1) : ℤ)

private theorem alternating_padded (n s : ℕ) (hns : n ≤ s) :
    (∑ t ∈ range (s + 1), (-1 : ℤ) ^ t * (n.choose t : ℤ)) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    have hz (t : ℕ) : (0 : ℕ).choose (t + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.succ_pos t)
    simp [sum_range_succ', hz]
  | succ n =>
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [Nat.choose_eq_zero_of_lt (by omega : n < s)]

private theorem basis_increment (s l : ℕ) :
    integerBasis (s + 1) l = integerBasis s l + if s = l then 1 else 0 := by
  unfold integerBasis
  rw [sum_range_succ]
  have hz : (s + 1).choose (l + (s + 1) + 1) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  rw [hz]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  simp_rw [show ∀ t, l + t + 1 = (l + t).succ from fun _ => rfl,
    Nat.choose_succ_succ, Nat.cast_add, mul_add]
  rw [sum_add_distrib]
  have hconv :
      (∑ t ∈ range (s + 1), (-1 : ℤ) ^ t * ((l + t).choose l : ℤ) *
        (s.choose (l + t) : ℤ)) = if s = l then 1 else 0 := by
    have hterm (t : ℕ) :
        (-1 : ℤ) ^ t * ((l + t).choose l : ℤ) * (s.choose (l + t) : ℤ) =
          (s.choose l : ℤ) * ((-1 : ℤ) ^ t * ((s - l).choose t : ℤ)) := by
      have hn := Nat.choose_mul (n := s) (k := l + t) (s := l) (by omega)
      have hi : (s.choose (l + t) : ℤ) * ((l + t).choose l : ℤ) =
          (s.choose l : ℤ) * ((s - l).choose t : ℤ) := by
        exact_mod_cast (by simpa using hn)
      calc
        _ = (-1 : ℤ) ^ t * ((s.choose (l + t) : ℤ) * ((l + t).choose l : ℤ)) := by ring
        _ = _ := by rw [hi]; ring
    simp_rw [hterm]
    rw [← mul_sum, alternating_padded (s - l) s (Nat.sub_le _ _)]
    by_cases h : s = l
    · subst s
      simp
    · by_cases hls : l ≤ s
      · have hn : s - l ≠ 0 := by omega
        simp [h, hn]
      · have hz' : s.choose l = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h, hz']
  rw [hconv]
  ring

/-- Closed-form integer replication of a binary threshold at every possible hit count.
No independence or probability assumption occurs in this identity. -/
theorem integer_basis_identity (s l : ℕ) :
    integerBasis s l = if l + 1 ≤ s then 1 else 0 := by
  induction s with
  | zero => simp [integerBasis]
  | succ s ih =>
    rw [basis_increment, ih]
    by_cases h : s = l
    · subst s
      simp
    · by_cases hls : l + 1 ≤ s
      · simp [h, hls, show l + 1 ≤ s + 1 by omega]
      · simp [h, hls, show ¬l + 1 ≤ s + 1 by omega]

/-- Multiplying by one Bernoulli factor has the positive coefficient recurrence. -/
theorem bernoulli_coeff_zero (P : Polynomial ℚ) (p : ℚ) :
    (P * (Polynomial.C p + Polynomial.C (1 - p) * Polynomial.X)).coeff 0 =
      p * P.coeff 0 := by
  simp only [mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_X_zero, add_zero]
  ring

theorem bernoulli_coeff_succ (P : Polynomial ℚ) (p : ℚ) (j : ℕ) :
    (P * (Polynomial.C p + Polynomial.C (1 - p) * Polynomial.X)).coeff (j + 1) =
      p * P.coeff (j + 1) + (1 - p) * P.coeff j := by
  simp only [mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_X]
  ring

/-- Equal low-degree coefficients remain equal after the Bernoulli update. This is
the invariant permitting truncation after every multiplication. -/
theorem bernoulli_truncation (P Q : Polynomial ℚ) (p : ℚ) (m : ℕ)
    (h : ∀ j, j ≤ m → P.coeff j = Q.coeff j) :
    ∀ j, j ≤ m →
      (P * (Polynomial.C p + Polynomial.C (1 - p) * Polynomial.X)).coeff j =
      (Q * (Polynomial.C p + Polynomial.C (1 - p) * Polynomial.X)).coeff j := by
  intro j hj
  cases j with
  | zero => simp only [bernoulli_coeff_zero, h 0 hj]
  | succ j =>
    rw [bernoulli_coeff_succ, bernoulli_coeff_succ, h (j + 1) hj,
      h j (by omega)]

/-- Generic multiplication, not only independent Bernoulli factors, preserves low-
degree equivalence. This is the algebraic invariant for coupled sum-product messages. -/
theorem low_degree_mul (P Q R S : Polynomial ℚ) (m : ℕ)
    (hP : ∀ j, j ≤ m → P.coeff j = R.coeff j)
    (hQ : ∀ j, j ≤ m → Q.coeff j = S.coeff j) :
    ∀ j, j ≤ m → (P * Q).coeff j = (R * S).coeff j := by
  intro j hj
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [hP ab.1 (by omega), hQ ab.2 (by omega)]

theorem low_degree_add (P Q R S : Polynomial ℚ) (m : ℕ)
    (hP : ∀ j, j ≤ m → P.coeff j = R.coeff j)
    (hQ : ∀ j, j ≤ m → Q.coeff j = S.coeff j) :
    ∀ j, j ≤ m → (P + Q).coeff j = (R + S).coeff j := by
  intro j hj
  simp only [Polynomial.coeff_add, hP j hj, hQ j hj]

/-- The checker may clear the nonnegative root with an integer power. Its sign
precondition is necessary, especially for even exponents. -/
theorem power_certificate (A S r u : ℝ) (d : ℕ) (hd : 0 < d)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hr : 0 ≤ r) (hroot : r ^ d = u) :
    S * r ≤ A ↔ S ^ d * u ≤ A ^ d := by
  rw [← hroot, ← mul_pow]
  exact (pow_le_pow_iff_left₀ (mul_nonneg hS hr) hA (Nat.ne_of_gt hd)).symm

/-- Product McCormick inequality for any finite set of unit-interval factors. -/
theorem product_subhedge {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    (∑ i ∈ s, x i) - ((s.card : ℝ) - 1) ≤ ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxa := hx a (by simp)
    have hxs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (by simp [hi])
    have hprod0 : 0 ≤ ∏ i ∈ s, x i := prod_nonneg (fun i hi => (hxs i hi).1)
    have hprod1 : (∏ i ∈ s, x i) ≤ 1 := prod_le_one₀ (fun i hi => (hxs i hi).1)
      (fun i hi => (hxs i hi).2)
    have hind := ih hxs
    rw [sum_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxa.2) (sub_nonneg.mpr hprod1)]

/-- A useful affine minorant of the product of the two largest of three values.
Its parameter may be any t in [2/3,1]. Sorting is a certificate, not an assumption
about labels: callers may choose the permutation containing their three values. -/
theorem top_two_tangent (a b c t : ℝ)
    (ha : a ≤ 1) (hb : 0 ≤ b) (hc : c ≤ b) (hba : b ≤ a)
    (ht0 : (2 : ℝ) / 3 ≤ t) (_ht1 : t ≤ 1) :
    (2 * t / 3) * (a + b + c) - t ^ 2 ≤ a * b := by
  have ht : 0 ≤ t := by linarith
  have hb1 : b ≤ 1 := le_trans hba ha
  have hbase : 0 ≤ t ^ 2 - 2 * t / 3 := by
    nlinarith [mul_nonneg ht (by linarith : 0 ≤ t - 2 / 3)]
  have hend : 0 ≤ 1 - 2 * t + t ^ 2 := by nlinarith [sq_nonneg (1 - t)]
  by_cases hcoef : 0 ≤ b - 2 * t / 3
  · have hmove := mul_nonneg (sub_nonneg.mpr hba) hcoef
    have hsort := mul_nonneg ht (sub_nonneg.mpr hc)
    nlinarith [sq_nonneg (b - t)]
  · have hmove := mul_nonneg (sub_nonneg.mpr ha)
        (by linarith : 0 ≤ 2 * t / 3 - b)
    have hmix := add_nonneg
      (mul_nonneg (sub_nonneg.mpr hb1) hbase) (mul_nonneg hb hend)
    have hsort := mul_nonneg ht (sub_nonneg.mpr hc)
    nlinarith

/-- At (0.7,0.7,0.7), the affine minorant attains the actual top-two payout. -/
theorem tangent_attains_diagonal :
    (2 * (7 / 10 : ℝ) / 3) * (7 / 10 + 7 / 10 + 7 / 10) - (7 / 10) ^ 2 =
      (7 / 10) * (7 / 10) := by norm_num

/-- Thus the proposed hypersimplex/McCormick lower value is not the convex envelope. -/
theorem mccormick_is_not_envelope :
    (7 / 10 : ℝ) + 7 / 10 - 1 <
      (2 * (7 / 10 : ℝ) / 3) * (7 / 10 + 7 / 10 + 7 / 10) - (7 / 10) ^ 2 := by
  norm_num

/-- The integer multilinear threshold extension differs from a graded top-two product. -/
theorem graded_integer_counterexample :
    (1 / 2 : ℚ) * (1 / 2) ≠
      (3 * (1 / 2) ^ 2 - 2 * (1 / 2) ^ 3 : ℚ) := by norm_num

/-- The binary complementary marginal lower bound also fails for graded values. -/
theorem graded_complement_counterexample :
    (1 / 2 : ℚ) * (1 / 2) < 1 - (4 * (1 - 1 / 2)) / 3 := by norm_num

/-- Finite-measure expectation preserves a supplied pointwise payoff envelope. -/
theorem expectation_envelope {ι : Type*} [Fintype ι]
    (p l z u : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hl : ∀ i, l i ≤ z i) (hu : ∀ i, z i ≤ u i) :
    (∑ i, p i * l i) ≤ (∑ i, p i * z i) ∧
    (∑ i, p i * z i) ≤ (∑ i, p i * u i) := by
  constructor
  · exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hp i))
  · exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (hp i))

end SemArb.ThresholdCombo
