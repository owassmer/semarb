import SemArb.World.PortfolioCertificates

/-!
# A two-state rational portfolio certificate

With equal state probabilities and wealth factors `1 + q` and `1 - q / 2` for `0 ≤ q ≤ 1`,
the portfolio `q = 1/2` has a certified log-growth gap below `3 / 10^12`. The proof composes
rational log enclosures, affine tangent coefficients, and an exact LP dual upper bound.
-/

open scoped BigOperators
open SemArb.World SemArb.World.LinearCertificates SemArb.World.PortfolioCertificates

namespace SemArb.World.PortfolioCertificateControl

def p : Bool → ℚ := fun _ => 1 / 2
def reference : Bool → ℚ := fun w => if w then 3 / 2 else 3 / 4
def base : Bool → ℚ := fun _ => 1
def cont : Bool → ℚ := fun _ => 0
def exposure : Bool → Bool → ℚ := fun w j => if j then (if w then 1 else -1 / 2) else 0
def order : Bool → ℕ := fun _ => 8
def matrix : Unit → Bool → ℚ := fun _ _ => 1
def rhs : Unit → ℚ := fun _ => 1
def dual : Unit → ℚ := fun _ => 0
def quantity (q : ℚ) : Bool → ℚ := fun j => if j then q else 1 - q

def lower : ℚ := 125500052295765964509718451 / 2131037828995759277343750000
def upper : ℚ := 878500366111226749733496347 / 14917264802970314941406250000

theorem coefficient_zero : ∀ j, logTangentCoefficients p reference exposure j = 0 := by
  intro j
  cases j <;> norm_num [logTangentCoefficients, p, reference, exposure, Fintype.sum_bool]

theorem candidate_lower : (lower : ℝ) ≤ jointLogUtility p reference cont := by
  have h := (jointLog_encloses p reference cont order
    (by intro w; norm_num [p]) (by intro w; cases w <;> norm_num [reference])).1
  have hv : jointLogLower p reference cont order = lower := by
    norm_num [jointLogLower, logLower, logSeriesCenter, logSeriesRadius, p, reference, cont,
      order, lower, Fintype.sum_bool, Finset.sum_range_succ]
  rwa [hv] at h

theorem all_feasible_upper (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    jointLogUtility p (affineWealth base exposure (quantity q)) cont ≤ (upper : ℝ) := by
  have hfeas : PrimalFeasible matrix rhs (quantity q) := by
    constructor
    · intro j; cases j <;> simp only [quantity, Bool.false_eq_true, ↓reduceIte] <;> linarith
    · intro i; norm_num [rowValue, matrix, rhs, quantity, Fintype.sum_bool]
  have hdual : DualFeasible matrix (fun j => -logTangentCoefficients p reference exposure j) dual := by
    intro j
    change columnValue matrix dual j ≤ -logTangentCoefficients p reference exposure j
    rw [coefficient_zero]
    norm_num [columnValue, matrix, dual]
  have hw : ∀ w, 0 < affineWealth base exposure (quantity q) w := by
    intro w
    cases w <;> norm_num [affineWealth, base, exposure, quantity, Fintype.sum_bool] <;> linarith
  have h := lp_certifies_log_upper p reference base cont exposure order matrix rhs dual
    (by intro w; norm_num [p]) (by intro w; cases w <;> norm_num [reference])
    hdual (quantity q) hfeas hw
  have hv : jointLogTangentUpper p reference base cont order - dot dual rhs = upper := by
    norm_num [jointLogTangentUpper, logUpper, logSeriesCenter, logSeriesRadius, p, reference,
      base, cont, order, dual, rhs, dot, upper, Fintype.sum_bool, Finset.sum_range_succ]
  rwa [hv] at h

theorem gap_control : upper - lower < (3 / 1000000000000 : ℚ) := by
  norm_num [upper, lower]

theorem candidate_is_half : affineWealth base exposure (quantity (1 / 2)) = reference := by
  funext w
  cases w <;> norm_num [affineWealth, base, exposure, quantity, reference, Fintype.sum_bool]

theorem epsilon_optimal (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    jointLogUtility p (affineWealth base exposure (quantity q)) cont ≤
      jointLogUtility p (affineWealth base exposure (quantity (1 / 2))) cont +
        (3 / 1000000000000 : ℚ) := by
  rw [candidate_is_half]
  have hl := candidate_lower
  have hu := all_feasible_upper q hq0 hq1
  have hg : (upper : ℝ) - lower < (3 / 1000000000000 : ℚ) := by exact_mod_cast gap_control
  linarith

end SemArb.World.PortfolioCertificateControl
