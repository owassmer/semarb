module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Signed valuation, numeraires, FX intervals, and declared collateral haircuts

An FX rate is units of the valuation currency per unit of the cash or inventory coordinate.
Positive assets use the lower rate for a lower valuation; liabilities use the upper rate. The
sum of these coordinate bounds is valid on arbitrary coupled rate support. Attaining the bound
requires a jointly admissible rate vector, not merely attainable marginal endpoints.

The collateral formulas here apply to a *declared linear haircut schedule*. A collateral factor
is the fraction of asset value credited (one minus the quoted haircut); ordinary factors lie in
`[0,1]`. Positive assets are discounted and liabilities are charged in full. They do not assert that a keeper recognizes portfolio offsets or
permits one segregated pool to fund another. That is a separate clearing/admission law.

Transfer identities use the actual conversion rate. Transit principal is booked as escrow until
the destination credit replaces it. These identities supply the multi-currency valuation seam of
the existing treasury state machine; they do not introduce another transfer state machine.
-/

set_option autoImplicit false

public section

namespace SemArb.World.NumeraireBounds

open scoped BigOperators

structure FXInterval where
  lower : ℚ
  upper : ℚ
  lower_pos : 0 < lower
  ordered : lower ≤ upper

def lowerRate (band : FXInterval) (amount : ℚ) : ℚ :=
  if 0 ≤ amount then band.lower else band.upper

def upperRate (band : FXInterval) (amount : ℚ) : ℚ :=
  if 0 ≤ amount then band.upper else band.lower

def lowerValue (band : FXInterval) (amount : ℚ) : ℚ := amount * lowerRate band amount

def upperValue (band : FXInterval) (amount : ℚ) : ℚ := amount * upperRate band amount

theorem signed_value_bounds (band : FXInterval) (amount rate : ℚ)
    (hlo : band.lower ≤ rate) (hhi : rate ≤ band.upper) :
    lowerValue band amount ≤ amount * rate ∧ amount * rate ≤ upperValue band amount := by
  by_cases ha : 0 ≤ amount
  · simp only [lowerValue, upperValue, lowerRate, upperRate, ha, ↓reduceIte]
    exact ⟨mul_le_mul_of_nonneg_left hlo ha, mul_le_mul_of_nonneg_left hhi ha⟩
  · have hn : amount ≤ 0 := le_of_lt (lt_of_not_ge ha)
    simp only [lowerValue, upperValue, lowerRate, upperRate, ha, ↓reduceIte]
    exact ⟨mul_le_mul_of_nonpos_left hhi hn, mul_le_mul_of_nonpos_left hlo hn⟩

theorem lowerRate_mem (band : FXInterval) (amount : ℚ) :
    band.lower ≤ lowerRate band amount ∧ lowerRate band amount ≤ band.upper := by
  by_cases ha : 0 ≤ amount <;> simp [lowerRate, ha, band.ordered]

theorem upperRate_mem (band : FXInterval) (amount : ℚ) :
    band.lower ≤ upperRate band amount ∧ upperRate band amount ≤ band.upper := by
  by_cases ha : 0 ≤ amount <;> simp [upperRate, ha, band.ordered]

variable {I : Type*} [Fintype I]

def portfolioValue (amount rates : I → ℚ) : ℚ := ∑ i, amount i * rates i

def portfolioLower (amount : I → ℚ) (bands : I → FXInterval) : ℚ :=
  ∑ i, lowerValue (bands i) (amount i)

def portfolioUpper (amount : I → ℚ) (bands : I → FXInterval) : ℚ :=
  ∑ i, upperValue (bands i) (amount i)

/-- Coordinate bounds need no independence or rectangular-support assumption. -/
theorem portfolio_value_bounds (amount rates : I → ℚ) (bands : I → FXInterval)
    (hinterval : ∀ i, (bands i).lower ≤ rates i ∧ rates i ≤ (bands i).upper) :
    portfolioLower amount bands ≤ portfolioValue amount rates ∧
      portfolioValue amount rates ≤ portfolioUpper amount bands := by
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      (signed_value_bounds (bands i) (amount i) (rates i) (hinterval i).1 (hinterval i).2).1
  · exact Finset.sum_le_sum fun i _ =>
      (signed_value_bounds (bands i) (amount i) (rates i) (hinterval i).1 (hinterval i).2).2

theorem coupled_support_bounds (amount : I → ℚ) (bands : I → FXInterval)
    (support : (I → ℚ) → Prop)
    (hinterval : ∀ rates, support rates →
      ∀ i, (bands i).lower ≤ rates i ∧ rates i ≤ (bands i).upper) :
    ∀ rates, support rates → portfolioLower amount bands ≤ portfolioValue amount rates ∧
      portfolioValue amount rates ≤ portfolioUpper amount bands := by
  intro rates hs
  exact portfolio_value_bounds amount rates bands (hinterval rates hs)

/-- Joint support supplies attainment. Without it the coordinate sum remains a lower bound. -/
theorem coupled_lower_minimum (amount : I → ℚ) (bands : I → FXInterval)
    (support : (I → ℚ) → Prop)
    (hinterval : ∀ rates, support rates →
      ∀ i, (bands i).lower ≤ rates i ∧ rates i ≤ (bands i).upper)
    (hjoint : support (fun i => lowerRate (bands i) (amount i))) :
    IsLeast {v | ∃ rates, support rates ∧ v = portfolioValue amount rates}
      (portfolioLower amount bands) := by
  constructor
  · exact ⟨fun i => lowerRate (bands i) (amount i), hjoint, rfl⟩
  · rintro v ⟨rates, hs, rfl⟩
    exact (portfolio_value_bounds amount rates bands (hinterval rates hs)).1

theorem coupled_upper_maximum (amount : I → ℚ) (bands : I → FXInterval)
    (support : (I → ℚ) → Prop)
    (hinterval : ∀ rates, support rates →
      ∀ i, (bands i).lower ≤ rates i ∧ rates i ≤ (bands i).upper)
    (hjoint : support (fun i => upperRate (bands i) (amount i))) :
    IsGreatest {v | ∃ rates, support rates ∧ v = portfolioValue amount rates}
      (portfolioUpper amount bands) := by
  constructor
  · exact ⟨fun i => upperRate (bands i) (amount i), hjoint, rfl⟩
  · rintro v ⟨rates, hs, rfl⟩
    exact (portfolio_value_bounds amount rates bands (hinterval rates hs)).2

/-! ## A positive change of valuation currency preserves comparisons -/

def FXInterval.scale (band : FXInterval) (scale : ℚ) (hscale : 0 < scale) : FXInterval where
  lower := scale * band.lower
  upper := scale * band.upper
  lower_pos := mul_pos hscale band.lower_pos
  ordered := mul_le_mul_of_nonneg_left band.ordered (le_of_lt hscale)

theorem portfolio_value_rescale (amount rates : I → ℚ) (scale : ℚ) :
    portfolioValue amount (fun i => scale * rates i) = scale * portfolioValue amount rates := by
  simp only [portfolioValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem lower_value_rescale (band : FXInterval) (amount scale : ℚ) (hscale : 0 < scale) :
    lowerValue (band.scale scale hscale) amount = scale * lowerValue band amount := by
  by_cases ha : 0 ≤ amount <;> simp [lowerValue, lowerRate, FXInterval.scale, ha] <;> ring

theorem upper_value_rescale (band : FXInterval) (amount scale : ℚ) (hscale : 0 < scale) :
    upperValue (band.scale scale hscale) amount = scale * upperValue band amount := by
  by_cases ha : 0 ≤ amount <;> simp [upperValue, upperRate, FXInterval.scale, ha] <;> ring

theorem portfolio_bounds_rescale (amount : I → ℚ) (bands : I → FXInterval)
    (scale : ℚ) (hscale : 0 < scale) :
    portfolioLower amount (fun i => (bands i).scale scale hscale) =
        scale * portfolioLower amount bands ∧
      portfolioUpper amount (fun i => (bands i).scale scale hscale) =
        scale * portfolioUpper amount bands := by
  constructor
  · simp only [portfolioLower, lower_value_rescale, Finset.mul_sum]
  · simp only [portfolioUpper, upper_value_rescale, Finset.mul_sum]

theorem numeraire_order_iff (left right scale : ℚ) (hscale : 0 < scale) :
    scale * left ≤ scale * right ↔ left ≤ right := by
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_le_mul_of_nonneg_left h (le_of_lt hscale)

theorem numeraire_solvency_iff (assets requirement scale : ℚ) (hscale : 0 < scale) :
    0 ≤ scale * assets - scale * requirement ↔ 0 ≤ assets - requirement := by
  constructor <;> intro h
  · have : scale * requirement ≤ scale * assets := by linarith
    have := (numeraire_order_iff requirement assets scale hscale).mp this
    linarith
  · have : requirement ≤ assets := by linarith
    have := (numeraire_order_iff requirement assets scale hscale).mpr this
    linarith

theorem numeraire_bound_ratio (bound capital scale : ℚ) (hcapital : 0 < capital)
    (hscale : 0 < scale) : (scale * bound) / (scale * capital) = bound / capital := by
  field_simp [ne_of_gt hcapital, ne_of_gt hscale]

/-! ## Assets receive declared haircuts; liabilities remain payable in full -/

def collateralValue (collateralFactor amount rate : ℚ) : ℚ :=
  if 0 ≤ amount then collateralFactor * (amount * rate) else amount * rate

def collateralLower (band : FXInterval) (collateralFactor amount : ℚ) : ℚ :=
  collateralValue collateralFactor amount (lowerRate band amount)

theorem liability_not_discounted (collateralFactor amount rate : ℚ) (ha : amount ≤ 0) :
    collateralValue collateralFactor amount rate = amount * rate := by
  by_cases hz : amount = 0
  · simp [collateralValue, hz]
  · have hn : ¬ 0 ≤ amount := by intro hp; exact hz (le_antisymm ha hp)
    simp [collateralValue, hn]

theorem haircut_value_le_market (collateralFactor amount rate : ℚ) (hh : collateralFactor ≤ 1)
    (hr : 0 ≤ rate) : collateralValue collateralFactor amount rate ≤ amount * rate := by
  by_cases ha : 0 ≤ amount
  · simp only [collateralValue, ha, ↓reduceIte]
    have hprod := mul_nonneg ha hr
    simpa using mul_le_mul_of_nonneg_right hh hprod
  · simp [collateralValue, ha]

theorem collateral_factor_monotone (h₁ h₂ amount rate : ℚ) (hh : h₁ ≤ h₂) (hr : 0 ≤ rate) :
    collateralValue h₁ amount rate ≤ collateralValue h₂ amount rate := by
  by_cases ha : 0 ≤ amount
  · simp only [collateralValue, ha, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right hh (mul_nonneg ha hr)
  · simp [collateralValue, ha]

theorem collateral_lower_bound (band : FXInterval) (collateralFactor amount rate : ℚ)
    (hh : 0 ≤ collateralFactor) (hlo : band.lower ≤ rate) (hhi : rate ≤ band.upper) :
    collateralLower band collateralFactor amount ≤ collateralValue collateralFactor amount rate := by
  have hvalue := (signed_value_bounds band amount rate hlo hhi).1
  by_cases ha : 0 ≤ amount
  · simp only [collateralLower, collateralValue, ha, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hvalue hh
  · simpa only [collateralLower, collateralValue, lowerValue, ha, ↓reduceIte] using hvalue

/-- This sum is the declared linear collateral schedule, not an inferred keeper margin rule. -/
theorem portfolio_collateral_lower_bound (amount rates collateralFactors : I → ℚ)
    (bands : I → FXInterval) (hh : ∀ i, 0 ≤ collateralFactors i)
    (hinterval : ∀ i, (bands i).lower ≤ rates i ∧ rates i ≤ (bands i).upper) :
    (∑ i, collateralLower (bands i) (collateralFactors i) (amount i)) ≤
      ∑ i, collateralValue (collateralFactors i) (amount i) (rates i) := by
  exact Finset.sum_le_sum fun i _ => collateral_lower_bound (bands i) (collateralFactors i)
    (amount i) (rates i) (hh i) (hinterval i).1 (hinterval i).2

/-! ## Actual conversion and one booking of principal in transit -/

/-- With arbitrary valuation rates, the conversion contribution and both fee currencies are
explicit. Spread or FX risk cannot disappear inside a conservation claim. -/
theorem transfer_value_change (source destination quantity conversion sourceRate destinationRate
    sourceFee destinationFee : ℚ) :
    (source - quantity - sourceFee) * sourceRate +
        (destination + quantity * conversion - destinationFee) * destinationRate -
        (source * sourceRate + destination * destinationRate) =
      quantity * (conversion * destinationRate - sourceRate) -
        sourceFee * sourceRate - destinationFee * destinationRate := by ring

/-- At conversion-consistent valuation rates, principal is conserved and fees remain explicit. -/
theorem transfer_conservation_at_conversion (source destination quantity conversion
    sourceRate destinationRate sourceFee destinationFee : ℚ)
    (hcross : sourceRate = conversion * destinationRate) :
    (source - quantity - sourceFee) * sourceRate +
        (destination + quantity * conversion - destinationFee) * destinationRate =
      source * sourceRate + destination * destinationRate -
        sourceFee * sourceRate - destinationFee * destinationRate := by
  rw [hcross]
  ring

/-- Before the destination credit arrives, the principal is retained exactly once as escrow. -/
theorem transit_escrow_conservation (source destination quantity sourceFee
    sourceRate destinationRate : ℚ) :
    (source - quantity - sourceFee) * sourceRate + destination * destinationRate +
        quantity * sourceRate =
      source * sourceRate + destination * destinationRate - sourceFee * sourceRate := by ring

/-- Settlement replaces escrow by the destination credit, preserving principal value at the
declared conversion rate. Destination fees are then charged in their own currency. -/
theorem settlement_replaces_escrow (sourceAfter destination quantity conversion
    sourceRate destinationRate destinationFee : ℚ)
    (hcross : sourceRate = conversion * destinationRate) :
    sourceAfter * sourceRate +
        (destination + quantity * conversion - destinationFee) * destinationRate =
      (sourceAfter * sourceRate + destination * destinationRate + quantity * sourceRate) -
        destinationFee * destinationRate := by
  rw [hcross]
  ring

theorem retained_escrow_overstates_value (settledValue quantity sourceRate : ℚ)
    (hq : 0 < quantity) (hr : 0 < sourceRate) :
    settledValue < settledValue + quantity * sourceRate := by
  have := mul_pos hq hr
  linarith

/-! ## Exact positive and negative controls -/

def rateOneToTwo : FXInterval := ⟨1, 2, by norm_num, by norm_num⟩

theorem signed_endpoint_control :
    lowerValue rateOneToTwo 10 = 10 ∧ upperValue rateOneToTwo 10 = 20 ∧
      lowerValue rateOneToTwo (-10) = -20 ∧ upperValue rateOneToTwo (-10) = -10 := by
  norm_num [lowerValue, upperValue, lowerRate, upperRate, rateOneToTwo]

/-- Each marginal rate may lie in `[1,2]`, while joint structure excludes the lower corner. -/
theorem coupled_rate_lower_bound_is_strict (rates : Bool → ℚ)
    (hjoint : rates false + rates true = 3) :
    portfolioLower (fun _ : Bool => 1) (fun _ => rateOneToTwo) = 2 ∧
      portfolioValue (fun _ : Bool => 1) rates = 3 := by
  constructor
  · norm_num [portfolioLower, lowerValue, lowerRate, rateOneToTwo, Fintype.sum_bool]
  · simpa [portfolioValue, Fintype.sum_bool, add_comm] using hjoint

theorem haircutting_debt_overstates_collateral :
    collateralValue (1 / 2) (-10) 1 = -10 ∧
      (1 / 2 : ℚ) * ((-10) * 1) = -5 ∧ (-10 : ℚ) < -5 := by
  norm_num [collateralValue]

/-- Destination wealth, even converted at an exact rate, does not fund an empty source pool. -/
theorem converted_wealth_does_not_fund_source_pool :
    (0 : ℚ) * 2 + 10 - 1 * 2 ≥ 0 ∧ (0 : ℚ) - 1 < 0 := by norm_num

end SemArb.World.NumeraireBounds
