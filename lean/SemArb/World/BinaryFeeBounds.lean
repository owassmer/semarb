import SemArb.World.Amount

/-!
# Binary contract principal and quadratic fee bounds

For a binary contract with full payout `F > 0`, the raw quadratic fee is
`coeff * q * p * (F - p) / F`. Price improvement can increase the fee, but when
`0 ≤ coeff ≤ 1` it cannot increase the sum of principal outlay and raw fee.

The order bounds below allow arbitrary finite partial fills and a different fee rate on
every fill, provided every rate is nonnegative and no greater than the order's rate bound.
They impose no quantity grid, price tick, rounding rule, or machine representation assumption.
Rounding and stateful fee posting are separate from this raw principal-plus-fee bound.
-/

namespace SemArb
namespace World

/-- The raw quadratic fee for a binary contract whose full payout is `fullPayout`.
The funding bounds use this expression only when `fullPayout > 0`. -/
def quadraticRawFeeForPayout (fullPayout coeff p q : ℚ) : ℚ :=
  coeff * q * p * (fullPayout - p) / fullPayout

/-- At unit full payout this is the existing quadratic fee in `Amount`. -/
@[simp]
theorem quadraticRawFeeForPayout_one (coeff p q : ℚ) :
    quadraticRawFeeForPayout 1 coeff p q = quadraticRawFee coeff p q := by
  simp [quadraticRawFeeForPayout, quadraticRawFee]

/-- Normalize the price by the full payout and scale the unit-payout fee back to cash. -/
theorem quadraticRawFeeForPayout_eq_normalized
    {F : ℚ} (hF : F ≠ 0) (coeff p q : ℚ) :
    quadraticRawFeeForPayout F coeff p q =
      F * quadraticRawFee coeff (p / F) q := by
  unfold quadraticRawFeeForPayout quadraticRawFee
  field_simp [hF]

/-- The raw fee is homogeneous in fill quantity, including fractional quantities. -/
theorem quadraticRawFeeForPayout_mul_qty (F coeff p q m : ℚ) :
    quadraticRawFeeForPayout F coeff p (m * q) =
      m * quadraticRawFeeForPayout F coeff p q := by
  unfold quadraticRawFeeForPayout
  ring

/-- A nonnegative fee rate and an admissible binary price give a nonnegative raw fee. -/
theorem quadraticRawFeeForPayout_nonneg
    {F coeff p q : ℚ} (hF : 0 < F) (hc : 0 ≤ coeff) (hq : 0 ≤ q)
    (hp0 : 0 ≤ p) (hpF : p ≤ F) :
    0 ≤ quadraticRawFeeForPayout F coeff p q := by
  unfold quadraticRawFeeForPayout
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hc hq) hp0) (sub_nonneg.mpr hpF)) hF.le

/-- On the binary price interval, increasing the rate cannot decrease the raw fee. -/
theorem quadraticRawFeeForPayout_mono_rate
    {F coeff₁ coeff₂ p q : ℚ} (hF : 0 < F) (hq : 0 ≤ q)
    (hp0 : 0 ≤ p) (hpF : p ≤ F) (hc : coeff₁ ≤ coeff₂) :
    quadraticRawFeeForPayout F coeff₁ p q ≤
      quadraticRawFeeForPayout F coeff₂ p q := by
  have hbase : 0 ≤ q * p * (F - p) / F :=
    div_nonneg (mul_nonneg (mul_nonneg hq hp0) (sub_nonneg.mpr hpF)) hF.le
  have h := mul_le_mul_of_nonneg_right hc hbase
  convert h using 1 <;> unfold quadraticRawFeeForPayout <;> ring

/-- On a buy, a price improvement increases the raw fee by at most the principal saved.
This is the unit-payout Lipschitz theorem from `Amount`, transported by price normalization. -/
theorem quadraticRawFeeForPayout_buy_lip
    {F coeff p' p q : ℚ} (hF : 0 < F) (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (hpF : p ≤ F) (hle : p' ≤ p) :
    quadraticRawFeeForPayout F coeff p' q ≤
      quadraticRawFeeForPayout F coeff p q + q * (p - p') := by
  have hp1 : p / F ≤ 1 := (div_le_one hF).mpr hpF
  have hle' : p' / F ≤ p / F := (div_le_div_iff_of_pos_right hF).mpr hle
  have hscaled := mul_le_mul_of_nonneg_left
    (quadraticRawFee_buy_lip hc0 hc1 hq hp1 hle') hF.le
  calc
    quadraticRawFeeForPayout F coeff p' q =
        F * quadraticRawFee coeff (p' / F) q :=
      quadraticRawFeeForPayout_eq_normalized (ne_of_gt hF) coeff p' q
    _ ≤ F * (quadraticRawFee coeff (p / F) q + q * (p / F - p' / F)) := hscaled
    _ = quadraticRawFeeForPayout F coeff p q + q * (p - p') := by
      unfold quadraticRawFeeForPayout quadraticRawFee
      field_simp [ne_of_gt hF]

/-- On a collateralized sell, a price improvement increases the raw fee by at most the
principal saved. This transports the unit-payout theorem from `Amount`. -/
theorem quadraticRawFeeForPayout_sell_lip
    {F coeff p p' q : ℚ} (hF : 0 < F) (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (hp0 : 0 ≤ p) (hle : p ≤ p') :
    quadraticRawFeeForPayout F coeff p' q ≤
      quadraticRawFeeForPayout F coeff p q + q * (p' - p) := by
  have hp0' : 0 ≤ p / F := div_nonneg hp0 hF.le
  have hle' : p / F ≤ p' / F := (div_le_div_iff_of_pos_right hF).mpr hle
  have hscaled := mul_le_mul_of_nonneg_left
    (quadraticRawFee_sell_lip hc0 hc1 hq hp0' hle') hF.le
  calc
    quadraticRawFeeForPayout F coeff p' q =
        F * quadraticRawFee coeff (p' / F) q :=
      quadraticRawFeeForPayout_eq_normalized (ne_of_gt hF) coeff p' q
    _ ≤ F * (quadraticRawFee coeff (p / F) q + q * (p' / F - p / F)) := hscaled
    _ = quadraticRawFeeForPayout F coeff p q + q * (p' - p) := by
      unfold quadraticRawFeeForPayout quadraticRawFee
      field_simp [ne_of_gt hF]

/-- Combined buy principal and raw fee do not increase when the price improves. -/
theorem buy_outlay_plus_raw_fee_mono_for_payout
    {F coeff p' p q : ℚ} (hF : 0 < F) (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (hpF : p ≤ F) (hle : p' ≤ p) :
    q * p' + quadraticRawFeeForPayout F coeff p' q ≤
      q * p + quadraticRawFeeForPayout F coeff p q := by
  have h := quadraticRawFeeForPayout_buy_lip hF hc0 hc1 hq hpF hle
  linarith

/-- Combined collateralized-sell principal and raw fee do not increase when the price improves. -/
theorem sell_outlay_plus_raw_fee_anti_for_payout
    {F coeff p p' q : ℚ} (hF : 0 < F) (hc0 : 0 ≤ coeff) (hc1 : coeff ≤ 1)
    (hq : 0 ≤ q) (hp0 : 0 ≤ p) (hle : p ≤ p') :
    q * (F - p') + quadraticRawFeeForPayout F coeff p' q ≤
      q * (F - p) + quadraticRawFeeForPayout F coeff p q := by
  have h := quadraticRawFeeForPayout_sell_lip hF hc0 hc1 hq hp0 hle
  linarith

/-- A buy fill may improve both its price and its fee rate from the order's bounds. -/
theorem buy_outlay_plus_raw_fee_le_for_payout
    {F coeff rate p limit q : ℚ} (hF : 0 < F) (hc : 0 ≤ coeff ∧ coeff ≤ 1)
    (hq : 0 ≤ q) (hp0 : 0 ≤ p) (hp : p ≤ limit) (hlimit : limit ≤ F)
    (hrate : 0 ≤ rate ∧ rate ≤ coeff) :
    q * p + quadraticRawFeeForPayout F rate p q ≤
      q * limit + quadraticRawFeeForPayout F coeff limit q := by
  have hfee := quadraticRawFeeForPayout_mono_rate
    (F := F) (coeff₁ := rate) (coeff₂ := coeff) (p := p) (q := q)
    hF hq hp0 (hp.trans hlimit) hrate.2
  calc
    q * p + quadraticRawFeeForPayout F rate p q ≤
        q * p + quadraticRawFeeForPayout F coeff p q :=
      add_le_add le_rfl hfee
    _ ≤ q * limit + quadraticRawFeeForPayout F coeff limit q :=
      buy_outlay_plus_raw_fee_mono_for_payout hF hc.1 hc.2 hq hlimit hp

/-- A collateralized sell fill may improve both its price and its fee rate from the
order's bounds. -/
theorem sell_outlay_plus_raw_fee_le_for_payout
    {F coeff rate p limit q : ℚ} (hF : 0 < F) (hc : 0 ≤ coeff ∧ coeff ≤ 1)
    (hq : 0 ≤ q) (hlimit : 0 ≤ limit) (hp : limit ≤ p) (hpF : p ≤ F)
    (hrate : 0 ≤ rate ∧ rate ≤ coeff) :
    q * (F - p) + quadraticRawFeeForPayout F rate p q ≤
      q * (F - limit) + quadraticRawFeeForPayout F coeff limit q := by
  have hfee := quadraticRawFeeForPayout_mono_rate
    (F := F) (coeff₁ := rate) (coeff₂ := coeff) (p := p) (q := q)
    hF hq (hlimit.trans hp) hpF hrate.2
  calc
    q * (F - p) + quadraticRawFeeForPayout F rate p q ≤
        q * (F - p) + quadraticRawFeeForPayout F coeff p q :=
      add_le_add le_rfl hfee
    _ ≤ q * (F - limit) + quadraticRawFeeForPayout F coeff limit q :=
      sell_outlay_plus_raw_fee_anti_for_payout hF hc.1 hc.2 hq hlimit hp

private theorem sum_le_quantity_mul
    {ι : Type*} (fills : List ι) (quantity value : ι → ℚ) (unitBound : ℚ)
    (h : ∀ f ∈ fills, value f ≤ quantity f * unitBound) :
    (fills.map value).sum ≤ (fills.map quantity).sum * unitBound := by
  induction fills with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (h f (List.mem_cons_self ..))
      (ih (fun g hg => h g (List.mem_cons_of_mem f hg)))

/-- An arbitrary finite partial-fill history for a buy is bounded by the ordered quantity
at the limit and the maximum fee rate. Each fill may have its own rate and improved price.
The index type is unrestricted, so callers can use their existing fill records. -/
theorem buy_outlay_plus_raw_fee_sum_le
    {ι : Type*} (fills : List ι) (quantity price rate : ι → ℚ)
    {F coeff limit Q : ℚ} (hF : 0 < F) (hc : 0 ≤ coeff ∧ coeff ≤ 1)
    (hlimit : 0 ≤ limit ∧ limit ≤ F)
    (hfills : ∀ f ∈ fills,
      0 ≤ quantity f ∧ 0 ≤ price f ∧ price f ≤ limit ∧
        0 ≤ rate f ∧ rate f ≤ coeff)
    (hquantity : (fills.map quantity).sum ≤ Q) :
    (fills.map fun f => quantity f * price f +
      quadraticRawFeeForPayout F (rate f) (price f) (quantity f)).sum ≤
        Q * limit + quadraticRawFeeForPayout F coeff limit Q := by
  have hunit : 0 ≤ limit + quadraticRawFeeForPayout F coeff limit 1 :=
    add_nonneg hlimit.1
      (quadraticRawFeeForPayout_nonneg hF hc.1 (by norm_num) hlimit.1 hlimit.2)
  calc
    (fills.map fun f => quantity f * price f +
        quadraticRawFeeForPayout F (rate f) (price f) (quantity f)).sum ≤
        (fills.map quantity).sum *
          (limit + quadraticRawFeeForPayout F coeff limit 1) := by
      apply sum_le_quantity_mul
      intro f hf
      obtain ⟨hq, hp0, hp, hr0, hr⟩ := hfills f hf
      have h := buy_outlay_plus_raw_fee_le_for_payout hF hc hq hp0 hp hlimit.2
        ⟨hr0, hr⟩
      convert h using 1
      unfold quadraticRawFeeForPayout
      ring
    _ ≤ Q * (limit + quadraticRawFeeForPayout F coeff limit 1) :=
      mul_le_mul_of_nonneg_right hquantity hunit
    _ = Q * limit + quadraticRawFeeForPayout F coeff limit Q := by
      unfold quadraticRawFeeForPayout
      ring

/-- An arbitrary finite partial-fill history for a collateralized sell is bounded by the
ordered quantity at the limit and the maximum fee rate. Fee roles may differ on every fill. -/
theorem sell_outlay_plus_raw_fee_sum_le
    {ι : Type*} (fills : List ι) (quantity price rate : ι → ℚ)
    {F coeff limit Q : ℚ} (hF : 0 < F) (hc : 0 ≤ coeff ∧ coeff ≤ 1)
    (hlimit : 0 ≤ limit ∧ limit ≤ F)
    (hfills : ∀ f ∈ fills,
      0 ≤ quantity f ∧ limit ≤ price f ∧ price f ≤ F ∧
        0 ≤ rate f ∧ rate f ≤ coeff)
    (hquantity : (fills.map quantity).sum ≤ Q) :
    (fills.map fun f => quantity f * (F - price f) +
      quadraticRawFeeForPayout F (rate f) (price f) (quantity f)).sum ≤
        Q * (F - limit) + quadraticRawFeeForPayout F coeff limit Q := by
  have hunit : 0 ≤ F - limit + quadraticRawFeeForPayout F coeff limit 1 :=
    add_nonneg (sub_nonneg.mpr hlimit.2)
      (quadraticRawFeeForPayout_nonneg hF hc.1 (by norm_num) hlimit.1 hlimit.2)
  calc
    (fills.map fun f => quantity f * (F - price f) +
        quadraticRawFeeForPayout F (rate f) (price f) (quantity f)).sum ≤
        (fills.map quantity).sum *
          (F - limit + quadraticRawFeeForPayout F coeff limit 1) := by
      apply sum_le_quantity_mul
      intro f hf
      obtain ⟨hq, hp, hpF, hr0, hr⟩ := hfills f hf
      have h := sell_outlay_plus_raw_fee_le_for_payout hF hc hq hlimit.1 hp hpF
        ⟨hr0, hr⟩
      convert h using 1
      unfold quadraticRawFeeForPayout
      ring
    _ ≤ Q * (F - limit + quadraticRawFeeForPayout F coeff limit 1) :=
      mul_le_mul_of_nonneg_right hquantity hunit
    _ = Q * (F - limit) + quadraticRawFeeForPayout F coeff limit Q := by
      unfold quadraticRawFeeForPayout
      ring

end World
end SemArb
