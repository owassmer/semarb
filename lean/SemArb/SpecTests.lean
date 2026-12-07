import SemArb.World.Amount
import Mathlib.Tactic.NormNum

/-!
# SpecTests: build-time verified primary-source numeric fee & funding checks (`Plan §5`)

Every worked numerical example from primary venue documentation is checked at Lean build time
against `SemArb.World.Amount`:
1. Rounding ties (`down`, `up`, `halfUp`, `halfEven`) across positive and negative half-integers;
2. Kalshi 7 July 2026 `KXMVE` combo maker (`M = 2 × 0.0175 = 0.035`): 100 contracts at `$0.50`
   rounds up to `$0.88`;
3. Kalshi direct-member `$0.0001` centicent order fee accumulator across three partial fills at
   `$0.33` (`0.0155 + 0.0155 + 0.0155 = 0.0465 = ⌈3 × 0.015477⌉_{0.0001}`);
4. Polymarket US `$0.01` banker's rounding (`halfEven`) multi-fill cap (`0.01 + 0.00 + 0.01 = 0.02`,
   reducing fill 2 without ever increasing any fill);
5. ForecastEx (`$0.01/ct`) and CME Event Contracts (`$0.02/ct`) with IBKR `whatIf` funding
   `qty × (limit + fee)`;
6. Multi-leg `Expr.overLegs` evaluation separating per-leg inputs from cause inputs.
-/

set_option autoImplicit false

namespace SemArb
namespace SpecTests

open SemArb.World

private def qOne : Quantum := ⟨1, by norm_num⟩
private def qCent : Quantum := ⟨1 / 100, by norm_num⟩
private def qCenticent : Quantum := ⟨1 / 10000, by norm_num⟩

/-- Positive and negative half-integer rounding ties (`down`, `up`, `halfUp`, `halfEven`). -/
theorem rounding_ties_exact :
    Rounding.down.apply qOne (1 / 2) = 0 ∧
    Rounding.up.apply qOne (1 / 2) = 1 ∧
    Rounding.halfUp.apply qOne (1 / 2) = 1 ∧
    Rounding.halfEven.apply qOne (1 / 2) = 0 ∧
    Rounding.halfEven.apply qOne (3 / 2) = 2 ∧
    Rounding.down.apply qOne (-1 / 2) = -1 ∧
    Rounding.up.apply qOne (-1 / 2) = 0 ∧
    Rounding.halfUp.apply qOne (-1 / 2) = 0 ∧
    Rounding.halfEven.apply qOne (-1 / 2) = 0 ∧
    Rounding.halfEven.apply qOne (-3 / 2) = -2 := by
  simp only [Rounding.apply, Rounding.steps, qOne]
  norm_num

private inductive FeeSlot where
  | fillPrice
  | fillQty
  deriving DecidableEq

/-- Kalshi `KXMVE` combo maker (`M = 2 × 0.0175 = 0.035`): 100 contracts at `$0.50` -> `$0.88`. -/
theorem kalshi_kxmve_combo_maker_100_at_50c :
    let expr : Expr FeeSlot Empty :=
      .round .up qCent
        (.mul (.mul (.mul (.const (7 / 200)) (.input .fillQty)) (.input .fillPrice))
              (.add (.const 1) (.neg (.input .fillPrice))))
    let env : FeeSlot → ℚ := fun
      | .fillPrice => 1 / 2
      | .fillQty => 100
    expr.eval env [] = 88 / 100 := by
  simp only [Expr.eval, Rounding.apply, Rounding.steps, qCent]
  norm_num

private def accumRoundUpStep (q : Quantum) (priorExact priorCharged exactFee : ℚ) : ℚ × ℚ × ℚ :=
  let nextExact := priorExact + exactFee
  let target := Rounding.up.apply q nextExact
  let delta := max 0 (target - priorCharged)
  (delta, nextExact, priorCharged + delta)

/-- Kalshi `$0.0001` centicent accumulator across three 1-contract fills at `$0.33` (`0.07` taker). -/
theorem kalshi_centicent_accumulator_three_fills :
    let exactFill : ℚ := (7 / 100) * 1 * (33 / 100) * (1 - 33 / 100)
    let (c1, e1, t1) := accumRoundUpStep qCenticent 0 0 exactFill
    let (c2, e2, t2) := accumRoundUpStep qCenticent e1 t1 exactFill
    let (c3, e3, t3) := accumRoundUpStep qCenticent e2 t2 exactFill
    c1 = 155 / 10000 ∧
    c2 = 155 / 10000 ∧
    c3 = 155 / 10000 ∧
    t3 = 465 / 10000 ∧
    t3 = Rounding.up.apply qCenticent e3 := by
  simp only [accumRoundUpStep, Rounding.apply, Rounding.steps, qCenticent]
  norm_num

private def cappedBankersStep (q : Quantum) (priorExact priorCharged exactFee : ℚ) : ℚ × ℚ × ℚ :=
  let nextExact := priorExact + exactFee
  let rawFill := Rounding.halfEven.apply q exactFee
  let capTotal := Rounding.halfEven.apply q nextExact
  let charged := min rawFill (max 0 (capTotal - priorCharged))
  (charged, nextExact, priorCharged + charged)

/-- Polymarket US `$0.01` banker's rounding multi-fill cap across three `$0.006` fills. -/
theorem pmus_bankers_multi_fill_cap_three_fills :
    let f : ℚ := 6 / 1000
    let (c1, e1, t1) := cappedBankersStep qCent 0 0 f
    let (c2, e2, t2) := cappedBankersStep qCent e1 t1 f
    let (c3, _e3, t3) := cappedBankersStep qCent e2 t2 f
    c1 = 1 / 100 ∧ c2 = 0 ∧ c3 = 1 / 100 ∧ t3 = 2 / 100 := by
  simp only [cappedBankersStep, Rounding.apply, Rounding.steps, qCent]
  norm_num

/-- ForecastEx (`$0.01/ct`) and CME Event Contracts (`$0.02/ct`) exact `whatIf` funding checks. -/
theorem ibkr_forecastex_and_cme_funding_exact :
    let fxFee := Rounding.up.apply qCent ((1 / 100) * 10)
    let fxNeed : ℚ := 10 * (47 / 100 + 1 / 100)
    let cmeFee := Rounding.up.apply qCent ((2 / 100) * 5)
    let cmeNeed : ℚ := 5 * (60 / 100 + 2 / 100)
    fxFee = 10 / 100 ∧ fxNeed = 480 / 100 ∧ cmeFee = 10 / 100 ∧ cmeNeed = 310 / 100 := by
  simp only [Rounding.apply, Rounding.steps, qCent]
  norm_num

/-- Multi-leg `Expr.overLegs` separates per-leg inputs from outer cause inputs. -/
theorem over_legs_sum_exact :
    let expr : Expr FeeSlot Bool :=
      .mul (.input .fillQty)
        (.overLegs .sum 0
          (.mul (.input (.inr false)) (.input (.inr true))))
    let env : FeeSlot → ℚ := fun
      | .fillPrice => 0
      | .fillQty => 4
    let legs : List (Bool → ℚ) :=
      [ (fun b => if b then 1 else 1),
        (fun b => if b then 1 else 1 / 2) ]
    expr.eval env legs = 6 := by
  simp only [Expr.eval, ScalarExpr.eval, LegCombine.fold, LegCombine.step, List.map, List.foldl,
    Sum.elim]
  norm_num

/-- Kalshi direct-member balance-alignment posting law (`sierra-prelive-c791237` §3):
2 contracts bought at `$0.981` in 200 × `0.01`-ct fills with `coeff = 0.07`, `$0.000001` microdollar
fee quantum, and `$0.0001` balance-alignment quantum debits EXACTLY `$1.9800` (`198 / 100`),
and 2 contracts bought at `$0.47` in 200 × `0.01`-ct fills has exact partition supremum `$0.9800`
(`98 / 100 ≥ 9750 / 10000`). -/
theorem kalshi_balance_aligned_posting_exact :
    let law : KeeperPostingLaw := {
      coeff := 7 / 100
      coeff_nonneg := by norm_num
      coeff_le_one := by norm_num
      feeMicroQuantum := ⟨1 / 1000000, by norm_num⟩
      alignQuantum := ⟨1 / 10000, by norm_num⟩
      minFillQty := 1 / 100
      minFillQty_pos := by norm_num
    }
    law.worstPartitionDebit (981 / 1000) (981 / 1000) 200 = 198 / 100 ∧
    law.worstPartitionDebit (47 / 100) (47 / 100) 200 = 98 / 100 := by
  refine ⟨kalshi_0981_200_fills_exact, ?_⟩
  dsimp only [KeeperPostingLaw.worstPartitionDebit, KeeperPostingLaw.atomicFillDebit,
    KeeperPostingLaw.fillAlignedDebit, quadraticRawFee, Rounding.apply, Rounding.steps]
  have h1 : ⌈(7 / 100 * (1 / 100) * (47 / 100) * (1 - 47 / 100) : ℚ) / (1 / 1000000)⌉ = 175 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [h1]
  have h2 : ⌈((1 / 100 : ℚ) * (47 / 100) + (1 / 1000000) * ((175 : ℤ) : ℚ)) / (1 / 10000)⌉ = 49 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [h2]
  norm_num

end SpecTests
end SemArb
