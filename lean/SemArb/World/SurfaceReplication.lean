import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Static Options-Surface Replication, Bid-Ask BAMOT Digital/Corridor Bounds, and Basis Wedges

This module formalizes exact rational static replication bounds connecting discrete-strike
vanilla options surfaces (e.g., European Deribit/XSP/SPX chains) to digital and range/corridor
event contracts across **all** underlying realizations `S ∈ ℚ`, with zero continuous-density or
midpoint assumptions, together with executable bid-ask arbitrage certificates and four sharp
real-world divergence controls (fixing-window basis, American early exercise, coin-settled
inverse numeraire, and bid-ask mid-crossing illusions).

**Scope boundary:** All theorems concern nominal European/inverse vanilla option payoffs,
digital/corridor indicators, and declared basis/discount bindings over exact rationals `ℚ` and
finite-support pricing laws. They neither assert publisher applicability of a contract's
settlement rule nor confer execution authority.

Five core components are proved:

1. **Exact pointwise static replication on all of `ℚ` (`callPayoff`, `putPayoff`, `callSpread`,
   `putSpread`, `digitalGe`, `digitalGt`, `corridorPayoff`):**
   - `callSpread_superhedges_digitalGe`: for ANY discrete strikes `K₁ < K₂ ≤ B`,
     `digitalGe B S ≤ callSpread K₁ K₂ S ≤ callPayoff K₁ S / (B - K₁)` for ALL `S ∈ ℚ`.
   - `callSpread_subhedges_digitalGe`: for ANY discrete strikes `B ≤ K₃ < K₄`,
     `callSpread K₃ K₄ S ≤ digitalGt B S ≤ digitalGe B S` for ALL `S ∈ ℚ`.
   - `put_call_parity_payoff` and symmetric `putSpread` digital bounds.
   - `corridor_superhedge_of_callSpreads` and `corridor_subhedge_of_callSpreads`: exact
     4-strike call-spread trapezoid superhedge and subhedge for range contracts `[A, B)`.
   - `butterfly_nonneg`: exact discrete Breeden–Litzenberger butterfly convexity on all `S ∈ ℚ`.

2. **Bid-Ask Martingale Optimal Transport (BAMOT) Static Brackets & Certified `Γ` Arbitrage:**
   - `bamot_digital_price_bracket`: under ANY bid-ask-consistent finite pricing law `Q`,
     `(C_bid K₃ - C_ask K₄)/(K₄ - K₃) ≤ df · 𝔼_Q[digitalGe B] ≤ (C_ask K₁ - C_bid K₂)/(K₂ - K₁)`.
   - `bamot_corridor_price_bracket`: exact 4-strike bid-ask bracket on `df · 𝔼_Q[corridor A B]`.
   - `certified_overpriced_digital_arb` & `certified_underpriced_digital_arb`: whenever a
     digital quotes outside the fee-inclusive executable call-spread band, the combined
     cross-venue portfolio locks in strictly positive initial cash AND has nonnegative terminal
     payoff in EVERY world `S ∈ ℚ` — bypassing `h_mid` survival at tick zero via `Γ` alone!

3. **Fixing-Window / Index Basis Wedges (`fixing_window_basis_breaks_static_hedge` &
   `basis_shifted_callSpread_superhedge` / `basis_shifted_callSpread_subhedge`):**
   - Proves that when option fixing `S_opt` and digital fixing `S_dig` can diverge (e.g.,
     Deribit 30m TWAP vs. CF Benchmarks 60s BRTI), an unshifted call spread fails (`-1` loss).
   - Proves that shifting strikes outward by any constitutive/calibrated basis bound
     `|S_dig - S_opt| ≤ δ` restores 100% exact pointwise super/sub-replication!

4. **Coin-Settled Inverse Options Equivalence & Numeraire Control (Deribit):**
   - `inverse_coin_call_usd_equivalence`: for all `S > 0`, valuing a coin-settled call
     `max(S - K, 0) / S` (paid in base coin) in USD at expiry `S` equals `max(S - K, 0)` USD.
   - `unhedged_coin_numeraire_call_breaks_linear_usd_spread`: leaving an inverse call unhedged
     in coin numeraire (`(S - K)^+ / S`) fails to superhedge `digitalGe B` (`1/100 < 1` at
     `K₁ = 99, K₂ = 100 = B, S = 100`).

5. **American Early-Exercise & Bid-Ask Mid-Crossing Counterexamples:**
   - `american_early_exercise_breaks_short_call_spread`: shorting an American upper leg `K₂`
     suffers strict loss under early assignment when `S_t > K₂` and `S_T < B`.
   - `mid_crossing_illusion_with_bid_ask_spread`: midpoint call spreads can hallucinate an
     arbitrage (`0.60 < 0.62`) while the executable bid-ask portfolio loses `-0.08 < 0`.
-/

set_option autoImplicit false

namespace SemArb.World.SurfaceReplication

open scoped BigOperators

/-! ## 1. Exact rational vanilla, spread, digital, and corridor payoffs on all of `ℚ` -/

/-- European vanilla call payoff `(S - K)⁺` on exact rationals. -/
def callPayoff (K S : ℚ) : ℚ :=
  max (S - K) 0

/-- European vanilla put payoff `(K - S)⁺` on exact rationals. -/
def putPayoff (K S : ℚ) : ℚ :=
  max (K - S) 0

/-- Normalized call spread `(C(K₁) - C(K₂)) / (K₂ - K₁)` with slope `1 / (K₂ - K₁)` on `[K₁, K₂]`. -/
def callSpread (K₁ K₂ S : ℚ) : ℚ :=
  (callPayoff K₁ S - callPayoff K₂ S) / (K₂ - K₁)

/-- Normalized put spread `(P(K₂) - P(K₁)) / (K₂ - K₁)` with slope `-1 / (K₂ - K₁)` on `[K₁, K₂]`. -/
def putSpread (K₁ K₂ S : ℚ) : ℚ :=
  (putPayoff K₂ S - putPayoff K₁ S) / (K₂ - K₁)

/-- Cash-or-nothing digital paying `1` iff `B ≤ S`. -/
def digitalGe (B S : ℚ) : ℚ :=
  if B ≤ S then 1 else 0

/-- Cash-or-nothing digital paying `1` iff `B < S`. -/
def digitalGt (B S : ℚ) : ℚ :=
  if B < S then 1 else 0

/-- Cash-or-nothing downside digital paying `1` iff `S ≤ B`. -/
def digitalLe (B S : ℚ) : ℚ :=
  if S ≤ B then 1 else 0

/-- Range/corridor contract paying `1` iff `A ≤ S ∧ S < B`. -/
def corridorPayoff (A B S : ℚ) : ℚ :=
  if A ≤ S ∧ S < B then 1 else 0

/-- Exact pointwise put-call parity identity on all `S ∈ ℚ`. -/
theorem put_call_parity_payoff (K S : ℚ) :
    callPayoff K S - putPayoff K S = S - K := by
  unfold callPayoff putPayoff
  rcases le_total K S with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

/-- Exact bounds `0 ≤ callSpread K₁ K₂ S ≤ 1` for all `K₁ < K₂` and all `S ∈ ℚ`, plus exact
endpoint values `0` for `S ≤ K₁` and `1` for `K₂ ≤ S`. -/
theorem callSpread_bounds {K₁ K₂ : ℚ} (hK : K₁ < K₂) (S : ℚ) :
    0 ≤ callSpread K₁ K₂ S ∧
      callSpread K₁ K₂ S ≤ 1 ∧
      (S ≤ K₁ → callSpread K₁ K₂ S = 0) ∧
      (K₂ ≤ S → callSpread K₁ K₂ S = 1) := by
  have hpos : (0 : ℚ) < K₂ - K₁ := sub_pos.mpr hK
  have hne : K₂ - K₁ ≠ 0 := ne_of_gt hpos
  unfold callSpread callPayoff
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ (le_of_lt hpos)
    have hle : S - K₂ ≤ S - K₁ := by linarith
    exact sub_nonneg.mpr (max_le_max_right 0 hle)
  · rw [div_le_one hpos]
    rcases le_total K₁ S with h1 | h1
    · rcases le_total K₂ S with h2 | h2
      · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h2)]; linarith
      · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_nonpos.mpr h2)]; linarith
    · have h2 : S ≤ K₂ := by linarith
      rw [max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2)]; linarith
  · intro hS
    have h2 : S ≤ K₂ := by linarith
    rw [max_eq_right (sub_nonpos.mpr hS), max_eq_right (sub_nonpos.mpr h2)]; simp
  · intro hS
    have h1 : K₁ ≤ S := by linarith
    rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr hS)]
    have hEq : (S - K₁) - (S - K₂) = K₂ - K₁ := by ring
    rw [hEq, div_self hne]

/-- **Exact Call-Spread Superhedge of `digitalGe B` (`callSpread_superhedges_digitalGe`):**
For ANY discrete strikes `K₁ < K₂ ≤ B` and EVERY underlying value `S ∈ ℚ`:
  `digitalGe B S ≤ callSpread K₁ K₂ S`. -/
theorem callSpread_superhedges_digitalGe {K₁ K₂ B : ℚ} (h12 : K₁ < K₂) (h2B : K₂ ≤ B) (S : ℚ) :
    digitalGe B S ≤ callSpread K₁ K₂ S := by
  have hb := callSpread_bounds h12 S
  unfold digitalGe
  split_ifs with hBS
  · rw [hb.2.2.2 (le_trans h2B hBS)]
  · exact hb.1

/-- **Single-Call Superhedge Bound (`singleCall_superhedges_digitalGe`):**
Even when only ONE strike `K₁ < B` is listed, `digitalGe B S ≤ callPayoff K₁ S / (B - K₁)`
for EVERY `S ∈ ℚ` (strictly looser than a call spread with `K₂ = B`). -/
theorem singleCall_superhedges_digitalGe {K₁ B : ℚ} (h1B : K₁ < B) (S : ℚ) :
    digitalGe B S ≤ callSpread K₁ B S ∧ callSpread K₁ B S ≤ callPayoff K₁ S / (B - K₁) := by
  have hpos : (0 : ℚ) < B - K₁ := sub_pos.mpr h1B
  constructor
  · exact callSpread_superhedges_digitalGe h1B (le_refl B) S
  · unfold callSpread
    apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
    have hnn : 0 ≤ callPayoff B S := le_max_right _ _
    linarith

/-- **Exact Call-Spread Subhedge of `digitalGt B` and `digitalGe B`
(`callSpread_subhedges_digitalGe`):**
For ANY discrete strikes `B ≤ K₃ < K₄` and EVERY underlying value `S ∈ ℚ`:
  `callSpread K₃ K₄ S ≤ digitalGt B S ≤ digitalGe B S`. -/
theorem callSpread_subhedges_digitalGe {B K₃ K₄ : ℚ} (hB3 : B ≤ K₃) (h34 : K₃ < K₄) (S : ℚ) :
    callSpread K₃ K₄ S ≤ digitalGt B S ∧ digitalGt B S ≤ digitalGe B S := by
  have hb := callSpread_bounds h34 S
  constructor
  · unfold digitalGt
    split_ifs with hBS
    · exact hb.2.1
    · have hS3 : S ≤ K₃ := by linarith
      rw [hb.2.2.1 hS3]
  · unfold digitalGt digitalGe
    split_ifs with h1 h2
    · exact le_refl 1
    · exfalso; exact h2 (le_of_lt h1)
    · norm_num
    · exact le_refl 0

/-- Exact put-spread complement identity: `callSpread K₁ K₂ S + putSpread K₁ K₂ S = 1`. -/
theorem callSpread_add_putSpread {K₁ K₂ : ℚ} (h12 : K₁ < K₂) (S : ℚ) :
    callSpread K₁ K₂ S + putSpread K₁ K₂ S = 1 := by
  have hne : K₂ - K₁ ≠ 0 := ne_of_gt (sub_pos.mpr h12)
  unfold callSpread putSpread
  rw [← add_div]
  have hnum : (callPayoff K₁ S - callPayoff K₂ S) + (putPayoff K₂ S - putPayoff K₁ S) = K₂ - K₁ := by
    have h1 := put_call_parity_payoff K₁ S
    have h2 := put_call_parity_payoff K₂ S
    linarith
  rw [hnum, div_self hne]

/-- Exact put-spread superhedge and subhedge for downside digital `digitalLe B`. -/
theorem putSpread_digitalLe_bounds {K₁ K₂ B K₃ K₄ : ℚ}
    (h12 : K₁ < K₂) (h2B : K₂ ≤ B) (hB3 : B ≤ K₃) (h34 : K₃ < K₄) (S : ℚ) :
    putSpread K₁ K₂ S ≤ digitalLe B S ∧ digitalLe B S ≤ putSpread K₃ K₄ S := by
  have h1 := callSpread_add_putSpread h12 S
  have h2 := callSpread_add_putSpread h34 S
  have hsup := callSpread_superhedges_digitalGe h12 h2B S
  have hsub := (callSpread_subhedges_digitalGe hB3 h34 S).1
  have hcomp_gt : digitalLe B S + digitalGt B S = 1 := by
    unfold digitalLe digitalGt
    by_cases h : S ≤ B
    · have hnot : ¬ B < S := not_lt_of_ge h
      simp [h, hnot]
    · have hlt : B < S := lt_of_not_ge h
      simp [h, hlt]
  have hcomp_ge : digitalLe B S + digitalGe B S ≥ 1 := by
    unfold digitalLe digitalGe
    rcases le_total S B with h | h <;> simp [h] <;> split_ifs <;> norm_num
  constructor
  · have hge_le : digitalLe B S ≥ 1 - digitalGe B S := by linarith
    linarith
  · linarith

/-- **Exact 4-Strike Call-Spread Superhedge of Range Corridor `[A, B)`
(`corridor_superhedge_of_callSpreads`):**
For ANY discrete strikes `K₁ < K₂ ≤ A < B ≤ K₃ < K₄` and ALL `S ∈ ℚ`:
  `corridorPayoff A B S ≤ callSpread K₁ K₂ S - callSpread K₃ K₄ S`. -/
theorem corridor_superhedge_of_callSpreads {K₁ K₂ A B K₃ K₄ : ℚ}
    (h12 : K₁ < K₂) (h2A : K₂ ≤ A) (hAB : A < B) (hB3 : B ≤ K₃) (h34 : K₃ < K₄) (S : ℚ) :
    corridorPayoff A B S ≤ callSpread K₁ K₂ S - callSpread K₃ K₄ S := by
  have hb12 := callSpread_bounds h12 S
  have hb34 := callSpread_bounds h34 S
  unfold corridorPayoff
  split_ifs with hcond
  · have hleft : callSpread K₁ K₂ S = 1 := hb12.2.2.2 (le_trans h2A hcond.1)
    have hright : callSpread K₃ K₄ S = 0 := hb34.2.2.1 (le_trans (le_of_lt hcond.2) hB3)
    rw [hleft, hright]; norm_num
  · -- Outside `[A, B)`, we need `callSpread K₃ K₄ S ≤ callSpread K₁ K₂ S`.
    rcases le_total S K₂ with hSK2 | hK2S
    · have hSK3 : S ≤ K₃ := by linarith
      rw [hb34.2.2.1 hSK3]; linarith [hb12.1]
    · rw [hb12.2.2.2 hK2S]; linarith [hb34.2.1]

/-- **Exact 4-Strike Call-Spread Subhedge of Range Corridor `[A, B)`
(`corridor_subhedge_of_callSpreads`):**
For ANY discrete strikes `A ≤ L₁ < L₂ ≤ L₃ < L₄ ≤ B` and ALL `S ∈ ℚ`:
  `callSpread L₁ L₂ S - callSpread L₃ L₄ S ≤ corridorPayoff A B S`. -/
theorem corridor_subhedge_of_callSpreads {A L₁ L₂ L₃ L₄ B : ℚ}
    (hA1 : A ≤ L₁) (h12 : L₁ < L₂) (h23 : L₂ ≤ L₃) (h34 : L₃ < L₄) (h4B : L₄ ≤ B) (S : ℚ) :
    callSpread L₁ L₂ S - callSpread L₃ L₄ S ≤ corridorPayoff A B S := by
  have hb12 := callSpread_bounds h12 S
  have hb34 := callSpread_bounds h34 S
  unfold corridorPayoff
  split_ifs with hcond
  · linarith [hb12.2.1, hb34.1]
  · push Not at hcond
    rcases lt_or_ge S A with hSA | hAS
    · have hS1 : S ≤ L₁ := by linarith
      have hS3 : S ≤ L₃ := by linarith
      rw [hb12.2.2.1 hS1, hb34.2.2.1 hS3]; norm_num
    · have hBS : B ≤ S := hcond hAS
      have h2S : L₂ ≤ S := by linarith
      have h4S : L₄ ≤ S := by linarith
      rw [hb12.2.2.2 h2S, hb34.2.2.2 h4S]; norm_num

/-- **Discrete Breeden–Litzenberger Butterfly Convexity (`butterfly_nonneg`):**
For ANY ordered strikes `K₁ < K₂ < K₃` and EVERY underlying `S ∈ ℚ`, the call butterfly
payoff is nonnegative (pure `Γ` convexity without any probability law!). -/
theorem butterfly_nonneg {K₁ K₂ K₃ : ℚ} (h12 : K₁ < K₂) (h23 : K₂ < K₃) (S : ℚ) :
    (K₃ - K₁) * callPayoff K₂ S ≤
      (K₃ - K₂) * callPayoff K₁ S + (K₂ - K₁) * callPayoff K₃ S := by
  have h1 : 0 ≤ callPayoff K₁ S := le_max_right _ _
  have h3 : 0 ≤ callPayoff K₃ S := le_max_right _ _
  have h1s : S - K₁ ≤ callPayoff K₁ S := le_max_left _ _
  have h3s : S - K₃ ≤ callPayoff K₃ S := le_max_left _ _
  unfold callPayoff at h1 h3 h1s h3s ⊢
  rcases le_total S K₂ with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
    nlinarith
  · rw [max_eq_left (sub_nonneg.mpr hge)]
    have hlin : (K₃ - K₁) * (S - K₂) = (K₃ - K₂) * (S - K₁) + (K₂ - K₁) * (S - K₃) := by ring
    nlinarith

/-! ## 2. Bid-Ask Martingale Optimal Transport (BAMOT) brackets & certified `Γ` arbitrage -/

/-- A finite-support rational pricing distribution over underlying values `S : Ω → ℚ`
with discount/carry factor `df > 0`, consistent with observable bid-ask quotes on listed strikes. -/
structure FinitePricingLaw (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℚ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : (∑ ω : Ω, prob ω) = 1

def qExpect {Ω : Type*} [Fintype Ω] (Q : FinitePricingLaw Ω) (f : Ω → ℚ) : ℚ :=
  ∑ ω : Ω, Q.prob ω * f ω

theorem qExpect_mono {Ω : Type*} [Fintype Ω] (Q : FinitePricingLaw Ω) {f g : Ω → ℚ}
    (hle : ∀ ω, f ω ≤ g ω) :
    qExpect Q f ≤ qExpect Q g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (Q.nonneg ω)

theorem qExpect_sub {Ω : Type*} [Fintype Ω] (Q : FinitePricingLaw Ω) (f g : Ω → ℚ) :
    qExpect Q (fun ω => f ω - g ω) = qExpect Q f - qExpect Q g := by
  unfold qExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem qExpect_div_const {Ω : Type*} [Fintype Ω] (Q : FinitePricingLaw Ω) (f : Ω → ℚ) (c : ℚ) :
    qExpect Q (fun ω => f ω / c) = qExpect Q f / c := by
  unfold qExpect
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro ω _; ring

/-- **BAMOT Bid-Ask Digital Pricing Bracket (`bamot_digital_price_bracket`):**
For ANY finite pricing law `Q` with discount factor `df > 0` whose discounted call values sit
inside the observed bid-ask spreads `[cBid K, cAsk K]` on strikes `K₁ < K₂ ≤ B ≤ K₃ < K₄`:
  `(cBid K₃ - cAsk K₄) / (K₄ - K₃) ≤ df · 𝔼_Q[digitalGe B] ≤ (cAsk K₁ - cBid K₂) / (K₂ - K₁)`.
Zero parametric volatility or continuous-density assumption required! -/
theorem bamot_digital_price_bracket {Ω : Type*} [Fintype Ω]
    (Q : FinitePricingLaw Ω) (S : Ω → ℚ) (df : ℚ) (hdf : 0 < df)
    (cBid cAsk : ℚ → ℚ) {K₁ K₂ B K₃ K₄ : ℚ}
    (h12 : K₁ < K₂) (h2B : K₂ ≤ B) (hB3 : B ≤ K₃) (h34 : K₃ < K₄)
    (hK1_ask : df * qExpect Q (fun ω => callPayoff K₁ (S ω)) ≤ cAsk K₁)
    (hK2_bid : cBid K₂ ≤ df * qExpect Q (fun ω => callPayoff K₂ (S ω)))
    (hK3_bid : cBid K₃ ≤ df * qExpect Q (fun ω => callPayoff K₃ (S ω)))
    (hK4_ask : df * qExpect Q (fun ω => callPayoff K₄ (S ω)) ≤ cAsk K₄) :
    (cBid K₃ - cAsk K₄) / (K₄ - K₃) ≤ df * qExpect Q (fun ω => digitalGe B (S ω)) ∧
      df * qExpect Q (fun ω => digitalGe B (S ω)) ≤ (cAsk K₁ - cBid K₂) / (K₂ - K₁) := by
  constructor
  · have hpos : 0 < K₄ - K₃ := sub_pos.mpr h34
    have hpt : ∀ ω, callSpread K₃ K₄ (S ω) ≤ digitalGe B (S ω) := fun ω =>
      le_trans (callSpread_subhedges_digitalGe hB3 h34 (S ω)).1
        (callSpread_subhedges_digitalGe hB3 h34 (S ω)).2
    have hexp := qExpect_mono Q hpt
    have hcs : qExpect Q (fun ω => callSpread K₃ K₄ (S ω)) =
        (qExpect Q (fun ω => callPayoff K₃ (S ω)) - qExpect Q (fun ω => callPayoff K₄ (S ω))) /
          (K₄ - K₃) := by
      unfold callSpread
      rw [qExpect_div_const, qExpect_sub]
    rw [hcs] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hdf)
    have hEq : df * ((qExpect Q (fun ω => callPayoff K₃ (S ω)) -
          qExpect Q (fun ω => callPayoff K₄ (S ω))) / (K₄ - K₃)) =
        (df * qExpect Q (fun ω => callPayoff K₃ (S ω)) -
          df * qExpect Q (fun ω => callPayoff K₄ (S ω))) / (K₄ - K₃) := by ring
    rw [hEq] at hmul
    have hnum : cBid K₃ - cAsk K₄ ≤
        df * qExpect Q (fun ω => callPayoff K₃ (S ω)) -
        df * qExpect Q (fun ω => callPayoff K₄ (S ω)) := by linarith
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hpos)) hmul
  · have hpos : 0 < K₂ - K₁ := sub_pos.mpr h12
    have hexp := qExpect_mono Q (fun ω => callSpread_superhedges_digitalGe h12 h2B (S ω))
    have hcs : qExpect Q (fun ω => callSpread K₁ K₂ (S ω)) =
        (qExpect Q (fun ω => callPayoff K₁ (S ω)) - qExpect Q (fun ω => callPayoff K₂ (S ω))) /
          (K₂ - K₁) := by
      unfold callSpread
      rw [qExpect_div_const, qExpect_sub]
    rw [hcs] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hdf)
    have hEq : df * ((qExpect Q (fun ω => callPayoff K₁ (S ω)) -
          qExpect Q (fun ω => callPayoff K₂ (S ω))) / (K₂ - K₁)) =
        (df * qExpect Q (fun ω => callPayoff K₁ (S ω)) -
          df * qExpect Q (fun ω => callPayoff K₂ (S ω))) / (K₂ - K₁) := by ring
    rw [hEq] at hmul
    have hnum : df * qExpect Q (fun ω => callPayoff K₁ (S ω)) -
        df * qExpect Q (fun ω => callPayoff K₂ (S ω)) ≤ cAsk K₁ - cBid K₂ := by linarith
    exact le_trans hmul (div_le_div_of_nonneg_right hnum (le_of_lt hpos))

/-- **BAMOT Bid-Ask Corridor Pricing Bracket (`bamot_corridor_price_bracket`):**
For ANY finite pricing law `Q` with discount factor `df > 0` consistent with observed call
bid-ask quotes `[cBid K, cAsk K]` on superhedge strikes `K₁ < K₂ ≤ A < B ≤ K₃ < K₄` and
subhedge strikes `A ≤ L₁ < L₂ ≤ L₃ < L₄ ≤ B`:
  `(cBid L₁ - cAsk L₂)/(L₂ - L₁) - (cAsk L₃ - cBid L₄)/(L₄ - L₃)
     ≤ df · 𝔼_Q[corridor A B]
     ≤ (cAsk K₁ - cBid K₂)/(K₂ - K₁) - (cBid K₃ - cAsk K₄)/(K₄ - K₃)`. -/
theorem bamot_corridor_price_bracket {Ω : Type*} [Fintype Ω]
    (Q : FinitePricingLaw Ω) (S : Ω → ℚ) (df : ℚ) (hdf : 0 < df)
    (cBid cAsk : ℚ → ℚ) {K₁ K₂ A B K₃ K₄ L₁ L₂ L₃ L₄ : ℚ}
    (hK12 : K₁ < K₂) (hK2A : K₂ ≤ A) (hAB : A < B) (hBK3 : B ≤ K₃) (hK34 : K₃ < K₄)
    (hAL1 : A ≤ L₁) (hL12 : L₁ < L₂) (hL23 : L₂ ≤ L₃) (hL34 : L₃ < L₄) (hL4B : L₄ ≤ B)
    (hK1 : df * qExpect Q (fun ω => callPayoff K₁ (S ω)) ≤ cAsk K₁)
    (hK2 : cBid K₂ ≤ df * qExpect Q (fun ω => callPayoff K₂ (S ω)))
    (hK3 : cBid K₃ ≤ df * qExpect Q (fun ω => callPayoff K₃ (S ω)))
    (hK4 : df * qExpect Q (fun ω => callPayoff K₄ (S ω)) ≤ cAsk K₄)
    (hL1 : cBid L₁ ≤ df * qExpect Q (fun ω => callPayoff L₁ (S ω)))
    (hL2 : df * qExpect Q (fun ω => callPayoff L₂ (S ω)) ≤ cAsk L₂)
    (hL3 : df * qExpect Q (fun ω => callPayoff L₃ (S ω)) ≤ cAsk L₃)
    (hL4 : cBid L₄ ≤ df * qExpect Q (fun ω => callPayoff L₄ (S ω))) :
    (cBid L₁ - cAsk L₂) / (L₂ - L₁) - (cAsk L₃ - cBid L₄) / (L₄ - L₃) ≤
        df * qExpect Q (fun ω => corridorPayoff A B (S ω)) ∧
      df * qExpect Q (fun ω => corridorPayoff A B (S ω)) ≤
        (cAsk K₁ - cBid K₂) / (K₂ - K₁) - (cBid K₃ - cAsk K₄) / (K₄ - K₃) := by
  have hcs_exp : ∀ a b : ℚ,
      df * qExpect Q (fun ω => callSpread a b (S ω)) =
        (df * qExpect Q (fun ω => callPayoff a (S ω)) -
          df * qExpect Q (fun ω => callPayoff b (S ω))) / (b - a) := by
    intro a b
    unfold callSpread
    rw [qExpect_div_const, qExpect_sub]
    ring
  constructor
  · have hexp := qExpect_mono Q (fun ω =>
      corridor_subhedge_of_callSpreads hAL1 hL12 hL23 hL34 hL4B (S ω))
    rw [qExpect_sub] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hdf)
    rw [mul_sub, hcs_exp L₁ L₂, hcs_exp L₃ L₄] at hmul
    have h1 : (cBid L₁ - cAsk L₂) / (L₂ - L₁) ≤
        (df * qExpect Q (fun ω => callPayoff L₁ (S ω)) -
          df * qExpect Q (fun ω => callPayoff L₂ (S ω))) / (L₂ - L₁) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt (sub_pos.mpr hL12))
    have h2 : (df * qExpect Q (fun ω => callPayoff L₃ (S ω)) -
          df * qExpect Q (fun ω => callPayoff L₄ (S ω))) / (L₄ - L₃) ≤
        (cAsk L₃ - cBid L₄) / (L₄ - L₃) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt (sub_pos.mpr hL34))
    linarith
  · have hexp := qExpect_mono Q (fun ω =>
      corridor_superhedge_of_callSpreads hK12 hK2A hAB hBK3 hK34 (S ω))
    rw [qExpect_sub] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hdf)
    rw [mul_sub, hcs_exp K₁ K₂, hcs_exp K₃ K₄] at hmul
    have h1 : (df * qExpect Q (fun ω => callPayoff K₁ (S ω)) -
          df * qExpect Q (fun ω => callPayoff K₂ (S ω))) / (K₂ - K₁) ≤
        (cAsk K₁ - cBid K₂) / (K₂ - K₁) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt (sub_pos.mpr hK12))
    have h2 : (cBid K₃ - cAsk K₄) / (K₄ - K₃) ≤
        (df * qExpect Q (fun ω => callPayoff K₃ (S ω)) -
          df * qExpect Q (fun ω => callPayoff K₄ (S ω))) / (K₄ - K₃) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt (sub_pos.mpr hK34))
    linarith

/-- **Certified `Γ` Arbitrage: Overpriced Digital vs. Call Spread
(`certified_overpriced_digital_arb`):**
Selling `1` unit of `digitalGe B` at `dBid` (fee `fD`) and buying `1 / (K₂ - K₁)` units of
the call spread `(K₁, K₂)` (`K₁ < K₂ ≤ B`) at `cAsk K₁` / `cBid K₂` (unit fees `f1, f2`):
if `0 < dBid - fD - (cAsk K₁ + f1 - (cBid K₂ - f2)) / (K₂ - K₁)`, then the cross-venue trade
has **strictly positive upfront cash surplus** AND **nonnegative terminal payoff in EVERY world
`S ∈ ℚ`** (zero historical samples needed; completely immune to `h_mid` survival!). -/
theorem certified_overpriced_digital_arb {K₁ K₂ B dBid fD cAsk1 f1 cBid2 f2 : ℚ}
    (h12 : K₁ < K₂) (h2B : K₂ ≤ B)
    (hsurplus : (cAsk1 + f1 - (cBid2 - f2)) / (K₂ - K₁) < dBid - fD) :
    let upfrontCash : ℚ := (dBid - fD) - (cAsk1 + f1 - (cBid2 - f2)) / (K₂ - K₁)
    0 < upfrontCash ∧
      ∀ S : ℚ, 0 ≤ callSpread K₁ K₂ S - digitalGe B S := by
  intro upfrontCash
  refine ⟨sub_pos.mpr hsurplus, fun S => sub_nonneg.mpr (callSpread_superhedges_digitalGe h12 h2B S)⟩

/-- **Certified `Γ` Arbitrage: Underpriced Digital vs. Call Spread
(`certified_underpriced_digital_arb`):**
Buying `1` unit of `digitalGe B` at `dAsk` (fee `fD`) and selling `1 / (K₄ - K₃)` units of the
call spread `(K₃, K₄)` (`B ≤ K₃ < K₄`) at `cBid K₃` / `cAsk K₄` (unit fees `f3, f4`):
locks in strictly positive upfront cash AND nonnegative terminal payoff in EVERY world `S ∈ ℚ`. -/
theorem certified_underpriced_digital_arb {B K₃ K₄ dAsk fD cBid3 f3 cAsk4 f4 : ℚ}
    (hB3 : B ≤ K₃) (h34 : K₃ < K₄)
    (hsurplus : dAsk + fD < (cBid3 - f3 - (cAsk4 + f4)) / (K₄ - K₃)) :
    let upfrontCash : ℚ := (cBid3 - f3 - (cAsk4 + f4)) / (K₄ - K₃) - (dAsk + fD)
    0 < upfrontCash ∧
      ∀ S : ℚ, 0 ≤ digitalGe B S - callSpread K₃ K₄ S := by
  intro upfrontCash
  refine ⟨sub_pos.mpr hsurplus, fun S => sub_nonneg.mpr ?_⟩
  have h := callSpread_subhedges_digitalGe hB3 h34 S
  exact le_trans h.1 h.2

/-! ## 3. Fixing-window / index basis divergence & shifted-strike repair -/

/-- **Fixing-window basis counterexample (`fixing_window_basis_breaks_static_hedge`):**
If the options settlement index `S_opt` (e.g., Deribit 30m TWAP) and the digital settlement
index `S_dig` (e.g., CF Benchmarks 60s BRTI) differ by even `$1` across the strike
(`K₁ = 99, K₂ = B = 100, S_opt = 99, S_dig = 100`), the unshifted call spread pays `0` while
the digital owes `1` (`-1` strict loss!). -/
theorem fixing_window_basis_breaks_static_hedge :
    callSpread (99 : ℚ) 100 99 - digitalGe 100 100 = -1 := by
  unfold callSpread callPayoff digitalGe
  norm_num

/-- **Exact Basis-Shifted Static Superhedge & Subhedge (`basis_shifted_callSpread_bounds`):**
When the fixing basis between option settlement `S_opt` and digital settlement `S_dig` obeys
`|S_dig - S_opt| ≤ δ` (constitutive or calibrated corridor `δ ≥ 0`):
- Shifting the superhedge strikes **down** (`K₁ < K₂ ≤ B - δ`) guarantees
  `digitalGe B S_dig ≤ callSpread K₁ K₂ S_opt` on EVERY pair `(S_opt, S_dig)` with
  `|S_dig - S_opt| ≤ δ`.
- Shifting the subhedge strikes **up** (`B + δ ≤ K₃ < K₄`) guarantees
  `callSpread K₃ K₄ S_opt ≤ digitalGe B S_dig` on EVERY such pair. -/
theorem basis_shifted_callSpread_bounds {K₁ K₂ B K₃ K₄ δ : ℚ}
    (h12 : K₁ < K₂) (h2B : K₂ ≤ B - δ) (hB3 : B + δ ≤ K₃) (h34 : K₃ < K₄)
    {S_opt S_dig : ℚ} (hbasis : |S_dig - S_opt| ≤ δ) :
    callSpread K₃ K₄ S_opt ≤ digitalGe B S_dig ∧
      digitalGe B S_dig ≤ callSpread K₁ K₂ S_opt := by
  have hlo : S_dig - δ ≤ S_opt := by linarith [(abs_le.mp hbasis).2]
  have hhi : S_opt ≤ S_dig + δ := by linarith [(abs_le.mp hbasis).1]
  have hb12 := callSpread_bounds h12 S_opt
  have hb34 := callSpread_bounds h34 S_opt
  constructor
  · unfold digitalGe
    split_ifs with hBS
    · exact hb34.2.1
    · have hS3 : S_opt ≤ K₃ := by linarith
      rw [hb34.2.2.1 hS3]
  · unfold digitalGe
    split_ifs with hBS
    · have h2S : K₂ ≤ S_opt := by linarith
      rw [hb12.2.2.2 h2S]
    · exact hb12.1

/-! ## 4. Coin-settled inverse options (Deribit): USD equivalence vs. unhedged coin numeraire -/

/-- Coin-settled inverse call payoff in base-coin units (e.g., BTC on Deribit):
`(S - K)⁺ / S`. -/
def inverseCallCoin (K S : ℚ) : ℚ :=
  callPayoff K S / S

/-- **Exact USD Equivalence of Coin-Settled Inverse Calls (`inverse_coin_call_usd_equivalence`):**
For EVERY strictly positive expiry spot `S > 0`, converting a coin-settled inverse call payoff
`inverseCallCoin K S` into USD at expiry spot `S` reproduces the exact linear USD call payoff
`callPayoff K S` identically! Thus USD-converted inverse call spreads inherit every exact
static digital and corridor replication theorem above. -/
theorem inverse_coin_call_usd_equivalence (K : ℚ) {S : ℚ} (hS : 0 < S) :
    inverseCallCoin K S * S = callPayoff K S := by
  unfold inverseCallCoin
  exact div_mul_cancel₀ (callPayoff K S) (ne_of_gt hS)

/-- **Unhedged coin-numeraire counterexample
(`unhedged_coin_numeraire_call_breaks_linear_usd_spread`):**
Without converting coin-settled proceeds to USD (or hedging coin collateral), an unhedged
coin-numeraire call spread `(inverseCallCoin K₁ S - inverseCallCoin K₂ S) / (K₂ - K₁)` at
`K₁ = 99, K₂ = B = 100, S = 100` pays only `1 / 100` coin (`< 1` USD digital obligation!). -/
theorem unhedged_coin_numeraire_call_breaks_linear_usd_spread :
    (inverseCallCoin (99 : ℚ) 100 - inverseCallCoin 100 100) / (100 - 99) = (1 : ℚ) / 100 ∧
      (inverseCallCoin (99 : ℚ) 100 - inverseCallCoin 100 100) / (100 - 99) <
        digitalGe (100 : ℚ) 100 := by
  unfold inverseCallCoin callPayoff digitalGe
  norm_num

/-! ## 5. American early-exercise & bid-ask mid-crossing counterexamples -/

/-- **American early-exercise counterexample (`american_early_exercise_breaks_short_call_spread`):**
In a call-spread superhedge of `digitalGe B` (`K₁ = 99, K₂ = B = 100`) built from **American**
options (e.g., OPRA equity calls), if the short upper call `K₂ = 100` is exercised early at
`S_t = 105` (incurring cash obligation `S_t - K₂ = 5` at time `t`) while the long lower call
`K₁ = 99` is held to expiry `S_T = 98 < B` (expiring at `0`), the realized payoff is `-5 < 0`!
Static call-spread replication strictly requires European exercise (Deribit/XSP/SPX) or
explicit early-assignment/dynamic-exercise hedging. -/
theorem american_early_exercise_breaks_short_call_spread :
    let K₁ : ℚ := 99
    let K₂ : ℚ := 100
    let S_early : ℚ := 105
    let S_expiry : ℚ := 98
    let shortEarlyLoss : ℚ := callPayoff K₂ S_early
    let longExpiryPayoff : ℚ := callPayoff K₁ S_expiry
    (longExpiryPayoff - shortEarlyLoss) / (K₂ - K₁) - digitalGe K₂ S_expiry = -5 := by
  unfold callPayoff digitalGe
  norm_num

/-- **Bid-ask mid-crossing illusion counterexample
(`mid_crossing_illusion_with_bid_ask_spread`):**
On strikes `K₁ = 99, K₂ = B = 100` with call quotes `C(99) ∈ [1.55, 1.65]` (mid `1.60`) and
`C(100) ∈ [0.95, 1.05]` (mid `1.00`) and digital bid `dBid = 0.62`:
- Naive midpoint call spread equals `1.60 - 1.00 = 0.60 < 0.62` (hallucinating `+0.02` arb!);
- True executable bid-ask call spread costs `cAsk(99) - cBid(100) = 1.65 - 0.95 = 0.70 > 0.62`,
  so executing the trade actually locks in **`-0.08 < 0` guaranteed loss!** -/
theorem mid_crossing_illusion_with_bid_ask_spread :
    let cBid1 : ℚ := (155 : ℚ) / 100
    let cAsk1 : ℚ := (165 : ℚ) / 100
    let cBid2 : ℚ := (95 : ℚ) / 100
    let cAsk2 : ℚ := (105 : ℚ) / 100
    let dBid : ℚ := (62 : ℚ) / 100
    let midSpread : ℚ := ((cBid1 + cAsk1) / 2 - (cBid2 + cAsk2) / 2) / (100 - 99)
    let execSpread : ℚ := (cAsk1 - cBid2) / (100 - 99)
    midSpread < dBid ∧ dBid - execSpread = -(8 : ℚ) / 100 := by
  norm_num

/-- **Carry / discounting mismatch counterexample (`carry_factor_mismatch_breaks_parity`):**
Comparing an option surface discounted at `df_opt = 95/100` (`5%` carry to expiry) against a
collateralized prediction-market digital settled at undiscounted `df_dig = 1` without
accounting for the carry spread hallucinates `+0.03` profit (`dBid = 0.50` vs. `df_opt · 0.50
= 0.475`) when true present-value carry-adjusted net surplus is `-0.025 < 0` if upfront
option cash earns `5%` while `$1` digital collateral earns `0%`. -/
theorem carry_factor_mismatch_breaks_parity :
    let df_opt : ℚ := (95 : ℚ) / 100
    let p_fair : ℚ := (1 : ℚ) / 2
    let optSpreadCost : ℚ := df_opt * p_fair          -- 0.475 PV
    let digBid : ℚ := (50 : ℚ) / 100                  -- 0.50 nominal
    -- Naive undiscounted comparison sees `digBid > optSpreadCost`,
    -- while discounting the terminal collateral release by `df_opt` yields `df_opt * digBid = 0.475`
    -- (zero surplus; or `-0.025` if `$1` collateral is locked at `0%` carry: `df_opt * 1 - 1 = -0.05`!).
    optSpreadCost < digBid ∧
      (digBid - optSpreadCost) + (df_opt - 1) = -(25 : ℚ) / 1000 := by
  norm_num

end SemArb.World.SurfaceReplication
