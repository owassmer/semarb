import SemArb.Realization.LogTicks

/-!
# Exact logarithm evaluation

These refinement statements apply to the Charon/Aeneas translation of the Rust evaluator.
The interval endpoints are the values returned by the evaluator. Storage headroom hypotheses
refer only to the integer representation used by the existing exact arithmetic kernel.
-/

set_option autoImplicit false

namespace SemArb.Realization.Logarithm

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers
open SemArb.World
open scoped BigOperators

def IntervalWF (interval : logarithm.LogInterval) : Prop :=
  QWF interval.lower ∧ QWF interval.upper

def Encloses (input : ℚ) (interval : logarithm.LogInterval) : Prop :=
  (absQ interval.lower : ℝ) ≤ Real.log (input : ℝ) ∧
  Real.log (input : ℝ) ≤ (absQ interval.upper : ℝ)

theorem two_spec (hcap : 3 < Usize.max) :
    logarithm.two ⦃ value => PosQWF value ∧ absPosQ value = 2 ∧ posQLimbs value ≤ 2 ⦄ := by
  unfold logarithm.two
  apply WP.spec_bind mag_one_spec
  intro one ⟨hv, hwf, hlimbs⟩
  apply WP.spec_bind (posMag_after_spec one (by omega))
  intro two ⟨htv, htwf, htl⟩
  refine spec_mono (posQ_whole_spec two htwf) ?_
  intro value ⟨hvaluewf, hvalue, hvaluel⟩
  refine ⟨hvaluewf, ?_, by omega⟩
  rw [hvalue, htv, hv]
  norm_num

theorem combine_dyadic_spec (exponent : num.Q) (mantissa logTwo : logarithm.LogInterval)
    (B : ℕ) (he : QWF exponent) (hm : IntervalWF mantissa) (ht : IntervalWF logTwo)
    (hel : qLimbs exponent ≤ B)
    (hml : qLimbs mantissa.lower ≤ B) (hmu : qLimbs mantissa.upper ≤ B)
    (htl : qLimbs logTwo.lower ≤ B) (htu : qLimbs logTwo.upper ≤ B)
    (hcap : 16 * B + 16 < Usize.max) :
    logarithm.combine_dyadic exponent mantissa logTwo ⦃ result =>
      IntervalWF result ∧
      absQ result.lower = absQ mantissa.lower +
        min (absQ exponent * absQ logTwo.lower) (absQ exponent * absQ logTwo.upper) ∧
      absQ result.upper = absQ mantissa.upper +
        max (absQ exponent * absQ logTwo.lower) (absQ exponent * absQ logTwo.upper) ∧
      qLimbs result.lower ≤ 3 * B + 1 ∧ qLimbs result.upper ≤ 3 * B + 1 ⦄ := by
  unfold logarithm.combine_dyadic
  apply WP.spec_bind (q_mul_spec exponent logTwo.lower he ht.1 (by omega))
  intro a ⟨ha, hawf, hal⟩
  apply WP.spec_bind (q_mul_spec exponent logTwo.upper he ht.2 (by omega))
  intro b ⟨hb, hbwf, hbl⟩
  apply WP.spec_bind (q_min_spec a b hawf hbwf (by omega))
  intro low ⟨hlo, hlowf, hll⟩
  apply WP.spec_bind (q_add_spec mantissa.lower low hm.1 hlowf (by omega))
  intro lower ⟨hlower, hlowerwf, hlowerl⟩
  apply WP.spec_bind (q_max_spec a b hawf hbwf (by omega))
  intro high ⟨hhi, hhiwf, hhl⟩
  apply WP.spec_bind (q_add_spec mantissa.upper high hm.2 hhiwf (by omega))
  intro upper ⟨hupper, hupperwf, hupperl⟩
  rw [spec_ok]
  exact ⟨⟨hlowerwf, hupperwf⟩, by simpa [hlo, ha, hb] using hlower,
    by simpa [hhi, ha, hb] using hupper,
    by change qLimbs lower ≤ _; omega, by change qLimbs upper ≤ _; omega⟩

theorem combine_dyadic_sound (input mantissaValue : ℚ) (k : ℤ)
    (exponent : num.Q) (mantissa logTwo : logarithm.LogInterval) (B : ℕ)
    (he : QWF exponent) (hm : IntervalWF mantissa) (ht : IntervalWF logTwo)
    (hel : qLimbs exponent ≤ B)
    (hml : qLimbs mantissa.lower ≤ B) (hmu : qLimbs mantissa.upper ≤ B)
    (htl : qLimbs logTwo.lower ≤ B) (htu : qLimbs logTwo.upper ≤ B)
    (hcap : 16 * B + 16 < Usize.max)
    (hevalue : absQ exponent = (k : ℚ))
    (hpositive : 0 < mantissaValue) (hidentity : input = (2 : ℚ) ^ k * mantissaValue)
    (hmantissa : Encloses mantissaValue mantissa) (htwo : Encloses 2 logTwo) :
    logarithm.combine_dyadic exponent mantissa logTwo ⦃ result =>
      IntervalWF result ∧ Encloses input result ⦄ := by
  refine spec_mono (combine_dyadic_spec exponent mantissa logTwo B he hm ht hel hml hmu
    htl htu hcap) ?_
  intro result ⟨hwf, hl, hu, _⟩
  refine ⟨hwf, ?_⟩
  have h := log_dyadic_range_reduction input mantissaValue k hpositive hidentity
    (absQ logTwo.lower) (absQ logTwo.upper) (absQ mantissa.lower) (absQ mantissa.upper)
    (by simpa [Encloses] using htwo) hmantissa
  simpa only [Encloses, hl, hu, hevalue, add_comm] using h

theorem positive_rational_dyadic_bounds (input : num.PosQ) (B : ℕ)
    (hwf : PosQWF input) (hlimbs : posQLimbs input ≤ B) :
    ((2 : ℚ) ^ (64 * B))⁻¹ < absPosQ input ∧ absPosQ input < (2 : ℚ) ^ (64 * B) := by
  have hn : limbCount input.numer.mag ≤ B := le_trans (le_max_left _ _) hlimbs
  have hd : limbCount input.denom.mag ≤ B := le_trans (le_max_right _ _) hlimbs
  have hnum : absPosMag input.numer < 2 ^ (64 * B) := by
    have h := lt_of_lt_of_le (absMag_lt_pow_limbCount input.numer.mag)
      (Nat.pow_le_pow_right (by norm_num [limbBase]) hn)
    change absPosMag input.numer < (2 ^ 64) ^ B at h
    rw [← pow_mul] at h
    exact h
  have hden : absPosMag input.denom < 2 ^ (64 * B) := by
    have h := lt_of_lt_of_le (absMag_lt_pow_limbCount input.denom.mag)
      (Nat.pow_le_pow_right (by norm_num [limbBase]) hd)
    change absPosMag input.denom < (2 ^ 64) ^ B at h
    rw [← pow_mul] at h
    exact h
  have hnumQ : (absPosMag input.numer : ℚ) < (2 : ℚ) ^ (64 * B) := by exact_mod_cast hnum
  have hdenQ : (absPosMag input.denom : ℚ) < (2 : ℚ) ^ (64 * B) := by exact_mod_cast hden
  have hn1 : (1 : ℚ) ≤ absPosMag input.numer := by exact_mod_cast hwf.1.2
  have hd1 : (1 : ℚ) ≤ absPosMag input.denom := by exact_mod_cast hwf.2.1.2
  have hdp : (0 : ℚ) < absPosMag input.denom := by linarith
  constructor
  · unfold absPosQ
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ (64 * B)) hdp]
    nlinarith
  · unfold absPosQ
    apply lt_of_le_of_lt (div_le_self (by linarith) hd1) hnumQ


private def HighInv (x : ℚ) (B M : ℕ) (mantissa : num.PosQ) (exponent : num.Q) : Prop :=
  ∃ k : ℕ, k ≤ M ∧ QWF exponent ∧ absQ exponent = (k : ℚ) ∧ qLimbs exponent ≤ 2 * k ∧
    PosQWF mantissa ∧ posQLimbs mantissa ≤ B + 2 * k ∧
    x = (2 : ℚ) ^ k * absPosQ mantissa ∧
    absPosQ mantissa < (2 : ℚ) ^ (M - k) ∧ min x 1 ≤ absPosQ mantissa

private theorem normalize_high_spec (two half mantissa : num.PosQ) (exponent : num.Q)
    (x : ℚ) (B M : ℕ)
    (htwo : PosQWF two) (htv : absPosQ two = 2) (htl : posQLimbs two ≤ 2)
    (hhalf : PosQWF half) (hhv : absPosQ half = 1 / 2) (hhl : posQLimbs half ≤ 2)
    (hinv : HighInv x B M mantissa exponent)
    (hcap : 16 * (B + 4 * M + 4) + 32 < Usize.max) :
    logarithm.normalize_dyadic_loop0 two half mantissa exponent ⦃ result =>
      HighInv x B M result.1 result.2 ∧ absPosQ result.1 < 2 ⦄ := by
  unfold logarithm.normalize_dyadic_loop0
  apply loop.spec_decr_nat
    (measure := fun st : num.PosQ × num.Q => M - ⌊absQ st.2⌋₊)
    (inv := fun st : num.PosQ × num.Q => HighInv x B M st.1 st.2)
  · rintro ⟨mantissa, exponent⟩ hstate
    obtain ⟨k, hk, hewf, hev, hel, hmwf, hml, hid, hbound, hmin⟩ := hstate
    dsimp only at *
    unfold logarithm.normalize_dyadic_loop0.body
    apply WP.spec_bind (posQ_compare_spec mantissa two hmwf htwo (by omega))
    intro comparison hc
    cases comparison
    · simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp only [cmpRel, htv] at hc
      exact ⟨⟨k, hk, hewf, hev, hel, hmwf, hml, hid, hbound, hmin⟩, hc⟩
    all_goals
      simp only [ok_bind, ↓reduceIte]
      simp only [cmpRel, htv] at hc
      have hlarge : 2 ≤ absPosQ mantissa := by linarith
      have hklt : k < M := by
        by_contra h
        have heq : k = M := by omega
        rw [heq, Nat.sub_self] at hbound
        norm_num at hbound
        linarith
      apply WP.spec_bind (posQ_times_spec mantissa half hmwf hhalf (by omega))
      intro mantissa1 ⟨hm1wf, hm1v, hm1l⟩
      apply WP.spec_bind q_one_spec
      intro one ⟨h1v, h1wf, h1l⟩
      apply WP.spec_bind (q_add_spec exponent one hewf h1wf (by omega))
      intro exponent1 ⟨he1v, he1wf, he1l⟩
      have he1 : absQ exponent1 = ((k + 1 : ℕ) : ℚ) := by
        rw [he1v, hev, h1v]
        push_cast
        ring
      have hshift : M - k = (M - (k + 1)) + 1 := by omega
      rw [spec_ok]
      dsimp only [HighInv]
      constructor
      · refine ⟨k + 1, by omega, he1wf, he1, by omega, hm1wf, by omega, ?_, ?_, ?_⟩
        · rw [hm1v, hhv, pow_succ, hid]
          ring
        · rw [hm1v, hhv]
          rw [hshift, pow_succ] at hbound
          nlinarith
        · have hmin1 : min x 1 ≤ 1 := min_le_right _ _
          rw [hm1v, hhv]
          nlinarith
      · simp only [he1, hev, Nat.floor_natCast]
        omega
  · exact hinv

private def LowInv (x : ℚ) (B M k : ℕ) (mantissa : num.PosQ) (exponent : num.Q) : Prop :=
  ∃ j : ℕ, j ≤ M ∧ QWF exponent ∧ absQ exponent = (k : ℚ) - (j : ℚ) ∧
    qLimbs exponent ≤ 2 * k + 2 * j ∧
    PosQWF mantissa ∧ posQLimbs mantissa ≤ B + 2 * k + 2 * j ∧
    x = (2 : ℚ) ^ ((k : ℤ) - (j : ℤ)) * absPosQ mantissa ∧
    ((2 : ℚ) ^ (M - j))⁻¹ ≤ absPosQ mantissa ∧ absPosQ mantissa < 2

private theorem normalize_low_spec (two half mantissa : num.PosQ) (exponent : num.Q)
    (x : ℚ) (B M k : ℕ) (hk : k ≤ M)
    (htwo : PosQWF two) (htv : absPosQ two = 2) (htl : posQLimbs two ≤ 2)
    (hhalf : PosQWF half) (hhv : absPosQ half = 1 / 2) (hhl : posQLimbs half ≤ 2)
    (hinv : LowInv x B M k mantissa exponent)
    (hcap : 16 * (B + 4 * M + 4) + 32 < Usize.max) :
    logarithm.normalize_dyadic_loop1 two half mantissa exponent ⦃ result =>
      LowInv x B M k result.1 result.2 ∧ 1 / 2 ≤ absPosQ result.1 ⦄ := by
  unfold logarithm.normalize_dyadic_loop1
  apply loop.spec_decr_nat
    (measure := fun st : num.PosQ × num.Q => M - ⌊(k : ℚ) - absQ st.2⌋₊)
    (inv := fun st : num.PosQ × num.Q => LowInv x B M k st.1 st.2)
  · rintro ⟨mantissa, exponent⟩ hstate
    obtain ⟨j, hj, hewf, hev, hel, hmwf, hml, hid, hbound, hupper⟩ := hstate
    dsimp only at *
    unfold logarithm.normalize_dyadic_loop1.body
    apply WP.spec_bind (posQ_compare_spec mantissa half hmwf hhalf (by omega))
    intro comparison hc
    cases comparison with
    | Less =>
      simp only [ok_bind, ↓reduceIte]
      simp only [cmpRel, hhv] at hc
      have hjlt : j < M := by
        by_contra h
        have heq : j = M := by omega
        rw [heq, Nat.sub_self] at hbound
        norm_num at hbound
        linarith
      apply WP.spec_bind (posQ_times_spec mantissa two hmwf htwo (by omega))
      intro mantissa1 ⟨hm1wf, hm1v, hm1l⟩
      apply WP.spec_bind q_one_spec
      intro one ⟨h1v, h1wf, h1l⟩
      apply WP.spec_bind (q_sub_spec exponent one hewf h1wf (by omega))
      intro exponent1 ⟨he1v, he1wf, he1l⟩
      have he1 : absQ exponent1 = (k : ℚ) - ((j + 1 : ℕ) : ℚ) := by
        rw [he1v, hev, h1v]
        push_cast
        ring
      have hshift : M - j = (M - (j + 1)) + 1 := by omega
      have hpower : (2 : ℚ) * ((2 : ℚ) ^ (M - j))⁻¹ =
          ((2 : ℚ) ^ (M - (j + 1)))⁻¹ := by
        rw [hshift, pow_succ, mul_inv]
        ring
      rw [spec_ok]
      dsimp only [LowInv]
      constructor
      · refine ⟨j + 1, by omega, he1wf, he1, by omega, hm1wf, by omega, ?_, ?_, ?_⟩
        · have he : (k : ℤ) - ((j + 1 : ℕ) : ℤ) = ((k : ℤ) - (j : ℤ)) - 1 := by
            push_cast
            ring
          rw [hm1v, htv, he, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, hid]
          ring
        · rw [hm1v, htv, ← hpower]
          nlinarith
        · rw [hm1v, htv]
          nlinarith
      · have hfloor : (k : ℚ) - absQ exponent = (j : ℚ) := by rw [hev]; ring
        have hfloor1 : (k : ℚ) - absQ exponent1 = ((j + 1 : ℕ) : ℚ) := by rw [he1]; ring
        simp only [hfloor, hfloor1, Nat.floor_natCast]
        omega
    | Equal =>
      simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp only [cmpRel, hhv] at hc
      exact ⟨⟨j, hj, hewf, hev, hel, hmwf, hml, hid, hbound, hupper⟩, by linarith⟩
    | Greater =>
      simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp only [cmpRel, hhv] at hc
      exact ⟨⟨j, hj, hewf, hev, hel, hmwf, hml, hid, hbound, hupper⟩, by linarith⟩
  · exact hinv

theorem normalize_dyadic_spec (input : num.PosQ) (B : ℕ)
    (hwf : PosQWF input) (hlimbs : posQLimbs input ≤ B)
    (hcap : 16 * (B + 4 * (64 * B) + 4) + 32 < Usize.max) :
    logarithm.normalize_dyadic input ⦃ result =>
      PosQWF result.mantissa ∧ QWF result.exponent ∧
      posQLimbs result.mantissa ≤ B + 4 * (64 * B) ∧
      qLimbs result.exponent ≤ 4 * (64 * B) ∧
      1 / 2 ≤ absPosQ result.mantissa ∧ absPosQ result.mantissa < 2 ∧
      ∃ k : ℤ, |(k : ℚ)| ≤ (64:ℚ)*B ∧ absQ result.exponent = (k : ℚ) ∧
        absPosQ input = (2 : ℚ) ^ k * absPosQ result.mantissa ⦄ := by
  have hbounds := positive_rational_dyadic_bounds input B hwf hlimbs
  unfold logarithm.normalize_dyadic
  apply WP.spec_bind (two_spec (by omega))
  intro two ⟨htwf, htv, htl⟩
  apply WP.spec_bind (posQ_reciprocal_spec two htwf)
  intro half ⟨hhwf, hhv, hhl⟩
  have hh : absPosQ half = 1 / 2 := by rw [hhv, htv]; norm_num
  rw [posQ_clone_eq input]
  simp only [ok_bind]
  apply WP.spec_bind q_zero_spec
  intro exponent ⟨hev, hewf, hel⟩
  have hi : HighInv (absPosQ input) B (64 * B) input exponent := by
    refine ⟨0, by omega, hewf, by simpa using hev, by omega, hwf, by omega, ?_, ?_, min_le_left _ _⟩
    · simp
    · simpa using hbounds.2
  apply WP.spec_bind (normalize_high_spec two half input exponent (absPosQ input) B (64 * B)
    htwf htv htl hhwf hh (by omega) hi hcap)
  rintro ⟨mantissa, exponent⟩ ⟨hhigh, hupper⟩
  obtain ⟨k, hk, hewf, hev, hel, hmwf, hml, hid, hbound, hmin⟩ := hhigh
  dsimp only at *
  have hpower : ((2 : ℚ) ^ (64 * B))⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
  have hlow : LowInv (absPosQ input) B (64 * B) k mantissa exponent := by
    refine ⟨0, by omega, hewf, by simpa using hev, by omega, hmwf, by omega, ?_, ?_, hupper⟩
    · simpa using hid
    · simpa using le_trans (le_min (le_of_lt hbounds.1) hpower) hmin
  apply WP.spec_bind (normalize_low_spec two half mantissa exponent (absPosQ input) B (64 * B) k hk
    htwf htv htl hhwf hh (by omega) hlow hcap)
  rintro ⟨mantissa1, exponent1⟩ ⟨hlow, hlower⟩
  obtain ⟨j, hj, hewf, hev, hel, hmwf, hml, hid, hbound, hupper⟩ := hlow
  dsimp only at *
  change (ok { mantissa := mantissa1, exponent := exponent1 } : Result logarithm.DyadicNormalization)
    ⦃ result => PosQWF result.mantissa ∧ QWF result.exponent ∧
      posQLimbs result.mantissa ≤ B + 4 * (64 * B) ∧ qLimbs result.exponent ≤ 4 * (64 * B) ∧
      1 / 2 ≤ absPosQ result.mantissa ∧ absPosQ result.mantissa < 2 ∧
      ∃ k : ℤ, |(k : ℚ)| ≤ (64:ℚ)*B ∧ absQ result.exponent = (k : ℚ) ∧
        absPosQ input = (2 : ℚ) ^ k * absPosQ result.mantissa ⦄
  rw [spec_ok]
  dsimp only
  refine ⟨hmwf, hewf, by omega, by omega, hlower, hupper, (k : ℤ) - (j : ℤ), ?_, ?_, hid⟩
  · rw [abs_le]
    push_cast
    have hkb : (k:ℚ) ≤ 64*B := by exact_mod_cast hk
    have hjb : (j:ℚ) ≤ 64*B := by exact_mod_cast hj
    constructor <;> linarith [(Nat.cast_nonneg (α := ℚ) k),(Nat.cast_nonneg (α := ℚ) j)]
  simpa using hev

/-- Linear storage budget for normalization, bounded ticks and dyadic transport. -/
def logStorage (B n : ℕ) : ℕ := B + 4 * (64 * B) + 2*n + 4

private theorem width_transport {e l u a b r c : ℚ}
    (he : |e| ≤ c) (hm : u - l ≤ r) (ht : b - a ≤ r) (hab : a ≤ b) :
    u + max (e*a) (e*b) - (l + min (e*a) (e*b)) ≤ (1+c)*r := by
  have h := mul_le_mul he ht (sub_nonneg.mpr hab) ((abs_nonneg _).trans he)
  rcases le_total 0 e with hp|hp
  · rw [abs_of_nonneg hp] at h
    have := mul_le_mul_of_nonneg_left hab hp
    rw [max_eq_right this,min_eq_left this]; linarith
  · rw [abs_of_nonpos hp] at h
    have := mul_le_mul_of_nonpos_left hab hp
    rw [max_eq_left this,min_eq_right this]; linarith

theorem log_interval_width_spec (input : num.Q) (terms : Std.U64) (B : ℕ)
    (hwf : QWF input) (hlimbs : qLimbs input ≤ B)
    (hcap : 1024 * logStorage B terms.val + 4096 < Usize.max) :
    logarithm.log_interval input terms ⦃ result =>
      match result with
      | .None => absQ input ≤ 0
      | .Some interval => 0 < absQ input ∧ IntervalWF interval ∧ Encloses (absQ input) interval ∧
          absQ interval.upper - absQ interval.lower ≤ (1 + 64*(B:ℚ)) * LogTicks.error terms.val ∧
          qLimbs interval.lower ≤ 3 * (4 * logStorage B terms.val + 8) + 1 ∧
          qLimbs interval.upper ≤ 3 * (4 * logStorage B terms.val + 8) + 1 ⦄ := by
  let N := B + 4 * (64 * B) + 2
  let T := logStorage B terms.val
  have hT : T = N + 2*terms.val + 2 := by dsimp [N,T,logStorage]; omega
  have hc : 32 * (N + terms.val + 2) < Usize.max := by omega
  unfold logarithm.log_interval
  cases input with
  | Zero => simp [absQ]
  | Of sign size =>
    cases sign with
    | Neg =>
      have hpositive := absPosQ_pos size hwf
      simp [absQ, absSignQ]
      linarith
    | Pos =>
      have hpositive := absPosQ_pos size hwf
      simp only [absQ, absSignQ, one_mul]
      apply WP.spec_bind (normalize_dyadic_spec size B hwf hlimbs (by dsimp [N] at hc; omega))
      intro normalized ⟨hmwf, hewf, hml, hel, hlow, hhigh, k, hk, hev, hid⟩
      have hmN : posQLimbs normalized.mantissa ≤ N := by dsimp [N]; omega
      have heN : qLimbs normalized.exponent ≤ N := by dsimp [N]; omega
      apply WP.spec_bind (mantissa_spec normalized.mantissa terms N hmwf hmN hlow hhigh hc)
      intro mantissaOption hm
      cases mantissaOption with
      | None => exact False.elim hm
      | Some mantissa =>
        rcases hm with ⟨lw,uw,lo,hi,width,ll,ul⟩
        have mw : IntervalWF mantissa := ⟨lw,uw⟩
        have enc : Encloses (absPosQ normalized.mantissa) mantissa := ⟨lo,hi⟩
        apply WP.spec_bind (q_is_zero_spec normalized.exponent hewf)
        intro isZero hzero
        by_cases hz : isZero = true
        · rw [ite_eq_left hz, spec_ok]
          have hcast : (k : ℚ) = 0 := by rw [← hev]; exact hzero.mp hz
          have hk0 : k = 0 := by exact_mod_cast hcast
          have hequal : absPosQ size = absPosQ normalized.mantissa := by simpa [hk0] using hid
          refine ⟨hpositive, mw, by simpa [hequal] using enc, ?_, by omega, by omega⟩
          exact width.trans (le_mul_of_one_le_left (LogTicks.error_pos _).le (by simp))
        · rw [ite_eq_right hz]
          apply WP.spec_bind (two_spec (by omega))
          intro two ⟨htwf, htv, htl⟩
          apply WP.spec_bind (ge_one_spec two terms N htwf (by dsimp [N]; omega)
            (by rw [htv]; norm_num) (le_of_eq htv) hc)
          intro twoOption ht
          cases twoOption with
          | None => exact False.elim ht
          | Some logTwo =>
            rcases ht with ⟨twl,twu,tl,tu,tw,tll,tul⟩
            have htwo : Encloses 2 logTwo := by rw [← htv]; exact ⟨tl,tu⟩
            apply WP.spec_bind (combine_dyadic_spec normalized.exponent mantissa logTwo (4*T+8)
              hewf mw ⟨twl,twu⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            intro interval ⟨hiwf, hil, hiu, hill, hiul⟩
            rw [spec_ok]
            refine ⟨hpositive, hiwf, ?_, ?_, hill, hiul⟩
            · have h := log_dyadic_range_reduction (absPosQ size) (absPosQ normalized.mantissa) k
                (absPosQ_pos _ hmwf) hid (absQ logTwo.lower) (absQ logTwo.upper)
                (absQ mantissa.lower) (absQ mantissa.upper)
                (by simpa [Encloses] using htwo) enc
              simpa only [Encloses, hil, hiu, hev, add_comm] using h
            · change absQ interval.upper - absQ interval.lower ≤ _
              rw [hil,hiu,hev]
              exact width_transport hk width tw (Rat.cast_le.mp (tl.trans tu))

theorem log_interval_spec (input : num.Q) (terms : Std.U64) (B : ℕ)
    (hwf : QWF input) (hlimbs : qLimbs input ≤ B)
    (hcap : 1024 * logStorage B terms.val + 4096 < Usize.max) :
    logarithm.log_interval input terms ⦃ result =>
      match result with
      | .None => absQ input ≤ 0
      | .Some interval => 0 < absQ input ∧ IntervalWF interval ∧ Encloses (absQ input) interval ∧
          qLimbs interval.lower ≤ 3 * (4 * logStorage B terms.val + 8) + 1 ∧
          qLimbs interval.upper ≤ 3 * (4 * logStorage B terms.val + 8) + 1 ⦄ := by
  refine spec_mono (log_interval_width_spec input terms B hwf hlimbs hcap) ?_
  intro result h
  cases result with
  | None => exact h
  | Some interval =>
    rcases h with ⟨hp,hw,he,_,hl,hu⟩
    exact ⟨hp,hw,he,hl,hu⟩

theorem log_interval_sound (input : num.Q) (terms : Std.U64) (B : ℕ)
    (hwf : QWF input) (hlimbs : qLimbs input ≤ B)
    (hcap : 1024 * logStorage B terms.val + 4096 < Usize.max) :
    logarithm.log_interval input terms ⦃ result =>
      match result with
      | .None => absQ input ≤ 0
      | .Some interval => 0 < absQ input ∧ IntervalWF interval ∧ Encloses (absQ input) interval ⦄ := by
  refine spec_mono (log_interval_spec input terms B hwf hlimbs hcap) ?_
  intro result h
  cases result with
  | None => exact h
  | Some interval => exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Positive admission for every representable positive input under the stated storage budget. -/
theorem log_interval_positive (input : num.Q) (terms : Std.U64) (B : ℕ)
    (hwf : QWF input) (hlimbs : qLimbs input ≤ B) (hpositive : 0 < absQ input)
    (hcap : 1024 * logStorage B terms.val + 4096 < Usize.max) :
    ∃ interval, logarithm.log_interval input terms = ok (.Some interval) ∧
      IntervalWF interval ∧ Encloses (absQ input) interval := by
  obtain ⟨result, hresult, hpost⟩ := exists_ok_of_spec (log_interval_sound input terms B hwf hlimbs hcap)
  cases result with
  | None => exact False.elim (not_le_of_gt hpositive hpost)
  | Some interval => exact ⟨interval, hresult, hpost.2.1, hpost.2.2⟩

end SemArb.Realization.Logarithm
