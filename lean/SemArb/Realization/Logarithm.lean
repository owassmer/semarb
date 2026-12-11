import SemArb.Realization.NumbersQ
import SemArb.World.LogGrowthBounds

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

theorem divide_positive_spec (numerator denominator : num.Q)
    (hn : QWF numerator) (hd : QWF denominator) (hpositive : 0 < absQ denominator)
    (hcap : 2 * (qLimbs numerator + qLimbs denominator) + 2 < Usize.max) :
    logarithm.divide_positive numerator denominator ⦃ result =>
      match result with
      | .None => False
      | .Some quotient => absQ quotient = absQ numerator / absQ denominator ∧
          QWF quotient ∧ qLimbs quotient ≤ qLimbs numerator + qLimbs denominator ⦄ := by
  cases denominator with
  | Zero => simp [absQ] at hpositive
  | Of sign size =>
    cases sign with
    | Neg =>
      have hsize := absPosQ_pos size hd
      simp [absQ, absSignQ] at hpositive
      linarith
    | Pos =>
      unfold logarithm.divide_positive
      apply WP.spec_bind (q_over_spec numerator .Pos size hn hd (by simpa [qLimbs] using hcap))
      intro quotient ⟨hv, hwf, hl⟩
      rw [spec_ok]
      exact ⟨by simpa [absQ, absSignQ] using hv, hwf, hl⟩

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

private def seriesSum (z : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1)

private theorem seriesSum_succ (z : ℚ) (n : ℕ) :
    seriesSum z (n + 1) = seriesSum z n + z ^ (2 * n + 1) / (2 * n + 1) := by
  simp [seriesSum, Finset.sum_range_succ]

private theorem series_storage_bounds (R N i : ℕ) (hi : i ≤ N) :
    (2 * i + 1) * R ≤ (N + 3) ^ 2 * (R + 2) ∧
    i ^ 2 * (R + 2) ≤ (N + 3) ^ 2 * (R + 2) ∧
    i + 1 ≤ (N + 3) ^ 2 * (R + 2) ∧
    2 * R ≤ (N + 3) ^ 2 * (R + 2) := by
  have hlin : 2 * i + 1 ≤ (N + 3) ^ 2 := by nlinarith
  have hsquare : i ^ 2 ≤ (N + 3) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have hlarge : 2 ≤ (N + 3) ^ 2 := by nlinarith
  have hscale : (N + 3) ^ 2 ≤ (N + 3) ^ 2 * (R + 2) := by nlinarith
  exact ⟨le_trans (Nat.mul_le_mul_right R hlin) (Nat.mul_le_mul_left _ (by omega)),
    Nat.mul_le_mul_right _ hsquare, by nlinarith,
    le_trans (Nat.mul_le_mul_right R hlarge) (Nat.mul_le_mul_left _ (by omega))⟩

theorem series_loop_spec (terms : Std.U64) (squared initialSum : num.Q)
    (power : num.Q) (odd : num.PosMag) (twoMag : num.Mag) (z : ℚ) (R : ℕ)
    (hsquared : QWF squared) (hsquaredValue : absQ squared = z ^ 2)
    (hsquaredLimbs : qLimbs squared ≤ 2 * R)
    (hpower : QWF power) (hpowerValue : absQ power = z) (hpowerLimbs : qLimbs power ≤ R)
    (hsum : QWF initialSum) (hsumValue : absQ initialSum = 0) (hsumLimbs : qLimbs initialSum = 0)
    (hodd : PosMagWF odd) (hoddValue : absPosMag odd = 1) (hoddLimbs : limbCount odd.mag = 1)
    (htwo : absMag twoMag = 2) (htwoLimbs : limbCount twoMag ≤ 1)
    (hcap : 16 * ((terms.val + 3) ^ 2 * (R + 2)) + 32 < Usize.max) :
    logarithm.log_series_interval_loop terms squared power initialSum odd twoMag 0#u64 ⦃ result =>
      QWF result.1 ∧ absQ result.1 = z ^ (2 * terms.val + 1) ∧
      qLimbs result.1 ≤ (2 * terms.val + 1) * R ∧
      QWF result.2 ∧ absQ result.2 = seriesSum z terms.val ∧
      qLimbs result.2 ≤ terms.val ^ 2 * (R + 2) ⦄ := by
  unfold logarithm.log_series_interval_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × num.Q × num.PosMag × Std.U64 => terms.val - st.2.2.2.val)
    (inv := fun st : num.Q × num.Q × num.PosMag × Std.U64 =>
      let power := st.1; let sum := st.2.1; let odd := st.2.2.1; let i := st.2.2.2
      i.val ≤ terms.val ∧
      QWF power ∧ absQ power = z ^ (2 * i.val + 1) ∧ qLimbs power ≤ (2 * i.val + 1) * R ∧
      QWF sum ∧ absQ sum = seriesSum z i.val ∧ qLimbs sum ≤ i.val ^ 2 * (R + 2) ∧
      PosMagWF odd ∧ absPosMag odd = 2 * i.val + 1 ∧ limbCount odd.mag ≤ i.val + 1)
  · rintro ⟨power, sum, odd, i⟩
      ⟨hile, hpwf, hpv, hpl, hswf, hsv, hsl, howf, hov, hol⟩
    dsimp only at *
    have hb := series_storage_bounds R terms.val i.val hile
    unfold logarithm.log_series_interval_loop.body
    by_cases hi : i < terms
    · rw [ite_eq_left hi, posMag_clone_eq odd]
      simp only [ok_bind]
      apply WP.spec_bind (posQ_whole_spec odd howf)
      intro denominator ⟨hdwf, hdv, hdl⟩
      have hdlimbs : posQLimbs denominator ≤ i.val + 1 := by omega
      apply WP.spec_bind (q_over_spec power .Pos denominator hpwf hdwf (by omega))
      intro term ⟨htv, htwf, htl⟩
      apply WP.spec_bind (q_add_spec sum term hswf htwf (by omega))
      intro sum1 ⟨hs1v, hs1wf, hs1l⟩
      apply WP.spec_bind (q_mul_spec power squared hpwf hsquared (by omega))
      intro power1 ⟨hp1v, hp1wf, hp1l⟩
      apply WP.spec_bind (posMag_plus_spec odd twoMag howf (by omega))
      intro odd1 ⟨ho1v, ho1wf, ho1l⟩
      apply WP.spec_bind (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      intro i1 hi1
      have hi1val : i1.val = i.val + 1 := by simpa using hi1
      rw [spec_ok]
      dsimp only
      constructor
      · refine ⟨by scalar_tac, hp1wf, ?_, ?_, hs1wf, ?_, ?_, ho1wf, ?_, ?_⟩
        · rw [hp1v, hpv, hsquaredValue, ← pow_add, hi1val]
          congr 1
        · rw [hi1val]
          nlinarith
        · rw [hs1v, hsv, htv, hpv, hdv, hov, hi1val, seriesSum_succ]
          norm_num [absSignQ]
        · rw [hi1val]
          nlinarith
        · rw [ho1v, hov, htwo, hi1val]
          omega
        · rw [hi1val]
          omega
      · scalar_tac
    · rw [ite_eq_right hi, spec_ok]
      have hfinal : i.val = terms.val := by scalar_tac
      rw [hfinal] at hpv hpl hsv hsl
      exact ⟨hpwf, hpv, hpl, hswf, hsv, hsl⟩
  · dsimp only
    have hzero : (0#u64).val = 0 := rfl
    rw [hzero]
    simp only [Nat.zero_le, zero_mul, mul_zero, zero_add, one_mul, pow_one,
      zero_pow (by decide : (2 : ℕ) ≠ 0), true_and]
    exact ⟨hpower, hpowerValue, hpowerLimbs, hsum, by simpa [seriesSum] using hsumValue,
      by omega, hodd, hoddValue, by omega⟩

theorem log_series_interval_spec (input : num.PosQ) (terms : Std.U64) (B : ℕ)
    (hwf : PosQWF input) (hlimbs : posQLimbs input ≤ B)
    (hcap : 64 * ((terms.val + 3) ^ 2 * (2 * B + 6)) + 128 < Usize.max) :
    logarithm.log_series_interval input terms ⦃ result =>
      match result with
      | .None => False
      | .Some interval => IntervalWF interval ∧
          absQ interval.lower = logLower (absPosQ input) terms.val ∧
          absQ interval.upper = logUpper (absPosQ input) terms.val ∧
          qLimbs interval.lower ≤ 4 * ((terms.val + 3) ^ 2 * (2 * B + 6)) + 8 ∧
          qLimbs interval.upper ≤ 4 * ((terms.val + 3) ^ 2 * (2 * B + 6)) + 8 ⦄ := by
  let R := 2 * B + 4
  let T := (terms.val + 3) ^ 2 * (R + 2)
  have hT : 2 * B + 6 ≤ T := by
    have h : 1 ≤ (terms.val + 3) ^ 2 := by
      have hp : (0 : ℕ) < (terms.val + 3) ^ 2 := by positivity
      omega
    have := Nat.mul_le_mul_right (2 * B + 6) h
    simp [T, R]
  have hcapT : 64 * T + 128 < Usize.max := by simpa [T, R] using hcap
  let z := (absPosQ input - 1) / (absPosQ input + 1)
  have hx := absPosQ_pos input hwf
  have hden : 0 < absPosQ input + 1 := by linarith
  have hz : |z| < 1 := by
    rw [abs_lt]
    constructor
    · dsimp [z]
      rw [lt_div_iff₀ hden]
      linarith
    · dsimp [z]
      rw [div_lt_iff₀ hden]
      linarith
  have hradiusDen : 0 < 1 - z ^ 2 := by
    have hz' := abs_lt.mp hz
    nlinarith
  unfold logarithm.log_series_interval
  apply WP.spec_bind (posQ_to_q_spec input hwf)
  intro x ⟨hxv, hxwf, hxl⟩
  apply WP.spec_bind q_one_spec
  intro one ⟨h1v, h1wf, h1l⟩
  apply WP.spec_bind (q_sub_spec x one hxwf h1wf (by omega))
  intro numerator ⟨hnv, hnwf, hnl⟩
  apply WP.spec_bind (q_add_spec x one hxwf h1wf (by omega))
  intro denominator ⟨hdv, hdwf, hdl⟩
  apply WP.spec_bind (divide_positive_spec numerator denominator hnwf hdwf
    (by rw [hdv, hxv, h1v]; exact hden) (by omega))
  intro ratio hratio
  cases ratio with
  | None => exact False.elim hratio
  | Some value =>
    rcases hratio with ⟨hv, hvwf, hvl⟩
    have hvz : absQ value = z := by simpa [hnv, hdv, hxv, h1v, z] using hv
    have hvlR : qLimbs value ≤ R := by dsimp [R]; omega
    apply WP.spec_bind (q_mul_spec value value hvwf hvwf (by omega))
    intro squared ⟨hsv, hswf, hsl⟩
    have hsvz : absQ squared = z ^ 2 := by rw [hsv, hvz]; ring
    have hslR : qLimbs squared ≤ 2 * R := by omega
    apply WP.spec_bind q_zero_spec
    intro zero ⟨hzv, hzwf, hzl⟩
    apply WP.spec_bind posMag_one_spec
    intro odd ⟨hov, howf, hol⟩
    apply WP.spec_bind (mag_from_u64_spec 2#u64)
    intro twoMag ⟨htv, htwf, htl⟩
    apply WP.spec_bind (series_loop_spec terms squared zero value odd twoMag z R
      hswf hsvz hslR hvwf hvz hvlR hzwf hzv hzl howf hov hol
      (by simpa using htv) htl (by omega))
    rintro ⟨power, sum⟩ ⟨hpwf, hpv, hpl, hsumwf, hsumv, hsuml⟩
    dsimp only at *
    have hb := series_storage_bounds R terms.val terms.val (le_refl _)
    have hpT : qLimbs power ≤ T := le_trans hpl hb.1
    have hsumT : qLimbs sum ≤ T := le_trans hsuml hb.2.1
    have hsT : qLimbs squared ≤ T := le_trans hslR hb.2.2.2
    apply WP.spec_bind (q_from_u64_spec 2#u64)
    intro twoQ ⟨h2v, h2wf, h2l⟩
    have h2 : absQ twoQ = 2 := by simpa using h2v
    apply WP.spec_bind (q_mul_spec twoQ sum h2wf hsumwf (by omega))
    intro center ⟨hcv, hcwf, hcl⟩
    apply WP.spec_bind (q_abs_spec power hpwf)
    intro absolutePower ⟨hav, hawf, hal⟩
    apply WP.spec_bind (q_mul_spec twoQ absolutePower h2wf hawf (by omega))
    intro radiusNumerator ⟨hrnv, hrnwf, hrnl⟩
    apply WP.spec_bind (q_sub_spec one squared h1wf hswf (by omega))
    intro radiusDenominator ⟨hrdv, hrdwf, hrdl⟩
    apply WP.spec_bind (divide_positive_spec radiusNumerator radiusDenominator hrnwf hrdwf
      (by rw [hrdv, h1v, hsvz]; exact hradiusDen) (by omega))
    intro radiusOption hradius
    cases radiusOption with
    | None => exact False.elim hradius
    | Some radius =>
      rcases hradius with ⟨hrv, hrwf, hrl⟩
      apply WP.spec_bind (q_sub_spec center radius hcwf hrwf (by omega))
      intro lower ⟨hlv, hlwf, hll⟩
      apply WP.spec_bind (q_add_spec center radius hcwf hrwf (by omega))
      intro upper ⟨huv, huwf, hul⟩
      have hc : absQ center = logSeriesCenter (absPosQ input) terms.val := by
        rw [hcv, h2, hsumv]
        rfl
      have hr : absQ radius = logSeriesRadius (absPosQ input) terms.val := by
        rw [hrv, hrnv, h2, hav, hpv, hrdv, h1v, hsvz, abs_pow]
        rfl
      rw [spec_ok]
      refine ⟨⟨hlwf, huwf⟩, ?_, ?_, ?_, ?_⟩
      · simpa [logLower, hc, hr] using hlv
      · simpa [logUpper, hc, hr] using huv
      · change qLimbs lower ≤ 4 * T + 8
        omega
      · change qLimbs upper ≤ 4 * T + 8
        omega

theorem log_series_interval_sound (input : num.PosQ) (terms : Std.U64) (B : ℕ)
    (hwf : PosQWF input) (hlimbs : posQLimbs input ≤ B)
    (hcap : 64 * ((terms.val + 3) ^ 2 * (2 * B + 6)) + 128 < Usize.max) :
    logarithm.log_series_interval input terms ⦃ result =>
      match result with
      | .None => False
      | .Some interval => IntervalWF interval ∧ Encloses (absPosQ input) interval ⦄ := by
  refine spec_mono (log_series_interval_spec input terms B hwf hlimbs hcap) ?_
  intro result hresult
  cases result with
  | None => exact hresult
  | Some interval =>
    rcases hresult with ⟨hwfInterval, hl, hu, _⟩
    refine ⟨hwfInterval, ?_⟩
    simpa [Encloses, hl, hu, logLower, logUpper] using
      logSeries_encloses (absPosQ input) (absPosQ_pos input hwf) terms.val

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
      ∃ k : ℤ, absQ result.exponent = (k : ℚ) ∧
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
      ∃ k : ℤ, absQ result.exponent = (k : ℚ) ∧
        absPosQ input = (2 : ℚ) ^ k * absPosQ result.mantissa ⦄
  rw [spec_ok]
  dsimp only
  refine ⟨hmwf, hewf, by omega, by omega, hlower, hupper, (k : ℤ) - (j : ℤ), ?_, hid⟩
  simpa using hev

/-- A polynomial limb budget for the actual evaluator. This bound depends only on the encoded
input size and the requested series order; it contains no hypothesis about a returned interval. -/
def logStorage (B n : ℕ) : ℕ :=
  (n + 3) ^ 2 * (2 * (B + 4 * (64 * B) + 2) + 6)

theorem log_interval_spec (input : num.Q) (terms : Std.U64) (B : ℕ)
    (hwf : QWF input) (hlimbs : qLimbs input ≤ B)
    (hcap : 1024 * logStorage B terms.val + 4096 < Usize.max) :
    logarithm.log_interval input terms ⦃ result =>
      match result with
      | .None => absQ input ≤ 0
      | .Some interval => 0 < absQ input ∧ IntervalWF interval ∧ Encloses (absQ input) interval ∧
          qLimbs interval.lower ≤ 3 * (4 * logStorage B terms.val + 8) + 1 ∧
          qLimbs interval.upper ≤ 3 * (4 * logStorage B terms.val + 8) + 1 ⦄ := by
  let N := B + 4 * (64 * B) + 2
  let T := logStorage B terms.val
  have hT : 2 * N + 6 ≤ T := by
    have h : 1 ≤ (terms.val + 3) ^ 2 := by
      have hp : (0 : ℕ) < (terms.val + 3) ^ 2 := by positivity
      omega
    have := Nat.mul_le_mul_right (2 * N + 6) h
    simp [T, N, logStorage]
  have hcapT : 1024 * T + 4096 < Usize.max := hcap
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
      apply WP.spec_bind (normalize_dyadic_spec size B hwf hlimbs (by dsimp [N] at hT; omega))
      intro normalized ⟨hmwf, hewf, hml, hel, hlow, hhigh, k, hev, hid⟩
      have hmN : posQLimbs normalized.mantissa ≤ N := by dsimp [N]; omega
      have heN : qLimbs normalized.exponent ≤ N := by dsimp [N]; omega
      apply WP.spec_bind (log_series_interval_spec normalized.mantissa terms N hmwf hmN
        (by change 64 * T + 128 < Usize.max; omega))
      intro mantissaOption hm
      cases mantissaOption with
      | None => exact False.elim hm
      | Some mantissa =>
        rcases hm with ⟨hmwfInterval, hmlv, hmuv, hmll, hmul⟩
        have hmantissa : Encloses (absPosQ normalized.mantissa) mantissa := by
          simpa [Encloses, hmlv, hmuv, logLower, logUpper] using
            logSeries_encloses (absPosQ normalized.mantissa) (absPosQ_pos _ hmwf) terms.val
        have hmllT : qLimbs mantissa.lower ≤ 4 * T + 8 := hmll
        have hmulT : qLimbs mantissa.upper ≤ 4 * T + 8 := hmul
        apply WP.spec_bind (q_is_zero_spec normalized.exponent hewf)
        intro isZero hzero
        by_cases hz : isZero = true
        · rw [ite_eq_left hz, spec_ok]
          have hcast : (k : ℚ) = 0 := by rw [← hev]; exact hzero.mp hz
          have hk : k = 0 := by exact_mod_cast hcast
          have hequal : absPosQ size = absPosQ normalized.mantissa := by simpa [hk] using hid
          exact ⟨hpositive, hmwfInterval, by simpa [hequal] using hmantissa, by omega, by omega⟩
        · rw [ite_eq_right hz]
          apply WP.spec_bind (two_spec (by omega))
          intro two ⟨htwf, htv, htl⟩
          apply WP.spec_bind (log_series_interval_spec two terms N htwf (by dsimp [N]; omega)
            (by change 64 * T + 128 < Usize.max; omega))
          intro twoOption ht
          cases twoOption with
          | None => exact False.elim ht
          | Some logTwo =>
            rcases ht with ⟨htwfInterval, htlv, htuv, htll, htul⟩
            have htwo : Encloses 2 logTwo := by
              simpa [Encloses, htlv, htuv, htv, logLower, logUpper] using
                logSeries_encloses (2 : ℚ) (by norm_num) terms.val
            have htllT : qLimbs logTwo.lower ≤ 4 * T + 8 := htll
            have htulT : qLimbs logTwo.upper ≤ 4 * T + 8 := htul
            apply WP.spec_bind (combine_dyadic_spec normalized.exponent mantissa logTwo (4 * T + 8)
              hewf hmwfInterval htwfInterval (by omega) hmllT hmulT htllT htulT (by omega))
            intro interval ⟨hiwf, hil, hiu, hill, hiul⟩
            rw [spec_ok]
            refine ⟨hpositive, hiwf, ?_, hill, hiul⟩
            have h := log_dyadic_range_reduction (absPosQ size) (absPosQ normalized.mantissa) k
              (absPosQ_pos _ hmwf) hid (absQ logTwo.lower) (absQ logTwo.upper)
              (absQ mantissa.lower) (absQ mantissa.upper)
              (by simpa [Encloses] using htwo) hmantissa
            simpa only [Encloses, hil, hiu, hev, add_comm] using h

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
