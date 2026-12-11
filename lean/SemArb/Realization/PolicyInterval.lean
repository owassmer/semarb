import SemArb.Realization.Conservation
import SemArb.Realization.FundingSpec

/-!
# Enclosures of continuous source expressions

An enclosure is a quantified statement about an original source expression. It does not
replace the source's cash, position, fill, or release coordinate with a finite state.
-/

set_option autoImplicit false

namespace SemArb.Realization.PolicyInterval

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers

/-- Closed rational enclosure, allowing endpoints of either sign. -/
def Between (lower upper value : ℚ) : Prop := lower ≤ value ∧ value ≤ upper

def productLower (al au bl bu : ℚ) : ℚ := min (min (al * bl) (al * bu)) (min (au * bl) (au * bu))
def productUpper (al au bl bu : ℚ) : ℚ := max (max (al * bl) (al * bu)) (max (au * bl) (au * bu))

theorem between_add {al au bl bu x y : ℚ} (ha : Between al au x) (hb : Between bl bu y) :
    Between (al + bl) (au + bu) (x + y) :=
  ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem between_neg {al au x : ℚ} (ha : Between al au x) : Between (-au) (-al) (-x) :=
  ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

private theorem scaled_between {lower upper x : ℚ} (scale : ℚ) (hx : Between lower upper x) :
    Between (min (scale * lower) (scale * upper)) (max (scale * lower) (scale * upper)) (scale * x) := by
  by_cases hs : 0 ≤ scale
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hx.1 hs),
      le_trans (mul_le_mul_of_nonneg_left hx.2 hs) (le_max_right _ _)⟩
  · have hn : scale ≤ 0 := le_of_not_ge hs
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hx.2 hn),
      le_trans (mul_le_mul_of_nonpos_left hx.1 hn) (le_max_left _ _)⟩

/-- All four corners bound a product throughout the two original intervals. -/
theorem between_mul {al au bl bu x y : ℚ} (ha : Between al au x) (hb : Between bl bu y) :
    Between (productLower al au bl bu) (productUpper al au bl bu) (x * y) := by
  have hxy := scaled_between y ha
  have hlo := scaled_between al hb
  have hup := scaled_between au hb
  rw [mul_comm y al, mul_comm y au, mul_comm y x] at hxy
  exact ⟨le_trans (min_le_min hlo.1 hup.1) hxy.1,
    le_trans hxy.2 (max_le_max hlo.2 hup.2)⟩

theorem between_least {al au bl bu x y : ℚ} (ha : Between al au x) (hb : Between bl bu y) :
    Between (min al bl) (min au bu) (min x y) :=
  ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩

theorem between_greatest {al au bl bu x y : ℚ} (ha : Between al au x) (hb : Between bl bu y) :
    Between (max al bl) (max au bu) (max x y) :=
  ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩

theorem between_hull_left {al au bl bu x : ℚ} (ha : Between al au x) :
    Between (min al bl) (max au bu) x :=
  ⟨le_trans (min_le_left _ _) ha.1, le_trans ha.2 (le_max_left _ _)⟩

theorem between_hull_right {al au bl bu x : ℚ} (hb : Between bl bu x) :
    Between (min al bl) (max au bu) x :=
  ⟨le_trans (min_le_right _ _) hb.1, le_trans hb.2 (le_max_right _ _)⟩

/-- A divisor whose full enclosure has one strict sign has a bounded reciprocal. -/
theorem between_reciprocal {lower upper x : ℚ} (hx : Between lower upper x)
    (hsign : 0 < lower ∨ upper < 0) : Between (1 / upper) (1 / lower) (1 / x) := by
  rcases hsign with hp | hn
  · have hxpos : 0 < x := lt_of_lt_of_le hp hx.1
    exact ⟨one_div_le_one_div_of_le hxpos hx.2, one_div_le_one_div_of_le hp hx.1⟩
  · have hxneg : x < 0 := lt_of_le_of_lt hx.2 hn
    exact ⟨one_div_le_one_div_of_neg_of_le hn hx.2, one_div_le_one_div_of_neg_of_le hxneg hx.1⟩

theorem between_div {al au bl bu x y : ℚ} (ha : Between al au x) (hb : Between bl bu y)
    (hsign : 0 < bl ∨ bu < 0) :
    Between (productLower al au (1 / bu) (1 / bl))
      (productUpper al au (1 / bu) (1 / bl)) (x / y) := by
  simpa only [mul_one_div] using between_mul ha (between_reciprocal hb hsign)

theorem between_round (mode : SemArb.World.Rounding) (quantum : SemArb.World.Quantum)
    {lower upper x : ℚ} (hx : Between lower upper x) :
    Between (mode.apply quantum lower) (mode.apply quantum upper) (mode.apply quantum x) :=
  ⟨Funding.rounding_apply_mono mode quantum hx.1, Funding.rounding_apply_mono mode quantum hx.2⟩

theorem ordered_condition {al au bl bu x y : ℚ} (ha : Between al au x) (hb : Between bl bu y)
    (h : au ≤ bl) : x ≤ y := le_trans ha.2 (le_trans h hb.1)

theorem strict_reverse_condition {al au bl bu x y : ℚ} (ha : Between al au x) (hb : Between bl bu y)
    (h : bu < al) : y < x := lt_of_le_of_lt hb.2 (lt_of_lt_of_le h ha.1)

/-- Canonical rational endpoints and their machine storage bound. Ordering is checked separately. -/
structure IntervalRepresentation (interval : policy_interval.ScalarInterval) (B : Nat) : Prop where
  lower_wf : QWF interval.lower
  upper_wf : QWF interval.upper
  lower_size : qLimbs interval.lower ≤ B
  upper_size : qLimbs interval.upper ≤ B

structure IntervalFits (interval : policy_interval.ScalarInterval) (B : Nat) : Prop
    extends IntervalRepresentation interval B where
  ordered : absQ interval.lower ≤ absQ interval.upper

def IntervalValues (interval : policy_interval.ScalarInterval) (lower upper : ℚ) (B : Nat) : Prop :=
  IntervalFits interval B ∧ absQ interval.lower = lower ∧ absQ interval.upper = upper

theorem IntervalFits.enlarge {interval : policy_interval.ScalarInterval} {B C : Nat}
    (h : IntervalFits interval B) (hBC : B ≤ C) : IntervalFits interval C :=
  ⟨⟨h.lower_wf, h.upper_wf, le_trans h.lower_size hBC, le_trans h.upper_size hBC⟩, h.ordered⟩

theorem IntervalValues.contains {interval : policy_interval.ScalarInterval} {lower upper value : ℚ} {B : Nat}
    (h : IntervalValues interval lower upper B) (hv : Between lower upper value) :
    Between (absQ interval.lower) (absQ interval.upper) value := by
  simpa only [h.2.1, h.2.2] using hv

private theorem interval_clone_eq (interval : policy_interval.ScalarInterval) :
    policy_interval.ScalarInterval.Insts.CoreCloneClone.clone interval = ok interval := by
  simp [policy_interval.ScalarInterval.Insts.CoreCloneClone.clone, q_clone_eq]

theorem interval_valid_spec (interval : policy_interval.ScalarInterval) (B : Nat)
    (h : IntervalRepresentation interval B) (hcap : 2 * B < Usize.max) :
    policy_interval.interval_valid interval ⦃ valid => valid = true ↔ absQ interval.lower ≤ absQ interval.upper ⦄ := by
  unfold policy_interval.interval_valid
  apply WP.spec_bind (q_compare_spec interval.lower interval.upper h.lower_wf h.upper_wf
    (by have := h.lower_size; have := h.upper_size; omega))
  intro cmp hcmp
  cases cmp <;> simp_all [cmpRel]
  linarith

theorem interval_zero_spec (interval : policy_interval.ScalarInterval) (B : Nat)
    (h : IntervalRepresentation interval B) :
    policy_interval.interval_zero interval ⦃ isZero =>
      isZero = true ↔ absQ interval.lower = 0 ∧ absQ interval.upper = 0 ⦄ := by
  unfold policy_interval.interval_zero
  apply WP.spec_bind (q_is_zero_spec interval.lower h.lower_wf)
  intro lowerZero hlower
  cases lowerZero with
  | false => simp_all
  | true =>
    have hl : absQ interval.lower = 0 := hlower.mp rfl
    simpa [hl] using q_is_zero_spec interval.upper h.upper_wf

theorem interval_singleton_spec (value : num.Q) (hwf : QWF value) :
    policy_interval.interval_singleton value ⦃ interval =>
      IntervalValues interval (absQ value) (absQ value) (qLimbs value) ⦄ := by
  unfold policy_interval.interval_singleton
  rw [q_clone_eq]
  simp only [ok_bind, spec_ok]
  exact ⟨⟨⟨hwf, hwf, le_rfl, le_rfl⟩, le_rfl⟩, rfl, rfl⟩

theorem interval_add_spec (a b : policy_interval.ScalarInterval) (B C : Nat)
    (ha : IntervalFits a B) (hb : IntervalFits b C)
    (hcap : 2 * (B + C) + 4 < Usize.max) :
    policy_interval.interval_add a b ⦃ interval =>
      IntervalValues interval (absQ a.lower + absQ b.lower) (absQ a.upper + absQ b.upper) (B + C + 1) ⦄ := by
  unfold policy_interval.interval_add
  apply WP.spec_bind (q_add_spec a.lower b.lower ha.lower_wf hb.lower_wf
    (by have := ha.lower_size; have := hb.lower_size; omega))
  intro lower ⟨hl, hlwf, hls⟩
  apply WP.spec_bind (q_add_spec a.upper b.upper ha.upper_wf hb.upper_wf
    (by have := ha.upper_size; have := hb.upper_size; omega))
  intro upper ⟨hu, huwf, hus⟩
  rw [spec_ok]
  refine ⟨⟨⟨hlwf, huwf, ?_, ?_⟩, ?_⟩, hl, hu⟩
  · change qLimbs lower ≤ B + C + 1
    have := ha.lower_size; have := hb.lower_size; omega
  · change qLimbs upper ≤ B + C + 1
    have := ha.upper_size; have := hb.upper_size; omega
  · rw [hl, hu]
    exact add_le_add ha.ordered hb.ordered

theorem interval_neg_spec (a : policy_interval.ScalarInterval) (B : Nat) (ha : IntervalFits a B) :
    policy_interval.interval_neg a ⦃ interval =>
      IntervalValues interval (-absQ a.upper) (-absQ a.lower) B ⦄ := by
  unfold policy_interval.interval_neg
  apply WP.spec_bind (q_neg_spec a.upper ha.upper_wf)
  intro lower ⟨hl, hlwf, hls⟩
  apply WP.spec_bind (q_neg_spec a.lower ha.lower_wf)
  intro upper ⟨hu, huwf, hus⟩
  rw [spec_ok]
  exact ⟨⟨⟨hlwf, huwf, by rw [hls]; exact ha.upper_size,
    by rw [hus]; exact ha.lower_size⟩, by rw [hl, hu]; exact neg_le_neg ha.ordered⟩, hl, hu⟩

theorem interval_hull_spec (a b : policy_interval.ScalarInterval) (B C : Nat)
    (ha : IntervalFits a B) (hb : IntervalFits b C) (hcap : B + C < Usize.max) :
    policy_interval.interval_hull a b ⦃ interval =>
      IntervalValues interval (min (absQ a.lower) (absQ b.lower))
        (max (absQ a.upper) (absQ b.upper)) (max B C) ⦄ := by
  unfold policy_interval.interval_hull
  apply WP.spec_bind (q_min_spec a.lower b.lower ha.lower_wf hb.lower_wf
    (by have := ha.lower_size; have := hb.lower_size; omega))
  intro lower ⟨hl, hlwf, hls⟩
  apply WP.spec_bind (q_max_spec a.upper b.upper ha.upper_wf hb.upper_wf
    (by have := ha.upper_size; have := hb.upper_size; omega))
  intro upper ⟨hu, huwf, hus⟩
  rw [spec_ok]
  refine ⟨⟨⟨hlwf, huwf, ?_, ?_⟩, ?_⟩, hl, hu⟩
  · exact le_trans hls (max_le_max ha.lower_size hb.lower_size)
  · exact le_trans hus (max_le_max ha.upper_size hb.upper_size)
  · rw [hl, hu]
    exact le_trans (min_le_left _ _) (le_trans ha.ordered (le_max_left _ _))

theorem interval_least_spec (a b : policy_interval.ScalarInterval) (B C : Nat)
    (ha : IntervalFits a B) (hb : IntervalFits b C) (hcap : B + C < Usize.max) :
    policy_interval.interval_least a b ⦃ interval =>
      IntervalValues interval (min (absQ a.lower) (absQ b.lower))
        (min (absQ a.upper) (absQ b.upper)) (max B C) ⦄ := by
  unfold policy_interval.interval_least
  apply WP.spec_bind (q_min_spec a.lower b.lower ha.lower_wf hb.lower_wf
    (by have := ha.lower_size; have := hb.lower_size; omega))
  intro lower ⟨hl, hlwf, hls⟩
  apply WP.spec_bind (q_min_spec a.upper b.upper ha.upper_wf hb.upper_wf
    (by have := ha.upper_size; have := hb.upper_size; omega))
  intro upper ⟨hu, huwf, hus⟩
  rw [spec_ok]
  refine ⟨⟨⟨hlwf, huwf, ?_, ?_⟩, ?_⟩, hl, hu⟩
  · exact le_trans hls (max_le_max ha.lower_size hb.lower_size)
  · exact le_trans hus (max_le_max ha.upper_size hb.upper_size)
  · rw [hl, hu]
    exact min_le_min ha.ordered hb.ordered

theorem interval_greatest_spec (a b : policy_interval.ScalarInterval) (B C : Nat)
    (ha : IntervalFits a B) (hb : IntervalFits b C) (hcap : B + C < Usize.max) :
    policy_interval.interval_greatest a b ⦃ interval =>
      IntervalValues interval (max (absQ a.lower) (absQ b.lower))
        (max (absQ a.upper) (absQ b.upper)) (max B C) ⦄ := by
  unfold policy_interval.interval_greatest
  apply WP.spec_bind (q_max_spec a.lower b.lower ha.lower_wf hb.lower_wf
    (by have := ha.lower_size; have := hb.lower_size; omega))
  intro lower ⟨hl, hlwf, hls⟩
  apply WP.spec_bind (q_max_spec a.upper b.upper ha.upper_wf hb.upper_wf
    (by have := ha.upper_size; have := hb.upper_size; omega))
  intro upper ⟨hu, huwf, hus⟩
  rw [spec_ok]
  refine ⟨⟨⟨hlwf, huwf, ?_, ?_⟩, ?_⟩, hl, hu⟩
  · exact le_trans hls (max_le_max ha.lower_size hb.lower_size)
  · exact le_trans hus (max_le_max ha.upper_size hb.upper_size)
  · rw [hl, hu]
    exact max_le_max ha.ordered hb.ordered

theorem interval_mul_spec (a b : policy_interval.ScalarInterval) (B C : Nat)
    (ha : IntervalFits a B) (hb : IntervalFits b C)
    (hcap : 2 * (B + C) + 2 < Usize.max) :
    policy_interval.interval_mul a b ⦃ interval =>
      IntervalValues interval (productLower (absQ a.lower) (absQ a.upper) (absQ b.lower) (absQ b.upper))
        (productUpper (absQ a.lower) (absQ a.upper) (absQ b.lower) (absQ b.upper)) (B + C) ⦄ := by
  unfold policy_interval.interval_mul
  apply WP.spec_bind (q_mul_spec a.lower b.lower ha.lower_wf hb.lower_wf
    (by have := ha.lower_size; have := hb.lower_size; omega))
  intro ll ⟨hll, hllwf, hllsize⟩
  apply WP.spec_bind (q_mul_spec a.lower b.upper ha.lower_wf hb.upper_wf
    (by have := ha.lower_size; have := hb.upper_size; omega))
  intro lu ⟨hlu, hluwf, hlusize⟩
  apply WP.spec_bind (q_mul_spec a.upper b.lower ha.upper_wf hb.lower_wf
    (by have := ha.upper_size; have := hb.lower_size; omega))
  intro ul ⟨hul, hulwf, hulsize⟩
  apply WP.spec_bind (q_mul_spec a.upper b.upper ha.upper_wf hb.upper_wf
    (by have := ha.upper_size; have := hb.upper_size; omega))
  intro uu ⟨huu, huuwf, huusize⟩
  have hlls : qLimbs ll ≤ B + C := by have := ha.lower_size; have := hb.lower_size; omega
  have hlus : qLimbs lu ≤ B + C := by have := ha.lower_size; have := hb.upper_size; omega
  have huls : qLimbs ul ≤ B + C := by have := ha.upper_size; have := hb.lower_size; omega
  have huus : qLimbs uu ≤ B + C := by have := ha.upper_size; have := hb.upper_size; omega
  apply WP.spec_bind (q_min_spec ll lu hllwf hluwf (by omega))
  intro l1 ⟨hl1, hl1wf, hl1size⟩
  apply WP.spec_bind (q_min_spec l1 ul hl1wf hulwf (by omega))
  intro l2 ⟨hl2, hl2wf, hl2size⟩
  apply WP.spec_bind (q_min_spec l2 uu hl2wf huuwf (by omega))
  intro lower ⟨hl, hlwf, hls⟩
  apply WP.spec_bind (q_max_spec ll lu hllwf hluwf (by omega))
  intro u1 ⟨hu1, hu1wf, hu1size⟩
  apply WP.spec_bind (q_max_spec u1 ul hu1wf hulwf (by omega))
  intro u2 ⟨hu2, hu2wf, hu2size⟩
  apply WP.spec_bind (q_max_spec u2 uu hu2wf huuwf (by omega))
  intro upper ⟨hu, huwf, hus⟩
  rw [spec_ok]
  have hlvalue : absQ lower = productLower (absQ a.lower) (absQ a.upper) (absQ b.lower) (absQ b.upper) := by
    simp only [hl, hl2, hl1, hll, hlu, hul, huu, productLower, min_assoc]
  have huvalue : absQ upper = productUpper (absQ a.lower) (absQ a.upper) (absQ b.lower) (absQ b.upper) := by
    simp only [hu, hu2, hu1, hll, hlu, hul, huu, productUpper, max_assoc]
  refine ⟨⟨⟨hlwf, huwf, by change qLimbs lower ≤ B + C; omega,
    by change qLimbs upper ≤ B + C; omega⟩, ?_⟩, hlvalue, huvalue⟩
  rw [hlvalue, huvalue]
  have hbound := between_mul (show Between (absQ a.lower) (absQ a.upper) (absQ a.lower) from ⟨le_rfl, ha.ordered⟩)
    (show Between (absQ b.lower) (absQ b.upper) (absQ b.lower) from ⟨le_rfl, hb.ordered⟩)
  exact le_trans hbound.1 hbound.2

theorem interval_round_spec (mode : amount.Rounding) (quantum : num.PosQ)
    (a : policy_interval.ScalarInterval) (B : Nat) (hq : PosQWF quantum) (ha : IntervalFits a B)
    (hcap : 2 * (B + 2 * posQLimbs quantum) + 10 < Usize.max) :
    policy_interval.interval_round mode quantum a ⦃ interval =>
      IntervalValues interval ((absRounding mode).apply (absQuantum quantum hq) (absQ a.lower))
        ((absRounding mode).apply (absQuantum quantum hq) (absQ a.upper)) (B + 2 * posQLimbs quantum + 2) ⦄ := by
  unfold policy_interval.interval_round
  apply WP.spec_bind (rounding_apply_spec mode quantum a.lower hq ha.lower_wf (by have := ha.lower_size; omega))
  intro lower ⟨hl, hlwf, hls⟩
  apply WP.spec_bind (rounding_apply_spec mode quantum a.upper hq ha.upper_wf (by have := ha.upper_size; omega))
  intro upper ⟨hu, huwf, hus⟩
  rw [spec_ok]
  refine ⟨⟨⟨hlwf, huwf, ?_, ?_⟩, ?_⟩, hl, hu⟩
  · change qLimbs lower ≤ B + 2 * posQLimbs quantum + 2
    have := ha.lower_size; omega
  · change qLimbs upper ≤ B + 2 * posQLimbs quantum + 2
    have := ha.upper_size; omega
  · rw [hl, hu]
    exact Funding.rounding_apply_mono _ _ ha.ordered

def ReciprocalFacts (a : policy_interval.ScalarInterval) (B : Nat)
    (result : opt.Opt policy_interval.ScalarInterval) : Prop :=
  match result with
  | .None => True
  | .Some interval =>
    IntervalValues interval (1 / absQ a.upper) (1 / absQ a.lower) (B + 1) ∧
    (0 < absQ a.lower ∨ absQ a.upper < 0)

private def reciprocalEndpoints (a : policy_interval.ScalarInterval) :
    Result (opt.Opt policy_interval.ScalarInterval) :=
  match a.upper with
  | .Zero =>
    match a.lower with
    | .Zero => ok .None
    | .Of _ _ => ok .None
  | .Of upper_sign upper_size =>
    match a.lower with
    | .Zero => ok .None
    | .Of lower_sign lower_size => do
      let one ← num.Q.one
      let lower ← num.Q.over one upper_sign upper_size
      let upper ← num.Q.over one lower_sign lower_size
      ok (.Some { lower, upper })

private theorem reciprocal_endpoints_spec (a : policy_interval.ScalarInterval) (B : Nat)
    (ha : IntervalFits a B) (hsign : 0 < absQ a.lower ∨ absQ a.upper < 0)
    (hcap : 2 * (B + 1) + 2 < Usize.max) :
    reciprocalEndpoints a ⦃ result => ReciprocalFacts a B result ⦄ := by
  rcases a with ⟨low, high⟩
  cases low with
  | Zero => cases high <;> simp [reciprocalEndpoints, ReciprocalFacts]
  | Of lower_sign lower_size =>
    cases high with
    | Zero => simp [reciprocalEndpoints, ReciprocalFacts]
    | Of upper_sign upper_size =>
      unfold reciprocalEndpoints
      apply WP.spec_bind q_one_spec
      intro one ⟨hone, honewf, honesize⟩
      have hlo : PosQWF lower_size := ha.lower_wf
      have hhi : PosQWF upper_size := ha.upper_wf
      have hls : posQLimbs lower_size ≤ B := ha.lower_size
      have hus : posQLimbs upper_size ≤ B := ha.upper_size
      apply WP.spec_bind (q_over_spec one upper_sign upper_size honewf hhi (by omega))
      intro lower ⟨hl, hlwf, hlsize⟩
      apply WP.spec_bind (q_over_spec one lower_sign lower_size honewf hlo (by omega))
      intro upper ⟨hu, huwf, husize⟩
      rw [spec_ok]
      rw [hone] at hl hu
      have hlvalue : absQ lower = 1 / absQ (.Of upper_sign upper_size) := hl
      have huvalue : absQ upper = 1 / absQ (.Of lower_sign lower_size) := hu
      refine ⟨⟨⟨⟨hlwf, huwf, by change qLimbs lower ≤ B + 1; omega,
        by change qLimbs upper ≤ B + 1; omega⟩, ?_⟩, hlvalue, huvalue⟩, hsign⟩
      rw [hlvalue, huvalue]
      exact (between_reciprocal ⟨le_rfl, ha.ordered⟩ hsign).1

theorem interval_reciprocal_spec (a : policy_interval.ScalarInterval) (B : Nat)
    (ha : IntervalFits a B) (hcap : 2 * (B + 1) + 2 < Usize.max) :
    policy_interval.interval_reciprocal a ⦃ result => ReciprocalFacts a B result ⦄ := by
  unfold policy_interval.interval_reciprocal
  apply WP.spec_bind (q_is_positive_spec a.lower ha.lower_wf)
  intro positive hpositive
  by_cases hp : positive = true
  · rw [ite_eq_left hp]
    exact reciprocal_endpoints_spec a B ha (Or.inl (hpositive.mp hp)) hcap
  · rw [ite_eq_right hp]
    apply WP.spec_bind (q_is_negative_spec a.upper ha.upper_wf)
    intro negative hnegative
    by_cases hn : negative = true
    · rw [ite_eq_left hn]
      exact reciprocal_endpoints_spec a B ha (Or.inr (hnegative.mp hn)) hcap
    · simp [hn, ReciprocalFacts]

def DivisionFacts (a b : policy_interval.ScalarInterval) (B C : Nat)
    (result : opt.Opt policy_interval.ScalarInterval) : Prop :=
  match result with
  | .None => True
  | .Some interval =>
    IntervalFits interval (B + C + 1) ∧ (0 < absQ b.lower ∨ absQ b.upper < 0) ∧
    ∀ x y, Between (absQ a.lower) (absQ a.upper) x → Between (absQ b.lower) (absQ b.upper) y →
      Between (absQ interval.lower) (absQ interval.upper) (x / y)

theorem interval_div_spec (a b : policy_interval.ScalarInterval) (B C : Nat)
    (ha : IntervalFits a B) (hb : IntervalFits b C)
    (hcap : 2 * (B + C + 1) + 2 < Usize.max) :
    policy_interval.interval_div a b ⦃ result => DivisionFacts a b B C result ⦄ := by
  unfold policy_interval.interval_div
  apply WP.spec_bind (interval_reciprocal_spec b C hb (by omega))
  intro reciprocal hreciprocal
  cases reciprocal with
  | None => simp [DivisionFacts]
  | Some inverse =>
    obtain ⟨hvalues, hsign⟩ := hreciprocal
    apply WP.spec_bind (interval_mul_spec a inverse B (C + 1) ha hvalues.1 (by omega))
    intro result hresult
    rw [spec_ok]
    refine ⟨hresult.1.enlarge (by omega), hsign, ?_⟩
    intro x y hx hy
    have hinverse := hvalues.contains (between_reciprocal hy hsign)
    have hproduct := hresult.contains (between_mul hx hinverse)
    simpa only [mul_one_div] using hproduct

def ComparisonFacts (a b : policy_interval.ScalarInterval) (result : opt.Opt Bool) : Prop :=
  match result with
  | .None => True
  | .Some true => absQ a.upper ≤ absQ b.lower
  | .Some false => absQ b.upper < absQ a.lower

theorem interval_comparison_spec (a b : policy_interval.ScalarInterval) (B C : Nat)
    (ha : IntervalRepresentation a B) (hb : IntervalRepresentation b C)
    (hcap : B + C < Usize.max) :
    policy_interval.interval_comparison a b ⦃ result => ComparisonFacts a b result ⦄ := by
  unfold policy_interval.interval_comparison
  apply WP.spec_bind (q_compare_spec a.upper b.lower ha.upper_wf hb.lower_wf
    (by have := ha.upper_size; have := hb.lower_size; omega))
  intro first hfirst
  cases first with
  | Less => simp_all [ComparisonFacts, cmpRel]; linarith
  | Equal => simp_all [ComparisonFacts, cmpRel]
  | Greater =>
    simp only [ok_bind, ↓reduceIte]
    apply WP.spec_bind (q_compare_spec b.upper a.lower hb.upper_wf ha.lower_wf
      (by have := hb.upper_size; have := ha.lower_size; omega))
    intro second hsecond
    cases second <;> simp_all [ComparisonFacts, cmpRel]

def EnclosureFits (result : opt.Opt policy_interval.ScalarInterval) (B : Nat) : Prop :=
  match result with
  | .None => True
  | .Some interval => IntervalFits interval B

def Encloses (result : opt.Opt policy_interval.ScalarInterval) (value : ℚ) : Prop :=
  match result with
  | .None => True
  | .Some interval => Between (absQ interval.lower) (absQ interval.upper) value

theorem EnclosureFits.enlarge {result : opt.Opt policy_interval.ScalarInterval} {B C : Nat}
    (h : EnclosureFits result B) (hBC : B ≤ C) : EnclosureFits result C := by
  cases result with
  | None => trivial
  | Some interval => exact IntervalFits.enlarge h hBC

private theorem zero_enclosure_spec :
    (do let q ← num.Q.zero
        let interval ← policy_interval.interval_singleton q
        ok (opt.Opt.Some interval)) ⦃ result => EnclosureFits result 0 ∧ Encloses result 0 ⦄ := by
  simp only [num.Q.zero, ok_bind]
  apply WP.spec_bind (interval_singleton_spec .Zero trivial)
  intro interval hinterval
  rw [spec_ok]
  exact ⟨hinterval.1, hinterval.contains (by simp [Between, absQ])⟩

private theorem zero_enclosed_value (interval : policy_interval.ScalarInterval) (value : ℚ)
    (hz : absQ interval.lower = 0 ∧ absQ interval.upper = 0)
    (hv : Between (absQ interval.lower) (absQ interval.upper) value) : value = 0 := by
  rw [hz.1, hz.2] at hv
  exact le_antisymm hv.2 hv.1

/-- Exact zero annihilates an unbounded coordinate; no artificial time bound is introduced. -/
theorem multiply_enclosures_spec (a b : opt.Opt policy_interval.ScalarInterval) (B C : Nat)
    (ha : EnclosureFits a B) (hb : EnclosureFits b C) (hcap : 2 * (B + C) + 2 < Usize.max) :
    policy_interval.multiply_enclosures a b ⦃ result =>
      EnclosureFits result (B + C) ∧
      ∀ x y, Encloses a x → Encloses b y → Encloses result (x * y) ⦄ := by
  unfold policy_interval.multiply_enclosures
  cases a with
  | None =>
    cases b with
    | None => simp [EnclosureFits, Encloses]
    | Some right =>
      apply WP.spec_bind (interval_zero_spec right C hb.toIntervalRepresentation)
      intro zero hzero
      by_cases hz : zero = true
      · rw [ite_eq_left hz]
        refine spec_mono zero_enclosure_spec ?_
        intro result hresult
        refine ⟨hresult.1.enlarge (Nat.zero_le _), ?_⟩
        intro x y _ hy
        have hyzero := zero_enclosed_value right y (hzero.mp hz) hy
        simpa only [hyzero, mul_zero] using hresult.2
      · simp [hz, EnclosureFits, Encloses]
  | Some left =>
    apply WP.spec_bind (interval_zero_spec left B ha.toIntervalRepresentation)
    intro zero hzero
    by_cases hz : zero = true
    · rw [ite_eq_left hz]
      refine spec_mono zero_enclosure_spec ?_
      intro result hresult
      refine ⟨hresult.1.enlarge (Nat.zero_le _), ?_⟩
      intro x y hx _
      have hxzero := zero_enclosed_value left x (hzero.mp hz) hx
      simpa only [hxzero, zero_mul] using hresult.2
    · rw [ite_eq_right hz]
      cases b with
      | None => simp [EnclosureFits, Encloses]
      | Some right =>
        apply WP.spec_bind (interval_zero_spec right C hb.toIntervalRepresentation)
        intro zeroRight hzeroRight
        by_cases hzr : zeroRight = true
        · rw [ite_eq_left hzr]
          refine spec_mono zero_enclosure_spec ?_
          intro result hresult
          refine ⟨hresult.1.enlarge (Nat.zero_le _), ?_⟩
          intro x y _ hy
          have hyzero := zero_enclosed_value right y (hzeroRight.mp hzr) hy
          simpa only [hyzero, mul_zero] using hresult.2
        · rw [ite_eq_right hzr]
          apply WP.spec_bind (interval_mul_spec left right B C ha hb hcap)
          intro interval hinterval
          rw [spec_ok]
          exact ⟨hinterval.1, fun x y hx hy => hinterval.contains (between_mul hx hy)⟩

theorem hull_enclosures_spec (a b : opt.Opt policy_interval.ScalarInterval) (B C : Nat)
    (ha : EnclosureFits a B) (hb : EnclosureFits b C) (hcap : B + C < Usize.max) :
    policy_interval.hull_enclosures a b ⦃ result =>
      EnclosureFits result (max B C) ∧
      ∀ value, Encloses a value ∨ Encloses b value → Encloses result value ⦄ := by
  unfold policy_interval.hull_enclosures
  cases a with
  | None => cases b <;> simp [EnclosureFits, Encloses]
  | Some left =>
    cases b with
    | None => simp [EnclosureFits, Encloses]
    | Some right =>
      apply WP.spec_bind (interval_hull_spec left right B C ha hb hcap)
      intro interval hinterval
      rw [spec_ok]
      refine ⟨hinterval.1, ?_⟩
      intro value hv
      rcases hv with hl | hr
      · exact hinterval.contains (between_hull_left hl)
      · exact hinterval.contains (between_hull_right hr)

def Compared (result : opt.Opt Bool) (x y : ℚ) : Prop :=
  match result with
  | .None => True
  | .Some decision => decision = true ↔ x ≤ y

theorem compare_enclosures_spec (a b : opt.Opt policy_interval.ScalarInterval) (B C : Nat)
    (ha : EnclosureFits a B) (hb : EnclosureFits b C) (hcap : B + C < Usize.max) :
    policy_interval.compare_enclosures a b ⦃ result =>
      ∀ x y, Encloses a x → Encloses b y → Compared result x y ⦄ := by
  unfold policy_interval.compare_enclosures
  cases a with
  | None => cases b <;> simp [Compared]
  | Some left =>
    cases b with
    | None => simp [Compared]
    | Some right =>
      refine spec_mono (interval_comparison_spec left right B C ha.toIntervalRepresentation
        hb.toIntervalRepresentation hcap) ?_
      intro decision hdecision x y hx hy
      cases decision with
      | None => trivial
      | Some decision =>
        cases decision with
        | true => simpa [Compared] using ordered_condition hx hy hdecision
        | false => simpa [Compared] using not_le_of_gt (strict_reverse_condition hx hy hdecision)

/-- None and absent coordinates remain unbounded. Only an explicit interval constrains a source input. -/
def BoxContains (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (env : Std.Usize → ℚ) : Prop :=
  ∀ (coordinate : Std.Usize) (hi : coordinate.val < bounds.val.length),
    match bounds.val[coordinate.val]'hi with
    | .None => True
    | .Some interval => Between (absQ interval.lower) (absQ interval.upper) (env coordinate)

def BoundsRepresentation (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (B : Nat) : Prop :=
  ∀ bound ∈ bounds.val, match bound with
    | .None => True
    | .Some interval => IntervalRepresentation interval B

/-- Storage of the returned endpoints. Temporary arithmetic workspace is not carried into
the parent expression as though it were part of the returned rational. -/
def endpointLimbCap (inputLimbs : Nat) : amount.ScalarExpr Std.Usize → Nat
  | .Const value => max (qLimbs value) 1
  | .Input _ => inputLimbs
  | .Add a b => endpointLimbCap inputLimbs a + endpointLimbCap inputLimbs b + 1
  | .Mul a b => endpointLimbCap inputLimbs a + endpointLimbCap inputLimbs b
  | .Least a b | .Greatest a b => max (endpointLimbCap inputLimbs a) (endpointLimbCap inputLimbs b)
  | .Neg a => endpointLimbCap inputLimbs a
  | .DivOr a b otherwise => max
      (endpointLimbCap inputLimbs a + endpointLimbCap inputLimbs b + 1)
      (endpointLimbCap inputLimbs otherwise)
  | .IfLe _ _ whenLe otherwise =>
      max (endpointLimbCap inputLimbs whenLe) (endpointLimbCap inputLimbs otherwise)
  | .Round _ quantum a => endpointLimbCap inputLimbs a + 2 * posQLimbs quantum + 2

/-- Peak limb workspace of the structural calculation. Long sums accumulate returned
endpoint storage linearly, rather than repeatedly doubling all earlier temporaries. -/
def intervalLimbCap (inputLimbs : Nat) : amount.ScalarExpr Std.Usize → Nat
  | .Const value => max (qLimbs value) 1
  | .Input _ => 2 * inputLimbs + 2
  | .Add a b | .Mul a b | .Least a b | .Greatest a b =>
      max (max (intervalLimbCap inputLimbs a) (intervalLimbCap inputLimbs b))
        (2 * (endpointLimbCap inputLimbs a + endpointLimbCap inputLimbs b) + 4)
  | .Neg a => intervalLimbCap inputLimbs a
  | .DivOr a b otherwise =>
      max (max (max (intervalLimbCap inputLimbs a) (intervalLimbCap inputLimbs b))
        (intervalLimbCap inputLimbs otherwise))
        (2 * (endpointLimbCap inputLimbs a + endpointLimbCap inputLimbs b + 1) + 4)
  | .IfLe a b whenLe otherwise =>
      max (max (max (intervalLimbCap inputLimbs a) (intervalLimbCap inputLimbs b))
        (max (intervalLimbCap inputLimbs whenLe) (intervalLimbCap inputLimbs otherwise)))
        (2 * (endpointLimbCap inputLimbs a + endpointLimbCap inputLimbs b +
          endpointLimbCap inputLimbs whenLe + endpointLimbCap inputLimbs otherwise) + 4)
  | .Round _ quantum a => max (intervalLimbCap inputLimbs a)
      (2 * (endpointLimbCap inputLimbs a + 2 * posQLimbs quantum) + 10)

theorem endpointLimbCap_le_intervalLimbCap (inputLimbs : Nat) (expression : amount.ScalarExpr Std.Usize) :
    endpointLimbCap inputLimbs expression ≤ intervalLimbCap inputLimbs expression := by
  induction expression <;> simp only [endpointLimbCap, intervalLimbCap] at * <;> omega

def ExpressionEnclosure (expression : amount.ScalarExpr Std.Usize) (hwf : ScalarExprWF expression)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (B : Nat)
    (result : opt.Opt policy_interval.ScalarInterval) : Prop :=
  EnclosureFits result B ∧ ∀ env : Std.Usize → ℚ, BoxContains bounds env →
    Encloses result ((absScalarExpr id expression hwf).eval env)

/-- Actual structural refinement. Every returned interval covers every valuation of the
original source inputs in the box. No sampled valuation or computed-output premise appears. -/
theorem expression_interval_storage_spec (expression : amount.ScalarExpr Std.Usize)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (B : Nat)
    (hwf : ScalarExprWF expression) (hbounds : BoundsRepresentation bounds B)
    (hcap : intervalLimbCap B expression < Usize.max) :
    policy_interval.expression_interval expression bounds ⦃ result =>
      ExpressionEnclosure expression hwf bounds (endpointLimbCap B expression) result ⦄ := by
  induction expression with
  | Const value =>
    rw [policy_interval.expression_interval]
    apply WP.spec_bind (interval_singleton_spec value hwf)
    intro interval hinterval
    rw [spec_ok]
    refine ⟨IntervalFits.enlarge hinterval.1 (by simp [endpointLimbCap]), ?_⟩
    intro env _
    exact hinterval.contains ⟨le_rfl, le_rfl⟩
  | Input coordinate =>
    rw [policy_interval.expression_interval]
    by_cases houtside : coordinate >= Slice.len bounds
    · simp [houtside, ExpressionEnclosure, EnclosureFits, Encloses]
    · rw [ite_eq_right houtside]
      have hi : coordinate.val < bounds.val.length := by
        have : ¬ coordinate.val ≥ bounds.val.length := by simpa [Slice.len] using houtside
        omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec bounds coordinate hi)]
      simp only [ok_bind]
      have hrepresentation := hbounds (bounds.val[coordinate.val]'hi) (List.getElem_mem hi)
      generalize hentry : bounds.val[coordinate.val]'hi = entry
      cases entry with
      | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
      | Some interval =>
        have hr : IntervalRepresentation interval B := by simpa only [hentry] using hrepresentation
        apply WP.spec_bind (interval_valid_spec interval B hr (by simp only [intervalLimbCap] at hcap; omega))
        intro valid hvalid
        by_cases hv : valid = true
        · rw [ite_eq_left hv, interval_clone_eq]
          simp only [ok_bind, spec_ok]
          refine ⟨IntervalFits.enlarge ⟨hr, hvalid.mp hv⟩ (by simp [endpointLimbCap]), ?_⟩
          intro env henv
          have hin := henv coordinate hi
          simpa only [hentry, absScalarExpr, SemArb.World.ScalarExpr.eval, Encloses, id_eq] using hin
        · simp [hv, ExpressionEnclosure, EnclosureFits, Encloses]
  | Add a b iha ihb =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (iha hwf.1 (by omega))
    intro left hleft
    apply WP.spec_bind (ihb hwf.2 (by omega))
    intro right hright
    cases left with
    | None => cases right <;> simp [ExpressionEnclosure, EnclosureFits, Encloses]
    | Some left =>
      cases right with
      | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
      | Some right =>
        apply WP.spec_bind (interval_add_spec left right (endpointLimbCap B a) (endpointLimbCap B b)
          hleft.1 hright.1 (by omega))
        intro interval hinterval
        rw [spec_ok]
        refine ⟨IntervalFits.enlarge hinterval.1 (by simp [endpointLimbCap]), ?_⟩
        intro env henv
        exact hinterval.contains (between_add (hleft.2 env henv) (hright.2 env henv))
  | Mul a b iha ihb =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (iha hwf.1 (by omega))
    intro left hleft
    apply WP.spec_bind (ihb hwf.2 (by omega))
    intro right hright
    refine spec_mono (multiply_enclosures_spec left right (endpointLimbCap B a) (endpointLimbCap B b)
      hleft.1 hright.1 (by omega)) ?_
    intro result hresult
    refine ⟨hresult.1.enlarge (by simp [endpointLimbCap]), ?_⟩
    intro env henv
    exact hresult.2 _ _ (hleft.2 env henv) (hright.2 env henv)
  | Neg a iha =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (iha hwf (by omega))
    intro enclosure henclosure
    cases enclosure with
    | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
    | Some interval =>
      apply WP.spec_bind (interval_neg_spec interval (endpointLimbCap B a) henclosure.1)
      intro negated hnegated
      rw [spec_ok]
      refine ⟨IntervalFits.enlarge hnegated.1 (by simp [endpointLimbCap]), ?_⟩
      intro env henv
      exact hnegated.contains (between_neg (henclosure.2 env henv))
  | DivOr a b otherwise iha ihb iho =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (ihb hwf.2.1 (by omega))
    intro denominator hdenominator
    cases denominator with
    | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
    | Some denominator =>
      apply WP.spec_bind (interval_zero_spec denominator (endpointLimbCap B b) hdenominator.1.toIntervalRepresentation)
      intro zero hzero
      by_cases hz : zero = true
      · rw [ite_eq_left hz]
        refine spec_mono (iho hwf.2.2 (by omega)) ?_
        intro result hresult
        refine ⟨hresult.1.enlarge (by simp [endpointLimbCap]), ?_⟩
        intro env henv
        have hdenzero := zero_enclosed_value denominator _ (hzero.mp hz) (hdenominator.2 env henv)
        simpa only [absScalarExpr, SemArb.World.ScalarExpr.eval, hdenzero, ↓reduceIte] using hresult.2 env henv
      · rw [ite_eq_right hz]
        apply WP.spec_bind (iha hwf.1 (by omega))
        intro numerator hnumerator
        cases numerator with
        | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
        | Some numerator =>
          refine spec_mono (interval_div_spec numerator denominator (endpointLimbCap B a) (endpointLimbCap B b)
            hnumerator.1 hdenominator.1 (by omega)) ?_
          intro result hresult
          cases result with
          | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
          | Some interval =>
            refine ⟨IntervalFits.enlarge hresult.1 (by simp [endpointLimbCap]), ?_⟩
            intro env henv
            have hdin := hdenominator.2 env henv
            have hdnz : (absScalarExpr id b hwf.2.1).eval env ≠ 0 := by
              rcases hresult.2.1 with hp | hn
              · exact ne_of_gt (lt_of_lt_of_le hp hdin.1)
              · exact ne_of_lt (lt_of_le_of_lt hdin.2 hn)
            simpa only [absScalarExpr, SemArb.World.ScalarExpr.eval, hdnz, ↓reduceIte, Encloses] using
              hresult.2.2 _ _ (hnumerator.2 env henv) hdin
  | Least a b iha ihb =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (iha hwf.1 (by omega))
    intro left hleft
    apply WP.spec_bind (ihb hwf.2 (by omega))
    intro right hright
    cases left with
    | None => cases right <;> simp [ExpressionEnclosure, EnclosureFits, Encloses]
    | Some left =>
      cases right with
      | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
      | Some right =>
        apply WP.spec_bind (interval_least_spec left right (endpointLimbCap B a) (endpointLimbCap B b)
          hleft.1 hright.1 (by omega))
        intro interval hinterval
        rw [spec_ok]
        refine ⟨IntervalFits.enlarge hinterval.1 (by simp [endpointLimbCap]), ?_⟩
        intro env henv
        exact hinterval.contains (between_least (hleft.2 env henv) (hright.2 env henv))
  | Greatest a b iha ihb =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (iha hwf.1 (by omega))
    intro left hleft
    apply WP.spec_bind (ihb hwf.2 (by omega))
    intro right hright
    cases left with
    | None => cases right <;> simp [ExpressionEnclosure, EnclosureFits, Encloses]
    | Some left =>
      cases right with
      | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
      | Some right =>
        apply WP.spec_bind (interval_greatest_spec left right (endpointLimbCap B a) (endpointLimbCap B b)
          hleft.1 hright.1 (by omega))
        intro interval hinterval
        rw [spec_ok]
        refine ⟨IntervalFits.enlarge hinterval.1 (by simp [endpointLimbCap]), ?_⟩
        intro env henv
        exact hinterval.contains (between_greatest (hleft.2 env henv) (hright.2 env henv))
  | IfLe a b whenLe otherwise iha ihb ihy iho =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (iha hwf.1 (by omega))
    intro left hleft
    apply WP.spec_bind (ihb hwf.2.1 (by omega))
    intro right hright
    apply WP.spec_bind (compare_enclosures_spec left right (endpointLimbCap B a) (endpointLimbCap B b)
      hleft.1 hright.1 (by omega))
    intro comparison hcomparison
    cases comparison with
    | None =>
      apply WP.spec_bind (ihy hwf.2.2.1 (by omega))
      intro yes hyes
      apply WP.spec_bind (iho hwf.2.2.2 (by omega))
      intro no hno
      refine spec_mono (hull_enclosures_spec yes no (endpointLimbCap B whenLe) (endpointLimbCap B otherwise)
        hyes.1 hno.1 (by omega)) ?_
      intro result hresult
      refine ⟨hresult.1.enlarge (by simp [endpointLimbCap]), ?_⟩
      intro env henv
      simp only [absScalarExpr, SemArb.World.ScalarExpr.eval]
      split_ifs
      · exact hresult.2 _ (Or.inl (hyes.2 env henv))
      · exact hresult.2 _ (Or.inr (hno.2 env henv))
    | Some decision =>
      cases decision with
      | true =>
        simp only [↓reduceIte]
        refine spec_mono (ihy hwf.2.2.1 (by omega)) ?_
        intro result hresult
        refine ⟨hresult.1.enlarge (by simp [endpointLimbCap]), ?_⟩
        intro env henv
        have hle := (hcomparison _ _ (hleft.2 env henv) (hright.2 env henv)).mp rfl
        simpa only [absScalarExpr, SemArb.World.ScalarExpr.eval, hle, ↓reduceIte] using hresult.2 env henv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spec_mono (iho hwf.2.2.2 (by omega)) ?_
        intro result hresult
        refine ⟨hresult.1.enlarge (by simp [endpointLimbCap]), ?_⟩
        intro env henv
        have hnle : ¬ (absScalarExpr id a hwf.1).eval env ≤ (absScalarExpr id b hwf.2.1).eval env := by
          intro hle
          exact Bool.false_ne_true ((hcomparison _ _ (hleft.2 env henv) (hright.2 env henv)).mpr hle)
        simpa only [absScalarExpr, SemArb.World.ScalarExpr.eval, hnle, ↓reduceIte] using hresult.2 env henv
  | Round mode quantum a iha =>
    rw [policy_interval.expression_interval]
    have hcap' := hcap
    simp only [intervalLimbCap] at hcap'
    apply WP.spec_bind (iha hwf.2 (by omega))
    intro enclosure henclosure
    cases enclosure with
    | None => simp [ExpressionEnclosure, EnclosureFits, Encloses]
    | Some interval =>
      apply WP.spec_bind (interval_round_spec mode quantum interval (endpointLimbCap B a) hwf.1 henclosure.1 (by omega))
      intro rounded hrounded
      rw [spec_ok]
      refine ⟨IntervalFits.enlarge hrounded.1 (by simp [endpointLimbCap]), ?_⟩
      intro env henv
      exact hrounded.contains (between_round (absRounding mode) (absQuantum quantum hwf.1) (henclosure.2 env henv))

/-- The public enclosure theorem retains the peak-workspace bound for callers that use
one resource bound, while the recursion itself uses only returned endpoint storage. -/
theorem expression_interval_spec (expression : amount.ScalarExpr Std.Usize)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (B : Nat)
    (hwf : ScalarExprWF expression) (hbounds : BoundsRepresentation bounds B)
    (hcap : intervalLimbCap B expression < Usize.max) :
    policy_interval.expression_interval expression bounds ⦃ result =>
      ExpressionEnclosure expression hwf bounds (intervalLimbCap B expression) result ⦄ := by
  refine spec_mono (expression_interval_storage_spec expression bounds B hwf hbounds hcap) ?_
  intro result hresult
  exact ⟨hresult.1.enlarge (endpointLimbCap_le_intervalLimbCap B expression), hresult.2⟩

/-- A successful extracted result bounds the original expression for every source input
valuation in its proof domain, including coordinates left explicitly unbounded. -/
theorem expression_interval_sound (expression : amount.ScalarExpr Std.Usize)
    (bounds : Slice (opt.Opt policy_interval.ScalarInterval)) (B : Nat)
    (hwf : ScalarExprWF expression) (hbounds : BoundsRepresentation bounds B)
    (hcap : intervalLimbCap B expression < Usize.max) (interval : policy_interval.ScalarInterval)
    (hresult : policy_interval.expression_interval expression bounds = ok (.Some interval)) :
    IntervalFits interval (intervalLimbCap B expression) ∧ ∀ env : Std.Usize → ℚ, BoxContains bounds env →
      Between (absQ interval.lower) (absQ interval.upper) ((absScalarExpr id expression hwf).eval env) := by
  have h := expression_interval_spec expression bounds B hwf hbounds hcap
  rw [hresult, spec_ok] at h
  exact h

end SemArb.Realization.PolicyInterval
