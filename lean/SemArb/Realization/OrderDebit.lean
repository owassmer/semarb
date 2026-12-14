import SemArb.Realization.FundingSpec

/-!
# Realization.OrderDebit: Aeneas WP refinement for `exact::funding::binary_order_debit`

Proves `binary_order_debit_sound` (all 11 `FeeSchedule` variants, zero narrowing hypotheses,
reusing `SemArb.World.{BinaryFeeBounds, FeeAccumulator}`), `binary_order_debit_admits_supported`
(positive non-vacuity admission), `binary_order_debit_mixed_per_fill_sound` (mixed per-fill
composition across the 8 per-fill constructors), and `binary_order_debit_mixed_ticket_sound`
(a once-per-order ticket interleaved with per-fill charges).
-/

set_option autoImplicit false

namespace SemArb
namespace Realization
namespace Funding

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers
open SemArb.World

/-! ## 3. Aeneas WP refinement specs for `exact::funding` and `exact::fees` helpers -/

private theorem foldl_max_le {α : Type} (f : α → Nat) (xs : List α) (init B : Nat)
    (hinit : init ≤ B) (hxs : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun a x => max a (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f x)) (max_le hinit (hxs x (List.mem_cons_self ..)))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))

theorem le_foldl_max {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun a x => max a (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun a x => max a (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f x))
    refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | htail
    · exact le_trans (le_max_right _ _) h1
    · exact h2 y htail

theorem funding_both_spec (a b : Bool) :
    funding.both a b ⦃ r => r = (a && b) ⦄ := by
  cases a <;> cases b <;> simp [funding.both]

theorem funding_on_whole_spec (part : num.Part) :
    funding.on_whole part ⦃ r => r = true ↔ part = .Whole ⦄ := by
  cases part <;> simp [funding.on_whole]

theorem funding_is_round_up_spec (m : amount.Rounding) :
    funding.is_round_up m ⦃ r => r = true ↔ m = .Up ⦄ := by
  cases m <;> simp [funding.is_round_up]

theorem funding_le_q_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : 2 * (qLimbs a + qLimbs b) + 4 < Usize.max) :
    funding.le_q a b ⦃ r => r = true ↔ absQ a ≤ absQ b ⦄ := by
  unfold funding.le_q
  apply WP.spec_bind (q_compare_spec a b hwfa hwfb (by omega))
  intro c hc
  cases c with
  | Less => simp only [spec_ok, true_iff]; exact le_of_lt hc
  | Equal => simp only [spec_ok, true_iff]; exact le_of_eq hc
  | Greater => simp only [cmpRel] at hc; simp only [spec_ok, Bool.false_eq_true, false_iff]; linarith

theorem fees_le_q_spec (a b : num.Q) (hwfa : QWF a) (hwfb : QWF b)
    (hcap : 2 * (qLimbs a + qLimbs b) + 4 < Usize.max) :
    fees.le_q a b ⦃ r => r = true ↔ absQ a ≤ absQ b ⦄ := by
  unfold fees.le_q
  apply WP.spec_bind (q_compare_spec a b hwfa hwfb (by omega))
  intro c hc
  cases c with
  | Less => simp only [spec_ok, true_iff]; exact le_of_lt hc
  | Equal => simp only [spec_ok, true_iff]; exact le_of_eq hc
  | Greater => simp only [cmpRel] at hc; simp only [spec_ok, Bool.false_eq_true, false_iff]; linarith

theorem fees_positive_size_spec (q : num.Q) (hwf : QWF q) :
    fees.positive_size q ⦃ res =>
      match res with
      | .None => absQ q ≤ 0
      | .Some pq => PosQWF pq ∧ absPosQ pq = absQ q ∧ posQLimbs pq = qLimbs q ∧ 0 < absQ q ⦄ := by
  unfold fees.positive_size
  cases q with
  | Zero => simp [absQ]
  | Of sign size =>
    cases sign with
    | Pos =>
      simp only [posQ_clone_eq, ok_bind, spec_ok, absQ, absSignQ, one_mul, qLimbs, true_and]
      exact ⟨hwf, absPosQ_pos size hwf⟩
    | Neg =>
      simp only [spec_ok, absQ, absSignQ, neg_mul, one_mul]
      have hpos := absPosQ_pos size hwf
      linarith

private theorem spec_bind_on_whole_div {α : Type} (x : num.Q) (d : num.PosQ)
    (hwfx : QWF x) (hwfd : PosQWF d)
    (hcap : 2 * (qLimbs x + posQLimbs d) + 4 < Usize.max)
    (k : Bool → Result α) (P : α → Prop)
    (hk : ∀ b : Bool, (b = true ↔ ∃ m : ℤ, absQ x = (m : ℚ) * absPosQ d) → k b ⦃ r => P r ⦄) :
    (do
      let ratio ← num.Q.over x num.Sign.Pos d
      let fl ← num.Q.floored ratio
      let b ← funding.on_whole fl.part
      k b) ⦃ r => P r ⦄ := by
  apply WP.spec_bind (q_over_spec x .Pos d hwfx hwfd (by omega))
  intro ratio ⟨hrv, hrwf, hrlc⟩
  have hrv' : absQ ratio = absQ x / absPosQ d := by simpa [absSignQ] using hrv
  apply WP.spec_bind (q_floored_spec ratio hrwf (by omega))
  intro fl ⟨_, _, hpart, _⟩
  apply WP.spec_bind (funding_on_whole_spec fl.part)
  intro b hb
  apply hk b
  rw [hb]
  have hd_ne : absPosQ d ≠ 0 := absPosQ_ne_zero d hwfd
  constructor
  · intro hw
    rw [hw] at hpart
    simp only [PartSpec] at hpart
    refine ⟨⌊absQ ratio⌋, ?_⟩
    have h1 : absQ x / absPosQ d = ((⌊absQ ratio⌋ : ℤ) : ℚ) := by linarith
    exact (div_eq_iff hd_ne).mp h1
  · rintro ⟨m, hm⟩
    have h1 : absQ ratio = (m : ℚ) := by rw [hrv', hm, mul_div_cancel_right₀ _ hd_ne]
    have h2 : absQ ratio - ((⌊absQ ratio⌋ : ℤ) : ℚ) = 0 := by rw [h1, Int.floor_intCast]; ring
    cases hfp : fl.part <;> rw [hfp] at hpart <;> simp only [PartSpec] at hpart <;> first | rfl | linarith

theorem funding_least_fills_spec (qty : num.Q) (least_fill : num.PosQ)
    (hwfq : QWF qty) (hwfl : PosQWF least_fill)
    (hcap : 2 * (qLimbs qty + posQLimbs least_fill) + 4 < Usize.max) :
    funding.least_fills qty least_fill ⦃ res =>
      match res with
      | .None => ¬ (∃ N : ℕ, absQ qty = (N : ℚ) * absPosQ least_fill)
      | .Some count =>
          QWF count ∧ qLimbs count ≤ qLimbs qty + posQLimbs least_fill ∧
          ∃ N : ℕ, absQ count = (N : ℚ) ∧ absQ qty = (N : ℚ) * absPosQ least_fill ⦄ := by
  unfold funding.least_fills funding.whole_count
  apply WP.spec_bind (q_over_spec qty .Pos least_fill hwfq hwfl (by omega))
  intro count ⟨hcv, hcwf, hclc⟩
  have hcv' : absQ count = absQ qty / absPosQ least_fill := by simpa [absSignQ] using hcv
  apply WP.spec_bind (q_floored_spec count hcwf (by omega))
  intro fl ⟨_, _, hpart, _⟩
  apply WP.spec_bind (funding_on_whole_spec fl.part)
  intro whole hwhole
  apply WP.spec_bind (q_is_negative_spec count hcwf)
  intro neg hneg
  apply WP.spec_bind (funding_both_spec whole (!neg))
  intro b hb
  have hl_pos : 0 < absPosQ least_fill := absPosQ_pos least_fill hwfl
  have hl_ne : absPosQ least_fill ≠ 0 := ne_of_gt hl_pos
  by_cases hbt : b = true
  · rw [if_pos hbt, spec_ok]
    have hparts : whole = true ∧ (!neg) = true := by
      rw [hb] at hbt; exact Bool.and_eq_true_iff.mp hbt
    have hw : fl.part = .Whole := hwhole.mp hparts.1
    rw [hw] at hpart; simp only [PartSpec] at hpart
    have hnn : 0 ≤ absQ count := by
      by_contra hlt; push_neg at hlt
      have hnt : neg = true := hneg.mpr hlt
      rw [hnt] at hparts; simp at hparts
    have hfl_nn : 0 ≤ ⌊absQ count⌋ := Int.floor_nonneg.mpr hnn
    refine ⟨hcwf, hclc, ⌊absQ count⌋.toNat, ?_, ?_⟩
    · have hcast : ((⌊absQ count⌋.toNat : ℕ) : ℤ) = ⌊absQ count⌋ := Int.toNat_of_nonneg hfl_nn
      have hcast_q : (⌊absQ count⌋.toNat : ℚ) = ((⌊absQ count⌋ : ℤ) : ℚ) := by exact_mod_cast hcast
      linarith
    · have hcast : ((⌊absQ count⌋.toNat : ℕ) : ℤ) = ⌊absQ count⌋ := Int.toNat_of_nonneg hfl_nn
      have hcast_q : (⌊absQ count⌋.toNat : ℚ) = ((⌊absQ count⌋ : ℤ) : ℚ) := by exact_mod_cast hcast
      have h1 : absQ qty / absPosQ least_fill = (⌊absQ count⌋.toNat : ℚ) := by linarith
      exact (div_eq_iff hl_ne).mp h1
  · rw [if_neg hbt, spec_ok]
    rintro ⟨N, hN⟩
    have hceq : absQ count = (N : ℚ) := by rw [hcv', hN, mul_div_cancel_right₀ _ hl_ne]
    have hfrac : absQ count - ((⌊absQ count⌋ : ℤ) : ℚ) = 0 := by
      rw [hceq, Int.floor_natCast]; push_cast; ring
    have hpw : fl.part = .Whole := by
      cases hfp : fl.part <;> rw [hfp] at hpart <;> simp only [PartSpec] at hpart <;> first | rfl | linarith
    have hwt : whole = true := hwhole.mpr hpw
    have hnf : neg = false := by
      cases hng : neg
      · rfl
      · have hlt := hneg.mp hng
        have : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
        linarith
    rw [hwt, hnf] at hb
    exact hbt hb

theorem funding_binary_unit_outlay_spec (side : schema.Side) (limit full_payout : num.Q)
    (hwfl : QWF limit) (hwff : QWF full_payout)
    (hcap : 2 * (qLimbs limit + qLimbs full_payout) + 4 < Usize.max) :
    funding.binary_unit_outlay side limit full_payout ⦃ res =>
      match res with
      | .None => ¬ (0 < absQ full_payout ∧ 0 ≤ absQ limit ∧ absQ limit ≤ absQ full_payout)
      | .Some u =>
          0 < absQ full_payout ∧ 0 ≤ absQ limit ∧ absQ limit ≤ absQ full_payout ∧
          QWF u ∧ qLimbs u ≤ qLimbs limit + qLimbs full_payout + 1 ∧
          absQ u = binaryUnitOutlay side (absQ full_payout) (absQ limit) ⦄ := by
  unfold funding.binary_unit_outlay
  apply WP.spec_bind (q_is_positive_spec full_payout hwff)
  intro bp hbp
  by_cases hbpt : bp = true
  · rw [if_pos hbpt]
    have hFpos : 0 < absQ full_payout := hbp.mp hbpt
    apply WP.spec_bind (q_is_negative_spec limit hwfl)
    intro bn hbn
    by_cases hbnt : bn = true
    · rw [if_pos hbnt, spec_ok]
      have hneg := hbn.mp hbnt
      intro h; linarith
    · rw [if_neg hbnt]
      have hLnn : 0 ≤ absQ limit := by
        by_contra hlt; push_neg at hlt; exact hbnt (hbn.mpr hlt)
      apply WP.spec_bind (funding_le_q_spec limit full_payout hwfl hwff hcap)
      intro ble hble
      by_cases hblet : ble = true
      · rw [if_pos hblet]
        have hLF : absQ limit ≤ absQ full_payout := hble.mp hblet
        cases side with
        | Buy =>
          simp only [q_clone_eq, ok_bind, spec_ok, binaryUnitOutlay, and_true]
          exact ⟨hFpos, hLnn, hLF, hwfl, by omega⟩
        | Sell =>
          dsimp only
          apply WP.spec_bind (q_sub_spec full_payout limit hwff hwfl (by omega))
          intro u ⟨huv, huwf, hulc⟩
          rw [spec_ok]
          exact ⟨hFpos, hLnn, hLF, huwf, by omega, by simpa [binaryUnitOutlay] using huv⟩
      · rw [if_neg hblet, spec_ok]
        intro h; exact hblet (hble.mpr h.2.2)
  · rw [if_neg hbpt, spec_ok]
    intro h; exact hbpt (hbp.mpr h.1)

theorem fees_raw_quadratic_fee_spec (rate qty price full_payout : num.Q)
    (hwfr : QWF rate) (hwfq : QWF qty) (hwfp : QWF price) (hwff : QWF full_payout)
    (hcap : 2 * (qLimbs rate + qLimbs qty + 2 * qLimbs price + 2 * qLimbs full_payout + 2) + 4 < Usize.max) :
    fees.raw_quadratic_fee rate qty price full_payout ⦃ res =>
      match res with
      | .None =>
          ¬ (0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧ 0 ≤ absQ qty ∧
             0 ≤ absQ price ∧ absQ price ≤ absQ full_payout ∧ 0 < absQ full_payout)
      | .Some raw =>
          0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧ 0 ≤ absQ qty ∧
          0 ≤ absQ price ∧ absQ price ≤ absQ full_payout ∧ 0 < absQ full_payout ∧
          QWF raw ∧
          qLimbs raw ≤ qLimbs rate + qLimbs qty + 2 * qLimbs price + 2 * qLimbs full_payout + 1 ∧
          absQ raw = quadRaw (absQ rate) (absQ qty) (absQ price) (absQ full_payout) ⦄ := by
  unfold fees.raw_quadratic_fee
  apply WP.spec_bind (q_is_negative_spec rate hwfr)
  intro b hb
  by_cases hbt : b = true
  · rw [if_pos hbt, spec_ok]; have := hb.mp hbt; intro h; linarith
  · rw [if_neg hbt]
    have hr0 : 0 ≤ absQ rate := by by_contra h; push_neg at h; exact hbt (hb.mpr h)
    apply WP.spec_bind q_one_spec
    intro q1 ⟨hq1v, hq1wf, hq1lc⟩
    apply WP.spec_bind (fees_le_q_spec rate q1 hwfr hq1wf (by omega))
    intro b1 hb1
    by_cases hb1t : b1 = true
    · rw [if_pos hb1t]
      have hr1 : absQ rate ≤ 1 := by rw [← hq1v]; exact hb1.mp hb1t
      apply WP.spec_bind (q_is_negative_spec qty hwfq)
      intro b2 hb2
      by_cases hb2t : b2 = true
      · rw [if_pos hb2t, spec_ok]; have := hb2.mp hb2t; intro h; linarith
      · rw [if_neg hb2t]
        have hq0 : 0 ≤ absQ qty := by by_contra h; push_neg at h; exact hb2t (hb2.mpr h)
        apply WP.spec_bind (q_is_negative_spec price hwfp)
        intro b3 hb3
        by_cases hb3t : b3 = true
        · rw [if_pos hb3t, spec_ok]; have := hb3.mp hb3t; intro h; linarith
        · rw [if_neg hb3t]
          have hp0 : 0 ≤ absQ price := by by_contra h; push_neg at h; exact hb3t (hb3.mpr h)
          apply WP.spec_bind (fees_le_q_spec price full_payout hwfp hwff (by omega))
          intro b4 hb4
          by_cases hb4t : b4 = true
          · rw [if_pos hb4t]
            have hpF : absQ price ≤ absQ full_payout := hb4.mp hb4t
            apply WP.spec_bind (fees_positive_size_spec full_payout hwff)
            intro ofp hofp
            cases ofp with
            | None =>
              rw [spec_ok]; intro h; linarith
            | Some fp =>
              obtain ⟨hfpwf, hfpv, hfplc, hFpos⟩ := hofp
              apply WP.spec_bind (q_sub_spec full_payout price hwff hwfp (by omega))
              intro comp ⟨hcv, hcwf, hclc⟩
              apply WP.spec_bind (q_mul_spec rate qty hwfr hwfq (by omega))
              intro m1 ⟨hm1v, hm1wf, hm1lc⟩
              apply WP.spec_bind (q_mul_spec m1 price hm1wf hwfp (by omega))
              intro m2 ⟨hm2v, hm2wf, hm2lc⟩
              apply WP.spec_bind (q_mul_spec m2 comp hm2wf hcwf (by omega))
              intro numer ⟨hnv, hnwf, hnlc⟩
              apply WP.spec_bind (q_over_spec numer .Pos fp hnwf hfpwf (by omega))
              intro raw ⟨hrwv, hrwwf, hrwlc⟩
              rw [spec_ok]
              refine ⟨hr0, hr1, hq0, hp0, hpF, hFpos, hrwwf, by omega, ?_⟩
              rw [hrwv, hnv, hm2v, hm1v, hcv, hfpv, absSignQ, one_mul]
              rfl
          · rw [if_neg hb4t, spec_ok]; intro h; exact hb4t (hb4.mpr h.2.2.2.2.1)
    · rw [if_neg hb1t, spec_ok]; intro h; exact hb1t (hb1.mpr (by rw [hq1v]; exact h.2.1))

theorem fees_next_upper_spec (prev : num.Q) (upper : opt.Opt num.Q) :
    fees.next_upper prev upper ⦃ r =>
      r = match upper with | .None => prev | .Some v => v ⦄ := by
  unfold fees.next_upper
  cases upper with
  | None => simp
  | Some v => simp [q_clone_eq]

private theorem validTiersFrom_append {prev : ℚ} {xs : List fees.FeeTier} {t : fees.FeeTier}
    (ht : 0 ≤ absQ t.rate) (hl : match t.upper_notional with | .None => True | .Some up => prev ≤ absQ up ∧ 0 < absQ up) :
    ValidTiersFrom prev [t] := by
  unfold ValidTiersFrom
  refine ⟨ht, ?_⟩
  cases hu : t.upper_notional with
  | None => rfl
  | Some up => rw [hu] at hl; exact ⟨hl.1, hl.2, trivial⟩

private theorem validTiersFrom_snoc_iff (p0 : ℚ) (xs : List fees.FeeTier) (t : fees.FeeTier)
    (prev : ℚ)
    (hlast : ∀ (p : ℚ), ValidTiersFrom p xs →
      (xs = [] ∧ p = prev) ∨
      (∃ u, (xs.getLast?.bind (fun x => match x.upper_notional with | .None => none | .Some v => some (absQ v))) = some u ∧ u = prev)) :
    True := trivial

/-- Exact loop specification for `fees.max_tiered_rate`: returns `Some best` if and only if
`ValidTiers tiers.val`, with `best = max_{t ∈ tiers} t.rate` and `qLimbs best ≤ B`. -/
theorem fees_max_tiered_rate_spec (tiers : Slice fees.FeeTier) (B : Nat)
    (hwf : ∀ t ∈ tiers.val, FeeTierWF t ∧ feeTierLimbs t ≤ B)
    (hlen : tiers.val.length < Usize.max)
    (hcap : 4 * B + 8 < Usize.max) :
    fees.max_tiered_rate tiers ⦃ res =>
      match res with
      | .None => ¬ ValidTiers tiers.val
      | .Some best =>
          ValidTiers tiers.val ∧ QWF best ∧ qLimbs best ≤ B ∧ 0 ≤ absQ best ∧
          (absQ best = 0 ∨ ∃ t ∈ tiers.val, absQ best = absQ t.rate) ∧
          (∀ t ∈ tiers.val, 0 ≤ absQ t.rate ∧ absQ t.rate ≤ absQ best) ⦄ := by
  unfold fees.max_tiered_rate
  cases hlist : tiers.val with
  | nil =>
    have hemp : core.slice.Slice.is_empty tiers = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hlist]
    rw [hemp]
    simp only [ok_bind, ↓reduceIte, spec_ok, ValidTiers, ne_eq, not_true_eq_false, false_and,
      not_false_eq_true]
  | cons t0 ts =>
    have hne : core.slice.Slice.is_empty tiers = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, hlist]
    rw [hne]
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind q_zero_spec
    intro q0 ⟨hq0v, hq0wf, hq0lc⟩
    unfold fees.max_tiered_rate_loop
    have hloop :
        loop (fun (p, b, i) => fees.max_tiered_rate_loop.body tiers p b i) (q0, q0, 0#usize) ⦃ res =>
          match res with
          | .None => ¬ ValidTiersFrom 0 tiers.val
          | .Some best =>
              ValidTiersFrom 0 tiers.val ∧ QWF best ∧ qLimbs best ≤ B ∧ 0 ≤ absQ best ∧
              (absQ best = 0 ∨ ∃ t ∈ tiers.val, absQ best = absQ t.rate) ∧
              (∀ t ∈ tiers.val, 0 ≤ absQ t.rate ∧ absQ t.rate ≤ absQ best) ⦄ := by
      apply loop.spec_decr_nat
        (measure := fun st : num.Q × num.Q × Std.Usize => tiers.val.length - st.2.2.val)
        (inv := fun st : num.Q × num.Q × Std.Usize =>
          let prev := st.1; let best := st.2.1; let i := st.2.2
          i.val ≤ tiers.val.length ∧
          QWF prev ∧ qLimbs prev ≤ B ∧
          QWF best ∧ qLimbs best ≤ B ∧ 0 ≤ absQ best ∧
          (absQ best = 0 ∨ ∃ t ∈ tiers.val.take i.val, absQ best = absQ t.rate) ∧
          (∀ t ∈ tiers.val.take i.val, 0 ≤ absQ t.rate ∧ absQ t.rate ≤ absQ best) ∧
          (ValidTiersFrom 0 tiers.val ↔ ValidTiersFrom (absQ prev) (tiers.val.drop i.val)))
      · rintro ⟨prev, best, i⟩ ⟨hile, hpwf, hplc, hbwf, hblc, hbnn, hbatt, hseen, hviff⟩
        dsimp only at *
        unfold fees.max_tiered_rate_loop.body
        by_cases hlt : i < Slice.len tiers
        · rw [if_pos hlt]
          have hilt : i.val < tiers.val.length := by simpa [Slice.len] using hlt
          have hidx : Slice.index_usize tiers i = ok (tiers.val[i.val]'hilt) :=
            eq_ok_of_spec_eq (Slice.index_usize_spec tiers i (by simpa [Slice.length] using hilt))
          rw [hidx]
          simp only [ok_bind]
          set t := tiers.val[i.val]'hilt
          have htwf : FeeTierWF t ∧ feeTierLimbs t ≤ B := hwf t (List.getElem_mem hilt)
          have htr_wf : QWF t.rate := htwf.1.1
          have htr_lc : qLimbs t.rate ≤ B := le_trans (le_max_left _ _) htwf.2
          have hdrop : tiers.val.drop i.val = t :: tiers.val.drop (i.val + 1) :=
            List.drop_eq_getElem_cons hilt
          apply WP.spec_bind (q_is_negative_spec t.rate htr_wf)
          intro bneg hbneg
          by_cases hnegt : bneg = true
          · rw [if_pos hnegt, spec_ok]
            have hlt0 := hbneg.mp hnegt
            intro hv0
            have hv := hviff.mp hv0
            rw [hdrop] at hv
            unfold ValidTiersFrom at hv
            linarith
          · rw [if_neg hnegt]
            have htr_nn : 0 ≤ absQ t.rate := by
              by_contra h; push_neg at h; exact hnegt (hbneg.mpr h)
            cases hu : t.upper_notional with
            | None =>
              apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
              intro i2 hi2
              have hi2v : i2.val = i.val + 1 := by simpa using hi2
              by_cases hneq : (i2 != Slice.len tiers) = true
              · rw [if_pos hneq, spec_ok]
                have hne_val : i.val + 1 ≠ tiers.val.length := by
                  intro h
                  have hbv : i2.bv = (Slice.len tiers).bv := by
                    apply BitVec.eq_of_toNat_eq
                    change i2.val = (Slice.len tiers).val
                    simpa [Slice.len, hi2v] using h
                  have heq : i2 = Slice.len tiers := by
                    cases i2; cases hs : Slice.len tiers
                    rw [hs] at hbv
                    exact congrArg UScalar.mk hbv
                  rw [heq] at hneq; simp at hneq
                intro hv0
                have hv := hviff.mp hv0
                rw [hdrop] at hv
                unfold ValidTiersFrom at hv
                rw [hu] at hv
                have hlen_drop : (tiers.val.drop (i.val + 1)).length = 0 := by rw [hv.2]; rfl
                rw [List.length_drop] at hlen_drop
                omega
              · rw [if_neg hneq]
                have heq_val : i.val + 1 = tiers.val.length := by
                  have hbe : (i2 == Slice.len tiers) = true := by
                    cases hb : (i2 == Slice.len tiers)
                    · simp [bne, hb] at hneq
                    · rfl
                  have heq : i2 = Slice.len tiers := beq_iff_eq.mp hbe
                  have := congrArg (fun x : Std.Usize => x.val) heq
                  simpa [Slice.len, hi2v] using this
                apply WP.spec_bind (fees_next_upper_spec prev .None)
                intro prev1 hprev1; subst hprev1
                apply WP.spec_bind (q_max_spec best t.rate hbwf htr_wf (by omega))
                intro best1 ⟨hb1v, hb1wf, hb1lc⟩
                rw [spec_ok]
                have hb1att : absQ best1 = 0 ∨ ∃ u ∈ tiers.val.take i2.val, absQ best1 = absQ u.rate := by
                  rw [hb1v, hi2v, List.take_succ_eq_append_getElem hilt]
                  rcases max_choice (absQ best) (absQ t.rate) with hm | hm
                  · rw [hm]
                    rcases hbatt with h0 | ⟨u, hu, hequ⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨u, List.mem_append_left _ hu, hequ⟩
                  · rw [hm]
                    exact Or.inr ⟨t, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
                refine ⟨⟨by rw [hi2v]; omega, hpwf, hplc, hb1wf, le_trans hb1lc (max_le hblc htr_lc), by rw [hb1v]; exact le_max_of_le_left hbnn, hb1att, ?_, ?_⟩, by rw [hi2v]; omega⟩
                · intro u hu'
                  rw [hi2v, List.take_succ_eq_append_getElem hilt] at hu'
                  rcases List.mem_append.mp hu' with h1 | h2
                  · obtain ⟨a, b⟩ := hseen u h1
                    exact ⟨a, by rw [hb1v]; exact le_max_of_le_left b⟩
                  · simp only [List.mem_singleton] at h2; subst h2
                    exact ⟨htr_nn, by rw [hb1v]; exact le_max_right _ _⟩
                · rw [hviff, hdrop, hi2v]
                  have htail : tiers.val.drop (i.val + 1) = [] := by
                    rw [List.drop_eq_nil_iff]; omega
                  rw [htail]
                  simp [ValidTiersFrom, hu, htr_nn]
            | Some up =>
              have hup_wf : QWF up := by simpa [FeeTierWF, hu] using htwf.1.2
              have hup_lc : qLimbs up ≤ B := by
                have h1 := le_trans (le_max_right _ _) htwf.2
                simpa [feeTierLimbs, hu] using h1
              apply WP.spec_bind (fees_le_q_spec prev up hpwf hup_wf (by omega))
              intro b1 hb1
              by_cases hb1t : b1 = true
              · rw [if_pos hb1t]
                have hple : absQ prev ≤ absQ up := hb1.mp hb1t
                apply WP.spec_bind (q_is_positive_spec up hup_wf)
                intro b2 hb2
                by_cases hb2t : b2 = true
                · rw [if_pos hb2t]
                  have hup_pos : 0 < absQ up := hb2.mp hb2t
                  apply WP.spec_bind (fees_next_upper_spec prev (.Some up))
                  intro prev1 hprev1
                  dsimp only at hprev1; subst hprev1
                  apply WP.spec_bind (q_max_spec best t.rate hbwf htr_wf (by omega))
                  intro best1 ⟨hb1v, hb1wf, hb1lc⟩
                  apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                  intro i2 hi2
                  have hi2v : i2.val = i.val + 1 := by simpa using hi2
                  rw [spec_ok]
                  have hb1att : absQ best1 = 0 ∨ ∃ u ∈ tiers.val.take i2.val, absQ best1 = absQ u.rate := by
                    rw [hb1v, hi2v, List.take_succ_eq_append_getElem hilt]
                    rcases max_choice (absQ best) (absQ t.rate) with hm | hm
                    · rw [hm]
                      rcases hbatt with h0 | ⟨u, hu, hequ⟩
                      · exact Or.inl h0
                      · exact Or.inr ⟨u, List.mem_append_left _ hu, hequ⟩
                    · rw [hm]
                      exact Or.inr ⟨t, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
                  refine ⟨⟨by rw [hi2v]; omega, hup_wf, hup_lc, hb1wf, le_trans hb1lc (max_le hblc htr_lc), by rw [hb1v]; exact le_max_of_le_left hbnn, hb1att, ?_, ?_⟩, by rw [hi2v]; omega⟩
                  · intro u hu'
                    rw [hi2v, List.take_succ_eq_append_getElem hilt] at hu'
                    rcases List.mem_append.mp hu' with h1 | h2
                    · obtain ⟨a, b⟩ := hseen u h1
                      exact ⟨a, by rw [hb1v]; exact le_max_of_le_left b⟩
                    · simp only [List.mem_singleton] at h2; subst h2
                      exact ⟨htr_nn, by rw [hb1v]; exact le_max_right _ _⟩
                  · rw [hviff, hdrop, hi2v]
                    simp [ValidTiersFrom, hu, htr_nn, hple, hup_pos]
                · rw [if_neg hb2t, spec_ok]
                  intro hv0
                  have hv := hviff.mp hv0
                  rw [hdrop] at hv; simp only [ValidTiersFrom, hu] at hv
                  exact hb2t (hb2.mpr hv.2.2.1)
              · rw [if_neg hb1t, spec_ok]
                intro hv0
                have hv := hviff.mp hv0
                rw [hdrop] at hv; simp only [ValidTiersFrom, hu] at hv
                exact hb1t (hb1.mpr hv.2.1)
        · rw [if_neg hlt, spec_ok]
          have heq : i.val = tiers.val.length := by
            have hge : ¬ (i.val < tiers.val.length) := by simpa [Slice.len] using hlt
            omega
          have hv0 : ValidTiersFrom 0 tiers.val := by
            rw [hviff, heq, List.drop_length]; trivial
          refine ⟨hv0, hbwf, hblc, hbnn, ?_, ?_⟩
          · simpa [heq, List.take_length] using hbatt
          · simpa [heq, List.take_length] using hseen
      · refine ⟨by simp, hq0wf, by rw [hq0lc]; exact Nat.zero_le B, hq0wf, by rw [hq0lc]; exact Nat.zero_le B, by rw [hq0v], Or.inl hq0v, ?_, ?_⟩
        · simp
        · simp [hq0v]
    refine spec_mono hloop ?_
    intro res hres
    cases res with
    | None => intro hv; exact hres (by simpa [hlist] using hv.2)
    | Some best =>
      obtain ⟨hv, hbwf, hblc, hbnn, hbatt, hall⟩ := hres
      exact ⟨⟨by simp, by simpa [hlist] using hv⟩, hbwf, hblc, hbnn, by simpa [hlist] using hbatt, by simpa [hlist] using hall⟩

theorem funding_on_fee_grid_spec (limit : num.Q) (least_fill price_tick fee_quantum : num.PosQ)
    (hwfl : QWF limit) (hwf_lf : PosQWF least_fill) (hwf_pt : PosQWF price_tick)
    (hwf_fq : PosQWF fee_quantum)
    (hcap : 2 * (qLimbs limit + posQLimbs least_fill + posQLimbs price_tick + posQLimbs fee_quantum) + 4 < Usize.max) :
    funding.on_fee_grid limit least_fill price_tick fee_quantum ⦃ b =>
      b = true ↔
        (∃ kL : ℤ, absQ limit = (kL : ℚ) * absPosQ price_tick) ∧
        (∃ ks : ℤ, absPosQ least_fill * absPosQ price_tick = (ks : ℚ) * absPosQ fee_quantum) ⦄ := by
  unfold funding.on_fee_grid
  apply WP.spec_bind (q_over_spec limit .Pos price_tick hwfl hwf_pt (by omega))
  intro q ⟨hqv, hqwf, hqlc⟩
  have hqv' : absQ q = absQ limit / absPosQ price_tick := by simpa [absSignQ] using hqv
  apply WP.spec_bind (q_floored_spec q hqwf (by omega))
  intro f ⟨_, _, hfp, _⟩
  apply WP.spec_bind (funding_on_whole_spec f.part)
  intro lot hlot
  apply WP.spec_bind (posQ_to_q_spec least_fill hwf_lf)
  intro q1 ⟨hq1v, hq1wf, hq1lc⟩
  apply WP.spec_bind (posQ_to_q_spec price_tick hwf_pt)
  intro q2 ⟨hq2v, hq2wf, hq2lc⟩
  apply WP.spec_bind (q_mul_spec q1 q2 hq1wf hq2wf (by omega))
  intro step ⟨hsv, hswf, hslc⟩
  apply WP.spec_bind (q_over_spec step .Pos fee_quantum hswf hwf_fq (by omega))
  intro ratio ⟨hrv, hrwf, hrlc⟩
  have hrv' : absQ ratio = (absPosQ least_fill * absPosQ price_tick) / absPosQ fee_quantum := by
    simpa [absSignQ, hsv, hq1v, hq2v] using hrv
  apply WP.spec_bind (q_floored_spec ratio hrwf (by omega))
  intro f1 ⟨_, _, hf1p, _⟩
  apply WP.spec_bind (funding_on_whole_spec f1.part)
  intro b1 hb1
  refine spec_mono (funding_both_spec lot b1) ?_
  intro res hres
  have hlot_iff : lot = true ↔ ∃ kL : ℤ, absQ limit = (kL : ℚ) * absPosQ price_tick := by
    rw [hlot]
    have hpt_ne := absPosQ_ne_zero price_tick hwf_pt
    constructor
    · intro hw; rw [hw] at hfp; simp only [PartSpec] at hfp
      refine ⟨⌊absQ q⌋, (div_eq_iff hpt_ne).mp (by linarith)⟩
    · rintro ⟨k, hk⟩
      have h1 : absQ q = (k : ℚ) := by rw [hqv', hk, mul_div_cancel_right₀ _ hpt_ne]
      have h2 : absQ q - ((⌊absQ q⌋ : ℤ) : ℚ) = 0 := by rw [h1, Int.floor_intCast]; ring
      cases h : f.part <;> rw [h] at hfp <;> simp only [PartSpec] at hfp <;> first | rfl | linarith
  have hb1_iff : b1 = true ↔ ∃ ks : ℤ, absPosQ least_fill * absPosQ price_tick = (ks : ℚ) * absPosQ fee_quantum := by
    rw [hb1]
    have hfq_ne := absPosQ_ne_zero fee_quantum hwf_fq
    constructor
    · intro hw; rw [hw] at hf1p; simp only [PartSpec] at hf1p
      refine ⟨⌊absQ ratio⌋, (div_eq_iff hfq_ne).mp (by linarith)⟩
    · rintro ⟨k, hk⟩
      have h1 : absQ ratio = (k : ℚ) := by rw [hrv', hk, mul_div_cancel_right₀ _ hfq_ne]
      have h2 : absQ ratio - ((⌊absQ ratio⌋ : ℤ) : ℚ) = 0 := by rw [h1, Int.floor_intCast]; ring
      cases h : f1.part <;> rw [h] at hf1p <;> simp only [PartSpec] at hf1p <;> first | rfl | linarith
  rw [hres, Bool.and_eq_true_iff, hlot_iff, hb1_iff]

theorem funding_lipschitz_charge_spec (limit raw : num.Q) (least_fill price_tick quantum : num.PosQ)
    (hwfl : QWF limit) (hwfr : QWF raw) (hwf_lf : PosQWF least_fill) (hwf_pt : PosQWF price_tick)
    (hwf_qm : PosQWF quantum)
    (hcap : 2 * (qLimbs limit + qLimbs raw + posQLimbs least_fill + posQLimbs price_tick + 2 * posQLimbs quantum) + 12 < Usize.max) :
    funding.lipschitz_charge limit raw least_fill price_tick quantum ⦃ ch =>
      QWF ch ∧
      qLimbs ch ≤ qLimbs raw + 2 * posQLimbs quantum + 2 ∧
      (let onGrid :=
        (∃ kL : ℤ, absQ limit = (kL : ℚ) * absPosQ price_tick) ∧
        (∃ ks : ℤ, absPosQ least_fill * absPosQ price_tick = (ks : ℚ) * absPosQ quantum)
       (onGrid → absQ ch = SemArb.World.Rounding.up.apply (absQuantum quantum hwf_qm) (absQ raw)) ∧
       (¬ onGrid → absQ ch = absQ raw + absPosQ quantum)) ∧
      (0 ≤ absQ raw → 0 ≤ absQ ch) ⦄ := by
  unfold funding.lipschitz_charge
  apply WP.spec_bind (funding_on_fee_grid_spec limit least_fill price_tick quantum hwfl hwf_lf hwf_pt hwf_qm (by omega))
  intro b hb
  by_cases hbt : b = true
  · rw [if_pos hbt]
    have hog := hb.mp hbt
    refine spec_mono (rounding_apply_spec .Up quantum raw hwf_qm hwfr (by omega)) ?_
    rintro ch ⟨hcv, hcwf, hclc⟩
    refine ⟨hcwf, hclc, ⟨fun _ => by simpa [absRounding] using hcv, fun h => absurd hog h⟩, fun hr0 => ?_⟩
    rw [hcv]; exact rounding_apply_nonneg .up (absQuantum quantum hwf_qm) hr0
  · rw [if_neg hbt]
    have hnog : ¬ ((∃ kL : ℤ, absQ limit = (kL : ℚ) * absPosQ price_tick) ∧
        (∃ ks : ℤ, absPosQ least_fill * absPosQ price_tick = (ks : ℚ) * absPosQ quantum)) :=
      fun h => hbt (hb.mpr h)
    apply WP.spec_bind (posQ_to_q_spec quantum hwf_qm)
    intro q ⟨hqv, hqwf, hqlc⟩
    refine spec_mono (q_add_spec raw q hwfr hqwf (by omega)) ?_
    rintro ch ⟨hcv, hcwf, hclc⟩
    have hqpos := absPosQ_pos quantum hwf_qm
    refine ⟨hcwf, by omega, ⟨fun h => absurd h hnog, fun _ => by rw [hcv, hqv]⟩, fun hr0 => ?_⟩
    rw [hcv, hqv]; linarith

theorem funding_least_fill_debit_spec (drawn charge : num.Q) (grid : num.PosQ)
    (hwfd : QWF drawn) (hwfc : QWF charge) (hwfg : PosQWF grid)
    (hcap : 2 * (qLimbs drawn + qLimbs charge + 2 * posQLimbs grid) + 14 < Usize.max) :
    funding.least_fill_debit drawn charge grid ⦃ r =>
      QWF r ∧ qLimbs r ≤ qLimbs drawn + qLimbs charge + 2 * posQLimbs grid + 3 ∧
      absQ r = SemArb.World.Rounding.up.apply (absQuantum grid hwfg) (absQ drawn + absQ charge) ⦄ := by
  unfold funding.least_fill_debit
  apply WP.spec_bind (q_add_spec drawn charge hwfd hwfc (by omega))
  intro s ⟨hsv, hswf, hslc⟩
  refine spec_mono (rounding_apply_spec .Up grid s hwfg hswf (by omega)) ?_
  rintro r ⟨hrv, hrwf, hrlc⟩
  exact ⟨hrwf, by omega, by simpa [absRounding, hsv] using hrv⟩

theorem funding_worst_debit_spec (qty : num.Q) (least_fill : num.PosQ) (one : num.Q)
    (hwfq : QWF qty) (hwfl : PosQWF least_fill) (hwfo : QWF one)
    (hcap : 2 * (qLimbs qty + posQLimbs least_fill + qLimbs one) + 4 < Usize.max) :
    funding.worst_debit qty least_fill one ⦃ res =>
      match res with
      | .None => absQ one < 0 ∨ ¬ (∃ N : ℕ, absQ qty = (N : ℚ) * absPosQ least_fill)
      | .Some tot =>
          0 ≤ absQ one ∧ QWF tot ∧ qLimbs tot ≤ qLimbs qty + posQLimbs least_fill + qLimbs one ∧
          ∃ N : ℕ, absQ qty = (N : ℚ) * absPosQ least_fill ∧ absQ tot = (N : ℚ) * absQ one ⦄ := by
  unfold funding.worst_debit
  apply WP.spec_bind (q_is_negative_spec one hwfo)
  intro b hb
  by_cases hbt : b = true
  · rw [if_pos hbt, spec_ok]; exact Or.inl (hb.mp hbt)
  · rw [if_neg hbt]
    have hon : 0 ≤ absQ one := by by_contra h; push_neg at h; exact hbt (hb.mpr h)
    apply WP.spec_bind (funding_least_fills_spec qty least_fill hwfq hwfl (by omega))
    intro o ho
    cases o with
    | None => rw [spec_ok]; exact Or.inr ho
    | Some n =>
      obtain ⟨hnwf, hnlc, N, hNv, hqN⟩ := ho
      apply WP.spec_bind (q_mul_spec n one hnwf hwfo (by omega))
      intro tot ⟨htv, htwf, htlc⟩
      rw [spec_ok]
      exact ⟨hon, htwf, by omega, N, hqN, by rw [htv, hNv]⟩

theorem funding_merge_debit_spec (acc next : opt.Opt num.Q) (first : Bool)
    (hwfa : optQWF acc) (hwfn : optQWF next) (hcap : optPairCap acc next) :
    funding.merge_debit acc next first ⦃ res =>
      match next with
      | .None => res = .None
      | .Some v =>
          if first then res = .Some v
          else match acc with
            | .None => res = .None
            | .Some cur => ∃ m, res = .Some m ∧ QWF m ∧ qLimbs m ≤ max (qLimbs cur) (qLimbs v) ∧
                absQ m = max (absQ cur) (absQ v) ⦄ := by
  unfold funding.merge_debit
  cases next with
  | None => simp
  | Some v =>
    by_cases hf : first = true
    · simp [hf]
    · simp only [hf]
      cases acc with
      | None => simp
      | Some cur =>
        dsimp only [optQWF, optPairCap] at hwfa hwfn hcap
        apply WP.spec_bind (q_max_spec cur v hwfa hwfn (by omega))
        intro m ⟨hmv, hmwf, hmlc⟩
        rw [spec_ok]
        exact ⟨m, rfl, hmwf, hmlc, hmv⟩

theorem funding_half_quantum_spec (quantum : num.PosQ) (hwf : PosQWF quantum)
    (hcap : 2 * (posQLimbs quantum + 1) + 4 < Usize.max) :
    funding.half_quantum quantum ⦃ r =>
      QWF r ∧ qLimbs r ≤ posQLimbs quantum + 1 ∧ absQ r = absPosQ quantum / 2 ⦄ := by
  unfold funding.half_quantum
  apply WP.spec_bind (q_from_u64_spec 2#u64)
  intro two ⟨htv, htwf, htlc⟩
  cases two with
  | Zero =>
    simp [absQ] at htv
  | Of s sz =>
    have hs_pos : s = .Pos := by
      cases s
      · rfl
      · simp [absQ, absSignQ] at htv
        have := absPosQ_pos sz htwf; linarith
    have hsz_val : absPosQ sz = 2 := by
      rw [hs_pos] at htv; simpa [absQ, absSignQ] using htv
    apply WP.spec_bind (posQ_to_q_spec quantum hwf)
    intro q ⟨hqv, hqwf, hqlc⟩
    refine spec_mono (q_over_spec q .Pos sz hqwf htwf (by simp only [qLimbs] at htlc; omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    refine ⟨hrwf, by simp only [qLimbs] at htlc; omega, ?_⟩
    rw [hrv, hqv, hsz_val, absSignQ, one_mul]

theorem funding_cumulative_rounding_slack_spec (m : amount.Rounding) (quantum : num.PosQ)
    (hwf : PosQWF quantum) (hcap : 2 * (posQLimbs quantum + 1) + 4 < Usize.max) :
    funding.cumulative_rounding_slack m quantum ⦃ r =>
      QWF r ∧ qLimbs r ≤ posQLimbs quantum + 1 ∧
      absQ r = roundingSlack (absRounding m) (absQuantum quantum hwf) ⦄ := by
  unfold funding.cumulative_rounding_slack
  cases m with
  | Down =>
    refine spec_mono q_zero_spec ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨hrwf, by omega, by simpa [roundingSlack, absRounding] using hrv⟩
  | Up =>
    refine spec_mono (posQ_to_q_spec quantum hwf) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨hrwf, by omega, by simpa [roundingSlack, absRounding, absQuantum] using hrv⟩
  | HalfUp =>
    refine spec_mono (funding_half_quantum_spec quantum hwf hcap) ?_
    rintro r ⟨hrwf, hrlc, hrv⟩
    exact ⟨hrwf, hrlc, by simpa [roundingSlack, absRounding, absQuantum] using hrv⟩
  | HalfEven =>
    refine spec_mono (funding_half_quantum_spec quantum hwf hcap) ?_
    rintro r ⟨hrwf, hrlc, hrv⟩
    exact ⟨hrwf, hrlc, by simpa [roundingSlack, absRounding, absQuantum] using hrv⟩

theorem funding_cumulative_order_slack_spec (all_on_grid : Bool) (n_fills : num.Q)
    (m : amount.Rounding) (quantum grid : num.PosQ)
    (hwfn : QWF n_fills) (hwfq : PosQWF quantum) (hwfg : PosQWF grid)
    (hcap : 2 * (qLimbs n_fills + posQLimbs quantum + posQLimbs grid + 2) + 4 < Usize.max) :
    funding.cumulative_order_slack all_on_grid n_fills m quantum grid ⦃ r =>
      QWF r ∧ qLimbs r ≤ qLimbs n_fills + posQLimbs quantum + posQLimbs grid + 2 ∧
      absQ r =
        if all_on_grid then roundingSlack (absRounding m) (absQuantum quantum hwfq)
        else roundingSlack (absRounding m) (absQuantum quantum hwfq) + absQ n_fills * absPosQ grid ⦄ := by
  unfold funding.cumulative_order_slack
  apply WP.spec_bind (funding_cumulative_rounding_slack_spec m quantum hwfq (by omega))
  intro base ⟨hbwf, hblc, hbv⟩
  by_cases ha : all_on_grid = true
  · rw [if_pos ha, spec_ok]
    exact ⟨hbwf, by omega, by simp [ha, hbv]⟩
  · rw [if_neg ha]
    apply WP.spec_bind (posQ_to_q_spec grid hwfg)
    intro gq ⟨hgv, hgwf, hglc⟩
    apply WP.spec_bind (q_mul_spec n_fills gq hwfn hgwf (by omega))
    intro ng ⟨hngv, hngwf, hnglc⟩
    refine spec_mono (q_add_spec base ng hbwf hngwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨hrwf, by omega, by simp [ha, hrv, hbv, hngv, hgv]⟩

theorem funding_accumulator_slack_spec (aligned : Bool) (n_fills : num.Q)
    (tq bp : num.PosQ) (hwfn : QWF n_fills) (hwft : PosQWF tq) (hwfb : PosQWF bp)
    (hcap : 2 * (qLimbs n_fills + posQLimbs tq + posQLimbs bp + 2) + 4 < Usize.max) :
    funding.accumulator_slack aligned n_fills tq bp ⦃ r =>
      QWF r ∧ qLimbs r ≤ qLimbs n_fills + posQLimbs tq + posQLimbs bp + 2 ∧
      absQ r =
        if aligned then absQ n_fills * absPosQ tq + absPosQ bp
        else absQ n_fills * (absPosQ tq + absPosQ bp) ⦄ := by
  unfold funding.accumulator_slack
  by_cases ha : aligned = true
  · rw [if_pos ha]
    apply WP.spec_bind (posQ_to_q_spec tq hwft)
    intro q ⟨hqv, hqwf, hqlc⟩
    apply WP.spec_bind (q_mul_spec n_fills q hwfn hqwf (by omega))
    intro q1 ⟨hq1v, hq1wf, hq1lc⟩
    apply WP.spec_bind (posQ_to_q_spec bp hwfb)
    intro q2 ⟨hq2v, hq2wf, hq2lc⟩
    refine spec_mono (q_add_spec q1 q2 hq1wf hq2wf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨hrwf, by omega, by simp [ha, hrv, hq1v, hqv, hq2v]⟩
  · rw [if_neg ha]
    apply WP.spec_bind (posQ_to_q_spec tq hwft)
    intro q ⟨hqv, hqwf, hqlc⟩
    apply WP.spec_bind (posQ_to_q_spec bp hwfb)
    intro q1 ⟨hq1v, hq1wf, hq1lc⟩
    apply WP.spec_bind (q_add_spec q q1 hqwf hq1wf (by omega))
    intro q2 ⟨hq2v, hq2wf, hq2lc⟩
    refine spec_mono (q_mul_spec n_fills q2 hwfn hq2wf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨hrwf, by omega, by simp [ha, hrv, hq2v, hqv, hq1v]⟩

theorem funding_flat_ticket_order_slack_spec (all_on_grid : Bool) (n_fills : num.Q)
    (grid : num.PosQ) (hwfn : QWF n_fills) (hwfg : PosQWF grid)
    (hcap : 2 * (qLimbs n_fills + posQLimbs grid) + 4 < Usize.max) :
    funding.flat_ticket_order_slack all_on_grid n_fills grid ⦃ r =>
      QWF r ∧ qLimbs r ≤ qLimbs n_fills + posQLimbs grid ∧
      absQ r = if all_on_grid then 0 else absQ n_fills * absPosQ grid ⦄ := by
  unfold funding.flat_ticket_order_slack
  by_cases ha : all_on_grid = true
  · rw [if_pos ha]
    refine spec_mono q_zero_spec ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨hrwf, by omega, by simp [ha, hrv]⟩
  · rw [if_neg ha]
    apply WP.spec_bind (posQ_to_q_spec grid hwfg)
    intro gq ⟨hgv, hgwf, hglc⟩
    refine spec_mono (q_mul_spec n_fills gq hwfn hgwf (by omega)) ?_
    rintro r ⟨hrv, hrwf, hrlc⟩
    exact ⟨hrwf, by omega, by simp [ha, hrv, hgv]⟩

/-! ## 4. Main `schedule_atomic_debit`, `schedule_order_debit`, and `binary_order_debit` proofs -/

private theorem ceil_mul_outlay_monotone_charge (grid qm : SemArb.World.Quantum)
    {m : ℕ} {ℓ u_p u_L raw_fill raw_1 : ℚ}
    (hm : 1 ≤ m) (hℓ : 0 < ℓ) (hu : u_p ≤ u_L) (hraw : raw_fill ≤ (m : ℚ) * raw_1) :
    SemArb.World.Rounding.up.apply grid
      ((m : ℚ) * ℓ * u_p + SemArb.World.Rounding.up.apply qm raw_fill) ≤
        (m : ℚ) * SemArb.World.Rounding.up.apply grid
          (ℓ * u_L + SemArb.World.Rounding.up.apply qm raw_1) := by
  have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have h1 : SemArb.World.Rounding.up.apply qm raw_fill ≤
      (m : ℚ) * SemArb.World.Rounding.up.apply qm raw_1 :=
    le_trans (SemArb.World.roundUp_mono qm hraw) (SemArb.World.roundUp_nat_mul_le qm m raw_1)
  have h2 : (m : ℚ) * ℓ * u_p ≤ (m : ℚ) * (ℓ * u_L) := by
    have hml : 0 ≤ (m : ℚ) * ℓ := mul_nonneg hm_nn (le_of_lt hℓ)
    calc (m : ℚ) * ℓ * u_p ≤ (m : ℚ) * ℓ * u_L := mul_le_mul_of_nonneg_left hu hml
      _ = (m : ℚ) * (ℓ * u_L) := by ring
  have h3 : (m : ℚ) * ℓ * u_p + SemArb.World.Rounding.up.apply qm raw_fill ≤
      (m : ℚ) * (ℓ * u_L + SemArb.World.Rounding.up.apply qm raw_1) := by linarith
  exact le_trans (SemArb.World.roundUp_mono grid h3)
    (SemArb.World.roundUp_nat_mul_le grid m _)

private theorem ceil_mul_outlay_lipschitz_charge (grid qm : SemArb.World.Quantum)
    (side : schema.Side) {m : ℕ} {ℓ tick p L F raw_fill raw_1 ch : ℚ}
    (hm : 1 ≤ m) (hℓ : 0 < ℓ) (htick : 0 < tick)
    (hp_tick : ∃ t : ℕ, p = (t : ℚ) * tick)
    (himp : match side with | .Buy => p ≤ L | .Sell => L ≤ p)
    (hlip : raw_fill ≤ (m : ℚ) * raw_1 + (m : ℚ) * ℓ * (binaryUnitOutlay side F L - binaryUnitOutlay side F p))
    (hch_on : ((∃ kL : ℤ, L = (kL : ℚ) * tick) ∧ (∃ ks : ℤ, ℓ * tick = (ks : ℚ) * qm.val)) →
      ch = SemArb.World.Rounding.up.apply qm raw_1)
    (hch_off : ¬ ((∃ kL : ℤ, L = (kL : ℚ) * tick) ∧ (∃ ks : ℤ, ℓ * tick = (ks : ℚ) * qm.val)) →
      ch = raw_1 + qm.val) :
    (m : ℚ) * ℓ * binaryUnitOutlay side F p + SemArb.World.Rounding.up.apply qm raw_fill ≤
      (m : ℚ) * (ℓ * binaryUnitOutlay side F L + ch) := by
  by_cases hog : (∃ kL : ℤ, L = (kL : ℚ) * tick) ∧ (∃ ks : ℤ, ℓ * tick = (ks : ℚ) * qm.val)
  · rw [hch_on hog]
    obtain ⟨⟨kL, hkL⟩, ⟨ks, hks⟩⟩ := hog
    obtain ⟨t, ht⟩ := hp_tick
    have hdiff_mul : ∃ k : ℤ,
        (m : ℚ) * ℓ * (binaryUnitOutlay side F L - binaryUnitOutlay side F p) = (k : ℚ) * qm.val := by
      cases side with
      | Buy =>
        refine ⟨(m : ℤ) * (kL - (t : ℤ)) * ks, ?_⟩
        simp only [binaryUnitOutlay]
        rw [hkL, ht]
        have hstep : ℓ * ((kL : ℚ) * tick - (t : ℚ) * tick) = ((kL : ℚ) - (t : ℚ)) * (ℓ * tick) := by ring
        calc (m : ℚ) * ℓ * ((kL : ℚ) * tick - (t : ℚ) * tick)
            = (m : ℚ) * (ℓ * ((kL : ℚ) * tick - (t : ℚ) * tick)) := by ring
          _ = (m : ℚ) * (((kL : ℚ) - (t : ℚ)) * ((ks : ℚ) * qm.val)) := by rw [hstep, hks]
          _ = (((m : ℤ) * (kL - (t : ℤ)) * ks : ℤ) : ℚ) * qm.val := by push_cast; ring
      | Sell =>
        refine ⟨(m : ℤ) * ((t : ℤ) - kL) * ks, ?_⟩
        simp only [binaryUnitOutlay]
        rw [hkL, ht]
        have hstep : ℓ * ((F - (kL : ℚ) * tick) - (F - (t : ℚ) * tick)) =
            ((t : ℚ) - (kL : ℚ)) * (ℓ * tick) := by ring
        calc (m : ℚ) * ℓ * ((F - (kL : ℚ) * tick) - (F - (t : ℚ) * tick))
            = (m : ℚ) * (ℓ * ((F - (kL : ℚ) * tick) - (F - (t : ℚ) * tick))) := by ring
          _ = (m : ℚ) * (((t : ℚ) - (kL : ℚ)) * ((ks : ℚ) * qm.val)) := by rw [hstep, hks]
          _ = (((m : ℤ) * ((t : ℤ) - kL) * ks : ℤ) : ℚ) * qm.val := by push_cast; ring
    obtain ⟨k, hk⟩ := hdiff_mul
    have h1 : SemArb.World.Rounding.up.apply qm raw_fill ≤
        SemArb.World.Rounding.up.apply qm ((m : ℚ) * raw_1 + (k : ℚ) * qm.val) :=
      SemArb.World.roundUp_mono qm (by linarith)
    rw [roundUp_add_int_mul] at h1
    have h2 := SemArb.World.roundUp_nat_mul_le qm m raw_1
    linarith
  · rw [hch_off hog]
    have h1 := roundUp_lt_add_quantum qm raw_fill
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hq_le : qm.val ≤ (m : ℚ) * qm.val := by nlinarith [qm.pos]
    linarith

private theorem ceil_mul_outlay_min_ticket (grid : SemArb.World.Quantum)
    {m : ℕ} {ℓ u_p u_L mf fee_var ch_var : ℚ}
    (hm : 1 ≤ m) (hℓ : 0 < ℓ) (hu : u_p ≤ u_L) (hmf : 0 ≤ mf)
    (hvar : (m : ℚ) * ℓ * u_p + fee_var ≤ (m : ℚ) * (ℓ * u_L + ch_var)) :
    SemArb.World.Rounding.up.apply grid ((m : ℚ) * ℓ * u_p + max mf fee_var) ≤
      (m : ℚ) * SemArb.World.Rounding.up.apply grid (ℓ * u_L + max ch_var mf) := by
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have hinner : (m : ℚ) * ℓ * u_p + max mf fee_var ≤ (m : ℚ) * (ℓ * u_L + max ch_var mf) := by
    by_cases hle : mf ≤ fee_var
    · rw [max_eq_right hle]
      have hmax : ch_var ≤ max ch_var mf := le_max_left _ _
      nlinarith
    · rw [max_eq_left (le_of_not_ge hle)]
      have hml : 0 ≤ (m : ℚ) * ℓ := mul_nonneg hm_nn (le_of_lt hℓ)
      have hpu : (m : ℚ) * ℓ * u_p ≤ (m : ℚ) * ℓ * u_L := mul_le_mul_of_nonneg_left hu hml
      have hmax : mf ≤ max ch_var mf := le_max_right _ _
      nlinarith
  exact le_trans (SemArb.World.roundUp_mono grid hinner)
    (SemArb.World.roundUp_nat_mul_le grid m _)

/-- Complete WP specification for `funding.schedule_atomic_debit` across all 11 constructors:
returns `Some one` iff `IsPerFillSchedule s ∧ ScheduleSupported order.side s`, with exact
per-fill debit upper bound `ceil_grid(m * ℓ * u(p) + c) ≤ m * one` for every defined fill charge
`venuePerFillFee s hs (m * ℓ) p F = some c`. -/
theorem funding_schedule_atomic_debit_spec
    (s : fees.FeeSchedule) (hs : FeeScheduleWF s)
    (order : funding.OrderSpec) (hord : OrderSpecWF order)
    (unit_outlay full_payout : num.Q) (grid : num.PosQ)
    (hwfu : QWF unit_outlay) (hwff : QWF full_payout) (hwfg : PosQWF grid)
    (hFpos : 0 < absQ full_payout) (hL0 : 0 ≤ absQ order.limit)
    (hLF : absQ order.limit ≤ absQ full_payout)
    (hu_eq : absQ unit_outlay = binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit))
    (B : Nat) (hB : 64 * B + 128 < Usize.max)
    (hlims : qLimbs order.quantity ≤ B ∧ qLimbs order.limit ≤ B ∧
             posQLimbs order.least_fill ≤ B ∧ posQLimbs order.price_tick ≤ B ∧
             qLimbs full_payout ≤ B ∧ posQLimbs grid ≤ B ∧
             qLimbs unit_outlay ≤ 2 * B + 1 ∧ feeScheduleLimbs s ≤ B ∧ tierLenOk s) :
    funding.schedule_atomic_debit s order unit_outlay full_payout grid ⦃ res =>
      match res with
      | .None => ¬ (IsPerFillSchedule s ∧ ScheduleSupported order.side s)
      | .Some one =>
          IsPerFillSchedule s ∧ ScheduleSupported order.side s ∧
          QWF one ∧ qLimbs one ≤ 13 * B + 8 ∧ 0 ≤ absQ one ∧
          ∀ (m : ℕ) (p c : ℚ),
            1 ≤ m →
            (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
            0 ≤ p → p ≤ absQ full_payout →
            (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
            venuePerFillFee s hs ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) = some c →
            SemArb.World.Rounding.up.apply (absQuantum grid hwfg)
              (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + c) ≤
                (m : ℚ) * absQ one ⦄ := by
  have hℓ_wf : PosQWF order.least_fill := hord.2.2.1
  have hpt_wf : PosQWF order.price_tick := hord.2.2.2
  have hL_wf : QWF order.limit := hord.2.1
  have hℓ_pos : 0 < absPosQ order.least_fill := absPosQ_pos order.least_fill hℓ_wf
  have hpt_pos : 0 < absPosQ order.price_tick := absPosQ_pos order.price_tick hpt_wf
  have hu_nn : 0 ≤ absQ unit_outlay := by
    rw [hu_eq]; exact binaryUnitOutlay_nonneg order.side hL0 hLF
  obtain ⟨_, hL_lc, hℓ_lc, hpt_lc, hF_lc, hg_lc, hu_lc, hs_lc, htier_len⟩ := hlims
  unfold funding.schedule_atomic_debit
  apply WP.spec_bind (posQ_to_q_spec order.least_fill hℓ_wf)
  intro lq ⟨hlqv, hlqwf, hlqlc⟩
  apply WP.spec_bind (q_mul_spec lq unit_outlay hlqwf hwfu (by omega))
  intro drawn ⟨hdv, hdwf, hdlc⟩
  have hd_nn : 0 ≤ absQ drawn := by rw [hdv, hlqv]; exact mul_nonneg (le_of_lt hℓ_pos) hu_nn
  cases s with
  | Zero =>
    apply WP.spec_bind (rounding_apply_spec .Up grid drawn hwfg hdwf (by omega))
    intro one ⟨hov, howf, holc⟩
    rw [spec_ok]
    refine ⟨trivial, trivial, howf, by omega, by rw [hov]; exact rounding_apply_nonneg .up _ hd_nn, ?_⟩
    intro m p c hm _ _ _ himp hc
    simp only [venuePerFillFee] at hc; cases hc
    have h1 : ((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + 0 ≤
        (m : ℚ) * absQ drawn := by
      rw [hdv, hlqv, hu_eq]
      have hu_m := binaryUnitOutlay_mono order.side (F := absQ full_payout) himp
      have hml : 0 ≤ (m : ℚ) * absPosQ order.least_fill := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)
      calc ((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + 0
          = ((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p := by ring
        _ ≤ ((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit) :=
            mul_le_mul_of_nonneg_left hu_m hml
        _ = (m : ℚ) * (absPosQ order.least_fill * binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit)) := by ring
    rw [hov]
    exact le_trans (SemArb.World.roundUp_mono _ h1) (SemArb.World.roundUp_nat_mul_le _ m _)
  | FlatTicket _ =>
    rw [spec_ok]; intro h; exact h.1
  | QuadraticCumulative _ _ _ _ =>
    rw [spec_ok]; intro h; exact h.1
  | QuadraticAccumulator _ _ _ =>
    rw [spec_ok]; intro h; exact h.1
  | Composite _ _ =>
    rw [spec_ok]; intro h; exact h.1
  | PerContract rate mode qm =>
    obtain ⟨hr_wf, hqm_wf⟩ := hs
    have hr_lc : qLimbs rate ≤ B := le_trans (le_max_left _ _) hs_lc
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hs_lc
    apply WP.spec_bind (q_is_negative_spec rate hr_wf)
    intro bneg hbneg
    by_cases hnegt : bneg = true
    · rw [if_pos hnegt, spec_ok]; have := hbneg.mp hnegt; intro h; have := h.2.1; linarith
    · rw [if_neg hnegt]
      have hr0 : 0 ≤ absQ rate := by by_contra h; push_neg at h; exact hnegt (hbneg.mpr h)
      apply WP.spec_bind (funding_is_round_up_spec mode)
      intro bup hbup
      by_cases hupt : bup = true
      · rw [if_pos hupt]
        have hm_up : mode = .Up := hbup.mp hupt
        apply WP.spec_bind (q_mul_spec rate lq hr_wf hlqwf (by omega))
        intro r1 ⟨hr1v, hr1wf, hr1lc⟩
        apply WP.spec_bind (rounding_apply_spec .Up qm r1 hqm_wf hr1wf (by omega))
        intro ch ⟨hcv, hcwf, hclc⟩
        apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
        intro one ⟨howf, holc, hov⟩
        rw [spec_ok]
        have hch_nn : 0 ≤ absQ ch := by
          rw [hcv]; exact rounding_apply_nonneg .up _ (by rw [hr1v, hlqv]; exact mul_nonneg hr0 (le_of_lt hℓ_pos))
        refine ⟨trivial, ⟨hr0, hm_up⟩, howf, by omega,
          by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn hch_nn), ?_⟩
        intro m p c hm _ _ _ himp hc
        simp only [venuePerFillFee, hm_up, absRounding] at hc; cases hc
        rw [hov, hdv, hlqv, hu_eq, hcv, hr1v, hlqv]
        simpa [absRounding] using ceil_mul_outlay_monotone_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
          hm hℓ_pos (binaryUnitOutlay_mono order.side himp) (by ring_nf; exact le_refl _)
      · rw [if_neg hupt, spec_ok]; intro h; exact hupt (hbup.mpr h.2.2)
  | Notional rate mode qm =>
    obtain ⟨hr_wf, hqm_wf⟩ := hs
    have hr_lc : qLimbs rate ≤ B := le_trans (le_max_left _ _) hs_lc
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hs_lc
    apply WP.spec_bind (q_is_negative_spec rate hr_wf)
    intro bneg hbneg
    by_cases hnegt : bneg = true
    · rw [if_pos hnegt, spec_ok]; have := hbneg.mp hnegt; intro h; have := h.2.1; linarith
    · rw [if_neg hnegt]
      have hr0 : 0 ≤ absQ rate := by by_contra h; push_neg at h; exact hnegt (hbneg.mpr h)
      apply WP.spec_bind (funding_is_round_up_spec mode)
      intro bup hbup
      by_cases hupt : bup = true
      · rw [if_pos hupt]
        have hm_up : mode = .Up := hbup.mp hupt
        apply WP.spec_bind (q_mul_spec rate lq hr_wf hlqwf (by omega))
        intro q1 ⟨hq1v, hq1wf, hq1lc⟩
        apply WP.spec_bind (q_mul_spec q1 order.limit hq1wf hL_wf (by omega))
        intro raw ⟨hrwv, hrwwf, hrwlc⟩
        have hraw_nn : 0 ≤ absQ raw := by
          rw [hrwv, hq1v, hlqv]; exact mul_nonneg (mul_nonneg hr0 (le_of_lt hℓ_pos)) hL0
        cases hside : order.side with
        | Buy =>
          dsimp only
          apply WP.spec_bind (rounding_apply_spec .Up qm raw hqm_wf hrwwf (by omega))
          intro ch ⟨hcv, hcwf, hclc⟩
          apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
          intro one ⟨howf, holc, hov⟩
          rw [spec_ok]
          have hch_nn : 0 ≤ absQ ch := by rw [hcv]; exact rounding_apply_nonneg .up _ hraw_nn
          refine ⟨trivial, ⟨hr0, hm_up, fun h => by cases h⟩, howf, by omega,
            by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn hch_nn), ?_⟩
          intro m p c hm _ hp0 _ himp hc
          simp only [venuePerFillFee, hm_up, absRounding] at hc; cases hc
          rw [hov, hdv, hlqv, hu_eq, hside, hcv, hrwv, hq1v, hlqv]
          have hraw_le : absQ rate * ((m : ℚ) * absPosQ order.least_fill) * p ≤
              (m : ℚ) * (absQ rate * absPosQ order.least_fill * absQ order.limit) := by
            have hfac : 0 ≤ absQ rate * ((m : ℚ) * absPosQ order.least_fill) :=
              mul_nonneg hr0 (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos))
            calc absQ rate * ((m : ℚ) * absPosQ order.least_fill) * p
                ≤ absQ rate * ((m : ℚ) * absPosQ order.least_fill) * absQ order.limit :=
                  mul_le_mul_of_nonneg_left himp hfac
              _ = (m : ℚ) * (absQ rate * absPosQ order.least_fill * absQ order.limit) := by ring
          simpa [absRounding, binaryUnitOutlay] using
            ceil_mul_outlay_monotone_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
              hm hℓ_pos himp hraw_le
        | Sell =>
          dsimp only
          apply WP.spec_bind q_one_spec
          intro qone ⟨hqonev, hqonewf, hqonelc⟩
          apply WP.spec_bind (funding_le_q_spec rate qone hr_wf hqonewf (by omega))
          intro ble1 hble1
          by_cases hle1t : ble1 = true
          · rw [if_pos hle1t]
            have hr1 : absQ rate ≤ 1 := by rw [← hqonev]; exact hble1.mp hle1t
            apply WP.spec_bind (funding_lipschitz_charge_spec order.limit raw order.least_fill order.price_tick qm
              hL_wf hrwwf hℓ_wf hpt_wf hqm_wf (by omega))
            intro ch ⟨hcwf, hclc, ⟨hch_on, hch_off⟩, hch_nn_f⟩
            apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
            intro one ⟨howf, holc, hov⟩
            rw [spec_ok]
            refine ⟨trivial, ⟨hr0, hm_up, fun _ => hr1⟩, howf, by omega,
              by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn (hch_nn_f hraw_nn)), ?_⟩
            intro m p c hm hp_tick hp0 _ himp hc
            simp only [venuePerFillFee, hm_up, absRounding] at hc; cases hc
            have hlip : absQ rate * ((m : ℚ) * absPosQ order.least_fill) * p ≤
                (m : ℚ) * absQ raw + (m : ℚ) * absPosQ order.least_fill *
                  (binaryUnitOutlay .Sell (absQ full_payout) (absQ order.limit) -
                    binaryUnitOutlay .Sell (absQ full_payout) p) := by
              rw [hrwv, hq1v, hlqv]
              have hmono := sell_notional_combined_mono (F := absQ full_payout) hr1
                (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)) himp
              simp only [binaryUnitOutlay]; linarith
            have hinner := ceil_mul_outlay_lipschitz_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
              .Sell hm hℓ_pos hpt_pos hp_tick himp hlip hch_on hch_off
            rw [hov, hdv, hlqv, hu_eq, hside]
            exact le_trans (SemArb.World.roundUp_mono _ hinner)
              (SemArb.World.roundUp_nat_mul_le _ m _)
          · rw [if_neg hle1t, spec_ok]
            intro h; exact hle1t (hble1.mpr (by rw [hqonev]; exact h.2.2.2 rfl))
      · rw [if_neg hupt, spec_ok]; intro h; exact hupt (hbup.mpr h.2.2.1)
  | Quadratic rate mode qm =>
    obtain ⟨hr_wf, hqm_wf⟩ := hs
    have hr_lc : qLimbs rate ≤ B := le_trans (le_max_left _ _) hs_lc
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hs_lc
    apply WP.spec_bind (funding_is_round_up_spec mode)
    intro bup hbup
    by_cases hupt : bup = true
    · rw [if_pos hupt]
      have hm_up : mode = .Up := hbup.mp hupt
      apply WP.spec_bind (fees_raw_quadratic_fee_spec rate lq order.limit full_payout hr_wf hlqwf hL_wf hwff (by omega))
      intro oraw horaw
      cases oraw with
      | None =>
        rw [spec_ok]; intro h
        exact horaw ⟨h.2.1, h.2.2.1, by rw [hlqv]; exact le_of_lt hℓ_pos, hL0, hLF, hFpos⟩
      | Some raw =>
        obtain ⟨hr0, hr1, _, _, _, _, hrwwf, hrwlc, hrwv⟩ := horaw
        have hraw_nn : 0 ≤ absQ raw := by
          rw [hrwv, hlqv]; exact quadRaw_nonneg hr0 (le_of_lt hℓ_pos) hL0 hLF hFpos
        apply WP.spec_bind (funding_lipschitz_charge_spec order.limit raw order.least_fill order.price_tick qm
          hL_wf hrwwf hℓ_wf hpt_wf hqm_wf (by omega))
        intro ch ⟨hcwf, hclc, ⟨hch_on, hch_off⟩, hch_nn_f⟩
        apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
        intro one ⟨howf, holc, hov⟩
        rw [spec_ok]
        refine ⟨trivial, ⟨hr0, hr1, hm_up⟩, howf, by omega,
          by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn (hch_nn_f hraw_nn)), ?_⟩
        intro m p c hm hp_tick hp0 hpF himp hc
        simp only [venuePerFillFee, hm_up, absRounding] at hc; cases hc
        have hlip : quadRaw (absQ rate) ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) ≤
            (m : ℚ) * absQ raw + (m : ℚ) * absPosQ order.least_fill *
              (binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit) -
                binaryUnitOutlay order.side (absQ full_payout) p) := by
          have hmono := binary_quad_combined_mono order.side hFpos hr0 (le_refl _) hr1
            (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)) hp0 hpF hL0 hLF himp
          have hhom : quadRaw (absQ rate) ((m : ℚ) * absPosQ order.least_fill) (absQ order.limit) (absQ full_payout) =
              (m : ℚ) * absQ raw := by
            rw [hrwv, hlqv]; unfold quadRaw SemArb.World.quadraticRawFeeForPayout; ring
          linarith
        have hinner := ceil_mul_outlay_lipschitz_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
          order.side hm hℓ_pos hpt_pos hp_tick himp hlip hch_on hch_off
        rw [hov, hdv, hlqv, hu_eq]
        exact le_trans (SemArb.World.roundUp_mono _ hinner)
          (SemArb.World.roundUp_nat_mul_le _ m _)
    · rw [if_neg hupt, spec_ok]; intro h; exact hupt (hbup.mpr h.2.2.2)
  | MinTicketPerContract rate mf mode qm =>
    obtain ⟨hr_wf, hmf_wf, hqm_wf⟩ := hs
    have hr_lc : qLimbs rate ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hs_lc)
    have hmf_lc : qLimbs mf ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hs_lc)
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hs_lc
    apply WP.spec_bind (q_is_negative_spec rate hr_wf)
    intro bneg hbneg
    by_cases hnegt : bneg = true
    · rw [if_pos hnegt, spec_ok]; have := hbneg.mp hnegt; intro h; have := h.2.1; linarith
    · rw [if_neg hnegt]
      have hr0 : 0 ≤ absQ rate := by by_contra h; push_neg at h; exact hnegt (hbneg.mpr h)
      apply WP.spec_bind (q_is_negative_spec mf hmf_wf)
      intro bmn hbmn
      by_cases hmnt : bmn = true
      · rw [if_pos hmnt, spec_ok]; have := hbmn.mp hmnt; intro h; have := h.2.2.1; linarith
      · rw [if_neg hmnt]
        have hmf0 : 0 ≤ absQ mf := by by_contra h; push_neg at h; exact hmnt (hbmn.mpr h)
        apply WP.spec_bind (funding_is_round_up_spec mode)
        intro bup hbup
        by_cases hupt : bup = true
        · rw [if_pos hupt]
          have hm_up : mode = .Up := hbup.mp hupt
          apply WP.spec_bind (q_mul_spec rate lq hr_wf hlqwf (by omega))
          intro r1 ⟨hr1v, hr1wf, hr1lc⟩
          apply WP.spec_bind (rounding_apply_spec .Up qm r1 hqm_wf hr1wf (by omega))
          intro ch1 ⟨hc1v, hc1wf, hc1lc⟩
          apply WP.spec_bind (q_max_spec ch1 mf hc1wf hmf_wf (by omega))
          intro ch ⟨hcv, hcwf, hclc⟩
          apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
          intro one ⟨howf, holc, hov⟩
          rw [spec_ok]
          have hch_nn : 0 ≤ absQ ch := by rw [hcv]; exact le_max_of_le_right hmf0
          refine ⟨trivial, ⟨hr0, hmf0, hm_up⟩, howf, by omega,
            by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn hch_nn), ?_⟩
          intro m p c hm _ _ _ himp hc
          have hqpos : (m : ℚ) * absPosQ order.least_fill ≠ 0 :=
            ne_of_gt (mul_pos (by exact_mod_cast (by omega : 0 < m)) hℓ_pos)
          simp only [venuePerFillFee, hm_up, absRounding, hqpos, ↓reduceIte] at hc; cases hc
          rw [hov, hdv, hlqv, hu_eq, hcv, hc1v, hr1v, hlqv]
          have hvar : (m : ℚ) * absPosQ order.least_fill * binaryUnitOutlay order.side (absQ full_payout) p +
              SemArb.World.Rounding.up.apply (absQuantum qm hqm_wf) (absQ rate * ((m : ℚ) * absPosQ order.least_fill)) ≤
                (m : ℚ) * (absPosQ order.least_fill * binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit) +
                  SemArb.World.Rounding.up.apply (absQuantum qm hqm_wf) (absQ rate * absPosQ order.least_fill)) := by
            have hu_m := binaryUnitOutlay_mono order.side (F := absQ full_payout) himp
            have hml : 0 ≤ (m : ℚ) * absPosQ order.least_fill := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)
            have hpu : (m : ℚ) * absPosQ order.least_fill * binaryUnitOutlay order.side (absQ full_payout) p ≤
                (m : ℚ) * absPosQ order.least_fill * binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit) :=
              mul_le_mul_of_nonneg_left hu_m hml
            have hfe : SemArb.World.Rounding.up.apply (absQuantum qm hqm_wf) (absQ rate * ((m : ℚ) * absPosQ order.least_fill)) ≤
                (m : ℚ) * SemArb.World.Rounding.up.apply (absQuantum qm hqm_wf) (absQ rate * absPosQ order.least_fill) :=
              le_trans (SemArb.World.roundUp_mono _ (by ring_nf; exact le_refl _))
                (SemArb.World.roundUp_nat_mul_le _ m _)
            linarith
          simpa [absRounding] using ceil_mul_outlay_min_ticket (absQuantum grid hwfg)
            hm hℓ_pos (binaryUnitOutlay_mono order.side himp) hmf0 hvar
        · rw [if_neg hupt, spec_ok]; intro h; exact hupt (hbup.mpr h.2.2.2)
  | MinTicketNotional rate mf mode qm =>
    obtain ⟨hr_wf, hmf_wf, hqm_wf⟩ := hs
    have hr_lc : qLimbs rate ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hs_lc)
    have hmf_lc : qLimbs mf ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hs_lc)
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hs_lc
    apply WP.spec_bind (q_is_negative_spec rate hr_wf)
    intro bneg hbneg
    by_cases hnegt : bneg = true
    · rw [if_pos hnegt, spec_ok]; have := hbneg.mp hnegt; intro h; have := h.2.1; linarith
    · rw [if_neg hnegt]
      have hr0 : 0 ≤ absQ rate := by by_contra h; push_neg at h; exact hnegt (hbneg.mpr h)
      apply WP.spec_bind (q_is_negative_spec mf hmf_wf)
      intro bmn hbmn
      by_cases hmnt : bmn = true
      · rw [if_pos hmnt, spec_ok]; have := hbmn.mp hmnt; intro h; have := h.2.2.1; linarith
      · rw [if_neg hmnt]
        have hmf0 : 0 ≤ absQ mf := by by_contra h; push_neg at h; exact hmnt (hbmn.mpr h)
        apply WP.spec_bind (funding_is_round_up_spec mode)
        intro bup hbup
        by_cases hupt : bup = true
        · rw [if_pos hupt]
          have hm_up : mode = .Up := hbup.mp hupt
          apply WP.spec_bind (q_mul_spec rate lq hr_wf hlqwf (by omega))
          intro q1 ⟨hq1v, hq1wf, hq1lc⟩
          apply WP.spec_bind (q_mul_spec q1 order.limit hq1wf hL_wf (by omega))
          intro raw ⟨hrwv, hrwwf, hrwlc⟩
          cases hside : order.side with
          | Buy =>
            dsimp only
            apply WP.spec_bind (rounding_apply_spec .Up qm raw hqm_wf hrwwf (by omega))
            intro vc ⟨hvcv, hvcwf, hvclc⟩
            apply WP.spec_bind (q_max_spec vc mf hvcwf hmf_wf (by omega))
            intro ch ⟨hcv, hcwf, hclc⟩
            apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
            intro one ⟨howf, holc, hov⟩
            rw [spec_ok]
            have hch_nn : 0 ≤ absQ ch := by rw [hcv]; exact le_max_of_le_right hmf0
            refine ⟨trivial, ⟨hr0, hmf0, hm_up, fun h => by cases h⟩, howf, by omega,
              by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn hch_nn), ?_⟩
            intro m p c hm _ _ _ himp hc
            have hqpos : (m : ℚ) * absPosQ order.least_fill ≠ 0 :=
              ne_of_gt (mul_pos (by exact_mod_cast (by omega : 0 < m)) hℓ_pos)
            simp only [venuePerFillFee, hm_up, absRounding, hqpos, ↓reduceIte] at hc; cases hc
            rw [hov, hdv, hlqv, hu_eq, hside, hcv, hvcv, hrwv, hq1v, hlqv]
            have hraw_le : absQ rate * ((m : ℚ) * absPosQ order.least_fill) * p ≤
                (m : ℚ) * (absQ rate * absPosQ order.least_fill * absQ order.limit) := by
              have hfac : 0 ≤ absQ rate * ((m : ℚ) * absPosQ order.least_fill) :=
                mul_nonneg hr0 (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos))
              calc absQ rate * ((m : ℚ) * absPosQ order.least_fill) * p
                  ≤ absQ rate * ((m : ℚ) * absPosQ order.least_fill) * absQ order.limit :=
                    mul_le_mul_of_nonneg_left himp hfac
                _ = (m : ℚ) * (absQ rate * absPosQ order.least_fill * absQ order.limit) := by ring
            have hfe := le_trans (SemArb.World.roundUp_mono (absQuantum qm hqm_wf) hraw_le)
              (SemArb.World.roundUp_nat_mul_le (absQuantum qm hqm_wf) m _)
            have hml : 0 ≤ (m : ℚ) * absPosQ order.least_fill := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)
            have hpu : (m : ℚ) * absPosQ order.least_fill * p ≤ (m : ℚ) * absPosQ order.least_fill * absQ order.limit :=
              mul_le_mul_of_nonneg_left himp hml
            simpa [absRounding, binaryUnitOutlay] using
              ceil_mul_outlay_min_ticket (absQuantum grid hwfg) hm hℓ_pos himp hmf0 (by linarith)
          | Sell =>
            dsimp only
            apply WP.spec_bind q_one_spec
            intro qone ⟨hqonev, hqonewf, hqonelc⟩
            apply WP.spec_bind (funding_le_q_spec rate qone hr_wf hqonewf (by omega))
            intro ble1 hble1
            by_cases hle1t : ble1 = true
            · rw [if_pos hle1t]
              have hr1 : absQ rate ≤ 1 := by rw [← hqonev]; exact hble1.mp hle1t
              apply WP.spec_bind (funding_lipschitz_charge_spec order.limit raw order.least_fill order.price_tick qm
                hL_wf hrwwf hℓ_wf hpt_wf hqm_wf (by omega))
              intro vc ⟨hvcwf, hvclc, ⟨hvc_on, hvc_off⟩, _⟩
              apply WP.spec_bind (q_max_spec vc mf hvcwf hmf_wf (by omega))
              intro ch ⟨hcv, hcwf, hclc⟩
              apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
              intro one ⟨howf, holc, hov⟩
              rw [spec_ok]
              have hch_nn : 0 ≤ absQ ch := by rw [hcv]; exact le_max_of_le_right hmf0
              refine ⟨trivial, ⟨hr0, hmf0, hm_up, fun _ => hr1⟩, howf, by omega,
                by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn hch_nn), ?_⟩
              intro m p c hm hp_tick _ _ himp hc
              have hqpos : (m : ℚ) * absPosQ order.least_fill ≠ 0 :=
                ne_of_gt (mul_pos (by exact_mod_cast (by omega : 0 < m)) hℓ_pos)
              simp only [venuePerFillFee, hm_up, absRounding, hqpos, ↓reduceIte] at hc; cases hc
              have hlip : absQ rate * ((m : ℚ) * absPosQ order.least_fill) * p ≤
                  (m : ℚ) * absQ raw + (m : ℚ) * absPosQ order.least_fill *
                    (binaryUnitOutlay .Sell (absQ full_payout) (absQ order.limit) -
                      binaryUnitOutlay .Sell (absQ full_payout) p) := by
                rw [hrwv, hq1v, hlqv]
                have hmono := sell_notional_combined_mono (F := absQ full_payout) hr1
                  (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)) himp
                simp only [binaryUnitOutlay]; linarith
              have hvar := ceil_mul_outlay_lipschitz_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
                .Sell hm hℓ_pos hpt_pos hp_tick himp hlip hvc_on hvc_off
              rw [hov, hdv, hlqv, hu_eq, hside, hcv]
              simpa [absRounding] using
                ceil_mul_outlay_min_ticket (absQuantum grid hwfg) hm hℓ_pos
                  (binaryUnitOutlay_mono .Sell himp) hmf0 hvar
            · rw [if_neg hle1t, spec_ok]
              intro h; exact hle1t (hble1.mpr (by rw [hqonev]; exact h.2.2.2.2 rfl))
        · rw [if_neg hupt, spec_ok]; intro h; exact hupt (hbup.mpr h.2.2.2.1)
  | TieredNotional tiers mode qm =>
    obtain ⟨htiers_wf, hqm_wf⟩ := hs
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hs_lc
    have hfold_le : tiers.val.foldl (fun a t => max a (feeTierLimbs t)) 0 ≤ B :=
      le_trans (le_max_left _ _) hs_lc
    have htiers_b : ∀ t ∈ tiers.val, FeeTierWF t ∧ feeTierLimbs t ≤ B := by
      intro t ht
      exact ⟨htiers_wf t ht, le_trans ((le_foldl_max feeTierLimbs tiers.val 0).2 t ht) hfold_le⟩
    have hderef_eq : (alloc.vec.Vec.deref tiers).val = tiers.val := by simp [alloc.vec.Vec.deref]
    apply WP.spec_bind (funding_is_round_up_spec mode)
    intro bup hbup
    by_cases hupt : bup = true
    · rw [if_pos hupt]
      have hm_up : mode = .Up := hbup.mp hupt
      apply WP.spec_bind (fees_max_tiered_rate_spec (alloc.vec.Vec.deref tiers) B
        (by simpa [hderef_eq] using htiers_b) (by simpa [hderef_eq, tierLenOk] using htier_len) (by omega))
      intro orate horate
      cases orate with
      | None =>
        rw [spec_ok]; intro h; exact horate (by simpa [hderef_eq] using h.2.1)
      | Some rate =>
        obtain ⟨hvt', hr_wf, hr_lc, hr0, hr_att', hall_r'⟩ := horate
        have hvt : ValidTiers tiers.val := by simpa [hderef_eq] using hvt'
        have hr_att : absQ rate = 0 ∨ ∃ t ∈ tiers.val, absQ rate = absQ t.rate := by simpa [hderef_eq] using hr_att'
        have hall_r : ∀ t ∈ tiers.val, 0 ≤ absQ t.rate ∧ absQ t.rate ≤ absQ rate := by simpa [hderef_eq] using hall_r'
        apply WP.spec_bind (q_mul_spec rate lq hr_wf hlqwf (by omega))
        intro q1 ⟨hq1v, hq1wf, hq1lc⟩
        apply WP.spec_bind (q_mul_spec q1 order.limit hq1wf hL_wf (by omega))
        intro raw ⟨hrwv, hrwwf, hrwlc⟩
        have hraw_nn : 0 ≤ absQ raw := by
          rw [hrwv, hq1v, hlqv]; exact mul_nonneg (mul_nonneg hr0 (le_of_lt hℓ_pos)) hL0
        cases hside : order.side with
        | Buy =>
          dsimp only
          apply WP.spec_bind (rounding_apply_spec .Up qm raw hqm_wf hrwwf (by omega))
          intro ch ⟨hcv, hcwf, hclc⟩
          apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
          intro one ⟨howf, holc, hov⟩
          rw [spec_ok]
          have hch_nn : 0 ≤ absQ ch := by rw [hcv]; exact rounding_apply_nonneg .up _ hraw_nn
          refine ⟨trivial, ⟨hvt, hm_up, fun h => by cases h⟩, howf, by omega,
            by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn hch_nn), ?_⟩
          intro m p c hm _ hp0 _ himp hc
          simp only [venuePerFillFee, hm_up, absRounding] at hc
          cases hfr : firstTierRate tiers.val (((m : ℚ) * absPosQ order.least_fill) * p) with
          | none => rw [hfr] at hc; cases hc
          | some r_sel =>
            rw [hfr] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
            obtain ⟨t_sel, ht_mem, ht_eq⟩ := firstTierRate_mem hfr
            have hr_le : r_sel ≤ absQ rate := by rw [← ht_eq]; exact (hall_r t_sel ht_mem).2
            have hr_sel_nn : 0 ≤ r_sel := by rw [← ht_eq]; exact (hall_r t_sel ht_mem).1
            rw [hov, hdv, hlqv, hu_eq, hside, hcv, hrwv, hq1v, hlqv]
            have hqp_nn : 0 ≤ ((m : ℚ) * absPosQ order.least_fill) * p :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)) hp0
            have hraw_le : r_sel * (((m : ℚ) * absPosQ order.least_fill) * p) ≤
                (m : ℚ) * (absQ rate * absPosQ order.least_fill * absQ order.limit) := by
              have h1 : r_sel * (((m : ℚ) * absPosQ order.least_fill) * p) ≤
                  absQ rate * (((m : ℚ) * absPosQ order.least_fill) * p) :=
                mul_le_mul_of_nonneg_right hr_le hqp_nn
              have h2 : absQ rate * (((m : ℚ) * absPosQ order.least_fill) * p) ≤
                  absQ rate * (((m : ℚ) * absPosQ order.least_fill) * absQ order.limit) := by
                have hfac : 0 ≤ absQ rate * ((m : ℚ) * absPosQ order.least_fill) :=
                  mul_nonneg hr0 (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos))
                calc absQ rate * (((m : ℚ) * absPosQ order.least_fill) * p)
                    = (absQ rate * ((m : ℚ) * absPosQ order.least_fill)) * p := by ring
                  _ ≤ (absQ rate * ((m : ℚ) * absPosQ order.least_fill)) * absQ order.limit :=
                      mul_le_mul_of_nonneg_left himp hfac
                  _ = absQ rate * (((m : ℚ) * absPosQ order.least_fill) * absQ order.limit) := by ring
              linarith
            simpa [absRounding, binaryUnitOutlay] using
              ceil_mul_outlay_monotone_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
                hm hℓ_pos himp hraw_le
        | Sell =>
          dsimp only
          apply WP.spec_bind q_one_spec
          intro qone ⟨hqonev, hqonewf, hqonelc⟩
          apply WP.spec_bind (funding_le_q_spec rate qone hr_wf hqonewf (by omega))
          intro ble1 hble1
          by_cases hle1t : ble1 = true
          · rw [if_pos hle1t]
            have hr1 : absQ rate ≤ 1 := by rw [← hqonev]; exact hble1.mp hle1t
            apply WP.spec_bind (funding_lipschitz_charge_spec order.limit raw order.least_fill order.price_tick qm
              hL_wf hrwwf hℓ_wf hpt_wf hqm_wf (by omega))
            intro ch ⟨hcwf, hclc, ⟨hch_on, hch_off⟩, hch_nn_f⟩
            apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
            intro one ⟨howf, holc, hov⟩
            rw [spec_ok]
            refine ⟨trivial, ⟨hvt, hm_up, fun _ t ht => le_trans (hall_r t ht).2 hr1⟩, howf, by omega,
              by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn (hch_nn_f hraw_nn)), ?_⟩
            intro m p c hm hp_tick hp0 _ himp hc
            simp only [venuePerFillFee, hm_up, absRounding] at hc
            cases hfr : firstTierRate tiers.val (((m : ℚ) * absPosQ order.least_fill) * p) with
            | none => rw [hfr] at hc; cases hc
            | some r_sel =>
              rw [hfr] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
              obtain ⟨t_sel, ht_mem, ht_eq⟩ := firstTierRate_mem hfr
              have hr_le : r_sel ≤ absQ rate := by rw [← ht_eq]; exact (hall_r t_sel ht_mem).2
              have hqp_nn : 0 ≤ ((m : ℚ) * absPosQ order.least_fill) * p :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)) hp0
              have hlip : r_sel * (((m : ℚ) * absPosQ order.least_fill) * p) ≤
                  (m : ℚ) * absQ raw + (m : ℚ) * absPosQ order.least_fill *
                    (binaryUnitOutlay .Sell (absQ full_payout) (absQ order.limit) -
                      binaryUnitOutlay .Sell (absQ full_payout) p) := by
                have hstep1 : r_sel * (((m : ℚ) * absPosQ order.least_fill) * p) ≤
                    absQ rate * ((m : ℚ) * absPosQ order.least_fill) * p := by
                  have := mul_le_mul_of_nonneg_right hr_le hqp_nn; linarith
                rw [hrwv, hq1v, hlqv]
                have hmono := sell_notional_combined_mono (F := absQ full_payout) hr1
                  (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)) himp
                simp only [binaryUnitOutlay]; linarith
              have hinner := ceil_mul_outlay_lipschitz_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
                .Sell hm hℓ_pos hpt_pos hp_tick himp hlip hch_on hch_off
              rw [hov, hdv, hlqv, hu_eq, hside]
              exact le_trans (SemArb.World.roundUp_mono _ hinner)
                (SemArb.World.roundUp_nat_mul_le _ m _)
          · rw [if_neg hle1t, spec_ok]
            intro h
            have hle_all : ∀ t ∈ tiers.val, absQ t.rate ≤ 1 := h.2.2.2 rfl
            apply hle1t; apply hble1.mpr; rw [hqonev]
            rcases hr_att with h0 | ⟨t, ht, heq⟩
            · linarith
            · rw [heq]; exact hle_all t ht
    · rw [if_neg hupt, spec_ok]; intro h; exact hupt (hbup.mpr h.2.2.1)
  | CarryFinancing rp per mode qm =>
    obtain ⟨hrp_wf, hper_wf, hqm_wf⟩ := hs
    have hrp_lc : qLimbs rp ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hs_lc)
    have hper_lc : qLimbs per ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hs_lc)
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hs_lc
    apply WP.spec_bind (q_is_negative_spec rp hrp_wf)
    intro bneg1 hbneg1
    by_cases hneg1t : bneg1 = true
    · rw [if_pos hneg1t, spec_ok]; have := hbneg1.mp hneg1t; intro h; have := h.2.1; linarith
    · rw [if_neg hneg1t]
      have hrp0 : 0 ≤ absQ rp := by by_contra h; push_neg at h; exact hneg1t (hbneg1.mpr h)
      apply WP.spec_bind (q_is_negative_spec per hper_wf)
      intro bneg2 hbneg2
      by_cases hneg2t : bneg2 = true
      · rw [if_pos hneg2t, spec_ok]; have := hbneg2.mp hneg2t; intro h; have := h.2.2.1; linarith
      · rw [if_neg hneg2t]
        have hper0 : 0 ≤ absQ per := by by_contra h; push_neg at h; exact hneg2t (hbneg2.mpr h)
        apply WP.spec_bind (funding_is_round_up_spec mode)
        intro bup hbup
        by_cases hupt : bup = true
        · rw [if_pos hupt]
          have hm_up : mode = .Up := hbup.mp hupt
          apply WP.spec_bind (q_mul_spec rp per hrp_wf hper_wf (by omega))
          intro eff ⟨heffv, heffwf, hefflc⟩
          have heff0 : 0 ≤ absQ eff := by rw [heffv]; exact mul_nonneg hrp0 hper0
          apply WP.spec_bind (q_mul_spec eff lq heffwf hlqwf (by omega))
          intro q1 ⟨hq1v, hq1wf, hq1lc⟩
          apply WP.spec_bind (q_mul_spec q1 order.limit hq1wf hL_wf (by omega))
          intro raw ⟨hrwv, hrwwf, hrwlc⟩
          have hraw_nn : 0 ≤ absQ raw := by
            rw [hrwv, hq1v, hlqv]; exact mul_nonneg (mul_nonneg heff0 (le_of_lt hℓ_pos)) hL0
          cases hside : order.side with
          | Buy =>
            dsimp only
            apply WP.spec_bind (rounding_apply_spec .Up qm raw hqm_wf hrwwf (by omega))
            intro ch ⟨hcv, hcwf, hclc⟩
            apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
            intro one ⟨howf, holc, hov⟩
            rw [spec_ok]
            have hch_nn : 0 ≤ absQ ch := by rw [hcv]; exact rounding_apply_nonneg .up _ hraw_nn
            refine ⟨trivial, ⟨hrp0, hper0, hm_up, fun h => by cases h⟩, howf, by omega,
              by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn hch_nn), ?_⟩
            intro m p c hm _ _ _ himp hc
            simp only [venuePerFillFee, hm_up, absRounding] at hc; cases hc
            rw [hov, hdv, hlqv, hu_eq, hside, hcv, hrwv, hq1v, heffv, hlqv]
            have hraw_le : (absQ rp * absQ per) * ((m : ℚ) * absPosQ order.least_fill) * p ≤
                (m : ℚ) * ((absQ rp * absQ per) * absPosQ order.least_fill * absQ order.limit) := by
              have hfac : 0 ≤ (absQ rp * absQ per) * ((m : ℚ) * absPosQ order.least_fill) :=
                mul_nonneg (mul_nonneg hrp0 hper0) (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos))
              calc (absQ rp * absQ per) * ((m : ℚ) * absPosQ order.least_fill) * p
                  ≤ (absQ rp * absQ per) * ((m : ℚ) * absPosQ order.least_fill) * absQ order.limit :=
                    mul_le_mul_of_nonneg_left himp hfac
                _ = (m : ℚ) * ((absQ rp * absQ per) * absPosQ order.least_fill * absQ order.limit) := by ring
            simpa [absRounding, binaryUnitOutlay] using
              ceil_mul_outlay_monotone_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
                hm hℓ_pos himp hraw_le
          | Sell =>
            dsimp only
            apply WP.spec_bind q_one_spec
            intro qone ⟨hqonev, hqonewf, hqonelc⟩
            apply WP.spec_bind (funding_le_q_spec eff qone heffwf hqonewf (by omega))
            intro ble1 hble1
            by_cases hle1t : ble1 = true
            · rw [if_pos hle1t]
              have heff1 : absQ eff ≤ 1 := by rw [← hqonev]; exact hble1.mp hle1t
              apply WP.spec_bind (funding_lipschitz_charge_spec order.limit raw order.least_fill order.price_tick qm
                hL_wf hrwwf hℓ_wf hpt_wf hqm_wf (by omega))
              intro ch ⟨hcwf, hclc, ⟨hch_on, hch_off⟩, hch_nn_f⟩
              apply WP.spec_bind (funding_least_fill_debit_spec drawn ch grid hdwf hcwf hwfg (by omega))
              intro one ⟨howf, holc, hov⟩
              rw [spec_ok]
              refine ⟨trivial, ⟨hrp0, hper0, hm_up, fun _ => by rw [← heffv]; exact heff1⟩, howf, by omega,
                by rw [hov]; exact rounding_apply_nonneg .up _ (add_nonneg hd_nn (hch_nn_f hraw_nn)), ?_⟩
              intro m p c hm hp_tick _ _ himp hc
              simp only [venuePerFillFee, hm_up, absRounding] at hc; cases hc
              have hlip : (absQ rp * absQ per) * ((m : ℚ) * absPosQ order.least_fill) * p ≤
                  (m : ℚ) * absQ raw + (m : ℚ) * absPosQ order.least_fill *
                    (binaryUnitOutlay .Sell (absQ full_payout) (absQ order.limit) -
                      binaryUnitOutlay .Sell (absQ full_payout) p) := by
                rw [hrwv, hq1v, heffv, hlqv]
                have heff1' : absQ rp * absQ per ≤ 1 := by rw [← heffv]; exact heff1
                have hmono := sell_notional_combined_mono (F := absQ full_payout) heff1'
                  (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hℓ_pos)) himp
                simp only [binaryUnitOutlay]; linarith
              have hinner := ceil_mul_outlay_lipschitz_charge (absQuantum grid hwfg) (absQuantum qm hqm_wf)
                .Sell hm hℓ_pos hpt_pos hp_tick himp hlip hch_on hch_off
              rw [hov, hdv, hlqv, hu_eq, hside]
              exact le_trans (SemArb.World.roundUp_mono _ hinner)
                (SemArb.World.roundUp_nat_mul_le _ m _)
            · rw [if_neg hle1t, spec_ok]
              intro h; exact hle1t (hble1.mpr (by rw [hqonev, heffv]; exact h.2.2.2.2 rfl))
        · rw [if_neg hupt, spec_ok]; intro h; exact hupt (hbup.mpr h.2.2.2.1)

/-! ### Helper lemmas for order-level schedules (`FlatTicket`, `QuadraticCumulative`, `QuadraticAccumulator`) -/

private theorem fills_length_le_sum (fills : List (ℕ × ℚ)) (h1 : ∀ f ∈ fills, 1 ≤ f.1) :
    fills.length ≤ (fills.map Prod.fst).sum := by
  induction fills with
  | nil => simp
  | cons f fs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hf := h1 f (List.mem_cons_self ..)
    have htail := ih (fun g hg => h1 g (List.mem_cons_of_mem f hg))
    omega

private theorem sum_fills_nat_le_N {fills : List (ℕ × ℚ)} {N : ℕ} {ℓ : ℚ}
    (hℓ : 0 < ℓ) (hsum : ((fills.map Prod.fst).sum : ℚ) * ℓ ≤ (N : ℚ) * ℓ) :
    ((fills.map Prod.fst).sum : ℚ) ≤ (N : ℚ) :=
  le_of_mul_le_mul_right hsum hℓ

private theorem fills_empty_of_zero_N {fills : List (ℕ × ℚ)} {ℓ : ℚ}
    (hℓ : 0 < ℓ) (h1 : ∀ f ∈ fills, 1 ≤ f.1)
    (hsum : ((fills.map Prod.fst).sum : ℚ) * ℓ ≤ 0) :
    fills = [] := by
  have hle : ((fills.map Prod.fst).sum : ℚ) ≤ 0 := by
    have : ((fills.map Prod.fst).sum : ℚ) * ℓ ≤ (0 : ℚ) * ℓ := by simpa using hsum
    exact le_of_mul_le_mul_right this hℓ
  have hnat : (fills.map Prod.fst).sum = 0 := by
    have : ((fills.map Prod.fst).sum : ℚ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    exact_mod_cast this
  have hlen := fills_length_le_sum fills h1
  have hlen0 : fills.length = 0 := by omega
  exact List.eq_nil_of_length_eq_zero hlen0

private theorem fill_principal_int_mul (side : schema.Side) {m t : ℕ} {ℓ tick F q : ℚ}
    (hp : ∃ k : ℤ, ℓ * tick = (k : ℚ) * q)
    (hF : ∃ k : ℤ, ℓ * F = (k : ℚ) * q) :
    ∃ k : ℤ, ((m : ℚ) * ℓ) * binaryUnitOutlay side F ((t : ℚ) * tick) = (k : ℚ) * q := by
  obtain ⟨ks, hks⟩ := hp
  obtain ⟨kF, hkF⟩ := hF
  cases side with
  | Buy =>
    refine ⟨(m : ℤ) * (t : ℤ) * ks, ?_⟩
    simp only [binaryUnitOutlay]
    calc ((m : ℚ) * ℓ) * ((t : ℚ) * tick)
        = (m : ℚ) * (t : ℚ) * (ℓ * tick) := by ring
      _ = (m : ℚ) * (t : ℚ) * ((ks : ℚ) * q) := by rw [hks]
      _ = (((m : ℤ) * (t : ℤ) * ks : ℤ) : ℚ) * q := by push_cast; ring
  | Sell =>
    refine ⟨(m : ℤ) * (kF - (t : ℤ) * ks), ?_⟩
    simp only [binaryUnitOutlay]
    calc ((m : ℚ) * ℓ) * (F - (t : ℚ) * tick)
        = (m : ℚ) * (ℓ * F - (t : ℚ) * (ℓ * tick)) := by ring
      _ = (m : ℚ) * ((kF : ℚ) * q - (t : ℚ) * ((ks : ℚ) * q)) := by rw [hkF, hks]
      _ = (((m : ℤ) * (kF - (t : ℤ) * ks) : ℤ) : ℚ) * q := by push_cast; ring

private theorem sum_zip_roundUp_aligned (grid : SemArb.World.Quantum)
    (side : schema.Side) (ℓ F : ℚ) (fills : List (ℕ × ℚ)) (posted : List ℚ)
    (hlen : posted.length = fills.length)
    (halign : ∀ item ∈ List.zip fills posted,
      ∃ k : ℤ, ((item.1.1 : ℚ) * ℓ) * binaryUnitOutlay side F item.1.2 + item.2 = (k : ℚ) * grid.val) :
    alignedDebitSum side ℓ F grid fills posted =
      (fills.map fun f => ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2).sum + posted.sum := by
  unfold alignedDebitSum
  induction fills generalizing posted with
  | nil =>
    cases posted with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases posted with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      obtain ⟨k, hk⟩ := halign (f, c) (List.mem_cons_self ..)
      have hr : SemArb.World.Rounding.up.apply grid
          (((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2 + c) =
            ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2 + c := by
        rw [hk, roundUp_self_of_int_mul]
      have htail := ih cs (by simpa using hlen)
        (fun x hx => halign x (List.mem_cons_of_mem (f, c) hx))
      rw [hr, htail]; ring

private theorem sum_zip_roundUp_offgrid (grid : SemArb.World.Quantum)
    (side : schema.Side) (ℓ F : ℚ) (fills : List (ℕ × ℚ)) (posted : List ℚ)
    (hlen : posted.length = fills.length) :
    alignedDebitSum side ℓ F grid fills posted ≤
      (fills.map fun f => ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2).sum + posted.sum +
        (fills.length : ℚ) * grid.val := by
  unfold alignedDebitSum
  induction fills generalizing posted with
  | nil =>
    cases posted with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases posted with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons]
      have h1 := roundUp_lt_add_quantum grid (((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2 + c)
      have h2 := ih cs (by simpa using hlen)
      have hcast : ((fs.length + 1 : ℕ) : ℚ) * grid.val =
          (fs.length : ℚ) * grid.val + grid.val := by push_cast; ring
      linarith

private theorem sum_fill_principals_le (side : schema.Side) {ℓ L F Q_ord : ℚ}
    (hℓ : 0 < ℓ) (hL0 : 0 ≤ L) (hLF : L ≤ F)
    (fills : List (ℕ × ℚ))
    (hsum : ((fills.map Prod.fst).sum : ℚ) * ℓ ≤ Q_ord)
    (himp : ∀ f ∈ fills, match side with | .Buy => f.2 ≤ L | .Sell => L ≤ f.2) :
    (fills.map fun f => ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2).sum ≤
      Q_ord * binaryUnitOutlay side F L := by
  have huL_nn : 0 ≤ binaryUnitOutlay side F L := binaryUnitOutlay_nonneg side hL0 hLF
  have h1 : (fills.map fun f => ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2).sum ≤
      (((fills.map Prod.fst).sum : ℚ) * ℓ) * binaryUnitOutlay side F L := by
    clear hsum
    induction fills with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hf := binaryUnitOutlay_mono side (F := F) (himp f (List.mem_cons_self ..))
      have hq : 0 ≤ (f.1 : ℚ) * ℓ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hℓ)
      have hhead : ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2 ≤
          ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F L := mul_le_mul_of_nonneg_left hf hq
      have htail := ih (fun g hg => himp g (List.mem_cons_of_mem f hg))
      linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right hsum huL_nn)

private theorem sum_zip_quad_combined_le (side : schema.Side) {θ ℓ L F Q_ord : ℚ}
    (hF : 0 < F) (hℓ : 0 < ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hL0 : 0 ≤ L) (hLF : L ≤ F)
    (fills : List (ℕ × ℚ)) (rates : List ℚ)
    (hlen : rates.length = fills.length)
    (hsum : ((fills.map Prod.fst).sum : ℚ) * ℓ ≤ Q_ord)
    (hfills : ∀ f ∈ fills, 0 ≤ f.2 ∧ f.2 ≤ F ∧ match side with | .Buy => f.2 ≤ L | .Sell => L ≤ f.2)
    (hrts : ∀ r ∈ rates, 0 ≤ r ∧ r ≤ θ) :
    (fills.map fun f => ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2).sum +
    quadRawSum ℓ F fills rates ≤
      Q_ord * binaryUnitOutlay side F L + quadRaw θ Q_ord L F := by
  unfold quadRawSum
  have hstep :
      (fills.map fun f => ((f.1 : ℚ) * ℓ) * binaryUnitOutlay side F f.2).sum +
      ((List.zip fills rates).map fun item =>
        quadRaw item.2 ((item.1.1 : ℚ) * ℓ) item.1.2 F).sum ≤
        (((fills.map Prod.fst).sum : ℚ) * ℓ) * binaryUnitOutlay side F L +
          quadRaw θ (((fills.map Prod.fst).sum : ℚ) * ℓ) L F := by
    clear hsum
    induction fills generalizing rates with
    | nil =>
      cases rates with
      | nil => simp [quadRaw, SemArb.World.quadraticRawFeeForPayout]
      | cons _ _ => simp at hlen
    | cons f fs ih =>
      cases rates with
      | nil => simp at hlen
      | cons r rs =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        obtain ⟨hp0, hpF, himp⟩ := hfills f (List.mem_cons_self ..)
        obtain ⟨hr0, hrle⟩ := hrts r (List.mem_cons_self ..)
        have hq : 0 ≤ (f.1 : ℚ) * ℓ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hℓ)
        have hhead := binary_quad_combined_mono side hF hr0 hrle hθ1 hq hp0 hpF hL0 hLF himp
        have htail := ih rs (by simpa using hlen)
          (fun g hg => hfills g (List.mem_cons_of_mem f hg))
          (fun r' hr' => hrts r' (List.mem_cons_of_mem r hr'))
        have hlin : quadRaw θ (((f.1 : ℚ) + ((fs.map Prod.fst).sum : ℚ)) * ℓ) L F =
            quadRaw θ ((f.1 : ℚ) * ℓ) L F + quadRaw θ (((fs.map Prod.fst).sum : ℚ) * ℓ) L F := by
          unfold quadRaw SemArb.World.quadraticRawFeeForPayout; ring
        rw [hlin]
        linarith
  have huL_nn : 0 ≤ binaryUnitOutlay side F L := binaryUnitOutlay_nonneg side hL0 hLF
  have hunit_nn : 0 ≤ binaryUnitOutlay side F L + quadRaw θ 1 L F :=
    add_nonneg huL_nn (quadRaw_nonneg hθ0 (by norm_num) hL0 hLF hF)
  have hscale :
      (((fills.map Prod.fst).sum : ℚ) * ℓ) * binaryUnitOutlay side F L +
        quadRaw θ (((fills.map Prod.fst).sum : ℚ) * ℓ) L F ≤
        Q_ord * binaryUnitOutlay side F L + quadRaw θ Q_ord L F := by
    have h1 : (((fills.map Prod.fst).sum : ℚ) * ℓ) * binaryUnitOutlay side F L +
        quadRaw θ (((fills.map Prod.fst).sum : ℚ) * ℓ) L F =
        (((fills.map Prod.fst).sum : ℚ) * ℓ) * (binaryUnitOutlay side F L + quadRaw θ 1 L F) := by
      unfold quadRaw SemArb.World.quadraticRawFeeForPayout; ring
    have h2 : Q_ord * binaryUnitOutlay side F L + quadRaw θ Q_ord L F =
        Q_ord * (binaryUnitOutlay side F L + quadRaw θ 1 L F) := by
      unfold quadRaw SemArb.World.quadraticRawFeeForPayout; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hsum hunit_nn
  exact le_trans hstep hscale

private theorem per_fill_sum_bound (s : fees.FeeSchedule) (hs : FeeScheduleWF s)
    (order : funding.OrderSpec) (hord : OrderSpecWF order) (F : ℚ)
    (grid : SemArb.World.Quantum) (N : ℕ) (one : ℚ)
    (hF : 0 < F) (hqN : absQ order.quantity = (N : ℚ) * absPosQ order.least_fill)
    (hone_nn : 0 ≤ one)
    (hatomic : ∀ (m : ℕ) (p c : ℚ),
      1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
      0 ≤ p → p ≤ F →
      (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
      venuePerFillFee s hs ((m : ℚ) * absPosQ order.least_fill) p F = some c →
      SemArb.World.Rounding.up.apply grid
        (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side F p + c) ≤ (m : ℚ) * one)
    (fills : List (ℕ × ℚ)) (hadm : AdmissibleFills order F fills)
    (charges : List ℚ)
    (hch : List.Forall₂ (fun (f : ℕ × ℚ) (c : ℚ) =>
      venuePerFillFee s hs ((f.1 : ℚ) * absPosQ order.least_fill) f.2 F = some c) fills charges) :
    alignedDebitSum order.side (absPosQ order.least_fill) F grid fills charges ≤
      (N : ℚ) * one := by
  unfold alignedDebitSum
  have hℓ_pos := absPosQ_pos order.least_fill hord.2.2.1
  have hsum_N : ((fills.map Prod.fst).sum : ℚ) ≤ (N : ℚ) :=
    sum_fills_nat_le_N hℓ_pos (by rw [← hqN]; exact hadm.1)
  have hstep :
      ((List.zip fills charges).map fun item =>
        SemArb.World.Rounding.up.apply grid
          (((item.1.1 : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side F item.1.2 + item.2)).sum ≤
        ((fills.map Prod.fst).sum : ℚ) * one := by
    have hfills := hadm.2
    clear hadm hsum_N hqN
    induction hch with
    | nil => simp
    | cons hhd htl ih =>
      rename_i f c fs cs
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Nat.cast_add]
      obtain ⟨hm, hpt, hp0, hpF, himp⟩ := hfills f (List.mem_cons_self ..)
      have h1 := hatomic f.1 f.2 c hm hpt hp0 hpF himp hhd
      have h2 := ih (fun g hg => hfills g (List.mem_cons_of_mem f hg))
      linarith
  exact le_trans hstep (mul_le_mul_of_nonneg_right hsum_N hone_nn)

/-- Complete WP specification for `funding.schedule_order_debit` across all 11 constructors:
returns `Some tot` iff `ScheduleSupported order.side s`, proves `qLimbs tot ≤ 15 * B + 8`,
establishes `VenueCashOutBounded s hs ... fills (absQ tot)` for every admissible fill prefix,
and for per-fill schedules also exposes the underlying atomic bound `one` for mixed-role composition. -/
theorem funding_schedule_order_debit_spec
    (s : fees.FeeSchedule) (hs : FeeScheduleWF s)
    (order : funding.OrderSpec) (hord : OrderSpecWF order)
    (n_fills unit_outlay full_payout : num.Q) (grid : num.PosQ) (N : ℕ)
    (hwfn : QWF n_fills) (hwfu : QWF unit_outlay) (hwff : QWF full_payout) (hwfg : PosQWF grid)
    (hN_eq : absQ n_fills = (N : ℚ))
    (hqN : absQ order.quantity = (N : ℚ) * absPosQ order.least_fill)
    (hFpos : 0 < absQ full_payout) (hL0 : 0 ≤ absQ order.limit)
    (hLF : absQ order.limit ≤ absQ full_payout)
    (hu_eq : absQ unit_outlay = binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit))
    (B : Nat) (hB : 64 * B + 128 < Usize.max)
    (hlims : qLimbs order.quantity ≤ B ∧ qLimbs order.limit ≤ B ∧
             posQLimbs order.least_fill ≤ B ∧ posQLimbs order.price_tick ≤ B ∧
             qLimbs full_payout ≤ B ∧ posQLimbs grid ≤ B ∧
             qLimbs n_fills ≤ 2 * B ∧ qLimbs unit_outlay ≤ 2 * B + 1 ∧
             feeScheduleLimbs s ≤ B ∧ tierLenOk s) :
    funding.schedule_order_debit s order n_fills unit_outlay full_payout grid ⦃ res =>
      match res with
      | .None => ¬ ScheduleSupported order.side s
      | .Some tot =>
          ScheduleSupported order.side s ∧
          QWF tot ∧ qLimbs tot ≤ 16 * B + 8 ∧ 0 ≤ absQ tot ∧
          (∀ fills : List (ℕ × ℚ),
            AdmissibleFills order (absQ full_payout) fills →
            VenueCashOutBounded s hs order.side (absPosQ order.least_fill) (absQ full_payout)
              (absQuantum grid hwfg) fills (absQ tot)) ∧
          (IsPerFillSchedule s →
            ∃ one : ℚ, 0 ≤ one ∧ absQ tot = (N : ℚ) * one ∧
              ∀ (m : ℕ) (p c : ℚ),
                1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
                0 ≤ p → p ≤ absQ full_payout →
                (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
                venuePerFillFee s hs ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) = some c →
                SemArb.World.Rounding.up.apply (absQuantum grid hwfg)
                  (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + c) ≤
                    (m : ℚ) * one) ⦄ := by
  have hq_wf : QWF order.quantity := hord.1
  have hL_wf : QWF order.limit := hord.2.1
  have hℓ_wf : PosQWF order.least_fill := hord.2.2.1
  have hpt_wf : PosQWF order.price_tick := hord.2.2.2
  have hℓ_pos : 0 < absPosQ order.least_fill := absPosQ_pos order.least_fill hℓ_wf
  have hq_nn : 0 ≤ absQ order.quantity := by rw [hqN]; exact mul_nonneg (Nat.cast_nonneg N) (le_of_lt hℓ_pos)
  have hu_nn : 0 ≤ absQ unit_outlay := by rw [hu_eq]; exact binaryUnitOutlay_nonneg order.side hL0 hLF
  obtain ⟨hq_lc, hL_lc, hℓ_lc, hpt_lc, hF_lc, hg_lc, hn_lc, hu_lc, hs_lc, htier_len⟩ := hlims
  -- Handle the 8 per-fill constructors uniformly first via a local helper:
  have hperfill_branch :
      IsPerFillSchedule s →
      (do
        let o ← funding.schedule_atomic_debit s order unit_outlay full_payout grid
        match o with
        | .None => ok (opt.Opt.None : opt.Opt num.Q)
        | .Some one => funding.worst_debit order.quantity order.least_fill one) ⦃ res =>
          match res with
          | .None => ¬ ScheduleSupported order.side s
          | .Some tot =>
              ScheduleSupported order.side s ∧ QWF tot ∧ qLimbs tot ≤ 16 * B + 8 ∧ 0 ≤ absQ tot ∧
              (∀ fills : List (ℕ × ℚ), AdmissibleFills order (absQ full_payout) fills →
                VenueCashOutBounded s hs order.side (absPosQ order.least_fill) (absQ full_payout)
                  (absQuantum grid hwfg) fills (absQ tot)) ∧
              (IsPerFillSchedule s →
                ∃ one : ℚ, 0 ≤ one ∧ absQ tot = (N : ℚ) * one ∧
                  ∀ (m : ℕ) (p c : ℚ),
                    1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
                    0 ≤ p → p ≤ absQ full_payout →
                    (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
                    venuePerFillFee s hs ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) = some c →
                    SemArb.World.Rounding.up.apply (absQuantum grid hwfg)
                      (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + c) ≤
                        (m : ℚ) * one) ⦄ := by
    intro hpf
    apply WP.spec_bind (funding_schedule_atomic_debit_spec s hs order hord unit_outlay full_payout grid
      hwfu hwff hwfg hFpos hL0 hLF hu_eq B hB
      ⟨hq_lc, hL_lc, hℓ_lc, hpt_lc, hF_lc, hg_lc, hu_lc, hs_lc, htier_len⟩)
    intro o ho
    cases o with
    | None =>
      simp only [spec_ok]; intro hsup; exact ho ⟨hpf, hsup⟩
    | Some one =>
      obtain ⟨_, hsup, howf, holc, honn, hatomic⟩ := ho
      refine spec_mono (funding_worst_debit_spec order.quantity order.least_fill one hq_wf hℓ_wf howf (by omega)) ?_
      intro res hres
      cases res with
      | None =>
        rcases hres with hlt | hnoN
        · linarith
        · exact absurd ⟨N, hqN⟩ hnoN
      | Some tot =>
        obtain ⟨_, htwf, htlc, N', hqN', htot_eq⟩ := hres
        have hN_same : N' = N := by
          have : (N' : ℚ) * absPosQ order.least_fill = (N : ℚ) * absPosQ order.least_fill :=
            hqN'.symm.trans hqN
          have : (N' : ℚ) = (N : ℚ) := mul_right_cancel₀ (ne_of_gt hℓ_pos) this
          exact_mod_cast this
        rw [hN_same] at htot_eq
        refine ⟨hsup, htwf, by omega, by rw [htot_eq]; exact mul_nonneg (Nat.cast_nonneg N) honn, ?_, ?_⟩
        · intro fills hadm
          have hvc :
              ∀ charges : List ℚ,
                List.Forall₂ (fun (f : ℕ × ℚ) (c : ℚ) =>
                  venuePerFillFee s hs ((f.1 : ℚ) * absPosQ order.least_fill) f.2 (absQ full_payout) = some c) fills charges →
                alignedDebitSum order.side (absPosQ order.least_fill) (absQ full_payout)
                  (absQuantum grid hwfg) fills charges ≤ absQ tot := by
            intro charges hch
            rw [htot_eq]
            exact per_fill_sum_bound s hs order hord (absQ full_payout) (absQuantum grid hwfg) N (absQ one)
              hFpos hqN honn hatomic fills hadm charges hch
          cases s with
          | FlatTicket _ => exact absurd hpf (by simp [IsPerFillSchedule])
          | QuadraticCumulative _ _ _ _ => exact absurd hpf (by simp [IsPerFillSchedule])
          | QuadraticAccumulator _ _ _ => exact absurd hpf (by simp [IsPerFillSchedule])
          | Composite _ _ => exact absurd hpf (by simp [IsPerFillSchedule])
          | Zero | PerContract _ _ _ | Notional _ _ _ | Quadratic _ _ _
          | MinTicketPerContract _ _ _ _ | MinTicketNotional _ _ _ _
          | TieredNotional _ _ _ | CarryFinancing _ _ _ _ => exact hvc
        · intro _
          exact ⟨absQ one, honn, htot_eq, hatomic⟩
  unfold funding.schedule_order_debit
  cases s with
  | Zero => exact hperfill_branch trivial
  | PerContract _ _ _ => exact hperfill_branch trivial
  | Notional _ _ _ => exact hperfill_branch trivial
  | Quadratic _ _ _ => exact hperfill_branch trivial
  | MinTicketPerContract _ _ _ _ => exact hperfill_branch trivial
  | MinTicketNotional _ _ _ _ => exact hperfill_branch trivial
  | TieredNotional _ _ _ => exact hperfill_branch trivial
  | CarryFinancing _ _ _ _ => exact hperfill_branch trivial
  | Composite _ _ =>
    rw [spec_ok]; intro h; exact h
  | FlatTicket fee =>
    have hfee_wf : QWF fee := hs
    have hfee_lc : qLimbs fee ≤ B := hs_lc
    apply WP.spec_bind (q_is_negative_spec fee hfee_wf)
    intro bneg hbneg
    by_cases hnegt : bneg = true
    · rw [if_pos hnegt, spec_ok]; have := hbneg.mp hnegt; intro h; simp only [ScheduleSupported] at h; linarith
    · rw [if_neg hnegt]
      have hfee0 : 0 ≤ absQ fee := by by_contra h; push_neg at h; exact hnegt (hbneg.mpr h)
      apply WP.spec_bind (q_is_zero_spec order.quantity hq_wf)
      intro bzero hbzero
      by_cases hzt : bzero = true
      · rw [if_pos hzt]
        have hq0 : absQ order.quantity = 0 := hbzero.mp hzt
        apply WP.spec_bind q_zero_spec
        intro qz ⟨hqzv, hqzwf, hqzlc⟩
        rw [spec_ok]
        refine ⟨hfee0, hqzwf, by omega, by rw [hqzv], ?_, fun h => absurd h (by simp [IsPerFillSchedule])⟩
        intro fills hadm posted hplen _ _
        have hemp : fills = [] := fills_empty_of_zero_N hℓ_pos (fun f hf => (hadm.2 f hf).1)
          (by rw [← hq0]; exact hadm.1)
        subst hemp; cases posted with | nil => simp [alignedDebitSum, hqzv] | cons _ _ => simp at hplen
      · rw [if_neg hzt]
        apply WP.spec_bind (q_mul_spec order.quantity unit_outlay hq_wf hwfu (by omega))
        intro princ ⟨hpv, hpwf, hplc⟩
        apply WP.spec_bind (posQ_to_q_spec order.least_fill hℓ_wf)
        intro lq ⟨hlqv, hlqwf, hlqlc⟩
        apply WP.spec_bind (posQ_to_q_spec order.price_tick hpt_wf)
        intro ptq ⟨hptv, hptwf, hptlc⟩
        apply WP.spec_bind (q_mul_spec lq ptq hlqwf hptwf (by omega))
        intro step ⟨hsv, hswf, hslc⟩
        apply spec_bind_on_whole_div step grid hswf hwfg (by omega)
        intro step_og hstep_og
        apply WP.spec_bind (q_mul_spec lq full_payout hlqwf hwff (by omega))
        intro pstep ⟨hpsv, hpswf, hpslc⟩
        apply spec_bind_on_whole_div pstep grid hpswf hwfg (by omega)
        intro pay_og hpay_og
        apply spec_bind_on_whole_div fee grid hfee_wf hwfg (by omega)
        intro fee_og hfee_og
        apply WP.spec_bind (funding_both_spec step_og pay_og)
        intro b2 hb2
        apply WP.spec_bind (funding_both_spec b2 fee_og)
        intro b3 hb3
        apply WP.spec_bind (funding_flat_ticket_order_slack_spec b3 n_fills grid hwfn hwfg (by omega))
        intro slack ⟨hslwf, hsllc, hslv⟩
        apply WP.spec_bind (q_add_spec princ fee hpwf hfee_wf (by omega))
        intro q5 ⟨hq5v, hq5wf, hq5lc⟩
        apply WP.spec_bind (q_add_spec q5 slack hq5wf hslwf (by omega))
        intro q6 ⟨hq6v, hq6wf, hq6lc⟩
        apply WP.spec_bind (rounding_apply_spec .Up grid q6 hwfg hq6wf (by omega))
        intro tot ⟨htv, htwf, htlc⟩
        rw [spec_ok]
        have hsl_nn : 0 ≤ absQ slack := by
          rw [hslv]; split_ifs
          · exact le_refl 0
          · rw [hN_eq]; exact mul_nonneg (Nat.cast_nonneg N) (le_of_lt (absPosQ_pos grid hwfg))
        have hq6_nn : 0 ≤ absQ q6 := by
          rw [hq6v, hq5v, hpv]; exact add_nonneg (add_nonneg (mul_nonneg hq_nn hu_nn) hfee0) hsl_nn
        refine ⟨hfee0, htwf, by omega, by rw [htv]; exact rounding_apply_nonneg .up _ hq6_nn, ?_,
          fun h => absurd h (by simp [IsPerFillSchedule])⟩
        intro fills hadm posted hplen hpmem hpsum
        have hprinc_le : (fills.map fun f => ((f.1 : ℚ) * absPosQ order.least_fill) *
            binaryUnitOutlay order.side (absQ full_payout) f.2).sum ≤ absQ princ := by
          rw [hpv, hu_eq]
          exact sum_fill_principals_le order.side hℓ_pos hL0 hLF fills hadm.1
            (fun f hf => (hadm.2 f hf).2.2.2.2)
        have hfee_le : posted.sum ≤ absQ fee := by
          cases fills with
          | nil => cases posted with | nil => simpa using hfee0 | cons _ _ => simp at hplen
          | cons _ _ => simpa using hpsum
        have htot_ge : absQ q6 ≤ absQ tot := by
          rw [htv]; exact SemArb.World.Rounding.up_covers (absQuantum grid hwfg) (absQ q6)
        by_cases hb3t : b3 = true
        · have hall_g : step_og = true ∧ pay_og = true ∧ fee_og = true := by
            rw [hb3, Bool.and_eq_true_iff, hb2, Bool.and_eq_true_iff] at hb3t
            exact ⟨hb3t.1.1, hb3t.1.2, hb3t.2⟩
          have hst_m : ∃ k : ℤ, absPosQ order.least_fill * absPosQ order.price_tick = (k : ℚ) * absPosQ grid := by
            simpa [hsv, hlqv, hptv] using hstep_og.mp hall_g.1
          have hpa_m : ∃ k : ℤ, absPosQ order.least_fill * absQ full_payout = (k : ℚ) * absPosQ grid := by
            simpa [hpsv, hlqv] using hpay_og.mp hall_g.2.1
          have hfe_m : ∃ k : ℤ, absQ fee = (k : ℚ) * absPosQ grid := hfee_og.mp hall_g.2.2
          have hal_eq := sum_zip_roundUp_aligned (absQuantum grid hwfg) order.side
            (absPosQ order.least_fill) (absQ full_payout) fills posted hplen (by
              intro item hmem
              have hf_mem := (List.of_mem_zip hmem).1
              have hc_mem := (List.of_mem_zip hmem).2
              obtain ⟨_, ⟨t, ht⟩, _, _, _⟩ := hadm.2 item.1 hf_mem
              obtain ⟨kp, hkp⟩ := fill_principal_int_mul order.side (m := item.1.1) (t := t) hst_m hpa_m
              rw [← ht] at hkp
              rcases hpmem item.2 hc_mem with hc0 | hcf
              · exact ⟨kp, by rw [hc0, add_zero]; exact hkp⟩
              · obtain ⟨kf, hkf⟩ := hfe_m
                exact ⟨kp + kf, by dsimp only [absQuantum]; rw [hcf, hkp, hkf]; push_cast; ring⟩)
          rw [hal_eq]
          have hsl0 : absQ slack = 0 := by rw [hslv, if_pos hb3t]
          linarith [hq6v, hq5v]
        · have hoff := sum_zip_roundUp_offgrid (absQuantum grid hwfg) order.side
            (absPosQ order.least_fill) (absQ full_payout) fills posted hplen
          have hlen_N : (fills.length : ℚ) ≤ (N : ℚ) := by
            have h1 : (fills.length : ℚ) ≤ ((fills.map Prod.fst).sum : ℚ) := by
              exact_mod_cast fills_length_le_sum fills (fun f hf => (hadm.2 f hf).1)
            exact le_trans h1 (sum_fills_nat_le_N hℓ_pos (by rw [← hqN]; exact hadm.1))
          have hsl_eq : absQ slack = (N : ℚ) * absPosQ grid := by
            rw [hslv, if_neg hb3t, hN_eq]
          have hng : (fills.length : ℚ) * (absQuantum grid hwfg).val ≤ absQ slack := by
            rw [hsl_eq]; exact mul_le_mul_of_nonneg_right hlen_N (le_of_lt (absPosQ_pos grid hwfg))
          linarith [hq6v, hq5v]
  | QuadraticCumulative rate mode qm reb =>
    obtain ⟨hr_wf, hqm_wf, hreb_wf⟩ := hs
    have hr_lc : qLimbs rate ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hs_lc)
    have hqm_lc : posQLimbs qm ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hs_lc)
    have hreb_lc : qLimbs reb ≤ B := le_trans (le_max_right _ _) hs_lc
    apply WP.spec_bind (q_is_negative_spec reb hreb_wf)
    intro bneg hbneg
    by_cases hnegt : bneg = true
    · rw [if_pos hnegt, spec_ok]; have := hbneg.mp hnegt; intro h; simp only [ScheduleSupported] at h; linarith
    · rw [if_neg hnegt]
      have hreb0 : 0 ≤ absQ reb := by by_contra h; push_neg at h; exact hnegt (hbneg.mpr h)
      apply WP.spec_bind q_one_spec
      intro qone ⟨hqonev, hqonewf, hqonelc⟩
      apply WP.spec_bind (funding_le_q_spec reb qone hreb_wf hqonewf (by omega))
      intro ble1 hble1
      by_cases hle1t : ble1 = true
      · rw [if_pos hle1t]
        have hreb1 : absQ reb ≤ 1 := by rw [← hqonev]; exact hble1.mp hle1t
        apply WP.spec_bind (fees_raw_quadratic_fee_spec rate order.quantity order.limit full_payout
          hr_wf hq_wf hL_wf hwff (by omega))
        intro oraw horaw
        cases oraw with
        | None =>
          rw [spec_ok]; intro h
          exact horaw ⟨h.1, h.2.1, hq_nn, hL0, hLF, hFpos⟩
        | Some raw =>
          obtain ⟨hr0, hr1, _, _, _, _, hrwwf, hrwlc, hrwv⟩ := horaw
          have hraw_nn : 0 ≤ absQ raw := by rw [hrwv]; exact quadRaw_nonneg hr0 hq_nn hL0 hLF hFpos
          apply WP.spec_bind (q_mul_spec order.quantity unit_outlay hq_wf hwfu (by omega))
          intro princ ⟨hpv, hpwf, hplc⟩
          apply WP.spec_bind (posQ_to_q_spec order.least_fill hℓ_wf)
          intro lq ⟨hlqv, hlqwf, hlqlc⟩
          apply WP.spec_bind (posQ_to_q_spec order.price_tick hpt_wf)
          intro ptq ⟨hptv, hptwf, hptlc⟩
          apply WP.spec_bind (q_mul_spec lq ptq hlqwf hptwf (by omega))
          intro step ⟨hsv, hswf, hslc⟩
          apply spec_bind_on_whole_div step grid hswf hwfg (by omega)
          intro step_og hstep_og
          apply WP.spec_bind (q_mul_spec lq full_payout hlqwf hwff (by omega))
          intro pstep ⟨hpsv, hpswf, hpslc⟩
          apply spec_bind_on_whole_div pstep grid hpswf hwfg (by omega)
          intro pay_og hpay_og
          apply WP.spec_bind (posQ_to_q_spec qm hqm_wf)
          intro qmq ⟨hqmv, hqmwf, hqmlc⟩
          apply spec_bind_on_whole_div qmq grid hqmwf hwfg (by omega)
          intro qm_og hqm_og
          apply WP.spec_bind (funding_both_spec step_og pay_og)
          intro b2 hb2
          apply WP.spec_bind (funding_both_spec b2 qm_og)
          intro b3 hb3
          apply WP.spec_bind (funding_cumulative_order_slack_spec b3 n_fills mode qm grid hwfn hqm_wf hwfg (by omega))
          intro slack ⟨hslwf, hsllc, hslv⟩
          apply WP.spec_bind (q_add_spec princ raw hpwf hrwwf (by omega))
          intro q7 ⟨hq7v, hq7wf, hq7lc⟩
          apply WP.spec_bind (q_add_spec q7 slack hq7wf hslwf (by omega))
          intro q8 ⟨hq8v, hq8wf, hq8lc⟩
          apply WP.spec_bind (rounding_apply_spec .Up grid q8 hwfg hq8wf (by omega))
          intro tot ⟨htv, htwf, htlc⟩
          rw [spec_ok]
          have hrsl_nn : 0 ≤ roundingSlack (absRounding mode) (absQuantum qm hqm_wf) := by
            cases mode <;> simp only [absRounding, roundingSlack, absQuantum]
            · exact le_refl 0
            · exact le_of_lt (absPosQ_pos qm hqm_wf)
            · exact div_nonneg (le_of_lt (absPosQ_pos qm hqm_wf)) (by norm_num)
            · exact div_nonneg (le_of_lt (absPosQ_pos qm hqm_wf)) (by norm_num)
          have hsl_nn : 0 ≤ absQ slack := by
            rw [hslv]; split_ifs
            · exact hrsl_nn
            · rw [hN_eq]; exact add_nonneg hrsl_nn (mul_nonneg (Nat.cast_nonneg N) (le_of_lt (absPosQ_pos grid hwfg)))
          have hq8_nn : 0 ≤ absQ q8 := by
            rw [hq8v, hq7v, hpv]; exact add_nonneg (add_nonneg (mul_nonneg hq_nn hu_nn) hraw_nn) hsl_nn
          refine ⟨⟨hr0, hr1, hreb0, hreb1⟩, htwf, by omega,
            by rw [htv]; exact rounding_apply_nonneg .up _ hq8_nn, ?_,
            fun h => absurd h (by simp [IsPerFillSchedule])⟩
          intro fills hadm rates posted hrlen hplen hrts hpmem hcap_post
          have hcomb := sum_zip_quad_combined_le order.side hFpos hℓ_pos hr0 hr1 hL0 hLF fills rates
            hrlen hadm.1 (fun f hf => ⟨(hadm.2 f hf).2.2.1, (hadm.2 f hf).2.2.2.1, (hadm.2 f hf).2.2.2.2⟩) hrts
          have hpost_le : posted.sum ≤
              quadRawSum (absPosQ order.least_fill) (absQ full_payout) fills rates +
              roundingSlack (absRounding mode) (absQuantum qm hqm_wf) :=
            le_trans hcap_post (rounding_apply_le_add_slack (absRounding mode) (absQuantum qm hqm_wf) _)
          have htot_ge : absQ q8 ≤ absQ tot := by
            rw [htv]; exact SemArb.World.Rounding.up_covers (absQuantum grid hwfg) (absQ q8)
          by_cases hb3t : b3 = true
          · have hall_g : step_og = true ∧ pay_og = true ∧ qm_og = true := by
              rw [hb3, Bool.and_eq_true_iff, hb2, Bool.and_eq_true_iff] at hb3t
              exact ⟨hb3t.1.1, hb3t.1.2, hb3t.2⟩
            have hst_m : ∃ k : ℤ, absPosQ order.least_fill * absPosQ order.price_tick = (k : ℚ) * absPosQ grid := by
              simpa [hsv, hlqv, hptv] using hstep_og.mp hall_g.1
            have hpa_m : ∃ k : ℤ, absPosQ order.least_fill * absQ full_payout = (k : ℚ) * absPosQ grid := by
              simpa [hpsv, hlqv] using hpay_og.mp hall_g.2.1
            have hqm_m : ∃ k : ℤ, absPosQ qm = (k : ℚ) * absPosQ grid := by
              simpa [hqmv] using hqm_og.mp hall_g.2.2
            have hal_eq := sum_zip_roundUp_aligned (absQuantum grid hwfg) order.side
              (absPosQ order.least_fill) (absQ full_payout) fills posted hplen (by
                intro item hmem
                have hf_mem := (List.of_mem_zip hmem).1
                have hc_mem := (List.of_mem_zip hmem).2
                obtain ⟨_, ⟨t, ht⟩, _, _, _⟩ := hadm.2 item.1 hf_mem
                obtain ⟨kp, hkp⟩ := fill_principal_int_mul order.side (m := item.1.1) (t := t) hst_m hpa_m
                rw [← ht] at hkp
                obtain ⟨kc, hkc⟩ := hpmem item.2 hc_mem
                obtain ⟨kqm, hkqm⟩ := hqm_m
                exact ⟨kp + kc * kqm, by dsimp only [absQuantum]; rw [hkp, hkc, hkqm]; push_cast; ring⟩)
            rw [hal_eq]
            have hsl_eq : absQ slack = roundingSlack (absRounding mode) (absQuantum qm hqm_wf) := by
              rw [hslv, if_pos hb3t]
            have hpr_eq : absQ princ + absQ raw =
                absQ order.quantity * binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit) +
                  quadRaw (absQ rate) (absQ order.quantity) (absQ order.limit) (absQ full_payout) := by
              rw [hpv, hu_eq, hrwv]
            linarith [hq8v, hq7v, hpr_eq]
          · have hoff := sum_zip_roundUp_offgrid (absQuantum grid hwfg) order.side
              (absPosQ order.least_fill) (absQ full_payout) fills posted hplen
            have hlen_N : (fills.length : ℚ) ≤ (N : ℚ) := by
              have h1 : (fills.length : ℚ) ≤ ((fills.map Prod.fst).sum : ℚ) := by
                exact_mod_cast fills_length_le_sum fills (fun f hf => (hadm.2 f hf).1)
              exact le_trans h1 (sum_fills_nat_le_N hℓ_pos (by rw [← hqN]; exact hadm.1))
            have hsl_eq : absQ slack = roundingSlack (absRounding mode) (absQuantum qm hqm_wf) +
                (N : ℚ) * absPosQ grid := by rw [hslv, if_neg hb3t, hN_eq]
            have hng : (fills.length : ℚ) * (absQuantum grid hwfg).val ≤ (N : ℚ) * absPosQ grid :=
              mul_le_mul_of_nonneg_right hlen_N (le_of_lt (absPosQ_pos grid hwfg))
            have hpr_eq : absQ princ + absQ raw =
                absQ order.quantity * binaryUnitOutlay order.side (absQ full_payout) (absQ order.limit) +
                  quadRaw (absQ rate) (absQ order.quantity) (absQ order.limit) (absQ full_payout) := by
              rw [hpv, hu_eq, hrwv]
            linarith [hq8v, hq7v, hpr_eq]
      · rw [if_neg hle1t, spec_ok]; intro h; exact hle1t (hble1.mpr (by rw [hqonev]; exact h.2.2.2))
  | QuadraticAccumulator rate tq bp =>
    obtain ⟨hr_wf, htq_wf, hbp_wf⟩ := hs
    have hr_lc : qLimbs rate ≤ B := le_trans (le_max_left _ _) hs_lc
    have htq_lc : posQLimbs tq ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs_lc)
    have hbp_lc : posQLimbs bp ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs_lc)
    apply WP.spec_bind (fees_raw_quadratic_fee_spec rate order.quantity order.limit full_payout
      hr_wf hq_wf hL_wf hwff (by omega))
    intro oraw horaw
    cases oraw with
    | None =>
      rw [spec_ok]; intro h; exact horaw ⟨h.1, h.2, hq_nn, hL0, hLF, hFpos⟩
    | Some raw =>
      obtain ⟨hr0, hr1, _, _, _, _, hrwwf, hrwlc, hrwv⟩ := horaw
      have hraw_nn : 0 ≤ absQ raw := by rw [hrwv]; exact quadRaw_nonneg hr0 hq_nn hL0 hLF hFpos
      apply WP.spec_bind (q_mul_spec order.quantity unit_outlay hq_wf hwfu (by omega))
      intro princ ⟨hpv, hpwf, hplc⟩
      apply WP.spec_bind (posQ_to_q_spec order.least_fill hℓ_wf)
      intro lq ⟨hlqv, hlqwf, hlqlc⟩
      apply WP.spec_bind (posQ_to_q_spec order.price_tick hpt_wf)
      intro ptq ⟨hptv, hptwf, hptlc⟩
      apply WP.spec_bind (q_mul_spec lq ptq hlqwf hptwf (by omega))
      intro step ⟨hsv, hswf, hslc⟩
      apply spec_bind_on_whole_div step bp hswf hbp_wf (by omega)
      intro step_op hstep_op
      apply WP.spec_bind (q_mul_spec lq full_payout hlqwf hwff (by omega))
      intro pstep ⟨hpsv, hpswf, hpslc⟩
      apply spec_bind_on_whole_div pstep bp hpswf hbp_wf (by omega)
      intro pay_op hpay_op
      apply WP.spec_bind (funding_both_spec step_op pay_op)
      intro b_al hb_al
      apply WP.spec_bind (funding_accumulator_slack_spec b_al n_fills tq bp hwfn htq_wf hbp_wf (by omega))
      intro slack ⟨hslwf, hsllc, hslv⟩
      apply WP.spec_bind (q_add_spec princ raw hpwf hrwwf (by omega))
      intro q4 ⟨hq4v, hq4wf, hq4lc⟩
      apply WP.spec_bind (q_add_spec q4 slack hq4wf hslwf (by omega))
      intro q5 ⟨hq5v, hq5wf, hq5lc⟩
      apply WP.spec_bind (rounding_apply_spec .Up grid q5 hwfg hq5wf (by omega))
      intro tot ⟨htv, htwf, htlc⟩
      rw [spec_ok]
      have htq_pos := absPosQ_pos tq htq_wf
      have hbp_pos := absPosQ_pos bp hbp_wf
      have hsl_nn : 0 ≤ absQ slack := by
        rw [hslv, hN_eq]; split_ifs
        · exact add_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_of_lt htq_pos)) (le_of_lt hbp_pos)
        · exact mul_nonneg (Nat.cast_nonneg N) (add_nonneg (le_of_lt htq_pos) (le_of_lt hbp_pos))
      have hq5_nn : 0 ≤ absQ q5 := by
        rw [hq5v, hq4v, hpv]; exact add_nonneg (add_nonneg (mul_nonneg hq_nn hu_nn) hraw_nn) hsl_nn
      refine ⟨⟨hr0, hr1⟩, htwf, by omega,
        by rw [htv]; exact rounding_apply_nonneg .up _ hq5_nn, ?_,
        fun h => absurd h (by simp [IsPerFillSchedule])⟩
      intro fills hadm rates revs hrlen hrvlen hrts hrevs
      set items := List.zip (List.zip fills rates) revs
      let revFn : ((ℕ × ℚ) × ℚ) × ℚ → ℚ := fun item => item.2
      let rawFn : ((ℕ × ℚ) × ℚ) × ℚ → ℚ := fun item =>
        quadRaw item.1.2 ((item.1.1.1 : ℚ) * absPosQ order.least_fill) item.1.1.2 (absQ full_payout)
      let refFn : ((ℕ × ℚ) × ℚ) × ℚ → ℚ := fun item =>
        ((item.1.1.1 : ℚ) * absPosQ order.least_fill) *
          binaryUnitOutlay order.side (absQ full_payout) item.1.1.2
      have hitems_len : items.length = fills.length := by
        simp [items, List.length_zip, hrlen, hrvlen]
      have hitem_raw_rev : ∀ item ∈ items, 0 ≤ rawFn item ∧ -refFn item ≤ revFn item := by
        intro item hmem
        have hfr_mem := (List.of_mem_zip hmem).1
        have hf_mem := (List.of_mem_zip hfr_mem).1
        have hr_mem := (List.of_mem_zip hfr_mem).2
        obtain ⟨_, _, hp0, hpF, _⟩ := hadm.2 item.1.1 hf_mem
        have hraw_nn' : 0 ≤ rawFn item :=
          quadRaw_nonneg (hrts item.1.2 hr_mem).1
            (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hℓ_pos)) hp0 hpF hFpos
        have hpair : (item.1.1, item.2) ∈ List.zip fills revs := by
          obtain ⟨k, hk1, hk2⟩ := List.mem_iff_getElem.mp hmem
          have hk_f : k < fills.length := by simp [items, List.length_zip, hrlen, hrvlen] at hk1; exact hk1
          have hk_r : k < revs.length := by omega
          rw [List.mem_iff_getElem]
          refine ⟨k, by simp [List.length_zip, hk_f, hk_r], ?_⟩
          simp only [items, List.getElem_zip] at hk2 ⊢
          rw [← hk2]
        exact ⟨hraw_nn', hrevs (item.1.1, item.2) hpair⟩
      have hsum_d_raw : (items.map fun item => refFn item + rawFn item).sum ≤ absQ princ + absQ raw := by
        have hsplit : ∀ (fs : List (ℕ × ℚ)) (rs vs : List ℚ),
            rs.length = fs.length → vs.length = fs.length →
            ((List.zip (List.zip fs rs) vs).map fun item => refFn item + rawFn item).sum =
            (fs.map fun f => ((f.1 : ℚ) * absPosQ order.least_fill) *
              binaryUnitOutlay order.side (absQ full_payout) f.2).sum +
            quadRawSum (absPosQ order.least_fill) (absQ full_payout) fs rs := by
          intro fs
          unfold quadRawSum
          induction fs with
          | nil => intro rs vs hrs hvs; cases rs <;> cases vs <;> simp at hrs hvs ⊢
          | cons f fs ih =>
            intro rs vs hrs hvs
            cases rs with
            | nil => simp at hrs
            | cons r rs =>
              cases vs with
              | nil => simp at hvs
              | cons v vs =>
                simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, refFn, rawFn]
                have htail := ih rs vs (by simpa using hrs) (by simpa using hvs)
                linarith
        rw [show items = List.zip (List.zip fills rates) revs from rfl, hsplit fills rates revs hrlen hrvlen,
          hpv, hu_eq, hrwv]
        exact sum_zip_quad_combined_le order.side hFpos hℓ_pos hr0 hr1 hL0 hLF fills rates
          hrlen hadm.1 (fun f hf => ⟨(hadm.2 f hf).2.2.1, (hadm.2 f hf).2.2.2.1, (hadm.2 f hf).2.2.2.2⟩) hrts
      have hlen_N : (items.length : ℚ) ≤ (N : ℚ) := by
        rw [hitems_len]
        have h1 : (fills.length : ℚ) ≤ ((fills.map Prod.fst).sum : ℚ) := by
          exact_mod_cast fills_length_le_sum fills (fun f hf => (hadm.2 f hf).1)
        exact le_trans h1 (sum_fills_nat_le_N hℓ_pos (by rw [← hqN]; exact hadm.1))
      have htot_ge : absQ q5 ≤ absQ tot := by
        rw [htv]; exact SemArb.World.Rounding.up_covers (absQuantum grid hwfg) (absQ q5)
      change (SemArb.World.FeeAccumulator.run (absQuantum tq htq_wf) (absQuantum bp hbp_wf)
        (items.map fun item => (revFn item, rawFn item))).2 ≤ absQ tot
      by_cases hbal : b_al = true
      · have hall_p : step_op = true ∧ pay_op = true := by
          rw [hb_al, Bool.and_eq_true_iff] at hbal; exact hbal
        have hst_m : ∃ k : ℤ, absPosQ order.least_fill * absPosQ order.price_tick = (k : ℚ) * absPosQ bp := by
          simpa [hsv, hlqv, hptv] using hstep_op.mp hall_p.1
        have hpa_m : ∃ k : ℤ, absPosQ order.least_fill * absQ full_payout = (k : ℚ) * absPosQ bp := by
          simpa [hpsv, hlqv] using hpay_op.mp hall_p.2
        have hkal := SemArb.World.FeeAccumulator.run_debit_le_with_rounding_slack
          (absQuantum tq htq_wf) (absQuantum bp hbp_wf) revFn rawFn refFn items (by
            intro item hmem
            obtain ⟨hr_nn, hrv_le⟩ := hitem_raw_rev item hmem
            have hf_mem := (List.of_mem_zip (List.of_mem_zip hmem).1).1
            obtain ⟨_, ⟨tk, htk⟩, _, _, _⟩ := hadm.2 item.1.1 hf_mem
            obtain ⟨k, hk⟩ := fill_principal_int_mul order.side (m := item.1.1.1) (t := tk) hst_m hpa_m
            rw [← htk] at hk
            exact ⟨hr_nn, hrv_le, ⟨k, hk⟩⟩)
        have hkal' : (SemArb.World.FeeAccumulator.run (absQuantum tq htq_wf) (absQuantum bp hbp_wf)
            (items.map fun item => (revFn item, rawFn item))).2 ≤
            (items.map fun item => refFn item + rawFn item).sum +
              (items.length : ℚ) * absPosQ tq + absPosQ bp := hkal
        have hsl_eq : absQ slack = (N : ℚ) * absPosQ tq + absPosQ bp := by
          rw [hslv, if_pos hbal, hN_eq]
        have hntq : (items.length : ℚ) * absPosQ tq ≤ (N : ℚ) * absPosQ tq :=
          mul_le_mul_of_nonneg_right hlen_N (le_of_lt htq_pos)
        linarith [hq5v, hq4v, htot_ge, hsum_d_raw, hsl_eq, hntq, hkal']
      · have hkal := SemArb.World.FeeAccumulator.run_debit_le_grid_free
          (absQuantum tq htq_wf) (absQuantum bp hbp_wf) revFn rawFn refFn items hitem_raw_rev
        have hkal' : (SemArb.World.FeeAccumulator.run (absQuantum tq htq_wf) (absQuantum bp hbp_wf)
            (items.map fun item => (revFn item, rawFn item))).2 ≤
            (items.map fun item => refFn item + rawFn item).sum +
              (items.length : ℚ) * (absPosQ tq + absPosQ bp) := hkal
        have hsl_eq : absQ slack = (N : ℚ) * (absPosQ tq + absPosQ bp) := by
          rw [hslv, if_neg hbal, hN_eq]
        have hn_tb : (items.length : ℚ) * (absPosQ tq + absPosQ bp) ≤
            (N : ℚ) * (absPosQ tq + absPosQ bp) :=
          mul_le_mul_of_nonneg_right hlen_N (add_nonneg (le_of_lt htq_pos) (le_of_lt hbp_pos))
        linarith [hq5v, hq4v, htot_ge, hsum_d_raw, hsl_eq, hn_tb, hkal']

/-- Master specification for `funding.role_debit` combining soundness, positive admission,
and mixed per-fill schedule bounds in a single loop induction. -/
private theorem funding_role_debit_spec
    (order : funding.OrderSpec) (full_payout : num.Q)
    (schedules : Slice fees.FeeSchedule) (grid : num.PosQ)
    (hord : OrderSpecWF order) (hfp : QWF full_payout)
    (hscheds : ∀ s ∈ schedules.val, FeeScheduleWF s) (hgrid : PosQWF grid)
    (hcap : OrderDebitLimbsOk order full_payout schedules grid) :
    funding.role_debit order full_payout schedules grid ⦃ res =>
      match res with
      | .None => ¬ OrderSupported order full_payout schedules
      | .Some bound =>
          OrderSupported order full_payout schedules ∧
          QWF bound ∧ 4 * qLimbs bound < Usize.max ∧
          (∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val) (fills : List (ℕ × ℚ)),
            AdmissibleFills order (absQ full_payout) fills →
            VenueCashOutBounded s (hscheds s hs) order.side
              (absPosQ order.least_fill) (absQ full_payout)
              (absQuantum grid hgrid) fills (absQ bound)) ∧
          (∃ N : ℕ, absQ order.quantity = (N : ℚ) * absPosQ order.least_fill ∧
            ∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val),
              IsPerFillSchedule s →
              ∃ one : ℚ, 0 ≤ one ∧ (N : ℚ) * one ≤ absQ bound ∧
                ∀ (m : ℕ) (p c : ℚ),
                  1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
                  0 ≤ p → p ≤ absQ full_payout →
                  (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
                  venuePerFillFee s (hscheds s hs) ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) = some c →
                  SemArb.World.Rounding.up.apply (absQuantum grid hgrid)
                    (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + c) ≤
                      (m : ℚ) * one) ⦄ := by
  obtain ⟨B, hB, hslen, hq_lc, hL_lc, hℓ_lc, hpt_lc, hF_lc, hg_lc, hs_lims⟩ := hcap
  unfold funding.role_debit
  by_cases hemp_l : schedules.val = []
  · have hemp : core.slice.Slice.is_empty schedules = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hemp_l]
    rw [hemp]
    simp only [ok_bind, ↓reduceIte, spec_ok, OrderSupported, hemp_l, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true]
  · have hne : core.slice.Slice.is_empty schedules = ok false := by
      have hlen_pos : schedules.val.length ≠ 0 := by intro h; exact hemp_l (List.eq_nil_of_length_eq_zero h)
      simp [core.slice.Slice.is_empty, Slice.length, hlen_pos]
    rw [hne]
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (funding_least_fills_spec order.quantity order.least_fill hord.1 hord.2.2.1 (by omega))
    intro onf honf
    cases onf with
    | None =>
      rw [spec_ok]; intro hsup; exact honf hsup.2.2.2.2.1
    | Some n_fills =>
      obtain ⟨hnwf, hnlc, N, hN_eq, hqN⟩ := honf
      apply WP.spec_bind (funding_binary_unit_outlay_spec order.side order.limit full_payout hord.2.1 hfp (by omega))
      intro ou hou
      cases ou with
      | None =>
        rw [spec_ok]; intro hsup; exact hou ⟨hsup.2.1, hsup.2.2.1, hsup.2.2.2.1⟩
      | Some unit_outlay =>
        obtain ⟨hFpos, hL0, hLF, huwf, hulc, hu_eq⟩ := hou
        apply WP.spec_bind q_zero_spec
        intro q0 ⟨hq0v, hq0wf, hq0lc⟩
        unfold funding.role_debit_loop
        have hloop :
            loop (fun (wt, i) => funding.role_debit_loop.body order.side order.quantity
              order.limit order.least_fill order.price_tick full_payout schedules grid n_fills unit_outlay wt i)
              (.Some q0, 0#usize) ⦃ res =>
                match res with
                | .None => ¬ (∀ s ∈ schedules.val, ScheduleSupported order.side s)
                | .Some bound =>
                    (∀ s ∈ schedules.val, ScheduleSupported order.side s) ∧
                    QWF bound ∧ 4 * qLimbs bound < Usize.max ∧
                    (∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val) (fills : List (ℕ × ℚ)),
                      AdmissibleFills order (absQ full_payout) fills →
                      VenueCashOutBounded s (hscheds s hs) order.side
                        (absPosQ order.least_fill) (absQ full_payout)
                        (absQuantum grid hgrid) fills (absQ bound)) ∧
                    (∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val),
                      IsPerFillSchedule s →
                      ∃ one : ℚ, 0 ≤ one ∧ (N : ℚ) * one ≤ absQ bound ∧
                        ∀ (m : ℕ) (p c : ℚ),
                          1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
                          0 ≤ p → p ≤ absQ full_payout →
                          (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
                          venuePerFillFee s (hscheds s hs) ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) = some c →
                          SemArb.World.Rounding.up.apply (absQuantum grid hgrid)
                            (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + c) ≤
                              (m : ℚ) * one) ⦄ := by
          apply loop.spec_decr_nat
            (measure := fun st : opt.Opt num.Q × Std.Usize => schedules.val.length - st.2.val)
            (inv := fun st : opt.Opt num.Q × Std.Usize =>
              let wt := st.1; let i := st.2
              i.val ≤ schedules.val.length ∧
              match wt with
              | .None => ¬ (∀ s ∈ schedules.val.take i.val, ScheduleSupported order.side s)
              | .Some acc =>
                  QWF acc ∧ qLimbs acc ≤ 16 * B + 8 ∧
                  (∀ s ∈ schedules.val.take i.val, ScheduleSupported order.side s) ∧
                  (∀ (j : Nat) (hj : j < i.val) (hjlen : j < schedules.val.length),
                    let s := schedules.val[j]'hjlen
                    let hs := hscheds s (List.getElem_mem hjlen)
                    (∀ fills, AdmissibleFills order (absQ full_payout) fills →
                      VenueCashOutBounded s hs order.side (absPosQ order.least_fill) (absQ full_payout)
                        (absQuantum grid hgrid) fills (absQ acc)) ∧
                    (IsPerFillSchedule s →
                      ∃ one : ℚ, 0 ≤ one ∧ (N : ℚ) * one ≤ absQ acc ∧
                        ∀ (m : ℕ) (p c : ℚ),
                          1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
                          0 ≤ p → p ≤ absQ full_payout →
                          (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
                          venuePerFillFee s hs ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) = some c →
                          SemArb.World.Rounding.up.apply (absQuantum grid hgrid)
                            (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + c) ≤
                              (m : ℚ) * one)))
          · rintro ⟨wt, i⟩ ⟨hile, hinv⟩
            dsimp only at *
            unfold funding.role_debit_loop.body
            by_cases hlt : i < Slice.len schedules
            · rw [if_pos hlt]
              have hilt : i.val < schedules.val.length := by simpa [Slice.len] using hlt
              have hidx : Slice.index_usize schedules i = ok (schedules.val[i.val]'hilt) :=
                eq_ok_of_spec_eq (Slice.index_usize_spec schedules i (by simpa [Slice.length] using hilt))
              rw [hidx]
              simp only [ok_bind]
              set fs := schedules.val[i.val]'hilt
              have hfs_mem : fs ∈ schedules.val := List.getElem_mem hilt
              have hfs_wf : FeeScheduleWF fs := hscheds fs hfs_mem
              have hfs_lim := hs_lims fs hfs_mem
              have hord_eq : funding.OrderSpec.mk order.side order.quantity order.limit
                  order.least_fill order.price_tick = order := rfl
              rw [hord_eq]
              apply WP.spec_bind (funding_schedule_order_debit_spec fs hfs_wf order hord n_fills
                unit_outlay full_payout grid N hnwf huwf hfp hgrid hN_eq hqN hFpos hL0 hLF hu_eq B hB
                ⟨hq_lc, hL_lc, hℓ_lc, hpt_lc, hF_lc, hg_lc, by omega, by omega, hfs_lim.1, hfs_lim.2⟩)
              intro item hitem
              have hwfa : optQWF wt := by
                cases wt with | None => trivial | Some _ => exact hinv.1
              have hwfn_it : optQWF item := by
                cases item with | None => trivial | Some _ => exact hitem.2.1
              have hcap_m : optPairCap wt item := by
                cases wt with
                | None => trivial
                | Some _ =>
                  cases item with
                  | None => trivial
                  | Some _ => dsimp only [optPairCap]; have := hinv.2.1; have := hitem.2.2.1; omega
              apply WP.spec_bind (funding_merge_debit_spec wt item (decide (i = 0#usize)) hwfa hwfn_it hcap_m)
              intro wt1 hwt1
              apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
              intro i2 hi2
              have hi2v : i2.val = i.val + 1 := by simpa using hi2
              rw [spec_ok]
              refine ⟨⟨by rw [hi2v]; omega, ?_⟩, by rw [hi2v]; omega⟩
              cases item with
              | None =>
                rw [hwt1]
                intro hall
                exact hitem (hall fs (by
                  rw [hi2v, List.take_succ_eq_append_getElem hilt]
                  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)))
              | Some tot =>
                obtain ⟨hsup_fs, htwf, htlc, _, hvc_fs, hpf_fs⟩ := hitem
                by_cases hi0 : i = 0#usize
                · have hi0v : i.val = 0 := by rw [hi0]; rfl
                  simp only [hi0, decide_true, ↓reduceIte] at hwt1
                  rw [hwt1]
                  refine ⟨htwf, htlc, ?_, ?_⟩
                  · intro s hs_t
                    have htake0 : schedules.val.take i2.val = [fs] := by
                      rw [hi2v, List.take_succ_eq_append_getElem hilt]
                      have htk : schedules.val.take i.val = [] := by rw [hi0v]; rfl
                      rw [htk, List.nil_append]
                    rw [htake0, List.mem_singleton] at hs_t
                    subst hs_t; exact hsup_fs
                  · intro j hj hjlen
                    have hj0 : j = 0 := by rw [hi2v, hi0v] at hj; omega
                    subst hj0
                    have heq_fs : schedules.val[0]'hjlen = fs := by
                      dsimp only [fs]; congr 1; exact hi0v.symm
                    exact ⟨fun fills hadm => by
                        have h := hvc_fs fills hadm
                        simpa [fs, hi0v] using h,
                      fun hpf => by
                        obtain ⟨one, honn, hle, hat⟩ := hpf_fs (by simpa [fs, hi0v] using hpf)
                        exact ⟨one, honn, le_of_eq hle.symm, by simpa [fs, hi0v] using hat⟩⟩
                · have hi_pos : 0 < i.val := by
                    by_contra h0
                    have hv0 : i.val = 0 := by omega
                    have hbv : i.bv = (0#usize).bv := BitVec.eq_of_toNat_eq (by simpa using hv0)
                    apply hi0; cases i; exact congrArg UScalar.mk hbv
                  simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte] at hwt1
                  cases wt with
                  | None =>
                    rw [hwt1]
                    intro hall
                    apply hinv
                    intro s hs_t
                    exact hall s (by
                      rw [hi2v, List.take_succ_eq_append_getElem hilt]
                      exact List.mem_append_left _ hs_t)
                  | Some acc =>
                    obtain ⟨hacc_wf, hacc_lc, hsup_prev, hprev_j⟩ := hinv
                    obtain ⟨m, hm_eq, hm_wf, hm_lc, hm_val⟩ := hwt1
                    rw [hm_eq]
                    have hacc_le_m : absQ acc ≤ absQ m := by rw [hm_val]; exact le_max_left _ _
                    have htot_le_m : absQ tot ≤ absQ m := by rw [hm_val]; exact le_max_right _ _
                    refine ⟨hm_wf, le_trans hm_lc (max_le hacc_lc htlc), ?_, ?_⟩
                    · intro s hs_t
                      rw [hi2v, List.take_succ_eq_append_getElem hilt] at hs_t
                      rcases List.mem_append.mp hs_t with h1 | h2
                      · exact hsup_prev s h1
                      · simp only [List.mem_singleton] at h2; subst h2; exact hsup_fs
                    · intro j hj hjlen
                      by_cases hji : j < i.val
                      · obtain ⟨hvj, hpfj⟩ := hprev_j j hji hjlen
                        refine ⟨fun fills hadm => (hvj fills hadm).mono hacc_le_m, fun hpf => ?_⟩
                        obtain ⟨one, honn, hle, hat⟩ := hpfj hpf
                        exact ⟨one, honn, le_trans hle hacc_le_m, hat⟩
                      · have hjeq : j = i.val := by rw [hi2v] at hj; omega
                        subst hjeq
                        refine ⟨fun fills hadm => (hvc_fs fills hadm).mono htot_le_m, fun hpf => ?_⟩
                        obtain ⟨one, honn, hle, hat⟩ := hpf_fs hpf
                        exact ⟨one, honn, le_trans (le_of_eq hle.symm) htot_le_m, hat⟩
            · rw [if_neg hlt, spec_ok]
              have heq : i.val = schedules.val.length := by
                have hge : ¬ (i.val < schedules.val.length) := by simpa [Slice.len] using hlt
                omega
              cases wt with
              | None =>
                simpa [heq, List.take_length] using hinv
              | Some acc =>
                obtain ⟨hacc_wf, hacc_lc, hsup_all, hall_j⟩ := hinv
                refine ⟨by simpa [heq, List.take_length] using hsup_all, hacc_wf, by omega, ?_, ?_⟩
                · intro s hs fills hadm
                  obtain ⟨j, hjlen, hjeq⟩ := List.mem_iff_getElem.mp hs
                  have hjlt : j < i.val := by omega
                  have h := (hall_j j hjlt hjlen).1 fills hadm
                  simpa [hjeq] using h
                · intro s hs hpf
                  obtain ⟨j, hjlen, hjeq⟩ := List.mem_iff_getElem.mp hs
                  have hjlt : j < i.val := by omega
                  have h := (hall_j j hjlt hjlen).2 (by simpa [hjeq] using hpf)
                  simpa [hjeq] using h
          · refine ⟨by simp, hq0wf, by rw [hq0lc]; exact Nat.zero_le _, by simp, fun j hj => by simp at hj⟩
        refine spec_mono hloop ?_
        intro res hres
        cases res with
        | None => intro hsup; exact hres hsup.2.2.2.2.2
        | Some bound =>
          obtain ⟨hsup_all, hbwf, hblc, hvc_all, hpf_all⟩ := hres
          exact ⟨⟨hemp_l, hFpos, hL0, hLF, ⟨N, hqN⟩, hsup_all⟩,
            hbwf, hblc, hvc_all, ⟨N, hqN, hpf_all⟩⟩

/-- A ticket can occur at any fill. The prefix maximum covers every
ticket rate encountered, even a rate attached to a later maker fill. -/
private def ticketRate : fees.FeeSchedule → ℚ
  | .FlatTicket fee => absQ fee
  | _ => 0

private theorem ticket_pick (fee : fees.FeeSchedule) (t : num.Q) (B : Nat)
    (large : 64 * B + 128 < Usize.max) (hw : FeeScheduleWF fee)
    (lim : feeScheduleLimbs fee ≤ B) (tw : QWF t) (tl : qLimbs t ≤ B)
    (tn : 0 ≤ absQ t) :
    (match fee with
     | .Zero => ok t
     | .PerContract _ _ _ => ok t
     | .Notional _ _ _ => ok t
     | .Quadratic _ _ _ => ok t
     | .QuadraticCumulative _ _ _ _ => ok t
     | .QuadraticAccumulator _ _ _ => ok t
     | .FlatTicket f => num.Q.max t f
     | .MinTicketPerContract _ _ _ _ => ok t
     | .MinTicketNotional _ _ _ _ => ok t
     | .TieredNotional _ _ _ => ok t
     | .CarryFinancing _ _ _ _ => ok t
     | .Composite _ _ => ok t) ⦃ r =>
      QWF r ∧ qLimbs r ≤ B ∧ absQ t ≤ absQ r ∧ ticketRate fee ≤ absQ r ⦄ := by
  cases fee <;> try exact (by rw [spec_ok]; exact ⟨tw, tl, le_rfl, tn⟩)
  case FlatTicket f =>
    change QWF f at hw
    change qLimbs f ≤ B at lim
    refine spec_mono (q_max_spec t f tw hw (by omega)) ?_
    rintro v ⟨hv, vw, vl⟩
    rw [hv]
    exact ⟨vw, by omega, le_max_left .., le_max_right ..⟩

private theorem ticket_max (s : Slice fees.FeeSchedule) (B : Nat)
    (large : 64 * B + 128 < Usize.max) (len : s.val.length < Usize.max)
    (wf : ∀ f ∈ s.val, FeeScheduleWF f)
    (lim : ∀ f ∈ s.val, feeScheduleLimbs f ≤ B ∧ tierLenOk f)
    (zero : num.Q) (zw : QWF zero) (zl : qLimbs zero = 0) (zv : absQ zero = 0) :
    funding.binary_order_debit_loop s zero 0#usize ⦃ r =>
      QWF r ∧ qLimbs r ≤ B ∧ ∀ f ∈ s.val, ticketRate f ≤ absQ r ⦄ := by
  unfold funding.binary_order_debit_loop
  apply loop.spec_decr_nat
    (measure := fun st : num.Q × Std.Usize => s.val.length - st.2.val)
    (inv := fun st : num.Q × Std.Usize =>
      st.2.val ≤ s.val.length ∧ QWF st.1 ∧ qLimbs st.1 ≤ B ∧ 0 ≤ absQ st.1 ∧
      ∀ f ∈ s.val.take st.2.val, ticketRate f ≤ absQ st.1)
  · rintro ⟨t, i⟩ ⟨hi, tw, tl, tn, covers⟩
    dsimp only at *
    unfold funding.binary_order_debit_loop.body
    by_cases h : i < Slice.len s
    · rw [ite_eq_left h]
      have lt : i.val < s.val.length := by simpa [Slice.len] using h
      have member : s.val[i.val]'lt ∈ s.val := List.getElem_mem lt
      have idx : Slice.index_usize s i = ok (s.val[i.val]'lt) :=
        eq_ok_of_spec_eq (Slice.index_usize_spec s i (by simpa [Slice.length] using lt))
      rw [idx, ok_bind]
      apply WP.spec_bind (ticket_pick _ t B large (wf _ member) (lim _ member).1 tw tl tn)
      intro r ⟨rwf, rl, extendsPrevious, coversCurrent⟩
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      intro j hj
      have step : j.val = i.val + 1 := by simpa using hj
      rw [spec_ok]
      refine ⟨⟨by rw [step]; omega, rwf, rl, le_trans tn extendsPrevious, ?_⟩, by rw [step]; omega⟩
      intro f hf
      change f ∈ s.val.take j.val at hf
      rw [step, List.take_succ_eq_append_getElem lt, List.mem_append,
        List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact le_trans (covers _ hf) extendsPrevious
      · exact coversCurrent
    · rw [ite_eq_right h, spec_ok]
      have eq : i.val = s.val.length := by
        have : ¬ (i.val < s.val.length) := by simpa [Slice.len] using h
        omega
      exact ⟨tw, tl, by simpa [eq] using covers⟩
  · exact ⟨by simp, zw, show qLimbs zero ≤ B by omega, le_of_eq zv.symm, by simp⟩

private theorem ticket_fill (lot unit fee : num.Q) (grid : num.PosQ)
    (lw : QWF lot) (uw : QWF unit) (fw : QWF fee) (gw : PosQWF grid)
    (cap : 2 * (qLimbs lot + qLimbs unit + qLimbs fee + 2 * posQLimbs grid) + 16 < Usize.max) :
    funding.fill_debit lot unit fee grid ⦃ r =>
      QWF r ∧ qLimbs r ≤ qLimbs lot + qLimbs unit + qLimbs fee + 2 * posQLimbs grid + 3 ∧
      absQ r = SemArb.World.Rounding.up.apply (absQuantum grid gw)
        (absQ lot * absQ unit + absQ fee) ⦄ := by
  unfold funding.fill_debit
  apply WP.spec_bind (q_mul_spec lot unit lw uw (by omega))
  intro cost ⟨costV, costW, costL⟩
  refine spec_mono (funding_least_fill_debit_spec cost fee grid costW fw gw (by omega)) ?_
  rintro r ⟨rwf, rl, rv⟩
  exact ⟨rwf, by omega, by rwa [costV] at rv⟩

def isTicket : fees.FeeSchedule → Bool
  | .FlatTicket _ => true
  | _ => false

theorem ticket_test (f : fees.FeeSchedule) :
    (match f with
      | .Zero => ok false
      | .PerContract _ _ _ => ok false
      | .Notional _ _ _ => ok false
      | .Quadratic _ _ _ => ok false
      | .QuadraticCumulative _ _ _ _ => ok false
      | .QuadraticAccumulator _ _ _ => ok false
      | .FlatTicket _ => ok true
      | .MinTicketPerContract _ _ _ _ => ok false
      | .MinTicketNotional _ _ _ _ => ok false
      | .TieredNotional _ _ _ => ok false
      | .CarryFinancing _ _ _ _ => ok false
      | .Composite _ _ => ok false) ⦃ b => b = isTicket f ⦄ := by
  cases f <;> rw [spec_ok] <;> rfl

private def ticketPrincipal (o : funding.OrderSpec) (F : ℚ) : ℚ :=
  absPosQ o.least_fill * binaryUnitOutlay o.side F (absQ o.limit)

private def coversRole (o : funding.OrderSpec) (F : ℚ) (grid : Quantum)
    (f : fees.FeeSchedule) (wf : FeeScheduleWF f) (rate : ℚ) : Prop :=
  IsPerFillSchedule f →
    ∀ (m : ℕ) (p c : ℚ),
      1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ o.price_tick) →
      0 ≤ p → p ≤ F →
      (match o.side with | .Buy => p ≤ absQ o.limit | .Sell => absQ o.limit ≤ p) →
      venuePerFillFee f wf ((m : ℚ) * absPosQ o.least_fill) p F = some c →
      Rounding.up.apply grid (((m : ℚ) * absPosQ o.least_fill) *
        binaryUnitOutlay o.side F p + c) ≤ (m : ℚ) * rate

private theorem coversRole.mono {o : funding.OrderSpec} {F : ℚ} {grid : Quantum}
    {f : fees.FeeSchedule} {wf : FeeScheduleWF f} {r t : ℚ}
    (h : coversRole o F grid f wf r) (le : r ≤ t) : coversRole o F grid f wf t := by
  intro pf m p c hm ht hz hu hl hc
  exact le_trans (h pf m p c hm ht hz hu hl hc)
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg m))

private def coversPrefix (o : funding.OrderSpec) (F : ℚ) (grid : Quantum)
    (s : Slice fees.FeeSchedule) (i : ℕ) (r : ℚ) : Prop :=
  ∀ f ∈ s.val.take i, ∀ hf : FeeScheduleWF f, coversRole o F grid f hf r

private theorem coversPrefix.step {o : funding.OrderSpec} {F : ℚ} {grid : Quantum}
    {s : Slice fees.FeeSchedule} {i : ℕ} {r t : ℚ}
    (prior : coversPrefix o F grid s i r) (lt : i < s.val.length) (le : r ≤ t)
    (last : ∀ wf : FeeScheduleWF s.val[i], coversRole o F grid s.val[i] wf t) :
    coversPrefix o F grid s (i + 1) t := by
  intro f member wf
  rw [List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact (prior f member wf).mono le
  · exact last wf

/-- The first charge can occur anywhere. All lots, including earlier
maker or taker fills, share a common recurring ceiling. The ticket premium
is the excess over one such lot and is available once in the whole order. -/
private def ticketEnvelope (o : funding.OrderSpec) (F : ℚ) (grid : Quantum)
    (s : Slice fees.FeeSchedule) (ticket bound : ℚ) : Prop :=
  ∃ (N : ℕ) (r : ℚ),
    absQ o.quantity = (N : ℚ) * absPosQ o.least_fill ∧
    Rounding.up.apply grid (ticketPrincipal o F) ≤ r ∧
    coversPrefix o F grid s s.val.length r ∧
    (N : ℚ) * r + max 0 (Rounding.up.apply grid (ticketPrincipal o F + ticket) - r) ≤ bound

private theorem ticket_tail_spec
    (o : funding.OrderSpec) (fp : num.Q) (s : Slice fees.FeeSchedule)
    (g : num.PosQ) (ticket total : num.Q)
    (ow : OrderSpecWF o) (fw : QWF fp) (sw : ∀ f ∈ s.val, FeeScheduleWF f)
    (gw : PosQWF g) (tw : QWF ticket) (aw : QWF total)
    (al : 4 * qLimbs total < Usize.max) (supported : OrderSupported o fp s)
    (B : Nat) (large : 64 * B + 128 < Usize.max) (len : s.val.length < Usize.max)
    (ql : qLimbs o.quantity ≤ B) (ll : qLimbs o.limit ≤ B)
    (el : posQLimbs o.least_fill ≤ B) (pl : posQLimbs o.price_tick ≤ B)
    (fl : qLimbs fp ≤ B) (gl : posQLimbs g ≤ B) (tl : qLimbs ticket ≤ B)
    (lim : ∀ f ∈ s.val, feeScheduleLimbs f ≤ B ∧ tierLenOk f) :
    funding.ticket_tail o fp s g ticket total ⦃ r =>
      ∃ bound, r = .Some bound ∧ QWF bound ∧ absQ total ≤ absQ bound ∧
        ticketEnvelope o (absQ fp) (absQuantum g gw) s (absQ ticket) (absQ bound) ⦄ := by
  unfold funding.ticket_tail
  obtain ⟨_, fp0, l0, lf, qty, supported⟩ := supported
  apply WP.spec_bind (funding_binary_unit_outlay_spec o.side o.limit fp ow.2.1 fw (by omega))
  intro optUnit unitSpec
  cases optUnit with
  | None => exact absurd ⟨fp0, l0, lf⟩ unitSpec
  | Some unit =>
    obtain ⟨_, _, _, uw, ul, uv⟩ := unitSpec
    apply WP.spec_bind (funding_least_fills_spec o.quantity o.least_fill ow.1 ow.2.2.1 (by omega))
    intro optCount countSpec
    cases optCount with
    | None => exact absurd qty countSpec
    | Some count =>
      obtain ⟨cw, cl, N, nv, qN⟩ := countSpec
      apply WP.spec_bind (posQ_to_q_spec o.least_fill ow.2.2.1)
      intro lot ⟨lotV, lotW, lotL⟩
      apply WP.spec_bind (ticket_fill lot unit ticket g lotW uw tw gw (by omega))
      intro first ⟨firstW, firstL, firstV⟩
      simp only [q_clone_eq, posQ_clone_eq, ok_bind]
      apply WP.spec_bind q_zero_spec
      intro zero ⟨zv, zw, zl⟩
      apply WP.spec_bind (ticket_fill lot unit zero g lotW uw zw gw (by omega))
      intro initial ⟨initialW, initialL, initialV⟩
      rw [lotV, uv, zv, add_zero] at initialV
      rw [lotV, uv] at firstV
      let single := funding.OrderSpec.mk o.side lot o.limit o.least_fill o.price_tick
      have singleW : OrderSpecWF single := ⟨lotW, ow.2⟩
      have positiveB := posQLimbs_pos o.least_fill ow.2.2.1
      unfold funding.ticket_tail_loop
      apply loop.spec_decr_nat
        (measure := fun st : num.Q × Std.Usize => s.val.length - st.2.val)
        (inv := fun st : num.Q × Std.Usize =>
          st.2.val ≤ s.val.length ∧ QWF st.1 ∧ qLimbs st.1 ≤ 16 * B + 8 ∧
          absQ initial ≤ absQ st.1 ∧ coversPrefix o (absQ fp) (absQuantum g gw) s st.2.val (absQ st.1))
      · rintro ⟨recurring, i⟩ ⟨hi, rwf, rl, base, prior⟩
        dsimp only at *
        unfold funding.ticket_tail_loop.body
        by_cases h : i < Slice.len s
        · rw [ite_eq_left h]
          have lt : i.val < s.val.length := by simpa [Slice.len] using h
          have idx : Slice.index_usize s i = ok (s.val[i.val]'lt) :=
            eq_ok_of_spec_eq (Slice.index_usize_spec s i (by simpa [Slice.length] using lt))
          rw [idx, ok_bind]
          set fs := s.val[i.val]'lt
          have member : fs ∈ s.val := List.getElem_mem lt
          apply WP.spec_bind (ticket_test fs)
          rintro b rfl
          by_cases flat : isTicket fs = true
          · rw [ite_eq_left flat]
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro j hj
            have step : j.val = i.val + 1 := by simpa using hj
            rw [spec_ok]
            refine ⟨⟨by rw [step]; omega, rwf, rl, base, ?_⟩, by rw [step]; omega⟩
            rw [step]
            apply prior.step lt le_rfl
            intro wf pf
            have exclusive : ∀ f, isTicket f = true → ¬ IsPerFillSchedule f := by
              intro f; cases f <;> simp [isTicket, IsPerFillSchedule]
            exact absurd pf (exclusive fs flat)
          · rw [ite_eq_right flat]
            apply WP.spec_bind q_one_spec
            intro one ⟨oneV, oneW, oneL⟩
            have singleQty : absQ single.quantity = ((1 : ℕ) : ℚ) * absPosQ single.least_fill :=
              by simpa [single] using lotV
            have singleL : qLimbs single.quantity ≤ B := by
              change qLimbs lot ≤ B
              omega
            apply WP.spec_bind (funding_schedule_order_debit_spec fs (sw fs member)
              single singleW one unit fp g 1 oneW uw fw gw (by simpa using oneV)
              singleQty fp0 l0 lf uv B large
              ⟨singleL, ll, el, pl, fl, gl, by omega, by omega, lim fs member⟩)
            intro item itemSpec
            cases item with
            | None => exact absurd (supported fs member) itemSpec
            | Some cost =>
              obtain ⟨_, costW, costL, _, _, atomic⟩ := itemSpec
              apply WP.spec_bind (q_max_spec recurring cost rwf costW (by omega))
              intro next ⟨nextV, nextW, nextL⟩
              apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
              intro j hj
              have step : j.val = i.val + 1 := by simpa using hj
              rw [spec_ok]
              have old : absQ recurring ≤ absQ next := by rw [nextV]; exact le_max_left ..
              have limbs : qLimbs next ≤ 16 * B + 8 := by omega
              refine ⟨⟨by rw [step]; omega, nextW, limbs, le_trans base old, ?_⟩, by rw [step]; omega⟩
              rw [step]
              apply prior.step lt old
              intro wf pf m p c hm ht hz hu hl hc
              obtain ⟨r, _, costEq, law⟩ := atomic pf
              have le : r ≤ absQ next := by
                rw [nextV, costEq, Nat.cast_one, one_mul]
                exact le_max_right ..
              exact le_trans (law m p c hm ht hz hu hl hc)
                (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg m))
        · rw [ite_eq_right h]
          have eq : i.val = s.val.length := by
            have : ¬(i.val < s.val.length) := by simpa [Slice.len] using h
            omega
          rw [eq] at prior
          rw [initialV] at base
          apply WP.spec_bind (funding_le_q_spec first recurring firstW rwf (by omega))
          intro less leSpec
          by_cases le : less = true
          · rw [ite_eq_left le]
            apply WP.spec_bind (q_mul_spec count recurring cw rwf (by omega))
            intro mixed ⟨mv, mw, ml⟩
            apply WP.spec_bind (q_max_spec total mixed aw mw (by omega))
            intro bound ⟨bv, bw, bl⟩
            rw [spec_ok]
            refine ⟨bound, rfl, bw, by rw [bv]; exact le_max_left .., N, absQ recurring, qN, base, prior, ?_⟩
            rw [ticketPrincipal, ← firstV, max_eq_left (sub_nonpos.mpr (leSpec.mp le)),
              add_zero, bv, mv, nv]
            exact le_max_right ..
          · rw [ite_eq_right le]
            simp only [Aeneas.Std.bind_assoc]
            apply WP.spec_bind q_one_spec
            intro one ⟨ov, owf, ol⟩
            apply WP.spec_bind (q_sub_spec count one cw owf (by omega))
            intro tail ⟨tv, twf, tlc⟩
            apply WP.spec_bind (q_mul_spec tail recurring twf rwf (by omega))
            intro amount ⟨av, awf, alc⟩
            apply WP.spec_bind (q_add_spec first amount firstW awf (by omega))
            intro mixed ⟨mv, mw, ml⟩
            apply WP.spec_bind (q_max_spec total mixed aw mw (by omega))
            intro bound ⟨bv, bw, bl⟩
            rw [spec_ok]
            refine ⟨bound, rfl, bw, by rw [bv]; exact le_max_left .., N, absQ recurring, qN, base, prior, ?_⟩
            have gt : absQ recurring < absQ first := lt_of_not_ge (mt leSpec.mpr le)
            rw [ticketPrincipal, ← firstV, max_eq_right (sub_nonneg.mpr gt.le), bv, mv, av, tv, ov, nv]
            apply le_trans _ (le_max_right ..)
            exact le_of_eq (by ring)
      · exact ⟨by simp, initialW, show qLimbs initial ≤ 16 * B + 8 by omega,
          le_rfl, by simp [coversPrefix]⟩

theorem funding_binary_order_debit_spec
    (order : funding.OrderSpec) (full_payout : num.Q)
    (schedules : Slice fees.FeeSchedule) (grid : num.PosQ)
    (hord : OrderSpecWF order) (hfp : QWF full_payout)
    (hscheds : ∀ s ∈ schedules.val, FeeScheduleWF s) (hgrid : PosQWF grid)
    (hcap : OrderDebitLimbsOk order full_payout schedules grid) :
    funding.binary_order_debit order full_payout schedules grid ⦃ res =>
      match res with
      | .None => ¬ OrderSupported order full_payout schedules
      | .Some bound =>
          OrderSupported order full_payout schedules ∧
          QWF bound ∧
          (∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val) (fills : List (ℕ × ℚ)),
            AdmissibleFills order (absQ full_payout) fills →
            VenueCashOutBounded s (hscheds s hs) order.side
              (absPosQ order.least_fill) (absQ full_payout)
              (absQuantum grid hgrid) fills (absQ bound)) ∧
          (∃ N : ℕ, absQ order.quantity = (N : ℚ) * absPosQ order.least_fill ∧
            ∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val),
              IsPerFillSchedule s →
              ∃ one : ℚ, 0 ≤ one ∧ (N : ℚ) * one ≤ absQ bound ∧
                ∀ (m : ℕ) (p c : ℚ),
                  1 ≤ m → (∃ t : ℕ, p = (t : ℚ) * absPosQ order.price_tick) →
                  0 ≤ p → p ≤ absQ full_payout →
                  (match order.side with | .Buy => p ≤ absQ order.limit | .Sell => absQ order.limit ≤ p) →
                  venuePerFillFee s (hscheds s hs) ((m : ℚ) * absPosQ order.least_fill) p (absQ full_payout) = some c →
                  SemArb.World.Rounding.up.apply (absQuantum grid hgrid)
                    (((m : ℚ) * absPosQ order.least_fill) * binaryUnitOutlay order.side (absQ full_payout) p + c) ≤
                      (m : ℚ) * one) ⦄ := by
  unfold funding.binary_order_debit
  apply WP.spec_bind (funding_role_debit_spec order full_payout schedules grid hord hfp hscheds hgrid hcap)
  intro base baseSpec
  cases base with
  | None => rw [spec_ok]; exact baseSpec
  | Some total =>
    obtain ⟨supported, tw, tl, cash, N, qN, perFill⟩ := baseSpec
    dsimp only
    by_cases multiple : Slice.len schedules > 1#usize
    · rw [ite_eq_left multiple]
      obtain ⟨B, large, len, ql, ll, el, pl, fl, gl, lim⟩ := hcap
      apply WP.spec_bind (posQ_to_q_spec order.least_fill hord.2.2.1)
      intro lot ⟨lotV, lotW, lotL⟩
      apply WP.spec_bind (funding_le_q_spec order.quantity lot hord.1 lotW (by omega))
      intro small test
      by_cases one : small = true
      · rw [ite_eq_left one, spec_ok]; exact ⟨supported, tw, cash, N, qN, perFill⟩
      · rw [ite_eq_right one]
        apply WP.spec_bind q_zero_spec
        intro zero ⟨zv, zw, zl⟩
        apply WP.spec_bind (ticket_max schedules B large len hscheds lim zero zw zl zv)
        intro ticket ⟨hw, hl, covers⟩
        apply WP.spec_bind (q_is_positive_spec ticket hw)
        intro positive posSpec
        by_cases any : positive = true
        · rw [ite_eq_left any]
          refine spec_mono (ticket_tail_spec order full_payout schedules grid ticket total
            hord hfp hscheds hgrid hw tw tl supported B large len ql ll el pl fl gl hl lim) ?_
          rintro _ ⟨bound, rfl, bw, ge, _⟩
          refine ⟨supported, bw, fun f hf fills ha => (cash f hf fills ha).mono ge,
            N, qN, ?_⟩
          intro f hf hp
          obtain ⟨rate, hn, bounded, law⟩ := perFill f hf hp
          exact ⟨rate, hn, le_trans bounded ge, law⟩
        · rw [ite_eq_right any, spec_ok]; exact ⟨supported, tw, cash, N, qN, perFill⟩
    · rw [ite_eq_right multiple, spec_ok]; exact ⟨supported, tw, cash, N, qN, perFill⟩

/-! ### Main public theorems for `exact::funding::binary_order_debit` -/

/-- **1. Universal conditional soundness (`binary_order_debit_sound`):**
Whenever extracted `#![no_std]` `exact.funding.binary_order_debit` returns `Some bound`,
`bound` covers the venue's actual cash out across every schedule in `schedules` and every
admissible lot-grid / tick-grid fill prefix — with zero whole-contract, on-tick-limit,
fee-grid, or Kalshi revenue-grid narrowing, preserving `Option ℚ` definedness on
`TieredNotional` and once-per-order assessment on `FlatTicket`. -/
theorem binary_order_debit_sound
    (order : funding.OrderSpec) (full_payout : num.Q)
    (schedules : Slice fees.FeeSchedule) (grid : num.PosQ)
    (hord : OrderSpecWF order) (hfp : QWF full_payout)
    (hscheds : ∀ s ∈ schedules.val, FeeScheduleWF s) (hgrid : PosQWF grid)
    (hcap : OrderDebitLimbsOk order full_payout schedules grid) :
    funding.binary_order_debit order full_payout schedules grid ⦃ res =>
      match res with
      | .None => True
      | .Some bound =>
          QWF bound ∧
          ∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val) (fills : List (ℕ × ℚ)),
            AdmissibleFills order (absQ full_payout) fills →
            VenueCashOutBounded s (hscheds s hs) order.side
              (absPosQ order.least_fill) (absQ full_payout)
              (absQuantum grid hgrid) fills (absQ bound) ⦄ := by
  refine spec_mono (funding_binary_order_debit_spec order full_payout schedules grid hord hfp hscheds hgrid hcap) ?_
  intro res hres
  cases res with
  | None => trivial
  | Some bound => exact ⟨hres.2.1, hres.2.2.1⟩

/-- **2. Positive non-vacuity admission (`binary_order_debit_admits_supported`):**
Explicitly separates admission from conditional soundness: for every well-formed order
satisfying `OrderSupported` (covering all live venues: PMUS `HalfEven` `QuadraticCumulative`,
Kalshi `QuadraticAccumulator`, IBKR `Up` `PerContract`, `FlatTicket`, `Zero`, and `Up` per-fill
schedules with valid rates/tiers — with zero whole-contract, on-tick-limit, or fee-grid restriction),
`exact.funding.binary_order_debit` returns `Some bound`. -/
theorem binary_order_debit_admits_supported
    (order : funding.OrderSpec) (full_payout : num.Q)
    (schedules : Slice fees.FeeSchedule) (grid : num.PosQ)
    (hord : OrderSpecWF order) (hfp : QWF full_payout)
    (hscheds : ∀ s ∈ schedules.val, FeeScheduleWF s) (hgrid : PosQWF grid)
    (hcap : OrderDebitLimbsOk order full_payout schedules grid)
    (hsup : OrderSupported order full_payout schedules) :
    funding.binary_order_debit order full_payout schedules grid ⦃ res =>
      ∃ bound : num.Q, res = .Some bound ∧ QWF bound ∧
        ∀ (s : fees.FeeSchedule) (hs : s ∈ schedules.val) (fills : List (ℕ × ℚ)),
          AdmissibleFills order (absQ full_payout) fills →
          VenueCashOutBounded s (hscheds s hs) order.side
            (absPosQ order.least_fill) (absQ full_payout)
            (absQuantum grid hgrid) fills (absQ bound) ⦄ := by
  refine spec_mono (funding_binary_order_debit_spec order full_payout schedules grid hord hfp hscheds hgrid hcap) ?_
  intro res hres
  cases res with
  | None => exact absurd hsup hres
  | Some bound => exact ⟨bound, rfl, hres.2.1, hres.2.2.1⟩

/-- **3. Mixed per-fill schedule composition (`binary_order_debit_mixed_per_fill_sound`):**
When every schedule in `schedules` is per-fill assessed (`IsPerFillSchedule`, excluding order-level
`FlatTicket`, `QuadraticCumulative`, and `QuadraticAccumulator` whose stateful rounding cannot
be combined via `max`), any fill-by-fill schedule mixture `scheds` (`s_i ∈ schedules`) with
defined charges `venuePerFillFee s_i ... = some c_i` has total cash debit `≤ bound`. -/
theorem binary_order_debit_mixed_per_fill_sound
    (order : funding.OrderSpec) (full_payout : num.Q)
    (schedules : Slice fees.FeeSchedule) (grid : num.PosQ)
    (hord : OrderSpecWF order) (hfp : QWF full_payout)
    (hscheds : ∀ s ∈ schedules.val, FeeScheduleWF s) (hgrid : PosQWF grid)
    (hcap : OrderDebitLimbsOk order full_payout schedules grid)
    (hpf_all : ∀ s ∈ schedules.val, IsPerFillSchedule s) :
    funding.binary_order_debit order full_payout schedules grid ⦃ res =>
      match res with
      | .None => True
      | .Some bound =>
          ∀ (fills : List (ℕ × ℚ)) (choices : List fees.FeeSchedule) (charges : List ℚ)
            (_hadm : AdmissibleFills order (absQ full_payout) fills)
            (hchlen : choices.length = fills.length)
            (hclen : charges.length = fills.length)
            (hmem : ∀ s ∈ choices, s ∈ schedules.val),
            (∀ (k : Nat) (hk : k < fills.length),
              let f := fills[k]'hk
              let s := choices[k]'(by omega)
              let c := charges[k]'(by omega)
              venuePerFillFee s (hscheds s (hmem s (List.getElem_mem (by omega))))
                ((f.1 : ℚ) * absPosQ order.least_fill) f.2 (absQ full_payout) = some c) →
            alignedDebitSum order.side (absPosQ order.least_fill) (absQ full_payout)
              (absQuantum grid hgrid) fills charges ≤ absQ bound ⦄ := by
  refine spec_mono (funding_binary_order_debit_spec order full_payout schedules grid hord hfp hscheds hgrid hcap) ?_
  intro res hres
  cases res with
  | None => trivial
  | Some bound =>
    obtain ⟨hsup, _, _, N, hqN, hpf_spec⟩ := hres
    intro fills choices charges hadm hchlen hclen hmem hdef
    have hℓ_pos := absPosQ_pos order.least_fill hord.2.2.1
    by_cases hN0 : N = 0
    · have hq0 : absQ order.quantity = 0 := by rw [hqN, hN0]; simp
      have hemp : fills = [] := fills_empty_of_zero_N hℓ_pos (fun f hf => (hadm.2 f hf).1)
        (by rw [← hq0]; exact hadm.1)
      subst hemp
      cases charges with
      | nil =>
        -- Need `0 ≤ absQ bound`: follows from nonempty `schedules.val` and `hpf_spec`!
        cases hne : schedules.val with
        | nil => exact absurd hne hsup.1
        | cons s0 _ =>
          have hs0 : s0 ∈ schedules.val := by rw [hne]; exact List.mem_cons_self ..
          obtain ⟨one, honn, hle, _⟩ := hpf_spec s0 hs0 (hpf_all s0 hs0)
          simp only [alignedDebitSum, List.zip_nil_left, List.map_nil, List.sum_nil]
          linarith [mul_nonneg (Nat.cast_nonneg N) honn]
      | cons _ _ => simp at hclen
    · have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have hA_bound : absQ bound / (N : ℚ) * (N : ℚ) = absQ bound := div_mul_cancel₀ _ (ne_of_gt hNpos)
      have hstep :
          ((List.zip fills charges).map fun item =>
            SemArb.World.Rounding.up.apply (absQuantum grid hgrid)
              (((item.1.1 : ℚ) * absPosQ order.least_fill) *
                binaryUnitOutlay order.side (absQ full_payout) item.1.2 + item.2)).sum ≤
            ((fills.map Prod.fst).sum : ℚ) * (absQ bound / (N : ℚ)) := by
        have hstep_gen :
            ∀ (fs : List (ℕ × ℚ)) (ss : List fees.FeeSchedule) (cs : List ℚ)
              (hsl : ss.length = fs.length) (hcl : cs.length = fs.length)
              (_hfa : ∀ f ∈ fs, 1 ≤ f.1 ∧ (∃ t : ℕ, f.2 = (t : ℚ) * absPosQ order.price_tick) ∧
                0 ≤ f.2 ∧ f.2 ≤ absQ full_payout ∧
                match order.side with | .Buy => f.2 ≤ absQ order.limit | .Sell => absQ order.limit ≤ f.2)
              (hsm : ∀ s ∈ ss, s ∈ schedules.val),
              (∀ (k : Nat) (hk : k < fs.length),
                venuePerFillFee (ss[k]'(by omega))
                  (hscheds _ (hsm _ (List.getElem_mem (by omega))))
                  (((fs[k]'hk).1 : ℚ) * absPosQ order.least_fill) (fs[k]'hk).2 (absQ full_payout) =
                    some (cs[k]'(by omega))) →
              ((List.zip fs cs).map fun item =>
                SemArb.World.Rounding.up.apply (absQuantum grid hgrid)
                  (((item.1.1 : ℚ) * absPosQ order.least_fill) *
                    binaryUnitOutlay order.side (absQ full_payout) item.1.2 + item.2)).sum ≤
                ((fs.map Prod.fst).sum : ℚ) * (absQ bound / (N : ℚ)) := by
          intro fs
          induction fs with
          | nil =>
            intro ss cs hsl hcl _ _ _
            cases cs with | nil => simp | cons _ _ => simp at hcl
          | cons f fs ih =>
            intro ss cs hsl hcl hfa hsm hfd
            cases ss with
            | nil => simp at hsl
            | cons s ss =>
              cases cs with
              | nil => simp at hcl
              | cons c cs =>
                simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Nat.cast_add]
                have hs_in : s ∈ schedules.val := hsm s (List.mem_cons_self ..)
                obtain ⟨one, _, hone_le, hat⟩ := hpf_spec s hs_in (hpf_all s hs_in)
                have hone_div : one ≤ absQ bound / (N : ℚ) := (le_div_iff₀ hNpos).mpr (by linarith)
                obtain ⟨hm, hpt, hp0, hpF, himp⟩ := hfa f (List.mem_cons_self ..)
                have hdef0 : venuePerFillFee s (hscheds s hs_in) ((f.1 : ℚ) * absPosQ order.least_fill) f.2 (absQ full_payout) = some c :=
                  hfd 0 (by simp)
                have hhd := hat f.1 f.2 c hm hpt hp0 hpF himp hdef0
                have hhd2 : (f.1 : ℚ) * one ≤ (f.1 : ℚ) * (absQ bound / (N : ℚ)) :=
                  mul_le_mul_of_nonneg_left hone_div (Nat.cast_nonneg _)
                have htl := ih ss cs (by simpa using hsl) (by simpa using hcl)
                  (fun g hg => hfa g (List.mem_cons_of_mem f hg))
                  (fun s' hs' => hsm s' (List.mem_cons_of_mem s hs'))
                  (fun k hk => hfd (k + 1) (by simpa using Nat.succ_lt_succ hk))
                linarith
        exact hstep_gen fills choices charges hchlen hclen hadm.2 hmem hdef
      have hsum_N : ((fills.map Prod.fst).sum : ℚ) ≤ (N : ℚ) :=
        sum_fills_nat_le_N hℓ_pos (by rw [← hqN]; exact hadm.1)
      have hb_nn : 0 ≤ absQ bound / (N : ℚ) := by
        cases hne : schedules.val with
        | nil => exact absurd hne hsup.1
        | cons s0 _ =>
          have hs0 : s0 ∈ schedules.val := by rw [hne]; exact List.mem_cons_self ..
          obtain ⟨one, honn, hle, _⟩ := hpf_spec s0 hs0 (hpf_all s0 hs0)
          exact div_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg N) honn) hle) (le_of_lt hNpos)
      unfold alignedDebitSum
      calc ((List.zip fills charges).map fun item =>
            SemArb.World.Rounding.up.apply (absQuantum grid hgrid)
              (((item.1.1 : ℚ) * absPosQ order.least_fill) *
                binaryUnitOutlay order.side (absQ full_payout) item.1.2 + item.2)).sum
          ≤ ((fills.map Prod.fst).sum : ℚ) * (absQ bound / (N : ℚ)) := hstep
        _ ≤ (N : ℚ) * (absQ bound / (N : ℚ)) := mul_le_mul_of_nonneg_right hsum_N hb_nn
        _ = absQ bound := by rw [mul_comm, hA_bound]


/-- A maker/taker path can have different roles, prices and fill sizes.
`ticket` marks the one fill on which the venue assesses the order charge.
An uncharged ticket fill still incurs its own principal rounding. -/
structure RoleFill where
  lots : ℕ
  price : ℚ
  charge : ℚ
  ticket : Bool

namespace RoleFill

def ticketCount (f : RoleFill) : ℕ := if f.ticket then 1 else 0

def debit (o : funding.OrderSpec) (F : ℚ) (g : Quantum) (f : RoleFill) : ℚ :=
  Rounding.up.apply g (((f.lots : ℚ) * absPosQ o.least_fill) *
    binaryUnitOutlay o.side F f.price + f.charge)

def admissible (o : funding.OrderSpec) (F : ℚ) (s : Slice fees.FeeSchedule)
    (f : RoleFill) : Prop :=
  1 ≤ f.lots ∧
  (∃ t : ℕ, f.price = (t : ℚ) * absPosQ o.price_tick) ∧
  0 ≤ f.price ∧ f.price ≤ F ∧
  (match o.side with | .Buy => f.price ≤ absQ o.limit | .Sell => absQ o.limit ≤ f.price) ∧
  if f.ticket then
    ∃ fee, fees.FeeSchedule.FlatTicket fee ∈ s.val ∧ f.charge = absQ fee
  else
    f.charge = 0 ∨
    ∃ role ∈ s.val, ∃ wf : FeeScheduleWF role, IsPerFillSchedule role ∧
      venuePerFillFee role wf ((f.lots : ℚ) * absPosQ o.least_fill) f.price F = some f.charge

private theorem ceil_add_le (g : Quantum) (x y : ℚ) :
    Rounding.up.apply g (x + y) ≤ Rounding.up.apply g x + Rounding.up.apply g y := by
  let k := ⌈y / g.val⌉
  have le : y ≤ (k : ℚ) * g.val := (div_le_iff₀ g.pos).mp (Int.le_ceil _)
  have eq : Rounding.up.apply g y = (k : ℚ) * g.val := by
    simp only [Rounding.apply, Rounding.steps, k, mul_comm]
  rw [eq, ← roundUp_add_int_mul]
  exact roundUp_mono g (add_le_add_right le x)

private theorem cost (o : funding.OrderSpec) (F : ℚ) (s : Slice fees.FeeSchedule)
    (g : Quantum) (ticketRateMax r : ℚ)
    (lot : 0 < absPosQ o.least_fill)
    (base : Rounding.up.apply g (ticketPrincipal o F) ≤ r)
    (rates : coversPrefix o F g s s.val.length r)
    (cap : ∀ f ∈ s.val, ticketRate f ≤ ticketRateMax)
    {f : RoleFill} (valid : f.admissible o F s) :
    f.debit o F g ≤ (f.lots : ℚ) * r +
      (f.ticketCount : ℚ) * max 0 (Rounding.up.apply g
        (ticketPrincipal o F + ticketRateMax) - r) := by
  obtain ⟨count, tick, p0, pf, limit, fee⟩ := valid
  have principal :
      ((f.lots : ℚ) * absPosQ o.least_fill) * binaryUnitOutlay o.side F f.price ≤
        (f.lots : ℚ) * ticketPrincipal o F := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (binaryUnitOutlay_mono o.side limit) lot.le) (Nat.cast_nonneg _)
  unfold debit
  by_cases once : f.ticket = true
  · rw [ite_eq_left once] at fee
    obtain ⟨amount, present, charge⟩ := fee
    have le : f.charge ≤ ticketRateMax := by rw [charge]; exact cap _ present
    let k := f.lots - 1
    have lots : (f.lots : ℚ) = (k : ℚ) + 1 := by exact_mod_cast (show f.lots = k + 1 by omega)
    have step := add_le_add principal le
    have shift : (f.lots : ℚ) * ticketPrincipal o F + ticketRateMax =
        ticketPrincipal o F + ticketRateMax + (k : ℚ) * ticketPrincipal o F := by
      rw [lots]; ring
    rw [shift] at step
    refine le_trans (roundUp_mono g step) (le_trans (ceil_add_le g _ _) ?_)
    have tail := le_trans (roundUp_nat_mul_le g k _) (mul_le_mul_of_nonneg_left base (Nat.cast_nonneg k))
    simp only [ticketCount, once, ↓reduceIte, Nat.cast_one, one_mul, lots]
    linarith [le_max_right (0 : ℚ) (Rounding.up.apply g (ticketPrincipal o F + ticketRateMax) - r)]
  · rw [ite_eq_right once] at fee
    simp only [ticketCount, ite_eq_right once, Nat.cast_zero, zero_mul, add_zero]
    rcases fee with free | ⟨role, present, wf, perFill, bill⟩
    · rw [free, add_zero]
      exact le_trans (roundUp_mono g principal)
        (le_trans (roundUp_nat_mul_le g f.lots _) (mul_le_mul_of_nonneg_left base (Nat.cast_nonneg _)))
    · exact rates role (by simpa using present) wf perFill _ _ _ count tick p0 pf limit bill

private theorem sum_cost (o : funding.OrderSpec) (F : ℚ) (s : Slice fees.FeeSchedule)
    (g : Quantum) (ticketRateMax bound : ℚ)
    (lot : 0 < absPosQ o.least_fill) (low : 0 ≤ absQ o.limit) (high : absQ o.limit ≤ F)
    (envelope : ticketEnvelope o F g s ticketRateMax bound)
    (cap : ∀ f ∈ s.val, ticketRate f ≤ ticketRateMax)
    (fills : List RoleFill)
    (valid : ∀ f ∈ fills, f.admissible o F s)
    (size : ((fills.map lots).sum : ℚ) * absPosQ o.least_fill ≤ absQ o.quantity)
    (once : (fills.map ticketCount).sum ≤ 1) :
    (fills.map (debit o F g)).sum ≤ bound := by
  obtain ⟨n, r, qty, base, rates, ceiling⟩ := envelope
  have nle : ((fills.map lots).sum : ℚ) ≤ n := by
    rw [qty] at size
    exact le_of_mul_le_mul_right size lot
  have nonneg : 0 ≤ r := by
    have principal : 0 ≤ ticketPrincipal o F := mul_nonneg lot.le (binaryUnitOutlay_nonneg o.side low high)
    have le := le_trans (roundUp_mono g principal) base
    simpa [Rounding.apply, Rounding.steps] using le
  let premium := max 0 (Rounding.up.apply g (ticketPrincipal o F + ticketRateMax) - r)
  have path : ∀ xs : List RoleFill, (∀ f ∈ xs, f.admissible o F s) →
      (xs.map (debit o F g)).sum ≤ ((xs.map lots).sum : ℚ) * r +
        ((xs.map ticketCount).sum : ℚ) * premium := by
    intro xs ok
    induction xs with
    | nil => simp
    | cons f xs ih =>
      have head := cost o F s g ticketRateMax r lot base rates cap (ok f (List.mem_cons_self ..))
      have tail := ih (fun x hx => ok x (List.mem_cons_of_mem f hx))
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      unfold premium at *
      linarith
  have ticketLe : ((fills.map ticketCount).sum : ℚ) ≤ 1 := by exact_mod_cast once
  have cash := mul_le_mul_of_nonneg_right nle nonneg
  have flat := mul_le_mul_of_nonneg_right ticketLe (show 0 ≤ premium from le_max_left ..)
  rw [one_mul] at flat
  exact le_trans (path fills valid) (le_trans (add_le_add cash flat) ceiling)

end RoleFill

/-- A positive flat charge mixed with other roles on a multi-lot order.
The order can stop after any partial prefix. No assumption on which
execution pays the ticket or on the order of prices and roles is needed. -/
theorem binary_order_debit_mixed_ticket_sound
    (o : funding.OrderSpec) (fp : num.Q) (s : Slice fees.FeeSchedule) (g : num.PosQ)
    (ow : OrderSpecWF o) (fw : QWF fp) (sw : ∀ f ∈ s.val, FeeScheduleWF f)
    (gw : PosQWF g) (bounds : OrderDebitLimbsOk o fp s g)
    (many : 1 < s.val.length) (largeOrder : absPosQ o.least_fill < absQ o.quantity)
    (positive : ∃ fee, fees.FeeSchedule.FlatTicket fee ∈ s.val ∧ 0 < absQ fee) :
    funding.binary_order_debit o fp s g ⦃ res =>
      match res with
      | .None => True
      | .Some bound => ∀ fills : List RoleFill,
          (∀ f ∈ fills, f.admissible o (absQ fp) s) →
          ((fills.map RoleFill.lots).sum : ℚ) * absPosQ o.least_fill ≤ absQ o.quantity →
          (fills.map RoleFill.ticketCount).sum ≤ 1 →
          (fills.map (RoleFill.debit o (absQ fp) (absQuantum g gw))).sum ≤ absQ bound ⦄ := by
  unfold funding.binary_order_debit
  apply WP.spec_bind (funding_role_debit_spec o fp s g ow fw sw gw bounds)
  intro base baseSpec
  cases base with
  | None => rw [spec_ok]; trivial
  | Some total =>
    obtain ⟨supported, tw, tl, _⟩ := baseSpec
    dsimp only
    have multiple : Slice.len s > 1#usize := by simpa [Slice.len] using many
    rw [ite_eq_left multiple]
    obtain ⟨B, large, len, ql, ll, el, pl, fl, gl, lim⟩ := bounds
    apply WP.spec_bind (posQ_to_q_spec o.least_fill ow.2.2.1)
    intro lot ⟨lotV, lotW, lotL⟩
    apply WP.spec_bind (funding_le_q_spec o.quantity lot ow.1 lotW (by omega))
    intro small test
    have gt : small ≠ true := mt test.mp (by rw [lotV]; exact not_le.mpr largeOrder)
    rw [ite_eq_right gt]
    apply WP.spec_bind q_zero_spec
    intro zero ⟨zv, zw, zl⟩
    apply WP.spec_bind (ticket_max s B large len sw lim zero zw zl zv)
    intro ticket ⟨hw, hl, covers⟩
    apply WP.spec_bind (q_is_positive_spec ticket hw)
    intro charged posSpec
    obtain ⟨fee, member, pos⟩ := positive
    have yes := posSpec.mpr (lt_of_lt_of_le pos (covers _ member))
    rw [ite_eq_left yes]
    refine spec_mono (ticket_tail_spec o fp s g ticket total
      ow fw sw gw hw tw tl supported B large len ql ll el pl fl gl hl lim) ?_
    rintro _ ⟨bound, rfl, _, _, envelope⟩
    exact RoleFill.sum_cost o (absQ fp) s (absQuantum g gw) (absQ ticket) (absQ bound)
      (absPosQ_pos o.least_fill ow.2.2.1) supported.2.2.1 supported.2.2.2.1 envelope covers

end Funding
end Realization
end SemArb
