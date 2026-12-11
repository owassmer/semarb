import SemArb.Realization.Funding

/-!
# Exact ordinary execution fees

The mathematical specification applies each published fee formula on its actual input domain.
Invalid quantities or schedules and uncovered tier notionals remain undefined; no zero charge
is substituted. The theorem concerns the extracted `fees.fill_fee`, not a supplied output.
-/

set_option autoImplicit false

namespace SemArb.Realization.OrdinaryFee

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Funding

def optValue : opt.Opt num.Q → Option ℚ
  | .None => none
  | .Some q => some (absQ q)

def OptFits (B : Nat) : opt.Opt num.Q → Prop
  | .None => True
  | .Some q => QWF q ∧ qLimbs q ≤ B

def pickRate (current : opt.Opt num.Q) (condition : Bool) (rate : num.Q) : opt.Opt num.Q :=
  match current with
  | .None => if condition then .Some rate else .None
  | .Some value => .Some value

theorem pick_first_rate_spec (current : opt.Opt num.Q) (condition : Bool) (rate : num.Q) :
    fees.pick_first_rate current condition rate ⦃ result => result = pickRate current condition rate ⦄ := by
  unfold fees.pick_first_rate pickRate
  cases current with
  | None => cases condition <;> simp [q_clone_eq]
  | Some value => simp

theorem pick_rate_fits (current : opt.Opt num.Q) (condition : Bool) (rate : num.Q)
    (B : Nat) (hcurrent : OptFits B current) (hrate : QWF rate ∧ qLimbs rate ≤ B) :
    OptFits B (pickRate current condition rate) := by
  cases current with
  | None => cases condition <;> simp [pickRate, OptFits, hrate]
  | Some value => exact hcurrent

def remainingRate (selected : opt.Opt num.Q) (remaining : List fees.FeeTier) (notional : ℚ) : Option ℚ :=
  match selected with
  | .None => firstTierRate remaining notional
  | .Some value => some (absQ value)

theorem remaining_rate_finite (selected : opt.Opt num.Q) (t : fees.FeeTier)
    (up : num.Q) (tail : List fees.FeeTier) (notional : ℚ) (condition : Bool)
    (hu : t.upper_notional = .Some up) (hc : condition = true ↔ notional ≤ absQ up) :
    remainingRate (pickRate selected condition t.rate) tail notional =
      remainingRate selected (t :: tail) notional := by
  cases selected with
  | Some value => rfl
  | None =>
    cases hcondition : condition with
    | true => simp [remainingRate, pickRate, firstTierRate, hu, hc.mp hcondition]
    | false =>
      have hn : ¬ notional ≤ absQ up := fun h => by
        have := hc.mpr h
        simp [hcondition] at this
      simp [remainingRate, pickRate, firstTierRate, hu, hn]

theorem remaining_rate_final (selected : opt.Opt num.Q) (t : fees.FeeTier)
    (tail : List fees.FeeTier) (notional : ℚ) (hu : t.upper_notional = .None) :
    remainingRate (pickRate selected true t.rate) tail notional =
      remainingRate selected (t :: tail) notional := by
  cases selected <;> simp [remainingRate, pickRate, firstTierRate, hu]

noncomputable def tierRate (tiers : List fees.FeeTier) (notional : ℚ) : Option ℚ := by
  classical
  exact if ValidTiers tiers then firstTierRate tiers notional else none

/-- All tier rows are validated even after a rate is selected. The first covering rate is
returned only when the entire table is valid; an uncovered finite table remains undefined. -/
theorem tiered_rate_for_notional_spec (tiers : Slice fees.FeeTier) (notional : num.Q) (B : Nat)
    (hwf : ∀ t ∈ tiers.val, FeeTierWF t ∧ feeTierLimbs t ≤ B)
    (hn : QWF notional) (hlen : tiers.val.length < Usize.max)
    (hcap : 4 * B + 2 * qLimbs notional + 8 < Usize.max) :
    fees.tiered_rate_for_notional tiers notional ⦃ result =>
      optValue result = tierRate tiers.val (absQ notional) ∧ OptFits B result ⦄ := by
  classical
  unfold fees.tiered_rate_for_notional
  by_cases hempty : tiers.val = []
  · have hemp : core.slice.Slice.is_empty tiers = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hempty]
    rw [hemp]
    simp [tierRate, ValidTiers, hempty, optValue, OptFits]
  · have hne : core.slice.Slice.is_empty tiers = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, hempty]
    rw [hne]
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind q_zero_spec
    intro zero ⟨hz, hzwf, hzl⟩
    unfold fees.tiered_rate_for_notional_loop
    apply loop.spec_decr_nat
      (measure := fun st : num.Q × opt.Opt num.Q × Std.Usize => tiers.val.length - st.2.2.val)
      (inv := fun st : num.Q × opt.Opt num.Q × Std.Usize =>
        st.2.2.val ≤ tiers.val.length ∧ QWF st.1 ∧ qLimbs st.1 ≤ B ∧
        OptFits B st.2.1 ∧
        (ValidTiersFrom 0 tiers.val ↔ ValidTiersFrom (absQ st.1) (tiers.val.drop st.2.2.val)) ∧
        remainingRate st.2.1 (tiers.val.drop st.2.2.val) (absQ notional) =
          firstTierRate tiers.val (absQ notional))
    · rintro ⟨prev, selected, i⟩ ⟨hile, hpwf, hpl, hsfit, hvalid, hremaining⟩
      dsimp only at *
      unfold fees.tiered_rate_for_notional_loop.body
      by_cases hlt : i < Slice.len tiers
      · rw [ite_eq_left hlt]
        have hi : i.val < tiers.val.length := by simpa [Slice.len] using hlt
        rw [eq_ok_of_spec_eq (Slice.index_usize_spec tiers i (by simpa [Slice.length] using hi))]
        simp only [ok_bind]
        let t := tiers.val[i.val]'hi
        have ht := hwf t (List.getElem_mem hi)
        have htrwf : QWF t.rate := ht.1.1
        have htrl : qLimbs t.rate ≤ B := le_trans (le_max_left _ _) ht.2
        have hdrop : tiers.val.drop i.val = t :: tiers.val.drop (i.val + 1) :=
          List.drop_eq_getElem_cons hi
        have hreject (hinvalid : ¬ ValidTiersFrom (absQ prev) (tiers.val.drop i.val)) :
            optValue .None = tierRate tiers.val (absQ notional) ∧ OptFits B .None := by
          have hnvalid : ¬ ValidTiers tiers.val := fun h => hinvalid (hvalid.mp h.2)
          simp [optValue, tierRate, hnvalid, OptFits]
        apply WP.spec_bind (q_is_negative_spec t.rate htrwf)
        intro negative hnegative
        by_cases hneg : negative = true
        · rw [ite_eq_left hneg, spec_ok]
          apply hreject
          intro hv
          rw [hdrop] at hv
          exact (not_lt_of_ge hv.1) (hnegative.mp hneg)
        · rw [ite_eq_right hneg]
          have hrate : 0 ≤ absQ t.rate := le_of_not_gt (fun h => hneg (hnegative.mpr h))
          cases hu : t.upper_notional with
          | None =>
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro next hnxt
            have hnext : next.val = i.val + 1 := by simpa using hnxt
            by_cases heq : next = Slice.len tiers
            · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hnlen : i.val + 1 = tiers.val.length := by
                have := congrArg UScalar.val heq
                simpa [Slice.len, hnext] using this
              apply WP.spec_bind (pick_first_rate_spec selected true t.rate)
              intro chosen hchosen
              subst chosen
              apply WP.spec_bind (fees_next_upper_spec prev .None)
              intro previous hprevious
              dsimp only at hprevious
              subst previous
              rw [spec_ok]
              refine ⟨⟨by simp [Slice.len], hpwf, hpl,
                pick_rate_fits selected true t.rate B hsfit ⟨htrwf, htrl⟩, ?_, ?_⟩, ?_⟩
              · rw [hvalid, hdrop]
                simp [Slice.len, ← hnlen, ValidTiersFrom, hu, hrate]
              · have hstep := remaining_rate_final selected t (tiers.val.drop (i.val + 1))
                  (absQ notional) hu
                rw [← hdrop] at hstep
                simpa [Slice.len, ← hnlen] using hstep.trans hremaining
              · simp [Slice.len]; omega
            · have hne : (next != Slice.len tiers) = true := by simpa only [bne_iff_ne] using heq
              rw [ite_eq_left hne, spec_ok]
              apply hreject
              intro hv
              rw [hdrop] at hv
              have htail : tiers.val.drop (i.val + 1) = [] := by simpa [ValidTiersFrom, hu] using hv.2
              have hge : tiers.val.length ≤ i.val + 1 := List.drop_eq_nil_iff.mp htail
              have hnlen : next.val = (Slice.len tiers).val := by simp [hnext, Slice.len]; omega
              exact heq (UScalar.eq_of_val_eq hnlen)
          | Some up =>
            have huwf : QWF up := by simpa [FeeTierWF, hu] using ht.1.2
            have hul : qLimbs up ≤ B := by
              have h := le_trans (le_max_right _ _) ht.2
              simpa [feeTierLimbs, hu] using h
            apply WP.spec_bind (fees_le_q_spec prev up hpwf huwf (by omega))
            intro ordered hordered
            by_cases hord : ordered = true
            · rw [ite_eq_left hord]
              have hpup : absQ prev ≤ absQ up := hordered.mp hord
              apply WP.spec_bind (q_is_positive_spec up huwf)
              intro positive hpositive
              by_cases hpos : positive = true
              · rw [ite_eq_left hpos]
                have huppos : 0 < absQ up := hpositive.mp hpos
                apply WP.spec_bind (fees_le_q_spec notional up hn huwf (by omega))
                intro covers hcovers
                apply WP.spec_bind (pick_first_rate_spec selected covers t.rate)
                intro chosen hchosen
                subst chosen
                apply WP.spec_bind (fees_next_upper_spec prev (.Some up))
                intro previous hprevious
                dsimp only at hprevious
                rw [hprevious]
                apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
                intro next hnxt
                have hnext : next.val = i.val + 1 := by simpa using hnxt
                rw [spec_ok]
                dsimp only
                refine ⟨⟨by omega, huwf, hul,
                  pick_rate_fits selected covers t.rate B hsfit ⟨htrwf, htrl⟩, ?_, ?_⟩, by omega⟩
                · rw [hvalid, hdrop, hnext]
                  simp [ValidTiersFrom, hu, hrate, hpup, huppos]
                · rw [hnext]
                  have hstep := remaining_rate_finite selected t up (tiers.val.drop (i.val + 1))
                    (absQ notional) covers hu hcovers
                  rw [← hdrop] at hstep
                  exact hstep.trans hremaining
              · rw [ite_eq_right hpos, spec_ok]
                apply hreject
                intro hv
                rw [hdrop] at hv
                simp only [ValidTiersFrom, hu] at hv
                exact hpos (hpositive.mpr hv.2.2.1)
            · rw [ite_eq_right hord, spec_ok]
              apply hreject
              intro hv
              rw [hdrop] at hv
              simp only [ValidTiersFrom, hu] at hv
              exact hord (hordered.mpr hv.2.1)
      · rw [ite_eq_right hlt, spec_ok]
        have hi : i.val = tiers.val.length := by
          have : ¬ i.val < tiers.val.length := by simpa [Slice.len] using hlt
          omega
        have hv : ValidTiers tiers.val := ⟨hempty, hvalid.mpr (by simp [hi, ValidTiersFrom])⟩
        refine ⟨?_, hsfit⟩
        have hr : optValue selected = firstTierRate tiers.val (absQ notional) := by
          cases selected <;> simpa [hi, remainingRate, firstTierRate, optValue] using hremaining
        simpa [tierRate, hv] using hr
    · dsimp only
      refine ⟨by simp, hzwf, by omega, trivial, ?_, ?_⟩
      · simp [hz]
      · simp [remainingRate]

/-- Schedule-specific input domain; tier coverage is intentionally separate from validity. -/
def ScheduleDomain (schedule : fees.FeeSchedule) (price fullPayout : ℚ) : Prop :=
  match schedule with
  | .Zero => True
  | .PerContract rate _ _ => 0 ≤ absQ rate
  | .Notional rate _ _ => 0 ≤ absQ rate ∧ 0 ≤ price
  | .Quadratic rate _ _ => 0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧ 0 ≤ price ∧ price ≤ fullPayout
  | .MinTicketPerContract rate minimum _ _ => 0 ≤ absQ rate ∧ 0 ≤ absQ minimum
  | .MinTicketNotional rate minimum _ _ => 0 ≤ absQ rate ∧ 0 ≤ absQ minimum ∧ 0 ≤ price
  | .TieredNotional tiers _ _ => 0 ≤ price ∧ ValidTiers tiers.val
  | .CarryFinancing rate periods _ _ => 0 ≤ absQ rate ∧ 0 ≤ absQ periods ∧ 0 ≤ price
  | .FlatTicket _ | .QuadraticCumulative _ _ _ _ | .QuadraticAccumulator _ _ _ => False

def OrdinaryDomain (schedule : fees.FeeSchedule) (quantity price fullPayout : ℚ) : Prop :=
  0 ≤ quantity ∧ 0 < fullPayout ∧ ScheduleDomain schedule price fullPayout

/-- The independent rational formula with every actual domain guard. It does not call Rust. -/
noncomputable def ordinaryFee (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity price fullPayout : ℚ) : Option ℚ := by
  classical
  exact if OrdinaryDomain schedule quantity price fullPayout then
    venuePerFillFee schedule hs quantity price fullPayout else none

theorem ordinary_fee_of_domain (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity price fullPayout : ℚ) (hd : OrdinaryDomain schedule quantity price fullPayout) :
    ordinaryFee schedule hs quantity price fullPayout =
      venuePerFillFee schedule hs quantity price fullPayout := by simp [ordinaryFee, hd]

private theorem rounded_fee_spec (rounding : amount.Rounding) (quantum : num.PosQ)
    (raw : num.Q) (B : Nat) (hqw : PosQWF quantum) (hrw : QWF raw)
    (hql : posQLimbs quantum ≤ B) (hrl : qLimbs raw ≤ 8 * B + 1)
    (hcap : 128 * B + 256 < Usize.max) :
    (do let fee ← amount.Rounding.apply rounding quantum raw
        ok (opt.Opt.Some fee)) ⦃ result =>
      optValue result = some ((absRounding rounding).apply (absQuantum quantum hqw) (absQ raw)) ∧
        OptFits (16 * B + 32) result ⦄ := by
  apply WP.spec_bind (rounding_apply_spec rounding quantum raw hqw hrw (by omega))
  intro fee ⟨hv, hw, hl⟩
  rw [spec_ok]
  exact ⟨congrArg some hv, hw, by omega⟩

private theorem rounded_minimum_spec (rounding : amount.Rounding) (quantum : num.PosQ)
    (raw minimum : num.Q) (B : Nat) (hqw : PosQWF quantum) (hrw : QWF raw) (hmw : QWF minimum)
    (hql : posQLimbs quantum ≤ B) (hrl : qLimbs raw ≤ 8 * B + 1) (hml : qLimbs minimum ≤ B)
    (hcap : 128 * B + 256 < Usize.max) :
    (do let rounded ← amount.Rounding.apply rounding quantum raw
        let fee ← num.Q.max rounded minimum
        ok (opt.Opt.Some fee)) ⦃ result =>
      optValue result = some (max (absQ minimum)
        ((absRounding rounding).apply (absQuantum quantum hqw) (absQ raw))) ∧
        OptFits (16 * B + 32) result ⦄ := by
  apply WP.spec_bind (rounding_apply_spec rounding quantum raw hqw hrw (by omega))
  intro rounded ⟨hr, hrwf, hrlimbs⟩
  apply WP.spec_bind (q_max_spec rounded minimum hrwf hmw (by omega))
  intro fee ⟨hv, hw, hl⟩
  rw [spec_ok]
  refine ⟨?_, hw, by omega⟩
  simp [optValue, hv, hr, max_comm]

private theorem fold_max_bounds {α : Type} (f : α → Nat) (xs : List α) (initial : Nat) :
    initial ≤ xs.foldl (fun a x => max a (f x)) initial ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun a x => max a (f x)) initial := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hmax, htail⟩ := ih (max initial (f x))
    refine ⟨le_trans (le_max_left _ _) hmax, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with heq | hmem
    · subst y
      exact le_trans (le_max_right _ _) hmax
    · exact htail y hmem

/-- Complete refinement of all eight per-execution schedules, including every domain rejection
and uncovered tier. Only representation and machine bounds are assumptions. -/
theorem fill_fee_spec (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity price fullPayout : num.Q) (B : Nat) (hper : IsPerFillSchedule schedule)
    (hqw : QWF quantity) (hpw : QWF price) (hfw : QWF fullPayout)
    (hsl : feeScheduleLimbs schedule ≤ B) (hql : qLimbs quantity ≤ B)
    (hpl : qLimbs price ≤ B) (hfl : qLimbs fullPayout ≤ B)
    (htier : tierLenOk schedule) (hcap : 128 * B + 256 < Usize.max) :
    fees.fill_fee schedule quantity price fullPayout ⦃ result =>
      optValue result = ordinaryFee schedule hs (absQ quantity) (absQ price) (absQ fullPayout) ∧
        OptFits (16 * B + 32) result ⦄ := by
  classical
  unfold fees.fill_fee
  apply WP.spec_bind (q_is_negative_spec quantity hqw)
  intro negative hnegative
  by_cases hnegativeTrue : negative = true
  · rw [ite_eq_left hnegativeTrue, spec_ok]
    have hneg : ¬ 0 ≤ absQ quantity := not_le.mpr (hnegative.mp hnegativeTrue)
    simp [optValue, ordinaryFee, OrdinaryDomain, hneg, OptFits]
  · rw [ite_eq_right hnegativeTrue]
    have hq0 : 0 ≤ absQ quantity := le_of_not_gt (fun h => hnegativeTrue (hnegative.mpr h))
    apply WP.spec_bind (q_is_positive_spec fullPayout hfw)
    intro positive hpositive
    by_cases hpositiveTrue : positive = true
    · rw [ite_eq_left hpositiveTrue]
      have hF : 0 < absQ fullPayout := hpositive.mp hpositiveTrue
      cases schedule with
      | Zero =>
        apply WP.spec_bind q_zero_spec
        intro fee ⟨hv, hw, hl⟩
        rw [spec_ok]
        exact ⟨by simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF,
          venuePerFillFee, hv], hw, by omega⟩
      | PerContract rate rounding quantum =>
        have hrl : qLimbs rate ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hqtl : posQLimbs quantum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        apply WP.spec_bind (q_is_negative_spec rate hs.1)
        intro negativeRate hnegativeRate
        by_cases hn : negativeRate = true
        · rw [ite_eq_left hn, spec_ok]
          have hrbad : ¬ 0 ≤ absQ rate := not_le.mpr (hnegativeRate.mp hn)
          simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hrbad, OptFits]
        · rw [ite_eq_right hn]
          have hr : 0 ≤ absQ rate := le_of_not_gt (fun h => hn (hnegativeRate.mpr h))
          apply WP.spec_bind (q_mul_spec rate quantity hs.1 hqw (by omega))
          intro raw ⟨hrv, hrw, hrlimbs⟩
          refine spec_mono (rounded_fee_spec rounding quantum raw B hs.2 hrw hqtl (by omega) hcap) ?_
          intro result ⟨hv, hf⟩
          exact ⟨by simpa [ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hr,
            venuePerFillFee, hrv] using hv, hf⟩
      | Notional rate rounding quantum =>
        have hrl : qLimbs rate ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hqtl : posQLimbs quantum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        apply WP.spec_bind (q_is_negative_spec rate hs.1)
        intro negativeRate hnegativeRate
        by_cases hn : negativeRate = true
        · rw [ite_eq_left hn, spec_ok]
          have hrbad : ¬ 0 ≤ absQ rate := not_le.mpr (hnegativeRate.mp hn)
          simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hrbad, OptFits]
        · rw [ite_eq_right hn]
          have hr : 0 ≤ absQ rate := le_of_not_gt (fun h => hn (hnegativeRate.mpr h))
          apply WP.spec_bind (q_is_negative_spec price hpw)
          intro negativePrice hnegativePrice
          by_cases hpneg : negativePrice = true
          · rw [ite_eq_left hpneg, spec_ok]
            have hpbad : ¬ 0 ≤ absQ price := not_le.mpr (hnegativePrice.mp hpneg)
            simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hpbad, OptFits]
          · rw [ite_eq_right hpneg]
            have hp : 0 ≤ absQ price := le_of_not_gt (fun h => hpneg (hnegativePrice.mpr h))
            apply WP.spec_bind (q_mul_spec rate quantity hs.1 hqw (by omega))
            intro product ⟨hv, hw, hl⟩
            apply WP.spec_bind (q_mul_spec product price hw hpw (by omega))
            intro raw ⟨hrv, hrw, hrlimbs⟩
            refine spec_mono (rounded_fee_spec rounding quantum raw B hs.2 hrw hqtl (by omega) hcap) ?_
            intro result ⟨hresult, hf⟩
            exact ⟨by simpa [ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hr, hp,
              venuePerFillFee, hrv, hv] using hresult, hf⟩
      | Quadratic rate rounding quantum =>
        have hrl : qLimbs rate ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hqtl : posQLimbs quantum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        apply WP.spec_bind (fees_raw_quadratic_fee_spec rate quantity price fullPayout
          hs.1 hqw hpw hfw (by omega))
        intro raw hraw
        cases raw with
        | None =>
          rw [spec_ok]
          have hbad : ¬ (0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧ 0 ≤ absQ price ∧
              absQ price ≤ absQ fullPayout) := by
            rintro ⟨hr0, hr1, hp0, hpF⟩
            exact hraw ⟨hr0, hr1, hq0, hp0, hpF, hF⟩
          simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hbad, OptFits]
        | Some raw =>
          dsimp only
          obtain ⟨hr0, hr1, _, hp0, hpF, _, hrw, hrlimbs, hrv⟩ := hraw
          refine spec_mono (rounded_fee_spec rounding quantum raw B hs.2 hrw hqtl (by omega) hcap) ?_
          intro result ⟨hv, hf⟩
          exact ⟨by simpa [ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hr0, hr1,
            hp0, hpF, venuePerFillFee, hrv] using hv, hf⟩
      | QuadraticCumulative rate rounding quantum rebate => exact False.elim hper
      | QuadraticAccumulator rate tradeQuantum precision => exact False.elim hper
      | FlatTicket fee => exact False.elim hper
      | MinTicketPerContract rate minimum rounding quantum =>
        have hrl : qLimbs rate ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hml : qLimbs minimum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hqtl : posQLimbs quantum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        apply WP.spec_bind (q_is_negative_spec rate hs.1)
        intro negativeRate hnegativeRate
        by_cases hn : negativeRate = true
        · rw [ite_eq_left hn, spec_ok]
          have hrbad : ¬ 0 ≤ absQ rate := not_le.mpr (hnegativeRate.mp hn)
          simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hrbad, OptFits]
        · rw [ite_eq_right hn]
          have hr : 0 ≤ absQ rate := le_of_not_gt (fun h => hn (hnegativeRate.mpr h))
          apply WP.spec_bind (q_is_negative_spec minimum hs.2.1)
          intro negativeMinimum hnegativeMinimum
          by_cases hmneg : negativeMinimum = true
          · rw [ite_eq_left hmneg, spec_ok]
            have hmbad : ¬ 0 ≤ absQ minimum := not_le.mpr (hnegativeMinimum.mp hmneg)
            simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hmbad, OptFits]
          · rw [ite_eq_right hmneg]
            have hm : 0 ≤ absQ minimum := le_of_not_gt (fun h => hmneg (hnegativeMinimum.mpr h))
            apply WP.spec_bind (q_is_zero_spec quantity hqw)
            intro zero hzero
            by_cases hz : zero = true
            · rw [ite_eq_left hz]
              apply WP.spec_bind q_zero_spec
              intro fee ⟨hv, hw, hl⟩
              rw [spec_ok]
              exact ⟨by simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hF,
                hr, hm, venuePerFillFee, hzero.mp hz, hv], hw, by omega⟩
            · rw [ite_eq_right hz]
              have hqne : absQ quantity ≠ 0 := fun h => hz (hzero.mpr h)
              apply WP.spec_bind (q_mul_spec rate quantity hs.1 hqw (by omega))
              intro raw ⟨hrv, hrw, hrlimbs⟩
              refine spec_mono (rounded_minimum_spec rounding quantum raw minimum B hs.2.2 hrw
                hs.2.1 hqtl (by omega) hml hcap) ?_
              intro result ⟨hv, hf⟩
              exact ⟨by simpa [ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hr, hm,
                venuePerFillFee, hqne, hrv] using hv, hf⟩
      | MinTicketNotional rate minimum rounding quantum =>
        have hrl : qLimbs rate ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hml : qLimbs minimum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hqtl : posQLimbs quantum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        apply WP.spec_bind (q_is_negative_spec rate hs.1)
        intro negativeRate hnegativeRate
        by_cases hn : negativeRate = true
        · rw [ite_eq_left hn, spec_ok]
          have hrbad : ¬ 0 ≤ absQ rate := not_le.mpr (hnegativeRate.mp hn)
          simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hrbad, OptFits]
        · rw [ite_eq_right hn]
          have hr : 0 ≤ absQ rate := le_of_not_gt (fun h => hn (hnegativeRate.mpr h))
          apply WP.spec_bind (q_is_negative_spec minimum hs.2.1)
          intro negativeMinimum hnegativeMinimum
          by_cases hmneg : negativeMinimum = true
          · rw [ite_eq_left hmneg, spec_ok]
            have hmbad : ¬ 0 ≤ absQ minimum := not_le.mpr (hnegativeMinimum.mp hmneg)
            simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hmbad, OptFits]
          · rw [ite_eq_right hmneg]
            have hm : 0 ≤ absQ minimum := le_of_not_gt (fun h => hmneg (hnegativeMinimum.mpr h))
            apply WP.spec_bind (q_is_negative_spec price hpw)
            intro negativePrice hnegativePrice
            by_cases hpneg : negativePrice = true
            · rw [ite_eq_left hpneg, spec_ok]
              have hpbad : ¬ 0 ≤ absQ price := not_le.mpr (hnegativePrice.mp hpneg)
              simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hpbad, OptFits]
            · rw [ite_eq_right hpneg]
              have hp : 0 ≤ absQ price := le_of_not_gt (fun h => hpneg (hnegativePrice.mpr h))
              apply WP.spec_bind (q_is_zero_spec quantity hqw)
              intro zero hzero
              by_cases hz : zero = true
              · rw [ite_eq_left hz]
                apply WP.spec_bind q_zero_spec
                intro fee ⟨hv, hw, hl⟩
                rw [spec_ok]
                exact ⟨by simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hF,
                  hr, hm, hp, venuePerFillFee, hzero.mp hz, hv], hw, by omega⟩
              · rw [ite_eq_right hz]
                have hqne : absQ quantity ≠ 0 := fun h => hz (hzero.mpr h)
                apply WP.spec_bind (q_mul_spec rate quantity hs.1 hqw (by omega))
                intro product ⟨hv, hw, hl⟩
                apply WP.spec_bind (q_mul_spec product price hw hpw (by omega))
                intro raw ⟨hrv, hrw, hrlimbs⟩
                refine spec_mono (rounded_minimum_spec rounding quantum raw minimum B hs.2.2 hrw
                  hs.2.1 hqtl (by omega) hml hcap) ?_
                intro result ⟨hresult, hf⟩
                exact ⟨by simpa [ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hr, hm, hp,
                  venuePerFillFee, hqne, hrv, hv] using hresult, hf⟩
      | TieredNotional tiers rounding quantum =>
        have hqtl : posQLimbs quantum ≤ B := le_trans (le_max_right _ _) hsl
        have hfold : tiers.val.foldl (fun a t => max a (feeTierLimbs t)) 0 ≤ B :=
          le_trans (le_max_left _ _) hsl
        have htiers : ∀ t ∈ (alloc.vec.Vec.deref tiers).val, FeeTierWF t ∧ feeTierLimbs t ≤ B := by
          intro t ht
          have hmember : t ∈ tiers.val := by simpa [alloc.vec.Vec.deref] using ht
          exact ⟨hs.1 t hmember, le_trans ((fold_max_bounds feeTierLimbs tiers.val 0).2 t hmember) hfold⟩
        apply WP.spec_bind (q_is_negative_spec price hpw)
        intro negativePrice hnegativePrice
        by_cases hpneg : negativePrice = true
        · rw [ite_eq_left hpneg, spec_ok]
          have hpbad : ¬ 0 ≤ absQ price := not_le.mpr (hnegativePrice.mp hpneg)
          simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hpbad, OptFits]
        · rw [ite_eq_right hpneg]
          have hp : 0 ≤ absQ price := le_of_not_gt (fun h => hpneg (hnegativePrice.mpr h))
          apply WP.spec_bind (q_mul_spec quantity price hqw hpw (by omega))
          intro notional ⟨hnv, hnw, hnl⟩
          apply WP.spec_bind (tiered_rate_for_notional_spec (alloc.vec.Vec.deref tiers) notional B
            htiers hnw (by simpa [tierLenOk, alloc.vec.Vec.deref] using htier) (by omega))
          intro selected hselected
          cases selected with
          | None =>
            rw [spec_ok]
            refine ⟨?_, trivial⟩
            by_cases hv : ValidTiers tiers.val
            · have hnone : firstTierRate tiers.val (absQ quantity * absQ price) = none := by
                simpa [optValue, tierRate, alloc.vec.Vec.deref, hv, hnv] using hselected.1.symm
              simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hp, hv,
                venuePerFillFee, hnone]
            · simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hp, hv]
          | Some rate =>
            dsimp only
            have hvalid : ValidTiers tiers.val := by
              by_contra hbad
              have heq := hselected.1
              simp [optValue, tierRate, alloc.vec.Vec.deref, hbad] at heq
            have hfirst : firstTierRate tiers.val (absQ quantity * absQ price) = some (absQ rate) := by
              simpa [optValue, tierRate, alloc.vec.Vec.deref, hvalid, hnv] using hselected.1.symm
            apply WP.spec_bind (q_mul_spec rate notional hselected.2.1 hnw (by
              have hrate : qLimbs rate ≤ B := hselected.2.2
              omega))
            intro raw ⟨hrv, hrw, hrlimbs⟩
            have hrate : qLimbs rate ≤ B := hselected.2.2
            refine spec_mono (rounded_fee_spec rounding quantum raw B hs.2 hrw hqtl (by omega) hcap) ?_
            intro result ⟨hresult, hf⟩
            exact ⟨by simpa [ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hp, hvalid,
              venuePerFillFee, hfirst, hrv, hnv] using hresult, hf⟩
      | CarryFinancing rate periods rounding quantum =>
        have hrl : qLimbs rate ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hperiodl : qLimbs periods ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        have hqtl : posQLimbs quantum ≤ B := by simp only [feeScheduleLimbs] at hsl; omega
        apply WP.spec_bind (q_is_negative_spec rate hs.1)
        intro negativeRate hnegativeRate
        by_cases hn : negativeRate = true
        · rw [ite_eq_left hn, spec_ok]
          have hrbad : ¬ 0 ≤ absQ rate := not_le.mpr (hnegativeRate.mp hn)
          simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hrbad, OptFits]
        · rw [ite_eq_right hn]
          have hr : 0 ≤ absQ rate := le_of_not_gt (fun h => hn (hnegativeRate.mpr h))
          apply WP.spec_bind (q_is_negative_spec periods hs.2.1)
          intro negativePeriods hnegativePeriods
          by_cases hmneg : negativePeriods = true
          · rw [ite_eq_left hmneg, spec_ok]
            have hmbad : ¬ 0 ≤ absQ periods := not_le.mpr (hnegativePeriods.mp hmneg)
            simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hmbad, OptFits]
          · rw [ite_eq_right hmneg]
            have hm : 0 ≤ absQ periods := le_of_not_gt (fun h => hmneg (hnegativePeriods.mpr h))
            apply WP.spec_bind (q_is_negative_spec price hpw)
            intro negativePrice hnegativePrice
            by_cases hpneg : negativePrice = true
            · rw [ite_eq_left hpneg, spec_ok]
              have hpbad : ¬ 0 ≤ absQ price := not_le.mpr (hnegativePrice.mp hpneg)
              simp [optValue, ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hpbad, OptFits]
            · rw [ite_eq_right hpneg]
              have hp : 0 ≤ absQ price := le_of_not_gt (fun h => hpneg (hnegativePrice.mpr h))
              apply WP.spec_bind (q_mul_spec rate periods hs.1 hs.2.1 (by omega))
              intro product ⟨hv, hw, hl⟩
              apply WP.spec_bind (q_mul_spec product quantity hw hqw (by omega))
              intro amount ⟨hav, haw, hal⟩
              apply WP.spec_bind (q_mul_spec amount price haw hpw (by omega))
              intro raw ⟨hrv, hrw, hrlimbs⟩
              refine spec_mono (rounded_fee_spec rounding quantum raw B hs.2.2 hrw hqtl (by omega) hcap) ?_
              intro result ⟨hresult, hf⟩
              exact ⟨by simpa [ordinaryFee, OrdinaryDomain, ScheduleDomain, hq0, hF, hr, hm, hp,
                venuePerFillFee, hrv, hav, hv] using hresult, hf⟩
    · rw [ite_eq_right hpositiveTrue, spec_ok]
      have hFbad : ¬ 0 < absQ fullPayout := fun h => hpositiveTrue (hpositive.mpr h)
      simp [optValue, ordinaryFee, OrdinaryDomain, hFbad, OptFits]

end SemArb.Realization.OrdinaryFee
