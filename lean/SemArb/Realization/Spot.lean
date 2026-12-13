import SemArb.Realization.Conservation

/-!
# Fully funded physical delivery

The two principal postings are opposite at the execution price. Reusing
cash at another venue additionally requires its actual custody transition.
A disposal's worst quote loss includes acquisition basis even when all
sale proceeds remain locked.
-/

set_option autoImplicit false
namespace SemArb.Realization.Spot

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers

def ExchangeSpec (side : schema.Side) (quantity units price : ℚ) :
    opt.Opt funding.spot.SpotExchange → Prop
  | .None => quantity ≤ 0 ∨ units ≤ 0 ∨ price ≤ 0
  | .Some e => 0 < quantity ∧ 0 < units ∧ 0 < price ∧ QWF e.base ∧ QWF e.quote ∧
      absQ e.base = (match side with | .Buy => quantity * units | .Sell => -(quantity * units)) ∧
      absQ e.quote + absQ e.base * price = 0

theorem spot_exchange_spec (side : schema.Side) (quantity units price : num.Q)
    (hq : QWF quantity) (hu : QWF units) (hp : QWF price)
    (hcap : 2 * (qLimbs quantity + qLimbs units + qLimbs price) + 2 < Usize.max) :
    funding.spot.spot_exchange side quantity units price ⦃ r =>
      ExchangeSpec side (absQ quantity) (absQ units) (absQ price) r ⦄ := by
  unfold funding.spot.spot_exchange
  apply WP.spec_bind (q_is_positive_spec quantity hq)
  intro positive h
  by_cases h₁ : positive = true
  · rw [ite_eq_left h₁]
    apply WP.spec_bind (q_is_positive_spec units hu)
    intro unitPos g
    by_cases h₂ : unitPos = true
    · rw [ite_eq_left h₂]
      apply WP.spec_bind (q_is_positive_spec price hp)
      intro pricePos f
      by_cases h₃ : pricePos = true
      · rw [ite_eq_left h₃]
        apply WP.spec_bind (q_mul_spec quantity units hq hu (by omega))
        rintro lot ⟨hl, hwf, hsize⟩
        cases side with
        | Buy =>
          simp only [ok_bind]
          apply WP.spec_bind (q_mul_spec lot price hwf hp (by omega))
          rintro cost ⟨hc, hcwf, _⟩
          apply WP.spec_bind (q_neg_spec cost hcwf)
          rintro paid ⟨hd, hdwf, _⟩
          rw [spec_ok]
          refine ⟨h.mp h₁, g.mp h₂, f.mp h₃, hwf, hdwf, hl, ?_⟩
          change absQ paid + absQ lot * absQ price = 0
          rw [hd, hc, neg_add_cancel]
        | Sell =>
          apply WP.spec_bind (q_neg_spec lot hwf)
          rintro base ⟨hb, hbwf, hbsize⟩
          apply WP.spec_bind (q_mul_spec base price hbwf hp (by omega))
          rintro cost ⟨hc, hcwf, _⟩
          apply WP.spec_bind (q_neg_spec cost hcwf)
          rintro received ⟨hd, hdwf, _⟩
          rw [spec_ok]
          refine ⟨h.mp h₁, g.mp h₂, f.mp h₃, hbwf, hdwf, hb.trans (congrArg Neg.neg hl), ?_⟩
          change absQ received + absQ base * absQ price = 0
          rw [hd, hc, neg_add_cancel]
      · rw [ite_eq_right h₃, spec_ok]
        exact Or.inr (Or.inr (le_of_not_gt fun p => h₃ (f.mpr p)))
    · rw [ite_eq_right h₂, spec_ok]
      exact Or.inr (Or.inl (le_of_not_gt fun p => h₂ (g.mpr p)))
  · rw [ite_eq_right h₁, spec_ok]
    exact Or.inl (le_of_not_gt fun p => h₁ (h.mpr p))

def BasisValid (base charge : ℚ) (basis : opt.Opt num.Q) : Prop :=
  0 ≤ charge ∧ match basis with
    | .None => base = 0
    | .Some cost => 0 < base ∧ 0 ≤ absQ cost

def BasisAmount : opt.Opt num.Q → ℚ
  | .None => 0
  | .Some cost => absQ cost

def LossSpec (base charge : ℚ) (basis : opt.Opt num.Q) : opt.Opt num.Q → Prop
  | .None => ¬ BasisValid base charge basis
  | .Some loss => BasisValid base charge basis ∧ QWF loss ∧
      absQ loss = charge + BasisAmount basis

theorem spot_loss_spec (r : funding.spot.SpotReserve) (basis : opt.Opt num.Q)
    (hb : QWF r.base) (hq : QWF r.quote)
    (cost : ∀ q, basis = .Some q →
      QWF q ∧ 2 * (qLimbs r.quote + qLimbs q) + 4 < Usize.max) :
    funding.spot.spot_loss r basis ⦃ result =>
      LossSpec (absQ r.base) (absQ r.quote) basis result ⦄ := by
  unfold funding.spot.spot_loss
  apply WP.spec_bind (q_is_negative_spec r.base hb)
  intro negBase hn
  by_cases ha : negBase = true
  · rw [ite_eq_left ha, spec_ok]
    have h := hn.mp ha
    cases basis <;> simp only [LossSpec, BasisValid] <;> rintro ⟨_, he⟩
    · exact (ne_of_lt h) he
    · exact (not_lt_of_ge (le_of_lt h)) he.1
  rw [ite_eq_right ha]
  have hbase : 0 ≤ absQ r.base := le_of_not_gt fun h => ha (hn.mpr h)
  apply WP.spec_bind (q_is_negative_spec r.quote hq)
  intro negQuote hg
  by_cases hc : negQuote = true
  · rw [ite_eq_left hc, spec_ok]
    exact fun h => (not_lt_of_ge h.1) (hg.mp hc)
  rw [ite_eq_right hc]
  have hquote : 0 ≤ absQ r.quote := le_of_not_gt fun h => hc (hg.mpr h)
  apply WP.spec_bind (q_is_zero_spec r.base hb)
  intro zero hz
  by_cases he : zero = true
  · rw [ite_eq_left he]
    cases basis with
    | None =>
      rw [q_clone_eq]
      simp only [ok_bind, spec_ok]
      exact ⟨⟨hquote, hz.mp he⟩, hq, (add_zero _).symm⟩
    | Some q =>
      rw [spec_ok]
      exact fun h => (ne_of_gt h.2.1) (hz.mp he)
  rw [ite_eq_right he]
  have pos : 0 < absQ r.base := lt_of_le_of_ne hbase (fun h => he (hz.mpr h.symm))
  cases basis with
  | None =>
    rw [spec_ok]
    exact fun h => (ne_of_gt pos) h.2
  | Some q =>
    obtain ⟨hwf, hcap⟩ := cost q rfl
    apply WP.spec_bind (q_is_negative_spec q hwf)
    intro negative h
    by_cases bad : negative = true
    · rw [ite_eq_left bad, spec_ok]
      exact fun witness => (not_lt_of_ge witness.2.2) (h.mp bad)
    rw [ite_eq_right bad]
    apply WP.spec_bind (q_add_spec r.quote q hq hwf hcap)
    rintro amount ⟨amount_eq, hvalid, _⟩
    rw [spec_ok]
    exact ⟨⟨hquote, pos, le_of_not_gt fun n => bad (h.mpr n)⟩, hvalid, amount_eq⟩

/-! ## Quote reservation and spendable recovery -/

def reserve (count first rest : ℚ) : ℚ :=
  max first 0 + (count - 1) * max rest 0

/-- One order ticket can occur anywhere in the prefix. Once that
fragment is singled out, all other fragments retain their variable
charges. No reservation relies on a later credit. -/
theorem prefix_covered {count k first rest debit : ℚ}
    (hk : 1 ≤ k) (hcount : k ≤ count) (bound : debit ≤ first + (k - 1) * rest) :
    debit ≤ reserve count first rest := by
  exact bound.trans (add_le_add (le_max_left _ _)
    ((mul_le_mul_of_nonneg_left (le_max_left rest 0) (sub_nonneg.mpr hk)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hcount 1) (le_max_right rest 0))))

theorem net_sale_reconciles (count first rest : ℚ) (hc : 1 ≤ count) :
    0 ≤ reserve count first rest - (first + (count - 1) * rest) ∧
    reserve count first rest - (reserve count first rest - (first + (count - 1) * rest)) =
      first + (count - 1) * rest := by
  exact ⟨sub_nonneg.mpr (prefix_covered hc le_rfl le_rfl), by ring⟩

def Settled (side : schema.Side) (net : Bool) (units quantity count first rest proceeds : ℚ)
    (part : funding.spot.SpotPartition) : Prop :=
  QWF part.reserve.quote ∧ QWF part.reserve.base ∧ QWF part.recovered_quote ∧
  absQ part.reserve.quote = reserve count first rest ∧
  match side with
  | .Buy => absQ part.reserve.base = 0 ∧ absQ part.recovered_quote = 0
  | .Sell => absQ part.reserve.base = quantity * units ∧
      absQ part.recovered_quote = if net then reserve count first rest - (first + (count - 1) * rest)
        else count * proceeds

theorem settlement_spec (o : funding.OrderSpec) (units count lot first rest : num.Q)
    (grid : num.PosQ) (net : Bool) (hg : PosQWF grid)
    (hq : QWF o.quantity) (hl : QWF o.limit) (hu : QWF units) (hn : QWF count)
    (ha : QWF lot) (hf : QWF first) (hr : QWF rest)
    (cap : 8 * (qLimbs o.quantity + qLimbs o.limit + qLimbs units + qLimbs count +
      qLimbs lot + qLimbs first + qLimbs rest + posQLimbs grid) + 32 < Usize.max) :
    funding.spot.settlement o units count lot grid net (first, rest) ⦃ part =>
      Settled o.side net (absQ units) (absQ o.quantity) (absQ count) (absQ first) (absQ rest)
        ((absRounding .Down).apply (absQuantum grid hg) (absQ lot * absQ o.limit)) part ⦄ := by
  unfold funding.spot.settlement
  apply WP.spec_bind q_one_spec
  rintro one ⟨eo, ho, so⟩
  apply WP.spec_bind (q_sub_spec count one hn ho (by omega))
  rintro tail ⟨et, ht, st⟩
  apply WP.spec_bind q_zero_spec
  rintro zero ⟨ez, hz, sz⟩
  apply WP.spec_bind (q_max_spec first zero hf hz (by omega))
  rintro a ⟨ea, wa, sa⟩
  apply WP.spec_bind (q_max_spec rest zero hr hz (by omega))
  rintro b ⟨eb, wb, sb⟩
  apply WP.spec_bind (q_mul_spec tail b ht wb (by omega))
  rintro v ⟨ev, wv, sv⟩
  apply WP.spec_bind (q_add_spec a v wa wv (by omega))
  rintro quote ⟨eq, wq, sq⟩
  have value : absQ quote = reserve (absQ count) (absQ first) (absQ rest) := by
    rw [eq, ea, ev, et, eb, ez, eo]
    rfl
  cases side : o.side with
  | Buy =>
    rw [spec_ok]
    exact ⟨wq, hz, hz, value, ez, ez⟩
  | Sell =>
    have credit :
        (if net then do
          let future ← num.Q.mul tail rest
          let total ← num.Q.add first future
          num.Q.sub quote total
        else do
          let gross ← num.Q.mul lot o.limit
          let oneLot ← amount.Rounding.apply .Down grid gross
          num.Q.mul count oneLot) ⦃ result => QWF result ∧ absQ result =
            if net then reserve (absQ count) (absQ first) (absQ rest) -
              (absQ first + (absQ count - 1) * absQ rest)
            else absQ count * (absRounding .Down).apply (absQuantum grid hg) (absQ lot * absQ o.limit) ⦄ := by
      by_cases h : net = true
      · simp only [h, ↓reduceIte]
        apply WP.spec_bind (q_mul_spec tail rest ht hr (by omega))
        rintro x ⟨ex, wx, sx⟩
        apply WP.spec_bind (q_add_spec first x hf wx (by omega))
        rintro y ⟨ey, wy, sy⟩
        refine spec_mono (q_sub_spec quote y wq wy (by omega)) ?_
        rintro z ⟨e, w, _⟩
        exact ⟨w, by rw [e, value, ey, ex, et, eo]⟩
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (q_mul_spec lot o.limit ha hl (by omega))
      rintro x ⟨ex, wx, sx⟩
      apply WP.spec_bind (rounding_apply_spec .Down grid x hg wx (by omega))
      rintro y ⟨ey, wy, sy⟩
      refine spec_mono (q_mul_spec count y hn wy (by omega)) ?_
      rintro z ⟨e, w, _⟩
      exact ⟨w, by rw [e, ey, ex]⟩
    apply WP.spec_bind credit
    rintro recovered ⟨wc, ec⟩
    apply WP.spec_bind (q_mul_spec o.quantity units hq hu (by omega))
    rintro base ⟨ebase, wbase, _⟩
    rw [spec_ok]
    exact ⟨wq, wbase, wc, value, ebase, ec⟩

/-- Custody and economic valuation project the identical partition. -/
theorem spot_reserve_agrees (order : funding.OrderSpec) (units : num.Q)
    (schedules : Slice fees.FeeSchedule) (grid : num.PosQ)
    (high : opt.Opt num.Q) (net : Bool) (r : opt.Opt funding.spot.SpotPartition)
    (h : funding.spot.spot_partition order units schedules grid high net = ok r) :
    funding.spot.spot_reserve order units schedules grid high net =
      ok (match r with | .None => .None | .Some p => .Some p.reserve) := by
  unfold funding.spot.spot_reserve
  cases r <;> simp only [h, ok_bind]

/-! ## Cash awards paid in full -/

open SemArb.Realization.Conservation

def PremiumClaim (side : schema.Side) (multiplier quantity : ℚ)
    (result : certificate.Verdict conservation.ClaimPosition) : Prop :=
  if 0 < multiplier then
    match side with
    | .Buy => LongClaimSpec quantity result
    | .Sell => result = .Rejected .InvalidBasis
  else result = .Rejected .InvalidBasis

/-- Only a prepaid acquisition produces a cash claim. Each contract
owns one award, even when the quote multiplier differs from one. -/
theorem premium_position_spec (side : schema.Side) (m q : num.Q)
    (hm : QWF m) (hq : QWF q) :
    funding.AwardFunding.position (.Premium m) side q ⦃ r =>
      PremiumClaim side (absQ m) (absQ q) r ⦄ := by
  simp only [funding.AwardFunding.position]
  apply WP.spec_bind (q_is_positive_spec m hm)
  intro pos hp
  by_cases h : pos = true
  · rw [ite_eq_left h]
    cases side with
    | Buy =>
      have hs : schema.Side.Insts.CoreCmpPartialEqSide.eq .Buy .Sell = ok false := by
        simp [schema.Side.Insts.CoreCmpPartialEqSide.eq, schema.Side.read_discriminant]
      simp only [hs, ok_bind, Bool.false_eq_true, ↓reduceIte, PremiumClaim, hp.mp h]
      exact long_claim_spec q hq
    | Sell =>
      have hs : schema.Side.Insts.CoreCmpPartialEqSide.eq .Sell .Sell = ok true := by
        simp [schema.Side.Insts.CoreCmpPartialEqSide.eq, schema.Side.read_discriminant]
      simp [hs, spec_ok, PremiumClaim, hp.mp h]
  · rw [ite_eq_right h, spec_ok]
    simp [PremiumClaim, mt hp.mpr h]

def PremiumOutlay (side : schema.Side) (m price : ℚ) : opt.Opt num.Q → Prop
  | .None => m ≤ 0 ∨ price < 0 ∨ side = .Sell
  | .Some q => 0 < m ∧ 0 ≤ price ∧ side = .Buy ∧ QWF q ∧ absQ q = price * m

theorem premium_outlay_spec (side : schema.Side) (m price : num.Q)
    (hm : QWF m) (hp : QWF price)
    (hcap : 2 * (qLimbs price + qLimbs m) + 2 < Usize.max) :
    funding.AwardFunding.outlay (.Premium m) side price ⦃ r =>
      PremiumOutlay side (absQ m) (absQ price) r ⦄ := by
  simp only [funding.AwardFunding.outlay]
  apply WP.spec_bind (q_is_positive_spec m hm)
  intro pos mp
  by_cases h : pos = true
  · rw [ite_eq_left h]
    apply WP.spec_bind (q_is_negative_spec price hp)
    intro neg priceNeg
    by_cases hneg : neg = true
    · rw [ite_eq_left hneg, spec_ok]
      exact Or.inr (Or.inl (priceNeg.mp hneg))
    rw [ite_eq_right hneg]
    cases side with
    | Buy =>
      have hs : schema.Side.Insts.CoreCmpPartialEqSide.eq .Buy .Sell = ok false := by
        simp [schema.Side.Insts.CoreCmpPartialEqSide.eq, schema.Side.read_discriminant]
      simp only [hs, ok_bind, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (q_mul_spec price m hp hm hcap)
      rintro cost ⟨hc, wf, _⟩
      rw [spec_ok]
      exact ⟨mp.mp h, le_of_not_gt (mt priceNeg.mpr hneg), rfl, wf, hc⟩
    | Sell =>
      have hs : schema.Side.Insts.CoreCmpPartialEqSide.eq .Sell .Sell = ok true := by
        simp [schema.Side.Insts.CoreCmpPartialEqSide.eq, schema.Side.read_discriminant]
      simp only [hs, ok_bind, ↓reduceIte, spec_ok]
      exact Or.inr (Or.inr rfl)
  · rw [ite_eq_right h, spec_ok]
    exact Or.inl (le_of_not_gt (mt mp.mpr h))

/-- Prepaid admission and custody take exactly the gross quote reserve
from the same fill partition. Selling obtains no permission from it. -/
theorem premium_debit_spec (order : funding.OrderSpec) (m : num.Q)
    (fees : Slice exact.fees.FeeSchedule) (grid : num.PosQ)
    (r : opt.Opt funding.spot.SpotPartition)
    (h : funding.spot.spot_partition order m fees grid .None false = ok r) :
    funding.AwardFunding.debit (.Premium m) order fees grid =
      ok (match order.side, r with
        | .Buy, .Some p => .Some p.reserve.quote
        | _, _ => .None) := by
  have reserve := spot_reserve_agrees order m fees grid .None false r h
  cases side : order.side <;> cases r <;>
    simp [funding.AwardFunding.debit, funding.paid_award_debit, side, reserve]

end SemArb.Realization.Spot
