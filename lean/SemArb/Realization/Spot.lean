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

/-! ## Composite multi-component linear fill fees (`FeeSchedule::Composite`) -/

/-- Quantity basis for one `FeeComponent` on a linear/futures fill: per-contract components
charge on listing quantity `qty`, notional/ticket/carry components charge on delivered
quantity `base = qty * units`, and binary quadratic components are refused (`none`). -/
def componentChargeQuantity (part : fees.FeeComponent) (qty base : ℚ) : Option ℚ :=
  match part with
  | .PerContract _ _ _ | .MinTicketPerContract _ _ _ _ => some qty
  | .Zero | .Notional _ _ _ | .FlatTicket _ | .MinTicketNotional _ _ _ _
  | .TieredNotional _ _ _ | .CarryFinancing _ _ _ _ => some base
  | .Quadratic _ _ _ => none

/-- Exact Aeneas WP refinement for `exact::funding::spot::component_charge_quantity`. -/
theorem component_charge_quantity_spec (part : fees.FeeComponent) (quantity base : num.Q)
    (hq : QWF quantity) (hb : QWF base) :
    funding.spot.component_charge_quantity part quantity base ⦃ r =>
      match r with
      | .None => componentChargeQuantity part (absQ quantity) (absQ base) = none
      | .Some q =>
          QWF q ∧ qLimbs q ≤ max (qLimbs quantity) (qLimbs base) ∧
          componentChargeQuantity part (absQ quantity) (absQ base) = some (absQ q) ⦄ := by
  unfold funding.spot.component_charge_quantity
  cases part <;> simp only [componentChargeQuantity, q_clone_eq, ok_bind, spec_ok]
  · exact ⟨hb, le_max_right _ _, trivial⟩
  · exact ⟨hq, le_max_left _ _, trivial⟩
  · exact ⟨hb, le_max_right _ _, trivial⟩
  · exact ⟨hb, le_max_right _ _, trivial⟩
  · exact ⟨hq, le_max_left _ _, trivial⟩
  · exact ⟨hb, le_max_right _ _, trivial⟩
  · exact ⟨hb, le_max_right _ _, trivial⟩
  · exact ⟨hb, le_max_right _ _, trivial⟩

/-- Non-negative well-formed elementary linear components inside `FeeSchedule::Composite`
(covering cost-plus broker notional + per-contract venue/clearing + tickets + carry). -/
def LinearComponentWF : fees.FeeComponent → Prop
  | .Zero => True
  | .PerContract r _ qm => QWF r ∧ 0 ≤ absQ r ∧ PosQWF qm
  | .Notional r _ qm => QWF r ∧ 0 ≤ absQ r ∧ PosQWF qm
  | .FlatTicket f => QWF f ∧ 0 ≤ absQ f
  | .MinTicketPerContract r mf _ qm => QWF r ∧ 0 ≤ absQ r ∧ QWF mf ∧ 0 ≤ absQ mf ∧ PosQWF qm
  | .MinTicketNotional r mf _ qm => QWF r ∧ 0 ≤ absQ r ∧ QWF mf ∧ 0 ≤ absQ mf ∧ PosQWF qm
  | .CarryFinancing rp per _ qm => QWF rp ∧ 0 ≤ absQ rp ∧ QWF per ∧ 0 ≤ absQ per ∧ PosQWF qm
  | .Quadratic _ _ _ | .TieredNotional _ _ _ => False

def linearComponentLimbs : fees.FeeComponent → Nat
  | .Zero => 1
  | .PerContract r _ qm => max (qLimbs r) (posQLimbs qm)
  | .Notional r _ qm => max (qLimbs r) (posQLimbs qm)
  | .FlatTicket f => qLimbs f
  | .MinTicketPerContract r mf _ qm => max (max (qLimbs r) (qLimbs mf)) (posQLimbs qm)
  | .MinTicketNotional r mf _ qm => max (max (qLimbs r) (qLimbs mf)) (posQLimbs qm)
  | .CarryFinancing rp per _ qm => max (max (qLimbs rp) (qLimbs per)) (posQLimbs qm)
  | .Quadratic _ _ _ | .TieredNotional _ _ _ => 0

/-- Exact rational fee of one linear `FeeComponent` on a positive linear/futures fill with
listing quantity `qty`, delivered quantity `base = qty * units`, and unit `price`. -/
def linearComponentFee : (p : fees.FeeComponent) → LinearComponentWF p → ℚ → ℚ → ℚ → ℚ
  | .Zero, _, _, _, _ => 0
  | .PerContract r m qm, wf, qty, _, _ =>
      (absRounding m).apply (absQuantum qm wf.2.2) (absQ r * qty)
  | .Notional r m qm, wf, _, base, price =>
      (absRounding m).apply (absQuantum qm wf.2.2) (absQ r * base * price)
  | .FlatTicket f, _, _, _, _ => absQ f
  | .MinTicketPerContract r mf m qm, wf, qty, _, _ =>
      max ((absRounding m).apply (absQuantum qm wf.2.2.2.2) (absQ r * qty)) (absQ mf)
  | .MinTicketNotional r mf m qm, wf, _, base, price =>
      max ((absRounding m).apply (absQuantum qm wf.2.2.2.2) (absQ r * base * price)) (absQ mf)
  | .CarryFinancing rp per m qm, wf, _, base, price =>
      (absRounding m).apply (absQuantum qm wf.2.2.2.2) (absQ rp * absQ per * base * price)
  | .Quadratic _ _ _, wf, _, _, _ => False.elim wf
  | .TieredNotional _ _ _, wf, _, _, _ => False.elim wf

/-- Exact rational sum over a list of well-formed linear fee components. -/
def linearComponentsSum (parts : List fees.FeeComponent)
    (hwf : ∀ p ∈ parts, LinearComponentWF p) (qty base price : ℚ) : ℚ :=
  match parts with
  | [] => 0
  | p :: ps =>
      linearComponentFee p (hwf p (List.mem_cons_self ..)) qty base price +
        linearComponentsSum ps (fun x hx => hwf x (List.mem_cons_of_mem p hx)) qty base price

private theorem linearComponentsSum_take_succ (parts : List fees.FeeComponent)
    (hwf : ∀ p ∈ parts, LinearComponentWF p) (qty base price : ℚ)
    (i : Nat) (hi : i < parts.length) :
    linearComponentsSum (parts.take (i + 1)) (fun x hx => hwf x (List.mem_of_mem_take hx)) qty base price =
      linearComponentsSum (parts.take i) (fun x hx => hwf x (List.mem_of_mem_take hx)) qty base price +
        linearComponentFee parts[i] (hwf parts[i] (List.getElem_mem hi)) qty base price := by
  induction parts generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp [linearComponentsSum]
    | succ k =>
      simp only [List.take_succ_cons, linearComponentsSum, List.getElem_cons_succ]
      rw [ih (fun x hx => hwf x (List.mem_cons_of_mem p hx)) k (Nat.lt_of_succ_lt_succ hi)]
      ring

/-- Exact Aeneas WP refinement of `exact::fees::component_fill_fee` on a linear component with
its matched charge quantity. -/
theorem component_fill_fee_linear_spec (p : fees.FeeComponent) (wf : LinearComponentWF p)
    (quantity base q_in price units : num.Q) (B : Nat)
    (hqwf : QWF q_in) (hpwf : QWF price) (huwf : QWF units)
    (hqpos : 0 < absQ q_in) (hppos : 0 < absQ price) (hupos : 0 < absQ units)
    (hmatch : componentChargeQuantity p (absQ quantity) (absQ base) = some (absQ q_in))
    (hcap : 16 * B + 24 < Usize.max)
    (hlims : qLimbs q_in ≤ 2 * B ∧ qLimbs price ≤ B ∧ qLimbs units ≤ B ∧
      linearComponentLimbs p ≤ B) :
    fees.component_fill_fee p q_in price units ⦃ r =>
      match r with
      | .None => False
      | .Some out =>
          QWF out ∧ qLimbs out ≤ 8 * B + 8 ∧
          absQ out = linearComponentFee p wf (absQ quantity) (absQ base) (absQ price) ⦄ := by
  obtain ⟨hql, hpl, _, hcoml⟩ := hlims
  unfold fees.component_fill_fee
  apply WP.spec_bind (q_is_negative_spec q_in hqwf)
  intro bneg hbneg
  have hnotneg : bneg = false := by
    cases h : bneg with
    | false => rfl
    | true => exact absurd (hbneg.mp h) (not_lt.mpr (le_of_lt hqpos))
  simp only [hnotneg, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (q_is_positive_spec units huwf)
  intro bupos hbupos
  have hupost : bupos = true := hbupos.mpr hupos
  simp only [hupost, ↓reduceIte]
  cases p with
  | Zero =>
    apply WP.spec_bind q_zero_spec
    rintro z ⟨hzv, hzwf, hzl⟩
    rw [spec_ok]
    exact ⟨hzwf, by omega, hzv⟩
  | PerContract rate mode qm =>
    obtain ⟨hrwf, hr0, hqmwf⟩ := wf
    have hrl : qLimbs rate ≤ B := le_trans (le_max_left _ _) hcoml
    have hqml : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hcoml
    have hqeq : absQ q_in = absQ quantity := Option.some.inj hmatch.symm
    apply WP.spec_bind (q_is_negative_spec rate hrwf)
    intro brneg hbrneg
    have hbrf : brneg = false := by
      cases h : brneg with
      | false => rfl
      | true => exact absurd (hbrneg.mp h) (not_lt.mpr hr0)
    simp only [hbrf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_mul_spec rate q_in hrwf hqwf (by omega))
    rintro raw ⟨hrawv, hrawwf, hrawl⟩
    apply WP.spec_bind (rounding_apply_spec mode qm raw hqmwf hrawwf (by omega))
    rintro out ⟨houtv, houtwf, houtl⟩
    rw [spec_ok]
    exact ⟨houtwf, by omega, by simp only [linearComponentFee, houtv, hrawv, hqeq]⟩
  | Notional rate mode qm =>
    obtain ⟨hrwf, hr0, hqmwf⟩ := wf
    have hrl : qLimbs rate ≤ B := le_trans (le_max_left _ _) hcoml
    have hqml : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hcoml
    have hbeq : absQ q_in = absQ base := Option.some.inj hmatch.symm
    apply WP.spec_bind (q_is_negative_spec rate hrwf)
    intro brneg hbrneg
    have hbrf : brneg = false := by
      cases h : brneg with
      | false => rfl
      | true => exact absurd (hbrneg.mp h) (not_lt.mpr hr0)
    simp only [hbrf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_negative_spec price hpwf)
    intro bpneg hbpneg
    have hbpf : bpneg = false := by
      cases h : bpneg with
      | false => rfl
      | true => exact absurd (hbpneg.mp h) (not_lt.mpr (le_of_lt hppos))
    simp only [hbpf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_mul_spec rate q_in hrwf hqwf (by omega))
    rintro q1 ⟨hq1v, hq1wf, hq1l⟩
    apply WP.spec_bind (q_mul_spec q1 price hq1wf hpwf (by omega))
    rintro raw ⟨hrawv, hrawwf, hrawl⟩
    apply WP.spec_bind (rounding_apply_spec mode qm raw hqmwf hrawwf (by omega))
    rintro out ⟨houtv, houtwf, houtl⟩
    rw [spec_ok]
    exact ⟨houtwf, by omega, by simp only [linearComponentFee, houtv, hrawv, hq1v, hbeq]⟩
  | FlatTicket fee =>
    obtain ⟨hfwf, hf0⟩ := wf
    apply WP.spec_bind (q_is_negative_spec fee hfwf)
    intro bfneg hbfneg
    have hbff : bfneg = false := by
      cases h : bfneg with
      | false => rfl
      | true => exact absurd (hbfneg.mp h) (not_lt.mpr hf0)
    simp only [hbff, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_zero_spec q_in hqwf)
    intro bqz hbqz
    have hbqzf : bqz = false := by
      cases h : bqz with
      | false => rfl
      | true => exact absurd (hbqz.mp h) (ne_of_gt hqpos)
    have hfl : qLimbs fee ≤ B := hcoml
    simp only [hbqzf, Bool.false_eq_true, ↓reduceIte, q_clone_eq, ok_bind, spec_ok]
    exact ⟨hfwf, by omega, rfl⟩
  | MinTicketPerContract rate min_fee mode qm =>
    obtain ⟨hrwf, hr0, hmfwf, hmf0, hqmwf⟩ := wf
    have hrl : qLimbs rate ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hcoml)
    have hmfl : qLimbs min_fee ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hcoml)
    have hqml : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hcoml
    have hqeq : absQ q_in = absQ quantity := Option.some.inj hmatch.symm
    apply WP.spec_bind (q_is_negative_spec rate hrwf)
    intro brneg hbrneg
    have hbrf : brneg = false := by
      cases h : brneg with
      | false => rfl
      | true => exact absurd (hbrneg.mp h) (not_lt.mpr hr0)
    simp only [hbrf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_negative_spec min_fee hmfwf)
    intro bmfneg hbmfneg
    have hbmff : bmfneg = false := by
      cases h : bmfneg with
      | false => rfl
      | true => exact absurd (hbmfneg.mp h) (not_lt.mpr hmf0)
    simp only [hbmff, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_zero_spec q_in hqwf)
    intro bqz hbqz
    have hbqzf : bqz = false := by
      cases h : bqz with
      | false => rfl
      | true => exact absurd (hbqz.mp h) (ne_of_gt hqpos)
    simp only [hbqzf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_mul_spec rate q_in hrwf hqwf (by omega))
    rintro raw ⟨hrawv, hrawwf, hrawl⟩
    apply WP.spec_bind (rounding_apply_spec mode qm raw hqmwf hrawwf (by omega))
    rintro rnd ⟨hrndv, hrndwf, hrndl⟩
    apply WP.spec_bind (q_max_spec rnd min_fee hrndwf hmfwf (by omega))
    rintro out ⟨houtv, houtwf, houtl⟩
    rw [spec_ok]
    exact ⟨houtwf, by omega, by simp only [linearComponentFee, houtv, hrndv, hrawv, hqeq]⟩
  | MinTicketNotional rate min_fee mode qm =>
    obtain ⟨hrwf, hr0, hmfwf, hmf0, hqmwf⟩ := wf
    have hrl : qLimbs rate ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hcoml)
    have hmfl : qLimbs min_fee ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hcoml)
    have hqml : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hcoml
    have hbeq : absQ q_in = absQ base := Option.some.inj hmatch.symm
    apply WP.spec_bind (q_is_negative_spec rate hrwf)
    intro brneg hbrneg
    have hbrf : brneg = false := by
      cases h : brneg with
      | false => rfl
      | true => exact absurd (hbrneg.mp h) (not_lt.mpr hr0)
    simp only [hbrf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_negative_spec min_fee hmfwf)
    intro bmfneg hbmfneg
    have hbmff : bmfneg = false := by
      cases h : bmfneg with
      | false => rfl
      | true => exact absurd (hbmfneg.mp h) (not_lt.mpr hmf0)
    simp only [hbmff, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_negative_spec price hpwf)
    intro bpneg hbpneg
    have hbpf : bpneg = false := by
      cases h : bpneg with
      | false => rfl
      | true => exact absurd (hbpneg.mp h) (not_lt.mpr (le_of_lt hppos))
    simp only [hbpf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_zero_spec q_in hqwf)
    intro bqz hbqz
    have hbqzf : bqz = false := by
      cases h : bqz with
      | false => rfl
      | true => exact absurd (hbqz.mp h) (ne_of_gt hqpos)
    simp only [hbqzf, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_mul_spec rate q_in hrwf hqwf (by omega))
    rintro q1 ⟨hq1v, hq1wf, hq1l⟩
    apply WP.spec_bind (q_mul_spec q1 price hq1wf hpwf (by omega))
    rintro raw ⟨hrawv, hrawwf, hrawl⟩
    apply WP.spec_bind (rounding_apply_spec mode qm raw hqmwf hrawwf (by omega))
    rintro rnd ⟨hrndv, hrndwf, hrndl⟩
    apply WP.spec_bind (q_max_spec rnd min_fee hrndwf hmfwf (by omega))
    rintro out ⟨houtv, houtwf, houtl⟩
    rw [spec_ok]
    exact ⟨houtwf, by omega, by simp only [linearComponentFee, houtv, hrndv, hrawv, hq1v, hbeq]⟩
  | CarryFinancing rp per mode qm =>
    obtain ⟨hrpwf, hrp0, hperwf, hper0, hqmwf⟩ := wf
    have hrpl : qLimbs rp ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hcoml)
    have hperl : qLimbs per ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hcoml)
    have hqml : posQLimbs qm ≤ B := le_trans (le_max_right _ _) hcoml
    have hbeq : absQ q_in = absQ base := Option.some.inj hmatch.symm
    apply WP.spec_bind (q_is_negative_spec rp hrpwf)
    intro b1 hb1
    have hb1f : b1 = false := by
      cases h : b1 with
      | false => rfl
      | true => exact absurd (hb1.mp h) (not_lt.mpr hrp0)
    simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_negative_spec per hperwf)
    intro b2 hb2
    have hb2f : b2 = false := by
      cases h : b2 with
      | false => rfl
      | true => exact absurd (hb2.mp h) (not_lt.mpr hper0)
    simp only [hb2f, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_is_negative_spec price hpwf)
    intro b3 hb3
    have hb3f : b3 = false := by
      cases h : b3 with
      | false => rfl
      | true => exact absurd (hb3.mp h) (not_lt.mpr (le_of_lt hppos))
    simp only [hb3f, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (q_mul_spec rp per hrpwf hperwf (by omega))
    rintro q1 ⟨hq1v, hq1wf, hq1l⟩
    apply WP.spec_bind (q_mul_spec q1 q_in hq1wf hqwf (by omega))
    rintro q2 ⟨hq2v, hq2wf, hq2l⟩
    apply WP.spec_bind (q_mul_spec q2 price hq2wf hpwf (by omega))
    rintro raw ⟨hrawv, hrawwf, hrawl⟩
    apply WP.spec_bind (rounding_apply_spec mode qm raw hqmwf hrawwf (by omega))
    rintro out ⟨houtv, houtwf, houtl⟩
    rw [spec_ok]
    exact ⟨houtwf, by omega, by simp only [linearComponentFee, houtv, hrawv, hq2v, hq1v, hbeq]⟩
  | Quadratic _ _ _ => exact False.elim wf
  | TieredNotional _ _ _ => exact False.elim wf

/-- An empty `FeeSchedule::Composite` is always refused by `spot_fill_fee` (fail closed). -/
theorem spot_fill_fee_composite_empty_spec
    (parts : alloc.vec.Vec fees.FeeComponent) (outer : opt.Opt fees.FeeRounding)
    (quantity units price : num.Q)
    (hq : QWF quantity) (hu : QWF units) (hp : QWF price)
    (hcap : 2 * (qLimbs quantity + qLimbs units) + 2 < Usize.max)
    (hemp : parts.val = []) :
    funding.spot.spot_fill_fee (.Composite parts outer) quantity units price ⦃ r =>
      r = .None ⦄ := by
  unfold funding.spot.spot_fill_fee
  apply WP.spec_bind (q_is_positive_spec quantity hq)
  intro b1 _
  cases b1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (q_is_positive_spec units hu)
    intro b2 _
    cases b2 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (q_is_positive_spec price hp)
      intro b3 _
      cases b3 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (q_mul_spec quantity units hq hu hcap)
        intro _ _
        apply WP.spec_bind (alloc.vec.Vec.is_empty.spec parts)
        intro be hbe
        have hbet : be = true := by simpa [hemp] using hbe
        simp only [hbet, ↓reduceIte, spec_ok]

/-- Exact Aeneas WP refinement of `exact::funding::spot::spot_fill_fee` for any non-empty
`FeeSchedule::Composite` of linear components (e.g. Coinbase CDE cost-plus broker notional
commission + per-contract venue fee + per-contract clearing fee + optional outer rounding):
proves exact rational equality with the sum of each component evaluated on its own quantity
basis (`quantity` for per-contract, `quantity * units` for notional), rounded by `outer`. -/
theorem spot_fill_fee_composite_spec
    (parts : alloc.vec.Vec fees.FeeComponent) (outer : opt.Opt fees.FeeRounding)
    (quantity units price : num.Q) (B : Nat)
    (hne : parts.val ≠ [])
    (hq : QWF quantity) (hu : QWF units) (hp : QWF price)
    (hqpos : 0 < absQ quantity) (hupos : 0 < absQ units) (hppos : 0 < absQ price)
    (hwf : ∀ p ∈ parts.val, LinearComponentWF p)
    (houter : match outer with | .None => True | .Some fr => PosQWF fr.quantum ∧ posQLimbs fr.quantum ≤ B)
    (hcap : (parts.val.length + 2) * (16 * B + 24) < Usize.max)
    (hlims : qLimbs quantity ≤ B ∧ qLimbs units ≤ B ∧ qLimbs price ≤ B ∧
      ∀ p ∈ parts.val, linearComponentLimbs p ≤ B) :
    funding.spot.spot_fill_fee (.Composite parts outer) quantity units price ⦃ r =>
      match r with
      | .None => False
      | .Some total =>
          QWF total ∧
          let rawSum := linearComponentsSum parts.val hwf (absQ quantity) (absQ quantity * absQ units) (absQ price)
          absQ total = match outer, houter with
            | .None, _ => rawSum
            | .Some fr, ho => (absRounding fr.rounding).apply (absQuantum fr.quantum ho.1) rawSum ⦄ := by
  obtain ⟨hql, hul, hpl, hpartl⟩ := hlims
  have h16B : 16 * B + 24 < Usize.max :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hcap
  have hlen_max : parts.val.length < Usize.max := by
    have h1 : parts.val.length + 2 ≤ (parts.val.length + 2) * (16 * B + 24) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  unfold funding.spot.spot_fill_fee
  apply WP.spec_bind (q_is_positive_spec quantity hq)
  intro b1 hb1
  simp only [hb1.mpr hqpos, ↓reduceIte]
  apply WP.spec_bind (q_is_positive_spec units hu)
  intro b2 hb2
  simp only [hb2.mpr hupos, ↓reduceIte]
  apply WP.spec_bind (q_is_positive_spec price hp)
  intro b3 hb3
  simp only [hb3.mpr hppos, ↓reduceIte]
  apply WP.spec_bind (q_mul_spec quantity units hq hu (by omega))
  rintro base ⟨hbasev, hbasewf, hbasel⟩
  have hbasepos : 0 < absQ base := by rw [hbasev]; exact mul_pos hqpos hupos
  apply WP.spec_bind (alloc.vec.Vec.is_empty.spec parts)
  intro be hbe
  have hbef : be = false := by
    cases h : be with
    | false => rfl
    | true => exact absurd (by simpa [h] using hbe) hne
  simp only [hbef, Bool.false_eq_true, ↓reduceIte]
  set s1 := alloc.vec.Vec.deref parts
  have hs1_val : s1.val = parts.val := by simp [s1, alloc.vec.Vec.deref]
  have hloop :
      funding.spot.composite_spot_fill_fee_sum s1 quantity units base price ⦃ res =>
        match res with
        | .None => False
        | .Some acc =>
            QWF acc ∧ qLimbs acc ≤ parts.val.length * (8 * B + 10) ∧
            absQ acc = linearComponentsSum parts.val hwf (absQ quantity) (absQ base) (absQ price) ⦄ := by
    unfold funding.spot.composite_spot_fill_fee_sum funding.spot.composite_spot_fill_fee_sum_loop
    apply WP.spec_bind q_zero_spec
    rintro z ⟨hzv, hzwf, hzl⟩
    apply loop.spec_decr_nat
      (measure := fun st : num.Q × Std.Usize => parts.val.length - st.2.val)
      (inv := fun st : num.Q × Std.Usize =>
        st.2.val ≤ parts.val.length ∧ QWF st.1 ∧ qLimbs st.1 ≤ st.2.val * (8 * B + 10) ∧
        absQ st.1 = linearComponentsSum (parts.val.take st.2.val)
          (fun x hx => hwf x (List.mem_of_mem_take hx)) (absQ quantity) (absQ base) (absQ price))
    · rintro ⟨tot, i⟩ ⟨hi, htotwf, htotl, htotv⟩
      dsimp only at *
      unfold funding.spot.composite_spot_fill_fee_sum_loop.body
      by_cases hlt : i < Slice.len s1
      · rw [ite_eq_left hlt]
        have hlt_nat : i.val < parts.val.length := by simpa [Slice.len, hs1_val] using hlt
        have hmem : parts.val[i.val]'hlt_nat ∈ parts.val := List.getElem_mem hlt_nat
        have hidx : Slice.index_usize s1 i = ok (parts.val[i.val]'hlt_nat) := by
          have h0 := eq_ok_of_spec_eq (Slice.index_usize_spec s1 i (by simpa [Slice.length, hs1_val] using hlt_nat))
          simpa [hs1_val] using h0
        rw [hidx, ok_bind]
        set p := parts.val[i.val]'hlt_nat
        have hpwf_i : LinearComponentWF p := hwf p hmem
        apply WP.spec_bind (component_charge_quantity_spec p quantity base hq hbasewf)
        intro oq hoq
        cases oq with
        | None =>
          exfalso
          cases hp_eq : p with
          | Quadratic _ _ _ | TieredNotional _ _ _ =>
            rw [hp_eq] at hpwf_i; exact hpwf_i
          | Zero | PerContract _ _ _ | Notional _ _ _ | FlatTicket _
          | MinTicketPerContract _ _ _ _ | MinTicketNotional _ _ _ _
          | CarryFinancing _ _ _ _ =>
            rw [hp_eq] at hoq; simp [componentChargeQuantity] at hoq
        | Some q_in =>
          obtain ⟨hqinwf, hqinl, hqmatch⟩ := hoq
          have hqinpos : 0 < absQ q_in := by
            cases hp_eq : p with
            | Quadratic _ _ _ | TieredNotional _ _ _ =>
              rw [hp_eq] at hpwf_i; exact False.elim hpwf_i
            | PerContract _ _ _ | MinTicketPerContract _ _ _ _ =>
              rw [hp_eq] at hqmatch
              have := Option.some.inj hqmatch.symm; linarith
            | Zero | Notional _ _ _ | FlatTicket _ | MinTicketNotional _ _ _ _
            | CarryFinancing _ _ _ _ =>
              rw [hp_eq] at hqmatch
              have := Option.some.inj hqmatch.symm; linarith
          apply WP.spec_bind (component_fill_fee_linear_spec p hpwf_i quantity base q_in price units B
            hqinwf hp hu hqinpos hppos hupos hqmatch h16B ⟨by omega, hpl, hul, hpartl p hmem⟩)
          intro ofee hofee
          cases ofee with
          | None => exact False.elim hofee
          | Some vfee =>
            obtain ⟨hvfwf, hvfl, hvfv⟩ := hofee
            have hadd_cap : 2 * (qLimbs tot + qLimbs vfee) + 4 < Usize.max := by
              have hstep_le : i.val * (8 * B + 10) ≤ parts.val.length * (8 * B + 10) :=
                Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_nat)
              have hbound : 2 * (parts.val.length * (8 * B + 10) + (8 * B + 8)) + 4 ≤
                  (parts.val.length + 2) * (16 * B + 24) := by
                have heq : (parts.val.length + 2) * (16 * B + 24) =
                    parts.val.length * (16 * B + 24) + 2 * (16 * B + 24) := Nat.add_mul ..
                have h2 : 2 * (parts.val.length * (8 * B + 10)) = parts.val.length * (16 * B + 20) := by ring
                have h3 : parts.val.length * (16 * B + 20) ≤ parts.val.length * (16 * B + 24) :=
                  Nat.mul_le_mul_left _ (by omega)
                omega
              omega
            apply WP.spec_bind (q_add_spec tot vfee htotwf hvfwf hadd_cap)
            rintro tot1 ⟨htot1v, htot1wf, htot1l⟩
            apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
            intro i2 hi2
            have hi2v : i2.val = i.val + 1 := by simpa using hi2
            rw [spec_ok]
            refine ⟨⟨by rw [hi2v]; omega, htot1wf, ?_, ?_⟩, by rw [hi2v]; omega⟩
            · dsimp only; rw [hi2v, Nat.add_mul, Nat.one_mul]; omega
            · dsimp only
              rw [hi2v, linearComponentsSum_take_succ parts.val hwf _ _ _ i.val hlt_nat,
                  htot1v, htotv, hvfv]
      · rw [ite_eq_right hlt, spec_ok]
        have heq : i.val = parts.val.length := by
          have : ¬ (i.val < parts.val.length) := by simpa [Slice.len, hs1_val] using hlt
          omega
        exact ⟨htotwf, by rwa [heq] at htotl, by simpa [heq] using htotv⟩
    · exact ⟨Nat.zero_le _, hzwf, by simp [hzl], by simp [hzv, linearComponentsSum]⟩
  apply WP.spec_bind hloop
  intro res hres
  cases res with
  | None => exact False.elim hres
  | Some acc =>
    obtain ⟨haccwf, haccl, haccv⟩ := hres
    cases outer with
    | None =>
      rw [spec_ok]
      exact ⟨haccwf, by simpa [hbasev] using haccv⟩
    | Some fr =>
      obtain ⟨hfrwf, hfrl⟩ := houter
      have hrcap : 2 * (qLimbs acc + 2 * posQLimbs fr.quantum) + 10 < Usize.max := by
        have h1 : 2 * (parts.val.length * (8 * B + 10)) = parts.val.length * (16 * B + 20) := by ring
        have h2 : parts.val.length * (16 * B + 20) ≤ parts.val.length * (16 * B + 24) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (parts.val.length + 2) * (16 * B + 24) =
            parts.val.length * (16 * B + 24) + 2 * (16 * B + 24) := Nat.add_mul ..
        omega
      apply WP.spec_bind (rounding_apply_spec fr.rounding fr.quantum acc hfrwf haccwf hrcap)
      rintro out ⟨houtv, houtwf, _⟩
      rw [spec_ok]
      exact ⟨houtwf, by simpa [hbasev, haccv] using houtv⟩

end SemArb.Realization.Spot
