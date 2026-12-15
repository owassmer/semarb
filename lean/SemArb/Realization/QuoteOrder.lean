import SemArb.Realization.Numbers

/-! Native maker exposure. A requester spend cap buys the complement of the
maker bid. Limit notional is denominated on the submitted YES axis. -/

set_option autoImplicit false

namespace SemArb.Realization.QuoteOrder
open Aeneas Aeneas.Std Aeneas.Std.WP Result exact SemArb.Realization.Numbers

def statedAmount : funding.QuoteSize → num.Q
  | .Contracts q | .SpendCap q | .LimitNotional q => q

def limitValue (side : schema.Side) (bid payout : ℚ) : ℚ :=
  match side with
  | .Buy => bid
  | .Sell => payout - bid

def count (lot : num.PosQ) (hl : PosQWF lot) (complement limit : ℚ) :
    funding.QuoteSize → ℚ
  | .Contracts q => absQ q
  | .SpendCap q => (absRounding .Up).apply (absQuantum lot hl) (absQ q / complement)
  | .LimitNotional q => (absRounding .Down).apply (absQuantum lot hl) (absQ q / limit)

def Outcome (side : schema.Side) (lot tick : num.PosQ) (hl : PosQWF lot)
    (limit qty : ℚ) : opt.Opt funding.OrderSpec → Prop
  | .None => ¬ (0 < qty ∧ (absRounding .Up).apply (absQuantum lot hl) qty = qty)
  | .Some order => order.side = side ∧ order.least_fill = lot ∧ order.price_tick = tick ∧
      QWF order.limit ∧ absQ order.limit = limit ∧ QWF order.quantity ∧
      absQ order.quantity = qty ∧ 0 < qty ∧
      (absRounding .Up).apply (absQuantum lot hl) qty = qty

private theorem bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (do let x ← ok a; f x) = f a := Aeneas.Std.bind_tc_ok a f

private def finish (side : schema.Side) (lot tick : num.PosQ) (limit qty : num.Q) :
    Result (opt.Opt funding.OrderSpec) := do
  let positive ← num.Q.is_positive qty
  if positive then
    let rounded ← amount.Rounding.apply .Up lot qty
    let c ← num.Q.compare rounded qty
    let aligned ← match c with
      | .Less => ok false
      | .Equal => ok true
      | .Greater => ok false
    if aligned then
      let grid ← num.PosQ.Insts.CoreCloneClone.clone lot
      let price ← num.PosQ.Insts.CoreCloneClone.clone tick
      ok (.Some ⟨side, qty, limit, grid, price⟩)
    else ok .None
  else ok .None

private theorem finish_spec (side : schema.Side) (lot tick : num.PosQ)
    (limit qty : num.Q) (hl : PosQWF lot) (hp : QWF limit) (hq : QWF qty)
    (cap : 2 * (qLimbs qty + 2 * posQLimbs lot) + 10 < Usize.max) :
    finish side lot tick limit qty ⦃ r => Outcome side lot tick hl (absQ limit) (absQ qty) r ⦄ := by
  unfold finish
  apply WP.spec_bind (q_is_positive_spec qty hq)
  intro positive h
  by_cases pos : positive = true
  · rw [ite_eq_left pos]
    apply WP.spec_bind (rounding_apply_spec .Up lot qty hl hq cap)
    rintro rounded ⟨er, hr, sr⟩
    apply WP.spec_bind (q_compare_spec rounded qty hr hq (by omega))
    intro c hc
    have hpos := h.mp pos
    cases c <;> simp only [cmpRel, er] at hc
    · simp [Outcome, ne_of_lt hc]
    · simp [Outcome, posQ_clone_eq, hp, hq, hpos, hc]
    · simp [Outcome, ne_of_gt hc]
  · rw [ite_eq_right pos, spec_ok]
    exact fun hq' => pos (h.mpr hq'.1)

theorem quote_order_spec (side : schema.Side) (bid payout : num.Q)
    (size : funding.QuoteSize) (lot tick : num.PosQ) (hl : PosQWF lot)
    (hb : QWF bid) (hp : QWF payout) (hs : QWF (statedAmount size))
    (positive : 0 < absQ bid) (inside : absQ bid < absQ payout)
    (cap : 2 * (qLimbs bid + qLimbs payout + qLimbs (statedAmount size) +
      4 * posQLimbs lot) + 16 < Usize.max) :
    funding.quote_order side bid size payout lot tick ⦃ r =>
      Outcome side lot tick hl (limitValue side (absQ bid) (absQ payout))
        (count lot hl (absQ payout - absQ bid) (limitValue side (absQ bid) (absQ payout)) size) r ⦄ := by
  unfold funding.quote_order
  apply WP.spec_bind (q_is_positive_spec bid hb)
  intro b h
  rw [ite_eq_left (h.mpr positive)]
  apply WP.spec_bind (q_sub_spec payout bid hp hb (by omega))
  rintro diff ⟨ed, hd, sd⟩
  have pd : 0 < absQ diff := by rw [ed]; exact sub_pos.mpr inside
  cases diff with
  | Zero => simp [absQ] at pd
  | Of sign d =>
    cases sign with
    | Neg =>
      have hpos := absPosQ_pos d hd
      simp [absQ, absSignQ] at pd
      linarith
    | Pos =>
      have price :
          (match side with
           | schema.Side.Buy => num.Q.Insts.CoreCloneClone.clone bid
           | schema.Side.Sell => num.Q.Insts.CoreCloneClone.clone (.Of .Pos d)) ⦃ p =>
             QWF p ∧ absQ p = limitValue side (absQ bid) (absQ payout) ∧
             0 < absQ p ∧ qLimbs p ≤ qLimbs payout + qLimbs bid + 1 ⦄ := by
        cases side <;> simp only [q_clone_eq, spec_ok, limitValue]
        · exact ⟨hb, trivial, positive, by omega⟩
        · exact ⟨hd, ed, pd, sd⟩
      apply WP.spec_bind price
      rintro limit ⟨hw, ew, pw, sw⟩
      rw [← ew]
      change posQLimbs d ≤ qLimbs payout + qLimbs bid + 1 at sd
      cases size <;> simp only [statedAmount] at hs cap
      case Contracts qty =>
        simp only [q_clone_eq, bind_ok, count]
        exact finish_spec side lot tick limit qty hl hw hs (by omega)
      case SpendCap cash =>
        apply WP.spec_bind (q_over_spec cash .Pos d hs hd (by omega))
        rintro raw ⟨er, hr, sr⟩
        apply WP.spec_bind (rounding_apply_spec .Up lot raw hl hr (by omega))
        rintro qty ⟨eqty, hqty, sqty⟩
        rw [count, ← ed, absQ, ← er, ← eqty]
        exact finish_spec side lot tick limit qty hl hw hqty (by omega)
      case LimitNotional cash =>
        cases limit with
        | Zero => simp [absQ] at pw
        | Of direction p =>
          cases direction with
          | Neg =>
            have hpos := absPosQ_pos p hw
            simp [absQ, absSignQ] at pw
            linarith
          | Pos =>
            change posQLimbs p ≤ qLimbs payout + qLimbs bid + 1 at sw
            apply WP.spec_bind (q_over_spec cash .Pos p hs hw (by omega))
            rintro raw ⟨er, hr, sr⟩
            apply WP.spec_bind (rounding_apply_spec .Down lot raw hl hr (by omega))
            rintro qty ⟨eqty, hqty, sqty⟩
            rw [count, absQ, ← er, ← eqty]
            exact finish_spec side lot tick (.Of .Pos p) qty hl hw hqty (by omega)

end SemArb.Realization.QuoteOrder
