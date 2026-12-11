import SemArb.Realization.FeePosting
import SemArb.Realization.PolicyOperator

/-! Fee expressions preserve the native execution quantity, native price cell and continuing
assessment state. The compiler is refined against the same fee functions used for historical
cash checks; an expression domain records actual source preconditions, not a sampled state. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.FeeExpression

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Funding
open SemArb.Realization.FeePosting SemArb.Realization.PolicyOperator

abbrev Expr := amount.ScalarExpr Std.Usize
abbrev Meaning := (Std.Usize → ℚ) → ℚ

theorem multiply_expression_eq (a b : Expr) :
    fee_expression.multiply_expression a b = ok (.Mul a b) := by
  simp [fee_expression.multiply_expression, expression_clone_eq]

theorem least_expression_eq (a b : Expr) :
    fee_expression.least_expression a b = ok (.Least a b) := by
  simp [fee_expression.least_expression, expression_clone_eq]

theorem greatest_expression_eq (a b : Expr) :
    fee_expression.greatest_expression a b = ok (.Greatest a b) := by
  simp [fee_expression.greatest_expression, expression_clone_eq]

theorem round_expression_eq (mode : amount.Rounding) (quantum : num.PosQ) (a : Expr) :
    fee_expression.round_expression mode quantum a = ok (.Round mode quantum a) := by
  simp [fee_expression.round_expression, expression_clone_eq, posQ_clone_eq]

theorem conditional_expression_eq (a b yes no : Expr) :
    fee_expression.conditional_expression a b yes no = ok (.IfLe a b yes no) := by
  simp [fee_expression.conditional_expression, expression_clone_eq]

def subtract (a b : Expr) : Expr := .Add a (.Neg b)

def quadraticProgram (rate : num.Q) (quantity price : Expr) (fullPayout : num.Q) : Expr :=
  .DivOr (.Mul (.Mul (.Mul (.Const rate) quantity) price) (subtract (.Const fullPayout) price))
    (.Const fullPayout) (.Const .Zero)

theorem quadratic_expression_eq (rate : num.Q) (quantity price : Expr) (fullPayout : num.Q) :
    fee_expression.quadratic_expression rate quantity price fullPayout =
      ok (quadraticProgram rate quantity price fullPayout) := by
  simp [fee_expression.quadratic_expression, constant_expression_eq, subtract_expression_eq,
    multiply_expression_eq, quadraticProgram, subtract, num.Q.zero]

theorem represents_constant (value : num.Q) (hwf : QWF value) :
    Represents (.Const value) (fun _ => absQ value) := ⟨hwf, fun _ => rfl⟩

theorem represents_multiply (a b : Expr) (f g : Meaning)
    (ha : Represents a f) (hb : Represents b g) :
    Represents (.Mul a b) (fun env => f env * g env) := by
  obtain ⟨hwa, hfa⟩ := ha
  obtain ⟨hwb, hfb⟩ := hb
  exact ⟨⟨hwa, hwb⟩, fun env => by
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, hfb env]⟩

theorem represents_least (a b : Expr) (f g : Meaning)
    (ha : Represents a f) (hb : Represents b g) :
    Represents (.Least a b) (fun env => min (f env) (g env)) := by
  obtain ⟨hwa, hfa⟩ := ha
  obtain ⟨hwb, hfb⟩ := hb
  exact ⟨⟨hwa, hwb⟩, fun env => by
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, hfb env]⟩

theorem represents_greatest (a b : Expr) (f g : Meaning)
    (ha : Represents a f) (hb : Represents b g) :
    Represents (.Greatest a b) (fun env => max (f env) (g env)) := by
  obtain ⟨hwa, hfa⟩ := ha
  obtain ⟨hwb, hfb⟩ := hb
  exact ⟨⟨hwa, hwb⟩, fun env => by
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, hfb env]⟩

theorem represents_round (mode : amount.Rounding) (quantum : num.PosQ) (a : Expr)
    (f : Meaning) (hq : PosQWF quantum) (ha : Represents a f) :
    Represents (.Round mode quantum a)
      (fun env => roundFee (absRounding mode) (absPosQ quantum) (f env)) := by
  obtain ⟨hwa, hfa⟩ := ha
  exact ⟨⟨hq, hwa⟩, fun env => by
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, roundFee,
      SemArb.World.Rounding.apply, absQuantum]⟩

theorem represents_conditional (a b yes no : Expr) (f g y n : Meaning)
    (ha : Represents a f) (hb : Represents b g) (hy : Represents yes y) (hn : Represents no n) :
    Represents (.IfLe a b yes no) (fun env => if f env ≤ g env then y env else n env) := by
  obtain ⟨hwa, hfa⟩ := ha
  obtain ⟨hwb, hfb⟩ := hb
  obtain ⟨hwy, hfy⟩ := hy
  obtain ⟨hwn, hfn⟩ := hn
  exact ⟨⟨hwa, hwb, hwy, hwn⟩, fun env => by
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, hfb env, hfy env, hfn env]⟩

theorem represents_divOr (a b otherwise : Expr) (f g fallback : Meaning)
    (ha : Represents a f) (hb : Represents b g) (ho : Represents otherwise fallback) :
    Represents (.DivOr a b otherwise)
      (fun env => if g env = 0 then fallback env else f env / g env) := by
  obtain ⟨hwa, hfa⟩ := ha
  obtain ⟨hwb, hfb⟩ := hb
  obtain ⟨hwo, hfo⟩ := ho
  exact ⟨⟨hwa, hwb, hwo⟩, fun env => by
    simp only [absScalarExpr, SemArb.World.ScalarExpr.eval, hfa env, hfb env, hfo env]⟩

theorem quadratic_program_semantics (rate fullPayout : num.Q) (quantity price : Expr)
    (q p : Meaning) (hr : QWF rate) (hf : QWF fullPayout)
    (hq : Represents quantity q) (hp : Represents price p) :
    Represents (quadraticProgram rate quantity price fullPayout)
      (fun env => quadRaw (absQ rate) (q env) (p env) (absQ fullPayout)) := by
  have hrate := represents_constant rate hr
  have hfull := represents_constant fullPayout hf
  have hcomplement := represents_subtract _ _ _ _ hfull hp
  have hproduct := represents_multiply _ _ _ _
    (represents_multiply _ _ _ _ (represents_multiply _ _ _ _ hrate hq) hp) hcomplement
  have hzero : Represents (.Const .Zero) (fun _ => (0 : ℚ)) := represents_constant .Zero (by trivial)
  have hquotient := represents_divOr _ _ _ _ _ _ hproduct hfull hzero
  refine represents_congr _ _ _ hquotient ?_
  intro env
  by_cases hF : absQ fullPayout = 0 <;>
    simp [quadRaw, SemArb.World.quadraticRawFeeForPayout, hF]

def FillWF (fill : fee_expression.FeeFillExpressions) : Prop :=
  ScalarExprWF fill.quantity ∧ ScalarExprWF fill.yes_price ∧ ScalarExprWF fill.outlay_price

def StateWF (state : fee_expression.CumulativeFeeStateExpressions) : Prop :=
  ScalarExprWF state.raw ∧ ScalarExprWF state.collected ∧
    ScalarExprWF state.price_raw ∧ ScalarExprWF state.price_rounded

def expressionValue (expression : Expr) (hwf : ScalarExprWF expression) : Meaning :=
  fun env => (absScalarExpr id expression hwf).eval env

theorem represents_own_value (expression : Expr) (hwf : ScalarExprWF expression) :
    Represents expression (expressionValue expression hwf) := ⟨hwf, fun _ => rfl⟩

def accumulatorProgram (rate : num.Q) (mode : amount.Rounding) (tradeQuantum balance : num.PosQ)
    (fullPayout : num.Q) (fill : fee_expression.FeeFillExpressions) (accumulated : Expr) : Expr × Expr :=
  let raw := quadraticProgram rate fill.quantity fill.yes_price fullPayout
  let tradeFee := amount.ScalarExpr.Round mode tradeQuantum raw
  let grossOutlay := amount.ScalarExpr.Add (.Mul fill.quantity fill.outlay_price) tradeFee
  let roundingFee := subtract (.Round .Up balance grossOutlay) grossOutlay
  let nextAccumulated := amount.ScalarExpr.Add accumulated roundingFee
  let grossFee := amount.ScalarExpr.Add tradeFee roundingFee
  let rebate := amount.ScalarExpr.Least (.Round .Down balance nextAccumulated) (.Round .Down balance grossFee)
  (subtract grossFee rebate, subtract nextAccumulated rebate)

/-- Both returned coordinates use the identical execution and incoming order carry. -/
theorem accumulator_program_semantics (rate : num.Q) (mode : amount.Rounding)
    (tradeQuantum balance : num.PosQ) (fullPayout : num.Q)
    (fill : fee_expression.FeeFillExpressions) (accumulated : Expr)
    (q p outlay carry : Meaning) (hr : QWF rate) (ht : PosQWF tradeQuantum)
    (hb : PosQWF balance) (hf : QWF fullPayout)
    (hq : Represents fill.quantity q) (hp : Represents fill.yes_price p)
    (ho : Represents fill.outlay_price outlay) (hc : Represents accumulated carry) :
    Represents (accumulatorProgram rate mode tradeQuantum balance fullPayout fill accumulated).1
      (fun env => (accumulatorStep (absQ rate) (absRounding mode) (absPosQ tradeQuantum)
        (absPosQ balance) (absQ fullPayout) (carry env) (q env) (p env) (outlay env)).2) ∧
    Represents (accumulatorProgram rate mode tradeQuantum balance fullPayout fill accumulated).2
      (fun env => (accumulatorStep (absQ rate) (absRounding mode) (absPosQ tradeQuantum)
        (absPosQ balance) (absQ fullPayout) (carry env) (q env) (p env) (outlay env)).1) := by
  have hraw := quadratic_program_semantics rate fullPayout fill.quantity fill.yes_price q p hr hf hq hp
  have htrade := represents_round mode tradeQuantum _ _ ht hraw
  have hprincipal := represents_multiply _ _ _ _ hq ho
  have hgross := represents_add _ _ _ _ hprincipal htrade
  have haligned := represents_round .Up balance _ _ hb hgross
  have hround := represents_subtract _ _ _ _ haligned hgross
  have hnext := represents_add _ _ _ _ hc hround
  have hfee := represents_add _ _ _ _ htrade hround
  have havailable := represents_round .Down balance _ _ hb hnext
  have hmaximum := represents_round .Down balance _ _ hb hfee
  have hrebate := represents_least _ _ _ _ havailable hmaximum
  exact ⟨represents_subtract _ _ _ _ hfee hrebate, represents_subtract _ _ _ _ hnext hrebate⟩

theorem require_nonnegative_spec (domain : alloc.vec.Vec Expr) (expression : Expr)
    (hlen : domain.val.length < Usize.max) :
    fee_expression.require_nonnegative domain expression ⦃ result =>
      result.val = domain.val ++ [expression] ⦄ := by
  unfold fee_expression.require_nonnegative
  exact alloc.vec.Vec.push_spec domain expression hlen

theorem quadratic_domain_spec (quantity price : Expr) (fullPayout : num.Q)
    (hcap : 4 < Usize.max) :
    fee_expression.quadratic_domain quantity price fullPayout ⦃ result =>
      result.val = [quantity, price, subtract (.Const fullPayout) price] ⦄ := by
  unfold fee_expression.quadratic_domain
  simp only [expression_clone_eq, constant_expression_eq, subtract_expression_eq, ok_bind]
  apply WP.spec_bind (require_nonnegative_spec (alloc.vec.Vec.new Expr) quantity (by simp; omega))
  intro first hfirst
  apply WP.spec_bind (require_nonnegative_spec first price (by rw [hfirst]; simp; omega))
  intro second hsecond
  refine spec_mono (require_nonnegative_spec second (.Add (.Const fullPayout) (.Neg price))
    (by rw [hsecond, hfirst]; simp; omega)) ?_
  intro result hresult
  rw [hresult, hsecond, hfirst]
  rfl

def StaticQuadraticDomain (rate fullPayout : num.Q) : Prop :=
  0 ≤ absQ rate ∧ absQ rate ≤ 1 ∧ 0 < absQ fullPayout

theorem quadratic_static_check_spec (rate fullPayout : num.Q) (B : Nat)
    (hr : QWF rate) (hf : QWF fullPayout) (hrb : qLimbs rate ≤ B)
    (hfb : qLimbs fullPayout ≤ B) (hcap : 128 * B + 256 < Usize.max) :
    fees.raw_quadratic_fee rate .Zero .Zero fullPayout ⦃ result =>
      match result with
      | .None => ¬ StaticQuadraticDomain rate fullPayout
      | .Some _ => StaticQuadraticDomain rate fullPayout ⦄ := by
  refine spec_mono (fees_raw_quadratic_fee_spec rate .Zero .Zero fullPayout
    hr (by trivial) (by trivial) hf (by
      change 2 * (qLimbs rate + 0 + 2 * 0 + 2 * qLimbs fullPayout + 2) + 4 < Usize.max
      omega)) ?_
  intro result hresult
  cases result with
  | None =>
    intro hd
    exact hresult ⟨hd.1, hd.2.1, by simp [absQ], by simp [absQ],
      by simpa [absQ] using hd.2.2.le, hd.2.2⟩
  | Some value => exact ⟨hresult.1, hresult.2.1, hresult.2.2.2.2.2.1⟩

/-- Actual construction of both continuing accumulator coordinates and every source input
condition. No returned expression or precomputed fee is assumed in this theorem. -/
theorem compile_accumulator_fee_spec (rate : num.Q) (mode : amount.Rounding)
    (tradeQuantum balance : num.PosQ) (fullPayout : num.Q)
    (fill : fee_expression.FeeFillExpressions) (accumulated : Expr) (B : Nat)
    (hr : QWF rate) (hf : QWF fullPayout) (hrb : qLimbs rate ≤ B)
    (hfb : qLimbs fullPayout ≤ B) (hcap : 128 * B + 256 < Usize.max) :
    fee_expression.compile_accumulator_fee rate mode tradeQuantum balance fullPayout fill accumulated
      ⦃ result => match result with
      | .None => ¬ StaticQuadraticDomain rate fullPayout
      | .Some output => StaticQuadraticDomain rate fullPayout ∧
          output.fee.charge = (accumulatorProgram rate mode tradeQuantum balance fullPayout fill accumulated).1 ∧
          output.next_accumulated = (accumulatorProgram rate mode tradeQuantum balance fullPayout fill accumulated).2 ∧
          output.fee.domain.val = [fill.quantity, fill.yes_price,
            subtract (.Const fullPayout) fill.yes_price, fill.outlay_price] ⦄ := by
  unfold fee_expression.compile_accumulator_fee
  simp only [num.Q.zero, ok_bind]
  apply WP.spec_bind (quadratic_static_check_spec rate fullPayout B hr hf hrb hfb hcap)
  intro checked hchecked
  cases checked with
  | None => simpa using hchecked
  | Some value =>
    simp only [quadratic_expression_eq, round_expression_eq, multiply_expression_eq,
      add_expression_eq, subtract_expression_eq, least_expression_eq, ok_bind]
    apply WP.spec_bind (quadratic_domain_spec fill.quantity fill.yes_price fullPayout (by omega))
    intro domain hdomain
    simp only [expression_clone_eq, ok_bind]
    apply WP.spec_bind (alloc.vec.Vec.push_spec domain fill.outlay_price (by rw [hdomain]; simp; omega))
    intro extended hextended
    rw [spec_ok]
    refine ⟨hchecked, rfl, rfl, ?_⟩
    rw [hextended, hdomain]
    rfl

def priceIncrementProgram (perPrice : Bool) (mode : amount.Rounding) (quantum : num.PosQ)
    (raw priceRaw priceRounded : Expr) : Expr × Expr × Expr :=
  if perPrice then
    let nextRaw := amount.ScalarExpr.Add priceRaw raw
    let rounded := amount.ScalarExpr.Round mode quantum nextRaw
    (subtract rounded priceRounded, nextRaw, rounded)
  else (.Round mode quantum raw, priceRaw, priceRounded)

theorem price_increment_eq (perPrice : Bool) (mode : amount.Rounding) (quantum : num.PosQ)
    (raw priceRaw priceRounded : Expr) :
    fee_expression.price_increment perPrice mode quantum raw priceRaw priceRounded =
      ok (priceIncrementProgram perPrice mode quantum raw priceRaw priceRounded) := by
  cases perPrice <;>
    simp [fee_expression.price_increment, priceIncrementProgram, add_expression_eq,
      round_expression_eq, subtract_expression_eq, expression_clone_eq, subtract]

def cumulativeProgram (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (perPrice : Bool) (fullPayout : num.Q) (fill : fee_expression.FeeFillExpressions)
    (state : fee_expression.CumulativeFeeStateExpressions) : Expr × Expr × Expr × Expr × Expr :=
  let raw := quadraticProgram rate fill.quantity fill.yes_price fullPayout
  let nextRaw := amount.ScalarExpr.Add state.raw raw
  let increment := priceIncrementProgram perPrice mode quantum raw state.price_raw state.price_rounded
  let cap := amount.ScalarExpr.Round mode quantum nextRaw
  let room := amount.ScalarExpr.Greatest (.Const .Zero) (subtract cap state.collected)
  let charge := amount.ScalarExpr.Least increment.1 room
  (charge, nextRaw, .Add state.collected charge, increment.2.1, increment.2.2)

theorem compile_cumulative_fee_spec (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (perPrice : Bool) (fullPayout : num.Q)
    (fill : fee_expression.FeeFillExpressions) (state : fee_expression.CumulativeFeeStateExpressions)
    (B : Nat) (hr : QWF rate) (hf : QWF fullPayout) (hrb : qLimbs rate ≤ B)
    (hfb : qLimbs fullPayout ≤ B) (hcap : 128 * B + 256 < Usize.max) :
    fee_expression.compile_cumulative_fee rate mode quantum perPrice fullPayout fill state
      ⦃ result => match result with
      | .None => ¬ StaticQuadraticDomain rate fullPayout
      | .Some output => StaticQuadraticDomain rate fullPayout ∧
          (output.fee.charge, output.next_raw, output.next_collected,
            output.next_price_raw, output.next_price_rounded) =
              cumulativeProgram rate mode quantum perPrice fullPayout fill state ∧
          output.fee.domain.val = [fill.quantity, fill.yes_price,
            subtract (.Const fullPayout) fill.yes_price] ⦄ := by
  unfold fee_expression.compile_cumulative_fee
  simp only [num.Q.zero, ok_bind]
  apply WP.spec_bind (quadratic_static_check_spec rate fullPayout B hr hf hrb hfb hcap)
  intro checked hchecked
  cases checked with
  | None => simpa using hchecked
  | Some value =>
    simp only [quadratic_expression_eq, add_expression_eq, price_increment_eq,
      round_expression_eq, constant_expression_eq, subtract_expression_eq,
      greatest_expression_eq, least_expression_eq, ok_bind]
    apply WP.spec_bind (quadratic_domain_spec fill.quantity fill.yes_price fullPayout (by omega))
    intro domain hdomain
    rw [spec_ok]
    exact ⟨hchecked, rfl, hdomain⟩


def positiveQuantityProgram (quantity charge : Expr) : Expr :=
  .IfLe quantity (.Const .Zero) (.Const .Zero) charge

theorem positive_quantity_fee_eq (quantity charge : Expr) :
    fee_expression.positive_quantity_fee quantity charge = ok (positiveQuantityProgram quantity charge) := by
  simp [fee_expression.positive_quantity_fee, positiveQuantityProgram,
    num.Q.zero, constant_expression_eq, conditional_expression_eq]

def ticketProgram (fee : num.Q) (executed paid assessed : Expr) : Expr × Expr × Expr :=
  let nextPaid := amount.ScalarExpr.Add paid assessed
  (assessed, nextPaid, subtract (positiveQuantityProgram executed (.Const fee)) nextPaid)

/-- An assessment consumes the same single ticket obligation. The source may assess it in
several occurrences; neither this program nor the proof invents a first-fill collection time. -/
theorem compile_ticket_assessment_spec (fee : num.Q) (executed paid assessed : Expr)
    (hfee : QWF fee) (hcap : 4 < Usize.max) :
    fee_expression.compile_ticket_assessment fee executed paid assessed ⦃ result =>
      match result with
      | .None => absQ fee < 0
      | .Some output => 0 ≤ absQ fee ∧
          (output.fee.charge, output.next_paid, output.remaining) = ticketProgram fee executed paid assessed ∧
          output.fee.domain.val = [executed, paid, assessed, output.remaining] ⦄ := by
  unfold fee_expression.compile_ticket_assessment
  apply WP.spec_bind (q_is_negative_spec fee hfee)
  intro negative hnegative
  by_cases hn : negative = true
  · rw [ite_eq_left hn, spec_ok]
    exact hnegative.mp hn
  · rw [ite_eq_right hn]
    have hnonnegative : 0 ≤ absQ fee := le_of_not_gt (fun hlt => hn (hnegative.mpr hlt))
    simp only [constant_expression_eq, positive_quantity_fee_eq, add_expression_eq,
      subtract_expression_eq, expression_clone_eq, ok_bind]
    apply WP.spec_bind (require_nonnegative_spec (alloc.vec.Vec.new Expr) executed (by simp; omega))
    intro first hfirst
    apply WP.spec_bind (require_nonnegative_spec first paid (by rw [hfirst]; simp; omega))
    intro second hsecond
    apply WP.spec_bind (require_nonnegative_spec second assessed (by rw [hsecond, hfirst]; simp; omega))
    intro third hthird
    apply WP.spec_bind (require_nonnegative_spec third
      (subtract (positiveQuantityProgram executed (.Const fee)) (.Add paid assessed))
      (by rw [hthird, hsecond, hfirst]; simp; omega))
    intro fourth hfourth
    rw [spec_ok]
    refine ⟨hnonnegative, rfl, ?_⟩
    rw [hfourth, hthird, hsecond, hfirst]
    rfl

theorem ticket_program_semantics (fee : num.Q) (executed paid assessed : Expr)
    (q prior charge : Meaning) (hfee : QWF fee)
    (hq : Represents executed q) (hp : Represents paid prior) (hc : Represents assessed charge) :
    Represents (ticketProgram fee executed paid assessed).1 charge ∧
    Represents (ticketProgram fee executed paid assessed).2.1 (fun env => prior env + charge env) ∧
    Represents (ticketProgram fee executed paid assessed).2.2
      (fun env => (if q env ≤ 0 then 0 else absQ fee) - (prior env + charge env)) := by
  have hzero : Represents (.Const .Zero) (fun _ => (0 : ℚ)) := represents_constant .Zero (by trivial)
  have hfull := represents_constant fee hfee
  have hobligation := represents_conditional _ _ _ _ _ _ _ _ hq hzero hzero hfull
  have hnext := represents_add _ _ _ _ hp hc
  exact ⟨hc, hnext, represents_subtract _ _ _ _ hobligation hnext⟩

/-- Every partial ticket assessment stays within the original obligation, and a completed
assessment establishes exactly one ticket charge when any contracts executed. -/
theorem ticket_assessment_cash (fee executed paid assessed : ℚ)
    (hexecuted : 0 ≤ executed) (hpaid : 0 ≤ paid) (hassessed : 0 ≤ assessed)
    (hremaining : 0 ≤ (if executed ≤ 0 then 0 else fee) - (paid + assessed)) :
    paid + assessed ≤ (if executed = 0 then 0 else fee) ∧
    (((if executed ≤ 0 then 0 else fee) - (paid + assessed) = 0) ↔
      paid + assessed = (if executed = 0 then 0 else fee)) ∧
    (executed = 0 → paid = 0 ∧ assessed = 0) := by
  have hle : executed ≤ 0 ↔ executed = 0 := ⟨fun h => le_antisymm h hexecuted, fun h => by simp [h]⟩
  simp only [hle] at hremaining ⊢
  refine ⟨by linarith, by constructor <;> intro h <;> linarith, ?_⟩
  intro hz
  simp only [hz, ↓reduceIte] at hremaining
  constructor <;> linarith

def RebateDomain (gross rate : ℚ) : Prop := 0 ≤ gross ∧ 0 ≤ rate ∧ rate ≤ 1

/-- Actual source rebate evaluation, including its rejected domain and the rounding on the
whole assessed gross amount. A per-fill sum is a different expression. -/
theorem eval_rebate_spec (gross rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (B : Nat) (hg : QWF gross) (hr : QWF rate) (hq : PosQWF quantum)
    (hgb : qLimbs gross ≤ B) (hrb : qLimbs rate ≤ B) (hqb : posQLimbs quantum ≤ B)
    (hcap : 128 * B + 256 < Usize.max) :
    fees.eval_rebate gross rate mode quantum ⦃ result => match result with
      | .None => ¬ RebateDomain (absQ gross) (absQ rate)
      | .Some value => RebateDomain (absQ gross) (absQ rate) ∧ QWF value ∧
          qLimbs value ≤ 4 * B + 2 ∧
          absQ value = roundFee (absRounding mode) (absPosQ quantum) (absQ gross * absQ rate) ⦄ := by
  unfold fees.eval_rebate
  apply WP.spec_bind (q_is_negative_spec gross hg)
  intro grossNegative hgnegative
  by_cases hgn : grossNegative = true
  · rw [ite_eq_left hgn, spec_ok]
    exact fun hd => (not_lt_of_ge hd.1) (hgnegative.mp hgn)
  · rw [ite_eq_right hgn]
    have hg0 : 0 ≤ absQ gross := le_of_not_gt (fun hlt => hgn (hgnegative.mpr hlt))
    apply WP.spec_bind (q_is_negative_spec rate hr)
    intro rateNegative hrnegative
    by_cases hrn : rateNegative = true
    · rw [ite_eq_left hrn, spec_ok]
      exact fun hd => (not_lt_of_ge hd.2.1) (hrnegative.mp hrn)
    · rw [ite_eq_right hrn]
      have hr0 : 0 ≤ absQ rate := le_of_not_gt (fun hlt => hrn (hrnegative.mpr hlt))
      apply WP.spec_bind q_one_spec
      intro one ⟨hone, howf, hobound⟩
      apply WP.spec_bind (fees_le_q_spec rate one hr howf (by omega))
      intro within hwithin
      by_cases hw : within = true
      · rw [ite_eq_left hw]
        have hr1 : absQ rate ≤ 1 := by simpa [hone] using hwithin.mp hw
        apply WP.spec_bind (q_mul_spec gross rate hg hr (by omega))
        intro product ⟨hp, hpwf, hpbound⟩
        apply WP.spec_bind (rounding_apply_spec mode quantum product hq hpwf (by omega))
        intro rounded ⟨hrounded, hrwf, hrbound⟩
        rw [spec_ok]
        exact ⟨⟨hg0, hr0, hr1⟩, hrwf, by omega, by
          simpa [roundFee, SemArb.World.Rounding.apply, absQuantum, hp] using hrounded⟩
      · rw [ite_eq_right hw, spec_ok]
        exact fun hd => hw (hwithin.mpr (by simpa [hone] using hd.2.2))

def rebateProgram (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (gross : Expr) : Expr := .Round mode quantum (.Mul gross (.Const rate))

theorem compile_rebate_spec (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (gross : Expr) (B : Nat) (hr : QWF rate) (hq : PosQWF quantum)
    (hrb : qLimbs rate ≤ B) (hqb : posQLimbs quantum ≤ B)
    (hcap : 128 * B + 256 < Usize.max) :
    fee_expression.compile_rebate rate mode quantum gross ⦃ result => match result with
      | .None => ¬ (0 ≤ absQ rate ∧ absQ rate ≤ 1)
      | .Some output => (0 ≤ absQ rate ∧ absQ rate ≤ 1) ∧
          output.charge = rebateProgram rate mode quantum gross ∧ output.domain.val = [gross] ⦄ := by
  unfold fee_expression.compile_rebate
  simp only [num.Q.zero, ok_bind]
  apply WP.spec_bind (eval_rebate_spec .Zero rate mode quantum B (by trivial) hr hq
    (by simp [qLimbs]) hrb hqb hcap)
  intro evaluated hevaluated
  cases evaluated with
  | None =>
    rw [spec_ok]
    exact fun hd => hevaluated ⟨by simp [absQ], hd⟩
  | Some value =>
    simp only [expression_clone_eq, ok_bind]
    apply WP.spec_bind (require_nonnegative_spec (alloc.vec.Vec.new Expr) gross (by simp; omega))
    intro domain hdomain
    simp only [constant_expression_eq, multiply_expression_eq, round_expression_eq, ok_bind, spec_ok]
    exact ⟨hevaluated.1.2, rfl, by simpa using hdomain⟩

theorem rebate_program_semantics (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (gross : Expr) (g : Meaning) (hr : QWF rate) (hq : PosQWF quantum)
    (hg : Represents gross g) :
    Represents (rebateProgram rate mode quantum gross)
      (fun env => roundFee (absRounding mode) (absPosQ quantum) (g env * absQ rate)) :=
  represents_round _ _ _ _ hq (represents_multiply _ _ _ _ hg (represents_constant rate hr))


def tierProgramStep (mode : amount.Rounding) (quantum : num.PosQ) (notional : Expr)
    (tier : fees.FeeTier) (later : Expr) : Expr :=
  let charge := amount.ScalarExpr.Round mode quantum (.Mul (.Const tier.rate) notional)
  match tier.upper_notional with
  | .None => charge
  | .Some upper => .IfLe notional (.Const upper) charge later

def tierProgram (tiers : List fees.FeeTier) (mode : amount.Rounding) (quantum : num.PosQ)
    (notional : Expr) : Expr := tiers.foldr (tierProgramStep mode quantum notional) (.Const .Zero)

/-- The actual reverse construction preserves the original first-covering-tier order. -/
theorem tiered_expression_spec (tiers : Slice fees.FeeTier) (mode : amount.Rounding)
    (quantum : num.PosQ) (notional : Expr) :
    fee_expression.tiered_expression tiers mode quantum notional ⦃ result =>
      result = tierProgram tiers.val mode quantum notional ⦄ := by
  unfold fee_expression.tiered_expression
  simp only [num.Q.zero, constant_expression_eq, ok_bind]
  unfold fee_expression.tiered_expression_loop
  apply loop.spec_decr_nat
    (measure := fun state : Expr × Std.Usize => state.2.val)
    (inv := fun state : Expr × Std.Usize => state.2.val ≤ tiers.val.length ∧
      state.1 = tierProgram (tiers.val.drop state.2.val) mode quantum notional)
  · rintro ⟨expression, index⟩ ⟨hile, hvalue⟩
    dsimp only at *
    unfold fee_expression.tiered_expression_loop.body
    by_cases hi : index > 0#usize
    · rw [ite_eq_left hi]
      have hip : 0 < index.val := by simpa using hi
      apply WP.spec_bind (Usize.sub_spec (x := index) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hnextv : next.val = index.val - 1 := by simpa using hnext.1
      have hnexti : next.val < tiers.val.length := by omega
      have hnextadd : next.val + 1 = index.val := by omega
      rw [eq_ok_of_spec_eq (Slice.index_usize_spec tiers next hnexti)]
      simp only [constant_expression_eq, multiply_expression_eq, round_expression_eq, ok_bind]
      have hdrop := List.drop_eq_getElem_cons hnexti
      rw [hnextadd] at hdrop
      cases hu : (tiers.val[next.val]'hnexti).upper_notional with
      | None =>
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hdrop]
        simp [tierProgram, tierProgramStep, hu]
      | Some upper =>
        simp only [conditional_expression_eq, ok_bind, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hdrop, hvalue]
        simp [tierProgram, tierProgramStep, hu]
    · rw [ite_eq_right hi, spec_ok]
      have hz : index.val = 0 := by
        have : ¬ 0 < index.val := by simpa using hi
        omega
      simpa [hz] using hvalue
  · exact ⟨by simp [Slice.len], by simp [Slice.len, tierProgram]⟩

def tierCoverageProgram (tiers : List fees.FeeTier) (notional : Expr) : List Expr :=
  if h : tiers.length = 0 then [] else
    match (tiers[tiers.length - 1]'(by omega)).upper_notional with
    | .None => []
    | .Some upper => [subtract (.Const upper) notional]

theorem tiered_domain_spec (tiers : Slice fees.FeeTier) (notional : Expr)
    (domain : alloc.vec.Vec Expr) (hcap : domain.val.length < Usize.max) :
    fee_expression.tiered_domain tiers notional domain ⦃ result =>
      result.val = domain.val ++ tierCoverageProgram tiers.val notional ⦄ := by
  unfold fee_expression.tiered_domain
  by_cases hempty : tiers.val = []
  · have hemp : core.slice.Slice.is_empty tiers = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, hempty]
    rw [hemp]
    simp [tierCoverageProgram, hempty]
  · have hne : core.slice.Slice.is_empty tiers = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, hempty]
    rw [hne]
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    have hlen : 0 < tiers.val.length := List.length_pos_iff.mpr hempty
    apply WP.spec_bind (Usize.sub_spec (x := Slice.len tiers) (y := 1#usize)
      (by simp [Slice.len]; omega))
    intro index hindex
    have hiv : index.val = tiers.val.length - 1 := by simpa [Slice.len] using hindex.1
    have hit : index.val < tiers.val.length := by omega
    rw [eq_ok_of_spec_eq (Slice.index_usize_spec tiers index hit)]
    simp only [ok_bind]
    cases hu : (tiers.val[index.val]'hit).upper_notional with
    | None =>
      rw [spec_ok]
      simp [tierCoverageProgram, Nat.ne_of_gt hlen, ← hiv, hu]
    | Some upper =>
      simp only [constant_expression_eq, subtract_expression_eq, ok_bind]
      refine spec_mono (alloc.vec.Vec.push_spec domain (subtract (.Const upper) notional) hcap) ?_
      intro result hresult
      simpa [tierCoverageProgram, Nat.ne_of_gt hlen, ← hiv, hu] using hresult

def roundedNotionalProgram (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (quantity price : Expr) : Expr := .Round mode quantum (.Mul (.Mul (.Const rate) quantity) price)

theorem rounded_notional_eq (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (quantity price : Expr) :
    fee_expression.rounded_notional rate mode quantum quantity price =
      ok (roundedNotionalProgram rate mode quantum quantity price) := by
  simp [fee_expression.rounded_notional, roundedNotionalProgram,
    constant_expression_eq, multiply_expression_eq, round_expression_eq]

def executionProgram (schedule : fees.FeeSchedule) (quantity yesPrice outlayPrice : Expr)
    (fullPayout : num.Q) : Option (Expr × List Expr) :=
  match schedule with
  | .Zero => some (.Const .Zero, [quantity])
  | .PerContract rate mode quantum =>
      some (.Round mode quantum (.Mul (.Const rate) quantity), [quantity])
  | .Notional rate mode quantum =>
      some (roundedNotionalProgram rate mode quantum quantity outlayPrice, [quantity, outlayPrice])
  | .Quadratic rate mode quantum =>
      some (.Round mode quantum (quadraticProgram rate quantity yesPrice fullPayout),
        [quantity, yesPrice, subtract (.Const fullPayout) yesPrice])
  | .MinTicketPerContract rate minimum mode quantum =>
      some (positiveQuantityProgram quantity
        (.Greatest (.Const minimum) (.Round mode quantum (.Mul (.Const rate) quantity))), [quantity])
  | .MinTicketNotional rate minimum mode quantum =>
      some (positiveQuantityProgram quantity
        (.Greatest (.Const minimum) (roundedNotionalProgram rate mode quantum quantity outlayPrice)),
        [quantity, outlayPrice])
  | .TieredNotional tiers mode quantum =>
      some (tierProgram tiers.val mode quantum (.Mul quantity outlayPrice),
        [quantity, outlayPrice] ++ tierCoverageProgram tiers.val (.Mul quantity outlayPrice))
  | .CarryFinancing rate periods mode quantum =>
      some (.Round mode quantum (.Mul (.Mul (.Mul (.Const rate) (.Const periods)) quantity) outlayPrice),
        [quantity, outlayPrice])
  | .QuadraticCumulative _ _ _ _ | .QuadraticAccumulator _ _ _ | .FlatTicket _ => none

def ProgramResult (program : Option (Expr × List Expr)) : opt.Opt fee_expression.FeeExpression → Prop
  | .None => program = none
  | .Some output => program = some (output.charge, output.domain.val)

/-- All ordinary constructors and all finite tier rows are compiled without changing the
source formula. The stateful cases have no independent-execution expression. -/
theorem execution_expression_spec (schedule : fees.FeeSchedule) (quantity yesPrice outlayPrice : Expr)
    (fullPayout : num.Q) (hcap : 4 < Usize.max) :
    fee_expression.execution_expression schedule quantity yesPrice outlayPrice fullPayout
      ⦃ result => ProgramResult (executionProgram schedule quantity yesPrice outlayPrice fullPayout) result ⦄ := by
  unfold fee_expression.execution_expression
  simp only [expression_clone_eq, ok_bind]
  apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Expr) quantity (by simp; omega))
  intro domain hdomain
  have hdomain' : domain.val = [quantity] := by simpa using hdomain
  cases schedule with
  | Zero => simp [num.Q.zero, constant_expression_eq, executionProgram, ProgramResult, hdomain']
  | PerContract rate mode quantum =>
    simp [constant_expression_eq, multiply_expression_eq, round_expression_eq,
      executionProgram, ProgramResult, hdomain']
  | Notional rate mode quantum =>
    apply WP.spec_bind (alloc.vec.Vec.push_spec domain outlayPrice (by rw [hdomain']; simp; omega))
    intro extended hextended
    simp [rounded_notional_eq, executionProgram, ProgramResult, hextended, hdomain']
  | Quadratic rate mode quantum =>
    simp only [quadratic_expression_eq, round_expression_eq, ok_bind]
    apply WP.spec_bind (quadratic_domain_spec quantity yesPrice fullPayout hcap)
    intro extended hextended
    simp [executionProgram, ProgramResult, hextended]
  | QuadraticCumulative rate mode quantum rebate => simp [executionProgram, ProgramResult]
  | QuadraticAccumulator rate tradeQuantum balance => simp [executionProgram, ProgramResult]
  | FlatTicket fee => simp [executionProgram, ProgramResult]
  | MinTicketPerContract rate minimum mode quantum =>
    simp [constant_expression_eq, multiply_expression_eq, round_expression_eq,
      greatest_expression_eq, positive_quantity_fee_eq, executionProgram, ProgramResult, hdomain']
  | MinTicketNotional rate minimum mode quantum =>
    apply WP.spec_bind (alloc.vec.Vec.push_spec domain outlayPrice (by rw [hdomain']; simp; omega))
    intro extended hextended
    simp [rounded_notional_eq, constant_expression_eq, greatest_expression_eq,
      positive_quantity_fee_eq, executionProgram, ProgramResult, hextended, hdomain']
  | TieredNotional tiers mode quantum =>
    apply WP.spec_bind (alloc.vec.Vec.push_spec domain outlayPrice (by rw [hdomain']; simp; omega))
    intro extended hextended
    simp only [multiply_expression_eq, ok_bind]
    apply WP.spec_bind (tiered_domain_spec (alloc.vec.Vec.deref tiers) (.Mul quantity outlayPrice) extended
      (by rw [hextended, hdomain']; simp; omega))
    intro covered hcovered
    apply WP.spec_bind (tiered_expression_spec (alloc.vec.Vec.deref tiers) mode quantum (.Mul quantity outlayPrice))
    intro expression hexpression
    rw [spec_ok]
    simp [ProgramResult, executionProgram, hexpression, hcovered, hextended, hdomain', alloc.vec.Vec.deref]
  | CarryFinancing rate periods mode quantum =>
    apply WP.spec_bind (alloc.vec.Vec.push_spec domain outlayPrice (by rw [hdomain']; simp; omega))
    intro extended hextended
    simp [constant_expression_eq, multiply_expression_eq, round_expression_eq,
      executionProgram, ProgramResult, hextended, hdomain']

/-- The actual compiler performs the original numeric schedule validation before constructing
its expression. The premise is representation capacity, never a successful fee computation. -/
theorem compile_execution_fee_spec (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity yesPrice outlayPrice : Expr) (fullPayout : num.Q) (B : Nat)
    (hper : IsPerFillSchedule schedule) (hf : QWF fullPayout)
    (hsl : feeScheduleLimbs schedule ≤ B) (hfl : qLimbs fullPayout ≤ B)
    (htier : tierLenOk schedule) (hcap : 128 * B + 256 < Usize.max) :
    fee_expression.compile_execution_fee schedule quantity yesPrice outlayPrice fullPayout
      ⦃ result => match result with
      | .None => SemArb.Realization.OrdinaryFee.ordinaryFee schedule hs 0 0 (absQ fullPayout) = none
      | .Some output =>
          SemArb.Realization.OrdinaryFee.ordinaryFee schedule hs 0 0 (absQ fullPayout) ≠ none ∧
          executionProgram schedule quantity yesPrice outlayPrice fullPayout =
            some (output.charge, output.domain.val) ⦄ := by
  unfold fee_expression.compile_execution_fee
  simp only [num.Q.zero, ok_bind]
  apply WP.spec_bind (SemArb.Realization.OrdinaryFee.fill_fee_spec schedule hs .Zero .Zero fullPayout B
    hper (by trivial) (by trivial) hf hsl (by simp [qLimbs]) (by simp [qLimbs]) hfl htier hcap)
  intro checked hchecked
  have hnonempty : executionProgram schedule quantity yesPrice outlayPrice fullPayout ≠ none := by
    cases schedule <;> simp_all [executionProgram, IsPerFillSchedule]
  cases checked with
  | None =>
    rw [spec_ok]
    simpa [SemArb.Realization.OrdinaryFee.optValue, absQ] using hchecked.1.symm
  | Some value =>
    refine spec_mono (execution_expression_spec schedule quantity yesPrice outlayPrice fullPayout (by omega)) ?_
    intro result hresult
    cases result with
    | None => exact False.elim (hnonempty hresult)
    | Some output =>
      refine ⟨?_, hresult⟩
      have hv : some (absQ value) = SemArb.Realization.OrdinaryFee.ordinaryFee schedule hs 0 0 (absQ fullPayout) := by
        simpa [SemArb.Realization.OrdinaryFee.optValue, absQ] using hchecked.1
      rw [← hv]
      simp


def tierValue (tiers : List fees.FeeTier) (mode : amount.Rounding) (quantum : num.PosQ)
    (notional : ℚ) : ℚ :=
  ((firstTierRate tiers notional).map
    (fun rate => roundFee (absRounding mode) (absPosQ quantum) (rate * notional))).getD 0

theorem tier_program_semantics (tiers : List fees.FeeTier) (mode : amount.Rounding)
    (quantum : num.PosQ) (notional : Expr) (n : Meaning)
    (htiers : ∀ tier ∈ tiers, FeeTierWF tier) (hq : PosQWF quantum)
    (hn : Represents notional n) :
    Represents (tierProgram tiers mode quantum notional)
      (fun env => tierValue tiers mode quantum (n env)) := by
  induction tiers with
  | nil => exact represents_constant .Zero (by trivial)
  | cons tier rest ih =>
    have ht := htiers tier (by simp)
    have hrest := ih (fun t hm => htiers t (List.mem_cons_of_mem tier hm))
    have hcharge := represents_round mode quantum _ _ hq
      (represents_multiply _ _ _ _ (represents_constant tier.rate ht.1) hn)
    cases hu : tier.upper_notional with
    | None => simpa [tierProgram, tierProgramStep, hu, tierValue, firstTierRate] using hcharge
    | Some upper =>
      have huwf : QWF upper := by simpa [FeeTierWF, hu] using ht.2
      have hupper := represents_constant upper huwf
      have hbranch := represents_conditional _ _ _ _ _ _ _ _ hn hupper hcharge hrest
      simp only [tierProgram, List.foldr_cons, tierProgramStep, hu]
      refine represents_congr _ _ _ hbranch ?_
      intro env
      by_cases hle : n env ≤ absQ upper <;>
        simp [tierValue, firstTierRate, hu, hle]

def executionValue (schedule : fees.FeeSchedule) (quantity yesPrice outlayPrice fullPayout : ℚ) : ℚ :=
  match schedule with
  | .Zero => 0
  | .PerContract rate mode quantum =>
      roundFee (absRounding mode) (absPosQ quantum) (absQ rate * quantity)
  | .Notional rate mode quantum =>
      roundFee (absRounding mode) (absPosQ quantum) (absQ rate * quantity * outlayPrice)
  | .Quadratic rate mode quantum =>
      roundFee (absRounding mode) (absPosQ quantum) (quadRaw (absQ rate) quantity yesPrice fullPayout)
  | .MinTicketPerContract rate minimum mode quantum =>
      if quantity ≤ 0 then 0 else
        max (absQ minimum) (roundFee (absRounding mode) (absPosQ quantum) (absQ rate * quantity))
  | .MinTicketNotional rate minimum mode quantum =>
      if quantity ≤ 0 then 0 else
        max (absQ minimum) (roundFee (absRounding mode) (absPosQ quantum) (absQ rate * quantity * outlayPrice))
  | .TieredNotional tiers mode quantum => tierValue tiers.val mode quantum (quantity * outlayPrice)
  | .CarryFinancing rate periods mode quantum =>
      roundFee (absRounding mode) (absPosQ quantum) ((absQ rate * absQ periods) * quantity * outlayPrice)
  | .FlatTicket _ | .QuadraticCumulative _ _ _ _ | .QuadraticAccumulator _ _ _ => 0

theorem rounded_notional_program_semantics (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (quantity price : Expr) (q p : Meaning)
    (hr : QWF rate) (hqm : PosQWF quantum) (hq : Represents quantity q) (hp : Represents price p) :
    Represents (roundedNotionalProgram rate mode quantum quantity price)
      (fun env => roundFee (absRounding mode) (absPosQ quantum) (absQ rate * q env * p env)) :=
  represents_round _ _ _ _ hqm
    (represents_multiply _ _ _ _ (represents_multiply _ _ _ _ (represents_constant rate hr) hq) hp)

/-- Full expression semantics, before restricting to the source support inequalities. -/
theorem execution_program_semantics (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity yesPrice outlayPrice : Expr) (fullPayout : num.Q) (charge : Expr) (domain : List Expr)
    (q p o : Meaning) (hf : QWF fullPayout)
    (hq : Represents quantity q) (hp : Represents yesPrice p) (ho : Represents outlayPrice o)
    (hprogram : executionProgram schedule quantity yesPrice outlayPrice fullPayout = some (charge, domain)) :
    Represents charge (fun env => executionValue schedule (q env) (p env) (o env) (absQ fullPayout)) := by
  have hzero : Represents (.Const .Zero) (fun _ => (0 : ℚ)) := represents_constant .Zero (by trivial)
  cases schedule with
  | Zero =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact hzero
  | PerContract rate mode quantum =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact represents_round _ _ _ _ hs.2
      (represents_multiply _ _ _ _ (represents_constant rate hs.1) hq)
  | Notional rate mode quantum =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact rounded_notional_program_semantics rate mode quantum quantity outlayPrice q o hs.1 hs.2 hq ho
  | Quadratic rate mode quantum =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact represents_round _ _ _ _ hs.2
      (quadratic_program_semantics rate fullPayout quantity yesPrice q p hs.1 hf hq hp)
  | MinTicketPerContract rate minimum mode quantum =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact represents_conditional _ _ _ _ _ _ _ _ hq hzero hzero
      (represents_greatest _ _ _ _ (represents_constant minimum hs.2.1)
        (represents_round _ _ _ _ hs.2.2
          (represents_multiply _ _ _ _ (represents_constant rate hs.1) hq)))
  | MinTicketNotional rate minimum mode quantum =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact represents_conditional _ _ _ _ _ _ _ _ hq hzero hzero
      (represents_greatest _ _ _ _ (represents_constant minimum hs.2.1)
        (rounded_notional_program_semantics rate mode quantum quantity outlayPrice q o hs.1 hs.2.2 hq ho))
  | TieredNotional tiers mode quantum =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact tier_program_semantics tiers.val mode quantum (.Mul quantity outlayPrice)
      (fun env => q env * o env) hs.1 hs.2 (represents_multiply _ _ _ _ hq ho)
  | CarryFinancing rate periods mode quantum =>
    simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
    rw [← hprogram.1]
    exact represents_round _ _ _ _ hs.2.2
      (represents_multiply _ _ _ _ (represents_multiply _ _ _ _
        (represents_multiply _ _ _ _ (represents_constant rate hs.1)
          (represents_constant periods hs.2.1)) hq) ho)
  | FlatTicket _ | QuadraticCumulative _ _ _ _ | QuadraticAccumulator _ _ _ =>
    simp [executionProgram] at hprogram

def feePrice (schedule : fees.FeeSchedule) (yesPrice outlayPrice : ℚ) : ℚ :=
  match schedule with
  | .Quadratic _ _ _ => yesPrice
  | _ => outlayPrice

def TierCovered (schedule : fees.FeeSchedule) (quantity outlayPrice : ℚ) : Prop :=
  match schedule with
  | .TieredNotional tiers _ _ => firstTierRate tiers.val (quantity * outlayPrice) ≠ none
  | _ => True

theorem execution_value_agrees (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity yesPrice outlayPrice fullPayout : ℚ) (hper : IsPerFillSchedule schedule)
    (hq : 0 ≤ quantity) (hcoverage : TierCovered schedule quantity outlayPrice) :
    venuePerFillFee schedule hs quantity (feePrice schedule yesPrice outlayPrice) fullPayout =
      some (executionValue schedule quantity yesPrice outlayPrice fullPayout) := by
  have hqzero : quantity ≤ 0 ↔ quantity = 0 := ⟨fun h => le_antisymm h hq, fun h => by simp [h]⟩
  cases schedule with
  | TieredNotional tiers mode quantum =>
    cases hselected : firstTierRate tiers.val (quantity * outlayPrice) with
    | none => exact False.elim (hcoverage hselected)
    | some rate =>
      simp [venuePerFillFee, feePrice, executionValue, tierValue, hselected,
        roundFee, SemArb.World.Rounding.apply, absQuantum]
  | Zero | PerContract _ _ _ | Notional _ _ _ | Quadratic _ _ _
  | MinTicketPerContract _ _ _ _ | MinTicketNotional _ _ _ _ | CarryFinancing _ _ _ _ =>
    simp [venuePerFillFee, feePrice, executionValue, hqzero,
      roundFee, SemArb.World.Rounding.apply, absQuantum]
  | FlatTicket _ | QuadraticCumulative _ _ _ _ | QuadraticAccumulator _ _ _ =>
    exact False.elim hper

/-- A source support predicate is an exact conjunction of the returned inequalities. -/
def ExpressionDomain (expressions : List Expr) (env : Std.Usize → ℚ) : Prop :=
  ∀ expression ∈ expressions, ∃ hwf : ScalarExprWF expression,
    0 ≤ (absScalarExpr id expression hwf).eval env

theorem expression_domain_value (expressions : List Expr) (env : Std.Usize → ℚ)
    (expression : Expr) (f : Meaning) (hd : ExpressionDomain expressions env)
    (hm : expression ∈ expressions) (hr : Represents expression f) : 0 ≤ f env := by
  obtain ⟨hwf, hvalue⟩ := hd expression hm
  simpa only [hr.2 env] using hvalue

theorem tier_coverage_program_sound (tiers : List fees.FeeTier) (notional : Expr) (n : Meaning)
    (hn : Represents notional n) (htiers : ∀ tier ∈ tiers, FeeTierWF tier)
    (hne : tiers ≠ []) (env : Std.Usize → ℚ)
    (hd : ExpressionDomain (tierCoverageProgram tiers notional) env) :
    firstTierRate tiers (n env) ≠ none := by
  have hlen : 0 < tiers.length := List.length_pos_iff.mpr hne
  have hlast : tiers.length - 1 < tiers.length := by omega
  let last := tiers[tiers.length - 1]'hlast
  have hlastmem : last ∈ tiers := List.getElem_mem hlast
  have hlastwf := htiers last hlastmem
  have hcovered : match last.upper_notional with
      | .None => True
      | .Some upper => n env ≤ absQ upper := by
    cases hu : last.upper_notional with
    | None => trivial
    | Some upper =>
      have huw : QWF upper := by simpa [FeeTierWF, hu] using hlastwf.2
      have hr := represents_subtract _ _ _ _ (represents_constant upper huw) hn
      have hm : subtract (.Const upper) notional ∈ tierCoverageProgram tiers notional := by
        dsimp only [last] at hu
        simp [tierCoverageProgram, Nat.ne_of_gt hlen, hu]
      have hnonnegative := expression_domain_value _ env _ _ hd hm hr
      linarith
  have hsome := firstTierRate_isSome_of_exists ⟨last, hlastmem, hcovered⟩
  intro hnone
  simp [hnone] at hsome


def priceIncrementValue (perPrice : Bool) (mode : amount.Rounding) (quantum : num.PosQ)
    (raw priceRaw priceRounded : ℚ) : ℚ × ℚ × ℚ :=
  if perPrice then
    let nextRaw := priceRaw + raw
    let rounded := roundFee (absRounding mode) (absPosQ quantum) nextRaw
    (rounded - priceRounded, nextRaw, rounded)
  else (roundFee (absRounding mode) (absPosQ quantum) raw, priceRaw, priceRounded)

theorem price_increment_program_semantics (perPrice : Bool) (mode : amount.Rounding)
    (quantum : num.PosQ) (raw priceRaw priceRounded : Expr) (r pr pd : Meaning)
    (hq : PosQWF quantum) (hr : Represents raw r) (hpr : Represents priceRaw pr)
    (hpd : Represents priceRounded pd) :
    Represents (priceIncrementProgram perPrice mode quantum raw priceRaw priceRounded).1
      (fun env => (priceIncrementValue perPrice mode quantum (r env) (pr env) (pd env)).1) ∧
    Represents (priceIncrementProgram perPrice mode quantum raw priceRaw priceRounded).2.1
      (fun env => (priceIncrementValue perPrice mode quantum (r env) (pr env) (pd env)).2.1) ∧
    Represents (priceIncrementProgram perPrice mode quantum raw priceRaw priceRounded).2.2
      (fun env => (priceIncrementValue perPrice mode quantum (r env) (pr env) (pd env)).2.2) := by
  cases perPrice with
  | false => exact ⟨represents_round _ _ _ _ hq hr, hpr, hpd⟩
  | true =>
    have hnext := represents_add _ _ _ _ hpr hr
    have hrounded := represents_round mode quantum _ _ hq hnext
    exact ⟨represents_subtract _ _ _ _ hrounded hpd, hnext, hrounded⟩

def cumulativeValue (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (perPrice : Bool) (fullPayout : num.Q) (quantity price raw collected priceRaw priceRounded : ℚ) :
    ℚ × ℚ × ℚ × ℚ × ℚ :=
  let incrementalRaw := quadRaw (absQ rate) quantity price (absQ fullPayout)
  let nextRaw := raw + incrementalRaw
  let increment := priceIncrementValue perPrice mode quantum incrementalRaw priceRaw priceRounded
  let cap := roundFee (absRounding mode) (absPosQ quantum) nextRaw
  let charge := min increment.1 (max 0 (cap - collected))
  (charge, nextRaw, collected + charge, increment.2.1, increment.2.2)

/-- All five outputs share the original quantity, price, cumulative assessment and selected
native-price cell. A role or price change cannot silently reset the order state. -/
theorem cumulative_program_semantics (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (perPrice : Bool) (fullPayout : num.Q)
    (fill : fee_expression.FeeFillExpressions) (state : fee_expression.CumulativeFeeStateExpressions)
    (q p raw collected priceRaw priceRounded : Meaning) (hr : QWF rate)
    (hqm : PosQWF quantum) (hf : QWF fullPayout)
    (hq : Represents fill.quantity q) (hp : Represents fill.yes_price p)
    (hraw : Represents state.raw raw) (hc : Represents state.collected collected)
    (hpr : Represents state.price_raw priceRaw) (hpd : Represents state.price_rounded priceRounded) :
    let program := cumulativeProgram rate mode quantum perPrice fullPayout fill state
    let values := fun env => cumulativeValue rate mode quantum perPrice fullPayout
      (q env) (p env) (raw env) (collected env) (priceRaw env) (priceRounded env)
    Represents program.1 (fun env => (values env).1) ∧
    Represents program.2.1 (fun env => (values env).2.1) ∧
    Represents program.2.2.1 (fun env => (values env).2.2.1) ∧
    Represents program.2.2.2.1 (fun env => (values env).2.2.2.1) ∧
    Represents program.2.2.2.2 (fun env => (values env).2.2.2.2) := by
  have hincremental := quadratic_program_semantics rate fullPayout fill.quantity fill.yes_price q p hr hf hq hp
  have hnext := represents_add _ _ _ _ hraw hincremental
  have hincrement := price_increment_program_semantics perPrice mode quantum _ _ _ _ _ _ hqm hincremental hpr hpd
  have hcap := represents_round mode quantum _ _ hqm hnext
  have hzero : Represents (.Const .Zero) (fun _ => (0 : ℚ)) := represents_constant .Zero (by trivial)
  have hroom := represents_greatest _ _ _ _ hzero (represents_subtract _ _ _ _ hcap hc)
  have hcharge := represents_least _ _ _ _ hincrement.1 hroom
  exact ⟨hcharge, hnext, represents_add _ _ _ _ hc hcharge, hincrement.2.1, hincrement.2.2⟩

def selectedPriceState (levels : List FeePriceLevel) (price : ℚ) : ℚ × ℚ :=
  let index := levels.findIdx (fun level => decide (level.price = price))
  if hit : index < levels.length then
    ((levels[index]'hit).cumulativeRaw, (levels[index]'hit).previousRounded)
  else (0, 0)

/-- The local cell values are derived from the same exact native-price lookup as the actual
map update. A previously unseen price has precisely zero cumulative raw and rounded amount. -/
theorem price_level_selected_delta (mode : SemArb.World.Rounding) (quantum : SemArb.World.Quantum)
    (levels : List FeePriceLevel) (price raw : ℚ) :
    (priceLevelStep mode quantum levels price raw).1 =
      mode.apply quantum ((selectedPriceState levels price).1 + raw) -
        (selectedPriceState levels price).2 := by
  by_cases hit : levels.findIdx (fun level => decide (level.price = price)) < levels.length
  · simp [priceLevelStep, selectedPriceState, hit]
  · simp [priceLevelStep, selectedPriceState, hit]

/-- Compiled cumulative order globals agree with the already refined original map transition.
The map itself remains the complete source state, including all untouched native prices. -/
theorem cumulative_value_source_step (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (perPrice : Bool) (fullPayout : num.Q)
    (state : CumulativeFeeState) (fill : fees.FillTerm) (hq : PosQWF quantum) :
    let cell := selectedPriceState state.levels (absQ fill.yes_price)
    let values := cumulativeValue rate mode quantum perPrice fullPayout
      (absQ fill.qty) (absQ fill.yes_price) state.raw state.collected cell.1 cell.2
    let next := cumulativeStep (absQ rate) (absRounding mode) (absQuantum quantum hq)
      perPrice (absQ fullPayout) state fill
    values.2.1 = next.raw ∧ values.2.2.1 = next.collected ∧
      next.charges = state.charges ++ [values.1] := by
  cases perPrice with
  | false => exact ⟨rfl, rfl, rfl⟩
  | true =>
    dsimp only [cumulativeValue, cumulativeStep, priceIncrementValue]
    simp only [↓reduceIte]
    rw [price_level_selected_delta]
    simp [roundFee, SemArb.World.Rounding.apply, absQuantum]


theorem ordinary_fee_defined_domain (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity price fullPayout : ℚ)
    (h : SemArb.Realization.OrdinaryFee.ordinaryFee schedule hs quantity price fullPayout ≠ none) :
    SemArb.Realization.OrdinaryFee.OrdinaryDomain schedule quantity price fullPayout := by
  classical
  by_contra hbad
  exact h (by simp [SemArb.Realization.OrdinaryFee.ordinaryFee, hbad])

/-- Returned support expressions enforce the original dynamic fee domain, including finite
tier coverage. A tier table's last finite cap never becomes an implicit zero-fee tail. -/
theorem execution_program_domain (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity yesPrice outlayPrice : Expr) (fullPayout : num.Q) (charge : Expr) (domain : List Expr)
    (q p o : Meaning) (hf : QWF fullPayout)
    (hq : Represents quantity q) (hp : Represents yesPrice p) (ho : Represents outlayPrice o)
    (hprogram : executionProgram schedule quantity yesPrice outlayPrice fullPayout = some (charge, domain))
    (hstatic : SemArb.Realization.OrdinaryFee.OrdinaryDomain schedule 0 0 (absQ fullPayout))
    (env : Std.Usize → ℚ) (hd : ExpressionDomain domain env) :
    SemArb.Realization.OrdinaryFee.OrdinaryDomain schedule (q env) (feePrice schedule (p env) (o env))
      (absQ fullPayout) ∧ TierCovered schedule (q env) (o env) := by
  have hqmem : quantity ∈ domain := by
    cases schedule <;> simp [executionProgram] at hprogram
    all_goals rw [← hprogram.2]; simp
  have hqn := expression_domain_value domain env quantity q hd hqmem hq
  have hon (hm : outlayPrice ∈ domain) : 0 ≤ o env :=
    expression_domain_value domain env outlayPrice o hd hm ho
  cases schedule with
  | Zero => exact ⟨⟨hqn, hstatic.2.1, trivial⟩, trivial⟩
  | PerContract rate mode quantum => exact ⟨⟨hqn, hstatic.2.1, hstatic.2.2⟩, trivial⟩
  | Notional rate mode quantum =>
    have homem : outlayPrice ∈ domain := by
      have h := hprogram
      simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp
    exact ⟨⟨hqn, hstatic.2.1, hstatic.2.2.1, hon homem⟩, trivial⟩
  | Quadratic rate mode quantum =>
    have hpmem : yesPrice ∈ domain := by
      have h := hprogram
      simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp
    have hcmem : subtract (.Const fullPayout) yesPrice ∈ domain := by
      have h := hprogram
      simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp
    have hpn := expression_domain_value domain env yesPrice p hd hpmem hp
    have hcn := expression_domain_value domain env (subtract (.Const fullPayout) yesPrice)
      (fun env => absQ fullPayout - p env) hd hcmem
      (represents_subtract _ _ _ _ (represents_constant fullPayout hf) hp)
    exact ⟨⟨hqn, hstatic.2.1, hstatic.2.2.1, hstatic.2.2.2.1, hpn, by change p env ≤ absQ fullPayout; linarith⟩, trivial⟩
  | MinTicketPerContract rate minimum mode quantum =>
    exact ⟨⟨hqn, hstatic.2.1, hstatic.2.2⟩, trivial⟩
  | MinTicketNotional rate minimum mode quantum =>
    have hom : outlayPrice ∈ domain := by
      have h := hprogram
      simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp
    exact ⟨⟨hqn, hstatic.2.1, hstatic.2.2.1, hstatic.2.2.2.1, hon hom⟩, trivial⟩
  | TieredNotional tiers mode quantum =>
    have hom : outlayPrice ∈ domain := by
      have h := hprogram
      simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp
    have hcov : ExpressionDomain (tierCoverageProgram tiers.val (.Mul quantity outlayPrice)) env := by
      intro expression hexpression
      apply hd expression
      simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at hprogram
      rw [← hprogram.2]
      exact List.mem_append_right _ hexpression
    exact ⟨⟨hqn, hstatic.2.1, hon hom, hstatic.2.2.2⟩,
      tier_coverage_program_sound tiers.val (.Mul quantity outlayPrice) (fun env => q env * o env)
        (represents_multiply _ _ _ _ hq ho) hs.1 hstatic.2.2.2.1 env hcov⟩
  | CarryFinancing rate periods mode quantum =>
    have hom : outlayPrice ∈ domain := by
      have h := hprogram
      simp only [executionProgram, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp
    exact ⟨⟨hqn, hstatic.2.1, hstatic.2.2.1, hstatic.2.2.2.1, hon hom⟩, trivial⟩
  | FlatTicket _ | QuadraticCumulative _ _ _ _ | QuadraticAccumulator _ _ _ =>
    simp [executionProgram] at hprogram

/-- The source-constructed charge equals the original mathematical fee on every environment
satisfying its returned support. Combined with `fill_fee_spec`, this is the exact evaluator
correspondence for every admitted execution, not a comparison at a selected sample. -/
theorem execution_program_fee_sound (schedule : fees.FeeSchedule) (hs : FeeScheduleWF schedule)
    (quantity yesPrice outlayPrice : Expr) (fullPayout : num.Q) (charge : Expr) (domain : List Expr)
    (q p o : Meaning) (hf : QWF fullPayout)
    (hq : Represents quantity q) (hp : Represents yesPrice p) (ho : Represents outlayPrice o)
    (hper : IsPerFillSchedule schedule)
    (hprogram : executionProgram schedule quantity yesPrice outlayPrice fullPayout = some (charge, domain))
    (hstatic : SemArb.Realization.OrdinaryFee.ordinaryFee schedule hs 0 0 (absQ fullPayout) ≠ none) :
    ∃ hc : ScalarExprWF charge, ∀ env, ExpressionDomain domain env →
      SemArb.Realization.OrdinaryFee.ordinaryFee schedule hs (q env)
        (feePrice schedule (p env) (o env)) (absQ fullPayout) =
        some ((absScalarExpr id charge hc).eval env) := by
  have hr := execution_program_semantics schedule hs quantity yesPrice outlayPrice fullPayout charge domain
    q p o hf hq hp ho hprogram
  refine ⟨hr.1, ?_⟩
  intro env hd
  have hdomain := execution_program_domain schedule hs quantity yesPrice outlayPrice fullPayout charge domain
    q p o hf hq hp ho hprogram (ordinary_fee_defined_domain schedule hs 0 0 (absQ fullPayout) hstatic) env hd
  rw [SemArb.Realization.OrdinaryFee.ordinary_fee_of_domain schedule hs _ _ _ hdomain.1,
    execution_value_agrees schedule hs _ _ _ _ hper hdomain.1.1 hdomain.2, hr.2 env]

end SemArb.Realization.FeeExpression
