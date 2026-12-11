import SemArb.Realization.FeeExpression

/-! A cumulative fee cap is a support condition, not a fee-allocation law. These theorems
preserve the one native charge coordinate in both cash and cumulative collection state;
they do not license an arbitrary low-fee law or replace a source's per-execution rule. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SemArb.Realization.FeeCapExpression

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.Funding
open SemArb.Realization.PolicyOperator SemArb.Realization.FeeExpression
open SemArb.Realization.FeePosting

structure CapProgram where
  nextRaw : Expr
  nextCollected : Expr
  roundedCap : Expr
  domain : List Expr

def cumulativeCapProgram (rate : num.Q) (mode : amount.Rounding) (quantum : num.PosQ)
    (fullPayout : num.Q) (quantity price raw collected charge : Expr) : CapProgram :=
  let nextRaw := .Add raw (quadraticProgram rate quantity price fullPayout)
  let nextCollected := .Add collected charge
  let priorCap := .Round mode quantum raw
  let cap := .Round mode quantum nextRaw
  let zero : Expr := .Const .Zero
  ⟨nextRaw, nextCollected, cap,
    [quantity, price, subtract (.Const fullPayout) price, raw, collected, charge,
     subtract priorCap collected, subtract cap nextCollected,
     .IfLe quantity zero (subtract zero charge) zero]⟩

def CapSupport (rate : ℚ) (mode : SemArb.World.Rounding) (quantum fullPayout : ℚ)
    (quantity price raw collected charge : ℚ) : Prop :=
  0 ≤ quantity ∧ 0 ≤ price ∧ price ≤ fullPayout ∧
  0 ≤ raw ∧ 0 ≤ collected ∧ 0 ≤ charge ∧
  collected ≤ roundFee mode quantum raw ∧
  collected + charge ≤ roundFee mode quantum (raw + quadRaw rate quantity price fullPayout) ∧
  (quantity = 0 → charge = 0)

theorem domain_cons_iff (expression : Expr) (meaning : Meaning) (rest : List Expr)
    (h : Represents expression meaning) (env : Std.Usize → ℚ) :
    ExpressionDomain (expression :: rest) env ↔ 0 ≤ meaning env ∧ ExpressionDomain rest env := by
  constructor
  · intro hd
    refine ⟨expression_domain_value _ env expression meaning hd (by simp) h, ?_⟩
    intro item hitem
    exact hd item (List.mem_cons_of_mem expression hitem)
  · rintro ⟨hvalue, hrest⟩ item hitem
    rcases List.mem_cons.mp hitem with rfl | hitem
    · exact ⟨h.1, by simpa only [h.2 env] using hvalue⟩
    · exact hrest item hitem

theorem conditional_no_fill_iff (quantity charge : ℚ) (hq : 0 ≤ quantity) (hc : 0 ≤ charge) :
    (0 ≤ if quantity ≤ 0 then -charge else 0) ↔ (quantity = 0 → charge = 0) := by
  by_cases hzero : quantity = 0
  · simp [hzero]
    exact ⟨fun h => le_antisymm (by linarith) hc, fun h => by simp [h]⟩
  · have hpositive : 0 < quantity := lt_of_le_of_ne hq (Ne.symm hzero)
    simp [not_le_of_gt hpositive, hzero]

theorem cumulative_cap_program_semantics (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (fullPayout : num.Q) (quantity price raw collected charge : Expr)
    (q p r c f : Meaning) (hrate : QWF rate) (hquantum : PosQWF quantum)
    (hfull : QWF fullPayout) (hq : Represents quantity q) (hp : Represents price p)
    (hr : Represents raw r) (hc : Represents collected c) (hf : Represents charge f) :
    let program := cumulativeCapProgram rate mode quantum fullPayout quantity price raw collected charge
    Represents program.nextRaw
        (fun env => r env + quadRaw (absQ rate) (q env) (p env) (absQ fullPayout)) ∧
    Represents program.nextCollected (fun env => c env + f env) ∧
    Represents program.roundedCap (fun env => roundFee (absRounding mode) (absPosQ quantum)
      (r env + quadRaw (absQ rate) (q env) (p env) (absQ fullPayout))) ∧
    ∀ env, ExpressionDomain program.domain env ↔
      CapSupport (absQ rate) (absRounding mode) (absPosQ quantum) (absQ fullPayout)
        (q env) (p env) (r env) (c env) (f env) := by
  have hraw := quadratic_program_semantics rate fullPayout quantity price q p hrate hfull hq hp
  have hnextRaw := represents_add _ _ _ _ hr hraw
  have hnextCollected := represents_add _ _ _ _ hc hf
  have hpreviousCap := represents_round mode quantum raw r hquantum hr
  have hcap := represents_round mode quantum _ _ hquantum hnextRaw
  have hcomplement := represents_subtract _ _ _ _ (represents_constant fullPayout hfull) hp
  have hpreviousRoom := represents_subtract _ _ _ _ hpreviousCap hc
  have hnextRoom := represents_subtract _ _ _ _ hcap hnextCollected
  have hzero : Represents (.Const .Zero) (fun _ => (0 : ℚ)) := represents_constant .Zero (by trivial)
  have hnoFill := represents_conditional _ _ _ _ _ _ _ _ hq hzero
    (represents_subtract _ _ _ _ hzero hf) hzero
  refine ⟨hnextRaw, hnextCollected, hcap, ?_⟩
  intro env
  change ExpressionDomain
      [quantity, price, subtract (.Const fullPayout) price, raw, collected, charge,
       subtract (.Round mode quantum raw) collected,
       subtract (.Round mode quantum (.Add raw (quadraticProgram rate quantity price fullPayout)))
         (.Add collected charge),
       .IfLe quantity (.Const .Zero) (subtract (.Const .Zero) charge) (.Const .Zero)] env ↔ _
  simp only [subtract]
  rw [domain_cons_iff _ _ _ hq, domain_cons_iff _ _ _ hp,
    domain_cons_iff _ _ _ hcomplement, domain_cons_iff _ _ _ hr,
    domain_cons_iff _ _ _ hc, domain_cons_iff _ _ _ hf,
    domain_cons_iff _ _ _ hpreviousRoom, domain_cons_iff _ _ _ hnextRoom,
    domain_cons_iff _ _ _ hnoFill]
  simp only [ExpressionDomain, List.not_mem_nil, false_implies, implies_true, and_true,
    zero_sub, sub_nonneg, CapSupport]
  constructor
  · rintro ⟨hqn, hpn, hpF, hrn, hcn, hfn, hprev, hnext, hfill⟩
    exact ⟨hqn, hpn, hpF, hrn, hcn, hfn, hprev, hnext,
      (conditional_no_fill_iff (q env) (f env) hqn hfn).mp hfill⟩
  · rintro ⟨hqn, hpn, hpF, hrn, hcn, hfn, hprev, hnext, hfill⟩
    exact ⟨hqn, hpn, hpF, hrn, hcn, hfn, hprev, hnext,
      (conditional_no_fill_iff (q env) (f env) hqn hfn).mpr hfill⟩

/-- Each admitted prefix preserves nonnegative accumulated raw and collected fees and the
published total cap. This is intentionally weaker than a full assessment-allocation law. -/
theorem cap_prefix_preserved (rate : ℚ) (mode : SemArb.World.Rounding)
    (quantum fullPayout quantity price raw collected charge : ℚ)
    (hrate : 0 ≤ rate) (hfull : 0 < fullPayout)
    (h : CapSupport rate mode quantum fullPayout quantity price raw collected charge) :
    0 ≤ raw + quadRaw rate quantity price fullPayout ∧
    0 ≤ collected + charge ∧
    collected + charge ≤ roundFee mode quantum (raw + quadRaw rate quantity price fullPayout) ∧
    (quantity = 0 → charge = 0) := by
  rcases h with ⟨hq, hp, hpF, hr, hc, hf, _, hcap, hzero⟩
  exact ⟨add_nonneg hr (quadRaw_nonneg hrate hq hp hpF hfull), add_nonneg hc hf, hcap, hzero⟩

/-- The actual compiler preserves the same charge syntax and emits every prefix condition.
Static rate/payout rejection is exact; no sampled fee or computed result is an assumption. -/
theorem compile_cumulative_fee_cap_spec (rate : num.Q) (mode : amount.Rounding)
    (quantum : num.PosQ) (fullPayout : num.Q) (fill : fee_expression.FeeFillExpressions)
    (state : fee_expression.CumulativeFeeTotalsExpressions) (charge : Expr) (B : Nat)
    (hr : QWF rate) (hf : QWF fullPayout) (hrb : qLimbs rate ≤ B)
    (hfb : qLimbs fullPayout ≤ B) (hcap : 128 * B + 256 < Usize.max) :
    fee_expression.compile_cumulative_fee_cap rate mode quantum fullPayout fill state charge
      ⦃ result => match result with
      | .None => ¬StaticQuadraticDomain rate fullPayout
      | .Some output =>
          let program := cumulativeCapProgram rate mode quantum fullPayout
            fill.quantity fill.yes_price state.raw state.collected charge
          StaticQuadraticDomain rate fullPayout ∧ output.fee.charge = charge ∧
          output.next_raw = program.nextRaw ∧ output.next_collected = program.nextCollected ∧
          output.rounded_cap = program.roundedCap ∧ output.fee.domain.val = program.domain ⦄ := by
  unfold fee_expression.compile_cumulative_fee_cap
  simp only [num.Q.zero, ok_bind]
  apply WP.spec_bind (quadratic_static_check_spec rate fullPayout B hr hf hrb hfb hcap)
  intro checked hchecked
  cases checked with
  | None => simpa using hchecked
  | Some value =>
    simp only [quadratic_expression_eq, add_expression_eq, round_expression_eq,
      constant_expression_eq, ok_bind]
    apply WP.spec_bind (quadratic_domain_spec fill.quantity fill.yes_price fullPayout (by omega))
    intro domain hdomain
    simp only [expression_clone_eq, ok_bind]
    apply WP.spec_bind (require_nonnegative_spec domain state.raw (by rw [hdomain]; simp; omega))
    intro rawDomain hrawDomain
    apply WP.spec_bind (require_nonnegative_spec rawDomain state.collected
      (by rw [hrawDomain, hdomain]; simp; omega))
    intro collectedDomain hcollectedDomain
    apply WP.spec_bind (require_nonnegative_spec collectedDomain charge
      (by rw [hcollectedDomain, hrawDomain, hdomain]; simp; omega))
    intro chargeDomain hchargeDomain
    simp only [subtract_expression_eq, ok_bind]
    apply WP.spec_bind (require_nonnegative_spec chargeDomain
      (.Add (.Round mode quantum state.raw) (.Neg state.collected))
      (by rw [hchargeDomain, hcollectedDomain, hrawDomain, hdomain]; simp; omega))
    intro priorDomain hpriorDomain
    apply WP.spec_bind (require_nonnegative_spec priorDomain
      (.Add (.Round mode quantum (.Add state.raw (quadraticProgram rate fill.quantity fill.yes_price fullPayout)))
        (.Neg (.Add state.collected charge)))
      (by rw [hpriorDomain, hchargeDomain, hcollectedDomain, hrawDomain, hdomain]; simp; omega))
    intro nextDomain hnextDomain
    simp only [conditional_expression_eq, ok_bind]
    apply WP.spec_bind (require_nonnegative_spec nextDomain
      (.IfLe fill.quantity (.Const .Zero) (.Add (.Const .Zero) (.Neg charge)) (.Const .Zero))
      (by rw [hnextDomain, hpriorDomain, hchargeDomain, hcollectedDomain, hrawDomain, hdomain]; simp; omega))
    intro finalDomain hfinalDomain
    rw [spec_ok]
    refine ⟨hchecked, rfl, rfl, rfl, rfl, ?_⟩
    rw [hfinalDomain, hnextDomain, hpriorDomain, hchargeDomain, hcollectedDomain, hrawDomain, hdomain]
    rfl

end SemArb.Realization.FeeCapExpression
