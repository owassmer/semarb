import SemArb.Realization.PolicyStateCost
import SemArb.Realization.StructuralEquality

/-! Exact cancellation uses a sparse algebraic basis of the original joint inputs.
Future inputs do not enter the policy's information state. Source comparisons are
specialized only where the unchanged proof box establishes their outcome. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace SemArb.Realization.PolicyNormalization

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.LinearKernel SemArb.Realization.GrowthLinear
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyState
open SemArb.Realization.PolicyStateCost SemArb.Realization.PolicyInterval
open scoped BigOperators

/-- Machine storage derived from the original syntax, not a financial-domain bound. -/
def normalizationStorage (cost : Nat) : Nat := 32 * (cost + 1) ^ 2 + 128

theorem cost_positive (B : Nat) (expression : Expression) :
    0 < expressionCost B expression := by
  induction expression <;> simp only [expressionCost] at * <;> omega

theorem form_cost_le (B : Nat) (expression : Expression) :
    formLimbCap expression ≤ expressionCost B expression := by
  induction expression with
  | Mul a b iha ihb =>
    cases a <;> cases b <;>
      simp only [formLimbCap, expressionCost] at * <;> omega
  | _ => simp only [formLimbCap, expressionCost] at *; omega

theorem remainder_cost_le (B : Nat) (expression : Expression) :
    remainderCost B expression ≤ 3 * expressionCost B expression := by
  induction expression with
  | Mul a b iha ihb =>
    cases a <;> cases b <;>
      simp only [remainderCost, expressionCost] at * <;> omega
  | _ => simp only [remainderCost, expressionCost] at *; omega

theorem change_input_cost (B C : Nat) (expression : Expression) :
    expressionCost C expression ≤ (C + 1) * expressionCost B expression := by
  induction expression <;> simp only [expressionCost] at * <;> nlinarith

def Specialization (expression : Expression) (bounds : Slice Bound)
    (output : Expression) : Prop :=
  ScalarExprWF output ∧
  (∀ B, expressionCost B output ≤ expressionCost B expression) ∧
  ∀ env, BoxContains bounds env → expressionValue output env = expressionValue expression env

theorem value_add (a b : Expression) (ha : ScalarExprWF a) (hb : ScalarExprWF b)
    (env : Std.Usize → ℚ) :
    expressionValue (.Add a b) env = expressionValue a env + expressionValue b env := by
  simp [expressionValue, ha, hb, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem value_mul (a b : Expression) (ha : ScalarExprWF a) (hb : ScalarExprWF b)
    (env : Std.Usize → ℚ) :
    expressionValue (.Mul a b) env = expressionValue a env * expressionValue b env := by
  simp [expressionValue, ha, hb, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem value_neg (a : Expression) (ha : ScalarExprWF a) (env : Std.Usize → ℚ) :
    expressionValue (.Neg a) env = -expressionValue a env := by
  simp [expressionValue, ha, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem value_least (a b : Expression) (ha : ScalarExprWF a) (hb : ScalarExprWF b)
    (env : Std.Usize → ℚ) :
    expressionValue (.Least a b) env = min (expressionValue a env) (expressionValue b env) := by
  simp [expressionValue, ha, hb, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem value_greatest (a b : Expression) (ha : ScalarExprWF a) (hb : ScalarExprWF b)
    (env : Std.Usize → ℚ) :
    expressionValue (.Greatest a b) env = max (expressionValue a env) (expressionValue b env) := by
  simp [expressionValue, ha, hb, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem value_ifle (a b yes no : Expression) (ha : ScalarExprWF a) (hb : ScalarExprWF b)
    (hy : ScalarExprWF yes) (hn : ScalarExprWF no) (env : Std.Usize → ℚ) :
    expressionValue (.IfLe a b yes no) env =
      if expressionValue a env ≤ expressionValue b env then expressionValue yes env
      else expressionValue no env := by
  simp [expressionValue, ha, hb, hy, hn, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem value_divor (a b otherwise : Expression) (ha : ScalarExprWF a) (hb : ScalarExprWF b)
    (ho : ScalarExprWF otherwise) (env : Std.Usize → ℚ) :
    expressionValue (.DivOr a b otherwise) env =
      if expressionValue b env = 0 then expressionValue otherwise env
      else expressionValue a env / expressionValue b env := by
  simp [expressionValue, ha, hb, ho, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

theorem value_round (mode : amount.Rounding) (quantum : num.PosQ) (a : Expression)
    (hq : PosQWF quantum) (ha : ScalarExprWF a) (env : Std.Usize → ℚ) :
    expressionValue (.Round mode quantum a) env =
      (absRounding mode).apply (absQuantum quantum hq) (expressionValue a env) := by
  simp [expressionValue, hq, ha, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

def ProductNormalization (left right output : Expression) : Prop :=
  ScalarExprWF output ∧
  (∀ B, expressionCost B output ≤ expressionCost B (.Mul left right)) ∧
  ∀ env, expressionValue output env = expressionValue (.Mul left right) env

private theorem value_constant (q : num.Q) (hq : QWF q) (env : Std.Usize → ℚ) :
    expressionValue (.Const q) env = absQ q := by
  simp [expressionValue, hq, ScalarExprWF, absScalarExpr, SemArb.World.ScalarExpr.eval]

private theorem product_unchanged (left right : Expression)
    (hl : ScalarExprWF left) (hr : ScalarExprWF right) :
    ProductNormalization left right (.Mul left right) :=
  ⟨⟨hl, hr⟩, fun _ => le_refl _, fun _ => rfl⟩

private theorem product_zero_left (q zero : num.Q) (right : Expression)
    (hq : QWF q) (hr : ScalarExprWF right)
    (hzero : absQ zero = 0 ∧ QWF zero ∧ qLimbs zero = 0)
    (hvalue : absQ q = 0) : ProductNormalization (.Const q) right (.Const zero) := by
  refine ⟨hzero.2.1, ?_, ?_⟩
  · intro B
    simp only [expressionCost, hzero.2.2]
    omega
  · intro env
    rw [value_mul (.Const q) right hq hr, value_constant q hq, value_constant zero hzero.2.1,
      hzero.1, hvalue, zero_mul]

private theorem product_one_left (q : num.Q) (right : Expression)
    (hq : QWF q) (hr : ScalarExprWF right) (hvalue : absQ q = 1) :
    ProductNormalization (.Const q) right right := by
  refine ⟨hr, ?_, ?_⟩
  · intro B
    simp only [expressionCost]
    omega
  · intro env
    rw [value_mul (.Const q) right hq hr, value_constant q hq, hvalue, one_mul]

private theorem product_commute (left right output : Expression)
    (hl : ScalarExprWF left) (hr : ScalarExprWF right)
    (h : ProductNormalization right left output) : ProductNormalization left right output := by
  refine ⟨h.1, ?_, ?_⟩
  · intro B
    simpa only [expressionCost, Nat.add_comm] using h.2.1 B
  · intro env
    rw [h.2.2 env, value_mul _ _ hr hl, value_mul _ _ hl hr, mul_comm]

private def productRight (left right : Expression) : Result Expression := do
  match right with
  | .Const q =>
    let zero ← num.Q.is_zero q
    if zero then
      let qzero ← num.Q.zero
      policy_operator.constant_expression qzero
    else
      let one ← num.Q.one
      let same ← num.Q.Insts.CoreCmpPartialEqQ.eq q one
      if same then amount.ScalarExpr.Insts.CoreCloneClone.clone core.clone.CloneUsize left
      else ok (.Mul left right)
  | _ => ok (.Mul left right)

private theorem product_right_spec (left right : Expression)
    (hl : ScalarExprWF left) (hr : ScalarExprWF right) :
    productRight left right ⦃ ProductNormalization left right ⦄ := by
  cases right with
  | Const q =>
    unfold productRight
    apply WP.spec_bind (q_is_zero_spec q hr)
    intro zero hzero
    cases zero with
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind q_zero_spec
      intro qzero hqzero
      rw [constant_expression_eq, spec_ok]
      exact product_commute left (.Const q) (.Const qzero) hl hr
        (product_zero_left q qzero left hr hl hqzero (hzero.mp rfl))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind q_one_spec
      intro one hone
      apply WP.spec_bind (StructuralEquality.q_eq_spec q one)
      intro same hsame
      cases same with
      | true =>
        simp only [↓reduceIte, expression_clone_eq, spec_ok]
        exact product_commute left (.Const q) left hl hr
          (product_one_left q left hr hl (by rw [hsame.mp rfl]; exact hone.1))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact product_unchanged left (.Const q) hl hr
  | _ =>
    simp only [productRight, spec_ok]
    exact product_unchanged _ _ hl hr

private def productRightWithOne (left right : Expression) (one : num.Q) : Result Expression := do
  match right with
  | .Const q =>
    let zero ← num.Q.is_zero q
    if zero then
      let qzero ← num.Q.zero
      policy_operator.constant_expression qzero
    else
      let same ← num.Q.Insts.CoreCmpPartialEqQ.eq q one
      if same then amount.ScalarExpr.Insts.CoreCloneClone.clone core.clone.CloneUsize left
      else ok (.Mul left right)
  | _ => ok (.Mul left right)

private theorem product_right_with_one_spec (left right : Expression) (one : num.Q)
    (hl : ScalarExprWF left) (hr : ScalarExprWF right) (hone : absQ one = 1) :
    productRightWithOne left right one ⦃ ProductNormalization left right ⦄ := by
  cases right with
  | Const q =>
    unfold productRightWithOne
    apply WP.spec_bind (q_is_zero_spec q hr)
    intro zero hzero
    cases zero with
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind q_zero_spec
      intro qzero hqzero
      rw [constant_expression_eq, spec_ok]
      exact product_commute left (.Const q) (.Const qzero) hl hr
        (product_zero_left q qzero left hr hl hqzero (hzero.mp rfl))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (StructuralEquality.q_eq_spec q one)
      intro same hsame
      cases same with
      | true =>
        simp only [↓reduceIte, expression_clone_eq, spec_ok]
        exact product_commute left (.Const q) left hl hr
          (product_one_left q left hr hl (by rw [hsame.mp rfl]; exact hone))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact product_unchanged left (.Const q) hl hr
  | _ =>
    simp only [productRightWithOne, spec_ok]
    exact product_unchanged _ _ hl hr

private theorem normalize_product_eq (left right : Expression) :
    policy_normalization.normalize_product left right =
      (match left with
      | .Const q => do
        let zero ← num.Q.is_zero q
        if zero then
          let qzero ← num.Q.zero
          policy_operator.constant_expression qzero
        else
          let one ← num.Q.one
          let same ← num.Q.Insts.CoreCmpPartialEqQ.eq q one
          if same then amount.ScalarExpr.Insts.CoreCloneClone.clone core.clone.CloneUsize right
          else productRightWithOne left right one
      | _ => productRight left right) := by
  cases left <;> cases right <;>
    simp only [policy_normalization.normalize_product, productRight, productRightWithOne,
      expression_clone_eq, ok_bind]

/-- The extracted helper applies only the field identities for literal zero and one.
It preserves every valuation, including inputs without bounds, and never enlarges storage. -/
theorem normalize_product_spec (left right : Expression)
    (hl : ScalarExprWF left) (hr : ScalarExprWF right) :
    policy_normalization.normalize_product left right ⦃ ProductNormalization left right ⦄ := by
  rw [normalize_product_eq]
  cases left with
  | Const q =>
    apply WP.spec_bind (q_is_zero_spec q hl)
    intro zero hzero
    cases zero with
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind q_zero_spec
      intro qzero hqzero
      rw [constant_expression_eq, spec_ok]
      exact product_zero_left q qzero right hl hr hqzero (hzero.mp rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind q_one_spec
      intro one hone
      apply WP.spec_bind (StructuralEquality.q_eq_spec q one)
      intro same hsame
      cases same with
      | true =>
        simp only [↓reduceIte, expression_clone_eq, spec_ok]
        exact product_one_left q right hl hr (by rw [hsame.mp rfl]; exact hone.1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact product_right_with_one_spec (.Const q) right one hl hr hone.1
  | _ => exact product_right_spec _ _ hl hr

/-- Actual branch specialization preserves every valuation in the original proof box;
the returned syntax has no larger source budget. An undecided comparison keeps both arms. -/
theorem specialize_expression_spec (expression : Expression) (bounds : Slice Bound) (B : Nat)
    (hwf : ScalarExprWF expression) (hb : BoundsRepresentation bounds B)
    (hcap : 2 * expressionCost B expression + 10 < Usize.max) :
    policy_normalization.specialize_expression expression bounds ⦃ Specialization expression bounds ⦄ := by
  induction expression with
  | Const q => simp [policy_normalization.specialize_expression, expression_clone_eq, Specialization, hwf]
  | Input coordinate => simp [policy_normalization.specialize_expression, expression_clone_eq, Specialization, hwf]
  | Add a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    rw [policy_normalization.specialize_expression]
    apply WP.spec_bind (iha hwf.1 (by simp only [expressionCost] at hcap; omega))
    intro left hl
    apply WP.spec_bind (ihb hwf.2 (by simp only [expressionCost] at hcap; omega))
    intro right hr
    rw [spec_ok]
    refine ⟨⟨hl.1, hr.1⟩, ?_, ?_⟩
    · intro C
      have hleft := hl.2.1 C
      have hright := hr.2.1 C
      simp only [expressionCost]
      omega
    · intro env henv
      first
      | rw [value_add left right hl.1 hr.1, value_add a b hwf.1 hwf.2]
      | rw [value_least left right hl.1 hr.1, value_least a b hwf.1 hwf.2]
      | rw [value_greatest left right hl.1 hr.1, value_greatest a b hwf.1 hwf.2]
      rw [hl.2.2 env henv, hr.2.2 env henv]
  | Mul a b iha ihb =>
    rw [policy_normalization.specialize_expression]
    apply WP.spec_bind (iha hwf.1 (by simp only [expressionCost] at hcap; omega))
    intro left hl
    apply WP.spec_bind (ihb hwf.2 (by simp only [expressionCost] at hcap; omega))
    intro right hr
    apply spec_mono (normalize_product_spec left right hl.1 hr.1)
    intro output hout
    refine ⟨hout.1, ?_, ?_⟩
    · intro C
      have houtput := hout.2.1 C
      have hleft := hl.2.1 C
      have hright := hr.2.1 C
      simp only [expressionCost] at houtput ⊢
      omega
    · intro env henv
      rw [hout.2.2 env, value_mul left right hl.1 hr.1, value_mul a b hwf.1 hwf.2,
        hl.2.2 env henv, hr.2.2 env henv]
  | Neg a ih =>
    rw [policy_normalization.specialize_expression]
    apply WP.spec_bind (ih hwf (by simp only [expressionCost] at hcap; omega))
    intro output hout
    rw [spec_ok]
    refine ⟨hout.1, ?_, ?_⟩
    · intro C
      have h := hout.2.1 C
      simp only [expressionCost]
      omega
    · intro env henv
      rw [value_neg output hout.1, value_neg a hwf, hout.2.2 env henv]
  | DivOr a b otherwise iha ihb iho =>
    rw [policy_normalization.specialize_expression]
    apply WP.spec_bind (iha hwf.1 (by simp only [expressionCost] at hcap; omega))
    intro left hl
    apply WP.spec_bind (ihb hwf.2.1 (by simp only [expressionCost] at hcap; omega))
    intro right hr
    apply WP.spec_bind (iho hwf.2.2 (by simp only [expressionCost] at hcap; omega))
    intro fallback hf
    rw [spec_ok]
    refine ⟨⟨hl.1, hr.1, hf.1⟩, ?_, ?_⟩
    · intro C
      have hleft := hl.2.1 C
      have hright := hr.2.1 C
      have hfallback := hf.2.1 C
      simp only [expressionCost]
      omega
    · intro env henv
      rw [value_divor left right fallback hl.1 hr.1 hf.1,
        value_divor a b otherwise hwf.1 hwf.2.1 hwf.2.2,
        hl.2.2 env henv, hr.2.2 env henv, hf.2.2 env henv]
  | Round mode quantum a ih =>
    rw [policy_normalization.specialize_expression]
    simp only [posQ_clone_eq, ok_bind]
    apply WP.spec_bind (ih hwf.2 (by simp only [expressionCost] at hcap; omega))
    intro output hout
    rw [spec_ok]
    refine ⟨⟨hwf.1, hout.1⟩, ?_, ?_⟩
    · intro C
      have h := hout.2.1 C
      simp only [expressionCost]
      omega
    · intro env henv
      rw [value_round mode quantum output hwf.1 hout.1,
        value_round mode quantum a hwf.1 hwf.2, hout.2.2 env henv]
  | IfLe a b yes no iha ihb ihy ihn =>
    rw [policy_normalization.specialize_expression]
    have hacap : intervalLimbCap B a < Usize.max := by
      have h := (expression_storage_bound B a).2
      simp only [expressionCost] at hcap
      omega
    have hbcap : intervalLimbCap B b < Usize.max := by
      have h := (expression_storage_bound B b).2
      simp only [expressionCost] at hcap
      omega
    apply WP.spec_bind (expression_interval_storage_spec a bounds B hwf.1 hb hacap)
    intro left hl
    apply WP.spec_bind (expression_interval_storage_spec b bounds B hwf.2.1 hb hbcap)
    intro right hr
    apply WP.spec_bind (compare_enclosures_spec left right (endpointLimbCap B a) (endpointLimbCap B b)
      hl.1 hr.1 (by
        have ha := (expression_storage_bound B a).1
        have hb := (expression_storage_bound B b).1
        simp only [expressionCost] at hcap
        omega))
    intro comparison hc
    cases comparison with
    | None =>
      apply WP.spec_bind (iha hwf.1 (by simp only [expressionCost] at hcap; omega))
      intro va hva
      apply WP.spec_bind (ihb hwf.2.1 (by simp only [expressionCost] at hcap; omega))
      intro vb hvb
      apply WP.spec_bind (ihy hwf.2.2.1 (by simp only [expressionCost] at hcap; omega))
      intro vy hvy
      apply WP.spec_bind (ihn hwf.2.2.2 (by simp only [expressionCost] at hcap; omega))
      intro vn hvn
      rw [spec_ok]
      refine ⟨⟨hva.1, hvb.1, hvy.1, hvn.1⟩, ?_, ?_⟩
      · intro C
        have ha := hva.2.1 C
        have hb := hvb.2.1 C
        have hy := hvy.2.1 C
        have hn := hvn.2.1 C
        simp only [expressionCost]
        omega
      · intro env henv
        rw [value_ifle va vb vy vn hva.1 hvb.1 hvy.1 hvn.1,
          value_ifle a b yes no hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2,
          hva.2.2 env henv, hvb.2.2 env henv, hvy.2.2 env henv, hvn.2.2 env henv]
    | Some selected =>
      cases selected with
      | true =>
        simp only [↓reduceIte]
        refine spec_mono (ihy hwf.2.2.1 (by simp only [expressionCost] at hcap; omega)) ?_
        intro output hout
        refine ⟨hout.1, ?_, ?_⟩
        · intro C
          have h := hout.2.1 C
          simp only [expressionCost]
          omega
        · intro env henv
          have hca : Encloses left (expressionValue a env) := by
            simpa only [expressionValue, dite_eq_left hwf.1] using hl.2 env henv
          have hcb : Encloses right (expressionValue b env) := by
            simpa only [expressionValue, dite_eq_left hwf.2.1] using hr.2 env henv
          have hle : expressionValue a env ≤ expressionValue b env := by
            simpa [Compared] using hc _ _ hca hcb
          rw [value_ifle a b yes no hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2, ite_eq_left hle]
          exact hout.2.2 env henv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spec_mono (ihn hwf.2.2.2 (by simp only [expressionCost] at hcap; omega)) ?_
        intro output hout
        refine ⟨hout.1, ?_, ?_⟩
        · intro C
          have h := hout.2.1 C
          simp only [expressionCost]
          omega
        · intro env henv
          have hca : Encloses left (expressionValue a env) := by
            simpa only [expressionValue, dite_eq_left hwf.1] using hl.2 env henv
          have hcb : Encloses right (expressionValue b env) := by
            simpa only [expressionValue, dite_eq_left hwf.2.1] using hr.2 env henv
          have hnle : ¬expressionValue a env ≤ expressionValue b env := by
            simpa [Compared] using hc _ _ hca hcb
          rw [value_ifle a b yes no hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2, ite_eq_right hnle]
          exact hout.2.2 env henv

theorem coordinate_scan_spec (coordinates : alloc.vec.Vec Std.Usize) (coordinate : Std.Usize)
    (hlen : coordinates.val.length < Usize.max) :
    policy_normalization.add_coordinate_loop coordinates coordinate false 0#usize
      ⦃ _ => True ⦄ := by
  unfold policy_normalization.add_coordinate_loop
  apply loop.spec_decr_nat
    (measure := fun s : Bool × Std.Usize => coordinates.val.length - s.2.val)
    (inv := fun s : Bool × Std.Usize => s.2.val ≤ coordinates.val.length)
  · rintro ⟨found, index⟩ hindex
    dsimp only at *
    unfold policy_normalization.add_coordinate_loop.body
    by_cases hlt : index < alloc.vec.Vec.len coordinates
    · rw [ite_eq_left hlt]
      have hi : index.val < coordinates.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [alloc.vec.Vec.index_slice_index,
        eq_ok_of_spec_eq (alloc.vec.Vec.index_usize_spec coordinates index hi)]
      simp only [ok_bind]
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
      intro next hnext
      have hn : next.val = index.val + 1 := by simpa using hnext
      rw [spec_ok]
      dsimp only
      exact ⟨by omega, by omega⟩
    · simp [hlt]
  · simp

theorem add_coordinate_spec (coordinates : alloc.vec.Vec Std.Usize) (coordinate : Std.Usize)
    (hlen : coordinates.val.length < Usize.max) :
    policy_normalization.add_coordinate coordinates coordinate ⦃ output =>
      output.val.length ≤ coordinates.val.length + 1 ⦄ := by
  unfold policy_normalization.add_coordinate
  apply WP.spec_bind (coordinate_scan_spec coordinates coordinate hlen)
  intro found _
  cases found with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine spec_mono (alloc.vec.Vec.push_spec coordinates coordinate hlen) ?_
    intro output hout
    simp [hout]

private def constantArg : Expression → Option num.Q
  | .Const q => some q
  | _ => none

private theorem collect_mul_eq (a b : Expression) (coordinates : alloc.vec.Vec Std.Usize) :
    policy_normalization.collect_coordinates (.Mul a b) coordinates =
      match constantArg a with
      | some _ => policy_normalization.collect_coordinates b coordinates
      | none => match constantArg b with
        | some _ => policy_normalization.collect_coordinates a coordinates
        | none => ok coordinates := by
  cases a <;> cases b <;> simp only [policy_normalization.collect_coordinates, constantArg]

/-- Coordinate collection is bounded by the original syntax. Its identities are proof
coordinates only; normalization is sound for any list, including an incomplete one. -/
theorem collect_coordinates_spec (expression : Expression) (coordinates : alloc.vec.Vec Std.Usize)
    (B : Nat) (hcap : coordinates.val.length + expressionCost B expression < Usize.max) :
    policy_normalization.collect_coordinates expression coordinates ⦃ output =>
      output.val.length ≤ coordinates.val.length + expressionCost B expression ⦄ := by
  induction expression generalizing coordinates with
  | Const q => simp [policy_normalization.collect_coordinates, expressionCost]
  | Input coordinate =>
    rw [policy_normalization.collect_coordinates]
    refine spec_mono (add_coordinate_spec coordinates coordinate (by simp only [expressionCost] at hcap; omega)) ?_
    intro output hout
    simp only [expressionCost]
    omega
  | Add a b iha ihb =>
    rw [policy_normalization.collect_coordinates]
    apply WP.spec_bind (iha coordinates (by simp only [expressionCost] at hcap; omega))
    intro middle hmiddle
    refine spec_mono (ihb middle (by simp only [expressionCost] at hcap; omega)) ?_
    intro output hout
    simp only [expressionCost]
    omega
  | Neg a ih =>
    rw [policy_normalization.collect_coordinates]
    refine spec_mono (ih coordinates (by simp only [expressionCost] at hcap; omega)) ?_
    intro output hout
    simp only [expressionCost]
    omega
  | Mul a b iha ihb =>
    rw [collect_mul_eq]
    cases hca : constantArg a with
    | some q =>
      refine spec_mono (ihb coordinates (by simp only [expressionCost] at hcap; omega)) ?_
      intro output hout
      simp only [expressionCost]
      omega
    | none =>
      cases hcb : constantArg b with
      | some q =>
        refine spec_mono (iha coordinates (by simp only [expressionCost] at hcap; omega)) ?_
        intro output hout
        simp only [expressionCost]
        omega
      | none => simp
  | _ => simp [policy_normalization.collect_coordinates]

def normalizedCost (cost : Nat) : Nat := 5 * cost ^ 2 + 7 * cost

theorem normalize_expression_spec (expression : Expression) (B C : Nat)
    (hwf : ScalarExprWF expression) (hcost : expressionCost B expression ≤ C)
    (hcap : normalizationStorage C < Usize.max) :
    policy_normalization.normalize_expression expression ⦃ output =>
      Represents output (expressionValue expression) ∧
      expressionCost C output ≤ normalizedCost C ⦄ := by
  have hpositive := cost_positive B expression
  have hform : formLimbCap expression ≤ C := le_trans (form_cost_le B expression) hcost
  have hClen : C < Usize.max := by unfold normalizationStorage at hcap; nlinarith
  have hformcap : 2 * (formLimbCap expression + 1) + 4 < Usize.max := by
    unfold normalizationStorage at hcap
    nlinarith
  have hrcost : remainderCost C expression ≤ 3 * (C + 1) * C := by
    have h := remainder_cost_le C expression
    have hi := change_input_cost B C expression
    nlinarith
  unfold policy_normalization.normalize_expression
  apply WP.spec_bind (collect_coordinates_spec expression (alloc.vec.Vec.new Std.Usize) B
    (by simpa using lt_of_le_of_lt hcost hClen))
  intro coordinates hcoordinates
  have hcoordinates1 : coordinates.val.length ≤ expressionCost B expression := by simpa using hcoordinates
  have hlength : coordinates.val.length ≤ C := le_trans hcoordinates1 hcost
  have hlen : (alloc.vec.Vec.deref coordinates).val.length < Usize.max := by
    simpa [alloc.vec.Vec.deref] using lt_of_le_of_lt hlength hClen
  apply WP.spec_bind (state_form_storage_spec (alloc.vec.Vec.deref coordinates) expression C hwf hlen hformcap)
  rintro form ⟨hformValue, hformCost⟩
  have hf := formRep_mono (alloc.vec.Vec.deref coordinates).val (expressionValue expression)
    (formLimbCap expression) C form hformValue hform
  simp only [Std.lift, ok_bind]
  apply WP.spec_bind (implication_residual_spec (alloc.vec.Vec.deref coordinates) form
    (Std.Array.empty policy_invariant.StateConstraint).to_slice (Std.Array.empty num.Q).to_slice
    C (3 * (C + 1) * C) hf.2.1 (by simp [Std.Array.to_slice, Std.Array.empty])
    (le_trans hformCost hrcost) (by simp [Std.Array.to_slice, Std.Array.empty])
    (by simp [SliceWF, Std.Array.to_slice, Std.Array.empty]) hlen
    (by simp [Std.Array.to_slice, Std.Array.empty]; omega)
    (by simp [Std.Array.to_slice, Std.Array.empty]; unfold normalizationStorage at hcap; nlinarith))
  intro result hresult
  cases result with
  | None =>
    simp only [expression_clone_eq, spec_ok]
    refine ⟨expression_represents expression hwf, ?_⟩
    have hi := change_input_cost B C expression
    unfold normalizedCost
    nlinarith
  | Some output =>
    rw [spec_ok]
    have hrep : Represents output (constraintValue (alloc.vec.Vec.deref coordinates).val form) := by
      simpa [Std.Array.to_slice, Std.Array.empty] using hresult.2.2.2.1
    refine ⟨represents_congr output _ _ hrep (fun env => hf.2.2 env), ?_⟩
    have hc := hresult.2.2.2.2
    simp [residualCost, Std.Array.to_slice, Std.Array.empty, alloc.vec.Vec.deref] at hc
    unfold normalizedCost
    nlinarith

theorem bounds_representation_mono (bounds : Slice Bound) (B C : Nat)
    (hb : BoundsRepresentation bounds B) (hBC : B ≤ C) : BoundsRepresentation bounds C := by
  intro bound hbound
  cases bound with
  | None => trivial
  | Some interval =>
    have h := hb (.Some interval) hbound
    exact ⟨h.lower_wf, h.upper_wf, le_trans h.lower_size hBC, le_trans h.upper_size hBC⟩

theorem normalized_interval_spec (expression : Expression) (bounds : Slice Bound) (B C : Nat)
    (hwf : ScalarExprWF expression) (hb : BoundsRepresentation bounds B)
    (hcost : expressionCost B expression ≤ C) (hBC : B ≤ C)
    (hcap : normalizationStorage C < Usize.max) :
    policy_normalization.normalized_interval expression bounds ⦃ result =>
      ExpressionEnclosure expression hwf bounds (normalizationStorage C) result ⦄ := by
  unfold policy_normalization.normalized_interval
  apply WP.spec_bind (specialize_expression_spec expression bounds B hwf hb (by
    unfold normalizationStorage at hcap
    nlinarith))
  intro specialized hspecialized
  apply WP.spec_bind (normalize_expression_spec specialized B C hspecialized.1
    (le_trans (hspecialized.2.1 B) hcost) hcap)
  rintro normalized ⟨hnormalized, hnormalizedCost⟩
  have hncap : intervalLimbCap C normalized < Usize.max := by
    have hs := (expression_storage_bound C normalized).2
    unfold normalizedCost at hnormalizedCost
    unfold normalizationStorage at hcap
    nlinarith
  refine spec_mono (expression_interval_spec normalized bounds C hnormalized.1
    (bounds_representation_mono bounds B C hb hBC) hncap) ?_
  intro result hresult
  refine ⟨hresult.1.enlarge ?_, ?_⟩
  · have hs := (expression_storage_bound C normalized).2
    unfold normalizedCost at hnormalizedCost
    unfold normalizationStorage
    nlinarith
  · intro env henv
    have hv := hresult.2 env henv
    have heq : (absScalarExpr id normalized hnormalized.1).eval env =
        (absScalarExpr id expression hwf).eval env := by
      rw [hnormalized.2 env, hspecialized.2.2 env henv]
      simp only [expressionValue, dite_eq_left hwf]
    simpa only [heq] using hv

end SemArb.Realization.PolicyNormalization
