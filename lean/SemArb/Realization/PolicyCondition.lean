import SemArb.Realization.PolicyInvariantBase
import SemArb.Realization.PolicyStateCost
import SemArb.Realization.StructuralEquality

/-! Conditional implication certificates preserve the original unbounded state.
Each child rewrites one exact source comparison and proves its own halfspace. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace SemArb.Realization.PolicyCondition

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant SemArb.Realization.PolicyState
open SemArb.Realization.PolicyStateCost

noncomputable section
local instance : DecidableEq Expression := Classical.decEq _

def conditionExpression (left right : Expression) (whenLe : Bool) : Expression → Expression
  | .Const q => .Const q
  | .Input coordinate => .Input coordinate
  | .Add a b => .Add (conditionExpression left right whenLe a) (conditionExpression left right whenLe b)
  | .Mul a b => .Mul (conditionExpression left right whenLe a) (conditionExpression left right whenLe b)
  | .Neg a => .Neg (conditionExpression left right whenLe a)
  | .DivOr a b fallback => .DivOr (conditionExpression left right whenLe a)
      (conditionExpression left right whenLe b) (conditionExpression left right whenLe fallback)
  | .Least a b => .Least (conditionExpression left right whenLe a) (conditionExpression left right whenLe b)
  | .Greatest a b => .Greatest (conditionExpression left right whenLe a) (conditionExpression left right whenLe b)
  | .IfLe a b yes no =>
      if a = left ∧ b = right then
        if whenLe then conditionExpression left right whenLe yes else conditionExpression left right whenLe no
      else .IfLe (conditionExpression left right whenLe a) (conditionExpression left right whenLe b)
        (conditionExpression left right whenLe yes) (conditionExpression left right whenLe no)
  | .Round mode quantum a => .Round mode quantum (conditionExpression left right whenLe a)

theorem condition_expression_wf (left right : Expression) (whenLe : Bool) (expression : Expression)
    (original : ScalarExprWF expression) : ScalarExprWF (conditionExpression left right whenLe expression) := by
  induction expression with
  | Const q => exact original
  | Input coordinate => trivial
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    exact ⟨iha original.1, ihb original.2⟩
  | Neg a ih => exact ih original
  | DivOr a b fallback iha ihb ihfallback =>
    exact ⟨iha original.1, ihb original.2.1, ihfallback original.2.2⟩
  | IfLe a b yes no iha ihb ihyes ihno =>
    simp only [conditionExpression]
    split
    · cases whenLe <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ihno original.2.2.2
      · exact ihyes original.2.2.1
    · exact ⟨iha original.1, ihb original.2.1, ihyes original.2.2.1, ihno original.2.2.2⟩
  | Round mode quantum a ih => exact ⟨original.1, ih original.2⟩

theorem condition_expression_cost (left right : Expression) (whenLe : Bool) (expression : Expression)
    (B : Nat) : expressionCost B (conditionExpression left right whenLe expression) ≤ expressionCost B expression := by
  induction expression with
  | Const q => exact Nat.le_refl _
  | Input coordinate => exact Nat.le_refl _
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [conditionExpression, expressionCost]
    omega
  | Neg a ih =>
    simp only [conditionExpression, expressionCost]
    omega
  | DivOr a b fallback iha ihb ihfallback =>
    simp only [conditionExpression, expressionCost]
    omega
  | IfLe a b yes no iha ihb ihyes ihno =>
    simp only [conditionExpression]
    split
    · cases whenLe <;> simp only [Bool.false_eq_true, ↓reduceIte, expressionCost] <;> omega
    · simp only [expressionCost]
      omega
  | Round mode quantum a ih =>
    simp only [conditionExpression, expressionCost]
    omega

def BranchHolds (left right : Expression) (whenLe : Bool) (env : Std.Usize → ℚ) : Prop :=
  if whenLe then expressionValue left env ≤ expressionValue right env
  else ¬expressionValue left env ≤ expressionValue right env

theorem condition_expression_eval (left right : Expression) (whenLe : Bool)
    (expression : Expression) (original : ScalarExprWF expression) (env : Std.Usize → ℚ)
    (branch : BranchHolds left right whenLe env) :
    (absScalarExpr id (conditionExpression left right whenLe expression)
      (condition_expression_wf left right whenLe expression original)).eval env =
      (absScalarExpr id expression original).eval env := by
  induction expression with
  | Const q => rfl
  | Input coordinate => rfl
  | Add a b iha ihb =>
    simp only [conditionExpression, absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha original.1, ihb original.2]
  | Mul a b iha ihb =>
    simp only [conditionExpression, absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha original.1, ihb original.2]
  | Neg a ih =>
    simp only [conditionExpression, absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [ih original]
  | DivOr a b fallback iha ihb ihfallback =>
    simp only [conditionExpression, absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha original.1, ihb original.2.1, ihfallback original.2.2]
  | Least a b iha ihb =>
    simp only [conditionExpression, absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha original.1, ihb original.2]
  | Greatest a b iha ihb =>
    simp only [conditionExpression, absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [iha original.1, ihb original.2]
  | IfLe a b yes no iha ihb ihyes ihno =>
    by_cases selected : a = left ∧ b = right
    · rcases selected with ⟨ha, hb⟩
      subst a
      subst b
      cases whenLe with
      | false =>
        have outside : ¬(absScalarExpr id left original.1).eval env ≤
            (absScalarExpr id right original.2.1).eval env := by
          simpa only [BranchHolds, Bool.false_eq_true, ↓reduceIte, expressionValue,
            dif_pos original.1, dif_pos original.2.1] using branch
        simpa only [conditionExpression, and_self, ↓reduceIte, Bool.false_eq_true,
          absScalarExpr, SemArb.World.ScalarExpr.eval, if_neg outside] using ihno original.2.2.2
      | true =>
        have inside : (absScalarExpr id left original.1).eval env ≤
            (absScalarExpr id right original.2.1).eval env := by
          simpa only [BranchHolds, ↓reduceIte, expressionValue,
            dif_pos original.1, dif_pos original.2.1] using branch
        simpa only [conditionExpression, and_self, ↓reduceIte,
          absScalarExpr, SemArb.World.ScalarExpr.eval, if_pos inside] using ihyes original.2.2.1
    · simp only [conditionExpression, if_neg selected, absScalarExpr, SemArb.World.ScalarExpr.eval]
      rw [iha original.1, ihb original.2.1, ihyes original.2.2.1, ihno original.2.2.2]
  | Round mode quantum a ih =>
    simp only [conditionExpression, absScalarExpr, SemArb.World.ScalarExpr.eval]
    rw [ih original.2]

theorem condition_expression_value (left right : Expression) (whenLe : Bool)
    (expression : Expression) (original : ScalarExprWF expression) (env : Std.Usize → ℚ)
    (branch : BranchHolds left right whenLe env) :
    expressionValue (conditionExpression left right whenLe expression) env = expressionValue expression env := by
  simpa only [expressionValue, dif_pos original,
    dif_pos (condition_expression_wf left right whenLe expression original)] using
      condition_expression_eval left right whenLe expression original env branch

private theorem comparison_result (a b : Expression) :
    amount.ScalarExpr.Insts.CoreCmpPartialEqScalarExpr.eq core.cmp.PartialEqUsize a b = ok (decide (a = b)) := by
  apply eq_ok_of_spec_eq
  apply spec_mono (StructuralEquality.scalar_expr_eq_spec a b)
  intro result established
  by_cases equal : a = b <;> cases result <;> simp_all

/-- Refinement of the extracted Rust recursion, including its exact structural
comparison and the original rounding quantum. -/
theorem condition_expression_eq (expression left right : Expression) (whenLe : Bool) :
    policy_invariant.condition_expression expression left right whenLe =
      ok (conditionExpression left right whenLe expression) := by
  induction expression with
  | Const q | Input coordinate =>
    simp only [policy_invariant.condition_expression, expression_clone_eq, conditionExpression]
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [policy_invariant.condition_expression, iha, ihb, ok_bind, conditionExpression]
  | Neg a ih =>
    simp only [policy_invariant.condition_expression, ih, ok_bind, conditionExpression]
  | DivOr a b fallback iha ihb ihfallback =>
    simp only [policy_invariant.condition_expression, iha, ihb, ihfallback, ok_bind, conditionExpression]
  | IfLe a b yes no iha ihb ihyes ihno =>
    rw [policy_invariant.condition_expression]
    by_cases ha : a = left <;> by_cases hb : b = right <;> cases whenLe <;>
      simp_all [comparison_result, conditionExpression]
  | Round mode quantum a ih =>
    simp only [policy_invariant.condition_expression, posQ_clone_eq, ih, ok_bind, conditionExpression]

end
end SemArb.Realization.PolicyCondition
