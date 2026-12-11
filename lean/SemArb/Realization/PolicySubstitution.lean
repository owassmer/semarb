import SemArb.Realization.PolicyInvariantBase

/-! Substitution preserves one joint source environment. Its storage bound follows the
original expression grammar and replacement expressions; no bound on a financial state or
assumption about the computed output is needed. -/

set_option autoImplicit false

namespace SemArb.Realization.PolicySubstitution

open Aeneas Aeneas.Std Aeneas.Std.WP Result exact
open SemArb.Realization.Numbers SemArb.Realization.PolicyOperator
open SemArb.Realization.PolicyInvariant

theorem expressionCost_mono (expression : Expression) (B C : Nat) (h : B ≤ C) :
    expressionCost B expression ≤ expressionCost C expression := by
  induction expression <;> simp only [expressionCost] at * <;> omega

/-- Each occurrence of an input is charged for the actual replacement expression. Shared
world coordinates remain shared values even though the executable syntax clones their AST. -/
theorem substitute_cost (expression : Expression) (inputs : List Expression)
    (output : Expression) (B C : Nat)
    (hinputs : ∀ input ∈ inputs, expressionCost B input ≤ C + 1)
    (hsub : substitute expression inputs = some output) :
    expressionCost B output ≤ expressionCost C expression := by
  induction expression generalizing output with
  | Const q =>
    simp only [substitute, Option.some.injEq] at hsub
    subst output
    exact le_rfl
  | Input index =>
    by_cases hi : index.val < inputs.length
    · simp only [substitute, List.getElem?_eq_getElem hi, Option.some.injEq] at hsub
      subst output
      exact hinputs _ (List.getElem_mem hi)
    · simp [substitute, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hsub
  | Add a b iha ihb | Mul a b iha ihb | Least a b iha ihb | Greatest a b iha ihb =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, rfl⟩
    have ha := iha va hva
    have hb := ihb vb hvb
    simp only [expressionCost] at *
    omega
  | Neg a ih =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, rfl⟩
    have ha := ih va hva
    simp only [expressionCost] at *
    omega
  | DivOr a b o iha ihb iho =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, vo, hvo, rfl⟩
    have ha := iha va hva
    have hb := ihb vb hvb
    have ho := iho vo hvo
    simp only [expressionCost] at *
    omega
  | IfLe a b yes no iha ihb ihyes ihno =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, vb, hvb, vy, hvy, vn, hvn, rfl⟩
    have ha := iha va hva
    have hb := ihb vb hvb
    have hy := ihyes vy hvy
    have hn := ihno vn hvn
    simp only [expressionCost] at *
    omega
  | Round mode quantum a ih =>
    simp only [substitute, Option.bind_eq_some_iff, Option.some.injEq] at hsub
    rcases hsub with ⟨va, hva, rfl⟩
    have ha := ih va hva
    simp only [expressionCost] at *
    omega

def SubstitutionResult (expression : Expression) (inputs : List Expression)
    (hin : InputsWF inputs) (B C : Nat) : opt.Opt Expression → Prop
  | .None => True
  | .Some output =>
      Represents output (fun env => expressionValue expression (inputEnv inputs hin env)) ∧
      expressionCost B output ≤ expressionCost C expression

/-- Actual extracted substitution, including rejection, with a grammar-derived output
bound and a single simultaneous environment for every source occurrence. -/
theorem substitute_expression_spec (expression : Expression) (inputs : Slice Expression)
    (he : ScalarExprWF expression) (hin : InputsWF inputs.val) (B C : Nat)
    (hinputs : ∀ input ∈ inputs.val, expressionCost B input ≤ C + 1) :
    policy_operator.substitute_expression expression inputs ⦃ result =>
      SubstitutionResult expression inputs.val hin B C result ⦄ := by
  rw [substitute_expression_eq, spec_ok]
  cases hsub : substitute expression inputs.val with
  | none => trivial
  | some output =>
    obtain ⟨hout, hvalue⟩ := substitute_semantics expression inputs.val he hin output hsub
    refine ⟨⟨hout, ?_⟩, substitute_cost expression inputs.val output B C hinputs hsub⟩
    intro env
    simpa only [expressionValue, dite_eq_left he] using hvalue env

end SemArb.Realization.PolicySubstitution
