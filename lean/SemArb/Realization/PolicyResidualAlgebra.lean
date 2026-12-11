import SemArb.Realization.PolicyResidual

/-! Grouping equal log arguments preserves the complete linear expansion. This is an
algebraic identity for arbitrary argument values, not an independence assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SemArb.Realization.PolicyResidual

open Aeneas Aeneas.Std exact
open SemArb.Realization.Numbers
open scoped BigOperators

attribute [local instance] Classical.propDecidable

def FirstKey {α : Type*} (key : Nat → α) (index : Nat) : Prop :=
  ¬∃ j, j < index ∧ key j = key index

theorem first_key_representative {α : Type*} (key : Nat → α) (n j : Nat) (hj : j < n) :
    ∃ i, i < n ∧ key i = key j ∧ FirstKey key i ∧
      ∀ k, k < n → key k = key j → FirstKey key k → k = i := by
  classical
  let existsKey : ∃ i, i < n ∧ key i = key j := ⟨j, hj, rfl⟩
  let i := Nat.find existsKey
  have hi : i < n ∧ key i = key j := Nat.find_spec existsKey
  have hfirst : FirstKey key i := by
    rintro ⟨k, hk, heq⟩
    have hmin : i ≤ k := Nat.find_min' existsKey ⟨by omega, heq.trans hi.2⟩
    omega
  refine ⟨i, hi.1, hi.2, hfirst, ?_⟩
  intro k hk hkey hkfirst
  have hmin : i ≤ k := Nat.find_min' existsKey ⟨hk, hkey⟩
  by_contra hne
  have hlt : i < k := by omega
  exact hkfirst ⟨i, hlt, hi.2.trans hkey.symm⟩

noncomputable def classContribution {α : Type*} (key : Nat → α) (weight value : Nat → ℝ)
    (n i : Nat) : ℝ := by
  classical
  exact if FirstKey key i then
    (∑ j ∈ Finset.range n, if key j = key i then weight j else 0) * value i
  else 0

theorem sum_first_classes {α : Type*} (key : Nat → α) (weight value : Nat → ℝ) (n : Nat)
    (hvalue : ∀ i, i < n → ∀ j, j < n → key i = key j → value i = value j) :
    ∑ i ∈ Finset.range n, classContribution key weight value n i =
      ∑ j ∈ Finset.range n, weight j * value j := by
  classical
  have hdistribute : ∀ i, classContribution key weight value n i =
      ∑ j ∈ Finset.range n,
        if FirstKey key i ∧ key j = key i then weight j * value i else 0 := by
    intro i
    by_cases hfirst : FirstKey key i
    · simp only [classContribution, hfirst, ↓reduceIte, true_and, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hkey : key j = key i <;> simp [hkey]
    · simp [classContribution, hfirst]
  simp_rw [hdistribute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  obtain ⟨first, hfn, hfj, hfirst, hunique⟩ := first_key_representative key n j hjn
  rw [Finset.sum_eq_single first]
  · simp [hfirst, hfj.symm, hvalue first hfn j hjn hfj]
  · intro i hi hne
    have hin : i < n := Finset.mem_range.mp hi
    have hnot : ¬ (FirstKey key i ∧ key j = key i) := by
      rintro ⟨hfirsti, hkeyi⟩
      exact hne (hunique i hin hkeyi.symm hfirsti)
    simp [hnot]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hfn))

def rawCoefficient (terms : List policy_residual.LogTerm) (index : Nat) : ℚ :=
  match terms[index]? with
  | none => 0
  | some term => absQ term.coefficient

noncomputable def rawLogValue (terms : List policy_residual.LogTerm) (hwf : LogArgumentsWF terms)
    (env : Std.Usize → ℚ) (index : Nat) : ℝ :=
  if hi : index < terms.length then
    Real.log (((absScalarExpr id (terms[index]'hi).argument
      (hwf _ (List.getElem_mem hi))).eval env : ℚ) : ℝ)
  else 0

theorem rawLogValue_same (terms : List policy_residual.LogTerm) (hwf : LogArgumentsWF terms)
    (env : Std.Usize → ℚ) (i j : Nat) (hi : i < terms.length) (hj : j < terms.length)
    (hkey : argumentAt terms i = argumentAt terms j) :
    rawLogValue terms hwf env i = rawLogValue terms hwf env j := by
  have harg : (terms[i]'hi).argument = (terms[j]'hj).argument := by
    simpa [argumentAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hkey
  simp only [rawLogValue, dite_eq_left hi, dite_eq_left hj]
  have hsub : (⟨(terms[i]'hi).argument, hwf _ (List.getElem_mem hi)⟩ :
      { expression : amount.ScalarExpr Std.Usize // ScalarExprWF expression }) =
      ⟨(terms[j]'hj).argument, hwf _ (List.getElem_mem hj)⟩ := Subtype.ext harg
  exact congrArg (fun expression : { e : amount.ScalarExpr Std.Usize // ScalarExprWF e } =>
    Real.log (((absScalarExpr id expression.val expression.property).eval env : ℚ) : ℝ)) hsub

theorem coefficientSum_by_key (terms : List policy_residual.LogTerm) (i : Nat)
    (hi : i < terms.length) :
    (coefficientSum terms (terms[i]'hi).argument terms.length : ℝ) =
      ∑ j ∈ Finset.range terms.length,
        if argumentAt terms j = argumentAt terms i then (rawCoefficient terms j : ℝ) else 0 := by
  classical
  unfold coefficientSum
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < terms.length := Finset.mem_range.mp hj
  simp only [coefficientAt, rawCoefficient, List.getElem?_eq_getElem hjn]
  simp only [argumentAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hjn,
    Option.map_some, Option.some.injEq, coefficientValue]
  split_ifs <;> simp

theorem groupedTerm_class (terms : List policy_residual.LogTerm) (hwf : LogArgumentsWF terms)
    (env : Std.Usize → ℚ) (i : Nat) (hi : i < terms.length) :
    groupedTerm terms hwf env i =
      classContribution (argumentAt terms) (fun j => (rawCoefficient terms j : ℝ))
        (rawLogValue terms hwf env) terms.length i := by
  classical
  simp only [groupedTerm, dite_eq_left hi, classContribution, FirstKey]
  split_ifs
  · rfl
  · rw [coefficientSum_by_key terms i hi]
    simp [rawLogValue, hi]

/-- The actual checker's grouping is exactly the original sum of all weighted logarithms,
including duplicate and negative coefficients. No term is discarded by the normalization. -/
theorem groupedPrefix_eq_expansion (terms : List policy_residual.LogTerm)
    (hwf : LogArgumentsWF terms) (env : Std.Usize → ℚ) :
    groupedPrefix terms hwf env terms.length =
      ∑ j ∈ Finset.range terms.length, (rawCoefficient terms j : ℝ) * rawLogValue terms hwf env j := by
  unfold groupedPrefix
  calc
    _ = ∑ i ∈ Finset.range terms.length,
        classContribution (argumentAt terms) (fun j => (rawCoefficient terms j : ℝ))
          (rawLogValue terms hwf env) terms.length i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact groupedTerm_class terms hwf env i (Finset.mem_range.mp hi)
    _ = _ := sum_first_classes (argumentAt terms) (fun j => (rawCoefficient terms j : ℝ))
      (rawLogValue terms hwf env) terms.length
      (fun i hi j hj => rawLogValue_same terms hwf env i j hi hj)

theorem residualValue_eq_expansion (residual : policy_residual.PolicyResidual)
    (hs : ScalarExprWF residual.scalar) (ha : LogArgumentsWF residual.logarithms.val)
    (env : Std.Usize → ℚ) :
    residualValue residual hs ha env =
      (((absScalarExpr id residual.scalar hs).eval env : ℚ) : ℝ) +
        ∑ j ∈ Finset.range residual.logarithms.val.length,
          (rawCoefficient residual.logarithms.val j : ℝ) * rawLogValue residual.logarithms.val ha env j := by
  exact congrArg (fun x : ℝ => (((absScalarExpr id residual.scalar hs).eval env : ℚ) : ℝ) + x)
    (groupedPrefix_eq_expansion residual.logarithms.val ha env)

end SemArb.Realization.PolicyResidual
