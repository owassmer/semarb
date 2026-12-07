import S1.CompositionalFidelity

/-!
# Gap #3A: Uncertain Compilation, Non-Convex Parameter Coupling, and Coherent Credal Choice Theory

This module formalizes the non-collapsing theory of uncertain program compilation,
non-convex credal families, and coherent choice rules replacing `decisive or top` argmax:

1. **Hierarchical Uncertain-Compilation Semantics & Lossless Disagreement Collapse:**
   - `singleProgramCollapseUnsound`: collapsing a multi-program compilation distribution to its
     top-1 mode strictly loses collecting answers and understates outcome-law TV error.
   - `compilationDisagreementTVBound`: exact TV bound between uncertain compilation `(P, x) ↦ eval P x`
     and any reference program `P₀` by the exact probability mass on the disagreement event
     `{(P, x) | eval P x ≠ eval P₀ x}`.
   - `losslessDisagreementCollapse`: whenever every admissible program `P` agrees with `P₀` on every
     admissible world `x` (`Δ(P, P₀) ∩ Γ = ∅`), compilation uncertainty collapses losslessly to `TV = 0`.
   - `sharedProgramCouplingVsResampling`: evaluating two coupled clauses under a shared uncertain
     program `P` vs. independently resampling `P` per clause incurs exact TV error `1 - ∑ π(P)²`,
     and destroys certainty on complementary clauses (`1` vs `1/2`).

2. **Non-Convex Credal Families — Linear Invariance vs. Nonlinear Convexification Distortion:**
   - `convexHullPreservesLinearExtrema`: convexification is lossless for linear expectations.
   - `lawOfTotalVarianceConvexMixture`: exact variance decomposition for convex mixtures showing
     strict variance inflation whenever distinct models disagree in mean.
   - `convexificationBreaksVariance`: explicit 2-point witness where every admissible model has
     variance `0` while their convex mixture has variance `1/4`.
   - `convexificationBreaksIndependence`: explicit 2-model witness where every admissible model
     satisfies exact independence `P(X=1, Y=1) = P(X=1)P(Y=1)`, yet their convex mixture violates
     independence by `1/4`.
   - `convexificationBreaksThresholdQuery`: explicit witness where a nonlinear threshold functional
     is `0` on every admissible model in `Θ = {P₁, P₂}` yet `1` on their midpoint in `conv(Θ)`.

3. **Canonical Hierarchy of Credal Choice Rules (Levi E-Admissibility, Walley Maximality,
   Interval Dominance, and Γ-Maximin):**
   - `choiceRuleInclusionChain`: for every nonempty credal family `Θ`,
     `E-Admissible ⊆ Maximal ⊆ IntervalUndominated`, with nonemptiness on finite nonempty `Θ`, `A`.
   - `gammaMaximinImpliesMaximalFinite` & `gammaMaximinFailsMaximalNonCompact`: on finite nonempty
     `Θ`, `Γ-Maximin ⊆ Maximal`, while on non-compact `Θ = (0, 1)` `Γ-Maximin` can select a
     strictly dominated action.
   - `pairedDominanceStrictlyBeatsIntervalDominance`: explicit witness where `a` strictly beats `b`
     at every `θ ∈ Θ` (unique E-admissible, Maximal, Γ-Maximin), yet overlapping marginal intervals
     `[0.2, 0.9]` vs `[0.1, 0.8]` prevent unpaired Interval Dominance from deciding.
   - `maximalAndGammaMaximinStrictlyWiderThanEAdmissible`: explicit convex witness on `Θ = [0, 1]`
     where a hedge `c` is Maximal and unique Γ-Maximin yet E-inadmissible under every `t ∈ [0, 1]`.
   - `convexificationManufacturesSpuriousEAdmissible`: explicit non-convex witness on `Θ = {0, 1}`
     where `c` is E-inadmissible on `{0, 1}` yet becomes E-admissible on `conv({0, 1}) = [0, 1]`.
   - `galoisNoReversalForChoiceRules` & `gammaMaximinViolatesNoReversal`: E-Admissibility,
     Maximality, and Interval Dominance satisfy Galois monotonicity (`Θ' ⊆ Θ → opt Θ' ⊆ opt Θ`)
     and Theorem 1 No-Reversal on singletons, whereas Γ-Maximin reverses its unique winner under
     compatible refinement `Θ' ⊆ Θ`.
   - `uniquePairedWinnerCollapsesAllRules` & `singleChoiceCollapseIncursStrictRegret`: exact
     decisiveness equivalence and proof that `decisive or top` argmax incurs strictly positive
     regret on some admissible model whenever two distinct strict E-admissible options exist.
-/

namespace S1

/-! ## 1. Hierarchical Uncertain-Compilation Semantics & Lossless Disagreement Collapse -/

section UncertainCompilation

variable {P W O : Type} [Fintype P] [Fintype W] [Fintype O] [DecidableEq O]

/-- World marginal `μ_W(x) = ∑_P πPW(P, x)` of a joint program-world law `πPW : P × W → ℝ`. -/
def worldMarginal (πPW : P × W → ℝ) (x : W) : ℝ :=
  ∑ p : P, πPW (p, x)

/-- Program marginal `π_P(p) = ∑_x πPW(p, x)` of a joint program-world law `πPW : P × W → ℝ`. -/
def progMarginal (πPW : P × W → ℝ) (p : P) : ℝ :=
  ∑ x : W, πPW (p, x)

/-- Exact probability mass of the compilation disagreement event
`{(p, x) | eval p x ≠ eval p₀ x}` under joint law `πPW`. -/
def disagreementMass (πPW : P × W → ℝ) (eval : P → W → O) (p₀ : P) : ℝ :=
  ∑ px : P × W, if eval px.1 px.2 ≠ eval p₀ px.2 then πPW px else 0

/-- **Exact Compilation Disagreement TV Bound:**
The total variation distance between the pushforward answer law under uncertain compilation
`(p, x) ↦ eval p x` and the answer law of a single reference program `p₀` on the same world
marginal `μ_W` is bounded by the exact probability mass of the disagreement event
`{(p, x) | eval p x ≠ eval p₀ x}`. -/
theorem compilationDisagreementTVBound (πPW : P × W → ℝ)
    (hπ_nn : ∀ px, 0 ≤ πPW px)
    (eval : P → W → O) (p₀ : P) :
    tvDist (push (fun px : P × W => eval px.1 px.2) πPW)
           (push (eval p₀) (worldMarginal πPW)) ≤
      disagreementMass πPW eval p₀ := by
  have href_eq : push (eval p₀) (worldMarginal πPW) = push (fun px : P × W => eval p₀ px.2) πPW := by
    funext o
    unfold push worldMarginal
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : eval p₀ x = o
    · simp [h]
    · simp [h]
  rw [href_eq]
  unfold tvDist push disagreementMass
  have hdiff : ∀ o : O,
      |(∑ px : P × W, if eval px.1 px.2 = o then πPW px else 0) -
       (∑ px : P × W, if eval p₀ px.2 = o then πPW px else 0)| ≤
      ∑ px : P × W,
        |(if eval px.1 px.2 = o then πPW px else 0) - (if eval p₀ px.2 = o then πPW px else 0)| := by
    intro o
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun o _ => hdiff o)
  have hswap :
      (∑ o : O, ∑ px : P × W,
        |(if eval px.1 px.2 = o then πPW px else 0) - (if eval p₀ px.2 = o then πPW px else 0)|) =
      ∑ px : P × W, ∑ o : O,
        |(if eval px.1 px.2 = o then πPW px else 0) - (if eval p₀ px.2 = o then πPW px else 0)| :=
    Finset.sum_comm
  have hinner : ∀ px : P × W,
      (∑ o : O,
        |(if eval px.1 px.2 = o then πPW px else 0) - (if eval p₀ px.2 = o then πPW px else 0)|) =
      if eval px.1 px.2 ≠ eval p₀ px.2 then 2 * πPW px else 0 := by
    intro px
    by_cases hEq : eval px.1 px.2 = eval p₀ px.2
    · simp [hEq]
    · simp only [hEq, ne_eq, not_false_eq_true, ↓reduceIte]
      have hterm : ∀ o : O,
          |(if eval px.1 px.2 = o then πPW px else 0) - (if eval p₀ px.2 = o then πPW px else 0)| =
          (if o = eval px.1 px.2 then πPW px else 0) + (if o = eval p₀ px.2 then πPW px else 0) := by
        intro o
        by_cases h1 : eval px.1 px.2 = o <;> by_cases h2 : eval p₀ px.2 = o
        · exact absurd (h1.trans h2.symm) hEq
        · rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2)]
          simp [abs_of_nonneg (hπ_nn px)]
        · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2.symm]
          simp [abs_of_nonneg (hπ_nn px)]
        · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
          simp
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      ring
  have htot :
      (∑ px : P × W, if eval px.1 px.2 ≠ eval p₀ px.2 then 2 * πPW px else 0) =
      2 * ∑ px : P × W, if eval px.1 px.2 ≠ eval p₀ px.2 then πPW px else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro px _
    split_ifs <;> ring
  rw [hswap] at hsum_le
  simp_rw [hinner] at hsum_le
  rw [htot] at hsum_le
  linarith

/-- **Lossless Compilation-Disagreement Collapse (Theorem 3 + Epistemic Exploit):**
Whenever every program-world pair `(p, x)` in the support of `πPW` agrees with the reference
program `p₀` (`πPW(p, x) > 0 → eval p x = eval p₀ x`, i.e., the symbolic disagreement region
`Δ(p, p₀)` is disjoint from the admissible factual record `Γ`), compilation uncertainty
collapses **identically to zero** (`TV = 0` and exact pointwise equality of answer laws)
without resolving which candidate program is true. -/
theorem losslessDisagreementCollapse (πPW : P × W → ℝ)
    (hπ_nn : ∀ px, 0 ≤ πPW px)
    (eval : P → W → O) (p₀ : P)
    (hdisj : ∀ p x, 0 < πPW (p, x) → eval p x = eval p₀ x) :
    tvDist (push (fun px : P × W => eval px.1 px.2) πPW)
           (push (eval p₀) (worldMarginal πPW)) = 0 ∧
    push (fun px : P × W => eval px.1 px.2) πPW = push (eval p₀) (worldMarginal πPW) := by
  have hdm : disagreementMass πPW eval p₀ = 0 := by
    unfold disagreementMass
    apply Finset.sum_eq_zero; intro px _
    split_ifs with hne
    · by_contra hnz
      have hpos : 0 < πPW px := lt_of_le_of_ne (hπ_nn px) (Ne.symm hnz)
      exact hne (hdisj px.1 px.2 hpos)
    · rfl
  have hle := compilationDisagreementTVBound πPW hπ_nn eval p₀
  rw [hdm] at hle
  have hnn : 0 ≤ tvDist (push (fun px : P × W => eval px.1 px.2) πPW)
      (push (eval p₀) (worldMarginal πPW)) := by
    unfold tvDist
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have htv0 : tvDist (push (fun px : P × W => eval px.1 px.2) πPW)
      (push (eval p₀) (worldMarginal πPW)) = 0 := le_antisymm hle hnn
  refine ⟨htv0, ?_⟩
  funext o
  have hsum0 : (∑ o' : O, |push (fun px : P × W => eval px.1 px.2) πPW o' -
      push (eval p₀) (worldMarginal πPW) o'|) = 0 := by
    unfold tvDist at htv0; linarith
  have ho0 := Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (fun o' _ => abs_nonneg _) |>.mp hsum0 o (Finset.mem_univ o)
  exact sub_eq_zero.mp (abs_eq_zero.mp ho0)

/-- **Single-Program Mode Collapse Violates Galois Soundness & Understates Error:**
Even when candidate program `false` has 90% compilation probability (`9/10 > 1/2`), collapsing
uncertain compilation `{false, true}` to its mode `false` strictly omits an admissible collecting
answer (`true ∉ {false}`) and incurs exact TV error `1/10` matching the disagreement mass. -/
theorem singleProgramCollapseUnsound :
    let eval : Bool → Unit → Bool := fun p _ => p
    let πPW : Bool × Unit → ℝ := fun (p, _) => if p = false then 9 / 10 else 1 / 10
    (Set.range (eval false) ⊂ Set.range (fun px : Bool × Unit => eval px.1 px.2)) ∧
    tvDist (push (fun px : Bool × Unit => eval px.1 px.2) πPW)
           (push (eval false) (worldMarginal πPW)) = 1 / 10 ∧
    disagreementMass πPW eval false = 1 / 10 := by
  intro eval πPW
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro y ⟨u, rfl⟩; exact ⟨(false, u), rfl⟩
    · intro hsub
      have hmem : true ∈ Set.range (eval false) := hsub ⟨(true, ()), rfl⟩
      rcases hmem with ⟨u, hu⟩
      exact Bool.noConfusion hu
  · unfold tvDist push worldMarginal
    simp [eval, πPW, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [abs_of_nonneg]
  · unfold disagreementMass
    simp [eval, πPW, Fintype.sum_prod_type, Fintype.sum_bool]

/-- **Shared-Program Coupling vs. Per-Clause Resampling (Uncertain Compilation Identity):**
Evaluating two complementary clauses `q₁(p) = p` and `q₂(p) = !p` under one shared uncertain
compiled program `p ~ π` keeps `q₁ ≠ q₂` with probability `1`, whereas independently resampling
`p` per clause puts probability `1/2` on contradictory pairs `(T, T)` and `(F, F)` (at `π = 1/2`),
with exact TV discrepancy `1 - ∑ π(p)² = 1/2`. -/
theorem sharedProgramCouplingVsResampling :
    let π : Bool → ℝ := fun _ => 1 / 2
    let sharedJoint : Bool × Bool → ℝ := fun (a, b) =>
      if b = !a then π a else 0
    let resampledJoint : Bool × Bool → ℝ := fun (a, b) =>
      π a * π (!b)
    (∑ ab : Bool × Bool, if ab.1 ≠ ab.2 then sharedJoint ab else 0) = 1 ∧
    (∑ ab : Bool × Bool, if ab.1 ≠ ab.2 then resampledJoint ab else 0) = 1 / 2 ∧
    tvDist sharedJoint resampledJoint = 1 / 2 := by
  intro π sharedJoint resampledJoint
  refine ⟨?_, ?_, ?_⟩
  · simp [sharedJoint, π, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  · simp [resampledJoint, π, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  · unfold tvDist
    simp [sharedJoint, resampledJoint, π, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [abs_of_nonneg]

end UncertainCompilation

/-! ## 2. Non-Convex Credal Families: Linear Invariance vs. Nonlinear Convexification Distortion -/

section NonConvexCredal

variable {I W : Type} [Fintype I] [Fintype W]

/-- Expected value `E_P[f] = ∑_w P(w) * f(w)`. -/
def linExp (P : W → ℝ) (f : W → ℝ) : ℝ :=
  ∑ w : W, P w * f w

/-- Variance `Var_P(f) = ∑_w P(w) * (f(w) - E_P[f])²`. -/
def distVar (P : W → ℝ) (f : W → ℝ) : ℝ :=
  ∑ w : W, P w * (f w - linExp P f) ^ 2

/-- Convex mixture distribution `P̄(w) = ∑_i α_i P_i(w)`. -/
def mixDist (α : I → ℝ) (P : I → W → ℝ) (w : W) : ℝ :=
  ∑ i : I, α i * P i w

/-- **Krein–Milman Linear Invariance of Convexification:**
For any linear expectation `linExp`, every convex mixture `mixDist α P` stays strictly within
the extrema `[lo, hi]` of the generating family `{P_i}` — convexifying a non-convex credal
family does NOT widen or alter linear expectations. -/
theorem convexHullPreservesLinearExtrema (α : I → ℝ) (P : I → W → ℝ) (f : W → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (lo hi : ℝ) (hbounds : ∀ i, lo ≤ linExp (P i) f ∧ linExp (P i) f ≤ hi) :
    lo ≤ linExp (mixDist α P) f ∧ linExp (mixDist α P) f ≤ hi := by
  have hlin : linExp (mixDist α P) f = ∑ i, α i * linExp (P i) f := by
    unfold linExp mixDist
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _; ring
  rw [hlin]
  constructor
  · calc lo = ∑ i, α i * lo := by rw [← Finset.sum_mul, hα_sum, one_mul]
      _ ≤ ∑ i, α i * linExp (P i) f :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbounds i).1 (hα_nn i)
  · calc ∑ i, α i * linExp (P i) f ≤ ∑ i, α i * hi :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbounds i).2 (hα_nn i)
      _ = hi := by rw [← Finset.sum_mul, hα_sum, one_mul]

/-- **Exact Law of Total Variance for Convex Mixtures:**
`Var_{∑ α_i P_i}(f) = ∑ α_i Var_{P_i}(f) + ∑ α_i (E_{P_i}[f] - E_{P̄}[f])²`.
In particular, variance is strictly concave in `P`, so convexification strictly inflates
variance whenever positive-weight components disagree in mean. -/
theorem lawOfTotalVarianceConvexMixture (α : I → ℝ) (P : I → W → ℝ) (f : W → ℝ)
    (hP_sum : ∀ i, ∑ w, P i w = 1) :
    distVar (mixDist α P) f =
      (∑ i, α i * distVar (P i) f) +
      ∑ i, α i * (linExp (P i) f - linExp (mixDist α P) f) ^ 2 := by
  let μ := linExp (mixDist α P) f
  have hswap : distVar (mixDist α P) f = ∑ i, α i * ∑ w, P i w * (f w - μ) ^ 2 := by
    change ∑ w, (∑ i, α i * P i w) * (f w - μ) ^ 2 = _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    ring
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hpyth : (∑ w, P i w * (f w - μ) ^ 2) =
      distVar (P i) f + (linExp (P i) f - μ) ^ 2 := by
    let μi := linExp (P i) f
    have hpt : ∀ w, P i w * (f w - μ) ^ 2 =
        P i w * (f w - μi) ^ 2 +
        2 * (μi - μ) * (P i w * f w - P i w * μi) +
        P i w * (μi - μ) ^ 2 := fun w => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
             ← Finset.sum_mul, hP_sum i, one_mul]
    change distVar (P i) f + 2 * (μi - μ) * (μi - μi) + (μi - μ) ^ 2 =
      distVar (P i) f + (μi - μ) ^ 2
    ring
  rw [hpyth, mul_add]

/-- **Premature Convexification Strictly Distorts Variance:**
Both admissible models `P₁ = δ_false` and `P₂ = δ_true` have zero variance (`Var = 0`),
yet their convex midpoint `P̄ = (1/2)P₁ + (1/2)P₂` has strictly positive variance `1/4`. -/
theorem convexificationBreaksVariance :
    let P₁ : Bool → ℝ := fun b => if b = false then 1 else 0
    let P₂ : Bool → ℝ := fun b => if b = true then 1 else 0
    let P : Bool → Bool → ℝ := fun i => if i = false then P₁ else P₂
    let α : Bool → ℝ := fun _ => 1 / 2
    let f : Bool → ℝ := fun b => if b then 1 else 0
    distVar P₁ f = 0 ∧ distVar P₂ f = 0 ∧ distVar (mixDist α P) f = 1 / 4 := by
  intro P₁ P₂ P α f
  refine ⟨?_, ?_, ?_⟩
  · unfold distVar linExp; simp [P₁, f, Fintype.sum_bool]
  · unfold distVar linExp; simp [P₂, f, Fintype.sum_bool]
  · unfold distVar linExp mixDist
    simp [P, P₁, P₂, α, f, Fintype.sum_bool]
    norm_num

/-- **Premature Convexification Destroys Structural Independence:**
Both admissible models `P₁ = δ_{(F,F)}` and `P₂ = δ_{(T,T)}` satisfy exact independence
`P(X=T, Y=T) = P(X=T) * P(Y=T)`, yet their convex midpoint `P̄ = (1/2)P₁ + (1/2)P₂` has
`P̄(T, T) = 1/2 ≠ 1/4 = P̄_X(T) * P̄_Y(T)`. -/
theorem convexificationBreaksIndependence :
    let P₁ : Bool × Bool → ℝ := fun ab => if ab = (false, false) then 1 else 0
    let P₂ : Bool × Bool → ℝ := fun ab => if ab = (true, true) then 1 else 0
    let P : Bool → Bool × Bool → ℝ := fun i => if i = false then P₁ else P₂
    let α : Bool → ℝ := fun _ => 1 / 2
    let indepResidual : (Bool × Bool → ℝ) → ℝ := fun Q =>
      Q (true, true) - (∑ y : Bool, Q (true, y)) * (∑ x : Bool, Q (x, true))
    indepResidual P₁ = 0 ∧ indepResidual P₂ = 0 ∧
    indepResidual (mixDist α P) = 1 / 4 := by
  intro P₁ P₂ P α indepResidual
  refine ⟨?_, ?_, ?_⟩
  · simp [indepResidual, P₁, Fintype.sum_bool]
  · simp [indepResidual, P₂, Fintype.sum_bool]
  · unfold mixDist
    simp [indepResidual, P, P₁, P₂, α, Fintype.sum_bool]
    norm_num

/-- **Premature Convexification Flips Nonlinear Threshold Predicates:**
The threshold predicate `Q(P) := 1/4 < E_P[f] ∧ E_P[f] < 3/4` is `False` on EVERY admissible
model in `{P₁, P₂}`, yet becomes `True` on their convex mixture `P̄ = (1/2)P₁ + (1/2)P₂`. -/
theorem convexificationBreaksThresholdQuery :
    let P₁ : Bool → ℝ := fun b => if b = false then 1 else 0
    let P₂ : Bool → ℝ := fun b => if b = true then 1 else 0
    let P : Bool → Bool → ℝ := fun i => if i = false then P₁ else P₂
    let α : Bool → ℝ := fun _ => 1 / 2
    let f : Bool → ℝ := fun b => if b then 1 else 0
    let Q : (Bool → ℝ) → Prop := fun R => (1 / 4 : ℝ) < linExp R f ∧ linExp R f < (3 / 4 : ℝ)
    ¬ Q P₁ ∧ ¬ Q P₂ ∧ Q (mixDist α P) := by
  intro P₁ P₂ P α f Q
  have h1 : linExp P₁ f = 0 := by unfold linExp; simp [P₁, f, Fintype.sum_bool]
  have h2 : linExp P₂ f = 1 := by unfold linExp; simp [P₂, f, Fintype.sum_bool]
  have hm : linExp (mixDist α P) f = 1 / 2 := by
    unfold linExp mixDist; simp [P, P₁, P₂, α, f, Fintype.sum_bool]
  refine ⟨?_, ?_, ?_⟩
  · intro h; dsimp only [Q] at h; linarith [h.1]
  · intro h; dsimp only [Q] at h; linarith [h.2]
  · dsimp only [Q]; constructor <;> linarith

end NonConvexCredal

/-! ## 3. Canonical Hierarchy of Credal Choice Rules (Replacing `decisive or top`) -/

section CredalChoiceRules

variable {Ω A : Type}

/-- **Levi E-Admissibility (1974):** action `a` maximizes payoff under at least one admissible
model `θ ∈ Θ`. -/
def isEAdmissible (Θ : Set Ω) (payoff : Ω → A → ℝ) (a : A) : Prop :=
  ∃ θ ∈ Θ, ∀ b : A, payoff θ b ≤ payoff θ a

/-- **Walley / Sen Maximality (1991):** no rival `b` strictly beats `a` at every admissible
model `θ ∈ Θ` (shared-parameter paired comparison). -/
def isMaximal (Θ : Set Ω) (payoff : Ω → A → ℝ) (a : A) : Prop :=
  ∀ b : A, ¬ (∀ θ ∈ Θ, payoff θ a < payoff θ b)

/-- **Interval Dominance (Unpaired Marginal Comparison):** no rival `b` has every admissible
payoff strictly above every admissible payoff of `a` (decoupled `θ₁, θ₂ ∈ Θ`). -/
def isIntervalUndominated (Θ : Set Ω) (payoff : Ω → A → ℝ) (a : A) : Prop :=
  ∀ b : A, ¬ (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, payoff θ₁ a < payoff θ₂ b)

/-- **Γ-Maximin (Wald / Gilboa–Schmeidler):** action `a` achieves the highest worst-case
(infimum) payoff across `Θ`. -/
def isGammaMaximin (Θ : Set Ω) (payoff : Ω → A → ℝ) (a : A) : Prop :=
  ∃ m : ℝ, IsGLB ((fun θ => payoff θ a) '' Θ) m ∧
    ∀ b : A, ∀ mb : ℝ, IsGLB ((fun θ => payoff θ b) '' Θ) mb → mb ≤ m

/-- **Troffaes (2007) Canonical Choice-Rule Inclusion Chain:**
For every credal family `Θ` (finite or infinite, convex or non-convex):
`E-Admissible ⊆ Maximal ⊆ IntervalUndominated`, and on finite nonempty `A`, every nonempty `Θ`
admits at least one E-admissible (hence Maximal and IntervalUndominated) option. -/
theorem choiceRuleInclusionChain (Θ : Set Ω) (payoff : Ω → A → ℝ) :
    (∀ a, isEAdmissible Θ payoff a → isMaximal Θ payoff a) ∧
    (∀ a, isMaximal Θ payoff a → isIntervalUndominated Θ payoff a) := by
  constructor
  · intro a ⟨θ, hθ, hopt⟩ b hdom
    have hlt := hdom θ hθ
    have hle := hopt b
    linarith
  · intro a hmax b hdom
    exact hmax b (fun θ hθ => hdom θ hθ θ hθ)

/-- Nonemptiness of E-Admissibility (hence Maximality and Interval Dominance) on any finite
nonempty action set `A` and any nonempty credal family `Θ`. -/
theorem eAdmissibleNonempty [Fintype A] [Nonempty A] (Θ : Set Ω) (hΘ : Θ.Nonempty)
    (payoff : Ω → A → ℝ) :
    ∃ a : A, isEAdmissible Θ payoff a := by
  obtain ⟨θ, hθ⟩ := hΘ
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun b : A => payoff θ b)
    Finset.univ_nonempty
  exact ⟨a, θ, hθ, fun b => ha b (Finset.mem_univ b)⟩

/-- **Finite Γ-Maximin Lies Inside Maximality:**
Whenever `Θ` is a finite nonempty set (so every infimum is attained on `Θ`), every Γ-Maximin
action is Maximal. -/
theorem gammaMaximinImpliesMaximalFinite (S : Finset Ω) (hS : S.Nonempty)
    (payoff : Ω → A → ℝ) (a : A)
    (hgm : isGammaMaximin (S : Set Ω) payoff a) :
    isMaximal (S : Set Ω) payoff a := by
  obtain ⟨ma, hma, hge⟩ := hgm
  intro b hdom
  obtain ⟨θb, hθbS, hθbMin⟩ := Finset.exists_min_image S (fun θ => payoff θ b) hS
  have hmb : IsGLB ((fun θ => payoff θ b) '' (S : Set Ω)) (payoff θb b) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩; exact hθbMin θ hθ
    · intro c hc; exact hc ⟨θb, hθbS, rfl⟩
  have hle_ma : ma ≤ payoff θb a := hma.1 ⟨θb, hθbS, rfl⟩
  have hle_mb : payoff θb b ≤ ma := hge b (payoff θb b) hmb
  have hlt : payoff θb a < payoff θb b := hdom θb hθbS
  linarith

/-- **Non-Compact Pathology of Γ-Maximin:**
On the non-compact credal family `Θ = (0, 1)`, action `false` (`payoff t false = t`) is strictly
dominated by `true` (`payoff t true = 2t`) at EVERY `t ∈ (0, 1)` (hence NOT Maximal), yet
`false` is still Γ-Maximin because both infima equal `0`. -/
theorem gammaMaximinFailsMaximalNonCompact :
    let Θ : Set ℝ := Set.Ioo 0 1
    let payoff : ℝ → Bool → ℝ := fun t b => if b then 2 * t else t
    isGammaMaximin Θ payoff false ∧ ¬ isMaximal Θ payoff false := by
  intro Θ payoff
  have hglbF : IsGLB ((fun t => payoff t false) '' Θ) 0 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩; exact le_of_lt ht.1
    · intro c hc
      by_contra hlt
      push_neg at hlt
      let t := min (c / 2) (1 / 2)
      have ht : t ∈ Θ := ⟨lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      have hct : c ≤ t := hc ⟨t, ht, rfl⟩
      have ht_le : t ≤ c / 2 := min_le_left _ _
      linarith
  have hglbT : IsGLB ((fun t => payoff t true) '' Θ) 0 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩; dsimp only [payoff]; simp; linarith [ht.1]
    · intro c hc
      by_contra hlt
      push_neg at hlt
      let t := min (c / 4) (1 / 2)
      have ht : t ∈ Θ := ⟨lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      have hct : c ≤ 2 * t := hc ⟨t, ht, rfl⟩
      have ht_le : t ≤ c / 4 := min_le_left _ _
      linarith
  constructor
  · refine ⟨0, hglbF, ?_⟩
    intro b mb hmb
    cases b
    · exact le_of_eq (hmb.unique hglbF)
    · exact le_of_eq (hmb.unique hglbT)
  · intro hmax
    apply hmax true
    intro t ht
    dsimp only [payoff]
    simp; linarith [ht.1]

/-- **Paired Maximality Strictly Beats Unpaired Interval Dominance:**
At `θ = false`, `(a, b) = (0.2, 0.1)`; at `θ = true`, `(a, b) = (0.9, 0.8)`.
1. Action `true` (`a`) strictly beats `false` (`b`) at EVERY `θ ∈ Θ` by `0.1`, so `true` is the
   UNIQUE E-admissible and UNIQUE Maximal answer.
2. Yet the marginal intervals `[0.2, 0.9]` and `[0.1, 0.8]` overlap (`0.2 < 0.8`), so unpaired
   Interval Dominance (`hi(other) < lo(winner)`) fails to eliminate `false`. -/
theorem pairedDominanceStrictlyBeatsIntervalDominance :
    let Θ : Set Bool := Set.univ
    let payoff : Bool → Bool → ℝ := fun θ a =>
      if θ then (if a then 9 / 10 else 8 / 10) else (if a then 2 / 10 else 1 / 10)
    isEAdmissible Θ payoff true ∧
    ¬ isMaximal Θ payoff false ∧
    isIntervalUndominated Θ payoff false := by
  intro Θ payoff
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨true, Set.mem_univ _, fun b => ?_⟩
    cases b <;> dsimp only [payoff] <;> norm_num
  · intro hmax
    apply hmax true
    intro θ _
    cases θ <;> dsimp only [payoff] <;> norm_num
  · intro b hdom
    cases b
    · have h := hdom false (Set.mem_univ _) false (Set.mem_univ _)
      dsimp only [payoff] at h; norm_num at h
    · have h := hdom true (Set.mem_univ _) false (Set.mem_univ _)
      dsimp only [payoff] at h; norm_num at h

/-- **Maximality & Γ-Maximin Strictly Wider Than E-Admissibility (Even on Convex `Θ = [0, 1]`):**
With three actions `Fin 3` (`0 ↦ t`, `1 ↦ 1 - t`, `2 ↦ 2/5`) on the convex credal set `[0, 1]`:
action `2` (the hedge) is Maximal AND the unique Γ-Maximin action (`2/5 > 0`), yet action `2` is
NOT E-admissible because `max(t, 1 - t) ≥ 1/2 > 2/5` at every single `t ∈ [0, 1]`. -/
theorem maximalAndGammaMaximinStrictlyWiderThanEAdmissible :
    let Θ : Set ℝ := Set.Icc 0 1
    let payoff : ℝ → Fin 3 → ℝ := fun t a =>
      match a with
      | ⟨0, _⟩ => t
      | ⟨1, _⟩ => 1 - t
      | ⟨2, _⟩ => 2 / 5
    isMaximal Θ payoff ⟨2, by omega⟩ ∧
    isGammaMaximin Θ payoff ⟨2, by omega⟩ ∧
    ¬ isEAdmissible Θ payoff ⟨2, by omega⟩ := by
  intro Θ payoff
  refine ⟨?_, ?_, ?_⟩
  · intro b hdom
    fin_cases b
    · have h := hdom 0 ⟨le_rfl, by norm_num⟩; dsimp only [payoff] at h; norm_num at h
    · have h := hdom 1 ⟨by norm_num, le_rfl⟩; dsimp only [payoff] at h; norm_num at h
    · have h := hdom 0 ⟨le_rfl, by norm_num⟩; dsimp only [payoff] at h; norm_num at h
  · refine ⟨2 / 5, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨t, _, rfl⟩; exact le_rfl
      · intro c hc; exact hc ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    · intro b mb hmb
      fin_cases b
      · have hle : mb ≤ 0 := hmb.1 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩; linarith
      · have hle : mb ≤ 0 := hmb.1 ⟨1, ⟨by norm_num, le_rfl⟩, by dsimp only [payoff]; norm_num⟩; linarith
      · have hle : mb ≤ 2 / 5 := hmb.1 ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩; linarith
  · rintro ⟨t, ht, hopt⟩
    have h0 := hopt ⟨0, by omega⟩
    have h1 := hopt ⟨1, by omega⟩
    dsimp only [payoff] at h0 h1
    linarith

/-- **Non-Convexity vs. E-Admissibility (Convexification Manufactures a Spurious Bayes Action):**
On the non-convex two-program set `Θ = {0, 1}`, action `2` (constant payoff `3/5`) is strictly
beaten by `0` at `t = 1` (`1 > 3/5`) and by `1` at `t = 0` (`1 > 3/5`), so `2` is NOT
E-admissible on `{0, 1}`. Yet on `conv({0, 1}) = [0, 1]`, at `t = 1/2` action `2` strictly beats
both `0` and `1` (`3/5 > 1/2`), so convexification manufactures a spurious E-admissible hedge. -/
theorem convexificationManufacturesSpuriousEAdmissible :
    let Θ_nonconv : Set ℝ := {0, 1}
    let Θ_conv : Set ℝ := Set.Icc 0 1
    let payoff : ℝ → Fin 3 → ℝ := fun t a =>
      match a with
      | ⟨0, _⟩ => t
      | ⟨1, _⟩ => 1 - t
      | ⟨2, _⟩ => 3 / 5
    ¬ isEAdmissible Θ_nonconv payoff ⟨2, by omega⟩ ∧
    isEAdmissible Θ_conv payoff ⟨2, by omega⟩ := by
  intro Θ_nonconv Θ_conv payoff
  constructor
  · rintro ⟨t, ht, hopt⟩
    rcases ht with rfl | rfl
    · have h1 := hopt ⟨1, by omega⟩; dsimp only [payoff] at h1; norm_num at h1
    · have h0 := hopt ⟨0, by omega⟩; dsimp only [payoff] at h0; norm_num at h0
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun b => ?_⟩
    fin_cases b <;> dsimp only [payoff] <;> norm_num

/-- **Galois Monotonicity & Theorem 1 No-Reversal for Choice Rules:**
Under compatible refinement `Θ' ⊆ Θ`:
1. E-Admissibility, Maximality, and Interval Dominance all shrink monotonically (`opt Θ' ⊆ opt Θ`).
2. Consequently, whenever `a*` is the unique E-admissible (or Maximal) answer on `Θ` and `Θ' ⊆ Θ`
   is nonempty on finite `A`, `a*` remains the unique answer on `Θ'` — it can NEVER reverse. -/
theorem galoisNoReversalForChoiceRules (Θ Θ' : Set Ω) (hsub : Θ' ⊆ Θ) (payoff : Ω → A → ℝ) :
    (∀ a, isEAdmissible Θ' payoff a → isEAdmissible Θ payoff a) ∧
    (∀ a, isMaximal Θ' payoff a → isMaximal Θ payoff a) ∧
    (∀ a, isIntervalUndominated Θ' payoff a → isIntervalUndominated Θ payoff a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨θ, hθ, hopt⟩; exact ⟨θ, hsub hθ, hopt⟩
  · intro a hmax b hdom; exact hmax b (fun θ hθ => hdom θ (hsub hθ))
  · intro a hind b hdom; exact hind b (fun θ₁ h1 θ₂ h2 => hdom θ₁ (hsub h1) θ₂ (hsub h2))

/-- Singleton preservation corollary of Galois monotonicity for E-Admissibility and Maximality. -/
theorem singletonNoReversal [Fintype A] [Nonempty A] (Θ Θ' : Set Ω)
    (hsub : Θ' ⊆ Θ) (hΘ' : Θ'.Nonempty) (payoff : Ω → A → ℝ) (aStar : A)
    (huniq : ∀ a, isMaximal Θ payoff a → a = aStar) :
    (∀ a, isMaximal Θ' payoff a ↔ a = aStar) ∧
    (∀ a, isEAdmissible Θ' payoff a ↔ a = aStar) := by
  obtain ⟨a₀, ha₀⟩ := eAdmissibleNonempty Θ' hΘ' payoff
  have hmax₀ : isMaximal Θ' payoff a₀ := (choiceRuleInclusionChain Θ' payoff).1 a₀ ha₀
  have heq₀ : a₀ = aStar := huniq a₀ ((galoisNoReversalForChoiceRules Θ Θ' hsub payoff).2.1 a₀ hmax₀)
  subst heq₀
  constructor
  · intro a
    exact ⟨fun hm => huniq a ((galoisNoReversalForChoiceRules Θ Θ' hsub payoff).2.1 a hm),
           fun h => h ▸ hmax₀⟩
  · intro a
    exact ⟨fun he => huniq a ((galoisNoReversalForChoiceRules Θ Θ' hsub payoff).2.1 a
             ((choiceRuleInclusionChain Θ' payoff).1 a he)),
           fun h => h ▸ ha₀⟩

/-- **Γ-Maximin Violates Theorem 1 No-Reversal Under Compatible Evidence:**
On `Θ = {0, 1}`, hedge action `2` (`2/5` constant) is the UNIQUE Γ-Maximin winner (`2/5 > 0`).
After compatible evidence refines `Θ` to `Θ' = {1} ⊆ Θ`, action `0` (`payoff = 1`) becomes the
UNIQUE Γ-Maximin winner (`1 > 2/5`), reversing the settled single-action output. -/
theorem gammaMaximinViolatesNoReversal :
    let Θ : Set ℝ := {0, 1}
    let Θ' : Set ℝ := {1}
    let payoff : ℝ → Fin 3 → ℝ := fun t a =>
      match a with
      | ⟨0, _⟩ => t
      | ⟨1, _⟩ => 1 - t
      | ⟨2, _⟩ => 2 / 5
    Θ' ⊆ Θ ∧
    (∀ a, isGammaMaximin Θ payoff a ↔ a = ⟨2, by omega⟩) ∧
    (∀ a, isGammaMaximin Θ' payoff a ↔ a = ⟨0, by omega⟩) := by
  intro Θ Θ' payoff
  have hsub : Θ' ⊆ Θ := fun t ht => Or.inr (Set.mem_singleton_iff.mp ht)
  have hglb_Θ0 : IsGLB ((fun t => payoff t ⟨0, by omega⟩) '' Θ) 0 := by
    refine ⟨?_, fun c hc => hc ⟨0, Or.inl rfl, rfl⟩⟩
    rintro _ ⟨t, rfl | rfl, rfl⟩ <;> dsimp only [payoff] <;> norm_num
  have hglb_Θ1 : IsGLB ((fun t => payoff t ⟨1, by omega⟩) '' Θ) 0 := by
    refine ⟨?_, fun c hc => hc ⟨1, Or.inr rfl, by dsimp only [payoff]; norm_num⟩⟩
    rintro _ ⟨t, rfl | rfl, rfl⟩ <;> dsimp only [payoff] <;> norm_num
  have hglb_Θ2 : IsGLB ((fun t => payoff t ⟨2, by omega⟩) '' Θ) (2 / 5) := by
    refine ⟨?_, fun c hc => hc ⟨0, Or.inl rfl, rfl⟩⟩
    rintro _ ⟨t, rfl | rfl, rfl⟩ <;> dsimp only [payoff] <;> norm_num
  have hglb_Θ' : ∀ a : Fin 3, IsGLB ((fun t => payoff t a) '' Θ') (payoff 1 a) := by
    intro a; refine ⟨?_, fun c hc => hc ⟨1, rfl, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩; rw [Set.mem_singleton_iff.mp ht]
  refine ⟨hsub, ?_, ?_⟩
  · intro a; constructor
    · rintro ⟨m, hm, hge⟩
      fin_cases a
      · have h1 := hm.unique hglb_Θ0
        have h2 := hge ⟨2, by omega⟩ (2 / 5) hglb_Θ2
        linarith
      · have h1 := hm.unique hglb_Θ1
        have h2 := hge ⟨2, by omega⟩ (2 / 5) hglb_Θ2
        linarith
      · rfl
    · rintro rfl
      refine ⟨2 / 5, hglb_Θ2, fun b mb hmb => ?_⟩
      fin_cases b
      · linarith [hmb.unique hglb_Θ0]
      · linarith [hmb.unique hglb_Θ1]
      · linarith [hmb.unique hglb_Θ2]
  · intro a; constructor
    · rintro ⟨m, hm, hge⟩
      have h1 := hm.unique (hglb_Θ' a)
      have h2 := hge ⟨0, by omega⟩ (payoff 1 ⟨0, by omega⟩) (hglb_Θ' ⟨0, by omega⟩)
      fin_cases a
      · rfl
      · dsimp only [payoff] at h1 h2; linarith
      · dsimp only [payoff] at h1 h2; linarith
    · rintro rfl
      refine ⟨payoff 1 ⟨0, by omega⟩, hglb_Θ' ⟨0, by omega⟩, fun b mb hmb => ?_⟩
      have h1 := hmb.unique (hglb_Θ' b)
      fin_cases b <;> dsimp only [payoff] at h1 ⊢ <;> linarith

/-- **Exact Collapse Under a Unique Strict Paired Winner:**
When action `a*` strictly beats every rival `b ≠ a*` at every `θ ∈ Θ` (shared-parameter paired
dominance), both E-Admissibility and Maximality collapse identically to `{a*}`. -/
theorem uniquePairedWinnerCollapsesAllRules (Θ : Set Ω) (hΘ : Θ.Nonempty)
    (payoff : Ω → A → ℝ) (aStar : A)
    (hstrict : ∀ b : A, b ≠ aStar → ∀ θ ∈ Θ, payoff θ b < payoff θ aStar) :
    (∀ a, isEAdmissible Θ payoff a ↔ a = aStar) ∧
    (∀ a, isMaximal Θ payoff a ↔ a = aStar) := by
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  have hE : isEAdmissible Θ payoff aStar := by
    refine ⟨θ₀, hθ₀, fun b => ?_⟩
    by_cases h : b = aStar
    · subst h; exact le_rfl
    · exact le_of_lt (hstrict b h θ₀ hθ₀)
  have hM : isMaximal Θ payoff aStar := (choiceRuleInclusionChain Θ payoff).1 aStar hE
  constructor
  · intro a; constructor
    · intro ha
      by_contra hne
      exact (choiceRuleInclusionChain Θ payoff).1 a ha aStar (hstrict a hne)
    · rintro rfl; exact hE
  · intro a; constructor
    · intro ha
      by_contra hne
      exact ha aStar (hstrict a hne)
    · rintro rfl; exact hM

/-- **Impossibility of `decisive or top` Argmax (Active Inquiry Forcing Theorem):**
Whenever two distinct actions `a₁ ≠ a₂` are each strictly optimal at some admissible models
`θ₁, θ₂ ∈ Θ`, EVERY deterministic single-action selector `d : A` (including `decisive or top`
argmax) incurs strictly positive regret against at least one admissible model `θ ∈ Θ` —
mathematically forcing either set-valued output or active disambiguation. -/
theorem singleChoiceCollapseIncursStrictRegret (Θ : Set Ω) (payoff : Ω → A → ℝ)
    (a₁ a₂ : A) (hne : a₁ ≠ a₂)
    (θ₁ θ₂ : Ω) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hopt₁ : ∀ b : A, b ≠ a₁ → payoff θ₁ b < payoff θ₁ a₁)
    (hopt₂ : ∀ b : A, b ≠ a₂ → payoff θ₂ b < payoff θ₂ a₂) :
    ∀ d : A, ∃ θ ∈ Θ, ∃ b : A, 0 < payoff θ b - payoff θ d := by
  intro d
  by_cases h1 : d = a₁
  · rw [h1]
    exact ⟨θ₂, hθ₂, a₂, sub_pos.mpr (hopt₂ a₁ hne)⟩
  · exact ⟨θ₁, hθ₁, a₁, sub_pos.mpr (hopt₁ d h1)⟩

end CredalChoiceRules

end S1
