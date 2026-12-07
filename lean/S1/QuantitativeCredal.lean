import S1.CredalComposition

/-!
# Gap #3B: Random Sets, Probability Boxes, Sharp Makarov & Multi-Marginal Arithmetic, Graded Predicates, and Unified Gaps 1–3 End-to-End Bound

This module formalizes non-collapsing quantitative and graded semantics under uncertain
observations and unknown dependence:

1. **Random Sets (Dempster–Shafer Belief Structures) & Exact Selector-Credal Equivalence:**
   - `belPlDualityAndOrder`: exact `Bel(A) + Pl(Aᶜ) = 1` and `Bel(A) ≤ Pl(A)` on nonempty focal sets.
   - `randomSetSelectorBoundsAndAttainment`: every selector distribution `P ∈ M(rs)` lies in
     `[Bel(A), Pl(A)]` and `[∑ m_i lo_i, ∑ m_i hi_i]`, with exact attainment by concrete selectors.
   - `randomSetFocalRefinementMonotone`: tightening focal sets `F'_i ⊆ F_i` shrinks `[Bel, Pl]`
     monotonically (Galois monotonicity for random sets).
   - `randomSetPushforwardExact`: pushing focal sets forward through `g` preserves `Bel` and `Pl`
     exactly on preimages, eliminating dependency inflation.
   - `midpointCollapseViolatesSoundness` & `sharedVariableDependencyInflation`: exact proofs that
     midpoint collapse violates soundness on thresholds and convex maps, while naive independent
     interval subtraction inflates `X - X` from width `0` to `2(b - a)`.

2. **Probability Boxes (P-Boxes), Fréchet–Hoeffding Bounds, Sharp `d=2` Makarov–Williamson–Downs
   Arithmetic, Multi-Marginal Kantorovich Duality, and the `d=3` Complete-Mixability Gap:**
   - `frechetHoeffdingEventBounds`: exact copula/event bounds `max(P(A)+P(B)-1, 0) ≤ J(A∧B) ≤ min(P(A), P(B))`
     and union duals `max(P(A), P(B)) ≤ J(A∨B) ≤ min(P(A)+P(B), 1)`.
   - `pboxMaxMinBounds`: exact p-box propagation for `max(X, Y)` and `min(X, Y)`.
   - `makarovWilliamsonDownsSumBounds`: exact Makarov (1981) / Williamson–Downs (1990) p-box
     convolution bounds for `X + Y ≤ z` under arbitrary unknown dependence.
   - `makarovComparisonBounds`: exact p-box bounds for stochastic comparison `P(X ≤ Y)`.
   - `makarovSharpAndFalseIndependenceFails`: sharp attainment of `[1/2, 1]` on `X, Y ~ Unif{0,1}`
     for `X + Y ≤ 1`, showing false independence (`3/4`) violates both endpoints by `1/4`.
   - `multiMarginalKantorovichDual`: general `d`-marginal Kantorovich upper & lower dual bounds.
   - `threeVariableMakarovChainingStrictlyLoose`: on `X₁, X₂, X₃ ~ Unif{0, 1, 2}` for `X₁+X₂+X₃ ≤ 2`:
     * Exact 3-way Kantorovich dual proves `P ≤ 3/4`,
     * Explicit coupling sharply attains `3/4`,
     * Cyclic 3-complete-mixability coupling (Wang–Wang 2011) sharply attains `0`,
     * Naive pairwise Makarov chaining `(X₁ + X₂) + X₃` yields `1` (strictly loose by `1/4`),
     * False-independence proxy yields `10/27`.

3. **Intrinsically Graded Semantic Predicates — Discrete Layer-Cake Identity, FOSD, SOSD,
   and Mean-Collapse Impossibility:**
   - `discreteLayerCakeIdentity`: exact Abel summation `E_p[φ(v)] = φ(v₀) + ∑ (φ(v_{k+1}) - φ(v_k))(1 - F(k))`.
   - `fosdMonotoneFunctionalDominance`: exact First-Order Stochastic Dominance (`F₁ ≤ F₂ → E₂[φ] ≤ E₁[φ]`
     for every monotone `φ`), proving p-boxes are exact and sufficient for all monotone graded queries.
   - `doubleLayerCakeIdentity` & `sosdConvexFunctionalDominance`: double Abel summation proving
     Second-Order Stochastic Dominance / convex-order monotonicity for every discrete-convex `φ`.
   - `gradedPredicateMeanCollapseSeparates`: `δ_{1/2}` and `(1/2)δ₀ + (1/2)δ₁` share mean `1/2`
     yet diverge on threshold `G ≥ 3/4` (`0` vs `1/2`), `G²` (`1/4` vs `1/2`), and Gödel conjunction
     `min(G, 1/2)` (`1/2` vs `1/4`).

4. **Unified End-to-End Bound Across Gaps #1 + #2 + #3:**
   - `unifiedGap123EndToEndBound`: additive triangle inequality combining Gap #2 omitted-passage
     mass `ε_omit`, Gap #3 compilation disagreement mass `ε_comp`, and Gap #1 dependent-chain
     Brier proportionality bound.
   - `unifiedPairedDecisivenessCertificate`: paired gap `> 2 * ε_total` certifies strict optimality
     on the true full uncompiled corpus.
-/

namespace S1

/-! ## 1. Random Sets (Dempster–Shafer Belief Structures) & Selector-Credal Equivalence -/

section RandomSets

variable {I X Y : Type} [Fintype I]

/-- Dempster–Shafer Belief of event `A`: sum of focal masses whose focal set is contained in `A`. -/
noncomputable def rsBel (m : I → ℝ) (F : I → Set X) (A : Set X) : ℝ :=
  by classical exact ∑ i : I, if F i ⊆ A then m i else 0

/-- Dempster–Shafer Plausibility of event `A`: sum of focal masses intersecting `A`. -/
noncomputable def rsPl (m : I → ℝ) (F : I → Set X) (A : Set X) : ℝ :=
  by classical exact ∑ i : I, if (F i ∩ A).Nonempty then m i else 0

/-- **Exact Belief–Plausibility Duality and Ordering:**
1. `Bel(A) + Pl(Aᶜ) = 1`,
2. `Bel(A) ≤ Pl(A)` whenever every focal set `F i` is nonempty and masses are nonnegative. -/
theorem belPlDualityAndOrder (m : I → ℝ) (F : I → Set X) (A : Set X)
    (hm_nn : ∀ i, 0 ≤ m i) (hm_sum : ∑ i, m i = 1)
    (hF_ne : ∀ i, (F i).Nonempty) :
    rsBel m F A + rsPl m F Aᶜ = 1 ∧ rsBel m F A ≤ rsPl m F A := by
  classical
  constructor
  · unfold rsBel rsPl
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : I,
        (if F i ⊆ A then m i else 0) + (if (F i ∩ Aᶜ).Nonempty then m i else 0) = m i := by
      intro i
      by_cases hsub : F i ⊆ A
      · have hnot : ¬ (F i ∩ Aᶜ).Nonempty := by
          rintro ⟨x, hxF, hxAc⟩; exact hxAc (hsub hxF)
        simp [hsub, hnot]
      · have hne : (F i ∩ Aᶜ).Nonempty := by
          rw [Set.not_subset] at hsub
          obtain ⟨x, hxF, hxnotA⟩ := hsub
          exact ⟨x, hxF, hxnotA⟩
        simp [hsub, hne]
    simp_rw [hpt]
    exact hm_sum
  · unfold rsBel rsPl
    apply Finset.sum_le_sum; intro i _
    by_cases hsub : F i ⊆ A
    · obtain ⟨x, hx⟩ := hF_ne i
      have hne : (F i ∩ A).Nonempty := ⟨x, hx, hsub hx⟩
      simp [hsub, hne, hF_ne i]
    · by_cases hne : (F i ∩ A).Nonempty
      · simp [hsub, hne, hm_nn i]
      · simp [hsub, hne]

/-- **Galois Monotonicity Under Focal-Set Refinement:**
Shrinking every focal set `F' i ⊆ F i` monotonically raises `Bel` and lowers `Pl`,
tightening the credal probability interval `[Bel'(A), Pl'(A)] ⊆ [Bel(A), Pl(A)]`. -/
theorem randomSetFocalRefinementMonotone (m : I → ℝ) (F F' : I → Set X) (A : Set X)
    (hm_nn : ∀ i, 0 ≤ m i) (href : ∀ i, F' i ⊆ F i) :
    rsBel m F A ≤ rsBel m F' A ∧ rsPl m F' A ≤ rsPl m F A := by
  classical
  constructor
  · unfold rsBel
    apply Finset.sum_le_sum; intro i _
    by_cases h : F i ⊆ A
    · have h' : F' i ⊆ A := (href i).trans h
      simp [h, h']
    · by_cases h' : F' i ⊆ A
      · simp [h, h', hm_nn i]
      · simp [h, h']
  · unfold rsPl
    apply Finset.sum_le_sum; intro i _
    by_cases h' : (F' i ∩ A).Nonempty
    · have ⟨x, hxF', hxA⟩ := h'
      have h : (F i ∩ A).Nonempty := ⟨x, href i hxF', hxA⟩
      simp [h, h']
    · by_cases h : (F i ∩ A).Nonempty
      · simp [h, h', hm_nn i]
      · simp [h, h']

/-- **Exact Pushforward of Random Sets (Zero Dependency Inflation):**
Pushing a random set `(m, F)` through any map `g : X → Y` via image focal sets `g '' F i`
commutes identically with `Bel` and `Pl` on preimages `g ⁻¹' B`. -/
theorem randomSetPushforwardExact (m : I → ℝ) (F : I → Set X) (g : X → Y) (B : Set Y) :
    rsBel m (fun i => g '' F i) B = rsBel m F (g ⁻¹' B) ∧
    rsPl m (fun i => g '' F i) B = rsPl m F (g ⁻¹' B) := by
  classical
  constructor
  · unfold rsBel
    apply Finset.sum_congr rfl; intro i _
    have hiff : g '' F i ⊆ B ↔ F i ⊆ g ⁻¹' B := Set.image_subset_iff
    simp [hiff]
  · unfold rsPl
    apply Finset.sum_congr rfl; intro i _
    have hiff : (g '' F i ∩ B).Nonempty ↔ (F i ∩ g ⁻¹' B).Nonempty := by
      constructor
      · rintro ⟨_, ⟨x, hxF, rfl⟩, hxB⟩; exact ⟨x, hxF, hxB⟩
      · rintro ⟨x, hxF, hxB⟩; exact ⟨g x, ⟨x, hxF, rfl⟩, hxB⟩
    simp [hiff]

/-- Selector probability law generated by allocating each focal mass `m i` via `q i` on `F i`. -/
def selectorLaw [Fintype X] (m : I → ℝ) (q : I → X → ℝ) (x : X) : ℝ :=
  ∑ i : I, m i * q i x

/-- **Exact Selector-Credal Equivalence & Choquet Attainment:**
For any finite state space `X`, random set `(m, F)`, bounded function `f : X → ℝ` with focal
extrema `lo i ≤ f x ≤ hi i` on `F i`:
1. Every selector law `P = selectorLaw m q` supported inside `F` satisfies
   `Bel(A) ≤ P(A) ≤ Pl(A)` for every event `A` and `∑ m_i lo_i ≤ E_P[f] ≤ ∑ m_i hi_i`.
2. Whenever `xLo i, xHi i ∈ F i` attain `lo i` and `hi i`, concrete Dirac selectors inside
   `M(rs)` attain BOTH endpoints `∑ m_i lo_i` and `∑ m_i hi_i` identically. -/
theorem randomSetSelectorBoundsAndAttainment [Fintype X] [DecidableEq X]
    (m : I → ℝ) (F : I → Set X) (hm_nn : ∀ i, 0 ≤ m i)
    (f : X → ℝ) (lo hi : I → ℝ)
    (hbounds : ∀ i, ∀ x ∈ F i, lo i ≤ f x ∧ f x ≤ hi i) :
    (∀ (q : I → X → ℝ),
      (∀ i x, 0 ≤ q i x) → (∀ i, ∑ x, q i x = 1) → (∀ i x, 0 < q i x → x ∈ F i) →
      (∀ A : Set X,
        letI := Classical.decPred (· ∈ A)
        rsBel m F A ≤ (∑ x : X, if x ∈ A then selectorLaw m q x else 0) ∧
        (∑ x : X, if x ∈ A then selectorLaw m q x else 0) ≤ rsPl m F A) ∧
      (∑ i, m i * lo i ≤ ∑ x, selectorLaw m q x * f x ∧
       ∑ x, selectorLaw m q x * f x ≤ ∑ i, m i * hi i)) ∧
    (∀ (xLo xHi : I → X),
      (∀ i, xLo i ∈ F i ∧ f (xLo i) = lo i) →
      (∀ i, xHi i ∈ F i ∧ f (xHi i) = hi i) →
      let qLo : I → X → ℝ := fun i x => if x = xLo i then 1 else 0
      let qHi : I → X → ℝ := fun i x => if x = xHi i then 1 else 0
      (∑ x, selectorLaw m qLo x * f x = ∑ i, m i * lo i) ∧
      (∑ x, selectorLaw m qHi x * f x = ∑ i, m i * hi i)) := by
  classical
  constructor
  · intro q hq_nn hq_sum hq_supp
    have hq_zero_out : ∀ i x, x ∉ F i → q i x = 0 := by
      intro i x hnot
      by_contra hnz
      exact hnot (hq_supp i x (lt_of_le_of_ne (hq_nn i x) (Ne.symm hnz)))
    constructor
    · intro A
      letI := Classical.decPred (· ∈ A)
      have hrewrite :
          (∑ x : X, if x ∈ A then selectorLaw m q x else 0) =
          ∑ i : I, m i * ∑ x : X, if x ∈ A then q i x else 0 := by
        unfold selectorLaw
        have hpt : ∀ x : X,
            (if x ∈ A then ∑ i : I, m i * q i x else 0) =
            ∑ i : I, if x ∈ A then m i * q i x else 0 := fun x => by
          by_cases hx : x ∈ A <;> simp [hx]
        simp_rw [hpt]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : x ∈ A <;> simp [hx]
      rw [hrewrite]
      constructor
      · unfold rsBel
        apply Finset.sum_le_sum; intro i _
        by_cases hsub : F i ⊆ A
        · simp only [hsub, ↓reduceIte]
          have hall : (∑ x : X, if x ∈ A then q i x else 0) = 1 := by
            rw [← hq_sum i]
            apply Finset.sum_congr rfl; intro x _
            by_cases hx : x ∈ A
            · simp [hx]
            · simp [hx, hq_zero_out i x (fun hxF => hx (hsub hxF))]
          rw [hall, mul_one]
        · simp only [hsub, ↓reduceIte]
          exact mul_nonneg (hm_nn i) (Finset.sum_nonneg fun x _ => by
            split_ifs <;> [exact hq_nn i x; exact le_rfl])
      · unfold rsPl
        apply Finset.sum_le_sum; intro i _
        by_cases hne : (F i ∩ A).Nonempty
        · simp only [hne, ↓reduceIte]
          have hle1 : (∑ x : X, if x ∈ A then q i x else 0) ≤ 1 := by
            rw [← hq_sum i]
            apply Finset.sum_le_sum; intro x _
            by_cases hx : x ∈ A
            · simp [hx]
            · simp [hx, hq_nn i x]
          calc m i * (∑ x : X, if x ∈ A then q i x else 0) ≤ m i * 1 :=
                mul_le_mul_of_nonneg_left hle1 (hm_nn i)
            _ = m i := mul_one _
        · simp only [hne, ↓reduceIte]
          have h0 : (∑ x : X, if x ∈ A then q i x else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x _
            by_cases hx : x ∈ A
            · simp only [hx, ↓reduceIte]
              exact hq_zero_out i x (fun hxF => hne ⟨x, hxF, hx⟩)
            · simp [hx]
          rw [h0, mul_zero]
    · have hexp :
          (∑ x : X, selectorLaw m q x * f x) = ∑ i : I, m i * ∑ x : X, q i x * f x := by
        unfold selectorLaw
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hexp]
      constructor
      · apply Finset.sum_le_sum; intro i _
        apply mul_le_mul_of_nonneg_left _ (hm_nn i)
        calc lo i = ∑ x : X, q i x * lo i := by rw [← Finset.sum_mul, hq_sum i, one_mul]
          _ ≤ ∑ x : X, q i x * f x := Finset.sum_le_sum fun x _ => by
              by_cases hx : x ∈ F i
              · exact mul_le_mul_of_nonneg_left (hbounds i x hx).1 (hq_nn i x)
              · rw [hq_zero_out i x hx]; simp
      · apply Finset.sum_le_sum; intro i _
        apply mul_le_mul_of_nonneg_left _ (hm_nn i)
        calc ∑ x : X, q i x * f x ≤ ∑ x : X, q i x * hi i := Finset.sum_le_sum fun x _ => by
              by_cases hx : x ∈ F i
              · exact mul_le_mul_of_nonneg_left (hbounds i x hx).2 (hq_nn i x)
              · rw [hq_zero_out i x hx]; simp
          _ = hi i := by rw [← Finset.sum_mul, hq_sum i, one_mul]
  · intro xLo xHi hLo hHi qLo qHi
    have heval : ∀ (xs : I → X),
        (∑ x : X, selectorLaw m (fun i x' => if x' = xs i then 1 else 0) x * f x) =
        ∑ i : I, m i * f (xs i) := by
      intro xs
      unfold selectorLaw
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      have hterm : ∀ x : X, (m i * (if x = xs i then (1 : ℝ) else 0)) * f x =
          if x = xs i then m i * f (xs i) else 0 := fun x => by
        by_cases h : x = xs i <;> simp [h]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    exact ⟨by rw [heval xLo]; exact Finset.sum_congr rfl fun i _ => by rw [(hLo i).2],
           by rw [heval xHi]; exact Finset.sum_congr rfl fun i _ => by rw [(hHi i).2]⟩

/-- **Midpoint Collapse Violates Soundness on Thresholds and Convex Maps:**
On the interval focal set `F = [0, 2]`, collapsing to the midpoint `1` asserts `1 ≥ 1` (`True`)
and `1² = 1`, violating admissibility of `0 ∈ [0, 2]` (`¬ (0 ≥ 1)` and `0² = 0 < 1`) and
`2 ∈ [0, 2]` (`2² = 4 > 1`). -/
theorem midpointCollapseViolatesSoundness :
    let F : Set ℝ := Set.Icc 0 2
    let mid : ℝ := (0 + 2) / 2
    (mid ∈ F ∧ (1 : ℝ) ≤ mid ∧ mid ^ 2 = 1) ∧
    ((0 : ℝ) ∈ F ∧ ¬ ((1 : ℝ) ≤ 0) ∧ (0 : ℝ) ^ 2 < mid ^ 2) ∧
    ((2 : ℝ) ∈ F ∧ mid ^ 2 < (2 : ℝ) ^ 2) := by
  intro F mid
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩

/-- **Shared-Variable Interval Dependency Inflation:**
For `a < b`, exact functional pushforward of `x ↦ x - x` on `[a, b]` yields the singleton `{0}`
(width `0`), whereas independent interval subtraction `{x - y | x, y ∈ [a, b]}` equals
`[a - b, b - a]` (strictly positive width `2(b - a) > 0`). -/
theorem sharedVariableDependencyInflation (a b : ℝ) (hab : a < b) :
    ((fun x : ℝ => x - x) '' Set.Icc a b = {0}) ∧
    ({z : ℝ | ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, z = x - y} = Set.Icc (a - b) (b - a)) ∧
    0 < (b - a) - (a - b) := by
  refine ⟨?_, ?_, by linarith⟩
  · ext z; constructor
    · rintro ⟨x, _, rfl⟩; simp
    · intro hz; rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨a, ⟨le_rfl, le_of_lt hab⟩, sub_self a⟩
  · ext z; constructor
    · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hay, hyb⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      by_cases hz : 0 ≤ z
      · refine ⟨a + z, ⟨by linarith, by linarith⟩, a, ⟨le_rfl, le_of_lt hab⟩, by ring⟩
      · refine ⟨a, ⟨le_rfl, le_of_lt hab⟩, a - z, ⟨by linarith, by linarith⟩, by ring⟩

end RandomSets

/-! ## 2. Probability Boxes, Fréchet–Hoeffding, Sharp Makarov (`d=2`), and Complete Mixability (`d=3`) -/

section PBoxAndMakarov

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Event probability `P(E) = ∑_{x : E x} P(x)`. -/
noncomputable def eventProb (P : X → ℝ) (E : X → Prop) : ℝ :=
  by classical exact ∑ x : X, if E x then P x else 0

/-- First marginal of a joint distribution `J : X × Y → ℝ`. -/
def margLeft (J : X × Y → ℝ) (x : X) : ℝ := ∑ y : Y, J (x, y)

/-- Second marginal of a joint distribution `J : X × Y → ℝ`. -/
def margRight (J : X × Y → ℝ) (y : Y) : ℝ := ∑ x : X, J (x, y)

/-- **Fréchet–Hoeffding Event & Copula Bounds:**
For any joint probability distribution `J` on `X × Y` with marginals `pX = margLeft J` and
`pY = margRight J`, and any events `A : X → Prop`, `B : Y → Prop`:
1. `max(P_X(A) + P_Y(B) - 1, 0) ≤ J(A ∧ B) ≤ min(P_X(A), P_Y(B))`,
2. `max(P_X(A), P_Y(B)) ≤ J(A ∨ B) ≤ min(P_X(A) + P_Y(B), 1)`. -/
theorem frechetHoeffdingEventBounds (J : X × Y → ℝ)
    (hJ_nn : ∀ xy, 0 ≤ J xy) (hJ_sum : ∑ xy, J xy = 1)
    (A : X → Prop) (B : Y → Prop) :
    (max (eventProb (margLeft J) A + eventProb (margRight J) B - 1) 0 ≤
        eventProb J (fun xy => A xy.1 ∧ B xy.2) ∧
     eventProb J (fun xy => A xy.1 ∧ B xy.2) ≤
        min (eventProb (margLeft J) A) (eventProb (margRight J) B)) ∧
    (max (eventProb (margLeft J) A) (eventProb (margRight J) B) ≤
        eventProb J (fun xy => A xy.1 ∨ B xy.2) ∧
     eventProb J (fun xy => A xy.1 ∨ B xy.2) ≤
        min (eventProb (margLeft J) A + eventProb (margRight J) B) 1) := by
  classical
  have hA_eq : eventProb (margLeft J) A = eventProb J (fun xy => A xy.1) := by
    unfold eventProb margLeft
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : A x <;> simp [h]
  have hB_eq : eventProb (margRight J) B = eventProb J (fun xy => B xy.2) := by
    unfold eventProb margRight
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    by_cases h : B y <;> simp [h]
  have hinc_exc :
      eventProb J (fun xy => A xy.1 ∧ B xy.2) + eventProb J (fun xy => A xy.1 ∨ B xy.2) =
      eventProb J (fun xy => A xy.1) + eventProb J (fun xy => B xy.2) := by
    unfold eventProb
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro xy _
    by_cases ha : A xy.1 <;> by_cases hb : B xy.2 <;> simp [ha, hb]
  have hmono : ∀ (E₁ E₂ : X × Y → Prop), (∀ xy, E₁ xy → E₂ xy) →
      eventProb J E₁ ≤ eventProb J E₂ := by
    intro E₁ E₂ himp
    unfold eventProb
    apply Finset.sum_le_sum; intro xy _
    by_cases h1 : E₁ xy
    · simp [h1, himp xy h1]
    · by_cases h2 : E₂ xy <;> simp [h1, h2, hJ_nn xy]
  have hle1 : ∀ (E : X × Y → Prop), eventProb J E ≤ 1 := by
    intro E; rw [← hJ_sum]; unfold eventProb
    apply Finset.sum_le_sum; intro xy _
    by_cases h : E xy <;> simp [h, hJ_nn xy]
  have hnn : ∀ (E : X × Y → Prop), 0 ≤ eventProb J E := by
    intro E; unfold eventProb
    exact Finset.sum_nonneg fun xy _ => by split_ifs <;> [exact hJ_nn xy; exact le_rfl]
  rw [hA_eq, hB_eq]
  have hAnd_le_A := hmono (fun xy => A xy.1 ∧ B xy.2) (fun xy => A xy.1) (fun _ h => h.1)
  have hAnd_le_B := hmono (fun xy => A xy.1 ∧ B xy.2) (fun xy => B xy.2) (fun _ h => h.2)
  have hA_le_Or := hmono (fun xy => A xy.1) (fun xy => A xy.1 ∨ B xy.2) (fun _ h => Or.inl h)
  have hB_le_Or := hmono (fun xy => B xy.2) (fun xy => A xy.1 ∨ B xy.2) (fun _ h => Or.inr h)
  have hOr_le_1 := hle1 (fun xy => A xy.1 ∨ B xy.2)
  have hAnd_nn := hnn (fun xy => A xy.1 ∧ B xy.2)
  refine ⟨⟨max_le (by linarith) hAnd_nn, le_min hAnd_le_A hAnd_le_B⟩,
          ⟨max_le hA_le_Or hB_le_Or, le_min (by linarith) hOr_le_1⟩⟩

/-- **Exact P-Box Bounds for `max(X, Y)` and `min(X, Y)` Under Unknown Dependence:**
Given CDF envelopes `loX ≤ F_X ≤ hiX` and `loY ≤ F_Y ≤ hiY`, the CDFs of `max(vX, vY)` and
`min(vX, vY)` satisfy sharp Fréchet–Hoeffding p-box bounds pointwise at every `z : ℝ`. -/
theorem pboxMaxMinBounds (J : X × Y → ℝ)
    (hJ_nn : ∀ xy, 0 ≤ J xy) (hJ_sum : ∑ xy, J xy = 1)
    (vX : X → ℝ) (vY : Y → ℝ)
    (loX hiX loY hiY : ℝ → ℝ)
    (hX : ∀ u, loX u ≤ eventProb (margLeft J) (fun x => vX x ≤ u) ∧
               eventProb (margLeft J) (fun x => vX x ≤ u) ≤ hiX u)
    (hY : ∀ v, loY v ≤ eventProb (margRight J) (fun y => vY y ≤ v) ∧
               eventProb (margRight J) (fun y => vY y ≤ v) ≤ hiY v)
    (z : ℝ) :
    (max (loX z + loY z - 1) 0 ≤ eventProb J (fun xy => max (vX xy.1) (vY xy.2) ≤ z) ∧
     eventProb J (fun xy => max (vX xy.1) (vY xy.2) ≤ z) ≤ min (hiX z) (hiY z)) ∧
    (max (loX z) (loY z) ≤ eventProb J (fun xy => min (vX xy.1) (vY xy.2) ≤ z) ∧
     eventProb J (fun xy => min (vX xy.1) (vY xy.2) ≤ z) ≤ min (hiX z + hiY z) 1) := by
  have hfh := frechetHoeffdingEventBounds J hJ_nn hJ_sum (fun x => vX x ≤ z) (fun y => vY y ≤ z)
  have hmax_eq : eventProb J (fun xy => max (vX xy.1) (vY xy.2) ≤ z) =
      eventProb J (fun xy => vX xy.1 ≤ z ∧ vY xy.2 ≤ z) := by
    classical
    unfold eventProb; apply Finset.sum_congr rfl; intro xy _
    by_cases h : vX xy.1 ≤ z ∧ vY xy.2 ≤ z
    · rw [if_pos (max_le h.1 h.2), if_pos h]
    · rw [if_neg (fun hm => h (max_le_iff.mp hm)), if_neg h]
  have hmin_eq : eventProb J (fun xy => min (vX xy.1) (vY xy.2) ≤ z) =
      eventProb J (fun xy => vX xy.1 ≤ z ∨ vY xy.2 ≤ z) := by
    classical
    unfold eventProb; apply Finset.sum_congr rfl; intro xy _
    by_cases h : vX xy.1 ≤ z ∨ vY xy.2 ≤ z
    · rw [if_pos (min_le_iff.mpr h), if_pos h]
    · rw [if_neg (fun hm => h (min_le_iff.mp hm)), if_neg h]
  rw [hmax_eq, hmin_eq]
  have hx := hX z
  have hy := hY z
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (max_le_max (by linarith) le_rfl).trans hfh.1.1
  · exact hfh.1.2.trans (min_le_min hx.2 hy.2)
  · exact (max_le_max hx.1 hy.1).trans hfh.2.1
  · exact hfh.2.2.trans (min_le_min (by linarith) le_rfl)

/-- **Makarov (1981) / Williamson–Downs (1990) Exact P-Box Convolution Bounds for `X + Y`:**
For any joint law `J` on `X × Y` whose marginals lie in p-boxes `[loX, hiX]` and `[loY, hiY]`,
for EVERY `z : ℝ` and EVERY split `u + v = z`:
`max(loX u + loY v - 1, 0) ≤ P_J(vX + vY ≤ z) ≤ min(hiX u + hiY v, 1)`. -/
theorem makarovWilliamsonDownsSumBounds (J : X × Y → ℝ)
    (hJ_nn : ∀ xy, 0 ≤ J xy) (hJ_sum : ∑ xy, J xy = 1)
    (vX : X → ℝ) (vY : Y → ℝ)
    (loX hiX loY hiY : ℝ → ℝ)
    (hX : ∀ u, loX u ≤ eventProb (margLeft J) (fun x => vX x ≤ u) ∧
               eventProb (margLeft J) (fun x => vX x ≤ u) ≤ hiX u)
    (hY : ∀ v, loY v ≤ eventProb (margRight J) (fun y => vY y ≤ v) ∧
               eventProb (margRight J) (fun y => vY y ≤ v) ≤ hiY v)
    (z u v : ℝ) (huv : u + v = z) :
    max (loX u + loY v - 1) 0 ≤ eventProb J (fun xy => vX xy.1 + vY xy.2 ≤ z) ∧
    eventProb J (fun xy => vX xy.1 + vY xy.2 ≤ z) ≤ min (hiX u + hiY v) 1 := by
  classical
  have hfh := frechetHoeffdingEventBounds J hJ_nn hJ_sum (fun x => vX x ≤ u) (fun y => vY y ≤ v)
  have hmono : ∀ (E₁ E₂ : X × Y → Prop), (∀ xy, E₁ xy → E₂ xy) →
      eventProb J E₁ ≤ eventProb J E₂ := by
    intro E₁ E₂ himp; unfold eventProb
    apply Finset.sum_le_sum; intro xy _
    by_cases h1 : E₁ xy
    · simp [h1, himp xy h1]
    · by_cases h2 : E₂ xy <;> simp [h1, h2, hJ_nn xy]
  have hsub1 : eventProb J (fun xy => vX xy.1 ≤ u ∧ vY xy.2 ≤ v) ≤
      eventProb J (fun xy => vX xy.1 + vY xy.2 ≤ z) :=
    hmono _ _ (fun _ ⟨hx, hy⟩ => by linarith)
  have hsub2 : eventProb J (fun xy => vX xy.1 + vY xy.2 ≤ z) ≤
      eventProb J (fun xy => vX xy.1 ≤ u ∨ vY xy.2 ≤ v) :=
    hmono _ _ (fun xy hsum => by
      by_contra hnot; push_neg at hnot; linarith [hnot.1, hnot.2])
  have hx := hX u
  have hy := hY v
  exact ⟨((max_le_max (by linarith) le_rfl).trans hfh.1.1).trans hsub1,
         hsub2.trans (hfh.2.2.trans (min_le_min (by linarith) le_rfl))⟩

/-- **Exact P-Box Bounds for Stochastic Comparison `P(X ≤ Y)` Under Unknown Dependence:**
For EVERY threshold `t : ℝ`:
`max(F_X(t) - F_Y^-(t), 0) ≤ P_J(vX ≤ vY) ≤ min(1 + F_X(t) - F_Y(t), 1)`,
where `F_Y^-(t) = P_Y(vY < t)` is the left-limit CDF. -/
theorem makarovComparisonBounds (J : X × Y → ℝ)
    (hJ_nn : ∀ xy, 0 ≤ J xy) (hJ_sum : ∑ xy, J xy = 1)
    (vX : X → ℝ) (vY : Y → ℝ) (t : ℝ) :
    max (eventProb (margLeft J) (fun x => vX x ≤ t) -
         eventProb (margRight J) (fun y => vY y < t)) 0 ≤
      eventProb J (fun xy => vX xy.1 ≤ vY xy.2) ∧
    eventProb J (fun xy => vX xy.1 ≤ vY xy.2) ≤
      min (1 + eventProb (margLeft J) (fun x => vX x ≤ t) -
           eventProb (margRight J) (fun y => vY y ≤ t)) 1 := by
  classical
  have hcomp_ge : eventProb (margRight J) (fun y => t ≤ vY y) =
      1 - eventProb (margRight J) (fun y => vY y < t) := by
    have hsumY : ∑ y : Y, margRight J y = 1 := by
      unfold margRight; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hJ_sum
    have hpart : eventProb (margRight J) (fun y => t ≤ vY y) +
        eventProb (margRight J) (fun y => vY y < t) = 1 := by
      unfold eventProb; rw [← Finset.sum_add_distrib, ← hsumY]
      apply Finset.sum_congr rfl; intro y _
      by_cases h : t ≤ vY y
      · have hnot : ¬ vY y < t := not_lt.mpr h; simp [h, hnot]
      · have hlt : vY y < t := lt_of_not_ge h; simp [h, hlt]
    linarith
  have hcomp_gt : eventProb (margRight J) (fun y => t < vY y) =
      1 - eventProb (margRight J) (fun y => vY y ≤ t) := by
    have hsumY : ∑ y : Y, margRight J y = 1 := by
      unfold margRight; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hJ_sum
    have hpart : eventProb (margRight J) (fun y => t < vY y) +
        eventProb (margRight J) (fun y => vY y ≤ t) = 1 := by
      unfold eventProb; rw [← Finset.sum_add_distrib, ← hsumY]
      apply Finset.sum_congr rfl; intro y _
      by_cases h : t < vY y
      · have hnot : ¬ vY y ≤ t := not_le.mpr h; simp [h, hnot]
      · have hle : vY y ≤ t := le_of_not_gt h; simp [h, hle]
    linarith
  have hmono : ∀ (E₁ E₂ : X × Y → Prop), (∀ xy, E₁ xy → E₂ xy) →
      eventProb J E₁ ≤ eventProb J E₂ := by
    intro E₁ E₂ himp; unfold eventProb
    apply Finset.sum_le_sum; intro xy _
    by_cases h1 : E₁ xy
    · simp [h1, himp xy h1]
    · by_cases h2 : E₂ xy <;> simp [h1, h2, hJ_nn xy]
  have hfh1 := frechetHoeffdingEventBounds J hJ_nn hJ_sum (fun x => vX x ≤ t) (fun y => t ≤ vY y)
  have hfh2 := frechetHoeffdingEventBounds J hJ_nn hJ_sum (fun x => vX x ≤ t) (fun y => t < vY y)
  have h1 := hmono (fun xy => vX xy.1 ≤ t ∧ t ≤ vY xy.2) (fun xy => vX xy.1 ≤ vY xy.2)
    (fun _ ⟨hx, hy⟩ => hx.trans hy)
  have h2 := hmono (fun xy => vX xy.1 ≤ vY xy.2) (fun xy => vX xy.1 ≤ t ∨ t < vY xy.2)
    (fun xy hle => by
      by_contra hnot
      rw [not_or] at hnot
      linarith [not_le.mp hnot.1, not_lt.mp hnot.2])
  rw [hcomp_ge] at hfh1
  rw [hcomp_gt] at hfh2
  constructor
  · have heq : eventProb (margLeft J) (fun x => vX x ≤ t) -
        eventProb (margRight J) (fun y => vY y < t) =
        eventProb (margLeft J) (fun x => vX x ≤ t) +
        (1 - eventProb (margRight J) (fun y => vY y < t)) - 1 := by ring
    rw [heq]; exact hfh1.1.1.trans h1
  · have heq : 1 + eventProb (margLeft J) (fun x => vX x ≤ t) -
        eventProb (margRight J) (fun y => vY y ≤ t) =
        eventProb (margLeft J) (fun x => vX x ≤ t) +
        (1 - eventProb (margRight J) (fun y => vY y ≤ t)) := by ring
    rw [heq]; exact h2.trans hfh2.2.2

/-- **Exact P-Box Propagation Through Strictly Increasing Maps and Negation (`-X`):**
1. For any strictly increasing map `g : ℝ → ℝ`, `P(g(X) ≤ g(u)) = P(X ≤ u)` identically.
2. For negation `-X`, `P(-X ≤ z) = 1 - P(X < -z)` identically, reducing `X - Y` directly to
   Makarov addition bounds on `X + (-Y)`. -/
theorem pboxMonotoneAndNegationTransform (P : X → ℝ) (hP_sum : ∑ x, P x = 1)
    (vX : X → ℝ) (g : ℝ → ℝ) (hg : StrictMono g) (u z : ℝ) :
    eventProb P (fun x => g (vX x) ≤ g u) = eventProb P (fun x => vX x ≤ u) ∧
    eventProb P (fun x => -vX x ≤ z) = 1 - eventProb P (fun x => vX x < -z) := by
  classical
  constructor
  · unfold eventProb
    apply Finset.sum_congr rfl; intro x _
    simp only [hg.le_iff_le]
  · have hpart : eventProb P (fun x => -vX x ≤ z) + eventProb P (fun x => vX x < -z) = 1 := by
      unfold eventProb
      rw [← Finset.sum_add_distrib, ← hP_sum]
      apply Finset.sum_congr rfl; intro x _
      by_cases h : -vX x ≤ z
      · have hnot : ¬ vX x < -z := by linarith
        simp [h, hnot]
      · have hlt : vX x < -z := by linarith
        simp [h, hlt]
    linarith

/-- **Makarov / Williamson–Downs P-Box Bounds for Nonnegative Multiplication (`X * Y`):**
For nonnegative random variables `vX ≥ 0, vY ≥ 0` enclosed in p-boxes `[loX, hiX]` and
`[loY, hiY]`, for EVERY `u > 0, v > 0` with `u * v = z`:
`max(loX u + loY v - 1, 0) ≤ P_J(vX * vY ≤ z) ≤ min(hiX u + hiY v, 1)`
(covering ratios `X / Y ≤ c ⇔ X ≤ c * Y` for `Y > 0` identically). -/
theorem makarovNonnegProductBounds (J : X × Y → ℝ)
    (hJ_nn : ∀ xy, 0 ≤ J xy) (hJ_sum : ∑ xy, J xy = 1)
    (vX : X → ℝ) (vY : Y → ℝ) (hvY_nn : ∀ y, 0 ≤ vY y)
    (loX hiX loY hiY : ℝ → ℝ)
    (hX : ∀ u, loX u ≤ eventProb (margLeft J) (fun x => vX x ≤ u) ∧
               eventProb (margLeft J) (fun x => vX x ≤ u) ≤ hiX u)
    (hY : ∀ v, loY v ≤ eventProb (margRight J) (fun y => vY y ≤ v) ∧
               eventProb (margRight J) (fun y => vY y ≤ v) ≤ hiY v)
    (z u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u * v = z) :
    max (loX u + loY v - 1) 0 ≤ eventProb J (fun xy => vX xy.1 * vY xy.2 ≤ z) ∧
    eventProb J (fun xy => vX xy.1 * vY xy.2 ≤ z) ≤ min (hiX u + hiY v) 1 := by
  classical
  have hfh := frechetHoeffdingEventBounds J hJ_nn hJ_sum (fun x => vX x ≤ u) (fun y => vY y ≤ v)
  have hmono : ∀ (E₁ E₂ : X × Y → Prop), (∀ xy, E₁ xy → E₂ xy) →
      eventProb J E₁ ≤ eventProb J E₂ := by
    intro E₁ E₂ himp; unfold eventProb
    apply Finset.sum_le_sum; intro xy _
    by_cases h1 : E₁ xy
    · simp [h1, himp xy h1]
    · by_cases h2 : E₂ xy <;> simp [h1, h2, hJ_nn xy]
  have hsub1 : eventProb J (fun xy => vX xy.1 ≤ u ∧ vY xy.2 ≤ v) ≤
      eventProb J (fun xy => vX xy.1 * vY xy.2 ≤ z) :=
    hmono _ _ (fun xy ⟨hx, hy⟩ => by
      rw [← huv]
      exact mul_le_mul hx hy (hvY_nn xy.2) (le_of_lt hu))
  have hsub2 : eventProb J (fun xy => vX xy.1 * vY xy.2 ≤ z) ≤
      eventProb J (fun xy => vX xy.1 ≤ u ∨ vY xy.2 ≤ v) :=
    hmono _ _ (fun xy hprod => by
      by_contra hnot; push_neg at hnot
      have hgt : u * v < vX xy.1 * vY xy.2 :=
        mul_lt_mul'' hnot.1 hnot.2 (le_of_lt hu) (le_of_lt hv)
      linarith)
  have hx := hX u
  have hy := hY v
  exact ⟨((max_le_max (by linarith) le_rfl).trans hfh.1.1).trans hsub1,
         hsub2.trans (hfh.2.2.trans (min_le_min (by linarith) le_rfl))⟩

/-- **Binary Makarov Sharpness & False-Independence Failure (`d = 2`):**
For `X, Y ~ Uniform{0, 1}` and query `X + Y ≤ 1`:
1. The comonotonic coupling attains the exact Makarov lower bound `1/2`,
2. The countermonotonic coupling attains the exact Makarov upper bound `1`,
3. The false-independence proxy yields `3/4`, violating both sharp bounds by `1/4`. -/
theorem makarovSharpAndFalseIndependenceFails :
    let v : Bool → ℝ := fun b => if b then 1 else 0
    let Jco : Bool × Bool → ℝ := fun ab => if ab.1 = ab.2 then 1 / 2 else 0
    let Janti : Bool × Bool → ℝ := fun ab => if ab.1 ≠ ab.2 then 1 / 2 else 0
    let Jindep : Bool × Bool → ℝ := fun _ => 1 / 4
    (∀ b, margLeft Jco b = 1 / 2 ∧ margRight Jco b = 1 / 2) ∧
    (∀ b, margLeft Janti b = 1 / 2 ∧ margRight Janti b = 1 / 2) ∧
    (∀ b, margLeft Jindep b = 1 / 2 ∧ margRight Jindep b = 1 / 2) ∧
    eventProb Jco (fun xy => v xy.1 + v xy.2 ≤ 1) = 1 / 2 ∧
    eventProb Janti (fun xy => v xy.1 + v xy.2 ≤ 1) = 1 ∧
    eventProb Jindep (fun xy => v xy.1 + v xy.2 ≤ 1) = 3 / 4 := by
  intro v Jco Janti Jindep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; cases b <;> simp [margLeft, margRight, Jco, Fintype.sum_bool]
  · intro b; cases b <;> simp [margLeft, margRight, Janti, Fintype.sum_bool]
  · intro b; cases b <;> simp [margLeft, margRight, Jindep, Fintype.sum_bool] <;> norm_num
  · unfold eventProb; simp [Jco, v, Fintype.sum_prod_type, Fintype.sum_bool]
  · unfold eventProb; simp [Janti, v, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  · unfold eventProb; simp [Jindep, v, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num

end PBoxAndMakarov

/-! ### Multi-Marginal Kantorovich Duality & the `d = 3` Complete-Mixability Sharpness Gap -/

section MultiMarginalKantorovich

/-- Marginal of a `d`-way joint distribution `J : (∀ i : Fin d, X i) → ℝ` on coordinate `i`. -/
def multiMarg {d : ℕ} (X : Fin d → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (J : (∀ i, X i) → ℝ) (i : Fin d) (x : X i) : ℝ :=
  ∑ xs : ∀ k, X k, if xs i = x then J xs else 0

/-- **General `d`-Marginal Kantorovich Dual Theorem (Rüschendorf 1982 / Optimal Transport):**
For any `d`-way joint distribution `J ≥ 0` with marginals `marg i` and any cost/indicator `c`:
1. If dual potentials `y_i` satisfy `c(xs) ≤ ∑_i y_i(xs_i)` pointwise, then
   `E_J[c] ≤ ∑_i E_{marg_i}[y_i]`.
2. If dual potentials `y_i` satisfy `∑_i y_i(xs_i) ≤ c(xs)` pointwise, then
   `∑_i E_{marg_i}[y_i] ≤ E_J[c]`. -/
theorem multiMarginalKantorovichDual {d : ℕ} (X : Fin d → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (J : (∀ i, X i) → ℝ) (hJ_nn : ∀ xs, 0 ≤ J xs)
    (c : (∀ i, X i) → ℝ) (y : ∀ i, X i → ℝ) :
    ((∀ xs, c xs ≤ ∑ i, y i (xs i)) →
      (∑ xs, J xs * c xs) ≤ ∑ i, ∑ x, multiMarg X J i x * y i x) ∧
    ((∀ xs, ∑ i, y i (xs i) ≤ c xs) →
      (∑ i, ∑ x, multiMarg X J i x * y i x) ≤ ∑ xs, J xs * c xs) := by
  have hsum_y : (∑ xs, J xs * ∑ i, y i (xs i)) = ∑ i, ∑ x, multiMarg X J i x * y i x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    unfold multiMarg
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xs _
    have hpt : ∀ x : X i, (if xs i = x then J xs else 0) * y i x =
        if x = xs i then J xs * y i (xs i) else 0 := fun x => by
      by_cases h : x = xs i
      · subst h; simp
      · have hne : xs i ≠ x := Ne.symm h; simp [h, hne]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  constructor
  · intro hle
    rw [← hsum_y]
    exact Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hle xs) (hJ_nn xs)
  · intro hge
    rw [← hsum_y]
    exact Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hge xs) (hJ_nn xs)

/-- Concrete `3`-marginal uniform CDF on `{0, 1, 2}`: `F(k) = (k+1)/3` for `k ∈ {0,1,2}`. -/
noncomputable def unif3Cdf (k : ℤ) : ℝ :=
  if k < 0 then 0 else if k = 0 then 1 / 3 else if k = 1 then 2 / 3 else 1

/-- Binary Makarov upper CDF of `X₁ + X₂` for `X₁, X₂ ~ Uniform{0, 1, 2}`. -/
noncomputable def makarovSum2Hi (s : ℤ) : ℝ :=
  if s < 0 then 0 else if s = 0 then 2 / 3 else 1

/-- **Complete Mixability & `d = 3` Makarov-Chaining Sharpness Gap Theorem
(Puccetti–Rüschendorf 2013 / Wang–Wang 2011):**
For three `Uniform{0, 1, 2}` random variables `X₀, X₁, X₂` and event `E := {X₀ + X₁ + X₂ ≤ 2}`:
1. **Exact 3-way Kantorovich upper bound:** EVERY 3-way coupling `J` with uniform marginals `1/3`
   satisfies `P_J(E) ≤ 3/4` (certified by dual potentials `y = ![1/2, 1/4, 0]`).
2. **Sharp upper attainment (`3/4`):** Explicit symmetric coupling attains `P(E) = 3/4` with
   exact uniform marginals `1/3`.
3. **Sharp lower attainment via 3-Complete Mixability (`0`):** Cyclic coupling on
   `(0,1,2), (1,2,0), (2,0,1)` has exact uniform marginals `1/3` and `P(E) = 0` (`X₀+X₁+X₂ = 3` a.s.).
4. **Naive Pairwise Makarov Chaining Is Strictly Loose (`1 > 3/4`):** For EVERY split `s + w = 2`,
   `min(makarovSum2Hi s + unif3Cdf w, 1) = 1`, strictly looser than the sharp bound `3/4` by `1/4`.
5. **False-Independence Proxy (`10/27`):** Independence yields `10/27`, missing both `0` and `3/4`. -/
theorem threeVariableMakarovChainingStrictlyLoose :
    let X : Fin 3 → Type := fun _ => Fin 3
    let val : Fin 3 → ℕ := fun x => x.val
    let ev : (Fin 3 → Fin 3) → Prop := fun xs => val (xs 0) + val (xs 1) + val (xs 2) ≤ 2
    -- 1. Universal 3-way Kantorovich dual upper bound `≤ 3/4`
    (∀ (J : (Fin 3 → Fin 3) → ℝ), (∀ xs, 0 ≤ J xs) →
      (∀ i x, multiMarg X J i x = 1 / 3) →
      eventProb J ev ≤ 3 / 4) ∧
    -- 2. Sharp upper attainment (`= 3/4`)
    (∃ Jhi : (Fin 3 → Fin 3) → ℝ,
      (∀ xs, 0 ≤ Jhi xs) ∧ (∀ i x, multiMarg X Jhi i x = 1 / 3) ∧ eventProb Jhi ev = 3 / 4) ∧
    -- 3. Sharp lower attainment via 3-Complete Mixability (`= 0`)
    (∃ Jlo : (Fin 3 → Fin 3) → ℝ,
      (∀ xs, 0 ≤ Jlo xs) ∧ (∀ i x, multiMarg X Jlo i x = 1 / 3) ∧ eventProb Jlo ev = 0) ∧
    -- 4. Pairwise Makarov chaining is identically `1` across every split `s + w = 2`
    (∀ s w : ℤ, s + w = 2 → min (makarovSum2Hi s + unif3Cdf w) 1 = 1) ∧
    -- 5. False independence gives `10/27`
    (eventProb (fun _ : Fin 3 → Fin 3 => (1 / 27 : ℝ)) ev = 10 / 27) := by
  classical
  intro X val ev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Kantorovich dual with y(0)=1/2, y(1)=1/4, y(2)=0
    intro J hJ_nn hmarg
    let y : Fin 3 → Fin 3 → ℝ := fun _ x =>
      match x with
      | ⟨0, _⟩ => 1 / 2
      | ⟨1, _⟩ => 1 / 4
      | ⟨2, _⟩ => 0
    let c : (Fin 3 → Fin 3) → ℝ := fun xs => if ev xs then 1 else 0
    have hdual_pt : ∀ xs : Fin 3 → Fin 3, c xs ≤ ∑ i : Fin 3, y i (xs i) := by
      intro xs
      rw [Fin.sum_univ_three]
      have h0 : xs 0 = 0 ∨ xs 0 = 1 ∨ xs 0 = 2 := by generalize xs 0 = a; fin_cases a <;> simp
      have h1 : xs 1 = 0 ∨ xs 1 = 1 ∨ xs 1 = 2 := by generalize xs 1 = a; fin_cases a <;> simp
      have h2 : xs 2 = 0 ∨ xs 2 = 1 ∨ xs 2 = 2 := by generalize xs 2 = a; fin_cases a <;> simp
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        simp [c, ev, val, y, h0, h1, h2] <;> norm_num
    have hK := (multiMarginalKantorovichDual X J hJ_nn c y).1 hdual_pt
    have hLHS : (∑ xs : Fin 3 → Fin 3, J xs * c xs) = eventProb J ev := by
      unfold eventProb
      apply Finset.sum_congr rfl; intro xs _
      dsimp only [c]; by_cases h : ev xs <;> simp [h]
    have hRHS : (∑ i : Fin 3, ∑ x : Fin 3, multiMarg X J i x * y i x) = 3 / 4 := by
      simp_rw [hmarg, Fin.sum_univ_three]
      dsimp only [y]; norm_num
    linarith
  · -- Part 2: Explicit sharp upper coupling attaining `3/4`
    let Jhi : (Fin 3 → Fin 3) → ℝ := fun xs =>
      let a := (xs 0).val; let b := (xs 1).val; let c := (xs 2).val
      if (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0) then 1 / 12
      else if (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) then 1 / 6
      else if a = 2 ∧ b = 2 ∧ c = 2 then 1 / 4
      else 0
    have hsum_triples : ∀ (f : (Fin 3 → Fin 3) → ℝ),
        (∑ xs : Fin 3 → Fin 3, f xs) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f ![a, b, c] := by
      intro f
      let e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
        { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
          invFun := fun xs => (xs 0, xs 1, xs 2)
          left_inv := fun ⟨a, b, c⟩ => rfl
          right_inv := fun xs => by
            funext i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e (fun t => f (e t)) f (fun _ => rfl)]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    refine ⟨Jhi, ?_, ?_, ?_⟩
    · intro xs; dsimp only [Jhi]; split_ifs <;> norm_num
    · intro i x
      unfold multiMarg
      rw [hsum_triples]
      fin_cases i <;> fin_cases x <;>
        simp [Jhi, Fin.sum_univ_three] <;> norm_num
    · unfold eventProb
      rw [hsum_triples]
      simp [Jhi, ev, val, Fin.sum_univ_three]
      norm_num
  · -- Part 3: Cyclic 3-complete-mixability coupling attaining `0`
    let Jlo : (Fin 3 → Fin 3) → ℝ := fun xs =>
      let a := (xs 0).val; let b := (xs 1).val; let c := (xs 2).val
      if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1 / 3
      else 0
    have hsum_triples : ∀ (f : (Fin 3 → Fin 3) → ℝ),
        (∑ xs : Fin 3 → Fin 3, f xs) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f ![a, b, c] := by
      intro f
      let e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
        { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
          invFun := fun xs => (xs 0, xs 1, xs 2)
          left_inv := fun ⟨a, b, c⟩ => rfl
          right_inv := fun xs => by funext i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e (fun t => f (e t)) f (fun _ => rfl)]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    refine ⟨Jlo, ?_, ?_, ?_⟩
    · intro xs; dsimp only [Jlo]; split_ifs <;> norm_num
    · intro i x
      unfold multiMarg
      rw [hsum_triples]
      fin_cases i <;> fin_cases x <;>
        simp [Jlo, Fin.sum_univ_three]
    · unfold eventProb
      rw [hsum_triples]
      simp [Jlo, ev, val, Fin.sum_univ_three]
  · -- Part 4: Pairwise Makarov chaining equals `1` across EVERY integer split `s + w = 2`
    intro s w hsw
    unfold makarovSum2Hi unif3Cdf
    have hcase : s < 0 ∨ s = 0 ∨ s = 1 ∨ s = 2 ∨ 2 < s := by omega
    rcases hcase with h | rfl | rfl | rfl | h
    · have hw : 2 < w := by omega
      have hw1 : ¬ w < 0 := by omega
      have hw2 : w ≠ 0 := by omega
      have hw3 : w ≠ 1 := by omega
      simp [h, hw1, hw2, hw3]
    · have hw : w = 2 := by omega
      subst hw; norm_num
    · have hw : w = 1 := by omega
      subst hw; norm_num
    · have hw : w = 0 := by omega
      subst hw; norm_num
    · have hs1 : ¬ s < 0 := by omega
      have hs2 : s ≠ 0 := by omega
      have hs3 : s ≠ 1 := by omega
      have hw : w < 0 := by omega
      simp [hs1, hs2, hs3, hw]
  · -- Part 5: Independence yields `10/27`
    have hsum_triples : ∀ (f : (Fin 3 → Fin 3) → ℝ),
        (∑ xs : Fin 3 → Fin 3, f xs) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f ![a, b, c] := by
      intro f
      let e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
        { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
          invFun := fun xs => (xs 0, xs 1, xs 2)
          left_inv := fun ⟨a, b, c⟩ => rfl
          right_inv := fun xs => by funext i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e (fun t => f (e t)) f (fun _ => rfl)]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    unfold eventProb
    rw [hsum_triples]
    simp [ev, val, Fin.sum_univ_three]
    norm_num

end MultiMarginalKantorovich

/-! ## 3. Intrinsically Graded Semantic Predicates: Layer-Cake, FOSD, SOSD, & Mean Collapse -/

section GradedPredicates

/-- Discrete cumulative distribution function on `Fin (n + 1)`: `F(k) = ∑_{j ≤ k} p(j)`. -/
def cdfFin {n : ℕ} (p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1), if j.val ≤ k.val then p j else 0

/-- **Discrete Layer-Cake / Abel Summation Identity:**
For any distribution `p` on `Fin (n + 1)` (`∑ p = 1`) and any grid functional `φ ∘ v`:
`E_p[φ(v)] = φ(v_0) + ∑_{k=0}^{n-1} (φ(v_{k+1}) - φ(v_k)) * (1 - F(k))`. -/
theorem discreteLayerCakeIdentity : ∀ (n : ℕ) (v p : Fin (n + 1) → ℝ) (φ : ℝ → ℝ),
    (∑ k : Fin (n + 1), p k = 1) →
    (∑ k : Fin (n + 1), p k * φ (v k)) =
      φ (v 0) +
      ∑ k : Fin n, (φ (v k.succ) - φ (v k.castSucc)) * (1 - cdfFin p k.castSucc) := by
  intro n
  induction n with
  | zero =>
    intro v p φ hp
    have h0 : p 0 = 1 := by simpa using hp
    simp [h0]
  | succ m ih =>
    intro v p φ hp
    -- Collapse the last two grid points `m` and `m+1` to apply IH on `m + 1` points
    let p' : Fin (m + 1) → ℝ := fun j =>
      if h : j.val = m then p ⟨m, by omega⟩ + p ⟨m + 1, by omega⟩ else p j.castSucc
    let v' : Fin (m + 1) → ℝ := fun j => v j.castSucc
    have hp'_sum : ∑ j : Fin (m + 1), p' j = 1 := by
      rw [Fin.sum_univ_castSucc] at hp
      rw [Fin.sum_univ_castSucc]
      have hlast : p' (Fin.last m) = p (Fin.last m).castSucc + p (Fin.last (m + 1)) := by
        dsimp only [p']; simp [Fin.last]
      have hinit : ∀ j : Fin m, p' j.castSucc = p j.castSucc.castSucc := by
        intro j; dsimp only [p']
        have hne : j.val ≠ m := Nat.ne_of_lt j.isLt
        simp [hne]
      simp_rw [hinit, hlast]
      rw [Fin.sum_univ_castSucc] at hp
      linarith
    have hcdf_eq : ∀ k : Fin m, cdfFin p' k.castSucc = cdfFin p k.castSucc.castSucc := by
      intro k
      unfold cdfFin
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlt_m : ¬ m ≤ k.val := Nat.not_le.mpr k.isLt
      have hlt_m1 : ¬ m + 1 ≤ k.val := by omega
      have hlast1 : (if (Fin.last m).val ≤ k.castSucc.val then p' (Fin.last m) else 0) = 0 := by
        simp [Fin.last, hlt_m]
      have hlast2 : (if (Fin.last (m + 1)).val ≤ k.castSucc.castSucc.val then p (Fin.last (m + 1)) else 0) = 0 := by
        simp [Fin.last, hlt_m1]
      rw [hlast1, hlast2, add_zero, add_zero]
      rw [Fin.sum_univ_castSucc]
      have hlast3 : (if (Fin.last m).castSucc.val ≤ k.castSucc.castSucc.val then p (Fin.last m).castSucc else 0) = 0 := by
        simp [Fin.last, hlt_m]
      rw [hlast3, add_zero]
      apply Finset.sum_congr rfl; intro j _
      have hne : j.val ≠ m := Nat.ne_of_lt j.isLt
      dsimp only [p']; simp [hne]
    have hcdf_last : 1 - cdfFin p (Fin.last m).castSucc = p (Fin.last (m + 1)) := by
      unfold cdfFin
      rw [Fin.sum_univ_castSucc] at hp ⊢
      have hlast0 : (if (Fin.last (m + 1)).val ≤ (Fin.last m).castSucc.val then p (Fin.last (m + 1)) else 0) = 0 := by
        simp [Fin.last]
      rw [hlast0, add_zero]
      have hall : (∑ x : Fin (m + 1), if x.castSucc.val ≤ (Fin.last m).castSucc.val then p x.castSucc else 0) =
          ∑ x : Fin (m + 1), p x.castSucc := by
        apply Finset.sum_congr rfl; intro x _
        have hle : x.val ≤ m := Nat.le_of_lt_succ x.isLt
        simp [Fin.last, hle]
      rw [hall]
      linarith
    have hih := ih v' p' φ hp'_sum
    have hLHS : (∑ k : Fin (m + 2), p k * φ (v k)) =
        (∑ j : Fin (m + 1), p' j * φ (v' j)) +
        p (Fin.last (m + 1)) * (φ (v (Fin.last (m + 1))) - φ (v (Fin.last m).castSucc)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rw [Fin.sum_univ_castSucc]
      have hinit : ∀ j : Fin m, p' j.castSucc * φ (v' j.castSucc) =
          p j.castSucc.castSucc * φ (v j.castSucc.castSucc) := by
        intro j; dsimp only [p', v']
        have hne : j.val ≠ m := Nat.ne_of_lt j.isLt
        simp [hne]
      have hlast : p' (Fin.last m) * φ (v' (Fin.last m)) =
          (p (Fin.last m).castSucc + p (Fin.last (m + 1))) * φ (v (Fin.last m).castSucc) := by
        dsimp only [p', v']; simp [Fin.last]
      simp_rw [hinit, hlast]
      ring
    rw [hLHS, hih]
    rw [Fin.sum_univ_castSucc]
    have hv0 : v' 0 = v 0 := rfl
    have hsum_eq : (∑ k : Fin m, (φ (v' k.succ) - φ (v' k.castSucc)) * (1 - cdfFin p' k.castSucc)) =
        ∑ k : Fin m, (φ (v k.castSucc.succ) - φ (v k.castSucc.castSucc)) *
          (1 - cdfFin p k.castSucc.castSucc) := by
      apply Finset.sum_congr rfl; intro k _
      rw [hcdf_eq k]
      rfl
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hv0, hsum_eq, hsucc_last, hcdf_last]
    ring

/-- **First-Order Stochastic Dominance (FOSD) & P-Box Sufficiency for Monotone Graded Queries:**
If `p₁` first-order stochastically dominates `p₂` (`cdfFin p₁ k ≤ cdfFin p₂ k` for all `k`),
then for EVERY monotone nondecreasing functional `φ ∘ v`, `E_{p₂}[φ(v)] ≤ E_{p₁}[φ(v)]`. -/
theorem fosdMonotoneFunctionalDominance {n : ℕ} (v p₁ p₂ : Fin (n + 1) → ℝ) (φ : ℝ → ℝ)
    (hp₁ : ∑ k, p₁ k = 1) (hp₂ : ∑ k, p₂ k = 1)
    (hmono : ∀ k : Fin n, φ (v k.castSucc) ≤ φ (v k.succ))
    (hfosd : ∀ k : Fin (n + 1), cdfFin p₁ k ≤ cdfFin p₂ k) :
    (∑ k, p₂ k * φ (v k)) ≤ ∑ k, p₁ k * φ (v k) := by
  rw [discreteLayerCakeIdentity n v p₁ φ hp₁, discreteLayerCakeIdentity n v p₂ φ hp₂]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum; intro k _
  exact mul_le_mul_of_nonneg_left (by linarith [hfosd k.castSucc]) (sub_nonneg.mpr (hmono k))

/-- **Double Abel Summation (Second-Order Layer-Cake Identity):**
Expresses `E_p[φ(v)]` through first-order survival sum and upper-integrated survival tails
multiplied by discrete second differences `φ(v_{j+2}) - 2φ(v_{j+1}) + φ(v_j)`. -/
theorem doubleLayerCakeIdentity (n : ℕ) (v p : Fin (n + 2) → ℝ) (φ : ℝ → ℝ)
    (hp : ∑ k, p k = 1) :
    (∑ k : Fin (n + 2), p k * φ (v k)) =
      φ (v 0) +
      (φ (v ⟨1, by omega⟩) - φ (v 0)) * (∑ k : Fin (n + 1), (1 - cdfFin p k.castSucc)) +
      ∑ j : Fin n,
        (φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc)) *
        (∑ k : Fin (n + 1), if j.val < k.val then 1 - cdfFin p k.castSucc else 0) := by
  rw [discreteLayerCakeIdentity (n + 1) v p φ hp]
  let S : Fin (n + 1) → ℝ := fun k => 1 - cdfFin p k.castSucc
  let d : Fin (n + 1) → ℝ := fun k => φ (v k.succ) - φ (v k.castSucc)
  have htelesc : ∀ k : Fin (n + 1),
      d k = d 0 + ∑ j : Fin n, if j.val < k.val then
        (φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc)) else 0 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have h0 : ∀ j : Fin n, ¬ j.val < (0 : Fin (n + 1)).val := fun _ => Nat.not_lt_zero _
      simp [h0]
    | succ k' ih =>
      have hsplit : ∀ j : Fin n,
          (if j.val < k'.succ.val then
            (φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc)) else 0) =
          (if j.val < k'.castSucc.val then
            (φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc)) else 0) +
          (if j = k' then
            (φ (v k'.succ.succ) - 2 * φ (v k'.succ.castSucc) + φ (v k'.castSucc.castSucc)) else 0) := by
        intro j
        by_cases hlt : j.val < k'.val
        · have h1 : j.val < k'.succ.val := Nat.lt_succ_of_lt hlt
          have h2 : j.val < k'.castSucc.val := hlt
          have h3 : j ≠ k' := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
          rw [if_pos h1, if_pos h2, if_neg h3, add_zero]
        · by_cases heq : j = k'
          · subst heq
            have h1 : j.val < j.succ.val := Nat.lt_succ_self _
            have h2 : ¬ j.val < j.castSucc.val := Nat.lt_irrefl _
            rw [if_pos h1, if_neg h2, if_pos rfl, zero_add]
          · have hgt : k'.val < j.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
              (fun h => heq (Fin.ext h.symm))
            have h1 : ¬ j.val < k'.succ.val := by simp; omega
            have h2 : ¬ j.val < k'.castSucc.val := hlt
            rw [if_neg h1, if_neg h2, if_neg heq, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      have hd_step : d k'.succ - d k'.castSucc =
          φ (v k'.succ.succ) - 2 * φ (v k'.succ.castSucc) + φ (v k'.castSucc.castSucc) := by
        have hmid : k'.castSucc.succ = k'.succ.castSucc := Fin.ext (by simp)
        dsimp only [d]; rw [hmid]; ring
      linarith
  have hreorg :
      (∑ k : Fin (n + 1), d k * S k) =
      d 0 * (∑ k : Fin (n + 1), S k) +
      ∑ j : Fin n,
        (φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc)) *
        (∑ k : Fin (n + 1), if j.val < k.val then S k else 0) := by
    have hstep1 : (∑ k : Fin (n + 1), d k * S k) =
        ∑ k : Fin (n + 1), (d 0 * S k +
          ∑ j : Fin n, if j.val < k.val then
            (φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc)) * S k else 0) := by
      apply Finset.sum_congr rfl; intro k _
      rw [htelesc k, add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [hstep1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> ring
  have hd0 : d 0 = φ (v ⟨1, by omega⟩) - φ (v 0) := rfl
  change φ (v 0) + ∑ k : Fin (n + 1), d k * S k =
    φ (v 0) + (φ (v ⟨1, by omega⟩) - φ (v 0)) * (∑ k : Fin (n + 1), S k) +
    ∑ j : Fin n,
      (φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc)) *
      (∑ k : Fin (n + 1), if j.val < k.val then S k else 0)
  rw [hreorg, hd0]
  ring

/-- **Second-Order Stochastic Dominance (SOSD / Rothschild–Stiglitz Convex Order):**
If `p₁` and `p₂` share the same first-order survival sum (same mean on a uniform grid) and `p₂`
has uniformly heavier upper-integrated survival tails (`p₂` is a mean-preserving spread of `p₁`),
then for EVERY discrete-convex functional `φ` (`φ(v_{j+2}) - 2φ(v_{j+1}) + φ(v_j) ≥ 0`),
`E_{p₁}[φ(v)] ≤ E_{p₂}[φ(v)]`. -/
theorem sosdConvexFunctionalDominance (n : ℕ) (v p₁ p₂ : Fin (n + 2) → ℝ) (φ : ℝ → ℝ)
    (hp₁ : ∑ k, p₁ k = 1) (hp₂ : ∑ k, p₂ k = 1)
    (hmean : (∑ k : Fin (n + 1), (1 - cdfFin p₁ k.castSucc)) =
             ∑ k : Fin (n + 1), (1 - cdfFin p₂ k.castSucc))
    (hconv : ∀ j : Fin n,
      0 ≤ φ (v j.succ.succ) - 2 * φ (v j.succ.castSucc) + φ (v j.castSucc.castSucc))
    (hsosd : ∀ j : Fin n,
      (∑ k : Fin (n + 1), if j.val < k.val then 1 - cdfFin p₁ k.castSucc else 0) ≤
      (∑ k : Fin (n + 1), if j.val < k.val then 1 - cdfFin p₂ k.castSucc else 0)) :
    (∑ k : Fin (n + 2), p₁ k * φ (v k)) ≤ ∑ k : Fin (n + 2), p₂ k * φ (v k) := by
  rw [doubleLayerCakeIdentity n v p₁ φ hp₁, doubleLayerCakeIdentity n v p₂ φ hp₂, hmean]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_left (hsosd j) (hconv j)

/-- **Mean-Collapse Impossibility on Graded Semantic Predicates (Threshold, Convex, & Gödel Min):**
Two graded distributions `p₁ = δ_{1/2}` and `p₂ = (1/2)δ₀ + (1/2)δ₁` on `{0, 1/2, 1}` have
identical mean `1/2`, yet diverge strictly on:
1. Threshold query `G ≥ 3/4`: `0` vs `1/2`,
2. Convex functional `G²`: `1/4` vs `1/2`,
3. Piecewise-linear Gödel conjunction `min(G, 1/2)`: `1/2` vs `1/4`. -/
theorem gradedPredicateMeanCollapseSeparates :
    let v : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let p₁ : Fin 3 → ℝ := ![0, 1, 0]
    let p₂ : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    ((∑ k, p₁ k * v k) = 1 / 2 ∧ (∑ k, p₂ k * v k) = 1 / 2) ∧
    (eventProb p₁ (fun k => (3 / 4 : ℝ) ≤ v k) = 0 ∧
     eventProb p₂ (fun k => (3 / 4 : ℝ) ≤ v k) = 1 / 2) ∧
    ((∑ k, p₁ k * (v k) ^ 2) = 1 / 4 ∧ (∑ k, p₂ k * (v k) ^ 2) = 1 / 2) ∧
    ((∑ k, p₁ k * min (v k) (1 / 2)) = 1 / 2 ∧ (∑ k, p₂ k * min (v k) (1 / 2)) = 1 / 4) := by
  intro v p₁ p₂
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [v, p₁, Fin.sum_univ_three]
  · simp [v, p₂, Fin.sum_univ_three]
  · unfold eventProb; simp [v, p₁, Fin.sum_univ_three]; norm_num
  · unfold eventProb; simp [v, p₂, Fin.sum_univ_three]; norm_num
  · simp [v, p₁, Fin.sum_univ_three]; norm_num
  · simp [v, p₂, Fin.sum_univ_three]
  · simp [v, p₁, Fin.sum_univ_three]
  · simp [v, p₂, Fin.sum_univ_three]; norm_num

end GradedPredicates

/-! ## 4. Unified End-to-End Bound Across Gaps #1 + #2 + #3 -/

section UnifiedGap123

/-- **Unified End-to-End Bound Across Gaps #1 + #2 + #3:**
Combines:
- **Gap #2** (omitted-passage tail mass `εOmit` between full corpus and closed subset `S`),
- **Gap #3** (uncertain-compilation disagreement mass `disagreementMass Π eval p₀`, vanishing to
  `0` whenever `Δ(p, p₀) ∩ Γ = ∅`), and
- **Gap #1** (dependent-chain Brier proportionality error across `n` local judgment steps)
into one additive exact guarantee on every output event `o : O`. -/
theorem unifiedGap123EndToEndBound
    {P : Type} [Fintype P]
    (M Z : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (p : ∀ i, ChainPrefix M i → M i → ℝ)
    (α : ∀ i, ChainPrefix M i → Z i)
    (h : ∀ i, Z i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hh_nn : ∀ i z x, 0 ≤ h i z x) (hh_sum : ∀ i z, ∑ x, h i z x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O]
    (eval : P → ChainPrefix M n → O) (p₀ : P)
    (πPW : P × ChainPrefix M n → ℝ) (hπ_nn : ∀ px, 0 ≤ πPW px)
    (hπ_marg : worldMarginal πPW = chainLaw M p n)
    (pFull : O → ℝ) (εOmit : ℝ) (o : O)
    (hGap2 : |pFull o - push (fun px : P × ChainPrefix M n => eval px.1 px.2) πPW o| ≤ εOmit) :
    let phat : ∀ i, ChainPrefix M i → M i → ℝ := fun i hist => h i (α i hist)
    |pFull o - push (eval p₀) (chainLaw M phat n) o| ≤
      εOmit + disagreementMass πPW eval p₀ +
      min 1 ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        Real.sqrt ((Fintype.card (M i) : ℝ) *
          (envFloor (chainLaw M p i) (α i) (p i) +
           modelError (chainLaw M p i) (α i) (p i) (h i)))) := by
  intro phat
  have hπ_sum : ∑ px : P × ChainPrefix M n, πPW px = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ x : ChainPrefix M n, (∑ pr : P, πPW (pr, x)) = chainLaw M p n x := fun x => by
      change worldMarginal πPW x = chainLaw M p n x; rw [hπ_marg]
    simp_rw [hinner]
    exact chainLaw_sum M p hp_sum n
  have hpush_sum : ∀ {A : Type} [Fintype A] (f : A → O) (Q : A → ℝ),
      (∑ x, Q x = 1) → ∑ o', push f Q o' = 1 := by
    intro A _ f Q hQ
    unfold push; rw [Finset.sum_comm]
    have hpt : ∀ x, (∑ o' : O, if f x = o' then Q x else 0) = Q x := by
      intro x
      have hswap : ∀ o' : O, (if f x = o' then Q x else 0) = if o' = f x then Q x else 0 :=
        fun o' => by simp [eq_comm]
      simp_rw [hswap, Finset.sum_ite_eq', Finset.mem_univ]; simp
    simp_rw [hpt]; exact hQ
  have hcomp_pt :
      |push (fun px : P × ChainPrefix M n => eval px.1 px.2) πPW o -
       push (eval p₀) (chainLaw M p n) o| ≤ disagreementMass πPW eval p₀ := by
    have hS1 := hpush_sum (fun px : P × ChainPrefix M n => eval px.1 px.2) πPW hπ_sum
    have hS2 := hpush_sum (eval p₀) (worldMarginal πPW) (by rw [hπ_marg]; exact chainLaw_sum M p hp_sum n)
    have hev := abs_event_diff_le_tvDist
      (push (fun px : P × ChainPrefix M n => eval px.1 px.2) πPW)
      (push (eval p₀) (worldMarginal πPW)) hS1 hS2 (fun o' => o' = o)
    have htv := compilationDisagreementTVBound πPW hπ_nn eval p₀
    rw [hπ_marg] at hev htv
    simpa using hev.trans htv
  have hGap12 := endToEndCorpusToAnswerBound M Z p α h hp_nn hp_sum hh_nn hh_sum n (eval p₀)
    pFull (εOmit + disagreementMass πPW eval p₀) o
    (by
      have htri := abs_sub_le (pFull o)
        (push (fun px : P × ChainPrefix M n => eval px.1 px.2) πPW o)
        (push (eval p₀) (chainLaw M p n) o)
      linarith)
  exact hGap12

/-- **Unified Paired Decisiveness Certificate (No Heuristic Cutoff):**
Whenever every output probability error `|pFull o - pHat o|` is certified within `εTotal`,
any candidate `aStar` whose paired margin `pHat aStar - pHat b` exceeds `2 * εTotal` against
every rival `b ≠ aStar` is guaranteed strictly optimal on the true, full, uncompiled corpus. -/
theorem unifiedPairedDecisivenessCertificate {O : Type}
    (pFull pHat : O → ℝ) (εTotal : ℝ)
    (hbound : ∀ o, |pFull o - pHat o| ≤ εTotal)
    (aStar : O) (hmargin : ∀ b, b ≠ aStar → 2 * εTotal < pHat aStar - pHat b) :
    ∀ b, b ≠ aStar → pFull b < pFull aStar := by
  intro b hne
  have ha := (abs_le.mp (hbound aStar)).1
  have hb := (abs_le.mp (hbound b)).2
  have hm := hmargin b hne
  linarith

end UnifiedGap123

end S1
