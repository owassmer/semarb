import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import S1.CanonicalRealization

/-!
# Positive Effect Resolutions, Strict Proper Scoring, Seidenfeld Impossibility, and Named Credal Composition

Formalizes the mathematical laws governing MECE organization of continuous semantic meaning:
1. Positive effect-algebra resolutions of the identity (`∑ m, e m ω = 1`, `0 ≤ e m ω`)
   and their exact classical Naimark/Markov dilation to sharp partitions on `Ω × [0, 1)`.
2. Strict Brier propriety and the strict Brier & Blackwell penalties of premature sharp
   (binary / argmax) collapse on interior semantic distributions.
3. Sum-vs-product obstruction: why overlapping labels destroy unique Bayes targets and why
   flattening orthogonal product attributes into a 1-of-K simplex collapses distinct world states.
4. Full Seidenfeld–Schervish–Kadane (2012) impossibility theorem: under any continuous
   strictly proper scoring rule on precise probabilities, every imprecise credal report is
   strictly statewise dominated by a single precise probability — proving why System One
   atomic heads belong on a precise simplex over orthogonal epistemic atoms (`Δ(V₅)`).
5. Liell-Cock–Staton (2024–2026) named-source vs. anonymous credal composition tightness.
-/

namespace S1
open Finset

/-! ## 1. Positive Effect Resolutions & Classical Naimark/Markov Dilation -/

section EffectResolutions

/-- A positive effect-algebra resolution of the identity (MECE partition of unity)
over finite outcome labels `M` on state space `Ω`. -/
structure EffectResolution (M Ω : Type*) [Fintype M] where
  effect : M → Ω → ℝ
  nonneg : ∀ m ω, 0 ≤ effect m ω
  sum_one : ∀ ω, ∑ m, effect m ω = 1

/-- Sharp (crisp 0/1 idempotent) partition: the classical special case forcing binary collapse. -/
def EffectResolution.IsSharp {M Ω : Type*} [Fintype M] (E : EffectResolution M Ω) : Prop :=
  ∀ m ω, E.effect m ω = 0 ∨ E.effect m ω = 1

/-- Cumulative threshold function used to dilate an effect resolution into a crisp partition. -/
def cumEffect {n : ℕ} {Ω : Type*} (E : EffectResolution (Fin n) Ω) (ω : Ω) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then E.effect i ω else 0

/-- Crisp half-open cell in the dilated ancilla space `Ω × [0, 1)`. -/
def dilatedCell {n : ℕ} {Ω : Type*} (E : EffectResolution (Fin n) Ω)
    (i : Fin n) (ω : Ω) (u : ℝ) : Prop :=
  cumEffect E ω i.val ≤ u ∧ u < cumEffect E ω (i.val + 1)

lemma cumEffect_zero {n : ℕ} {Ω : Type*} (E : EffectResolution (Fin n) Ω) (ω : Ω) :
    cumEffect E ω 0 = 0 := by
  simp [cumEffect]

lemma cumEffect_top {n : ℕ} {Ω : Type*} (E : EffectResolution (Fin n) Ω) (ω : Ω) :
    cumEffect E ω n = 1 := by
  unfold cumEffect
  have h : ∀ i : Fin n, (if i.val < n then E.effect i ω else 0) = E.effect i ω :=
    fun i => if_pos i.isLt
  simp_rw [h]
  exact E.sum_one ω

lemma cumEffect_succ {n : ℕ} {Ω : Type*} (E : EffectResolution (Fin n) Ω) (ω : Ω) (i : Fin n) :
    cumEffect E ω (i.val + 1) = cumEffect E ω i.val + E.effect i ω := by
  unfold cumEffect
  have h : ∀ j : Fin n,
      (if j.val < i.val + 1 then E.effect j ω else 0) =
      (if j.val < i.val then E.effect j ω else 0) + (if j = i then E.effect j ω else 0) := by
    intro j
    by_cases hlt : j.val < i.val
    · have hne : j ≠ i := fun heq => Nat.lt_irrefl _ (heq ▸ hlt)
      have hlt1 : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hne, hlt1]
    · by_cases heq : j = i
      · subst heq; simp [Nat.lt_succ_self]
      · have hgt : ¬ j.val < i.val + 1 := by
          intro h1
          have hle : j.val ≤ i.val := Nat.lt_succ_iff.mp h1
          have heqv : j.val = i.val := le_antisymm hle (Nat.not_lt.mp hlt)
          exact heq (Fin.ext heqv)
        simp [hlt, heq, hgt]
  simp_rw [h, Finset.sum_add_distrib]
  simp

lemma cumEffect_mono {n : ℕ} {Ω : Type*} (E : EffectResolution (Fin n) Ω) (ω : Ω)
    {a b : ℕ} (hab : a ≤ b) : cumEffect E ω a ≤ cumEffect E ω b := by
  unfold cumEffect
  apply Finset.sum_le_sum; intro i _
  by_cases ha : i.val < a
  · have hb : i.val < b := lt_of_lt_of_le ha hab
    simp [ha, hb]
  · by_cases hb : i.val < b
    · simp [ha, hb, E.nonneg i ω]
    · simp [ha, hb]

/-- Classical Naimark/Markov Dilation Theorem: every finite positive effect resolution
dilates to a mutually exclusive, collectively exhaustive crisp partition of `Ω × [0, 1)`
whose interval widths recover `E.effect i ω` identically. -/
theorem naimarkMarkovDilation {n : ℕ} {Ω : Type*} (E : EffectResolution (Fin n) Ω) (ω : Ω) :
    (∀ i j u, i ≠ j → ¬ (dilatedCell E i ω u ∧ dilatedCell E j ω u)) ∧
    (∀ u, 0 ≤ u → u < 1 → ∃ i : Fin n, dilatedCell E i ω u) ∧
    (∀ i : Fin n, cumEffect E ω (i.val + 1) - cumEffect E ω i.val = E.effect i ω) := by
  refine ⟨?_, ?_, fun i => by rw [cumEffect_succ]; ring⟩
  · intro i j u hne ⟨hi, hj⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : cumEffect E ω (i.val + 1) ≤ cumEffect E ω j.val :=
        cumEffect_mono E ω (Nat.succ_le_of_lt hlt)
      linarith [hi.2, hj.1]
    · have hle : cumEffect E ω (j.val + 1) ≤ cumEffect E ω i.val :=
        cumEffect_mono E ω (Nat.succ_le_of_lt hgt)
      linarith [hj.2, hi.1]
  · intro u hu0 hu1
    have hex : ∃ k : ℕ, k ≤ n ∧ u < cumEffect E ω k := ⟨n, le_rfl, by rw [cumEffect_top]; exact hu1⟩
    classical
    let k := Nat.find hex
    have hk : k ≤ n ∧ u < cumEffect E ω k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      have := hk.2
      rw [hk0, cumEffect_zero] at this
      linarith
    have hk_pred_lt : k - 1 < n := by omega
    have hk_pred_le : cumEffect E ω (k - 1) ≤ u := by
      have hmin := Nat.find_min hex (m := k - 1) (by omega)
      push_neg at hmin
      exact hmin (by omega)
    refine ⟨⟨k - 1, hk_pred_lt⟩, hk_pred_le, ?_⟩
    have hsucc : (k - 1) + 1 = k := by omega
    simpa [hsucc] using hk.2

end EffectResolutions

/-! ## 2. Strict Brier Propriety & Strict Penalties of Sharp Collapse -/

section ProperScoringAndCollapse

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Indicator (Dirac vertex) distribution on `M`. -/
def diracVertex (r : M) : M → ℝ := fun m => if m = r then 1 else 0

/-- Expected Brier loss of forecast `q` under true outcome distribution `p`. -/
def expectedBrier (p q : M → ℝ) : ℝ :=
  ∑ y, p y * ∑ m, (q m - diracVertex y m) ^ 2

/-- Exact Brier score identity (strict propriety): for any normalized distribution `p`,
excess expected Brier loss of `q` over `p` equals `∑ m, (p m - q m)² ≥ 0`,
vanishing if and only if `q = p`. -/
theorem brierStrictPropriety (p q : M → ℝ) (hp_sum : ∑ m, p m = 1) :
    expectedBrier p q - expectedBrier p p = brierDiv p q ∧
    0 ≤ expectedBrier p q - expectedBrier p p ∧
    (expectedBrier p q = expectedBrier p p ↔ q = p) := by
  have hexpand : ∀ r : M → ℝ,
      expectedBrier p r = (∑ m, r m ^ 2) - 2 * (∑ m, p m * r m) + 1 := by
    intro r
    unfold expectedBrier diracVertex
    have hinner : ∀ y : M,
        (∑ m, (r m - (if m = y then 1 else 0)) ^ 2) =
        (∑ m, r m ^ 2) - 2 * r y + 1 := by
      intro y
      have hterm : ∀ m : M,
          (r m - (if m = y then 1 else 0)) ^ 2 =
          r m ^ 2 - (if m = y then 2 * r m else 0) + (if m = y then 1 else 0) := by
        intro m; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
               Finset.mem_univ]
      simp
    simp_rw [hinner, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
             ← Finset.sum_mul, hp_sum, one_mul]
    have h2 : (∑ y, p y * (2 * r y)) = 2 * ∑ m, p m * r m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; ring
    linarith
  have hdiff : expectedBrier p q - expectedBrier p p = brierDiv p q := by
    rw [hexpand q, hexpand p]
    unfold brierDiv
    have hp2 : (∑ m, p m * p m) = ∑ m, p m ^ 2 :=
      Finset.sum_congr rfl fun m _ => (sq (p m)).symm
    have hsq : ∑ m, (p m - q m) ^ 2 =
        (∑ m, p m ^ 2) - 2 * (∑ m, p m * q m) + (∑ m, q m ^ 2) := by
      have hterm : ∀ m, (p m - q m) ^ 2 = p m ^ 2 - 2 * (p m * q m) + q m ^ 2 := fun m => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hnn : 0 ≤ brierDiv p q := Finset.sum_nonneg fun m _ => sq_nonneg _
  refine ⟨hdiff, hdiff ▸ hnn, ?_⟩
  constructor
  · intro heq
    have hz : ∑ m, (p m - q m) ^ 2 = 0 := by unfold brierDiv at hdiff; linarith
    funext m
    have hm := zeroSlice (fun m' => (p m' - q m') ^ 2) (fun m' => sq_nonneg _) hz m
    have hsub : p m - q m = 0 := sq_eq_zero_iff.mp hm
    linarith
  · rintro rfl; rfl

/-- Premature binary / argmax collapse strictly worsens expected Brier loss on *every*
interior semantic distribution (`∀ m, p m < 1`). -/
theorem sharpCollapseStrictBrierPenalty (p : M → ℝ)
    (hp_sum : ∑ m, p m = 1) (hinterior : ∀ m, p m < 1) (r : M) :
    expectedBrier p p < expectedBrier p (diracVertex r) := by
  have hprop := (brierStrictPropriety p (diracVertex r) hp_sum).1
  have hpos : 0 < brierDiv p (diracVertex r) := by
    unfold brierDiv
    have hr : 0 < (p r - diracVertex r r) ^ 2 := by
      simp only [diracVertex, ↓reduceIte]
      exact sq_pos_of_ne_zero (by linarith [hinterior r])
    exact lt_of_lt_of_le hr (Finset.single_le_sum
      (f := fun m => (p m - diracVertex r m) ^ 2) (fun m _ => sq_nonneg _) (Finset.mem_univ r))
  linarith

/-- Sharp argmax collapse strictly loses Blackwell informativeness: two interior distributions
`(0.9, 0.1)` and `(0.55, 0.45)` share identical argmax `true`, yet under asymmetric costs
(`false-positive = 3`, `false-negative = 1`) their Bayes-optimal actions differ, so any
argmax rounding strictly raises expected risk by `0.4`. -/
theorem sharpCollapseLosesBlackwell :
    let loss : Bool → Bool → ℝ := fun y a =>
      match y, a with
      | true, true => 0
      | false, false => 0
      | true, false => 1
      | false, true => 3
    let p₁ : Bool → ℝ := fun y => if y then 9 / 10 else 1 / 10
    let p₂ : Bool → ℝ := fun y => if y then 11 / 20 else 9 / 20
    let expCost (p : Bool → ℝ) (a : Bool) : ℝ := ∑ y, p y * loss y a
    -- Both worlds have argmax `true`
    (p₁ true > p₁ false ∧ p₂ true > p₂ false) ∧
    -- Optimal full-distribution risk beats argmax-collapsed risk strictly
    ((expCost p₁ true + expCost p₂ false) / 2 < (expCost p₁ true + expCost p₂ true) / 2) := by
  simp [Fintype.sum_bool]
  norm_num

end ProperScoringAndCollapse

/-! ## 3. Sum-vs-Product Obstruction (Invalid Overlapping MECE) -/

section SumVsProduct

/-- Two distinct labels overlapping at a state yield strictly incompatible deterministic Brier
targets (`brierDiv (δ m₁) (δ m₂) = 2 > 0`), eliminating any zero-loss point optimum. -/
theorem overlapDestroysUniqueTarget {M : Type} [Fintype M] [DecidableEq M]
    {m₁ m₂ : M} (hne : m₁ ≠ m₂) :
    brierDiv (diracVertex m₁) (diracVertex m₂) = 2 := by
  unfold brierDiv diracVertex
  have hterm : ∀ m : M,
      ((if m = m₁ then (1 : ℝ) else 0) - (if m = m₂ then 1 else 0)) ^ 2 =
      (if m = m₁ then 1 else 0) + (if m = m₂ then 1 else 0) := by
    intro m
    by_cases h1 : m = m₁
    · subst h1; simp [hne]
    · by_cases h2 : m = m₂
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  norm_num

/-- Flattening two orthogonal co-occurring Boolean properties into a 1-of-2 simplex collapses
"both properties hold deterministically" `(1, 1)` onto the exact same simplex point `(1/2, 1/2)`
as "50/50 uncertain which single property holds" `(1/2, 1/2)` — proving a product type cannot
faithfully live inside a sum simplex. -/
theorem productCannotEmbedInSum :
    let normalize : ℝ × ℝ → ℝ × ℝ := fun (a, b) => (a / (a + b), b / (a + b))
    Fintype.card Bool < Fintype.card (Bool × Bool) ∧
    ((1 : ℝ), (1 : ℝ)) ≠ (1 / 2, 1 / 2) ∧
    normalize (1, 1) = normalize (1 / 2, 1 / 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℝ) = 1 / 2 := congrArg Prod.fst h
    norm_num at h1
  · ext <;> norm_num

end SumVsProduct

/-! ## 4. Full Seidenfeld–Schervish–Kadane (2012) Impossibility Theorem -/

section SeidenfeldImpossibility

/-- Clamp any real number into `[0, 1]`. -/
def clampUnit (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le (by norm_num) (min_le_left 1 x)⟩

lemma continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  exact Continuous.subtype_mk
    (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampUnit_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = ⟨x, hx⟩ := by
  ext
  simp [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

/-- **Seidenfeld–Schervish–Kadane (2012) No-Go Theorem (Statewise Strict Dominance):**
Let `S : R → Bool → ℝ` be *any* real-valued scoring rule on a report space `R` containing
precise probabilities `p ∈ [0, 1]` such that:
1. `p ↦ S (precise p) b` is continuous on `[0, 1]` for both `b ∈ {true, false}`, and
2. `S` is strictly proper on precise probabilities (`∀ p r, r ≠ precise p → E_p[S(p)] > E_p[S(r)]`).

Then **every** non-precise (imprecise / credal) report `K ∈ R` is **strictly statewise dominated**
in *both* outcomes (`true` and `false`) by a single precise probability `q ∈ [0, 1]`.

Architectural consequence for System One: a single-pass neural head trained under a continuous
real-valued scoring loss cannot truthfully emit raw credal sets; instead, epistemic states
(`O, V, K, G`) must be orthogonal positive atoms of a precise simplex `Δ(V₅)`, with credal
sets generated algebraically downstream. -/
theorem seidenfeldNoGoStatewiseDominance {R : Type*}
    (precise : Set.Icc (0 : ℝ) 1 → R) (S : R → Bool → ℝ)
    (hcont_t : Continuous (fun p => S (precise p) true))
    (hcont_f : Continuous (fun p => S (precise p) false))
    (hstrict : ∀ (p : Set.Icc (0 : ℝ) 1) (r : R), r ≠ precise p →
      (p : ℝ) * S (precise p) true + (1 - (p : ℝ)) * S (precise p) false >
      (p : ℝ) * S r true + (1 - (p : ℝ)) * S r false)
    (K : R) (himprecise : ∀ p : Set.Icc (0 : ℝ) 1, K ≠ precise p) :
    ∃ q : Set.Icc (0 : ℝ) 1,
      S (precise q) true > S K true ∧ S (precise q) false > S K false := by
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let slope : ℝ → ℝ := fun x => S (precise (clampUnit x)) true - S (precise (clampUnit x)) false
  let mK : ℝ := S K true - S K false
  have hslope_cont : Continuous slope :=
    (hcont_t.comp continuous_clampUnit).sub (hcont_f.comp continuous_clampUnit)
  have hslope_at : ∀ p : Set.Icc (0 : ℝ) 1, slope (p : ℝ) = S (precise p) true - S (precise p) false := by
    intro p; simp only [slope, clampUnit_of_mem p.2]
  by_cases hlow : mK ≤ slope 0
  · refine ⟨p0, ?_, ?_⟩
    · have h0 := hstrict p0 K (himprecise p0)
      have hs0 : slope 0 = S (precise p0) true - S (precise p0) false := hslope_at p0
      change (0 : ℝ) * S (precise p0) true + (1 - 0) * S (precise p0) false >
             (0 : ℝ) * S K true + (1 - 0) * S K false at h0
      dsimp only [mK] at hlow
      linarith
    · have h0 := hstrict p0 K (himprecise p0)
      change (0 : ℝ) * S (precise p0) true + (1 - 0) * S (precise p0) false >
             (0 : ℝ) * S K true + (1 - 0) * S K false at h0
      linarith
  · by_cases hhigh : slope 1 ≤ mK
    · refine ⟨p1, ?_, ?_⟩
      · have h1 := hstrict p1 K (himprecise p1)
        change (1 : ℝ) * S (precise p1) true + (1 - 1) * S (precise p1) false >
               (1 : ℝ) * S K true + (1 - 1) * S K false at h1
        linarith
      · have h1 := hstrict p1 K (himprecise p1)
        have hs1 : slope 1 = S (precise p1) true - S (precise p1) false := hslope_at p1
        change (1 : ℝ) * S (precise p1) true + (1 - 1) * S (precise p1) false >
               (1 : ℝ) * S K true + (1 - 1) * S K false at h1
        dsimp only [mK] at hhigh
        linarith
    · have hmem : mK ∈ Set.Icc (slope 0) (slope 1) := ⟨le_of_not_ge hlow, le_of_not_ge hhigh⟩
      obtain ⟨x, hx, hmx⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        hslope_cont.continuousOn hmem
      let q : Set.Icc (0 : ℝ) 1 := ⟨x, hx⟩
      have hsq : S (precise q) true - S (precise q) false = S K true - S K false :=
        (hslope_at q).symm.trans hmx
      have hq := hstrict q K (himprecise q)
      have hdiff_eq : S (precise q) true - S K true = S (precise q) false - S K false := by linarith
      have hd_pos : 0 < S (precise q) true - S K true := by
        have hlin : (q : ℝ) * (S (precise q) true - S K true) +
            (1 - (q : ℝ)) * (S (precise q) false - S K false) > 0 := by linarith
        rw [← hdiff_eq] at hlin
        linarith
      exact ⟨q, by linarith, by linarith⟩

end SeidenfeldImpossibility

/-! ## 5. Liell-Cock–Staton Named-Source vs. Anonymous Credal Composition -/

section NamedCredalComposition

/-- Named-source vs. anonymous credal composition on `X ∧ ¬X` with marginal `P(X = true) = 1/2`:
- Named-source composition preserves shared leaf identity, yielding exact `P(X ∧ ¬X) = 0`.
- Anonymous composition forgets shared identity across the two occurrences, admitting feasible
  couplings attaining both `0` and `1/2`, strictly inflating the credal interval from `{0}` to `[0, 1/2]`. -/
theorem namedCredalStrictlyTighterThanAnonymous :
    let eval (x y : Bool) : Bool := x && !y
    -- Named-source: for *every* distribution on X, P(X && !X = true) = 0
    (∀ p : Bool → ℝ, (∑ x : Bool, if eval x x then p x else 0) = 0) ∧
    -- Anonymous: there exist two valid couplings with identical (1/2, 1/2) marginals
    -- attaining P(x && !y = true) = 0 and P(x && !y = true) = 1/2 respectively
    (∃ π₀ π₁ : Bool → Bool → ℝ,
      (∀ x y, 0 ≤ π₀ x y) ∧ (∀ x, ∑ y, π₀ x y = 1 / 2) ∧ (∀ y, ∑ x, π₀ x y = 1 / 2) ∧
      (∑ x, ∑ y, if eval x y then π₀ x y else 0) = 0 ∧
      (∀ x y, 0 ≤ π₁ x y) ∧ (∀ x, ∑ y, π₁ x y = 1 / 2) ∧ (∀ y, ∑ x, π₁ x y = 1 / 2) ∧
      (∑ x, ∑ y, if eval x y then π₁ x y else 0) = 1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro p; simp [Fintype.sum_bool]
  · refine ⟨fun x y => if x = y then 1 / 2 else 0,
            fun x y => if x ≠ y then 1 / 2 else 0, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y; dsimp; split_ifs <;> norm_num
    · intro x; cases x <;> simp [Fintype.sum_bool]
    · intro y; cases y <;> simp [Fintype.sum_bool]
    · simp [Fintype.sum_bool]
    · intro x y; dsimp; split_ifs <;> norm_num
    · intro x; cases x <;> simp [Fintype.sum_bool]
    · intro y; cases y <;> simp [Fintype.sum_bool]
    · simp [Fintype.sum_bool]

end NamedCredalComposition

end S1
