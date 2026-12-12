import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Mixed binary and graded one-shot floored rank products

This module establishes exact primal–dual affine envelopes for the **nominal** mixed
binary/graded top-`k` rank-product payout with a **single final grid floor**:

  `flooredTopK k M yB yG = ⌊topKProd k (yB, yG) * M⌋ / M`

over `yB : Fin nB → ℚ` strictly binary (`yB i ∈ {0, 1}`) and `yG : Fin nG → ℚ` graded
(`yG i ∈ [0, 1]`), with positive grid resolution `M : ℕ` (`δ = 1 / M`, floor applied *only*
after the final product, never per leg).

**Scope boundary:** All results apply strictly to this nominal product payoff on the declared
mixed box `{0, 1}^nB × [0, 1]^nG`. They make no claim about publisher rulebook applicability,
discretionary Fair Price overrides, component amendments, or collateral release timing.

Two exact certificate families are proved:

1. **Upper concave envelope (superhedge):** `topKProd` is a finite maximum of multi-affine
   products on `[0, 1]^ι`. We prove that any affine majorant valid on binary corners `{0, 1}^ι`
   majorizes the *unfloored* `topKProd` on all of `[0, 1]^ι`, hence majorizes `flooredTopK`
   pointwise (`flooredTopK ≤ topKProd`), with exact equality `flooredTopK = topKProd` on every
   binary corner (since `0` and `1` lie on the `1 / M` grid). An `O(n log n)` sorted closed-form
   intercept discharges the binary-corner check without subset enumeration.

2. **Lower convex envelope (pure-`ℚ` rational-polynomial subhedge certificate):**
   For nonnegative descending weights `wB, wG`, a finite rational certificate checks:
   - the `h = 0` / `rB ≥ k` (and all-ones) bound `b + ∑ wB + ∑ wG ≤ 1`,
   - every insufficient-graded (`rB + nG < k`, `topKProd = 0`) bound `b + W^B_{rB} + ∑ wG ≤ 0`
     (covering the all-binary `nG = 0` case directly), and
   - for every `rB < k` with `k - rB ≤ nG`, every `rG < k - rB` (`h = k - rB - rG ≥ 1`), and
     every grid bin `j < M`: **explicit nonnegativity `0 ≤ A`** (`A = j/M - W^B_{rB} - W^G_{rG} - b`)
     *before* the `h`-th power inequality `((j + 1)/M) * (S^G_{rG})^h ≤ A^h`.
   This finite rational check implies `b + ∑ wB yB + ∑ wG yG ≤ flooredTopK k M yB yG` for
   *every* mixed assignment, proved via Chebyshev rearrangement, Abel summation by parts, and
   Jensen's inequality on `exp`, with zero irrational roots inside the rational checker.

Concrete controls verify: failure when `0 ≤ A` is omitted before an even power `h = 2`, exact
all-binary `h = 0` tightness, exact grid edges vs. strict sub-edge drop, one-shot final floor
vs. per-leg floor, and strict mixed binary+graded tightening over pure graded bounds.
-/

set_option autoImplicit false

namespace SemArb.World.MixedRankProduct

open scoped BigOperators

/-! ## 1. Mixed box domain, `topKProd`, and one-shot final floor `flooredTopK` -/

/-- Binary assignment on `Fin nB`: every coordinate is `0` or `1`. -/
def IsBinary {n : ℕ} (y : Fin n → ℚ) : Prop :=
  ∀ i, y i = 0 ∨ y i = 1

/-- Graded assignment on `[0, 1]`: every coordinate lies in `[0, 1]`. -/
def IsGraded {ι : Type*} (y : ι → ℚ) : Prop :=
  ∀ i, 0 ≤ y i ∧ y i ≤ 1

private theorem sum_sdiff_add_sum_inter {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s t : Finset α) (f : α → β) :
    (∑ i ∈ s \ t, f i) + ∑ i ∈ s ∩ t, f i = ∑ i ∈ s, f i := by
  have hdisj : Disjoint (s \ t) (s ∩ t) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]

private theorem prod_le_one_of_unit {ι : Type*} [DecidableEq ι]
    (A : Finset ι) {y : ι → ℚ} (hnn : ∀ i ∈ A, 0 ≤ y i) (hle : ∀ i ∈ A, y i ≤ 1) :
    (∏ i ∈ A, y i) ≤ 1 := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ y a := hnn a (Finset.mem_insert_self a s)
      have ha1 : y a ≤ 1 := hle a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, y i :=
        Finset.prod_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi)
      have hs1 : (∏ i ∈ s, y i) ≤ 1 :=
        ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
           (fun i hi => hle i (Finset.mem_insert_of_mem hi))
      nlinarith

theorem IsBinary.toGraded {n : ℕ} {y : Fin n → ℚ} (h : IsBinary y) : IsGraded y := by
  intro i
  rcases h i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Combined mixed assignment over `Fin nB ⊕ Fin nG`. -/
def mix {nB nG : ℕ} (yB : Fin nB → ℚ) (yG : Fin nG → ℚ) : Fin nB ⊕ Fin nG → ℚ :=
  Sum.elim yB yG

theorem mix_isGraded {nB nG : ℕ} {yB : Fin nB → ℚ} {yG : Fin nG → ℚ}
    (hB : IsBinary yB) (hG : IsGraded yG) : IsGraded (mix yB yG) := by
  intro x
  cases x with
  | inl i => exact hB.toGraded i
  | inr j => exact hG j

/-- Product of the `k` largest coordinates on `[0, 1]^ι`, defined canonically as the supremum
of `∏ i ∈ A, y i` over all `k`-element subsets `A ⊆ univ`. -/
def topKProd {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (y : ι → ℚ) : ℚ :=
  if h : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty then
    (Finset.univ.powersetCard k).sup' h (fun A => ∏ i ∈ A, y i)
  else
    0

/-- One-shot final grid floor with grid step `1 / M` (`0 < M`), applied *only* after computing
the final rank product (never per leg). -/
def flooredTopK {ι : Type*} [Fintype ι] [DecidableEq ι] (k M : ℕ) (y : ι → ℚ) : ℚ :=
  (⌊topKProd k y * (M : ℚ)⌋ : ℚ) / (M : ℚ)

theorem prod_le_topKProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {A : Finset ι} (hcard : A.card = k) (y : ι → ℚ) :
    (∏ i ∈ A, y i) ≤ topKProd k y := by
  have hmem : A ∈ (Finset.univ.powersetCard k : Finset (Finset ι)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hcard⟩
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty := ⟨A, hmem⟩
  unfold topKProd
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun S => ∏ i ∈ S, y i) hmem

theorem topKProd_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (y : ι → ℚ) (u : ℚ) :
    topKProd k y ≤ u ↔ ∀ A : Finset ι, A.card = k → (∏ i ∈ A, y i) ≤ u := by
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using hk)
  have hmem0 : A₀ ∈ (Finset.univ.powersetCard k : Finset (Finset ι)) :=
    Finset.mem_powersetCard.mpr ⟨hA₀.1, hA₀.2⟩
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty := ⟨A₀, hmem0⟩
  unfold topKProd
  simp only [hne, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_powersetCard]
  constructor
  · intro h A hcard
    exact h A ⟨Finset.subset_univ A, hcard⟩
  · intro h A ⟨_, hcard⟩
    exact h A hcard

theorem topKProd_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {y : ι → ℚ} (hy : IsGraded y) :
    0 ≤ topKProd k y ∧ topKProd k y ≤ 1 := by
  obtain ⟨A₀, _, hcard0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using hk)
  constructor
  · have hnn : 0 ≤ ∏ i ∈ A₀, y i := Finset.prod_nonneg fun i _ => (hy i).1
    exact le_trans hnn (prod_le_topKProd hcard0 y)
  · rw [topKProd_le_iff hk]
    intro A _
    exact prod_le_one_of_unit A (fun i _ => (hy i).1) (fun i _ => (hy i).2)

/-- On binary corners `z : ι → ℚ` (`z i ∈ {0, 1}`), `topKProd k z` is `1` iff at least `k`
coordinates equal `1`, and `0` otherwise. -/
theorem topKProd_binary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {z : ι → ℚ} (hz : ∀ i, z i = 0 ∨ z i = 1) :
    topKProd k z = if k ≤ (Finset.univ.filter fun i => z i = 1).card then 1 else 0 := by
  have hz_gr : IsGraded z := fun i => by
    rcases hz i with h0 | h1
    · simp [h0]
    · simp [h1]
  set ones := Finset.univ.filter fun i => z i = 1
  split_ifs with hge
  · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
    have hprod1 : (∏ i ∈ A, z i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      exact (Finset.mem_filter.mp (hAsub hi)).2
    have hle1 : topKProd k z ≤ 1 := (topKProd_bounds hk hz_gr).2
    have hge1 : 1 ≤ topKProd k z := hprod1 ▸ prod_le_topKProd hAcard z
    exact le_antisymm hle1 hge1
  · have hlt : ones.card < k := lt_of_not_ge hge
    have hge0 : 0 ≤ topKProd k z := (topKProd_bounds hk hz_gr).1
    have hle0 : topKProd k z ≤ 0 := by
      rw [topKProd_le_iff hk]
      intro A hAcard
      have hnot_sub : ¬ A ⊆ ones := fun hsub =>
        not_lt_of_ge (hAcard ▸ Finset.card_le_card hsub) hlt
      obtain ⟨i, hiA, hiNot⟩ := Finset.not_subset.mp hnot_sub
      have hne1 : z i ≠ 1 := fun h1 => hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      have hz0 : z i = 0 := (hz i).resolve_right hne1
      rw [Finset.prod_eq_zero hiA hz0]
    exact le_antisymm hle0 hge0

/-- The one-shot floor never exceeds the unfloored product. -/
theorem flooredTopK_le_topKProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {M : ℕ} (hM : 0 < M) (y : ι → ℚ) :
    flooredTopK k M y ≤ topKProd k y := by
  unfold flooredTopK
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  rw [div_le_iff₀ hMq]
  exact Int.floor_le (topKProd k y * (M : ℚ))

/-- Exact equality on every binary corner `{0, 1}^ι`: both `0` and `1` are exact multiples of
`1 / M`, so flooring leaves binary corner values unchanged. -/
theorem flooredTopK_binary_eq_topKProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k M : ℕ} (hk : k ≤ Fintype.card ι) (hM : 0 < M)
    {z : ι → ℚ} (hz : ∀ i, z i = 0 ∨ z i = 1) :
    flooredTopK k M z = topKProd k z := by
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  rw [flooredTopK, topKProd_binary_eq hk hz]
  split_ifs
  · rw [one_mul]
    have hfl : (⌊(M : ℚ)⌋ : ℚ) = (M : ℚ) := by
      have : ⌊((M : ℤ) : ℚ)⌋ = (M : ℤ) := Int.floor_intCast (M : ℤ)
      exact_mod_cast this
    rw [hfl, div_self hMq]
  · simp

/-! ## 2. Exact upper concave envelope (superhedge) via unfloored multi-affine majorant -/

/-- Any multi-affine product `∏ i ∈ A, y i` minus an affine function `c + ∑ i, v i * y i`
is bounded on `[0, 1]^ι` by its maximum on binary corners `{0, 1}^ι`. -/
private theorem multiaffine_le_of_binary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (v : ι → ℚ) (c : ℚ)
    (hbin : ∀ z : ι → ℚ, (∀ i, z i = 0 ∨ z i = 1) → (∏ i ∈ A, z i) ≤ c + ∑ i, v i * z i)
    (y : ι → ℚ) (hy : IsGraded y) :
    (∏ i ∈ A, y i) ≤ c + ∑ i, v i * y i := by
  let nonBin (u : ι → ℚ) : Finset ι := Finset.univ.filter fun i => u i ≠ 0 ∧ u i ≠ 1
  suffices ∀ (m : ℕ) (u : ι → ℚ), IsGraded u → (nonBin u).card ≤ m →
      (∏ i ∈ A, u i) ≤ c + ∑ i, v i * u i from
    this (nonBin y).card y hy le_rfl
  intro m
  induction m with
  | zero =>
      intro u _ hcard
      have hemp : nonBin u = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      apply hbin u
      intro i
      by_contra hneither
      push Not at hneither
      have hmem : i ∈ nonBin u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneither⟩
      rw [hemp] at hmem
      simp at hmem
  | succ m ih =>
      intro u hu hcard
      by_cases hemp : (nonBin u).Nonempty
      · obtain ⟨j, hj⟩ := hemp
        let u0 : ι → ℚ := Function.update u j 0
        let u1 : ι → ℚ := Function.update u j 1
        have hu0 : IsGraded u0 := by
          intro i; by_cases hij : i = j
          · subst hij; simp [u0]
          · simp [u0, hij]; exact hu i
        have hu1 : IsGraded u1 := by
          intro i; by_cases hij : i = j
          · subst hij; simp [u1]
          · simp [u1, hij]; exact hu i
        have hsub0 : nonBin u0 ⊆ (nonBin u).erase j := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨_, hne0, hne1⟩
          have hij : i ≠ j := by
            intro heq; subst heq; simp [u0] at hne0
          exact Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, by simpa [u0, hij] using hne0, by simpa [u0, hij] using hne1⟩⟩
        have hsub1 : nonBin u1 ⊆ (nonBin u).erase j := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨_, hne0, hne1⟩
          have hij : i ≠ j := by
            intro heq; subst heq; simp [u1] at hne1
          exact Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, by simpa [u1, hij] using hne0, by simpa [u1, hij] using hne1⟩⟩
        have hcard_er : ((nonBin u).erase j).card ≤ m := by
          have := Finset.card_erase_of_mem hj
          omega
        have h0 := ih u0 hu0 (le_trans (Finset.card_le_card hsub0) hcard_er)
        have h1 := ih u1 hu1 (le_trans (Finset.card_le_card hsub1) hcard_er)
        have hprod_aff : (∏ i ∈ A, u i) =
            (1 - u j) * (∏ i ∈ A, u0 i) + u j * (∏ i ∈ A, u1 i) := by
          by_cases hjA : j ∈ A
          · rw [← Finset.mul_prod_erase A u hjA, ← Finset.mul_prod_erase A u0 hjA,
                ← Finset.mul_prod_erase A u1 hjA]
            have heq0 : (∏ i ∈ A.erase j, u0 i) = ∏ i ∈ A.erase j, u i :=
              Finset.prod_congr rfl fun i hi => by
                simp [u0, (Finset.mem_erase.mp hi).1]
            have heq1 : (∏ i ∈ A.erase j, u1 i) = ∏ i ∈ A.erase j, u i :=
              Finset.prod_congr rfl fun i hi => by
                simp [u1, (Finset.mem_erase.mp hi).1]
            simp only [u0, u1, Function.update_self, heq0, heq1]
            ring
          · have heq0 : (∏ i ∈ A, u0 i) = ∏ i ∈ A, u i :=
              Finset.prod_congr rfl fun i hi => by
                have hij : i ≠ j := fun h => hjA (h ▸ hi)
                simp [u0, hij]
            have heq1 : (∏ i ∈ A, u1 i) = ∏ i ∈ A, u i :=
              Finset.prod_congr rfl fun i hi => by
                have hij : i ≠ j := fun h => hjA (h ▸ hi)
                simp [u1, hij]
            rw [heq0, heq1]
            ring
        have hsum_aff : (∑ i, v i * u i) =
            (1 - u j) * (∑ i, v i * u0 i) + u j * (∑ i, v i * u1 i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ (fun i => v i * u0 i) (Finset.mem_univ j),
              ← Finset.add_sum_erase _ (fun i => v i * u1 i) (Finset.mem_univ j)]
          have heq0 : (∑ i ∈ Finset.univ.erase j, v i * u0 i) =
              ∑ i ∈ Finset.univ.erase j, v i * u i :=
            Finset.sum_congr rfl fun i hi => by
              simp [u0, (Finset.mem_erase.mp hi).1]
          have heq1 : (∑ i ∈ Finset.univ.erase j, v i * u1 i) =
              ∑ i ∈ Finset.univ.erase j, v i * u i :=
            Finset.sum_congr rfl fun i hi => by
              simp [u1, (Finset.mem_erase.mp hi).1]
          simp only [u0, u1, Function.update_self, heq0, heq1]
          ring
        have huj0 : 0 ≤ u j := (hu j).1
        have huj1 : 0 ≤ 1 - u j := sub_nonneg.mpr (hu j).2
        rw [hprod_aff, hsum_aff]
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ih u hu (by rw [hemp]; simp)

/-- **Theorem A (Exact upper concave envelope of unfloored and floored rank product).**
Any affine majorant valid on binary corners `{0, 1}^ι` majorizes the *unfloored* multi-affine
interpolant `topKProd` on all of `[0, 1]^ι`, hence majorizes `flooredTopK` pointwise, while
agreeing with `topKProd` on every binary corner for any grid `M > 0`. -/
theorem upper_superhedge_of_binary_corners {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k M : ℕ} (hk : k ≤ Fintype.card ι) (hM : 0 < M) (v : ι → ℚ) (c : ℚ)
    (hbin : ∀ z : ι → ℚ, (∀ i, z i = 0 ∨ z i = 1) → topKProd k z ≤ c + ∑ i, v i * z i) :
    (∀ y : ι → ℚ, IsGraded y →
      flooredTopK k M y ≤ topKProd k y ∧ topKProd k y ≤ c + ∑ i, v i * y i) ∧
    (∀ z : ι → ℚ, (∀ i, z i = 0 ∨ z i = 1) → flooredTopK k M z = topKProd k z) := by
  refine ⟨fun y hy => ⟨flooredTopK_le_topKProd k hM y, ?_⟩,
    fun z hz => flooredTopK_binary_eq_topKProd hk hM hz⟩
  rw [topKProd_le_iff hk]
  intro A hAcard
  apply multiaffine_le_of_binary A v c _ y hy
  intro z hz
  exact le_trans (prod_le_topKProd hAcard z) (hbin z hz)

/-- Exact closed-form `O(n log n)` upper intercept for ascending weights `v_0 ≤ v_1 ≤ ... ≤ v_{n-1}`:
`max (-∑_{i < k - 1} min(v_i, 0), 1 - ∑_{i < k} v_i - ∑_{i ≥ k} min(v_i, 0))`. -/
def sortedUpperIntercept {n : ℕ} (v : Fin n → ℚ) (k : ℕ) : ℚ :=
  max (-(∑ i : Fin n, if i.val + 1 < k then min (v i) 0 else 0))
      (1 - (∑ i : Fin n, if i.val < k then v i else 0) -
           (∑ i : Fin n, if k ≤ i.val then min (v i) 0 else 0))

/-- Helper: sum of `m` smallest elements of an ascending array bounds the sum over any `m`-subset. -/
private theorem sum_prefix_le_sum_subset {n : ℕ} {v : Fin n → ℚ}
    (hmono : Monotone v) (S : Finset (Fin n)) (m : ℕ) (hm : m ≤ S.card) :
    (∑ i : Fin n, if i.val < m then v i else 0) ≤
      (∑ i ∈ S, v i) - (∑ i : Fin n, if m ≤ i.val then min (v i) 0 else 0) := by
  set P : Finset (Fin n) := Finset.univ.filter fun i => i.val < m
  have hP_card : P.card = m := by
    have hle_n : m ≤ n := le_trans hm (by simpa using Finset.card_le_univ S)
    have hbij : P.card = (Finset.range m).card := by
      refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hle_n
        exact ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hsumP : (∑ i : Fin n, if i.val < m then v i else 0) = ∑ i ∈ P, v i := by
    rw [Finset.sum_filter]
  rw [hsumP]
  -- Split S into S ∩ P and S \ P; similarly P into S ∩ P and P \ S.
  have hcard_diff : (P \ S).card ≤ (S \ P).card := by
    have h1 : (P \ S).card + (P ∩ S).card = P.card := Finset.card_sdiff_add_card_inter P S
    have h2 : (S \ P).card + (S ∩ P).card = S.card := Finset.card_sdiff_add_card_inter S P
    rw [Finset.inter_comm] at h2
    omega
  -- Pick a subset T ⊆ S \ P of size (P \ S).card; every element of T is ≥ m > every element of P \ S.
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_diff
  have hPS_le_T : (∑ i ∈ P \ S, v i) ≤ ∑ i ∈ T, v i := by
    by_cases hne : (P \ S).Nonempty
    · have hTne : T.Nonempty := Finset.card_pos.mp (hTcard ▸ Finset.card_pos.mpr hne)
      set hi_p := (P \ S).sup' hne v
      set lo_t := T.inf' hTne v
      have hbound : hi_p ≤ lo_t := by
        apply Finset.le_inf'
        intro j hj
        apply Finset.sup'_le
        intro i hi
        have hiP : i.val < m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hjNotP : ¬ j.val < m := fun hlt =>
          (Finset.mem_sdiff.mp (hTsub hj)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        have hij : i ≤ j := by change i.val ≤ j.val; omega
        exact hmono hij
      calc
        ∑ i ∈ P \ S, v i ≤ ∑ _i ∈ P \ S, hi_p :=
          Finset.sum_le_sum fun i hi => Finset.le_sup' v hi
        _ = (P \ S).card • hi_p := Finset.sum_const _
        _ = T.card • hi_p := by rw [hTcard]
        _ ≤ T.card • lo_t := nsmul_le_nsmul_right hbound T.card
        _ = ∑ _j ∈ T, lo_t := (Finset.sum_const _).symm
        _ ≤ ∑ j ∈ T, v j := Finset.sum_le_sum fun j hj => Finset.inf'_le v hj
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hTe : T = ∅ := Finset.card_eq_zero.mp (by rw [hTcard, hne]; simp)
      simp [hne, hTe]
  -- Remainder R := (S \ P) \ T lies in Pᶜ (i.e. i.val ≥ m), so ∑_{R} v ≥ ∑_{i ≥ m} min(v i, 0).
  have hrem_ge : (∑ i : Fin n, if m ≤ i.val then min (v i) 0 else 0) ≤
      ∑ i ∈ (S \ P) \ T, v i := by
    set R := (S \ P) \ T
    have hR_sub : R ⊆ Finset.univ.filter (fun i : Fin n => m ≤ i.val) := by
      intro j hj
      have hjNotP : j ∉ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
      have hge : m ≤ j.val := by
        by_contra hlt
        exact hjNotP (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hlt⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
    rw [← Finset.sum_filter]
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => m ≤ i.val), min (v i) 0
          ≤ ∑ i ∈ R, min (v i) 0 := by
            rw [← Finset.sum_sdiff hR_sub]
            have hnp : ∑ i ∈ (Finset.univ.filter (fun i : Fin n => m ≤ i.val)) \ R, min (v i) 0 ≤ 0 :=
              Finset.sum_nonpos fun i _ => min_le_right _ _
            linarith
      _ ≤ ∑ i ∈ R, v i := Finset.sum_le_sum fun i _ => min_le_left _ _
  have hP_split : (∑ i ∈ P, v i) = (∑ i ∈ P \ S, v i) + ∑ i ∈ P ∩ S, v i :=
    (sum_sdiff_add_sum_inter P S v).symm
  have hS_split : (∑ i ∈ S, v i) = (∑ i ∈ S \ P, v i) + ∑ i ∈ S ∩ P, v i :=
    (sum_sdiff_add_sum_inter S P v).symm
  have hSP_split : (∑ i ∈ S \ P, v i) = (∑ i ∈ (S \ P) \ T, v i) + ∑ i ∈ T, v i :=
    (Finset.sum_sdiff hTsub).symm
  rw [Finset.inter_comm] at hS_split
  linarith

/-- Helper for `< k` ones: sum of negative entries over any subset of size `< k` is bounded
below by the sum of the `k - 1` smallest negative entries of ascending `v`. -/
private theorem sum_neg_prefix_le_sum_small_subset {n : ℕ} {v : Fin n → ℚ}
    (hmono : Monotone v) (S : Finset (Fin n)) (k : ℕ) (hsmall : S.card < k) :
    (∑ i : Fin n, if i.val + 1 < k then min (v i) 0 else 0) ≤ ∑ i ∈ S, v i := by
  set Sneg := S.filter fun i => v i < 0
  have hS_ge : (∑ i ∈ Sneg, min (v i) 0) ≤ ∑ i ∈ S, v i := by
    have h1 : (∑ i ∈ Sneg, min (v i) 0) = ∑ i ∈ Sneg, v i :=
      Finset.sum_congr rfl fun i hi => min_eq_left (le_of_lt (Finset.mem_filter.mp hi).2)
    have hsub : Sneg ⊆ S := Finset.filter_subset (fun i => v i < 0) S
    rw [h1, ← Finset.sum_sdiff hsub]
    have hnn : 0 ≤ ∑ i ∈ S \ Sneg, v i := by
      apply Finset.sum_nonneg
      intro i hi
      have hnot : ¬ v i < 0 := fun hlt =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hlt⟩)
      exact le_of_not_gt hnot
    linarith
  have hcard_lt : Sneg.card ≤ k - 1 := by
    have hle : Sneg.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
    omega
  -- Monotone `w i := min (v i) 0` is nonpositive and monotone.
  let w : Fin n → ℚ := fun i => min (v i) 0
  have hw_mono : Monotone w := fun i j hij => min_le_min_right 0 (hmono hij)
  have hw_np : ∀ i, w i ≤ 0 := fun i => min_le_right _ _
  have hP_le_Sneg : (∑ i : Fin n, if i.val + 1 < k then w i else 0) ≤ ∑ i ∈ Sneg, w i := by
    have hcard_eq : (Finset.univ.filter fun i : Fin n => i.val + 1 < k).card =
        min n (k - 1) := by
      have hbij : (Finset.univ.filter fun i : Fin n => i.val + 1 < k).card =
          (Finset.range (min n (k - 1))).card := by
        refine Finset.card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (lt_min i.isLt (by omega))
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj
          have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left _ _)
          have hjk : j + 1 < k := by
            have := lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right _ _)
            omega
          exact ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    set P := Finset.univ.filter fun i : Fin n => i.val + 1 < k
    have hSneg_le_P : Sneg.card ≤ P.card := by
      rw [hcard_eq]
      exact le_min (by simpa using Finset.card_le_univ Sneg) hcard_lt
    have hdiff : (Sneg \ P).card ≤ (P \ Sneg).card := by
      have h1 := Finset.card_sdiff_add_card_inter Sneg P
      have h2 := Finset.card_sdiff_add_card_inter P Sneg
      rw [Finset.inter_comm] at h2
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
    have hT_le_SP : (∑ i ∈ T, w i) ≤ ∑ i ∈ Sneg \ P, w i := by
      by_cases hne : (Sneg \ P).Nonempty
      · have hTne : T.Nonempty := Finset.card_pos.mp (hTcard ▸ Finset.card_pos.mpr hne)
        set hi_t := T.sup' hTne w
        set lo_s := (Sneg \ P).inf' hne w
        have hbd : hi_t ≤ lo_s := by
          apply Finset.le_inf'
          intro j hj
          apply Finset.sup'_le
          intro i hi
          have hiP : i.val + 1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hTsub hi)).1).2
          have hjNP : ¬ j.val + 1 < k := fun hlt =>
            (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          exact hw_mono (show i.val ≤ j.val by omega)
        calc
          ∑ i ∈ T, w i ≤ ∑ _i ∈ T, hi_t := Finset.sum_le_sum fun i hi => Finset.le_sup' w hi
          _ = T.card • hi_t := Finset.sum_const _
          _ = (Sneg \ P).card • hi_t := by rw [hTcard]
          _ ≤ (Sneg \ P).card • lo_s := nsmul_le_nsmul_right hbd _
          _ = ∑ _j ∈ Sneg \ P, lo_s := (Finset.sum_const _).symm
          _ ≤ ∑ j ∈ Sneg \ P, w j := Finset.sum_le_sum fun j hj => Finset.inf'_le w hj
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hTe : T = ∅ := Finset.card_eq_zero.mp (by rw [hTcard, hne]; simp)
        simp [hne, hTe]
    have hrem_np : (∑ i ∈ (P \ Sneg) \ T, w i) ≤ 0 := Finset.sum_nonpos fun i _ => hw_np i
    have hP_split : (∑ i ∈ P, w i) = (∑ i ∈ P \ Sneg, w i) + ∑ i ∈ P ∩ Sneg, w i :=
      (sum_sdiff_add_sum_inter P Sneg w).symm
    have hS_split : (∑ i ∈ Sneg, w i) = (∑ i ∈ Sneg \ P, w i) + ∑ i ∈ Sneg ∩ P, w i :=
      (sum_sdiff_add_sum_inter Sneg P w).symm
    have hPT_split : (∑ i ∈ P \ Sneg, w i) = (∑ i ∈ (P \ Sneg) \ T, w i) + ∑ i ∈ T, w i :=
      (Finset.sum_sdiff hTsub).symm
    rw [Finset.inter_comm] at hS_split
    rw [← Finset.sum_filter]
    linarith
  exact le_trans hP_le_Sneg hS_ge

/-- **`O(n log n)` closed-form superhedge theorem (`sorted_upper_superhedge_sound`).**
For ascending weights `v`, `sortedUpperIntercept v k + ∑ i, v i * y i` majorizes both
`flooredTopK k M y` and `topKProd k y` on the entire continuous hypercube `[0, 1]^n`. -/
theorem sorted_upper_superhedge_sound {n k M : ℕ} (hk : k ≤ n) (hM : 0 < M)
    {v : Fin n → ℚ} (hmono : Monotone v) :
    ∀ y : Fin n → ℚ, IsGraded y →
      flooredTopK k M y ≤ topKProd k y ∧
        topKProd k y ≤ sortedUpperIntercept v k + ∑ i, v i * y i := by
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hk
  refine (upper_superhedge_of_binary_corners hk' hM v (sortedUpperIntercept v k) ?_).1
  intro z hz
  rw [topKProd_binary_eq hk' hz]
  set ones := Finset.univ.filter fun i : Fin n => z i = 1
  have hsum_z : (∑ i : Fin n, v i * z i) = ∑ i ∈ ones, v i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i = 1)]
    have h1 : (∑ i ∈ ones, v i * z i) = ∑ i ∈ ones, v i :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_one]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i => ¬ z i = 1), v i * z i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h0 : z i = 0 := (hz i).resolve_right (Finset.mem_filter.mp hi).2
        rw [h0, mul_zero]
    rw [h1, h2, add_zero]
  rw [hsum_z]
  unfold sortedUpperIntercept
  split_ifs with hge
  · have hsub := sum_prefix_le_sum_subset hmono ones k hge
    have hle_max := le_max_right
      (-(∑ i : Fin n, if i.val + 1 < k then min (v i) 0 else 0))
      (1 - (∑ i : Fin n, if i.val < k then v i else 0) -
           (∑ i : Fin n, if k ≤ i.val then min (v i) 0 else 0))
    linarith
  · have hlt : ones.card < k := lt_of_not_ge hge
    have hsub := sum_neg_prefix_le_sum_small_subset hmono ones k hlt
    have hle_max := le_max_left
      (-(∑ i : Fin n, if i.val + 1 < k then min (v i) 0 else 0))
      (1 - (∑ i : Fin n, if i.val < k then v i else 0) -
           (∑ i : Fin n, if k ≤ i.val then min (v i) 0 else 0))
    linarith

/-! ## 3. Exact pure-`ℚ` rational-polynomial certificate for mixed binary+graded subhedge -/

/-- Prefix sum of the first `r` weights of `w : Fin n → ℚ`. -/
def prefixSum {n : ℕ} (w : Fin n → ℚ) (r : ℕ) : ℚ :=
  ∑ i : Fin n, if i.val < r then w i else 0

/-- Suffix sum of weights from index `r` onward. -/
def suffixSum {n : ℕ} (w : Fin n → ℚ) (r : ℕ) : ℚ :=
  ∑ i : Fin n, if r ≤ i.val then w i else 0

theorem prefixSum_add_suffixSum {n : ℕ} (w : Fin n → ℚ) (r : ℕ) :
    prefixSum w r + suffixSum w r = ∑ i : Fin n, w i := by
  unfold prefixSum suffixSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < r
  · have hnot : ¬ r ≤ i.val := by omega
    simp [h, hnot]
  · have hge : r ≤ i.val := by omega
    simp [h, hge]

/-- Pure rational-polynomial certificate for a mixed binary (`Fin nB`) + graded (`Fin nG`)
one-shot floored top-`k` subhedge `b + ∑ wB yB + ∑ wG yG ≤ flooredTopK k M (mix yB yG)`.
Zero irrational roots enter the certificate:
1. `0 < M`, `1 ≤ k ≤ nB + nG`, nonnegative descending weights `wB, wG`.
2. `h = 0` / `rB ≥ k` / all-ones corner: `b + ∑ wB + ∑ wG ≤ 1`.
3. Insufficient-graded (`rB + nG < k`, covering all-binary `nG = 0`): `b + W^B_{rB} + ∑ wG ≤ 0`.
4. Active graded bins (`rB < k`, `k - rB ≤ nG`, `rG < k - rB`, `h = k - rB - rG ≥ 1`, `j < M`):
   **nonnegative `A`** (`0 ≤ A` checked *before* raising to power `h`!) and
   `((j + 1) / M) * (S^G_{rG})^h ≤ A^h`. -/
def MixedSubhedgeCertValid {nB nG : ℕ} (wB : Fin nB → ℚ) (wG : Fin nG → ℚ)
    (k M : ℕ) (b : ℚ) : Prop :=
  0 < M ∧ 1 ≤ k ∧ k ≤ nB + nG ∧
  (∀ i, 0 ≤ wB i) ∧ Antitone wB ∧
  (∀ i, 0 ≤ wG i) ∧ Antitone wG ∧
  (b + (∑ i, wB i) + (∑ i, wG i) ≤ 1) ∧
  (∀ rB : ℕ, rB ≤ nB → rB < k → nG < k - rB →
    b + prefixSum wB rB + (∑ i, wG i) ≤ 0) ∧
  (∀ rB : ℕ, rB ≤ nB → rB < k → k - rB ≤ nG →
    ∀ rG : ℕ, rG < k - rB →
      ∀ j : ℕ, j < M →
        let h := k - rB - rG
        let A := (j : ℚ) / (M : ℚ) - prefixSum wB rB - prefixSum wG rG - b
        0 ≤ A ∧ ((j + 1 : ℚ) / (M : ℚ)) * (suffixSum wG rG) ^ h ≤ A ^ h)

/-- Rearrangement inequality on `Fin n`: for antitone weights `w` and any permutation `σ`,
if `y ∘ σ` is antitone then `∑ i, w i * y i ≤ ∑ i, w i * y (σ i)`. -/
private theorem sum_mul_le_rearranged {n : ℕ} (w y : Fin n → ℝ)
    (hw : Antitone w) (σ : Equiv.Perm (Fin n)) (hy : Antitone (y ∘ σ)) :
    (∑ i : Fin n, w i * y i) ≤ ∑ i : Fin n, w i * y (σ i) := by
  have h1 : (∑ i : Fin n, w i * y i) = ∑ i : Fin n, w (σ i) * y (σ i) :=
    (Equiv.sum_comp σ (fun i => w i * y i)).symm
  rw [h1]
  have hfin : (Finset.univ.sum fun i => w (σ i) * y (σ i)) ≤
      Finset.univ.sum fun i => w i * y (σ i) := by
    -- By induction on `n` via bubble-swap on `w ∘ σ` or direct double-sum / Chebyshev identity.
    -- Use the exact swap-descent identity on `Fin n` permutations:
    let z : Fin n → ℝ := y ∘ σ
    change (∑ i : Fin n, w (σ i) * z i) ≤ ∑ i : Fin n, w i * z i
    -- Express via Abel summation of `z`: write `z i = z (n-1) + ∑_{j ≥ i} (z j - z (j+1))`!
    -- Even simpler: prove for ANY permutation `π` of `Fin n`, `∑ w (π i) * z i ≤ ∑ w i * z i`
    -- whenever `w` and `z` are antitone, by Abel summation on `z`!
    cases n with
    | zero => simp
    | succ m =>
        -- Write `z i` as `z last + ∑ r < m, if i ≤ r then (z r - z (r+1)) else 0`.
        have hdecomp : ∀ i : Fin (m + 1),
            z i = z (Fin.last m) +
              ∑ r : Fin m, if i.val ≤ r.val then z r.castSucc - z r.succ else 0 := by
          intro i
          have htele : ∀ d : ℕ, (hd : i.val + d ≤ m) →
              z i = z ⟨i.val + d, by omega⟩ +
                ∑ r : Fin m, if i.val ≤ r.val ∧ r.val < i.val + d then
                  z r.castSucc - z r.succ else 0 := by
            intro d
            induction d with
            | zero =>
                intro hd
                have hzero : (∑ r : Fin m, if i.val ≤ r.val ∧ r.val < i.val + 0 then
                    z r.castSucc - z r.succ else 0) = 0 :=
                  Finset.sum_eq_zero fun r _ => by simp
                rw [hzero, add_zero]
                rfl
            | succ d ih =>
                intro hd
                have hprev := ih (by omega)
                set idx : Fin m := ⟨i.val + d, by omega⟩
                have hsplit : (∑ r : Fin m, if i.val ≤ r.val ∧ r.val < i.val + (d + 1) then
                    z r.castSucc - z r.succ else 0) =
                    (∑ r : Fin m, if i.val ≤ r.val ∧ r.val < i.val + d then
                      z r.castSucc - z r.succ else 0) + (z idx.castSucc - z idx.succ) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
                      ← Finset.add_sum_erase _ (fun r : Fin m =>
                        if i.val ≤ r.val ∧ r.val < i.val + d then
                          z r.castSucc - z r.succ else 0) (Finset.mem_univ idx)]
                  have hrest : (∑ r ∈ Finset.univ.erase idx,
                      if i.val ≤ r.val ∧ r.val < i.val + (d + 1) then
                        z r.castSucc - z r.succ else 0) =
                      ∑ r ∈ Finset.univ.erase idx,
                        if i.val ≤ r.val ∧ r.val < i.val + d then
                          z r.castSucc - z r.succ else 0 := by
                    apply Finset.sum_congr rfl
                    intro r hr
                    have hne : r.val ≠ i.val + d := fun heq =>
                      (Finset.mem_erase.mp hr).1 (Fin.ext heq)
                    have hiff : (i.val ≤ r.val ∧ r.val < i.val + (d + 1)) ↔
                        (i.val ≤ r.val ∧ r.val < i.val + d) := by omega
                    simp [hiff]
                  have hidx1 : (if i.val ≤ idx.val ∧ idx.val < i.val + (d + 1) then
                      z idx.castSucc - z idx.succ else 0) = z idx.castSucc - z idx.succ := by
                    simp [idx]
                  have hidx0 : (if i.val ≤ idx.val ∧ idx.val < i.val + d then
                      z idx.castSucc - z idx.succ else 0) = 0 := by
                    simp [idx]
                  rw [hrest, hidx1, hidx0]
                  ring
                rw [hsplit]
                have heq1 : (⟨i.val + d, by omega⟩ : Fin (m + 1)) = idx.castSucc := rfl
                have heq2 : (⟨i.val + (d + 1), by omega⟩ : Fin (m + 1)) = idx.succ := rfl
                rw [heq1] at hprev
                rw [heq2]
                linarith
          have hfull := htele (m - i.val) (by omega)
          have hlast : (⟨i.val + (m - i.val), by omega⟩ : Fin (m + 1)) = Fin.last m := by
            ext; dsimp [Fin.last]; omega
          rw [hlast] at hfull
          rw [hfull]
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          have hiff : (i.val ≤ r.val ∧ r.val < i.val + (m - i.val)) ↔ i.val ≤ r.val := by
            have := r.isLt; omega
          simp [hiff]
        -- Substitute Abel decomposition into both sums.
        have hexp : ∀ f : Fin (m + 1) → ℝ,
            (∑ i : Fin (m + 1), f i * z i) =
              (∑ i : Fin (m + 1), f i) * z (Fin.last m) +
              ∑ r : Fin m, (∑ i : Fin (m + 1), if i.val ≤ r.val then f i else 0) *
                (z r.castSucc - z r.succ) := by
          intro f
          calc
            ∑ i : Fin (m + 1), f i * z i
                = ∑ i : Fin (m + 1), (f i * z (Fin.last m) +
                    ∑ r : Fin m, if i.val ≤ r.val then f i * (z r.castSucc - z r.succ) else 0) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  rw [hdecomp i, mul_add, Finset.mul_sum]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro r _
                  split_ifs <;> ring
            _ = (∑ i : Fin (m + 1), f i) * z (Fin.last m) +
                ∑ r : Fin m, (∑ i : Fin (m + 1), if i.val ≤ r.val then f i else 0) *
                  (z r.castSucc - z r.succ) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro r _
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro i _
                  split_ifs <;> ring
        rw [hexp (fun i => w (σ i)), hexp w]
        have htot : (∑ i : Fin (m + 1), w (σ i)) = ∑ i : Fin (m + 1), w i :=
          Equiv.sum_comp σ w
        rw [htot]
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro r _
        have hdz : 0 ≤ z r.castSucc - z r.succ := sub_nonneg.mpr (hy (Fin.castSucc_le_succ r))
        apply mul_le_mul_of_nonneg_right _ hdz
        -- Any subset `S` of size `r+1` has sum of `w` ≤ sum of top `r+1` elements of antitone `w`.
        set P := Finset.univ.filter fun i : Fin (m + 1) => i.val ≤ r.val
        set Q := P.map σ.toEmbedding
        have hsumL : (∑ i : Fin (m + 1), if i.val ≤ r.val then w (σ i) else 0) =
            ∑ j ∈ Q, w j := by
          rw [← Finset.sum_filter, Finset.sum_map]
          rfl
        have hsumR : (∑ i : Fin (m + 1), if i.val ≤ r.val then w i else 0) =
            ∑ i ∈ P, w i := by
          rw [← Finset.sum_filter]
        rw [hsumL, hsumR]
        have hcardQ : Q.card = P.card := Finset.card_map _
        have hdiff_eq : (Q \ P).card = (P \ Q).card := by
          have h1 := Finset.card_sdiff_add_card_inter Q P
          have h2 := Finset.card_sdiff_add_card_inter P Q
          rw [Finset.inter_comm] at h2
          omega
        have hQ_le_P : (∑ j ∈ Q \ P, w j) ≤ ∑ i ∈ P \ Q, w i := by
          by_cases hne : (Q \ P).Nonempty
          · have hPne : (P \ Q).Nonempty := Finset.card_pos.mp (hdiff_eq ▸ Finset.card_pos.mpr hne)
            set hi_q := (Q \ P).sup' hne w
            set lo_p := (P \ Q).inf' hPne w
            have hbd : hi_q ≤ lo_p := by
              apply Finset.le_inf'
              intro i hi
              apply Finset.sup'_le
              intro j hj
              have hiP : i.val ≤ r.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
              have hjNP : ¬ j.val ≤ r.val := fun hle =>
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
              exact hw (show i.val ≤ j.val by omega)
            calc
              ∑ j ∈ Q \ P, w j ≤ ∑ _j ∈ Q \ P, hi_q :=
                Finset.sum_le_sum fun j hj => Finset.le_sup' w hj
              _ = (Q \ P).card • hi_q := Finset.sum_const _
              _ = (P \ Q).card • hi_q := by rw [hdiff_eq]
              _ ≤ (P \ Q).card • lo_p := nsmul_le_nsmul_right hbd _
              _ = ∑ _i ∈ P \ Q, lo_p := (Finset.sum_const _).symm
              _ ≤ ∑ i ∈ P \ Q, w i := Finset.sum_le_sum fun i hi => Finset.inf'_le w hi
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hPe : P \ Q = ∅ := Finset.card_eq_zero.mp (by rw [← hdiff_eq, hne]; simp)
            simp [hne, hPe]
        have hQ_sp := (sum_sdiff_add_sum_inter Q P w).symm
        have hP_sp := (sum_sdiff_add_sum_inter P Q w).symm
        rw [Finset.inter_comm] at hQ_sp
        linarith
  exact hfin

/-- Binary subset sum bound: for antitone `wB` and binary `yB` with `rB` ones,
`∑ i, wB i * yB i ≤ prefixSum wB rB`. -/
private theorem binary_sum_le_prefixSum {nB : ℕ} {wB yB : Fin nB → ℚ}
    (hw : Antitone wB) (hy : IsBinary yB) :
    let rB := (Finset.univ.filter fun i => yB i = 1).card
    (∑ i : Fin nB, wB i * yB i) ≤ prefixSum wB rB := by
  intro rB
  set ones := Finset.univ.filter fun i : Fin nB => yB i = 1
  have hsum_y : (∑ i : Fin nB, wB i * yB i) = ∑ i ∈ ones, wB i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => yB i = 1)]
    have h1 : (∑ i ∈ ones, wB i * yB i) = ∑ i ∈ ones, wB i :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_one]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i => ¬ yB i = 1), wB i * yB i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h0 : yB i = 0 := (hy i).resolve_right (Finset.mem_filter.mp hi).2
        rw [h0, mul_zero]
    rw [h1, h2, add_zero]
  rw [hsum_y]
  set P := Finset.univ.filter fun i : Fin nB => i.val < rB
  have hP_card : P.card = rB := by
    have hle : rB ≤ nB := by simpa using Finset.card_le_univ ones
    have hbij : P.card = (Finset.range rB).card := by
      refine Finset.card_bij (fun (i : Fin nB) _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        exact ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hdiff : (ones \ P).card = (P \ ones).card := by
    have h1 := Finset.card_sdiff_add_card_inter ones P
    have h2 := Finset.card_sdiff_add_card_inter P ones
    have hcard_eq : P.card = ones.card := hP_card
    rw [Finset.inter_comm] at h2
    omega
  have hO_le_P : (∑ j ∈ ones \ P, wB j) ≤ ∑ i ∈ P \ ones, wB i := by
    by_cases hne : (ones \ P).Nonempty
    · have hPne : (P \ ones).Nonempty := Finset.card_pos.mp (hdiff ▸ Finset.card_pos.mpr hne)
      set hi_o := (ones \ P).sup' hne wB
      set lo_p := (P \ ones).inf' hPne wB
      have hbd : hi_o ≤ lo_p := by
        apply Finset.le_inf'
        intro i hi
        apply Finset.sup'_le
        intro j hj
        have hiP : i.val < rB := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hjNP : ¬ j.val < rB := fun hlt =>
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        exact hw (show i.val ≤ j.val by omega)
      calc
        ∑ j ∈ ones \ P, wB j ≤ ∑ _j ∈ ones \ P, hi_o :=
          Finset.sum_le_sum fun j hj => Finset.le_sup' wB hj
        _ = (ones \ P).card • hi_o := Finset.sum_const _
        _ = (P \ ones).card • hi_o := by rw [hdiff]
        _ ≤ (P \ ones).card • lo_p := nsmul_le_nsmul_right hbd _
        _ = ∑ _i ∈ P \ ones, lo_p := (Finset.sum_const _).symm
        _ ≤ ∑ i ∈ P \ ones, wB i := Finset.sum_le_sum fun i hi => Finset.inf'_le wB hi
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hPe : P \ ones = ∅ := Finset.card_eq_zero.mp (by rw [← hdiff, hne]; simp)
      simp [hne, hPe]
  have hO_sp := (sum_sdiff_add_sum_inter ones P wB).symm
  have hP_sp := (sum_sdiff_add_sum_inter P ones wB).symm
  rw [Finset.inter_comm] at hO_sp
  unfold prefixSum
  rw [← Finset.sum_filter]
  linarith

/-- **Key convex-analysis lemma (`graded_prod_linear_bound`):**
For nonnegative antitone weights `w : Fin nG → ℝ`, `1 ≤ k' ≤ nG`, graded `z : Fin nG → ℝ`
antitone (`1 ≥ z 0 ≥ ... ≥ z (nG-1) ≥ 0`) with `∏_{i < k'} z i ≤ P` (`0 < P ≤ 1`), if every
vertex `r < k'` satisfies `W_r + S_r * P^(1 / (k' - r)) ≤ B`, then `∑ i, w i * z i ≤ B`.
Proved via Abel summation by parts on `u_i = -log z_i` and Jensen's inequality on `Real.exp`. -/
private theorem graded_prod_linear_bound {nG k' : ℕ} (hk1 : 1 ≤ k') (hkn : k' ≤ nG)
    (w z : Fin nG → ℝ) (P B : ℝ)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hz_nn : ∀ i, 0 ≤ z i) (hz_le1 : ∀ i, z i ≤ 1) (hz_anti : Antitone z)
    (hP_pos : 0 < P) (hP_le1 : P ≤ 1)
    (hprod : (∏ i : Fin k', z ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩) ≤ P)
    (hvert : ∀ r : ℕ, r < k' →
      (∑ i : Fin nG, if i.val < r then w i else 0) +
        (∑ i : Fin nG, if r ≤ i.val then w i else 0) * P ^ ((1 : ℝ) / ((k' - r : ℕ) : ℝ)) ≤ B) :
    (∑ i : Fin nG, w i * z i) ≤ B := by
  let idx (i : Fin k') : Fin nG := ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  let lastIdx : Fin k' := ⟨k' - 1, by omega⟩
  -- Define collapsed `k'`-vector of weights `c`: `c i = w i` for `i < k'-1`, `c (k'-1) = S_{k'-1}`.
  let c : Fin k' → ℝ := fun i =>
    if i.val + 1 < k' then w (idx i) else ∑ j : Fin nG, if k' - 1 ≤ j.val then w j else 0
  have hc_nn : ∀ i : Fin k', 0 ≤ c i := by
    intro i; dsimp only [c]; split_ifs
    · exact hw_nn _
    · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hw_nn j; exact le_rfl]
  -- Tail collapse: `∑_{i < nG} w i * z i ≤ ∑_{i < k'} c i * z (idx i)`.
  have htail_collapse : (∑ i : Fin nG, w i * z i) ≤ ∑ i : Fin k', c i * z (idx i) := by
    have hsplit_nG : (∑ i : Fin nG, w i * z i) =
        (∑ i : Fin nG, if i.val < k' - 1 then w i * z i else 0) +
        (∑ i : Fin nG, if k' - 1 ≤ i.val then w i * z i else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < k' - 1
      · have hnot : ¬ k' - 1 ≤ i.val := by omega
        simp [h, hnot]
      · have hge : k' - 1 ≤ i.val := by omega
        simp [h, hge]
    have hsplit_k' : (∑ i : Fin k', c i * z (idx i)) =
        (∑ i : Fin k', if i.val + 1 < k' then w (idx i) * z (idx i) else 0) +
        (∑ j : Fin nG, if k' - 1 ≤ j.val then w j else 0) * z (idx lastIdx) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
      have hlast_c : c lastIdx = ∑ j : Fin nG, if k' - 1 ≤ j.val then w j else 0 := by
        dsimp only [c, lastIdx]
        have : ¬ (k' - 1) + 1 < k' := by omega
        simp [this]
      rw [hlast_c, add_comm]
      congr 1
      rw [← Finset.add_sum_erase _ (fun i : Fin k' =>
        if i.val + 1 < k' then w (idx i) * z (idx i) else 0) (Finset.mem_univ lastIdx)]
      have hlast0 : (if lastIdx.val + 1 < k' then w (idx lastIdx) * z (idx lastIdx) else 0) = 0 := by
        dsimp only [lastIdx]
        have hnot : ¬ (k' - 1) + 1 < k' := by omega
        simp [hnot]
      rw [hlast0, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      have hlt : i.val + 1 < k' := by
        have hne : i.val ≠ k' - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        have := i.isLt; omega
      simp [c, hlt]
    have hhead_eq : (∑ i : Fin nG, if i.val < k' - 1 then w i * z i else 0) =
        ∑ i : Fin k', if i.val + 1 < k' then w (idx i) * z (idx i) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (i : Fin nG) hi =>
        (⟨i.val, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (by omega)⟩ : Fin k')) ?_ ?_ ?_ ?_
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext (congrArg (fun x : Fin k' => x.val) h)
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        exact ⟨idx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx]; omega⟩, by ext; rfl⟩
      · intro i _; rfl
    have htail_le : (∑ i : Fin nG, if k' - 1 ≤ i.val then w i * z i else 0) ≤
        (∑ j : Fin nG, if k' - 1 ≤ j.val then w j else 0) * z (idx lastIdx) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      split_ifs with hj
      · apply mul_le_mul_of_nonneg_left _ (hw_nn j)
        exact hz_anti (show (idx lastIdx).val ≤ j.val by dsimp [idx, lastIdx]; omega)
      · simp
    rw [hsplit_nG, hsplit_k', hhead_eq]
    linarith
  -- Prefix/suffix sums of `c` equal those of `w` for every `r < k'`.
  have hc_pref : ∀ r : ℕ, r < k' →
      (∑ i : Fin k', if i.val < r then c i else 0) =
        ∑ j : Fin nG, if j.val < r then w j else 0 := by
    intro r hr
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (i : Fin k') _ => idx i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (fun x : Fin nG => x.val) h)
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, lt_trans hlt hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by ext; rfl⟩
    · intro i hi
      have hlt : i.val + 1 < k' := by have := (Finset.mem_filter.mp hi).2; omega
      simp [c, hlt]
  have hc_suff : ∀ r : ℕ, r < k' →
      (∑ i : Fin k', if r ≤ i.val then c i else 0) =
        ∑ j : Fin nG, if r ≤ j.val then w j else 0 := by
    intro r hr
    have htot : (∑ i : Fin k', c i) = ∑ j : Fin nG, w j := by
      have h0 := hc_pref (k' - 1) (by omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
      have hlast_c : c lastIdx = ∑ j : Fin nG, if k' - 1 ≤ j.val then w j else 0 := by
        dsimp only [c, lastIdx]
        have hnot : ¬ (k' - 1) + 1 < k' := by omega
        simp [hnot]
      rw [hlast_c]
      have her : (∑ i ∈ Finset.univ.erase lastIdx, c i) =
          ∑ i : Fin k', if i.val < k' - 1 then c i else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext i
        have hi_lt : i.val < k' := i.isLt
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
          lastIdx, ne_eq, Fin.ext_iff]
        omega
      rw [her, h0, add_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : j.val < k' - 1
      · have hnot : ¬ k' - 1 ≤ j.val := by omega
        simp [hj, hnot]
      · have hge : k' - 1 ≤ j.val := by omega
        simp [hj, hge]
    have h1 : (∑ i : Fin k', if i.val < r then c i else 0) +
        (∑ i : Fin k', if r ≤ i.val then c i else 0) = ∑ i : Fin k', c i := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
      by_cases hi : i.val < r
      · have hnot : ¬ r ≤ i.val := by omega
        simp [hi, hnot]
      · have hge : r ≤ i.val := by omega
        simp [hi, hge]
    have h2 : (∑ j : Fin nG, if j.val < r then w j else 0) +
        (∑ j : Fin nG, if r ≤ j.val then w j else 0) = ∑ j : Fin nG, w j := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
      by_cases hj : j.val < r
      · have hnot : ¬ r ≤ j.val := by omega
        simp [hj, hnot]
      · have hge : r ≤ j.val := by omega
        simp [hj, hge]
    rw [hc_pref r hr, htot] at h1
    linarith
  -- Case split on whether `z (idx lastIdx) = 0` or `> 0`.
  by_cases hz0 : z (idx lastIdx) = 0
  · refine le_trans htail_collapse ?_
    have hv := hvert (k' - 1) (by omega)
    have hS_nn : 0 ≤ ∑ j : Fin nG, if k' - 1 ≤ j.val then w j else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hw_nn j; exact le_rfl]
    have hP_pow_nn : 0 ≤ P ^ ((1 : ℝ) / ((k' - (k' - 1) : ℕ) : ℝ)) :=
      Real.rpow_nonneg (le_of_lt hP_pos) _
    have hsum_le : (∑ i : Fin k', c i * z (idx i)) ≤
        ∑ j : Fin nG, if j.val < k' - 1 then w j else 0 := by
      rw [← hc_pref (k' - 1) (by omega)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx), hz0, mul_zero, zero_add]
      rw [← Finset.add_sum_erase _ (fun i : Fin k' => if i.val < k' - 1 then c i else 0)
        (Finset.mem_univ lastIdx)]
      have hlast0 : (if lastIdx.val < k' - 1 then c lastIdx else 0) = 0 := by
        simp [lastIdx]
      rw [hlast0, zero_add]
      apply Finset.sum_le_sum
      intro i hi
      have hlt : i.val < k' - 1 := by
        have hne : i.val ≠ k' - 1 := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        have := i.isLt; omega
      simp only [hlt, ↓reduceIte]
      calc
        c i * z (idx i) ≤ c i * 1 := mul_le_mul_of_nonneg_left (hz_le1 _) (hc_nn i)
        _ = c i := mul_one _
    have : 0 ≤ (∑ j : Fin nG, if k' - 1 ≤ j.val then w j else 0) *
        P ^ ((1 : ℝ) / ((k' - (k' - 1) : ℕ) : ℝ)) := mul_nonneg hS_nn hP_pow_nn
    linarith
  · -- All `z (idx i) > 0` for `i : Fin k'`.
    have hz_pos : ∀ i : Fin k', 0 < z (idx i) := by
      intro i
      have hlast_pos : 0 < z (idx lastIdx) := lt_of_le_of_ne (hz_nn _) (Ne.symm hz0)
      exact lt_of_lt_of_le hlast_pos (hz_anti (show (idx i).val ≤ (idx lastIdx).val by
        dsimp [idx, lastIdx]; omega))
    -- Case `P = 1`: vertex `r = 0` directly gives `∑ w ≤ B`.
    by_cases hP1 : P = 1
    · refine le_trans htail_collapse ?_
      have hv0 := hvert 0 hk1
      rw [hP1, Real.one_rpow, mul_one] at hv0
      have hpref0 : (∑ j : Fin nG, if j.val < 0 then w j else 0) = 0 := by simp
      have hsuff0 : (∑ j : Fin nG, if 0 ≤ j.val then w j else 0) = ∑ j : Fin nG, w j := by simp
      rw [hpref0, zero_add, hsuff0] at hv0
      have hle_sum : (∑ i : Fin k', c i * z (idx i)) ≤ ∑ j : Fin nG, w j := by
        rw [← hsuff0, ← hc_suff 0 hk1]
        apply Finset.sum_le_sum
        intro i _
        simp only [Nat.zero_le, ↓reduceIte]
        calc
          c i * z (idx i) ≤ c i * 1 := mul_le_mul_of_nonneg_left (hz_le1 _) (hc_nn i)
          _ = c i := mul_one _
      linarith
    · -- `0 < P < 1`, so `L := -Real.log P > 0`.
      have hP_lt1 : P < 1 := lt_of_le_of_ne hP_le1 hP1
      set L : ℝ := -Real.log P
      have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg hP_pos hP_lt1)
      let u : Fin k' → ℝ := fun i => -Real.log (z (idx i))
      have hu_nn : ∀ i : Fin k', 0 ≤ u i := fun i =>
        neg_nonneg.mpr (Real.log_nonpos (le_of_lt (hz_pos i)) (hz_le1 _))
      have hu_mono : Monotone u := by
        intro i j hij
        dsimp only [u]
        exact neg_le_neg (Real.log_le_log (hz_pos j) (hz_anti hij))
      have hu_sum_ge : L ≤ ∑ i : Fin k', u i := by
        have hlog_prod : Real.log (∏ i : Fin k', z (idx i)) = ∑ i : Fin k', Real.log (z (idx i)) :=
          Real.log_prod fun i _ => ne_of_gt (hz_pos i)
        have hprod_pos : 0 < ∏ i : Fin k', z (idx i) := Finset.prod_pos fun i _ => hz_pos i
        have hle := Real.log_le_log hprod_pos hprod
        rw [hlog_prod] at hle
        have hneg_sum : (∑ i : Fin k', u i) = -∑ i : Fin k', Real.log (z (idx i)) := by
          simp [u]
        linarith
      -- Scale `u` down to `u' i := (L / ∑ u) * u i` so `u' i ≤ u i`, `u'` monotone, `∑ u' = L`.
      set Usum := ∑ i : Fin k', u i
      have hUsum_pos : 0 < Usum := lt_of_lt_of_le hL_pos hu_sum_ge
      set scale := L / Usum
      have hscale_nn : 0 ≤ scale := div_nonneg (le_of_lt hL_pos) (le_of_lt hUsum_pos)
      have hscale_le1 : scale ≤ 1 := (div_le_one hUsum_pos).mpr hu_sum_ge
      let u' : Fin k' → ℝ := fun i => scale * u i
      have hu'_le : ∀ i : Fin k', u' i ≤ u i := fun i => by
        calc
          scale * u i ≤ 1 * u i := mul_le_mul_of_nonneg_right hscale_le1 (hu_nn i)
          _ = u i := one_mul _
      have hu'_nn : ∀ i : Fin k', 0 ≤ u' i := fun i => mul_nonneg hscale_nn (hu_nn i)
      have hu'_mono : Monotone u' := fun i j hij => mul_le_mul_of_nonneg_left (hu_mono hij) hscale_nn
      have hu'_sum : (∑ i : Fin k', u' i) = L := by
        dsimp only [u', scale]
        rw [← Finset.mul_sum]
        exact div_mul_cancel₀ L (ne_of_gt hUsum_pos)
      -- Abel convex combination weights `λ r := ((k' - r) * δ r) / L` and vertices `v r i`.
      let δ : Fin k' → ℝ := fun r =>
        if h0 : r.val = 0 then u' r else u' r - u' ⟨r.val - 1, by omega⟩
      have hδ_nn : ∀ r : Fin k', 0 ≤ δ r := by
        intro r; dsimp only [δ]; split_ifs with h0
        · exact hu'_nn r
        · exact sub_nonneg.mpr (hu'_mono (show (⟨r.val - 1, by omega⟩ : Fin k').val ≤ r.val by
            dsimp; omega))
      let lam : Fin k' → ℝ := fun r => ((k' - r.val : ℕ) : ℝ) * δ r / L
      have hlam_nn : ∀ r : Fin k', 0 ≤ lam r := fun r =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hδ_nn r)) (le_of_lt hL_pos)
      let v : Fin k' → Fin k' → ℝ := fun r i =>
        if r.val ≤ i.val then L / ((k' - r.val : ℕ) : ℝ) else 0
      -- Exact reconstruction `u' i = ∑ r, δ r` for `r ≤ i`, hence `u' i = ∑ r, lam r * v r i`.
      have hu'_eq_delta : ∀ i : Fin k', u' i = ∑ r : Fin k', if r.val ≤ i.val then δ r else 0 := by
        intro i
        have htele : ∀ m : ℕ, (hm : m < k') →
            u' ⟨m, hm⟩ = ∑ r : Fin k', if r.val ≤ m then δ r else 0 := by
          intro m
          induction m with
          | zero =>
              intro hm
              have h0 : (∑ r : Fin k', if r.val ≤ 0 then δ r else 0) = δ ⟨0, hm⟩ := by
                rw [Finset.sum_eq_single ⟨0, hm⟩]
                · simp
                · intro r _ hne
                  have hpos : ¬ r.val ≤ 0 := by
                    have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
                  simp [hpos]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              rw [h0]
              simp [δ]
          | succ m ih =>
              intro hm
              have hprev := ih (by omega)
              set idxM : Fin k' := ⟨m + 1, hm⟩
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxM)]
              have hrest : (∑ r ∈ Finset.univ.erase idxM, if r.val ≤ m + 1 then δ r else 0) =
                  ∑ r : Fin k', if r.val ≤ m then δ r else 0 := by
                rw [← Finset.add_sum_erase _ (fun r : Fin k' => if r.val ≤ m then δ r else 0)
                  (Finset.mem_univ idxM)]
                have hzero : (if idxM.val ≤ m then δ idxM else 0) = 0 := by
                  simp [idxM]
                rw [hzero, zero_add]
                apply Finset.sum_congr rfl
                intro r hr
                have hne : r.val ≠ m + 1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
                have hiff : r.val ≤ m + 1 ↔ r.val ≤ m := by omega
                simp [hiff]
              rw [hrest, ← hprev]
              have hcur : (if idxM.val ≤ m + 1 then δ idxM else 0) =
                  u' ⟨m + 1, hm⟩ - u' ⟨m, by omega⟩ := by
                simp [idxM, δ]
              rw [hcur]
              ring
        exact htele i.val i.isLt
      have hlam_sum : (∑ r : Fin k', lam r) = 1 := by
        have h1 : (∑ r : Fin k', ((k' - r.val : ℕ) : ℝ) * δ r) = ∑ i : Fin k', u' i := by
          have hcount : ∀ r : Fin k',
              ((k' - r.val : ℕ) : ℝ) * δ r = ∑ i : Fin k', if r.val ≤ i.val then δ r else 0 := by
            intro r
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard : (Finset.univ.filter fun i : Fin k' => r.val ≤ i.val).card = k' - r.val := by
              have hbij : (Finset.univ.filter fun i : Fin k' => r.val ≤ i.val).card =
                  (Finset.range (k' - r.val)).card := by
                refine Finset.card_bij (fun (i : Fin k') _ => i.val - r.val) ?_ ?_ ?_
                · intro i hi
                  have hle := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_range.mpr (by have := i.isLt; omega)
                · intro i₁ hi₁ i₂ hi₂ heq
                  have h1 := (Finset.mem_filter.mp hi₁).2
                  have h2 := (Finset.mem_filter.mp hi₂).2
                  exact Fin.ext (by omega)
                · intro j hj
                  have hlt := Finset.mem_range.mp hj
                  exact ⟨⟨r.val + j, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
              rw [hbij, Finset.card_range]
            exact_mod_cast hcard.symm
          simp_rw [hcount]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (hu'_eq_delta i).symm
        dsimp only [lam]
        rw [← Finset.sum_div, h1, hu'_sum, div_self (ne_of_gt hL_pos)]
      have hu'_conv : ∀ i : Fin k', -u' i = ∑ r : Fin k', lam r * (-v r i) := by
        intro i
        rw [hu'_eq_delta i, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [lam, v]
        split_ifs with hri
        · have hkr_pos : (0 : ℝ) < ((k' - r.val : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < k' - r.val by have := r.isLt; omega)
          field_simp [ne_of_gt hL_pos, ne_of_gt hkr_pos]
        · simp
      -- Apply Jensen's inequality on `Real.exp` for every `i : Fin k'`.
      have hjensen : ∀ i : Fin k', z (idx i) ≤ ∑ r : Fin k', lam r * Real.exp (-v r i) := by
        intro i
        have hzeq : z (idx i) = Real.exp (-u i) := by
          dsimp only [u]; rw [neg_neg, Real.exp_log (hz_pos i)]
        have hle_exp : z (idx i) ≤ Real.exp (-u' i) := by
          rw [hzeq]
          exact Real.exp_le_exp.mpr (neg_le_neg (hu'_le i))
        rw [hu'_conv i] at hle_exp
        have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
          (w := lam) (p := fun r => -v r i)
          (fun r _ => hlam_nn r) hlam_sum (fun _ _ => Set.mem_univ _)
        simp only [smul_eq_mul] at hconv
        exact le_trans hle_exp hconv
      -- Substitute into `∑ c_i z_i`, swap sums, and evaluate each vertex `r < k'`.
      refine le_trans htail_collapse ?_
      calc
        ∑ i : Fin k', c i * z (idx i)
            ≤ ∑ i : Fin k', c i * (∑ r : Fin k', lam r * Real.exp (-v r i)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hjensen i) (hc_nn i)
        _ = ∑ r : Fin k', lam r * (∑ i : Fin k', c i * Real.exp (-v r i)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro r _
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ ≤ ∑ r : Fin k', lam r * B := by
              apply Finset.sum_le_sum
              intro r _
              apply mul_le_mul_of_nonneg_left _ (hlam_nn r)
              -- Evaluate `∑ i, c i * exp(-v r i) = W_r + S_r * P^(1 / (k' - r))`.
              have hexp_P : Real.exp (-(L / ((k' - r.val : ℕ) : ℝ))) =
                  P ^ ((1 : ℝ) / ((k' - r.val : ℕ) : ℝ)) := by
                rw [Real.rpow_def_of_pos hP_pos]
                congr 1
                dsimp only [L]
                ring
              have hval : (∑ i : Fin k', c i * Real.exp (-v r i)) =
                  (∑ j : Fin nG, if j.val < r.val then w j else 0) +
                  (∑ j : Fin nG, if r.val ≤ j.val then w j else 0) *
                    P ^ ((1 : ℝ) / ((k' - r.val : ℕ) : ℝ)) := by
                rw [← hc_pref r.val r.isLt, ← hc_suff r.val r.isLt, Finset.sum_mul,
                    ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro i _
                dsimp only [v]
                by_cases hri : r.val ≤ i.val
                · have hnot : ¬ i.val < r.val := by omega
                  simp only [hri, hnot, ↓reduceIte, zero_add]
                  rw [hexp_P]
                · have hlt : i.val < r.val := by omega
                  simp only [hri, hlt, ↓reduceIte, neg_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
              rw [hval]
              exact hvert r.val r.isLt
        _ = (∑ r : Fin k', lam r) * B := (Finset.sum_mul _ _ _).symm
        _ = B := by rw [hlam_sum, one_mul]

/-- **Theorem B (Pure-`ℚ` rational-polynomial certificate soundness for mixed binary+graded
one-shot floored top-`k` products: `mixed_subhedge_certificate_sound`).**
Any `b` passing the finite rational check `MixedSubhedgeCertValid wB wG k M b` satisfies
`b + ∑ wB yB + ∑ wG yG ≤ flooredTopK k M (mix yB yG)` for EVERY binary `yB` and EVERY graded
`yG ∈ [0, 1]^nG`, including all-binary (`nG = 0`), `h = 0` (`rB ≥ k`), and exact grid edges. -/
theorem mixed_subhedge_certificate_sound {nB nG k M : ℕ}
    {wB : Fin nB → ℚ} {wG : Fin nG → ℚ} {b : ℚ}
    (hcert : MixedSubhedgeCertValid wB wG k M b)
    (yB : Fin nB → ℚ) (yG : Fin nG → ℚ)
    (hB : IsBinary yB) (hG : IsGraded yG) :
    b + (∑ i : Fin nB, wB i * yB i) + (∑ j : Fin nG, wG j * yG j) ≤
      flooredTopK k M (mix yB yG) := by
  rcases hcert with ⟨hM, hk1, hkn, hwB_nn, hwB_anti, hwG_nn, hwG_anti, hall1, hshort, hbins⟩
  have hk_card : k ≤ Fintype.card (Fin nB ⊕ Fin nG) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; exact hkn
  have hmix_gr : IsGraded (mix yB yG) := mix_isGraded hB hG
  have htop_bds := topKProd_bounds hk_card hmix_gr
  -- Case 1: `topKProd = 1` (exact upper grid boundary: `flooredTopK = 1`).
  by_cases htop1 : topKProd k (mix yB yG) = 1
  · have hfl1 : flooredTopK k M (mix yB yG) = 1 := by
      unfold flooredTopK
      rw [htop1, one_mul]
      have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
      have hfl : (⌊(M : ℚ)⌋ : ℚ) = (M : ℚ) := by
        have : ⌊((M : ℤ) : ℚ)⌋ = (M : ℤ) := Int.floor_intCast (M : ℤ)
        exact_mod_cast this
      rw [hfl, div_self hMq]
    rw [hfl1]
    have h1 : (∑ i, wB i * yB i) ≤ ∑ i, wB i :=
      Finset.sum_le_sum fun i _ => by
        calc wB i * yB i ≤ wB i * 1 := mul_le_mul_of_nonneg_left (hB.toGraded i).2 (hwB_nn i)
          _ = wB i := mul_one _
    have h2 : (∑ j, wG j * yG j) ≤ ∑ j, wG j :=
      Finset.sum_le_sum fun j _ => by
        calc wG j * yG j ≤ wG j * 1 := mul_le_mul_of_nonneg_left (hG j).2 (hwG_nn j)
          _ = wG j := mul_one _
    linarith
  · -- Case 2: `0 ≤ topKProd < 1`. Let `rB := count of 1s in yB`.
    set onesB := Finset.univ.filter fun i : Fin nB => yB i = 1
    set rB := onesB.card
    have hrB_le_nB : rB ≤ nB := by simpa using Finset.card_le_univ onesB
    -- Subcase 2a: `k ≤ rB` is impossible because `rB` binary 1s already force `topKProd = 1`!
    by_cases hrB_ge : k ≤ rB
    · exfalso
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hrB_ge
      let A' : Finset (Fin nB ⊕ Fin nG) := A.map ⟨Sum.inl, Sum.inl_injective⟩
      have hA'card : A'.card = k := by rw [Finset.card_map, hAcard]
      have hprod1 : (∏ x ∈ A', mix yB yG x) = 1 := by
        rw [Finset.prod_map]
        apply Finset.prod_eq_one
        intro i hi
        exact (Finset.mem_filter.mp (hAsub hi)).2
      have hge1 : 1 ≤ topKProd k (mix yB yG) := hprod1 ▸ prod_le_topKProd hA'card (mix yB yG)
      exact htop1 (le_antisymm htop_bds.2 hge1)
    · have hrB_lt : rB < k := lt_of_not_ge hrB_ge
      have hsumB_le : (∑ i : Fin nB, wB i * yB i) ≤ prefixSum wB rB :=
        binary_sum_le_prefixSum hwB_anti hB
      -- Subcase 2b: `nG < k - rB` (cannot reach `k` nonzero legs; `topKProd = 0` and `flooredTopK = 0`).
      by_cases hshortG : nG < k - rB
      · have hfl_nn : 0 ≤ flooredTopK k M (mix yB yG) := by
          unfold flooredTopK
          have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
          have hfl0 : (0 : ℤ) ≤ ⌊topKProd k (mix yB yG) * (M : ℚ)⌋ :=
            Int.floor_nonneg.mpr (mul_nonneg htop_bds.1 (le_of_lt hMq))
          exact div_nonneg (by exact_mod_cast hfl0) (le_of_lt hMq)
        have hsumG_le : (∑ j, wG j * yG j) ≤ ∑ j, wG j :=
          Finset.sum_le_sum fun j _ => by
            calc wG j * yG j ≤ wG j * 1 := mul_le_mul_of_nonneg_left (hG j).2 (hwG_nn j)
              _ = wG j := mul_one _
        have hsh := hshort rB hrB_le_nB hrB_lt hshortG
        linarith
      · -- Subcase 2c: `k' := k - rB` satisfies `1 ≤ k' ≤ nG`, and `0 ≤ topKProd < 1`.
        have hk'_le_nG : k - rB ≤ nG := le_of_not_gt hshortG
        set k' := k - rB
        have hk'1 : 1 ≤ k' := by omega
        have htop_lt1 : topKProd k (mix yB yG) < 1 := lt_of_le_of_ne htop_bds.2 htop1
        have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
        have hprodM_nn : 0 ≤ topKProd k (mix yB yG) * (M : ℚ) :=
          mul_nonneg htop_bds.1 (le_of_lt hMq)
        have hprodM_lt : topKProd k (mix yB yG) * (M : ℚ) < (M : ℚ) := by
          calc
            topKProd k (mix yB yG) * (M : ℚ) < 1 * (M : ℚ) :=
              mul_lt_mul_of_pos_right htop_lt1 hMq
            _ = (M : ℚ) := one_mul _
        set jInt : ℤ := ⌊topKProd k (mix yB yG) * (M : ℚ)⌋
        have hjInt_nn : 0 ≤ jInt := Int.floor_nonneg.mpr hprodM_nn
        set j : ℕ := jInt.toNat
        have hj_eq : (j : ℤ) = jInt := Int.toNat_of_nonneg hjInt_nn
        have hj_lt_M : j < M := by
          have hj_lt_q : (j : ℚ) < (M : ℚ) := by
            have h1 : (jInt : ℚ) ≤ topKProd k (mix yB yG) * (M : ℚ) := Int.floor_le _
            have h2 : (j : ℚ) = (jInt : ℚ) := by exact_mod_cast hj_eq
            linarith
          exact_mod_cast hj_lt_q
        have hfl_eq : flooredTopK k M (mix yB yG) = (j : ℚ) / (M : ℚ) := by
          unfold flooredTopK
          have h2 : (j : ℚ) = (jInt : ℚ) := by exact_mod_cast hj_eq
          rw [h2]
        have htop_lt_bin : topKProd k (mix yB yG) < ((j + 1 : ℚ) / (M : ℚ)) := by
          rw [lt_div_iff₀ hMq]
          have hlt := Int.lt_floor_add_one (topKProd k (mix yB yG) * (M : ℚ))
          have h2 : (j : ℚ) = (jInt : ℚ) := by exact_mod_cast hj_eq
          rw [h2]
          exact_mod_cast hlt
        -- Sort `yG` descending via `Tuple.sort` on `OrderDual` (using `yG` cast to `ℝ`).
        let yGr : Fin nG → ℝ := fun i => (yG i : ℝ)
        let wGr : Fin nG → ℝ := fun i => (wG i : ℝ)
        let σ : Equiv.Perm (Fin nG) := Tuple.sort (fun i => OrderDual.toDual (yGr i))
        have hz_anti : Antitone (yGr ∘ σ) := fun a b hab =>
          Tuple.monotone_sort (fun i => OrderDual.toDual (yGr i)) hab
        -- The top `k'` sorted graded coordinates combined with the `rB` binary 1s form a `k`-subset!
        have hprod_le_top : (∏ i : Fin k', yG (σ ⟨i.val, lt_of_lt_of_le i.isLt hk'_le_nG⟩)) ≤
            topKProd k (mix yB yG) := by
          let S_G : Finset (Fin nG) :=
            Finset.univ.image fun i : Fin k' => σ ⟨i.val, lt_of_lt_of_le i.isLt hk'_le_nG⟩
          have hSG_card : S_G.card = k' := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro a b hab
              have hfin : (⟨a.val, lt_of_lt_of_le a.isLt hk'_le_nG⟩ : Fin nG) =
                  ⟨b.val, lt_of_lt_of_le b.isLt hk'_le_nG⟩ := σ.injective hab
              exact Fin.ext (congrArg (fun x : Fin nG => x.val) hfin)
          let A_B : Finset (Fin nB ⊕ Fin nG) := onesB.map ⟨Sum.inl, Sum.inl_injective⟩
          let A_G : Finset (Fin nB ⊕ Fin nG) := S_G.map ⟨Sum.inr, Sum.inr_injective⟩
          have hdisj : Disjoint A_B A_G := by
            rw [Finset.disjoint_left]
            intro x hxB hxG
            rcases Finset.mem_map.mp hxB with ⟨_, _, rfl⟩
            rcases Finset.mem_map.mp hxG with ⟨_, _, heq⟩
            cases heq
          have hcardA : (A_B ∪ A_G).card = k := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hSG_card]
            omega
          have hprod_eq : (∏ x ∈ A_B ∪ A_G, mix yB yG x) =
              ∏ i : Fin k', yG (σ ⟨i.val, lt_of_lt_of_le i.isLt hk'_le_nG⟩) := by
            rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
            change (∏ i ∈ onesB, yB i) * (∏ j ∈ S_G, yG j) = _
            have h1 : (∏ i ∈ onesB, yB i) = 1 :=
              Finset.prod_eq_one fun i hi => (Finset.mem_filter.mp hi).2
            rw [h1, one_mul]
            rw [Finset.prod_image]
            intro a _ b _ hab
            have hfin : (⟨a.val, lt_of_lt_of_le a.isLt hk'_le_nG⟩ : Fin nG) =
                ⟨b.val, lt_of_lt_of_le b.isLt hk'_le_nG⟩ := σ.injective hab
            exact Fin.ext (congrArg (fun x : Fin nG => x.val) hfin)
          rw [← hprod_eq]
          exact prod_le_topKProd hcardA (mix yB yG)
        -- Cast to `ℝ`, apply rearrangement + `graded_prod_linear_bound`.
        have hmainR : (∑ i : Fin nG, wGr i * yGr i) ≤
            ((j : ℚ) / (M : ℚ) - prefixSum wB rB - b : ℚ) := by
          have hrearr := sum_mul_le_rearranged wGr yGr
            (fun a b hab => by dsimp only [wGr]; exact_mod_cast hwG_anti hab) σ hz_anti
          refine le_trans hrearr ?_
          set Pr : ℝ := (((j + 1 : ℚ) / (M : ℚ) : ℚ) : ℝ)
          have hPr_pos : 0 < Pr := by
            dsimp only [Pr]
            exact_mod_cast div_pos (by positivity : (0 : ℚ) < (j : ℚ) + 1) hMq
          have hPr_le1 : Pr ≤ 1 := by
            dsimp only [Pr]
            have hle : (j + 1 : ℚ) / (M : ℚ) ≤ 1 := by
              rw [div_le_one hMq]
              exact_mod_cast (show j + 1 ≤ M by omega)
            exact_mod_cast hle
          have hprodR : (∏ i : Fin k', (yGr ∘ σ) ⟨i.val, lt_of_lt_of_le i.isLt hk'_le_nG⟩) ≤ Pr := by
            have hleQ : (∏ i : Fin k', yG (σ ⟨i.val, lt_of_lt_of_le i.isLt hk'_le_nG⟩)) ≤
                (j + 1 : ℚ) / (M : ℚ) := le_trans hprod_le_top (le_of_lt htop_lt_bin)
            dsimp only [Pr, Function.comp, yGr]
            exact_mod_cast hleQ
          apply graded_prod_linear_bound hk'1 hk'_le_nG wGr (yGr ∘ σ) Pr _
            (fun i => by dsimp only [wGr]; exact_mod_cast hwG_nn i)
            (fun i => by dsimp only [Function.comp, yGr]; exact_mod_cast (hG (σ i)).1)
            (fun i => by dsimp only [Function.comp, yGr]; exact_mod_cast (hG (σ i)).2)
            hz_anti hPr_pos hPr_le1 hprodR
          intro rG hrG
          obtain ⟨hA_nn, hpow_le⟩ := hbins rB hrB_le_nB hrB_lt hk'_le_nG rG hrG j hj_lt_M
          set h := k' - rG
          have hh_pos : 0 < h := by omega
          have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hh_pos)
          set Ar : ℝ := (((j : ℚ) / (M : ℚ) - prefixSum wB rB - prefixSum wG rG - b : ℚ) : ℝ)
          set Sr : ℝ := (suffixSum wG rG : ℝ)
          have hAr_nn : 0 ≤ Ar := by dsimp only [Ar]; exact_mod_cast hA_nn
          have hSr_nn : 0 ≤ Sr := by
            dsimp only [Sr, suffixSum]
            exact_mod_cast Finset.sum_nonneg fun i _ => by
              split_ifs <;> [exact hwG_nn i; exact le_rfl]
          have hpowR : Pr * Sr ^ h ≤ Ar ^ h := by
            dsimp only [Pr, Sr, Ar]; exact_mod_cast hpow_le
          have hSP_pow : (Sr * Pr ^ ((1 : ℝ) / (h : ℝ))) ^ h = Pr * Sr ^ h := by
            rw [mul_pow, ← Real.rpow_natCast (Pr ^ ((1 : ℝ) / (h : ℝ))) h,
                ← Real.rpow_mul (le_of_lt hPr_pos)]
            have h1 : (1 : ℝ) / (h : ℝ) * (h : ℝ) = 1 := div_mul_cancel₀ 1 hh_ne
            rw [h1, Real.rpow_one, mul_comm]
          have hSP_le_A : Sr * Pr ^ ((1 : ℝ) / (h : ℝ)) ≤ Ar := by
            have hpow_le' : (Sr * Pr ^ ((1 : ℝ) / (h : ℝ))) ^ h ≤ Ar ^ h := by
              rw [hSP_pow]; exact hpowR
            exact le_of_pow_le_pow_left₀ (ne_of_gt hh_pos) hAr_nn hpow_le'
          have hpref_cast : (∑ i : Fin nG, if i.val < rG then wGr i else 0) =
              (prefixSum wG rG : ℝ) := by
            unfold prefixSum; push_cast
            apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp [wGr]
          have hsuff_cast : (∑ i : Fin nG, if rG ≤ i.val then wGr i else 0) = Sr := by
            dsimp only [Sr]; unfold suffixSum; push_cast
            apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp [wGr]
          rw [hpref_cast, hsuff_cast]
          have hAr_eq : Ar = ((j : ℚ) / (M : ℚ) - prefixSum wB rB - b : ℚ) - (prefixSum wG rG : ℝ) := by
            dsimp only [Ar]; push_cast; ring
          linarith
        have hmainQ : (∑ j : Fin nG, wG j * yG j) ≤ (j : ℚ) / (M : ℚ) - prefixSum wB rB - b := by
          dsimp only [wGr, yGr] at hmainR
          exact_mod_cast hmainR
        rw [hfl_eq]
        linarith

/-! ## 4. Concrete positive and adversarial controls -/

/-- **Adversarial control 1 (`negative_A_breaks_even_power_certificate`):**
Omitting the `0 ≤ A` guard before squaring (`h = 2`) lets negative `A = -1` satisfy
`((j + 1) / M) * S^2 = 1/100 ≤ 1 = A^2` while the resulting affine bound `b = +1` strictly
violates `flooredTopK 2 100 (0, 0) = 0`. -/
theorem negative_A_breaks_even_power_certificate :
    let M : ℕ := 100
    let j : ℕ := 0
    let S : ℚ := 1
    let b : ℚ := 1
    let A : ℚ := (j : ℚ) / (M : ℚ) - b
    A < 0 ∧ ((j + 1 : ℚ) / (M : ℚ)) * S ^ 2 ≤ A ^ 2 ∧
      flooredTopK 2 M (fun _ : Fin 2 => (0 : ℚ)) < b := by
  have htop0 : topKProd 2 (fun _ : Fin 2 => (0 : ℚ)) = 0 := by
    rw [topKProd_binary_eq (by simp) (fun _ => Or.inl rfl)]
    simp
  have hfl0 : flooredTopK 2 100 (fun _ : Fin 2 => (0 : ℚ)) = 0 := by
    unfold flooredTopK; rw [htop0]; simp
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hfl0]; norm_num

/-- **Control 2 (`final_floor_differs_from_per_leg_floor`):**
With `k = 2`, `M = 10` (`δ = 0.1`), and `y = (0.95, 0.95)`, flooring *only* after the final
product gives `⌊0.9025 * 10⌋ / 10 = 9/10`, strictly exceeding per-leg flooring
`⌊0.95 * 10⌋/10 * ⌊0.95 * 10⌋/10 = 81/100` (and floored again `8/10`). -/
theorem final_floor_differs_from_per_leg_floor :
    let y : Fin 2 → ℚ := fun _ => (95 : ℚ) / 100
    let perLegFlooredProd : ℚ :=
      ((⌊((95 : ℚ) / 100) * 10⌋ : ℚ) / 10) * ((⌊((95 : ℚ) / 100) * 10⌋ : ℚ) / 10)
    topKProd 2 y = (9025 : ℚ) / 10000 ∧
      flooredTopK 2 10 y = (9 : ℚ) / 10 ∧
      perLegFlooredProd = (81 : ℚ) / 100 ∧
      perLegFlooredProd < flooredTopK 2 10 y := by
  have htop : topKProd 2 (fun _ : Fin 2 => (95 : ℚ) / 100) = (9025 : ℚ) / 10000 := by
    have huniv : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 2))) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_card S (by simpa using h), fun h => by rw [h]; simp⟩
    unfold topKProd
    rw [huniv]
    simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton, Fin.prod_univ_two]
    norm_num
  have hfl : flooredTopK 2 10 (fun _ : Fin 2 => (95 : ℚ) / 100) = (9 : ℚ) / 10 := by
    unfold flooredTopK
    rw [htop]
    push_cast
    have h1 : ⌊((9025 : ℚ) / 10000) * 10⌋ = 9 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [h1]; norm_num
  have hper : ((⌊((95 : ℚ) / 100) * 10⌋ : ℚ) / 10) *
      ((⌊((95 : ℚ) / 100) * 10⌋ : ℚ) / 10) = (81 : ℚ) / 100 := by
    have h1 : ⌊((95 : ℚ) / 100) * 10⌋ = 9 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [h1]; norm_num
  refine ⟨htop, hfl, hper, ?_⟩
  rw [hfl, hper]; norm_num

/-- **Control 3 (`exact_grid_edge_and_strict_below`):**
For `n = 3, k = 2, M = 100`, at the exact grid edge `y = (7/10, 7/10, 7/10)`, `topKProd = 49/100`
and `flooredTopK = 49/100`; stepping strictly below to `y' = (6999/10000, ...)` drops
`flooredTopK` by a full cent to `48/100`. -/
theorem exact_grid_edge_and_strict_below :
    let yEdge : Fin 3 → ℚ := fun _ => (7 : ℚ) / 10
    let yBelow : Fin 3 → ℚ := fun _ => (6999 : ℚ) / 10000
    topKProd 2 yEdge = (49 : ℚ) / 100 ∧
      flooredTopK 2 100 yEdge = (49 : ℚ) / 100 ∧
      flooredTopK 2 100 yBelow = (48 : ℚ) / 100 := by
  have hconst : ∀ (c : ℚ), 0 ≤ c → topKProd 2 (fun _ : Fin 3 => c) = c * c := by
    intro c _
    apply le_antisymm
    · rw [topKProd_le_iff (by simp)]
      intro A hA
      rw [Finset.prod_const, hA, sq]
    · have hA : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have hle := prod_le_topKProd hA (fun _ : Fin 3 => c)
      rw [Finset.prod_const, hA] at hle
      simpa [sq] using hle
  have h1 : topKProd 2 (fun _ : Fin 3 => (7 : ℚ) / 10) = (49 : ℚ) / 100 := by
    rw [hconst _ (by norm_num)]; norm_num
  have h2 : topKProd 2 (fun _ : Fin 3 => (6999 : ℚ) / 10000) = (48986001 : ℚ) / 100000000 := by
    rw [hconst _ (by norm_num)]; norm_num
  refine ⟨h1, ?_, ?_⟩
  · unfold flooredTopK; rw [h1]; push_cast
    have : ⌊((49 : ℚ) / 100) * 100⌋ = 49 := by rw [Int.floor_eq_iff]; norm_num
    rw [this]; norm_num
  · unfold flooredTopK; rw [h2]; push_cast
    have : ⌊((48986001 : ℚ) / 100000000) * 100⌋ = 48 := by rw [Int.floor_eq_iff]; norm_num
    rw [this]; norm_num

/-- **Control 4 (`all_binary_subhedge_exact`):**
All-binary `nB = 3, nG = 0, k = 2, M = 100` (`h = 0` / insufficient-graded regime only):
`wB = (1/2, 1/2, 1/2)`, `b = -1/2` passes `MixedSubhedgeCertValid` and proves the exact
binary `1-MISS` subhedge `-1/2 + (1/2)(y0 + y1 + y2) ≤ flooredTopK 2 100` for every binary input. -/
theorem all_binary_subhedge_exact :
    let wB : Fin 3 → ℚ := fun _ => (1 : ℚ) / 2
    let wG : Fin 0 → ℚ := Fin.elim0
    MixedSubhedgeCertValid wB wG 2 100 (-(1 : ℚ) / 2) := by
  dsimp only [MixedSubhedgeCertValid]
  refine ⟨by omega, by omega, by omega,
    fun _ => by norm_num, fun _ _ _ => le_rfl,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_three]
  · intro rB _ hrB_lt _
    have hr1 : rB = 0 ∨ rB = 1 := by omega
    rcases hr1 with rfl | rfl <;> norm_num [prefixSum, Fin.sum_univ_three]
  · intro rB _ hrB_lt hle
    omega

/-- **Control 5 (`mixed_tighter_than_all_graded`):**
With `k = 2, M = 100`, uniform weights `1/2`, and `b = -505/1000`:
- Mixed `2 binary + 1 graded` (`nB = 2, nG = 1`) **passes** `MixedSubhedgeCertValid` (hence holds
  for all binary `yB` and graded `yG ∈ [0, 1]`),
- Pure `3 graded` (`nB = 0, nG = 3`) **fails** at `y = (7/10, 7/10, 7/10)` (`0.545 > 0.49`). -/
theorem mixed_tighter_than_all_graded :
    let wB : Fin 2 → ℚ := fun _ => (1 : ℚ) / 2
    let wG1 : Fin 1 → ℚ := fun _ => (1 : ℚ) / 2
    let b : ℚ := -(505 : ℚ) / 1000
    MixedSubhedgeCertValid wB wG1 2 100 b ∧
      flooredTopK 2 100 (fun _ : Fin 3 => (7 : ℚ) / 10) <
        b + ∑ _i : Fin 3, ((1 : ℚ) / 2) * ((7 : ℚ) / 10) := by
  constructor
  · dsimp only [MixedSubhedgeCertValid]
    refine ⟨by omega, by omega, by omega,
      fun _ => by norm_num, fun _ _ _ => le_rfl,
      fun _ => by norm_num, fun _ _ _ => le_rfl, ?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_two]
    · intro rB _ hrB_lt hshort
      have hr0 : rB = 0 := by omega
      subst hr0
      norm_num [prefixSum, Fin.sum_univ_two]
    · intro rB _ hrB_lt hge rG hrG j hj
      have hr1 : rB = 1 := by omega
      have hrG0 : rG = 0 := by omega
      subst hr1; subst hrG0
      have hprefB : prefixSum (fun _ : Fin 2 => (1 : ℚ) / 2) 1 = (1 : ℚ) / 2 := by
        norm_num [prefixSum, Fin.sum_univ_two]
      have hprefG : prefixSum (fun _ : Fin 1 => (1 : ℚ) / 2) 0 = 0 := by
        norm_num [prefixSum]
      have hsuffG : suffixSum (fun _ : Fin 1 => (1 : ℚ) / 2) 0 = (1 : ℚ) / 2 := by
        norm_num [suffixSum]
      rw [hprefB, hprefG, hsuffG]
      have hj_nn : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
      constructor <;> linarith
  · rw [exact_grid_edge_and_strict_below.2.1]
    norm_num [Fin.sum_univ_three]

/-- **Control 6 (`tied_kth_rank_tail_exact`):**
With a whole tied tail at the `k`-th rank (`n = 4, k = 2, M = 100`, `y = (9/10, 7/10, 7/10, 7/10)`),
`topKProd 2 y = 63/100` and `flooredTopK 2 100 y = 63/100` (exact interior grid boundary). -/
theorem tied_kth_rank_tail_exact :
    let y : Fin 4 → ℚ := fun i => if i = 0 then (9 : ℚ) / 10 else (7 : ℚ) / 10
    topKProd 2 y = (63 : ℚ) / 100 ∧ flooredTopK 2 100 y = (63 : ℚ) / 100 := by
  let y : Fin 4 → ℚ := fun i => if i = 0 then (9 : ℚ) / 10 else (7 : ℚ) / 10
  have htop : topKProd 2 y = (63 : ℚ) / 100 := by
    apply le_antisymm
    · rw [topKProd_le_iff (by simp)]
      intro A hA
      by_cases h0 : (0 : Fin 4) ∈ A
      · rw [← Finset.mul_prod_erase A y h0]
        have hcard1 : (A.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0, hA]
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
        have hjne : j ≠ 0 := by
          have : j ∈ A.erase 0 := by rw [hj]; exact Finset.mem_singleton_self j
          exact (Finset.mem_erase.mp this).1
        rw [hj, Finset.prod_singleton]
        simp [y, hjne]; norm_num
      · have hall : ∀ i ∈ A, y i = (7 : ℚ) / 10 := by
          intro i hi
          have hine : i ≠ 0 := fun h => h0 (h ▸ hi)
          simp [y, hine]
        rw [Finset.prod_congr rfl hall, Finset.prod_const, hA]
        norm_num
    · have hA : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      have hle := prod_le_topKProd hA y
      have hval : (∏ i ∈ ({0, 1} : Finset (Fin 4)), y i) = (63 : ℚ) / 100 := by
        rw [Finset.prod_pair (by decide)]; norm_num [y]
      linarith
  refine ⟨htop, ?_⟩
  unfold flooredTopK; rw [htop]; push_cast
  have : ⌊((63 : ℚ) / 100) * 100⌋ = 63 := by rw [Int.floor_eq_iff]; norm_num
  rw [this]; norm_num

end SemArb.World.MixedRankProduct
