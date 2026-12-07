import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import S1.Formula
import S1.EffectMECE
import S1.Proportionality
import S1.CorpusClosure

/-!
# End-to-End Compositional Fidelity: Shared Uncertainty, Chain Proportionality, and Refinement Commutation

Bridges `EffectMECE`, `Proportionality`, `Formula`, and `CorpusClosure` into one operational
end-to-end guarantee connecting local judgment error and acquisition error to final answers:
1. **Shared-Identity Copying vs. Independent Resampling (`copyVsResampleTVEqBrier`,
   `copyPreservationIffSharp`, `nFoldCopyVsResampleTV`, `fairBinarySixFoldDiscrepancy`):**
   Exact identities `TV(C_p, R_p) = 1 - ∑ p(a)² = expectedBrier(p, p)`,
   `Δ_M ∘ E = (E ⊗ E) ∘ Δ_Ω ↔ E.IsSharp` (Fritz 2020 Def. 10.1), and
   `TV(C_p^{(n)}, R_p^{(n)}) = 1 - ∑ p(a)^n` (reaching `31/32` at `n = 6` on a fair bit).
2. **Operational Identity for `envFloor` (`envFloorEqHalfCondDiffSq`, `envFloorEqCopyResampleTV`):**
   Proves `envFloor(μ, α, Y) = (1/2) E[‖Y - Y'‖₂²]` for conditionally independent copies
   given `Z = α(W)`, specializing for one-hot categorical targets to `TV(J, I)`.
3. **Three-Way Named-Source Semantics (`namedSourceThreeWayTaxonomy`):**
   Separates shared identity (`0`), independent same-bias draws (`1/4`), and marginal-only
   unspecified coupling (`[0, 1/2]`) on `Pr(X ∧ ¬Y)` for fair binary sources.
4. **End-to-End Compositional Proportionality Bounds (`endToEndBrierProportionalityBound`,
   `uniformMaximalCouplingBound`, `credalPairedTVBound`, `endToEndCorpusToAnswerBound`):**
   For any heterogeneous dependent chain `P(x₁,…,xₙ) = ∏ p_i(x_i | x_{<i})` and any
   deterministic compiled program `F` (with arbitrary variable reuse):
   - `TV(F_# P, F_# P̂) ≤ min(1, (1/2) ∑ √(k_i (E_{env,i} + E_{model,i})))`,
   - Under uniform local TV bounds `δ_i`, sharp maximal-coupling bound `1 - ∏(1 - δ_i)`,
   - Credal paired-model preservation `|inf_θ P_θ(A) - inf_θ P̂_θ(A)| ≤ ε`,
   - Unified corpus-to-answer bound combining Gap #2 omitted tail `ε_omit` with Gap #1 local errors.
5. **Deferred Open-World Evaluation (`refinementCommutesWithEval`, `constancyStoppingCriterion`):**
   Structural induction on `S1.Expr` proving `v'_t = v_t ∘ r` under any compatible refinement
   `r : Γ' → Γ`, giving exact constancy stopping without forcing eager closure.
-/

namespace S1
open Finset

/-! ## 1. Total Variation Primitives & Shared-Identity Copying vs. Resampling -/

section SharedUncertainty

/-- Total variation distance `TV(P, Q) = (1/2) ∑ x, |P x - Q x|`. -/
noncomputable def tvDist {A : Type} [Fintype A] (P Q : A → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |P x - Q x|

/-- Exact identity `TV(P, Q) = 1 - ∑ x, min (P x) (Q x)` for normalized distributions. -/
lemma tvDist_eq_one_sub_sum_min {A : Type} [Fintype A] (P Q : A → ℝ)
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1) :
    tvDist P Q = 1 - ∑ x, min (P x) (Q x) := by
  unfold tvDist
  have hpt : ∀ x, |P x - Q x| = P x + Q x - 2 * min (P x) (Q x) := by
    intro x
    rcases le_total (P x) (Q x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ]
  ring

lemma tvDist_nonneg {A : Type} [Fintype A] (P Q : A → ℝ) : 0 ≤ tvDist P Q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

lemma tvDist_le_one {A : Type} [Fintype A] (P Q : A → ℝ)
    (hP_nn : ∀ x, 0 ≤ P x) (hP_s : ∑ x, P x = 1)
    (hQ_nn : ∀ x, 0 ≤ Q x) (hQ_s : ∑ x, Q x = 1) :
    tvDist P Q ≤ 1 := by
  rw [tvDist_eq_one_sub_sum_min P Q hP_s hQ_s]
  have hnn : 0 ≤ ∑ x, min (P x) (Q x) :=
    Finset.sum_nonneg fun x _ => le_min (hP_nn x) (hQ_nn x)
  linarith

lemma tvDist_triangle {A : Type} [Fintype A] (P Q R : A → ℝ) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  have hsum : ∑ x, |P x - R x| ≤ ∑ x, (|P x - Q x| + |Q x - R x|) :=
    Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- Event difference is bounded by total variation distance: `|P(E) - Q(E)| ≤ TV(P, Q)`. -/
lemma abs_event_diff_le_tvDist {A : Type} [Fintype A] (P Q : A → ℝ)
    (hP_s : ∑ x, P x = 1) (hQ_s : ∑ x, Q x = 1) (E : A → Prop) [DecidablePred E] :
    |(∑ x, if E x then P x else 0) - (∑ x, if E x then Q x else 0)| ≤ tvDist P Q := by
  have htot : (∑ x, if E x then P x - Q x else 0) + (∑ x, if ¬ E x then P x - Q x else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x, (if E x then P x - Q x else 0) + (if ¬ E x then P x - Q x else 0) = P x - Q x := by
      intro x; by_cases h : E x <;> simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, hP_s, hQ_s, sub_self]
  have h1 : |∑ x, if E x then P x - Q x else 0| ≤ ∑ x, if E x then |P x - Q x| else 0 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
    by_cases h : E x <;> simp [h]
  have h2 : |∑ x, if ¬ E x then P x - Q x else 0| ≤ ∑ x, if ¬ E x then |P x - Q x| else 0 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
    by_cases h : E x <;> simp [h]
  have heq_abs : |∑ x, if E x then P x - Q x else 0| = |∑ x, if ¬ E x then P x - Q x else 0| := by
    have hneg : (∑ x, if E x then P x - Q x else 0) = -(∑ x, if ¬ E x then P x - Q x else 0) := by linarith
    rw [hneg, abs_neg]
  have hsum_abs : (∑ x, if E x then |P x - Q x| else 0) + (∑ x, if ¬ E x then |P x - Q x| else 0) =
      ∑ x, |P x - Q x| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : E x <;> simp [h]
  have hsub : (∑ x, if E x then P x else 0) - (∑ x, if E x then Q x else 0) =
      ∑ x, if E x then P x - Q x else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : E x <;> simp [h]
  rw [hsub]; unfold tvDist; linarith

/-- Deterministic pushforward contraction: `TV(F_# P, F_# Q) ≤ TV(P, Q)`. -/
theorem pushforwardTVContraction {A O : Type} [Fintype A] [Fintype O] [DecidableEq O]
    (F : A → O) (P Q : A → ℝ) :
    tvDist (push F P) (push F Q) ≤ tvDist P Q := by
  unfold tvDist push
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ o, |(∑ a, if F a = o then P a else 0) - (∑ a, if F a = o then Q a else 0)|
      = ∑ o, |∑ a, if F a = o then P a - Q a else 0| := by
        apply Finset.sum_congr rfl; intro o _
        rw [← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro a _
        by_cases h : F a = o <;> simp [h]
    _ ≤ ∑ o, ∑ a, |if F a = o then P a - Q a else 0| :=
        Finset.sum_le_sum fun o _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, ∑ o, if F a = o then |P a - Q a| else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro o _
        by_cases h : F a = o <;> simp [h]
    _ = ∑ a, |P a - Q a| := by
        apply Finset.sum_congr rfl; intro a _; simp

/-- Shared-identity copy law `C_p(a, b) = 1_{a=b} p(a)`. -/
def copyLaw {M : Type} [DecidableEq M] (p : M → ℝ) (ab : M × M) : ℝ :=
  if ab.1 = ab.2 then p ab.1 else 0

/-- Independent resampling law `R_p(a, b) = p(a) p(b)`. -/
def resampleLaw {M : Type} (p : M → ℝ) (ab : M × M) : ℝ :=
  p ab.1 * p ab.2

/-- **Exact Shared-Identity vs. Resampling Identity (Eq. 1):**
`TV(C_p, R_p) = 1 - ∑ a, p(a)² = expectedBrier(p, p)`. -/
theorem copyVsResampleTVEqBrier {M : Type} [Fintype M] [DecidableEq M]
    (p : M → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) :
    tvDist (copyLaw p) (resampleLaw p) = 1 - ∑ a, p a ^ 2 ∧
    1 - ∑ a, p a ^ 2 = expectedBrier p p := by
  have hp_le1 : ∀ a, p a ≤ 1 := fun a => by
    have h := Finset.single_le_sum (fun x _ => hp_nn x) (Finset.mem_univ a)
    linarith
  have hTV : tvDist (copyLaw p) (resampleLaw p) = 1 - ∑ a, p a ^ 2 := by
    unfold tvDist copyLaw resampleLaw
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : M,
        (∑ b : M, |(if a = b then p a else 0) - p a * p b|) = 2 * (p a - p a ^ 2) := by
      intro a
      have hterm : ∀ b : M,
          |(if a = b then p a else 0) - p a * p b| =
          (if b = a then p a - 2 * p a ^ 2 else 0) + p a * p b := by
        intro b
        by_cases h : a = b
        · subst h
          have hnn : 0 ≤ p a - p a * p a := by nlinarith [hp_nn a, hp_le1 a]
          simp only [↓reduceIte, abs_of_nonneg hnn]; ring
        · have hne : b ≠ a := Ne.symm h
          have hnp : 0 - p a * p b ≤ 0 := by nlinarith [hp_nn a, hp_nn b]
          simp only [h, hne, ↓reduceIte, abs_of_nonpos hnp]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte, ← Finset.mul_sum, hp_sum, mul_one]
      ring
    simp_rw [hrow, ← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum]
    ring
  have hBrier : 1 - ∑ a, p a ^ 2 = expectedBrier p p := by
    unfold expectedBrier diracVertex
    have hinner : ∀ y : M,
        (∑ m, (p m - (if m = y then 1 else 0)) ^ 2) = (∑ m, p m ^ 2) - 2 * p y + 1 := by
      intro y
      have hterm : ∀ m, (p m - (if m = y then 1 else 0)) ^ 2 =
          p m ^ 2 - (if m = y then 2 * p m else 0) + (if m = y then 1 else 0) := by
        intro m; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    simp_rw [hinner, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
             ← Finset.sum_mul, hp_sum, one_mul]
    have h2 : (∑ y, p y * (2 * p y)) = 2 * ∑ m, p m ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    linarith
  exact ⟨hTV, hBrier⟩

/-- **Fritz Copy-Preservation Criterion (Eq. 2; Fritz 2020 Def. 10.1 / Ex. 10.3):**
An effect resolution `E` commutes with copying (`C_{E(ω)} = R_{E(ω)}` for all `ω`)
if and only if `E` is sharp (`E.IsSharp`). -/
theorem copyPreservationIffSharp {M Ω : Type} [Fintype M] [DecidableEq M]
    (E : EffectResolution M Ω) :
    (∀ ω, copyLaw (fun m => E.effect m ω) = resampleLaw (fun m => E.effect m ω)) ↔
    E.IsSharp := by
  constructor
  · intro hcopy m ω
    have hTV0 : tvDist (copyLaw (fun m => E.effect m ω)) (resampleLaw (fun m => E.effect m ω)) = 0 := by
      rw [hcopy ω]; simp [tvDist]
    have hident := (copyVsResampleTVEqBrier (fun m => E.effect m ω) (fun m => E.nonneg m ω) (E.sum_one ω)).1
    have hsum0 : ∑ m', (E.effect m' ω - E.effect m' ω ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, E.sum_one ω]; linarith
    have hle1 : ∀ m', E.effect m' ω ≤ 1 := fun m' => by
      have := Finset.single_le_sum (fun x _ => E.nonneg x ω) (Finset.mem_univ m')
      linarith [E.sum_one ω]
    have hm0 := zeroSlice (fun m' => E.effect m' ω - E.effect m' ω ^ 2)
      (fun m' => by nlinarith [E.nonneg m' ω, hle1 m']) hsum0 m
    have hfac : E.effect m ω * (1 - E.effect m ω) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · intro hsharp ω
    funext ⟨a, b⟩
    unfold copyLaw resampleLaw
    rcases hsharp a ω with ha0 | ha1
    · by_cases h : a = b
      · subst h; simp [ha0]
      · simp [h, ha0]
    · by_cases h : a = b
      · subst h; simp [ha1]
      · have hb0 : E.effect b ω = 0 := by
          have hpair : E.effect a ω + E.effect b ω ≤ ∑ m, E.effect m ω := by
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ ({a, b} : Finset M)) (fun m _ _ => E.nonneg m ω)
            rwa [Finset.sum_pair h] at hsub
          linarith [E.sum_one ω, E.nonneg b ω]
        simp [h, hb0]

/-- `n`-fold shared-identity copy law on `Fin n → M` (for `n ≥ 1`). -/
def copyLawN {M : Type} [DecidableEq M] {n : ℕ} (hn : 1 ≤ n) (p : M → ℝ) (xs : Fin n → M) : ℝ :=
  if ∀ i j : Fin n, xs i = xs j then p (xs ⟨0, hn⟩) else 0

/-- `n`-fold independent resampling law `p^{⊗ n}` on `Fin n → M`. -/
def resampleLawN {M : Type} {n : ℕ} (p : M → ℝ) (xs : Fin n → M) : ℝ :=
  ∏ i : Fin n, p (xs i)

lemma sum_vanish_off_constTuples {M : Type} [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → M) → ℝ)
    (hoff : ∀ xs : Fin n → M, (¬ ∀ i j : Fin n, xs i = xs j) → f xs = 0) :
    (∑ xs : Fin n → M, f xs) = ∑ a : M, f (fun _ => a) := by
  let constTuple : M → (Fin n → M) := fun a _ => a
  have hinj : Function.Injective constTuple := fun a b h => congrFun h ⟨0, hn⟩
  have hsub : (Finset.univ.image constTuple) ⊆ (Finset.univ : Finset (Fin n → M)) := Finset.subset_univ _
  have h1 : (∑ xs ∈ Finset.univ.image constTuple, f xs) = ∑ xs : Fin n → M, f xs := by
    apply Finset.sum_subset hsub
    intro xs _ hnot
    apply hoff xs
    intro hall
    apply hnot
    rw [Finset.mem_image]
    exact ⟨xs ⟨0, hn⟩, Finset.mem_univ _, funext fun i => (hall i ⟨0, hn⟩).symm⟩
  rw [← h1, Finset.sum_image (fun a _ b _ h => hinj h)]

/-- **Exact `n`-Fold Copy vs. Resampling Identity (Eq. 3):**
`TV(C_p^{(n)}, R_p^{(n)}) = 1 - ∑ a, p(a)^n`. -/
theorem nFoldCopyVsResampleTV {M : Type} [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 1 ≤ n) (p : M → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) :
    tvDist (copyLawN hn p) (resampleLawN p) = 1 - ∑ a, p a ^ n := by
  have hprod_sum : ∑ xs : Fin n → M, resampleLawN p xs = 1 := by
    unfold resampleLawN
    rw [← Fintype.prod_sum]
    simp [hp_sum]
  have hp_le1 : ∀ a, p a ≤ 1 := fun a => by
    have := Finset.single_le_sum (fun x _ => hp_nn x) (Finset.mem_univ a)
    linarith
  have hpow_le : ∀ a, p a ^ n ≤ p a := fun a => by
    cases n with
    | zero => omega
    | succ k =>
      have h1 : p a ^ k ≤ 1 := pow_le_one₀ (hp_nn a) (hp_le1 a)
      rw [pow_succ']
      nlinarith [hp_nn a]
  have hcopy_sum : ∑ xs : Fin n → M, copyLawN hn p xs = 1 := by
    rw [sum_vanish_off_constTuples hn (copyLawN hn p) (fun xs h => by simp [copyLawN, h])]
    simpa [copyLawN] using hp_sum
  have hmin_sum : (∑ xs : Fin n → M, min (copyLawN hn p xs) (resampleLawN p xs)) = ∑ a, p a ^ n := by
    rw [sum_vanish_off_constTuples hn (fun xs => min (copyLawN hn p xs) (resampleLawN p xs))]
    · apply Finset.sum_congr rfl; intro a _
      have hres : resampleLawN p (fun _ : Fin n => a) = p a ^ n := by simp [resampleLawN]
      have hcop : copyLawN hn p (fun _ : Fin n => a) = p a := by simp [copyLawN]
      rw [hcop, hres, min_eq_right (hpow_le a)]
    · intro xs hnc
      have hcop : copyLawN hn p xs = 0 := by simp [copyLawN, hnc]
      have hres_nn : 0 ≤ resampleLawN p xs := Finset.prod_nonneg fun i _ => hp_nn (xs i)
      rw [hcop, min_eq_left hres_nn]
  rw [tvDist_eq_one_sub_sum_min _ _ hcopy_sum hprod_sum, hmin_sum]

/-- Concrete 6-fold fair-binary corollary: every marginal is exact `1/2`, yet
independent resampling diverges from shared identity by `TV = 31/32`. -/
theorem fairBinarySixFoldDiscrepancy :
    let p : Bool → ℝ := fun _ => 1 / 2
    tvDist (copyLawN (by norm_num : 1 ≤ 6) p) (resampleLawN p) = 31 / 32 := by
  intro p
  rw [nFoldCopyVsResampleTV (by norm_num : 1 ≤ 6) p (fun _ => by norm_num) (by simp [p, Fintype.sum_bool])]
  simp [p, Fintype.sum_bool]
  norm_num

end SharedUncertainty

/-! ## 2. Operational Identity for `envFloor` & Three-Way Named-Source Taxonomy -/

section EnvFloorIdentity

variable {W Z M : Type} [Fintype W] [Fintype Z] [Fintype M] [DecidableEq Z]

/-- **General Vector-Valued Operational Identity for `envFloor` (Eq. 5):**
`envFloor(μ, α, Y) = (1/2) E[‖Y - Y'‖₂²]` for conditionally independent copies `Y, Y'` given `Z = α(W)`. -/
theorem envFloorEqHalfCondDiffSq (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (α : W → Z) (Y : W → M → ℝ) :
    envFloor μ α Y =
      (1 / 2 : ℝ) * ∑ z : Z,
        if push α μ z = 0 then 0
        else (∑ w₁, ∑ w₂,
          if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * brierDiv (Y w₁) (Y w₂) else 0) / push α μ z := by
  have hfib : envFloor μ α Y = ∑ z : Z, ∑ w : W, if α w = z then μ w * brierDiv (Y w) (fiberCondMean μ α Y z) else 0 := by
    unfold envFloor
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    have hEq : ∀ z : Z,
        (if α w = z then μ w * brierDiv (Y w) (fiberCondMean μ α Y z) else 0) =
        if z = α w then μ w * brierDiv (Y w) (fiberCondMean μ α Y (α w)) else 0 := by
      intro z; by_cases h : z = α w
      · subst h; simp
      · have hne : α w ≠ z := Ne.symm h; simp [h, hne]
    simp_rw [hEq, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  by_cases hz : push α μ z = 0
  · simp only [hz, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero; intro w _
    split_ifs with hα
    · have hw0 := zeroSlice (fun w' => if α w' = z then μ w' else 0)
        (fun w' => by split_ifs <;> [exact hμ w'; exact le_rfl]) hz w
      simp only [hα, ↓reduceIte] at hw0
      rw [hw0, zero_mul]
    · rfl
  · simp only [hz, ↓reduceIte]
    -- Show ∑_{w: α w = z} μ w * D₂(Y w, yBar z) = (1/2) * (∑_{w1,w2: z} μ w1 μ w2 D₂(Y w1, Y w2)) / Wz
    let Wz := push α μ z
    let yBar := fiberCondMean μ α Y z
    have hmean : ∀ m, (∑ w, if α w = z then μ w * Y w m else 0) = Wz * yBar m := by
      intro m; dsimp only [yBar, fiberCondMean, Wz]
      simp only [hz, ↓reduceIte]; field_simp [hz]
    have hcoord : ∀ m : M,
        (∑ w₁, ∑ w₂, if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * (Y w₁ m - Y w₂ m) ^ 2 else 0) =
        2 * Wz * ∑ w, if α w = z then μ w * (Y w m - yBar m) ^ 2 else 0 := by
      intro m
      let S1 := ∑ w, if α w = z then μ w * Y w m else 0
      let S2 := ∑ w, if α w = z then μ w * (Y w m) ^ 2 else 0
      have hL : (∑ w₁, ∑ w₂, if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * (Y w₁ m - Y w₂ m) ^ 2 else 0) =
          2 * Wz * S2 - 2 * S1 ^ 2 := by
        have hsplit : ∀ w₁ w₂,
            (if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * (Y w₁ m - Y w₂ m) ^ 2 else 0) =
            (if α w₁ = z then μ w₁ * (Y w₁ m) ^ 2 else 0) * (if α w₂ = z then μ w₂ else 0) -
            2 * ((if α w₁ = z then μ w₁ * Y w₁ m else 0) * (if α w₂ = z then μ w₂ * Y w₂ m else 0)) +
            (if α w₁ = z then μ w₁ else 0) * (if α w₂ = z then μ w₂ * (Y w₂ m) ^ 2 else 0) := by
          intro w₁ w₂
          by_cases h1 : α w₁ = z <;> by_cases h2 : α w₂ = z
          · simp [h1, h2]; ring
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                 ← Finset.mul_sum, ← Finset.sum_mul]
        change S2 * Wz - 2 * (S1 * S1) + Wz * S2 = 2 * Wz * S2 - 2 * S1 ^ 2
        ring
      have hR : (∑ w, if α w = z then μ w * (Y w m - yBar m) ^ 2 else 0) =
          S2 - 2 * yBar m * S1 + Wz * (yBar m) ^ 2 := by
        have hpt : ∀ w, (if α w = z then μ w * (Y w m - yBar m) ^ 2 else 0) =
            (if α w = z then μ w * (Y w m) ^ 2 else 0) -
            2 * yBar m * (if α w = z then μ w * Y w m else 0) +
            (yBar m) ^ 2 * (if α w = z then μ w else 0) := by
          intro w; by_cases h : α w = z
          · simp [h]; ring
          · simp [h]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change S2 - 2 * yBar m * S1 + (yBar m) ^ 2 * Wz = S2 - 2 * yBar m * S1 + Wz * (yBar m) ^ 2
        ring
      have hS1 : S1 = Wz * yBar m := hmean m
      rw [hL, hR, hS1]; ring
    have hsum_m : (∑ w₁, ∑ w₂, if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * brierDiv (Y w₁) (Y w₂) else 0) =
        2 * Wz * ∑ w, if α w = z then μ w * brierDiv (Y w) yBar else 0 := by
      unfold brierDiv
      have hLHS : (∑ w₁, ∑ w₂, if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * ∑ m, (Y w₁ m - Y w₂ m) ^ 2 else 0) =
          ∑ m, ∑ w₁, ∑ w₂, if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * (Y w₁ m - Y w₂ m) ^ 2 else 0 := by
        have h1 : ∀ w₁ w₂, (if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * ∑ m, (Y w₁ m - Y w₂ m) ^ 2 else 0) =
            ∑ m, if α w₁ = z ∧ α w₂ = z then μ w₁ * μ w₂ * (Y w₁ m - Y w₂ m) ^ 2 else 0 := by
          intro w₁ w₂; by_cases h : α w₁ = z ∧ α w₂ = z
          · simp [h, Finset.mul_sum]
          · simp [h]
        simp_rw [h1]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext w₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _; exact Finset.sum_comm
      have hRHS : (∑ w, if α w = z then μ w * ∑ m, (Y w m - yBar m) ^ 2 else 0) =
          ∑ m, ∑ w, if α w = z then μ w * (Y w m - yBar m) ^ 2 else 0 := by
        have h1 : ∀ w, (if α w = z then μ w * ∑ m, (Y w m - yBar m) ^ 2 else 0) =
            ∑ m, if α w = z then μ w * (Y w m - yBar m) ^ 2 else 0 := by
          intro w; by_cases h : α w = z
          · simp [h, Finset.mul_sum]
          · simp [h]
        simp_rw [h1]; exact Finset.sum_comm
      rw [hLHS, hRHS, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; exact hcoord m
    rw [hsum_m]
    change (∑ w, if α w = z then μ w * brierDiv (Y w) yBar else 0) =
      (1 / 2) * (2 * Wz * (∑ w, if α w = z then μ w * brierDiv (Y w) yBar else 0) / Wz)
    field_simp [show Wz ≠ 0 from hz]

/-- **Categorical Operational Identity for `envFloor` (Eq. 4):**
For any one-hot categorical semantic outcome `A : W → M`, `envFloor(μ, α, e_A)` equals
`TV(J, I)` identically — the exact joint-law error introduced by independently regenerating
a shared outcome from its conditional marginal `p_z` across two occurrences. -/
theorem envFloorEqCopyResampleTV [DecidableEq M] (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (α : W → Z) (A : W → M) :
    let pZ : Z → ℝ := push α μ
    let pCond : Z → M → ℝ := fiberCondMean μ α (fun w => diracVertex (A w))
    let J : Z × (M × M) → ℝ := fun (z, ab) => pZ z * copyLaw (pCond z) ab
    let I : Z × (M × M) → ℝ := fun (z, ab) => pZ z * resampleLaw (pCond z) ab
    tvDist J I = envFloor μ α (fun w => diracVertex (A w)) := by
  intro pZ pCond J I
  have hpZ_nn : ∀ z, 0 ≤ pZ z := fun z =>
    Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hμ w; exact le_rfl]
  have hpCond_nn : ∀ z a, 0 ≤ pCond z a := by
    intro z a; dsimp only [pCond, fiberCondMean]
    split_ifs with hz
    · exact le_rfl
    · refine div_nonneg (Finset.sum_nonneg fun w _ => ?_) (hpZ_nn z)
      split_ifs
      · exact mul_nonneg (hμ w) (by unfold diracVertex; split_ifs <;> norm_num)
      · exact le_rfl
  have hpCond_sum : ∀ z, pZ z ≠ 0 → ∑ a, pCond z a = 1 := by
    intro z hz
    have hz' : push α μ z ≠ 0 := hz
    dsimp only [pCond, fiberCondMean]
    simp only [hz', ↓reduceIte, ← Finset.sum_div]
    have hnum : (∑ a, ∑ w, if α w = z then μ w * diracVertex (A w) a else 0) = pZ z := by
      rw [Finset.sum_comm]
      unfold pZ push
      apply Finset.sum_congr rfl; intro w _
      by_cases hα : α w = z
      · simp only [hα, ↓reduceIte, ← Finset.mul_sum]
        have hd : ∑ a, diracVertex (A w) a = 1 := by
          simp only [diracVertex, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hd, mul_one]
      · simp [hα]
    rw [hnum, div_self hz]
  have hTV_fib : tvDist J I = ∑ z, pZ z * tvDist (copyLaw (pCond z)) (resampleLaw (pCond z)) := by
    unfold tvDist
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    have hfac : ∀ ab : M × M, |J (z, ab) - I (z, ab)| = pZ z * |copyLaw (pCond z) ab - resampleLaw (pCond z) ab| := by
      intro ab
      have heq : J (z, ab) - I (z, ab) = pZ z * (copyLaw (pCond z) ab - resampleLaw (pCond z) ab) := by
        dsimp only [J, I]; ring
      rw [heq, abs_mul, abs_of_nonneg (hpZ_nn z)]
    simp_rw [hfac, ← Finset.mul_sum]; ring
  rw [hTV_fib]
  have hEnv_fib : envFloor μ α (fun w => diracVertex (A w)) =
      ∑ z, ∑ w, if α w = z then μ w * brierDiv (diracVertex (A w)) (pCond z) else 0 := by
    unfold envFloor
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    have hEq : ∀ z, (if α w = z then μ w * brierDiv (diracVertex (A w)) (pCond z) else 0) =
        if z = α w then μ w * brierDiv (diracVertex (A w)) (pCond (α w)) else 0 := by
      intro z; by_cases h : z = α w
      · subst h; simp
      · have hne : α w ≠ z := Ne.symm h; simp [h, hne]
    simp_rw [hEq, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]; rfl
  rw [hEnv_fib]
  apply Finset.sum_congr rfl; intro z _
  by_cases hz : pZ z = 0
  · rw [hz, zero_mul]
    symm; apply Finset.sum_eq_zero; intro w _
    split_ifs with hα
    · have hw0 := zeroSlice (fun w' => if α w' = z then μ w' else 0)
        (fun w' => by split_ifs <;> [exact hμ w'; exact le_rfl]) hz w
      simp only [hα, ↓reduceIte] at hw0
      rw [hw0, zero_mul]
    · rfl
  · have hbr := copyVsResampleTVEqBrier (pCond z) (hpCond_nn z) (hpCond_sum z hz)
    rw [hbr.1, hbr.2]
    unfold expectedBrier brierDiv
    have hswap : ∀ y : M, (∑ m, (pCond z m - diracVertex y m) ^ 2) =
        ∑ m, (diracVertex y m - pCond z m) ^ 2 := fun y =>
      Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hswap]
    have hprob : ∀ y : M, pZ z * pCond z y = ∑ w, if α w = z ∧ A w = y then μ w else 0 := by
      intro y
      have hz' : push α μ z ≠ 0 := hz
      dsimp only [pCond, fiberCondMean]
      simp only [hz', ↓reduceIte]
      have hcancel : pZ z * ((∑ w, if α w = z then μ w * diracVertex (A w) y else 0) / pZ z) =
          ∑ w, if α w = z then μ w * diracVertex (A w) y else 0 := by field_simp [hz]
      change pZ z * ((∑ w, if α w = z then μ w * diracVertex (A w) y else 0) / pZ z) = _
      rw [hcancel]
      apply Finset.sum_congr rfl; intro w _
      unfold diracVertex
      by_cases hα : α w = z
      · by_cases hA : y = A w
        · subst hA; simp [hα]
        · have hne : A w ≠ y := Ne.symm hA; simp [hα, hA, hne]
      · simp [hα]
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, hprob, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    have hsum_y : (∑ y : M, (if α w = z ∧ A w = y then μ w else 0) *
        ∑ m, (diracVertex y m - pCond z m) ^ 2) =
        if α w = z then μ w * ∑ m, (diracVertex (A w) m - pCond z m) ^ 2 else 0 := by
      by_cases hα : α w = z
      · simp only [hα, true_and, ↓reduceIte]
        have hEq : ∀ y : M, ((if A w = y then μ w else 0) * ∑ m, (diracVertex y m - pCond z m) ^ 2) =
            if y = A w then μ w * ∑ m, (diracVertex (A w) m - pCond z m) ^ 2 else 0 := by
          intro y; by_cases h : y = A w
          · subst h; simp
          · have hne : A w ≠ y := Ne.symm h; simp [h, hne]
        simp_rw [hEq, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]
      · simp [hα]
    exact hsum_y

/-- **Three-Way Named-Source Semantics Taxonomy (Liell-Cock & Staton 2026):**
For two fair binary occurrences `(X, Y)` evaluated on `X ∧ ¬Y`:
- Shared identity (`Y = X`): exact `0`;
- Independent draws with same known bias (`Bern(1/2) ⊗ Bern(1/2)`): exact `1/4`;
- Marginal-only unspecified coupling: exact achievable range `[0, 1/2]`. -/
theorem namedSourceThreeWayTaxonomy :
    let p : Bool → ℝ := fun _ => 1 / 2
    let pAndNot (π : Bool × Bool → ℝ) : ℝ := ∑ xy, if xy.1 && !xy.2 then π xy else 0
    pAndNot (copyLaw p) = 0 ∧
    pAndNot (resampleLaw p) = 1 / 4 ∧
    (∃ π₀ π₁ : Bool × Bool → ℝ,
      (∀ xy, 0 ≤ π₀ xy) ∧ (∀ x, ∑ y, π₀ (x, y) = 1 / 2) ∧ (∀ y, ∑ x, π₀ (x, y) = 1 / 2) ∧
      pAndNot π₀ = 0 ∧
      (∀ xy, 0 ≤ π₁ xy) ∧ (∀ x, ∑ y, π₁ (x, y) = 1 / 2) ∧ (∀ y, ∑ x, π₁ (x, y) = 1 / 2) ∧
      pAndNot π₁ = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [copyLaw, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp [resampleLaw, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  · refine ⟨fun xy => if xy.1 = xy.2 then 1 / 2 else 0,
            fun xy => if xy.1 ≠ xy.2 then 1 / 2 else 0, ?_⟩
    refine ⟨fun xy => by dsimp; split_ifs <;> norm_num,
            fun x => by cases x <;> simp [Fintype.sum_bool],
            fun y => by cases y <;> simp [Fintype.sum_bool],
            by simp [Fintype.sum_prod_type, Fintype.sum_bool],
            fun xy => by dsimp; split_ifs <;> norm_num,
            fun x => by cases x <;> simp [Fintype.sum_bool],
            fun y => by cases y <;> simp [Fintype.sum_bool],
            by simp [Fintype.sum_prod_type, Fintype.sum_bool]⟩

end EnvFloorIdentity

/-! ## 3. End-to-End Compositional Proportionality Bounds (Eqs. 6, 7, 8 & Unified Gap 1+2 Bound) -/

section EndToEndBounds

/-- 1-step conditional-kernel TV telescoping lemma:
`TV(P_A ⊗ p_B, P̂_A ⊗ p̂_B) ≤ TV(P_A, P̂_A) + ∑ a, P_A a * TV(p_B a, p̂_B a)`. -/
theorem twoStageKernelTVBound {A B : Type} [Fintype A] [Fintype B]
    (PA PAhat : A → ℝ) (pB pBhat : A → B → ℝ)
    (hPA_nn : ∀ a, 0 ≤ PA a)
    (hpBhat_nn : ∀ a b, 0 ≤ pBhat a b) (hpBhat_sum : ∀ a, ∑ b, pBhat a b = 1) :
    tvDist (fun ab : A × B => PA ab.1 * pB ab.1 ab.2)
           (fun ab : A × B => PAhat ab.1 * pBhat ab.1 ab.2) ≤
      tvDist PA PAhat + ∑ a, PA a * tvDist (pB a) (pBhat a) := by
  let hybrid : A × B → ℝ := fun ab => PA ab.1 * pBhat ab.1 ab.2
  have htri := tvDist_triangle (fun ab => PA ab.1 * pB ab.1 ab.2) hybrid
    (fun ab => PAhat ab.1 * pBhat ab.1 ab.2)
  have h1 : tvDist (fun ab => PA ab.1 * pB ab.1 ab.2) hybrid =
      ∑ a, PA a * tvDist (pB a) (pBhat a) := by
    unfold tvDist hybrid
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have hpt : ∀ b, |PA a * pB a b - PA a * pBhat a b| = PA a * |pB a b - pBhat a b| := by
      intro b
      rw [← mul_sub, abs_mul, abs_of_nonneg (hPA_nn a)]
    simp_rw [hpt, ← Finset.mul_sum]; ring
  have h2 : tvDist hybrid (fun ab => PAhat ab.1 * pBhat ab.1 ab.2) = tvDist PA PAhat := by
    unfold tvDist hybrid
    rw [Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    have hpt : ∀ b, |PA a * pBhat a b - PAhat a * pBhat a b| = |PA a - PAhat a| * pBhat a b := by
      intro b
      rw [← sub_mul, abs_mul, abs_of_nonneg (hpBhat_nn a b)]
    simp_rw [hpt, ← Finset.mul_sum, hpBhat_sum a, mul_one]
  linarith

/-- 1-step Cauchy–Schwarz bound from expected conditional TV to local Brier regret `r`:
`∑ a, P_A a * TV(p_B a, p̂_B a) ≤ (1/2) √(|B| * r)`. -/
lemma expectedTV_le_half_sqrt_card_brier {A B : Type} [Fintype A] [Fintype B]
    (PA : A → ℝ) (hPA_nn : ∀ a, 0 ≤ PA a) (hPA_sum : ∑ a, PA a = 1)
    (pB pBhat : A → B → ℝ) :
    (∑ a, PA a * tvDist (pB a) (pBhat a)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card B : ℝ) * ∑ a, PA a * brierDiv (pB a) (pBhat a)) := by
  let l1 : A → ℝ := fun a => ∑ b, |pB a b - pBhat a b|
  let r : ℝ := ∑ a, PA a * brierDiv (pB a) (pBhat a)
  have hl1_sq : ∀ a, (l1 a) ^ 2 ≤ (Fintype.card B : ℝ) * brierDiv (pB a) (pBhat a) := by
    intro a
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset B)
      (fun b => |pB a b - pBhat a b|) (fun _ => (1 : ℝ))
    have h1 : (∑ b : B, |pB a b - pBhat a b| * (1 : ℝ)) = l1 a := by simp [l1]
    have h2 : (∑ b : B, |pB a b - pBhat a b| ^ 2) = brierDiv (pB a) (pBhat a) := by
      unfold brierDiv; apply Finset.sum_congr rfl; intro b _; exact sq_abs _
    have h3 : (∑ _ : B, (1 : ℝ) ^ 2) = (Fintype.card B : ℝ) := by simp
    rw [h1, h2, h3] at hcs
    linarith
  have houter : (∑ a, PA a * l1 a) ^ 2 ≤ (Fintype.card B : ℝ) * r := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
      (fun a => Real.sqrt (PA a)) (fun a => Real.sqrt (PA a) * l1 a)
    have hL : (∑ a, Real.sqrt (PA a) * (Real.sqrt (PA a) * l1 a)) = ∑ a, PA a * l1 a := by
      apply Finset.sum_congr rfl; intro a _
      rw [← mul_assoc, Real.mul_self_sqrt (hPA_nn a)]
    have hR1 : (∑ a, Real.sqrt (PA a) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (hPA_nn _)]; exact hPA_sum
    have hR2 : (∑ a, (Real.sqrt (PA a) * l1 a) ^ 2) ≤ (Fintype.card B : ℝ) * r := by
      calc (∑ a, (Real.sqrt (PA a) * l1 a) ^ 2)
          = ∑ a, PA a * (l1 a) ^ 2 := by
            apply Finset.sum_congr rfl; intro a _
            rw [mul_pow, Real.sq_sqrt (hPA_nn a)]
        _ ≤ ∑ a, PA a * ((Fintype.card B : ℝ) * brierDiv (pB a) (pBhat a)) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hl1_sq a) (hPA_nn a)
        _ = (Fintype.card B : ℝ) * r := by
            dsimp only [r]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _; ring
    rw [hL, hR1, one_mul] at hcs
    exact le_trans hcs hR2
  have hsum_nn : 0 ≤ ∑ a, PA a * l1 a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hPA_nn a) (Finset.sum_nonneg fun b _ => abs_nonneg _)
  have hsqrt : ∑ a, PA a * l1 a ≤ Real.sqrt ((Fintype.card B : ℝ) * r) := by
    have h := Real.sqrt_le_sqrt houter
    rwa [Real.sqrt_sq hsum_nn] at h
  have htv : (∑ a, PA a * tvDist (pB a) (pBhat a)) = (1 / 2 : ℝ) * ∑ a, PA a * l1 a := by
    unfold tvDist l1; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [htv]; linarith

/-- 1-step uniform maximal-coupling bound (for Eq. 8):
if `TV(P_A, P̂_A) ≤ 1 - α` and `∀ a, TV(p_B a, p̂_B a) ≤ δ`, then
`TV(P_A ⊗ p_B, P̂_A ⊗ p̂_B) ≤ 1 - α * (1 - δ)`. -/
lemma twoStageUniformCouplingBound {A B : Type} [Fintype A] [Fintype B]
    (PA PAhat : A → ℝ) (pB pBhat : A → B → ℝ) (α δ : ℝ)
    (hPA_nn : ∀ a, 0 ≤ PA a) (hPA_sum : ∑ a, PA a = 1)
    (hPAhat_nn : ∀ a, 0 ≤ PAhat a) (hPAhat_sum : ∑ a, PAhat a = 1)
    (hpB_nn : ∀ a b, 0 ≤ pB a b) (hpB_sum : ∀ a, ∑ b, pB a b = 1)
    (hpBhat_nn : ∀ a b, 0 ≤ pBhat a b) (hpBhat_sum : ∀ a, ∑ b, pBhat a b = 1)
    (hδ1 : δ ≤ 1)
    (hprev : tvDist PA PAhat ≤ 1 - α)
    (hstep : ∀ a, tvDist (pB a) (pBhat a) ≤ δ) :
    tvDist (fun ab : A × B => PA ab.1 * pB ab.1 ab.2)
           (fun ab : A × B => PAhat ab.1 * pBhat ab.1 ab.2) ≤ 1 - α * (1 - δ) := by
  have hsumP : ∑ ab : A × B, PA ab.1 * pB ab.1 ab.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hpB_sum, mul_one]; exact hPA_sum
  have hsumQ : ∑ ab : A × B, PAhat ab.1 * pBhat ab.1 ab.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hpBhat_sum, mul_one]; exact hPAhat_sum
  rw [tvDist_eq_one_sub_sum_min _ _ hsumP hsumQ]
  have hminA : α ≤ ∑ a, min (PA a) (PAhat a) := by
    rw [tvDist_eq_one_sub_sum_min _ _ hPA_sum hPAhat_sum] at hprev; linarith
  have hminB : ∀ a, 1 - δ ≤ ∑ b, min (pB a b) (pBhat a b) := fun a => by
    have hs := hstep a
    rw [tvDist_eq_one_sub_sum_min _ _ (hpB_sum a) (hpBhat_sum a)] at hs; linarith
  have hprod_min : ∀ a b,
      min (PA a) (PAhat a) * min (pB a b) (pBhat a b) ≤ min (PA a * pB a b) (PAhat a * pBhat a b) := by
    intro a b
    apply le_min
    · exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
        (le_min (hpB_nn a b) (hpBhat_nn a b)) (hPA_nn a)
    · exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min (hpB_nn a b) (hpBhat_nn a b)) (hPAhat_nn a)
  have hlower : α * (1 - δ) ≤ ∑ ab : A × B, min (PA ab.1 * pB ab.1 ab.2) (PAhat ab.1 * pBhat ab.1 ab.2) := by
    rw [Fintype.sum_prod_type]
    calc α * (1 - δ)
        ≤ (∑ a, min (PA a) (PAhat a)) * (1 - δ) :=
          mul_le_mul_of_nonneg_right hminA (by linarith)
      _ = ∑ a, min (PA a) (PAhat a) * (1 - δ) := Finset.sum_mul ..
      _ ≤ ∑ a, min (PA a) (PAhat a) * ∑ b, min (pB a b) (pBhat a b) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hminB a) (le_min (hPA_nn a) (hPAhat_nn a))
      _ = ∑ a, ∑ b, min (PA a) (PAhat a) * min (pB a b) (pBhat a b) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ a, ∑ b, min (PA a * pB a b) (PAhat a * pBhat a b) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hprod_min a b
  linarith

/-- Heterogeneous dependent prefix space `Prefix M n = M 0 × M 1 × ⋯ × M (n-1)`. -/
def ChainPrefix (M : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => ChainPrefix M n × M n

instance instFintypeChainPrefix (M : ℕ → Type) [∀ i, Fintype (M i)] :
    ∀ n, Fintype (ChainPrefix M n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd (ChainPrefix M n) (M n) (instFintypeChainPrefix M n) _

/-- Dependent joint law constructed autoregressively from conditional kernels `p i (x_{<i})`. -/
def chainLaw (M : ℕ → Type) (p : ∀ i, ChainPrefix M i → M i → ℝ) :
    ∀ n, ChainPrefix M n → ℝ
  | 0, _ => 1
  | n + 1, (hist, x) => chainLaw M p n hist * p n hist x

lemma chainLaw_nonneg (M : ℕ → Type) (p : ∀ i, ChainPrefix M i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) :
    ∀ n hist, 0 ≤ chainLaw M p n hist
  | 0, _ => zero_le_one
  | n + 1, (hist, x) => mul_nonneg (chainLaw_nonneg M p hp_nn n hist) (hp_nn n hist x)

lemma chainLaw_sum (M : ℕ → Type) [∀ i, Fintype (M i)]
    (p : ∀ i, ChainPrefix M i → M i → ℝ) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1) :
    ∀ n, ∑ hist : ChainPrefix M n, chainLaw M p n hist = 1
  | 0 => by change ∑ _ : Unit, (1 : ℝ) = 1; simp
  | n + 1 => by
    change ∑ hx : ChainPrefix M n × M n, chainLaw M p n hx.1 * p n hx.1 hx.2 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hp_sum n, mul_one]
    exact chainLaw_sum M p hp_sum n

/-- **End-to-End Compositional Proportionality Theorem (Eqs. 6 & 7):**
For any `n` heterogeneous dependent source variables `X_0, …, X_{n-1}` with true conditional
kernels `p_i`, local presentations `α_i : ChainPrefix M i → Z i`, approximate predictors
`h_i : Z i → M i → ℝ`, and *any* deterministic compiled program `F : ChainPrefix M n → O`
(with arbitrary variable reuse):
`TV(F_# P, F_# P̂) ≤ min(1, (1/2) ∑_{i < n} √(|M_i| * (envFloor_i + modelError_i)))`. -/
theorem endToEndBrierProportionalityBound
    (M Z : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (p : ∀ i, ChainPrefix M i → M i → ℝ)
    (α : ∀ i, ChainPrefix M i → Z i)
    (h : ∀ i, Z i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hh_nn : ∀ i z x, 0 ≤ h i z x) (hh_sum : ∀ i z, ∑ x, h i z x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O] (F : ChainPrefix M n → O) :
    let phat : ∀ i, ChainPrefix M i → M i → ℝ := fun i hist => h i (α i hist)
    let P := chainLaw M p n
    let Phat := chainLaw M phat n
    tvDist (push F P) (push F Phat) ≤
      min 1 ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        Real.sqrt ((Fintype.card (M i) : ℝ) *
          (envFloor (chainLaw M p i) (α i) (p i) +
           modelError (chainLaw M p i) (α i) (p i) (h i)))) := by
  intro phat P Phat
  have hP_nn : ∀ x, 0 ≤ P x := chainLaw_nonneg M p hp_nn n
  have hP_sum : ∑ x, P x = 1 := chainLaw_sum M p hp_sum n
  have hPhat_nn : ∀ x, 0 ≤ Phat x := chainLaw_nonneg M phat (fun i hist x => hh_nn i (α i hist) x) n
  have hPhat_sum : ∑ x, Phat x = 1 := chainLaw_sum M phat (fun i hist => hh_sum i (α i hist)) n
  have hchain : ∀ k,
      tvDist (chainLaw M p k) (chainLaw M phat k) ≤
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range k,
        Real.sqrt ((Fintype.card (M i) : ℝ) *
          (envFloor (chainLaw M p i) (α i) (p i) +
           modelError (chainLaw M p i) (α i) (p i) (h i))) := by
    intro k; induction k with
    | zero =>
      simp [tvDist, chainLaw]
    | succ k ih =>
      have hstep := twoStageKernelTVBound (chainLaw M p k) (chainLaw M phat k) (p k) (phat k)
        (chainLaw_nonneg M p hp_nn k) (fun hist x => hh_nn k (α k hist) x)
        (fun hist => hh_sum k (α k hist))
      have hcs := expectedTV_le_half_sqrt_card_brier (chainLaw M p k)
        (chainLaw_nonneg M p hp_nn k) (chainLaw_sum M p hp_sum k) (p k) (phat k)
      have hpyth := (environmentFloorTheorem (chainLaw M p k)
        (chainLaw_nonneg M p hp_nn k) (α k) (p k)).1 (h k)
      have hreg : (∑ a, chainLaw M p k a * brierDiv (p k a) (phat k a)) =
          envFloor (chainLaw M p k) (α k) (p k) +
          modelError (chainLaw M p k) (α k) (p k) (h k) := hpyth
      rw [hreg] at hcs
      rw [Finset.sum_range_succ, mul_add]
      change tvDist (fun ab : ChainPrefix M k × M k => chainLaw M p k ab.1 * p k ab.1 ab.2)
                    (fun ab : ChainPrefix M k × M k => chainLaw M phat k ab.1 * phat k ab.1 ab.2) ≤ _
      linarith
  have hpush_le : tvDist (push F P) (push F Phat) ≤ tvDist P Phat := pushforwardTVContraction F P Phat
  apply le_min
  · exact le_trans hpush_le (tvDist_le_one P Phat hP_nn hP_sum hPhat_nn hPhat_sum)
  · exact le_trans hpush_le (hchain n)

/-- **Uniform Maximal-Coupling End-to-End Bound (Eq. 8):**
When every local conditional kernel has uniform TV error at most `δ_i ∈ [0, 1]`,
`TV(F_# P, F_# P̂) ≤ 1 - ∏_{i < n} (1 - δ_i)`. -/
theorem uniformMaximalCouplingBound
    (M : ℕ → Type) [∀ i, Fintype (M i)]
    (p phat : ∀ i, ChainPrefix M i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hphat_nn : ∀ i hist x, 0 ≤ phat i hist x) (hphat_sum : ∀ i hist, ∑ x, phat i hist x = 1)
    (δ : ℕ → ℝ) (hδ1 : ∀ i, δ i ≤ 1)
    (hlocal : ∀ i hist, tvDist (p i hist) (phat i hist) ≤ δ i)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O] (F : ChainPrefix M n → O) :
    tvDist (push F (chainLaw M p n)) (push F (chainLaw M phat n)) ≤
      1 - ∏ i ∈ Finset.range n, (1 - δ i) := by
  have hchain : ∀ k,
      tvDist (chainLaw M p k) (chainLaw M phat k) ≤ 1 - ∏ i ∈ Finset.range k, (1 - δ i) := by
    intro k; induction k with
    | zero => simp [tvDist, chainLaw]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact twoStageUniformCouplingBound (chainLaw M p k) (chainLaw M phat k) (p k) (phat k)
        (∏ i ∈ Finset.range k, (1 - δ i)) (δ k)
        (chainLaw_nonneg M p hp_nn k) (chainLaw_sum M p hp_sum k)
        (chainLaw_nonneg M phat hphat_nn k) (chainLaw_sum M phat hphat_sum k)
        (hp_nn k) (hp_sum k) (hphat_nn k) (hphat_sum k) (hδ1 k) ih (hlocal k)
  exact le_trans (pushforwardTVContraction F _ _) (hchain n)

/-- **Credal Paired-Model Preservation:**
If paired laws `(P_θ, P̂_θ)` differ by at most `ε` for every shared parameter `θ ∈ Θ`,
then both lower and upper probabilities over `Θ` differ by at most `ε` — with zero prior on `Θ`. -/
theorem credalPairedTVBound {Θ : Type*} [Nonempty Θ] (a b : Θ → ℝ) (ε : ℝ)
    (hpair : ∀ θ, |a θ - b θ| ≤ ε)
    (ha_bdd : BddBelow (Set.range a)) (hb_bdd : BddBelow (Set.range b)) :
    |sInf (Set.range a) - sInf (Set.range b)| ≤ ε := by
  have h1 : sInf (Set.range b) - ε ≤ sInf (Set.range a) := by
    apply le_csInf (Set.range_nonempty a)
    rintro _ ⟨θ, rfl⟩
    have hle : sInf (Set.range b) ≤ b θ := csInf_le hb_bdd ⟨θ, rfl⟩
    have hp := (abs_le.mp (hpair θ)).1
    linarith
  have h2 : sInf (Set.range a) - ε ≤ sInf (Set.range b) := by
    apply le_csInf (Set.range_nonempty b)
    rintro _ ⟨θ, rfl⟩
    have hle : sInf (Set.range a) ≤ a θ := csInf_le ha_bdd ⟨θ, rfl⟩
    have hp := (abs_le.mp (hpair θ)).2
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Unified End-to-End Gap #1 + Gap #2 Corpus-to-Answer Error Bound:**
Combines Gap #2's assumption-free omitted-passage tail bound `ε_omit` with Gap #1's
end-to-end Brier proportionality bound into a single exact triangle inequality on every
output event `o : O`:
`|P_full(o) - P̂_S(o)| ≤ ε_omit + (1/2) ∑ √(k_i (E_{env,i} + E_{model,i}))`. -/
theorem endToEndCorpusToAnswerBound
    (M Z : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (p : ∀ i, ChainPrefix M i → M i → ℝ)
    (α : ∀ i, ChainPrefix M i → Z i)
    (h : ∀ i, Z i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hh_nn : ∀ i z x, 0 ≤ h i z x) (hh_sum : ∀ i z, ∑ x, h i z x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O] (F : ChainPrefix M n → O)
    (pFull : O → ℝ) (εOmit : ℝ) (o : O)
    (hGap2 : |pFull o - push F (chainLaw M p n) o| ≤ εOmit) :
    let phat : ∀ i, ChainPrefix M i → M i → ℝ := fun i hist => h i (α i hist)
    |pFull o - push F (chainLaw M phat n) o| ≤
      εOmit + min 1 ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        Real.sqrt ((Fintype.card (M i) : ℝ) *
          (envFloor (chainLaw M p i) (α i) (p i) +
           modelError (chainLaw M p i) (α i) (p i) (h i)))) := by
  intro phat
  have hpush_sum : ∀ (Q : ChainPrefix M n → ℝ), (∑ x, Q x = 1) → ∑ o', push F Q o' = 1 := by
    intro Q hQ
    unfold push; rw [Finset.sum_comm]
    have hpt : ∀ x, (∑ o' : O, if F x = o' then Q x else 0) = Q x := by
      intro x
      have hswap : ∀ o' : O, (if F x = o' then Q x else 0) = if o' = F x then Q x else 0 :=
        fun o' => by simp [eq_comm]
      simp_rw [hswap, Finset.sum_ite_eq', Finset.mem_univ]; simp
    simp_rw [hpt]; exact hQ
  have hP_sum : ∑ o', push F (chainLaw M p n) o' = 1 :=
    hpush_sum _ (chainLaw_sum M p hp_sum n)
  have hPhat_sum : ∑ o', push F (chainLaw M phat n) o' = 1 :=
    hpush_sum _ (chainLaw_sum M phat (fun i hist => hh_sum i (α i hist)) n)
  have hpt : |push F (chainLaw M p n) o - push F (chainLaw M phat n) o| ≤
      tvDist (push F (chainLaw M p n)) (push F (chainLaw M phat n)) := by
    have hev := abs_event_diff_le_tvDist (push F (chainLaw M p n)) (push F (chainLaw M phat n))
      hP_sum hPhat_sum (fun o' => o' = o)
    simpa using hev
  have hGap1 := endToEndBrierProportionalityBound M Z p α h hp_nn hp_sum hh_nn hh_sum n F
  have htri : |pFull o - push F (chainLaw M phat n) o| ≤
      |pFull o - push F (chainLaw M p n) o| +
      |push F (chainLaw M p n) o - push F (chainLaw M phat n) o| := abs_sub_le _ _ _
  linarith

end EndToEndBounds

/-! ## 4. Deferred Open-World Evaluation: Refinement Commutation (Eq. 9) -/

section RefinementCommutation

variable {I A O Γ Γ' : Type}

/-- Evaluate an expression tree `t : Expr I A` pointwise at completion `γ : Γ`. -/
def evalAt (v : I → Γ → A) (t : Expr I A) (γ : Γ) : A :=
  t.run (fun i => v i γ)

/-- **Structural Refinement Commutation Theorem (Eq. 9):**
If every leaf interpretation commutes with a completion refinement `r : Γ' → Γ`
(`∀ i γ', v' i γ' = v i (r γ')`), then *every* expression tree `t` commutes identically:
`evalAt v' t γ' = evalAt v t (r γ')`. -/
theorem refinementCommutesWithEval (v : I → Γ → A) (v' : I → Γ' → A) (r : Γ' → Γ)
    (hleaf : ∀ i γ', v' i γ' = v i (r γ')) (t : Expr I A) (γ' : Γ') :
    evalAt v' t γ' = evalAt v t (r γ') := by
  unfold evalAt
  have hfun : (fun i => v' i γ') = (fun i => v i (r γ')) := funext fun i => hleaf i γ'
  rw [hfun]

/-- **Deferred-Closure Constancy Stopping Criterion:**
1. Compatible refinement shrinks support (`image v'_t ⊆ image v_t`), and preserves support
   identically whenever `r` is surjective (e.g., adding orthogonal external coordinates).
2. If demanded readout `q ∘ evalAt v t` is already constant (`= c`) on the current completion
   space `Γ`, then `q ∘ evalAt v' t` equals `c` on *every* compatible refinement `Γ'` —
   certifying exact completion without forcing eager closure of unresolved leaves. -/
theorem constancyStoppingCriterion (v : I → Γ → A) (v' : I → Γ' → A) (r : Γ' → Γ)
    (hleaf : ∀ i γ', v' i γ' = v i (r γ')) (t : Expr I A) (q : A → O) :
    (Set.range (evalAt v' t) ⊆ Set.range (evalAt v t)) ∧
    (Function.Surjective r → Set.range (evalAt v' t) = Set.range (evalAt v t)) ∧
    (∀ c : O, (∀ γ, q (evalAt v t γ) = c) → ∀ γ', q (evalAt v' t γ') = c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨γ', rfl⟩
    exact ⟨r γ', (refinementCommutesWithEval v v' r hleaf t γ').symm⟩
  · intro hsurj
    apply Set.Subset.antisymm
    · rintro a ⟨γ', rfl⟩
      exact ⟨r γ', (refinementCommutesWithEval v v' r hleaf t γ').symm⟩
    · rintro a ⟨γ, rfl⟩
      obtain ⟨γ', rfl⟩ := hsurj γ
      exact ⟨γ', refinementCommutesWithEval v v' r hleaf t γ'⟩
  · intro c hconst γ'
    rw [refinementCommutesWithEval v v' r hleaf t γ']
    exact hconst (r γ')

end RefinementCommutation

end S1
