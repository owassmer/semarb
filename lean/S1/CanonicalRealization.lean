import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import S1.Relations
import S1.Gluing

/-!
# Canonical Realization: The Observer-Free Meta-Law

Formalizes the three observer-free, encoding-free conditions characterizing a canonical
realization of a world-system `(W, step, Q)`:
1. Minimal sufficiency / zero redundant gauge (terminal faithful equivariant quotient,
   Blackwell dominance, Bregman–Pythagorean & Rao–Blackwell gauge penalty, and
   Shalizi–Crutchfield statistical complexity minimality).
2. Functorial equivariance under admissible updates (uniqueness up to unique isomorphism
   and counterexample showing statically faithful non-equivariant realizations fail on update).
3. Orthogonal factorization of isomorphic coordinates (Fisher–Rao Schur complement strict
   variance inflation under off-diagonal coupling, Watanabe total correlation nonnegativity
   and equality iff independence, and local intervention blast radius under oblique maps).
-/

namespace S1
open Finset

/-! ## 1. Terminal Faithful Equivariant Realization (Universal Quotient) -/

section DynamicalRealization

variable {W U I Y : Type}

/-- Behavioral congruence on a world-system `(W, step, obs)`. -/
def behavioralEq (step : W → U → W) (obs : I → W → Y) (w₁ w₂ : W) : Prop :=
  ∀ (us : List U) (i : I), obs i (after step w₁ us) = obs i (after step w₂ us)

theorem behavioralEq_refl (step : W → U → W) (obs : I → W → Y) (w : W) :
    behavioralEq step obs w w := fun _ _ => rfl

theorem behavioralEq_symm {step : W → U → W} {obs : I → W → Y} {w₁ w₂ : W}
    (h : behavioralEq step obs w₁ w₂) : behavioralEq step obs w₂ w₁ :=
  fun us i => (h us i).symm

theorem behavioralEq_trans {step : W → U → W} {obs : I → W → Y} {w₁ w₂ w₃ : W}
    (h₁ : behavioralEq step obs w₁ w₂) (h₂ : behavioralEq step obs w₂ w₃) :
    behavioralEq step obs w₁ w₃ :=
  fun us i => (h₁ us i).trans (h₂ us i)

theorem behavioralEq_step {step : W → U → W} {obs : I → W → Y} {w₁ w₂ : W}
    (h : behavioralEq step obs w₁ w₂) (u : U) :
    behavioralEq step obs (step w₁ u) (step w₂ u) :=
  fun us i => h (u :: us) i

/-- A faithful, reachable, update-equivariant realization of `(W, step, obs)`. -/
structure Realization (step : W → U → W) (obs : I → W → Y) where
  Z : Type
  encode : W → Z
  stepZ : Z → U → Z
  readZ : I → Z → Y
  surj : Function.Surjective encode
  equivariant : ∀ w u, encode (step w u) = stepZ (encode w) u
  faithful : ∀ i w, readZ i (encode w) = obs i w

/-- A structure-preserving morphism between two realizations of the same world-system. -/
structure RealizationHom {step : W → U → W} {obs : I → W → Y}
    (R₁ R₂ : Realization step obs) where
  toFun : R₁.Z → R₂.Z
  commEncode : ∀ w, toFun (R₁.encode w) = R₂.encode w
  commStep : ∀ z u, toFun (R₁.stepZ z u) = R₂.stepZ (toFun z) u
  commRead : ∀ i z, R₂.readZ i (toFun z) = R₁.readZ i z

theorem Realization.after_equivariant {step : W → U → W} {obs : I → W → Y}
    (R : Realization step obs) (w : W) (us : List U) :
    R.encode (after step w us) = after R.stepZ (R.encode w) us := by
  induction us generalizing w with
  | nil => rfl
  | cons u us ih =>
    change R.encode (after step (step w u) us) = after R.stepZ (R.stepZ (R.encode w) u) us
    rw [ih (step w u), R.equivariant w u]

theorem Realization.sameEncode_behavioralEq {step : W → U → W} {obs : I → W → Y}
    (R : Realization step obs) {w₁ w₂ : W} (h : R.encode w₁ = R.encode w₂) :
    behavioralEq step obs w₁ w₂ := by
  intro us i
  rw [← R.faithful i, ← R.faithful i, R.after_equivariant, R.after_equivariant, h]

/-- Canonical state space: quotient of `W` by exact behavioral congruence. -/
def CanonicalState (step : W → U → W) (obs : I → W → Y) :=
  Quot (behavioralEq step obs)

def canonicalEncode (step : W → U → W) (obs : I → W → Y) (w : W) :
    CanonicalState step obs :=
  Quot.mk _ w

def canonicalStep (step : W → U → W) (obs : I → W → Y) :
    CanonicalState step obs → U → CanonicalState step obs :=
  fun q u => Quot.lift (fun w => Quot.mk _ (step w u))
    (fun _ _ h => Quot.sound (behavioralEq_step h u)) q

def canonicalRead (step : W → U → W) (obs : I → W → Y) (i : I) :
    CanonicalState step obs → Y :=
  Quot.lift (obs i) (fun _ _ h => h [] i)

def canonicalRealization (step : W → U → W) (obs : I → W → Y) :
    Realization step obs where
  Z := CanonicalState step obs
  encode := canonicalEncode step obs
  stepZ := canonicalStep step obs
  readZ := canonicalRead step obs
  surj := Quot.exists_rep
  equivariant := fun _ _ => rfl
  faithful := fun _ _ => rfl

/-- Universal terminal property: every faithful equivariant realization admits a unique
structure-preserving surjection onto the canonical quotient. -/
theorem canonicalTerminal (step : W → U → W) (obs : I → W → Y)
    (R : Realization step obs) :
    ∃ π : RealizationHom R (canonicalRealization step obs),
      Function.Surjective π.toFun ∧
      ∀ π' : RealizationHom R (canonicalRealization step obs), π'.toFun = π.toFun := by
  classical
  let pick : R.Z → W := fun z => Classical.choose (R.surj z)
  have hpick : ∀ z, R.encode (pick z) = z := fun z => Classical.choose_spec (R.surj z)
  let f : R.Z → CanonicalState step obs := fun z => canonicalEncode step obs (pick z)
  have hf_enc : ∀ w, f (R.encode w) = canonicalEncode step obs w := by
    intro w
    apply Quot.sound
    exact R.sameEncode_behavioralEq (hpick (R.encode w))
  have hf_step : ∀ z u, f (R.stepZ z u) = canonicalStep step obs (f z) u := by
    intro z u
    obtain ⟨w, rfl⟩ := R.surj z
    rw [← R.equivariant w u, hf_enc (step w u), hf_enc w]
    rfl
  have hf_read : ∀ i z, canonicalRead step obs i (f z) = R.readZ i z := by
    intro i z
    obtain ⟨w, rfl⟩ := R.surj z
    rw [hf_enc w]
    exact (R.faithful i w).symm
  refine ⟨⟨f, hf_enc, hf_step, hf_read⟩, ?_, ?_⟩
  · intro q
    obtain ⟨w, rfl⟩ := Quot.exists_rep q
    exact ⟨R.encode w, hf_enc w⟩
  · intro π'
    funext z
    obtain ⟨w, rfl⟩ := R.surj z
    exact (π'.commEncode w).trans (hf_enc w).symm

/-- Any two terminal realizations of `(W, step, obs)` are uniquely isomorphic:
observer-independent uniqueness. -/
theorem terminalUniqueIso (step : W → U → W) (obs : I → W → Y)
    (T₁ T₂ : Realization step obs)
    (hT₁ : ∀ R : Realization step obs, ∃! f : R.Z → T₁.Z, ∀ w, f (R.encode w) = T₁.encode w)
    (hT₂ : ∀ R : Realization step obs, ∃! f : R.Z → T₂.Z, ∀ w, f (R.encode w) = T₂.encode w) :
    ∃ (f : T₁.Z → T₂.Z) (g : T₂.Z → T₁.Z),
      (∀ z₁, g (f z₁) = z₁) ∧ (∀ z₂, f (g z₂) = z₂) ∧
      (∀ w, f (T₁.encode w) = T₂.encode w) := by
  obtain ⟨f, hf, _⟩ := hT₂ T₁
  obtain ⟨g, hg, _⟩ := hT₁ T₂
  refine ⟨f, g, ?_, ?_, hf⟩
  · intro z₁
    obtain ⟨w, rfl⟩ := T₁.surj z₁
    rw [hf w, hg w]
  · intro z₂
    obtain ⟨w, rfl⟩ := T₂.surj z₂
    rw [hg w, hf w]

/-- Counterexample: a statically faithful representation that drops update-distinguished
information cannot support an equivariant transition map. -/
theorem nonEquivariantFailsOnUpdate :
    let step : Bool × Bool → Unit → Bool × Bool := fun p _ => (p.2, p.1)
    let obs : Bool × Bool → Bool := Prod.fst
    let badEncode : Bool × Bool → Bool := Prod.fst
    (∀ w, badEncode w = obs w) ∧
      ¬ ∃ stepZ : Bool → Unit → Bool, ∀ w u, badEncode (step w u) = stepZ (badEncode w) u := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨stepZ, h⟩
  have h₁ := h (false, false) ()
  have h₂ := h (false, true) ()
  simp only at h₁ h₂
  rw [← h₁] at h₂
  exact Bool.noConfusion h₂

end DynamicalRealization

/-! ## 2. Synthetic Blackwell Dominance (Garbling Preorder) -/

section Blackwell

variable {Θ X Y A : Type} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A]

/-- Expected Bayes risk of a randomized decision rule `d : X → A → ℝ` on channel `P`. -/
def bayesRisk (μ : Θ → ℝ) (loss : Θ → A → ℝ) (P : Θ → X → ℝ) (d : X → A → ℝ) : ℝ :=
  ∑ θ, μ θ * ∑ x, P θ x * ∑ a, d x a * loss θ a

/-- Markov composition (garbling) `(K ∘ P)(θ, y) = ∑ x, P(θ, x) * K(x, y)`. -/
def garble (P : Θ → X → ℝ) (K : X → Y → ℝ) (θ : Θ) (y : Y) : ℝ :=
  ∑ x, P θ x * K x y

/-- Induced decision rule on `X` pulling back `dY : Y → A → ℝ` through garbling `K`. -/
def pullbackRule (K : X → Y → ℝ) (dY : Y → A → ℝ) (x : X) (a : A) : ℝ :=
  ∑ y, K x y * dY y a

/-- Blackwell garbling theorem: if `Q = K ∘ P`, every decision rule on `Q` is matched
exactly in Bayes risk on `P` across *every* prior `μ` and *every* loss `loss` simultaneously. -/
theorem blackwellGarblingDominance (P : Θ → X → ℝ) (K : X → Y → ℝ)
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_sum : ∀ x, ∑ y, K x y = 1)
    (dY : Y → A → ℝ) (hdY_nonneg : ∀ y a, 0 ≤ dY y a) (hdY_sum : ∀ y, ∑ a, dY y a = 1) :
    let dX := pullbackRule K dY
    (∀ x a, 0 ≤ dX x a) ∧ (∀ x, ∑ a, dX x a = 1) ∧
    ∀ (μ : Θ → ℝ) (loss : Θ → A → ℝ),
      bayesRisk μ loss P dX = bayesRisk μ loss (garble P K) dY := by
  refine ⟨?_, ?_, ?_⟩
  · intro x a
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hK_nonneg x y) (hdY_nonneg y a)
  · intro x
    calc ∑ a, ∑ y, K x y * dY y a
        = ∑ y, ∑ a, K x y * dY y a := Finset.sum_comm
      _ = ∑ y, K x y * ∑ a, dY y a := by simp_rw [← Finset.mul_sum]
      _ = ∑ y, K x y * 1 := by simp_rw [hdY_sum]
      _ = 1 := by simp [hK_sum x]
  · intro μ loss
    unfold bayesRisk garble pullbackRule
    apply Finset.sum_congr rfl; intro θ _
    congr 1
    calc ∑ x, P θ x * ∑ a, (∑ y, K x y * dY y a) * loss θ a
        = ∑ x, ∑ y, ∑ a, P θ x * K x y * dY y a * loss θ a := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro a _
          ring
      _ = ∑ y, ∑ x, ∑ a, P θ x * K x y * dY y a * loss θ a := Finset.sum_comm
      _ = ∑ y, (∑ x, P θ x * K x y) * ∑ a, dY y a * loss θ a := by
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          ring

/-- Counterexample: strictly coarsening an informative binary channel to a constant channel
strictly increases minimum Bayes risk under 0-1 loss with uniform prior (0 vs 1/2). -/
theorem strictCoarseningLosesBlackwell :
    let μ : Bool → ℝ := fun _ => (1 : ℝ) / 2
    let loss : Bool → Bool → ℝ := fun θ a => if θ = a then 0 else 1
    let P_id : Bool → Bool → ℝ := fun θ x => if θ = x then 1 else 0
    let Q_const : Bool → Unit → ℝ := fun _ _ => 1
    let d_opt : Bool → Bool → ℝ := fun x a => if x = a then 1 else 0
    bayesRisk μ loss P_id d_opt = 0 ∧
      ∀ dQ : Unit → Bool → ℝ, (∀ a, 0 ≤ dQ () a) → (∑ a, dQ () a = 1) →
        bayesRisk μ loss Q_const dQ = (1 : ℝ) / 2 := by
  refine ⟨?_, ?_⟩
  · simp [bayesRisk]
  · intro dQ _ hsum
    simp [bayesRisk, Fintype.sum_bool] at hsum ⊢
    linarith

/-- Synthetic Fisher–Neyman Sufficiency Equivalence (Fritz 2020; Fritz–Gonda–Perrone–Rischel 2023):
if a channel `Q = garble P K` admits a sufficient recovery channel `R : Y → X → ℝ` with
`garble Q R = P`, then `P` and `Q` are exact Blackwell-equivalent: every decision rule on
either channel is matched identically in Bayes risk on the other across *every* prior and loss. -/
theorem syntheticSufficiencyBlackwellEquiv (P : Θ → X → ℝ) (K : X → Y → ℝ) (R : Y → X → ℝ)
    (hK_nonneg : ∀ x y, 0 ≤ K x y) (hK_sum : ∀ x, ∑ y, K x y = 1)
    (hR_nonneg : ∀ y x, 0 ≤ R y x) (hR_sum : ∀ y, ∑ x, R y x = 1)
    (hsuff : garble (garble P K) R = P) :
    (∀ (dY : Y → A → ℝ), (∀ y a, 0 ≤ dY y a) → (∀ y, ∑ a, dY y a = 1) →
      ∃ dX : X → A → ℝ, (∀ x a, 0 ≤ dX x a) ∧ (∀ x, ∑ a, dX x a = 1) ∧
        ∀ μ loss, bayesRisk μ loss P dX = bayesRisk μ loss (garble P K) dY) ∧
    (∀ (dX : X → A → ℝ), (∀ x a, 0 ≤ dX x a) → (∀ x, ∑ a, dX x a = 1) →
      ∃ dY : Y → A → ℝ, (∀ y a, 0 ≤ dY y a) ∧ (∀ y, ∑ a, dY y a = 1) ∧
        ∀ μ loss, bayesRisk μ loss (garble P K) dY = bayesRisk μ loss P dX) := by
  constructor
  · intro dY hdY_nn hdY_s
    obtain ⟨h1, h2, h3⟩ := blackwellGarblingDominance P K hK_nonneg hK_sum dY hdY_nn hdY_s
    exact ⟨pullbackRule K dY, h1, h2, h3⟩
  · intro dX hdX_nn hdX_s
    obtain ⟨h1, h2, h3⟩ := blackwellGarblingDominance (garble P K) R hR_nonneg hR_sum dX hdX_nn hdX_s
    refine ⟨pullbackRule R dX, h1, h2, fun μ loss => ?_⟩
    have := h3 μ loss
    rwa [hsuff] at this

end Blackwell

/-! ## 3. Exact Bregman–Pythagorean Identity & Rao–Blackwell Gauge Penalty -/

section BregmanPythagorean

variable {W Z M : Type} [Fintype W] [Fintype Z] [Fintype M]

/-- Squared Euclidean / Brier divergence `D₂(p, q) = ∑ m, (p m - q m)²`. -/
def brierDiv (p q : M → ℝ) : ℝ := ∑ m, (p m - q m) ^ 2

/-- General Bregman divergence generated by `Φ : (M → ℝ) → ℝ` with gradient `gradΦ`. -/
def bregmanDiv (Φ : (M → ℝ) → ℝ) (gradΦ : (M → ℝ) → M → ℝ) (p q : M → ℝ) : ℝ :=
  Φ p - Φ q - ∑ m, gradΦ q m * (p m - q m)

/-- Exact Generalized Pythagorean identity for *any* Bregman divergence around a weighted mean:
for weights `w ≥ 0` summing to `Wtot > 0`, letting `yBar m = (∑ i, w i * y i m) / Wtot`,
`∑ i, w i * D_Φ(y i, c) = ∑ i, w i * D_Φ(y i, yBar) + Wtot * D_Φ(yBar, c)`. -/
theorem generalBregmanPythagorean (Φ : (M → ℝ) → ℝ) (gradΦ : (M → ℝ) → M → ℝ)
    (w : W → ℝ) (y : W → M → ℝ) (c : M → ℝ) (hW : ∑ i, w i ≠ 0) :
    let Wtot := ∑ i, w i
    let yBar : M → ℝ := fun m => (∑ i, w i * y i m) / Wtot
    (∑ i, w i * bregmanDiv Φ gradΦ (y i) c) =
      (∑ i, w i * bregmanDiv Φ gradΦ (y i) yBar) + Wtot * bregmanDiv Φ gradΦ yBar c := by
  intro Wtot yBar
  have hmean : ∀ m, ∑ i, w i * (y i m - yBar m) = 0 := by
    intro m
    calc ∑ i, w i * (y i m - yBar m)
        = (∑ i, w i * y i m) - (∑ i, w i) * yBar m := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ i, w i * y i m) - Wtot * ((∑ i, w i * y i m) / Wtot) := rfl
      _ = 0 := by
          have hW' : Wtot ≠ 0 := hW
          field_simp [hW']
          ring
  have hcross : ∑ i, w i * (∑ m, (gradΦ c m - gradΦ yBar m) * (y i m - yBar m)) = 0 := by
    calc ∑ i, w i * (∑ m, (gradΦ c m - gradΦ yBar m) * (y i m - yBar m))
        = ∑ m, (gradΦ c m - gradΦ yBar m) * ∑ i, w i * (y i m - yBar m) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m _
          apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by simp [hmean]
  have hpt : ∀ i, bregmanDiv Φ gradΦ (y i) c - bregmanDiv Φ gradΦ (y i) yBar -
      bregmanDiv Φ gradΦ yBar c =
      - ∑ m, (gradΦ c m - gradΦ yBar m) * (y i m - yBar m) := by
    intro i
    unfold bregmanDiv
    rw [← Finset.sum_neg_distrib]
    have hsum_eq : ∑ m, -((gradΦ c m - gradΦ yBar m) * (y i m - yBar m)) =
        -(∑ m, gradΦ c m * (y i m - c m)) + (∑ m, gradΦ yBar m * (y i m - yBar m)) +
        (∑ m, gradΦ c m * (yBar m - c m)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    linarith
  have hdiff : (∑ i, w i * bregmanDiv Φ gradΦ (y i) c) -
      (∑ i, w i * bregmanDiv Φ gradΦ (y i) yBar) -
      Wtot * bregmanDiv Φ gradΦ yBar c = 0 := by
    calc (∑ i, w i * bregmanDiv Φ gradΦ (y i) c) -
          (∑ i, w i * bregmanDiv Φ gradΦ (y i) yBar) -
          Wtot * bregmanDiv Φ gradΦ yBar c
        = ∑ i, w i * (bregmanDiv Φ gradΦ (y i) c - bregmanDiv Φ gradΦ (y i) yBar -
            bregmanDiv Φ gradΦ yBar c) := by
          dsimp only [Wtot]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ i, w i * (- ∑ m, (gradΦ c m - gradΦ yBar m) * (y i m - yBar m)) := by
          simp_rw [hpt]
      _ = - ∑ i, w i * (∑ m, (gradΦ c m - gradΦ yBar m) * (y i m - yBar m)) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
      _ = 0 := by rw [hcross, neg_zero]
  linarith

/-- Conditional expectation of a vector-valued target `Y : W → M → ℝ` on each fiber of `T : W → Z`. -/
noncomputable def fiberCondMean [DecidableEq Z] (μ : W → ℝ) (T : W → Z) (Y : W → M → ℝ) (z : Z) (m : M) : ℝ :=
  if push T μ z = 0 then 0 else (∑ w, if T w = z then μ w * Y w m else 0) / push T μ z

/-- Exact Pythagorean decomposition of expected Brier divergence over *any* partition `T : W → Z`:
total risk = irreducible coarsening/environment error + model error on `Z`. -/
theorem bregmanPythagoreanConditional [DecidableEq Z] (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (T : W → Z) (Y : W → M → ℝ) (h : Z → M → ℝ) :
    let yBar := fiberCondMean μ T Y
    (∑ w, μ w * brierDiv (Y w) (h (T w))) =
      (∑ w, μ w * brierDiv (Y w) (yBar (T w))) +
      (∑ w, μ w * brierDiv (yBar (T w)) (h (T w))) := by
  intro yBar
  have hfiber : ∀ (f : W → ℝ), ∑ w, f w = ∑ z, ∑ w, if T w = z then f w else 0 := by
    intro f
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    simp
  rw [hfiber (fun w => μ w * brierDiv (Y w) (h (T w))),
      hfiber (fun w => μ w * brierDiv (Y w) (yBar (T w))),
      hfiber (fun w => μ w * brierDiv (yBar (T w)) (h (T w))),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro z _
  by_cases hz : push T μ z = 0
  · have hzero : ∀ w, T w = z → μ w = 0 := by
      intro w hw
      have h0 := zeroSlice (fun w' => if T w' = z then μ w' else 0)
        (fun w' => by split <;> [exact hμ w'; exact le_rfl]) hz w
      simpa [hw] using h0
    have h1 : ∀ (g : W → ℝ), (∑ w, if T w = z then μ w * g w else 0) = 0 := by
      intro g; apply Finset.sum_eq_zero; intro w _
      split_ifs with hT
      · rw [hzero w hT, zero_mul]
      · rfl
    simp [h1]
  · have hmean : ∀ m, ∑ w, (if T w = z then μ w * (Y w m - yBar z m) else 0) = 0 := by
      intro m
      have hsub : (∑ w, if T w = z then μ w * (Y w m - yBar z m) else 0) =
          (∑ w, if T w = z then μ w * Y w m else 0) - push T μ z * yBar z m := by
        unfold push
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro w _
        split_ifs <;> ring
      rw [hsub]
      simp only [yBar, fiberCondMean, hz, ↓reduceIte]
      field_simp [hz]
      ring
    have hcross : ∑ w, (if T w = z then μ w * (∑ m, 2 * (Y w m - yBar z m) * (yBar z m - h z m)) else 0) = 0 := by
      calc ∑ w, (if T w = z then μ w * (∑ m, 2 * (Y w m - yBar z m) * (yBar z m - h z m)) else 0)
          = ∑ w, ∑ m, (if T w = z then μ w * (Y w m - yBar z m) else 0) * (2 * (yBar z m - h z m)) := by
            apply Finset.sum_congr rfl; intro w _
            split_ifs
            · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            · simp
        _ = ∑ m, (∑ w, if T w = z then μ w * (Y w m - yBar z m) else 0) * (2 * (yBar z m - h z m)) := by
            rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
        _ = 0 := by simp [hmean]
    have hsplit : ∀ w, T w = z →
        brierDiv (Y w) (h (T w)) =
        brierDiv (Y w) (yBar (T w)) + brierDiv (yBar (T w)) (h (T w)) +
        ∑ m, 2 * (Y w m - yBar z m) * (yBar z m - h z m) := by
      intro w hT
      rw [hT]; unfold brierDiv
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    calc ∑ w, (if T w = z then μ w * brierDiv (Y w) (h (T w)) else 0)
        = ∑ w, ((if T w = z then μ w * brierDiv (Y w) (yBar (T w)) else 0) +
                (if T w = z then μ w * brierDiv (yBar (T w)) (h (T w)) else 0) +
                (if T w = z then μ w * (∑ m, 2 * (Y w m - yBar z m) * (yBar z m - h z m)) else 0)) := by
          apply Finset.sum_congr rfl; intro w _
          split_ifs with hT
          · rw [hsplit w hT]; ring
          · ring
      _ = (∑ w, if T w = z then μ w * brierDiv (Y w) (yBar (T w)) else 0) +
          (∑ w, if T w = z then μ w * brierDiv (yBar (T w)) (h (T w)) else 0) := by
          simp only [Finset.sum_add_distrib, hcross, add_zero]

/-- Rao–Blackwell strict gauge penalty: when the true target `Ystar` factors through a
minimal sufficient quotient `Tstar`, averaging *any* predictor `h'` on a finer space over
gauge fibers strictly lowers expected Brier risk whenever `h'` varies on a positive-mass fiber. -/
theorem raoBlackwellStrictGaugePenalty [DecidableEq Z] (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (Tstar : W → Z) (Ystar : Z → M → ℝ) (h' : W → M → ℝ) :
    let hBar := fiberCondMean μ Tstar h'
    (∑ w, μ w * brierDiv (Ystar (Tstar w)) (h' w)) =
      (∑ w, μ w * brierDiv (Ystar (Tstar w)) (hBar (Tstar w))) +
      (∑ w, μ w * brierDiv (h' w) (hBar (Tstar w))) ∧
    ((∃ w, 0 < μ w ∧ h' w ≠ hBar (Tstar w)) →
      (∑ w, μ w * brierDiv (Ystar (Tstar w)) (hBar (Tstar w))) <
      (∑ w, μ w * brierDiv (Ystar (Tstar w)) (h' w))) := by
  intro hBar
  have hsymm : ∀ p q : M → ℝ, brierDiv p q = brierDiv q p := by
    intro p q; unfold brierDiv; apply Finset.sum_congr rfl; intro m _; ring
  have hpyth := bregmanPythagoreanConditional μ hμ Tstar h' Ystar
  have heq : (∑ w, μ w * brierDiv (Ystar (Tstar w)) (h' w)) =
      (∑ w, μ w * brierDiv (Ystar (Tstar w)) (hBar (Tstar w))) +
      (∑ w, μ w * brierDiv (h' w) (hBar (Tstar w))) := by
    have h1 : (∑ w, μ w * brierDiv (Ystar (Tstar w)) (h' w)) =
        ∑ w, μ w * brierDiv (h' w) (Ystar (Tstar w)) := by
      apply Finset.sum_congr rfl; intro w _; rw [hsymm]
    have h2 : (∑ w, μ w * brierDiv (Ystar (Tstar w)) (hBar (Tstar w))) =
        ∑ w, μ w * brierDiv (hBar (Tstar w)) (Ystar (Tstar w)) := by
      apply Finset.sum_congr rfl; intro w _; rw [hsymm]
    linarith
  refine ⟨heq, ?_⟩
  rintro ⟨w₀, hw₀, hne⟩
  have hm : ∃ m, h' w₀ m ≠ hBar (Tstar w₀) m := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨m₀, hm₀⟩ := hm
  have hpos_div : 0 < brierDiv (h' w₀) (hBar (Tstar w₀)) := by
    unfold brierDiv
    have hterm : 0 < (h' w₀ m₀ - hBar (Tstar w₀) m₀) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hm₀)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun m => (h' w₀ m - hBar (Tstar w₀) m) ^ 2)
      (fun m _ => sq_nonneg _) (Finset.mem_univ m₀))
  have hpos_sum : 0 < ∑ w, μ w * brierDiv (h' w) (hBar (Tstar w)) := by
    have hterm : 0 < μ w₀ * brierDiv (h' w₀) (hBar (Tstar w₀)) := mul_pos hw₀ hpos_div
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun w => μ w * brierDiv (h' w) (hBar (Tstar w)))
      (fun w _ => mul_nonneg (hμ w) (Finset.sum_nonneg fun m _ => sq_nonneg _))
      (Finset.mem_univ w₀))
  linarith

end BregmanPythagorean

/-! ## 4. Shannon Statistical Complexity & Watanabe Total Correlation -/

section EntropyAndFactorization

/-- Shannon entropy (in nats) of a finite discrete distribution. -/
noncomputable def shannonH {A : Type} [Fintype A] (p : A → ℝ) : ℝ :=
  - ∑ a, if p a = 0 then 0 else p a * Real.log (p a)

/-- Conditional Shannon entropy `H(Z | π(Z))` measuring pure gauge overhead. -/
noncomputable def condGaugeH {Z S : Type} [Fintype Z] [DecidableEq S]
    (π : Z → S) (p : Z → ℝ) : ℝ :=
  - ∑ z, if p z = 0 then 0 else p z * Real.log (p z / push π p (π z))

/-- Shalizi–Crutchfield statistical complexity minimality:
any coarsening `π : Z → S` satisfies `H(Z) = H(S) + H(Z | S) ≥ H(S)`, with strict inequality
`H(Z) > H(S)` whenever `π` merges two distinct positive-mass states (excess gauge). -/
theorem shannonChainRuleGauge {Z S : Type} [Fintype Z] [Fintype S] [DecidableEq S]
    (π : Z → S) (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z) :
    shannonH p = shannonH (push π p) + condGaugeH π p ∧
    0 ≤ condGaugeH π p ∧
    ((∃ z₁ z₂, z₁ ≠ z₂ ∧ π z₁ = π z₂ ∧ 0 < p z₁ ∧ 0 < p z₂) →
      shannonH (push π p) < shannonH p) := by
  let q := push π p
  have hle : ∀ z, p z ≤ q (π z) := by
    intro z
    have h := Finset.single_le_sum
      (f := fun z' => if π z' = π z then p z' else 0)
      (fun z' _ => by split_ifs <;> [exact hp z'; exact le_rfl])
      (Finset.mem_univ z)
    simpa [q, push] using h
  have hchain : shannonH p = shannonH q + condGaugeH π p := by
    unfold shannonH condGaugeH
    have hpush_log : (∑ s, if q s = 0 then 0 else q s * Real.log (q s)) =
        ∑ z, if p z = 0 then 0 else p z * Real.log (q (π z)) := by
      have hfib : (∑ z, if p z = 0 then 0 else p z * Real.log (q (π z))) =
          ∑ s, ∑ z, if π z = s then (if p z = 0 then 0 else p z * Real.log (q (π z))) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _; simp
      rw [hfib]
      apply Finset.sum_congr rfl; intro s _
      by_cases hqs : q s = 0
      · simp only [hqs, ↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro z _
        split_ifs with hπ hpz
        · rfl
        · exfalso
          have hle_z := hle z
          rw [hπ, hqs] at hle_z
          exact hpz (le_antisymm hle_z (hp z))
        · rfl
      · simp only [hqs, ↓reduceIte]
        calc q s * Real.log (q s)
            = (∑ z, if π z = s then p z else 0) * Real.log (q s) := rfl
          _ = ∑ z, (if π z = s then p z else 0) * Real.log (q s) := Finset.sum_mul ..
          _ = ∑ z, if π z = s then (if p z = 0 then 0 else p z * Real.log (q (π z))) else 0 := by
              apply Finset.sum_congr rfl; intro z _
              by_cases hπ : π z = s
              · by_cases hpz : p z = 0 <;> simp [hπ, hpz]
              · simp [hπ]
    rw [hpush_log]
    have hcomb : (∑ z, if p z = 0 then 0 else p z * Real.log (p z)) =
        (∑ z, if p z = 0 then 0 else p z * Real.log (q (π z))) +
        (∑ z, if p z = 0 then 0 else p z * Real.log (p z / q (π z))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _
      by_cases hpz : p z = 0
      · simp [hpz]
      · have hp_pos : 0 < p z := lt_of_le_of_ne (hp z) (Ne.symm hpz)
        have hq_pos : 0 < q (π z) := lt_of_lt_of_le hp_pos (hle z)
        simp only [hpz, ↓reduceIte]
        rw [Real.log_div hpz (ne_of_gt hq_pos)]
        ring
    linarith
  have hterm_nonneg : ∀ z, 0 ≤ -(if p z = 0 then 0 else p z * Real.log (p z / q (π z))) := by
    intro z
    by_cases hpz : p z = 0
    · simp [hpz]
    · have hp_pos : 0 < p z := lt_of_le_of_ne (hp z) (Ne.symm hpz)
      have hq_pos : 0 < q (π z) := lt_of_lt_of_le hp_pos (hle z)
      have hratio_le : p z / q (π z) ≤ 1 := (div_le_one hq_pos).mpr (hle z)
      have hlog_le : Real.log (p z / q (π z)) ≤ 0 := Real.log_nonpos (le_of_lt (div_pos hp_pos hq_pos)) hratio_le
      simp only [hpz, ↓reduceIte]
      nlinarith
  have hgauge_nonneg : 0 ≤ condGaugeH π p := by
    unfold condGaugeH
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_nonneg fun z _ => hterm_nonneg z
  refine ⟨hchain, hgauge_nonneg, ?_⟩
  rintro ⟨z₁, z₂, hne, hπ, hp₁, hp₂⟩
  classical
  have hsum2 : p z₁ + p z₂ ≤ q (π z₁) := by
    have hpair : ({z₁, z₂} : Finset Z) ⊆ Finset.univ := Finset.subset_univ _
    have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun z => if π z = π z₁ then p z else 0)
      (fun z _ _ => by split_ifs <;> [exact hp z; exact le_rfl])
    rw [Finset.sum_pair hne] at hle_sum
    simpa [q, push, hπ] using hle_sum
  have hlt : p z₁ < q (π z₁) := by linarith
  have hq_pos : 0 < q (π z₁) := lt_trans hp₁ hlt
  have hratio_lt : p z₁ / q (π z₁) < 1 := (div_lt_one hq_pos).mpr hlt
  have hratio_pos : 0 < p z₁ / q (π z₁) := div_pos hp₁ hq_pos
  have hlog_neg : Real.log (p z₁ / q (π z₁)) < 0 := Real.log_neg hratio_pos hratio_lt
  have hterm_pos : 0 < -(if p z₁ = 0 then 0 else p z₁ * Real.log (p z₁ / q (π z₁))) := by
    simp only [ne_of_gt hp₁, ↓reduceIte]
    nlinarith
  have hgauge_pos : 0 < condGaugeH π p := by
    unfold condGaugeH
    rw [← Finset.sum_neg_distrib]
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun z _ => hterm_nonneg z) (Finset.mem_univ z₁))
  linarith

/-- Strict logarithm bound: `log t ≤ t - 1` for `t > 0`, with strict `<` whenever `t ≠ 1`. -/
lemma log_le_sub_one_strict {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ t - 1 ∧ (t ≠ 1 → Real.log t < t - 1) := by
  constructor
  · exact Real.log_le_sub_one_of_pos ht
  · intro hne
    have hlog_ne : Real.log t ≠ 0 := by
      intro h0
      have := congrArg Real.exp h0
      rw [Real.exp_log ht, Real.exp_zero] at this
      exact hne this
    have hexp := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log ht] at hexp
    linarith

/-- Watanabe Total Correlation (Mutual Information) is always nonnegative and vanishes
if and only if the joint distribution factors as an exact independent product. -/
theorem watanabeTotalCorrelationNonneg {X Y : Type} [Fintype X] [Fintype Y]
    (p : X × Y → ℝ) (hp : ∀ xy, 0 ≤ p xy) (hsum : ∑ xy, p xy = 1) :
    let pX : X → ℝ := fun x => ∑ y, p (x, y)
    let pY : Y → ℝ := fun y => ∑ x, p (x, y)
    0 ≤ shannonH pX + shannonH pY - shannonH p ∧
    (shannonH pX + shannonH pY - shannonH p = 0 ↔ ∀ x y, p (x, y) = pX x * pY y) := by
  intro pX pY
  have hpX_nonneg : ∀ x, 0 ≤ pX x := fun x => Finset.sum_nonneg fun y _ => hp (x, y)
  have hpY_nonneg : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun x _ => hp (x, y)
  have hpX_sum : ∑ x, pX x = 1 := by
    calc ∑ x, ∑ y, p (x, y) = ∑ xy : X × Y, p xy := (Fintype.sum_prod_type p).symm
      _ = 1 := hsum
  have hpY_sum : ∑ y, pY y = 1 := by
    calc ∑ y, ∑ x, p (x, y) = ∑ x, ∑ y, p (x, y) := Finset.sum_comm
      _ = 1 := hpX_sum
  have hprod_sum : ∑ xy : X × Y, pX xy.1 * pY xy.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hpY_sum, mul_one, hpX_sum]
  have hle_X : ∀ x y, p (x, y) ≤ pX x := fun x y =>
    Finset.single_le_sum (fun y' _ => hp (x, y')) (Finset.mem_univ y)
  have hle_Y : ∀ x y, p (x, y) ≤ pY y := fun x y =>
    Finset.single_le_sum (fun x' _ => hp (x', y)) (Finset.mem_univ x)
  have hX_lift : (∑ x, if pX x = 0 then 0 else pX x * Real.log (pX x)) =
      ∑ xy : X × Y, if p xy = 0 then 0 else p xy * Real.log (pX xy.1) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : pX x = 0
    · simp only [hx, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro y _
      have h0 : p (x, y) = 0 := le_antisymm (hx ▸ hle_X x y) (hp (x, y))
      simp [h0]
    · simp only [hx, ↓reduceIte]
      calc pX x * Real.log (pX x)
          = (∑ y, p (x, y)) * Real.log (pX x) := rfl
        _ = ∑ y, p (x, y) * Real.log (pX x) := Finset.sum_mul ..
        _ = ∑ y, if p (x, y) = 0 then 0 else p (x, y) * Real.log (pX x) := by
            apply Finset.sum_congr rfl; intro y _
            by_cases h0 : p (x, y) = 0 <;> simp [h0]
  have hY_lift : (∑ y, if pY y = 0 then 0 else pY y * Real.log (pY y)) =
      ∑ xy : X × Y, if p xy = 0 then 0 else p xy * Real.log (pY xy.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : pY y = 0
    · simp only [hy, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro x _
      have h0 : p (x, y) = 0 := le_antisymm (hy ▸ hle_Y x y) (hp (x, y))
      simp [h0]
    · simp only [hy, ↓reduceIte]
      calc pY y * Real.log (pY y)
          = (∑ x, p (x, y)) * Real.log (pY y) := rfl
        _ = ∑ x, p (x, y) * Real.log (pY y) := Finset.sum_mul ..
        _ = ∑ x, if p (x, y) = 0 then 0 else p (x, y) * Real.log (pY y) := by
            apply Finset.sum_congr rfl; intro x _
            by_cases h0 : p (x, y) = 0 <;> simp [h0]
  have hMI_eq : shannonH pX + shannonH pY - shannonH p =
      ∑ xy : X × Y, (if p xy = 0 then pX xy.1 * pY xy.2
        else (pX xy.1 * pY xy.2 - p xy) - p xy * Real.log ((pX xy.1 * pY xy.2) / p xy)) := by
    unfold shannonH
    rw [hX_lift, hY_lift]
    have hzero_sum : ∑ xy : X × Y, (pX xy.1 * pY xy.2 - p xy) = 0 := by
      rw [Finset.sum_sub_distrib, hprod_sum, hsum, sub_self]
    have hsplit : (∑ xy : X × Y, (if p xy = 0 then pX xy.1 * pY xy.2
        else (pX xy.1 * pY xy.2 - p xy) - p xy * Real.log ((pX xy.1 * pY xy.2) / p xy))) =
        (∑ xy : X × Y, (pX xy.1 * pY xy.2 - p xy)) -
        (∑ xy : X × Y, if p xy = 0 then 0 else p xy * Real.log ((pX xy.1 * pY xy.2) / p xy)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro xy _
      by_cases h0 : p xy = 0 <;> simp [h0]
    rw [hsplit, hzero_sum, zero_sub]
    have hlog_expand : (∑ xy : X × Y, if p xy = 0 then 0 else p xy * Real.log ((pX xy.1 * pY xy.2) / p xy)) =
        (∑ xy : X × Y, if p xy = 0 then 0 else p xy * Real.log (pX xy.1)) +
        (∑ xy : X × Y, if p xy = 0 then 0 else p xy * Real.log (pY xy.2)) -
        (∑ xy : X × Y, if p xy = 0 then 0 else p xy * Real.log (p xy)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro xy _
      by_cases h0 : p xy = 0
      · simp [h0]
      · have hp_pos : 0 < p xy := lt_of_le_of_ne (hp xy) (Ne.symm h0)
        have hX_pos : 0 < pX xy.1 := lt_of_lt_of_le hp_pos (hle_X xy.1 xy.2)
        have hY_pos : 0 < pY xy.2 := lt_of_lt_of_le hp_pos (hle_Y xy.1 xy.2)
        simp only [h0, ↓reduceIte]
        rw [Real.log_div (ne_of_gt (mul_pos hX_pos hY_pos)) h0,
            Real.log_mul (ne_of_gt hX_pos) (ne_of_gt hY_pos)]
        ring
    linarith
  let term : X × Y → ℝ := fun xy =>
    if p xy = 0 then pX xy.1 * pY xy.2
    else (pX xy.1 * pY xy.2 - p xy) - p xy * Real.log ((pX xy.1 * pY xy.2) / p xy)
  have hterm_nonneg : ∀ xy, 0 ≤ term xy := by
    intro xy; dsimp only [term]
    by_cases h0 : p xy = 0
    · simp only [h0, ↓reduceIte]; exact mul_nonneg (hpX_nonneg xy.1) (hpY_nonneg xy.2)
    · simp only [h0, ↓reduceIte]
      have hp_pos : 0 < p xy := lt_of_le_of_ne (hp xy) (Ne.symm h0)
      have hX_pos : 0 < pX xy.1 := lt_of_lt_of_le hp_pos (hle_X xy.1 xy.2)
      have hY_pos : 0 < pY xy.2 := lt_of_lt_of_le hp_pos (hle_Y xy.1 xy.2)
      have hratio_pos : 0 < (pX xy.1 * pY xy.2) / p xy := div_pos (mul_pos hX_pos hY_pos) hp_pos
      have hle := (log_le_sub_one_strict hratio_pos).1
      have hmul : p xy * Real.log ((pX xy.1 * pY xy.2) / p xy) ≤
          p xy * ((pX xy.1 * pY xy.2) / p xy - 1) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hp_pos)
      have hsimp : p xy * ((pX xy.1 * pY xy.2) / p xy - 1) = pX xy.1 * pY xy.2 - p xy := by
        field_simp [h0]
      linarith
  refine ⟨?_, ?_⟩
  · rw [hMI_eq]; exact Finset.sum_nonneg fun xy _ => hterm_nonneg xy
  · rw [hMI_eq]
    constructor
    · intro hzero x y
      have hxy := zeroSlice term hterm_nonneg hzero (x, y)
      dsimp only [term] at hxy
      by_cases h0 : p (x, y) = 0
      · simp only [h0, ↓reduceIte] at hxy; rw [h0, hxy]
      · simp only [h0, ↓reduceIte] at hxy
        have hp_pos : 0 < p (x, y) := lt_of_le_of_ne (hp (x, y)) (Ne.symm h0)
        have hX_pos : 0 < pX x := lt_of_lt_of_le hp_pos (hle_X x y)
        have hY_pos : 0 < pY y := lt_of_lt_of_le hp_pos (hle_Y x y)
        have hratio_pos : 0 < (pX x * pY y) / p (x, y) := div_pos (mul_pos hX_pos hY_pos) hp_pos
        by_contra hne
        have hratio_ne : (pX x * pY y) / p (x, y) ≠ 1 := by
          intro h1
          rw [div_eq_one_iff_eq h0] at h1
          exact hne h1.symm
        have hlt := (log_le_sub_one_strict hratio_pos).2 hratio_ne
        have hmul : p (x, y) * Real.log ((pX x * pY y) / p (x, y)) <
            p (x, y) * ((pX x * pY y) / p (x, y) - 1) :=
          mul_lt_mul_of_pos_left hlt hp_pos
        have hsimp : p (x, y) * ((pX x * pY y) / p (x, y) - 1) = pX x * pY y - p (x, y) := by
          field_simp [h0]
        linarith
    · intro hind
      apply Finset.sum_eq_zero; intro xy _
      have hxy := hind xy.1 xy.2
      by_cases h0 : p xy = 0
      · simp [h0, ← hxy]
      · simp only [h0, ↓reduceIte, ← hxy, div_self h0, Real.log_one, mul_zero, sub_self]

end EntropyAndFactorization

/-! ## 5. Fisher–Rao Schur Complement & Oblique Coordinate Blast Radius -/

section OrthogonalCoordinates

/-- Fisher–Rao Schur complement strict variance inflation:
for any positive-definite 2×2 symmetric Fisher information matrix `[[g₁₁, g₁₂], [g₁₂, g₂₂]]`,
the inverse variance bound `(G⁻¹)₁₁ = g₂₂ / (g₁₁ g₂₂ - g₁₂²) ≥ 1 / g₁₁`,
with strict inequality if and only if the coordinates have off-diagonal coupling `g₁₂ ≠ 0`. -/
theorem fisherSchurComplementStrict (g₁₁ g₁₂ g₂₂ : ℝ)
    (h11 : 0 < g₁₁) (_h22 : 0 < g₂₂) (hdet : 0 < g₁₁ * g₂₂ - g₁₂ ^ 2) :
    (1 : ℝ) / g₁₁ ≤ g₂₂ / (g₁₁ * g₂₂ - g₁₂ ^ 2) ∧
    ((1 : ℝ) / g₁₁ < g₂₂ / (g₁₁ * g₂₂ - g₁₂ ^ 2) ↔ g₁₂ ≠ 0) := by
  have hdiff : g₂₂ / (g₁₁ * g₂₂ - g₁₂ ^ 2) - 1 / g₁₁ =
      g₁₂ ^ 2 / (g₁₁ * (g₁₁ * g₂₂ - g₁₂ ^ 2)) := by
    rw [div_sub_div _ _ (ne_of_gt hdet) (ne_of_gt h11),
      div_eq_div_iff (mul_ne_zero (ne_of_gt hdet) (ne_of_gt h11))
        (mul_ne_zero (ne_of_gt h11) (ne_of_gt hdet))]
    ring
  have hden_pos : 0 < g₁₁ * (g₁₁ * g₂₂ - g₁₂ ^ 2) := mul_pos h11 hdet
  constructor
  · have hnn : 0 ≤ g₁₂ ^ 2 / (g₁₁ * (g₁₁ * g₂₂ - g₁₂ ^ 2)) :=
      div_nonneg (sq_nonneg g₁₂) (le_of_lt hden_pos)
    linarith
  · constructor
    · intro hlt hzero
      subst hzero
      simp at hdiff hlt
      linarith
    · intro hne
      have hpos : 0 < g₁₂ ^ 2 / (g₁₁ * (g₁₁ * g₂₂ - g₁₂ ^ 2)) :=
        div_pos (sq_pos_of_ne_zero hne) hden_pos
      linarith

/-- Oblique bijective coordinates spread a strictly local mechanism intervention across
both coordinates, whereas aligned product coordinates keep the second coordinate invariant. -/
theorem obliqueCoordinatesSpreadLocalUpdate :
    let intervene1 : Bool × Bool → Bool × Bool := fun (a, b) => (!a, b)
    let oblique : Bool × Bool → Bool × Bool := fun (a, b) => (a, xor a b)
    Function.Bijective oblique ∧
    (∀ p, (intervene1 p).2 = p.2) ∧
    (∀ p, (oblique (intervene1 p)).1 ≠ (oblique p).1 ∧
          (oblique (intervene1 p)).2 ≠ (oblique p).2) := by
  refine ⟨⟨?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all
  · intro ⟨u, v⟩
    exact ⟨(u, xor u v), by cases u <;> cases v <;> rfl⟩
  · intro ⟨a, b⟩
    cases a <;> cases b <;> decide

end OrthogonalCoordinates

/-! ## 6. Quantum Computational Mechanics Advantage (C_q < C_μ) & Compositional Abstraction Error -/

section QuantumAndCompositionalAbstraction

/-- **Quantum Computational Mechanics Advantage (`C_q < C_μ`, Gu–Wiesner–Rieper–Vedral 2012):**
For two uniform causal states embedded as non-orthogonal unit vectors `ψ₀, ψ₁ ∈ ℝ²` with
strictly positive overlap `c = ⟨ψ₀, ψ₁⟩ ∈ (0, 1)`, the steady-state density matrix
`ρ = (|ψ₀⟩⟨ψ₀| + |ψ₁⟩⟨ψ₁|) / 2` is diagonal with eigenvalues `(1 + c)/2` and `(1 - c)/2`,
and its von Neumann entropy `C_q = H((1+c)/2, (1-c)/2)` is **strictly smaller** than the
classical sharp-state statistical complexity `C_μ = H(1/2, 1/2) = log 2`.
Proves why continuous non-orthogonal latent representations strictly beat premature sharp
orthogonal discretization whenever sub-atomic semantic states overlap. -/
theorem quantumCompressionAdvantage (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    let a := Real.sqrt ((1 + c) / 2)
    let b := Real.sqrt ((1 - c) / 2)
    let ψ₀ : Bool → ℝ := fun i => if i then a else b
    let ψ₁ : Bool → ℝ := fun i => if i then a else -b
    let ρ : Bool → Bool → ℝ := fun i j => (ψ₀ i * ψ₀ j + ψ₁ i * ψ₁ j) / 2
    let eig : Bool → ℝ := fun i => if i then (1 + c) / 2 else (1 - c) / 2
    let unif : Bool → ℝ := fun _ => (1 : ℝ) / 2
    -- Unit norm and exact overlap `c`
    (∑ i, ψ₀ i * ψ₀ i = 1) ∧ (∑ i, ψ₁ i * ψ₁ i = 1) ∧ (∑ i, ψ₀ i * ψ₁ i = c) ∧
    -- Steady-state density matrix is diagonal with eigenvalues `(1 ± c) / 2`
    (ρ true true = (1 + c) / 2 ∧ ρ false false = (1 - c) / 2 ∧
     ρ true false = 0 ∧ ρ false true = 0) ∧
    -- Strict quantum compression advantage: C_q = S(ρ) < C_μ = log 2
    shannonH eig < shannonH unif := by
  intro a b ψ₀ ψ₁ ρ eig unif
  have h1p : 0 < (1 + c) / 2 := by linarith
  have h1m : 0 < (1 - c) / 2 := by linarith
  have ha2 : a * a = (1 + c) / 2 := Real.mul_self_sqrt (le_of_lt h1p)
  have hb2 : b * b = (1 - c) / 2 := Real.mul_self_sqrt (le_of_lt h1m)
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [ψ₀, Fintype.sum_bool, ha2, hb2]; ring
  · simp [ψ₁, Fintype.sum_bool, ha2, hb2]; ring
  · simp [ψ₀, ψ₁, Fintype.sum_bool, ha2, hb2]; ring
  · simp [ρ, ψ₀, ψ₁, ha2]
  · simp [ρ, ψ₀, ψ₁, hb2]
  · simp [ρ, ψ₀, ψ₁]
  · simp [ρ, ψ₀, ψ₁]
  · -- Prove shannonH eig < shannonH unif via `log_le_sub_one_strict`
    have h1p_ne : (1 + c) / 2 ≠ 0 := ne_of_gt h1p
    have h1m_ne : (1 - c) / 2 ≠ 0 := ne_of_gt h1m
    have hhalf_ne : (1 : ℝ) / 2 ≠ 0 := by norm_num
    have hHeig : shannonH eig =
        -(((1 + c) / 2) * Real.log ((1 + c) / 2) + ((1 - c) / 2) * Real.log ((1 - c) / 2)) := by
      simp [shannonH, eig, Fintype.sum_bool, h1p_ne, h1m_ne]
    have hHunif : shannonH unif = Real.log 2 := by
      simp [shannonH, unif, Fintype.sum_bool, hhalf_ne, Real.log_inv]
    rw [hHeig, hHunif]
    have hlog1 : Real.log ((1 + c) / 2) = Real.log (1 + c) - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have hlog2 : Real.log ((1 - c) / 2) = Real.log (1 - c) - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have ht1_pos : 0 < (1 : ℝ) / (1 + c) := div_pos zero_lt_one (by linarith)
    have ht1_ne : (1 : ℝ) / (1 + c) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq (by linarith)] at h; linarith
    have ht2_pos : 0 < (1 : ℝ) / (1 - c) := div_pos zero_lt_one (by linarith)
    have ht2_ne : (1 : ℝ) / (1 - c) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq (by linarith)] at h; linarith
    have hlt1 := (log_le_sub_one_strict ht1_pos).2 ht1_ne
    have hlt2 := (log_le_sub_one_strict ht2_pos).2 ht2_ne
    have hinv1 : Real.log ((1 : ℝ) / (1 + c)) = -Real.log (1 + c) := by
      rw [one_div, Real.log_inv]
    have hinv2 : Real.log ((1 : ℝ) / (1 - c)) = -Real.log (1 - c) := by
      rw [one_div, Real.log_inv]
    have hm1 : ((1 + c) / 2) * Real.log (1 + c) > c / 2 := by
      have hsub : Real.log (1 + c) > 1 - 1 / (1 + c) := by linarith
      have hmul := mul_lt_mul_of_pos_left hsub h1p
      have halg : ((1 + c) / 2) * (1 - 1 / (1 + c)) = c / 2 := by
        field_simp [show (1 + c : ℝ) ≠ 0 by linarith]; ring
      linarith
    have hm2 : ((1 - c) / 2) * Real.log (1 - c) > -c / 2 := by
      have hsub : Real.log (1 - c) > 1 - 1 / (1 - c) := by linarith
      have hmul := mul_lt_mul_of_pos_left hsub h1m
      have halg : ((1 - c) / 2) * (1 - 1 / (1 - c)) = -c / 2 := by
        field_simp [show (1 - c : ℝ) ≠ 0 by linarith]; ring
      linarith
    rw [hlog1, hlog2]
    linarith

/-- L1 distance between two discrete distributions on `X`. -/
def l1Dist {X : Type} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x, |p x - q x|

/-- Markov kernel contraction in L1 distance (Data Processing Inequality for TV/L1):
applying any row-stochastic Markov kernel `K` never amplifies L1 distance. -/
theorem markovL1Contraction {X Y : Type} [Fintype X] [Fintype Y]
    (K : X → Y → ℝ) (hK_nn : ∀ x y, 0 ≤ K x y) (hK_sum : ∀ x, ∑ y, K x y = 1)
    (p q : X → ℝ) :
    l1Dist (fun y => ∑ x, p x * K x y) (fun y => ∑ x, q x * K x y) ≤ l1Dist p q := by
  unfold l1Dist
  calc ∑ y, |(∑ x, p x * K x y) - (∑ x, q x * K x y)|
      = ∑ y, |∑ x, (p x - q x) * K x y| := by
        apply Finset.sum_congr rfl; intro y _
        rw [← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ ∑ y, ∑ x, |(p x - q x) * K x y| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, ∑ y, |p x - q x| * K x y := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        rw [abs_mul, abs_of_nonneg (hK_nn x y)]
    _ = ∑ x, |p x - q x| := by
        apply Finset.sum_congr rfl; intro x _
        rw [← Finset.mul_sum, hK_sum x, mul_one]

/-- **Compositional Causal Abstraction Error Bound (Rischel–Weichwald 2021):**
If two stochastic maps `K₁ ≈ K₁'` and `K₂ ≈ K₂'` have worst-case row L1 errors `ε₁` and `ε₂`
respectively, their composition has row L1 error at most `ε₁ + ε₂`.
In particular, exact transformations (`ε₁ = ε₂ = 0`) compose with identically zero error. -/
theorem compositionalAbstractionErrorBound {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (K₁ K₁' : X → Y → ℝ) (K₂ K₂' : Y → Z → ℝ) (ε₁ ε₂ : ℝ)
    (hK₁'_nn : ∀ x y, 0 ≤ K₁' x y) (hK₁'_sum : ∀ x, ∑ y, K₁' x y = 1)
    (hK₂_nn : ∀ y z, 0 ≤ K₂ y z) (hK₂_sum : ∀ y, ∑ z, K₂ y z = 1)
    (hε₁ : ∀ x, l1Dist (K₁ x) (K₁' x) ≤ ε₁)
    (hε₂ : ∀ y, l1Dist (K₂ y) (K₂' y) ≤ ε₂) :
    ∀ x, l1Dist (garble K₁ K₂ x) (garble K₁' K₂' x) ≤ ε₁ + ε₂ := by
  intro x
  have htri : l1Dist (garble K₁ K₂ x) (garble K₁' K₂' x) ≤
      l1Dist (garble K₁ K₂ x) (garble K₁' K₂ x) +
      l1Dist (garble K₁' K₂ x) (garble K₁' K₂' x) := by
    unfold l1Dist
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => abs_sub_le _ _ _
  have h1 : l1Dist (garble K₁ K₂ x) (garble K₁' K₂ x) ≤ ε₁ :=
    le_trans (markovL1Contraction K₂ hK₂_nn hK₂_sum (K₁ x) (K₁' x)) (hε₁ x)
  have h2 : l1Dist (garble K₁' K₂ x) (garble K₁' K₂' x) ≤ ε₂ := by
    unfold l1Dist garble
    calc ∑ z, |(∑ y, K₁' x y * K₂ y z) - (∑ y, K₁' x y * K₂' y z)|
        = ∑ z, |∑ y, K₁' x y * (K₂ y z - K₂' y z)| := by
          apply Finset.sum_congr rfl; intro z _
          rw [← Finset.sum_sub_distrib]
          congr 1; apply Finset.sum_congr rfl; intro y _; ring
      _ ≤ ∑ z, ∑ y, |K₁' x y * (K₂ y z - K₂' y z)| :=
          Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, K₁' x y * l1Dist (K₂ y) (K₂' y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          unfold l1Dist; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z _
          rw [abs_mul, abs_of_nonneg (hK₁'_nn x y)]
      _ ≤ ∑ y, K₁' x y * ε₂ :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hε₂ y) (hK₁'_nn x y)
      _ = ε₂ := by rw [← Finset.sum_mul, hK₁'_sum x, one_mul]
  linarith

end QuantumAndCompositionalAbstraction

end S1
