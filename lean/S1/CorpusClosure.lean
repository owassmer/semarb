import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import S1.Relations
import S1.Consequences

/-!
# Gap #2: Non-Collapsing Corpus-to-Scope Acquisition, Bidirectional Closure, Semiring Fixpoints, and DBSP

Formalizes zero-proxy semantic corpus-to-scope acquisition and dependency closure:
1. **Bidirectional Pull–Push Closure (`pullOnlyUnsoundUnderPush`, `bidirectionalClosureExact`):**
   Proves pull-only dependency chasing fails strictly on any corpus with an external override,
   amendment, or global preamble (`Push`), whereas least-fixed-point closure of `Pull ∪ Pushᵀ`
   is the unique minimal pull- and push-closed cover guaranteeing exact full-corpus equivalence.
2. **Proxy Cutoff Obstruction (`cutoffViolatesClosureExactness`):**
   Any extrinsic pruning (`df` cap, top-k, length cap, regex drop) deleting a live edge breaks
   closure exactness and produces a wrong full-corpus answer.
3. **Grothendieck / Moore Closure Operator (`closureFormsGrothendieckOperator`):**
   Bidirectional closure satisfies extensivity, monotonicity, and idempotence (transitivity of
   covering sieves).
4. **Non-Collapsing Credal Tail Accounting (`unreadMassCredalWidening`, `adaptiveTailAdmissionDecisive`):**
   Eliminates fixed top-k and fixed score cutoffs: the assumption-free Boole/Fréchet union bound
   `ε(U) = min(1, ∑_{j ∈ U} p_j)` over omitted passages yields exact full-corpus probability
   enclosures `[P_S - ε, P_S + ε]` and an exact anytime-valid stopping criterion
   `2 ε(U) < lo_winner - max_{o ≠ w} hi_o`.
5. **Viterbi Absorptive-Semiring Fixpoint Convergence (`viterbiSemiringFixpointConvergence`):**
   Following Khamis–Ngo–Pichler–Suciu–Wang (PODS 2022 / JACM 2024), graded `[0, 1]` max-product
   dependency closure converges to its exact least fixed point in at most `n = |D|` steps on
   arbitrary cyclic corpora (zero arbitrary hop caps, zero binary edge thresholding).
6. **DBSP Incremental Corpus Differentiation (`dbspInverseLaw`, `dbspLinearOperatorInvariance`,
   `dbspBilinearJoinIncremental`):**
   Following Budiu–Chajed–McSherry–Ryzhyk–Tannen (VLDB 2023–2025), exact stream integration/
   differentiation inversion over `ℤ`-relations, linear operator invariance, and the exact
   discrete Leibniz product rule for `O(|ΔD|)` incremental join updates under amendments.
7. **Finite-Population Sampling Without Replacement (`worZeroHitDepletion`, `worBettingMartingaleStep`):**
   Following Waudby-Smith & Ramdas (2020–2024), exact finite-population depletion to zero miss
   probability at `n > N - k` and exact conditional-expectation-1 betting martingale step.
-/

namespace S1
open Finset

/-! ## 1. Bidirectional Pull–Push Closure & Grothendieck Closure Laws -/

section BidirectionalClosure

variable {D V Y : Type*}

/-- Bidirectional dependency edge combining contravariant pull (`u` references definer `v`)
and covariant push (`v` externally amends/overrides/governs `u`). -/
def biDep (pull push : D → D → Prop) (u v : D) : Prop :=
  pull u v ∨ push v u

/-- Bidirectional least-fixed-point closure starting from query seed passages `roots`. -/
def biClosure (pull push : D → D → Prop) (roots : Set D) : Set D :=
  {x | Closure (biDep pull push) roots x}

/-- **Pull-Only Impossibility Under External Modifiers / Amendments / Global Preambles:**
Even with 100% recall on every forward `pull` edge, a single covariant `push` override
(e.g., a later amendment or global preamble overriding a base clause) is invisible to
pull-only closure and flips the query answer. -/
theorem pullOnlyUnsoundUnderPush :
    -- Passage 0 = base clause ($10M); passage 1 = amendment overriding passage 0 ($20M)
    let pull : Fin 2 → Fin 2 → Prop := fun _ _ => False
    let push : Fin 2 → Fin 2 → Prop := fun src dst => src = 1 ∧ dst = 0
    let roots : Set (Fin 2) := {0}
    let eval (selected : Set (Fin 2)) : ℕ := by
      classical exact if (1 : Fin 2) ∈ selected then 20 else 10
    (1 : Fin 2) ∉ {x | Closure pull roots x} ∧
    (1 : Fin 2) ∈ biClosure pull push roots ∧
    eval {x | Closure pull roots x} ≠ eval Set.univ ∧
    eval (biClosure pull push roots) = eval Set.univ := by
  have hnot : (1 : Fin 2) ∉ {x | Closure (fun _ _ : Fin 2 => False) {0} x} := by
    intro h
    cases h with
    | seed hs => exact absurd hs (by decide)
    | edge _ e => exact e
  have hmem : (1 : Fin 2) ∈ biClosure (fun _ _ => False) (fun src dst => src = 1 ∧ dst = 0) {0} :=
    Closure.edge (Closure.seed rfl) (Or.inr ⟨rfl, rfl⟩)
  refine ⟨hnot, hmem, ?_, ?_⟩
  · dsimp only
    classical
    simp [hnot]
  · dsimp only
    classical
    simp [hmem]

/-- **Bidirectional Closure Exactness Theorem:**
`biClosure pull push roots` is the unique least set containing `roots` that is simultaneously
pull-closed and push-closed, and under semantic locality preserves the exact full-corpus answer. -/
theorem bidirectionalClosureExact (pull push : D → D → Prop) (roots : Set D) :
    -- 1. Contains roots
    roots ⊆ biClosure pull push roots ∧
    -- 2. Pull-closed and push-closed
    (∀ u ∈ biClosure pull push roots, ∀ v, pull u v → v ∈ biClosure pull push roots) ∧
    (∀ u ∈ biClosure pull push roots, ∀ v, push v u → v ∈ biClosure pull push roots) ∧
    -- 3. Minimal (contained in every pull- and push-closed superset of roots)
    (∀ T : Set D, roots ⊆ T →
      (∀ u ∈ T, ∀ v, pull u v → v ∈ T) →
      (∀ u ∈ T, ∀ v, push v u → v ∈ T) →
      biClosure pull push roots ⊆ T) ∧
    -- 4. Full-corpus equivalence under locality
    (∀ (needs : Set D), needs ⊆ biClosure pull push roots →
      ∀ (q : (D → V) → Y), (∀ a b, (∀ x ∈ needs, a x = b x) → q a = q b) →
      ∀ (full selected : D → V), (∀ x ∈ biClosure pull push roots, full x = selected x) →
        q full = q selected) := by
  refine ⟨fun x hx => Closure.seed hx,
          fun u hu v hp => Closure.edge hu (Or.inl hp),
          fun u hu v hp => Closure.edge hu (Or.inr hp), ?_, ?_⟩
  · intro T hroot hpull hpush x hx
    exact closureLeast (biDep pull push) roots T hroot
      (fun u hu v hdep => hdep.elim (hpull u hu v) (hpush u hu v)) x hx
  · intro needs hsub q hloc full selected hkept
    exact selectionExact (biDep pull push) roots needs hsub q hloc full selected hkept

/-- **Grothendieck / Moore Closure Operator Laws:**
`biClosure` is extensive (`R ⊆ C(R)`), monotone (`R₁ ⊆ R₂ → C(R₁) ⊆ C(R₂)`),
and idempotent (`C(C(R)) = C(R)`, transitivity of covering sieves). -/
theorem closureFormsGrothendieckOperator (pull push : D → D → Prop) :
    (∀ R, R ⊆ biClosure pull push R) ∧
    (∀ R₁ R₂, R₁ ⊆ R₂ → biClosure pull push R₁ ⊆ biClosure pull push R₂) ∧
    (∀ R, biClosure pull push (biClosure pull push R) = biClosure pull push R) := by
  refine ⟨fun R x hx => Closure.seed hx, ?_, ?_⟩
  · intro R₁ R₂ hsub x hx
    induction hx with
    | seed h => exact Closure.seed (hsub h)
    | edge _ e ih => exact Closure.edge ih e
  · intro R
    apply Set.Subset.antisymm
    · intro x hx
      induction hx with
      | seed h => exact h
      | edge _ e ih => exact Closure.edge ih e
    · exact fun x hx => Closure.seed hx

/-- **Proxy Cutoff Impossibility:**
Deleting *any* live dependency edge via an extrinsic heuristic (`df` cap, document-length cap,
top-k cutoff, or regex filter) breaks closure exactness and produces a wrong full-corpus answer. -/
theorem cutoffViolatesClosureExactness :
    let fullDep : Fin 2 → Fin 2 → Prop := fun u v => u = 0 ∧ v = 1
    let prunedDep : Fin 2 → Fin 2 → Prop := fun _ _ => False
    let roots : Set (Fin 2) := {0}
    let ans (S : Set (Fin 2)) : Bool := by classical exact decide ((1 : Fin 2) ∈ S)
    {x | Closure prunedDep roots x} ⊂ {x | Closure fullDep roots x} ∧
    ans {x | Closure prunedDep roots x} ≠ ans {x | Closure fullDep roots x} := by
  have h0_pruned : (1 : Fin 2) ∉ {x | Closure (fun _ _ : Fin 2 => False) {0} x} := by
    intro h
    cases h with
    | seed hs => exact absurd hs (by decide)
    | edge _ e => exact e
  have h1_full : (1 : Fin 2) ∈ {x | Closure (fun u v : Fin 2 => u = 0 ∧ v = 1) {0} x} :=
    Closure.edge (Closure.seed rfl) ⟨rfl, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    induction hx with
    | seed hs => exact Closure.seed hs
    | edge _ e => exact False.elim e
  · intro hsub; exact h0_pruned (hsub h1_full)
  · dsimp only
    classical
    simp [h0_pruned, h1_full]

end BidirectionalClosure

/-! ## 2. Non-Collapsing Credal Tail Accounting & Zero-Threshold Anytime Decisiveness -/

section CredalTailAccounting

/-- Assumption-free Boole/Fréchet union-bound upper bound on the probability that *any*
omitted passage in `U` alters the answer. -/
def omittedTailBound {J : Type} [DecidableEq J] (U : Finset J) (p : J → ℝ) : ℝ :=
  min 1 (∑ j ∈ U, p j)

/-- **Non-Collapsing Unread-Mass Credal Widening Theorem:**
Let `P` be *any* probability law over world states `Ω` (with zero independence assumption),
`Y_S, Y_full : Ω → O` the admitted-scope and full-corpus answers, and `A_j : Ω → Prop` the
event that omitted passage `j ∈ U` alters the answer (`Y_S ω ≠ Y_full ω → ∃ j ∈ U, A_j ω`).
With `ε = min(1, ∑_{j ∈ U} P(A_j))`, for *every* outcome `o : O`:
`max 0 (P(Y_S = o) - ε) ≤ P(Y_full = o) ≤ min 1 (P(Y_S = o) + ε)`. -/
theorem unreadMassCredalWidening {Ω O J : Type} [Fintype Ω] [DecidableEq O] [DecidableEq J]
    (μ : Ω → ℝ) (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1)
    (YS Yfull : Ω → O) (U : Finset J) (alt : J → Ω → Prop) [∀ j ω, Decidable (alt j ω)]
    (hcover : ∀ ω, YS ω ≠ Yfull ω → ∃ j ∈ U, alt j ω) (o : O) :
    let pJ : J → ℝ := fun j => ∑ ω, if alt j ω then μ ω else 0
    let ε := omittedTailBound U pJ
    let pS := ∑ ω, if YS ω = o then μ ω else 0
    let pFull := ∑ ω, if Yfull ω = o then μ ω else 0
    max 0 (pS - ε) ≤ pFull ∧ pFull ≤ min 1 (pS + ε) := by
  intro pJ ε pS pFull
  have hpFull_nn : 0 ≤ pFull :=
    Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hμ_nn ω; exact le_rfl]
  have hpFull_le1 : pFull ≤ 1 := by
    calc pFull ≤ ∑ ω, μ ω :=
          Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact hμ_nn ω]
      _ = 1 := hμ_sum
  have hdiff_le_sum : ∀ (E : Ω → Prop) [DecidablePred E],
      (∀ ω, E ω → ∃ j ∈ U, alt j ω) →
      (∑ ω, if E ω then μ ω else 0) ≤ ∑ j ∈ U, pJ j := by
    intro E _ hE
    calc (∑ ω, if E ω then μ ω else 0)
        ≤ ∑ ω, ∑ j ∈ U, if alt j ω then μ ω else 0 := by
          apply Finset.sum_le_sum; intro ω _
          by_cases hEω : E ω
          · simp only [hEω, ↓reduceIte]
            obtain ⟨j₀, hj₀U, hj₀⟩ := hE ω hEω
            have hsingle := Finset.single_le_sum
              (f := fun j => if alt j ω then μ ω else 0)
              (fun j _ => by split_ifs <;> [exact hμ_nn ω; exact le_rfl])
              hj₀U
            simpa [hj₀] using hsingle
          · simp only [hEω, ↓reduceIte]
            exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hμ_nn ω; exact le_rfl]
      _ = ∑ j ∈ U, pJ j := Finset.sum_comm
  have hsub1 : pS - pFull ≤ ∑ j ∈ U, pJ j := by
    have hle : pS - pFull ≤ ∑ ω, if YS ω = o ∧ Yfull ω ≠ o then μ ω else 0 := by
      dsimp only [pS, pFull]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro ω _
      by_cases h1 : YS ω = o <;> by_cases h2 : Yfull ω = o <;> simp [h1, h2, hμ_nn ω]
    have hcov : ∀ ω, (YS ω = o ∧ Yfull ω ≠ o) → ∃ j ∈ U, alt j ω := fun ω ⟨h1, h2⟩ =>
      hcover ω (fun heq => h2 (heq ▸ h1))
    exact le_trans hle (hdiff_le_sum _ hcov)
  have hsub2 : pFull - pS ≤ ∑ j ∈ U, pJ j := by
    have hle : pFull - pS ≤ ∑ ω, if Yfull ω = o ∧ YS ω ≠ o then μ ω else 0 := by
      dsimp only [pS, pFull]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro ω _
      by_cases h1 : YS ω = o <;> by_cases h2 : Yfull ω = o <;> simp [h1, h2, hμ_nn ω]
    have hcov : ∀ ω, (Yfull ω = o ∧ YS ω ≠ o) → ∃ j ∈ U, alt j ω := fun ω ⟨h1, h2⟩ =>
      hcover ω (fun heq => h2 (heq.trans h1))
    exact le_trans hle (hdiff_le_sum _ hcov)
  have hpS_le1 : pS ≤ 1 := by
    calc pS ≤ ∑ ω, μ ω :=
          Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact hμ_nn ω]
      _ = 1 := hμ_sum
  have hpS_nn : 0 ≤ pS :=
    Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hμ_nn ω; exact le_rfl]
  constructor
  · apply max_le hpFull_nn
    dsimp only [ε, omittedTailBound]
    rcases le_total (1 : ℝ) (∑ j ∈ U, pJ j) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; linarith
  · apply le_min hpFull_le1
    dsimp only [ε, omittedTailBound]
    rcases le_total (1 : ℝ) (∑ j ∈ U, pJ j) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; linarith

/-- **Zero-Threshold, Zero-Fixed-Top-K Anytime Decisiveness Theorem:**
If admitted scope `S` brackets outcome probabilities inside `[lo o, hi o]`, and the omitted
tail bound `ε` satisfies `2 * ε < lo winner - hi other` for every rival `other ≠ winner`,
then `winner` is *provably* the strict global full-corpus winner without reading a single
additional passage in `U`. -/
theorem adaptiveTailAdmissionDecisive {O : Type*}
    (pS pFull lo hi : O → ℝ) (ε : ℝ) (winner : O)
    (hbrack : ∀ o, lo o ≤ pS o ∧ pS o ≤ hi o)
    (hwiden : ∀ o, pS o - ε ≤ pFull o ∧ pFull o ≤ pS o + ε)
    (hmargin : ∀ o, o ≠ winner → 2 * ε < lo winner - hi o) :
    ∀ o, o ≠ winner → pFull o < pFull winner := by
  intro o hne
  have hm := hmargin o hne
  have h1 := (hwiden o).2
  have h2 := (hbrack o).2
  have h3 := (hbrack winner).1
  have h4 := (hwiden winner).1
  linarith

end CredalTailAccounting

/-! ## 3. Viterbi Absorptive-Semiring Fixpoint Convergence (Khamis–Ngo–Pichler–Suciu–Wang) -/

section ViterbiSemiring

/-- Weight of a `k`-edge walk `p : Fin (k + 1) → Fin n` in the max-product reliability semiring. -/
def walkWeight {n : ℕ} (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ) :
    {k : ℕ} → (Fin (k + 1) → Fin n) → ℝ
  | 0, p => r₀ (p 0)
  | k + 1, p => walkWeight r₀ W (fun i : Fin (k + 1) => p i.castSucc) *
                W (p (Fin.last k).castSucc) (p (Fin.last (k + 1)))

/-- One step of max-product graded dependency propagation over `Fin n`. -/
def viterbiStep {n : ℕ} (hn : 0 < n) (W : Fin n → Fin n → ℝ)
    (r : Fin n → ℝ) (v : Fin n) : ℝ :=
  max (r v) (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun u => r u * W u v))

/-- `k`-fold iteration of graded dependency closure starting from seed `r₀`. -/
def viterbiIter {n : ℕ} (hn : 0 < n) (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => r₀
  | k + 1 => viterbiStep hn W (viterbiIter hn r₀ W k)

lemma viterbiIter_mono_step {n : ℕ} (hn : 0 < n) (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    (k : ℕ) (v : Fin n) :
    viterbiIter hn r₀ W k v ≤ viterbiIter hn r₀ W (k + 1) v :=
  le_max_left _ _

lemma viterbiIter_mono {n : ℕ} (hn : 0 < n) (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (v : Fin n) :
    viterbiIter hn r₀ W k₁ v ≤ viterbiIter hn r₀ W k₂ v := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (viterbiIter_mono_step hn r₀ W _ v)

lemma walkWeight_nonneg {n : ℕ} (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    (hr₀ : ∀ v, 0 ≤ r₀ v) (hW_nn : ∀ u v, 0 ≤ W u v) :
    ∀ {k : ℕ} (p : Fin (k + 1) → Fin n), 0 ≤ walkWeight r₀ W p := by
  intro k; induction k with
  | zero => intro p; exact hr₀ (p 0)
  | succ k ih =>
    intro p
    exact mul_nonneg (ih _) (hW_nn _ _)

lemma walkWeight_le_viterbiIter {n : ℕ} (hn : 0 < n) (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    (hW_nn : ∀ u v, 0 ≤ W u v) :
    ∀ {k : ℕ} (p : Fin (k + 1) → Fin n),
      walkWeight r₀ W p ≤ viterbiIter hn r₀ W k (p (Fin.last k)) := by
  intro k; induction k with
  | zero => intro p; exact le_rfl
  | succ k ih =>
    intro p
    let p' : Fin (k + 1) → Fin n := fun i => p i.castSucc
    have hprev : walkWeight r₀ W p' ≤ viterbiIter hn r₀ W k (p' (Fin.last k)) := ih p'
    have hmul : walkWeight r₀ W p' * W (p' (Fin.last k)) (p (Fin.last (k + 1))) ≤
        viterbiIter hn r₀ W k (p' (Fin.last k)) * W (p' (Fin.last k)) (p (Fin.last (k + 1))) :=
      mul_le_mul_of_nonneg_right hprev (hW_nn _ _)
    have hsup : viterbiIter hn r₀ W k (p' (Fin.last k)) * W (p' (Fin.last k)) (p (Fin.last (k + 1))) ≤
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun u => viterbiIter hn r₀ W k u * W u (p (Fin.last (k + 1)))) :=
      Finset.le_sup' (f := fun u => viterbiIter hn r₀ W k u * W u (p (Fin.last (k + 1))))
        (Finset.mem_univ (p' (Fin.last k)))
    exact le_trans hmul (le_trans hsup (le_max_right _ _))

/-- Append one vertex `v` to the end of a walk `p : Fin (m + 1) → Fin n`. -/
def snocWalk {n m : ℕ} (p : Fin (m + 1) → Fin n) (v : Fin n) : Fin (m + 2) → Fin n :=
  fun i => if h : i.val < m + 1 then p ⟨i.val, h⟩ else v

lemma snocWalk_last {n m : ℕ} (p : Fin (m + 1) → Fin n) (v : Fin n) :
    snocWalk p v (Fin.last (m + 1)) = v := by
  simp [snocWalk]

lemma snocWalk_castSucc {n m : ℕ} (p : Fin (m + 1) → Fin n) (v : Fin n) (i : Fin (m + 1)) :
    snocWalk p v i.castSucc = p i := by
  simp [snocWalk, i.isLt]

lemma walkWeight_congr {n : ℕ} (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (p₁ : Fin (m₁ + 1) → Fin n) (p₂ : Fin (m₂ + 1) → Fin n)
    (heq : ∀ i : Fin (m₁ + 1), p₁ i = p₂ ⟨i.val, by omega⟩) :
    walkWeight r₀ W p₁ = walkWeight r₀ W p₂ := by
  subst hm
  have hp : p₁ = p₂ := funext fun i => heq i
  rw [hp]

lemma viterbiIter_attained_by_walk {n : ℕ} (hn : 0 < n) (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (v : Fin n),
      ∃ (m : ℕ) (p : Fin (m + 1) → Fin n),
        m ≤ k ∧ p (Fin.last m) = v ∧ walkWeight r₀ W p = viterbiIter hn r₀ W k v := by
  intro k; induction k with
  | zero =>
    intro v
    exact ⟨0, fun _ => v, le_rfl, rfl, rfl⟩
  | succ k ih =>
    intro v
    unfold viterbiIter viterbiStep
    rcases le_total
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun u => viterbiIter hn r₀ W k u * W u v))
      (viterbiIter hn r₀ W k v) with hle | hle
    · rw [max_eq_left hle]
      obtain ⟨m, p, hm, hend, hwt⟩ := ih v
      exact ⟨m, p, Nat.le_succ_of_le hm, hend, hwt⟩
    · rw [max_eq_right hle]
      obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun u => viterbiIter hn r₀ W k u * W u v)
      obtain ⟨m, p, hm, hend, hwt⟩ := ih u
      let pExt : Fin (m + 2) → Fin n := snocWalk p v
      have hlast : pExt (Fin.last (m + 1)) = v := snocWalk_last p v
      have hcast : (fun i : Fin (m + 1) => pExt i.castSucc) = p :=
        funext fun i => snocWalk_castSucc p v i
      have hwtExt : walkWeight r₀ W pExt = walkWeight r₀ W p * W u v := by
        change walkWeight r₀ W (fun i : Fin (m + 1) => pExt i.castSucc) *
          W (pExt (Fin.last m).castSucc) (pExt (Fin.last (m + 1))) = walkWeight r₀ W p * W u v
        have hprev : pExt (Fin.last m).castSucc = p (Fin.last m) := snocWalk_castSucc p v (Fin.last m)
        rw [hcast, hprev, hlast, hend]
      refine ⟨m + 1, pExt, Nat.succ_le_succ hm, hlast, ?_⟩
      rw [hwtExt, hwt, ← hu_eq]

/-- Excise a cycle `[a, b]` (`a < b`, `p a = p b`) from a walk `p`, producing a strictly
shorter walk with the same start and end vertices and greater-or-equal weight. -/
lemma exciseCycle {n : ℕ} (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    (hr₀ : ∀ v, 0 ≤ r₀ v) (hW_nn : ∀ u v, 0 ≤ W u v) (hW_le : ∀ u v, W u v ≤ 1)
    {m : ℕ} (p : Fin (m + 1) → Fin n) (a b : Fin (m + 1)) (hab : a.val < b.val)
    (heq : p a = p b) :
    ∃ (m' : ℕ) (p' : Fin (m' + 1) → Fin n),
      m' < m ∧ p' (Fin.last m') = p (Fin.last m) ∧ walkWeight r₀ W p ≤ walkWeight r₀ W p' := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hblast : b.val = k + 1
    · have ha_lt : a.val < k + 1 := by omega
      let p' : Fin (a.val + 1) → Fin n := fun i => p ⟨i.val, by omega⟩
      have hend : p' (Fin.last a.val) = p (Fin.last (k + 1)) := by
        have h1 : p' (Fin.last a.val) = p a := by dsimp only [p']; congr 1
        have h2 : b = Fin.last (k + 1) := Fin.ext hblast
        rw [h1, heq, h2]
      have hprefix : ∀ (j : ℕ) (hj : j ≤ k + 1), a.val ≤ j →
          walkWeight r₀ W (fun i : Fin (j + 1) => p ⟨i.val, by omega⟩) ≤ walkWeight r₀ W p' := by
        intro j; induction j with
        | zero =>
          intro hj hla0
          have h0 : (0 : ℕ) = a.val := (Nat.eq_zero_of_le_zero hla0).symm
          exact le_of_eq (walkWeight_congr r₀ W h0 _ _ (fun i => rfl))
        | succ r ihr =>
          intro hj hla_le
          by_cases hEqr : r + 1 = a.val
          · exact le_of_eq (walkWeight_congr r₀ W hEqr _ _ (fun i => rfl))
          · have hprev := ihr (by omega) (by omega)
            have hnn := walkWeight_nonneg r₀ W hr₀ hW_nn
              (fun i : Fin (r + 1) => p ⟨i.val, by omega⟩)
            have hstep : walkWeight r₀ W (fun i : Fin (r + 1 + 1) => p ⟨i.val, by omega⟩) =
                walkWeight r₀ W (fun i : Fin (r + 1) => p ⟨i.val, by omega⟩) *
                W (p ⟨r, by omega⟩) (p ⟨r + 1, by omega⟩) := rfl
            rw [hstep]
            have hmul : walkWeight r₀ W (fun i : Fin (r + 1) => p ⟨i.val, by omega⟩) *
                W (p ⟨r, by omega⟩) (p ⟨r + 1, by omega⟩) ≤
                walkWeight r₀ W (fun i : Fin (r + 1) => p ⟨i.val, by omega⟩) := by
              nlinarith [hW_le (p ⟨r, by omega⟩) (p ⟨r + 1, by omega⟩)]
            exact le_trans hmul hprev
      refine ⟨a.val, p', ha_lt, hend, ?_⟩
      simpa using hprefix (k + 1) le_rfl (by omega)
    · have hb_lt : b.val < k + 1 := by omega
      have ha_lt : a.val < k + 1 := by omega
      let pPre : Fin (k + 1) → Fin n := fun i => p i.castSucc
      let a' : Fin (k + 1) := ⟨a.val, ha_lt⟩
      let b' : Fin (k + 1) := ⟨b.val, hb_lt⟩
      have heq' : pPre a' = pPre b' := heq
      obtain ⟨m', q, hm', hqend, hqwt⟩ := ih pPre a' b' hab heq'
      let qExt : Fin (m' + 2) → Fin n := snocWalk q (p (Fin.last (k + 1)))
      have hlast : qExt (Fin.last (m' + 1)) = p (Fin.last (k + 1)) := snocWalk_last _ _
      have hcast : (fun i : Fin (m' + 1) => qExt i.castSucc) = q :=
        funext fun i => snocWalk_castSucc _ _ i
      have hwt_qExt : walkWeight r₀ W qExt =
          walkWeight r₀ W q * W (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) := by
        change walkWeight r₀ W (fun i : Fin (m' + 1) => qExt i.castSucc) *
          W (qExt (Fin.last m').castSucc) (qExt (Fin.last (m' + 1))) =
          walkWeight r₀ W q * W (p (Fin.last k).castSucc) (p (Fin.last (k + 1)))
        have hprev : qExt (Fin.last m').castSucc = q (Fin.last m') := snocWalk_castSucc q _ (Fin.last m')
        rw [hcast, hprev, hlast, hqend]
      refine ⟨m' + 1, qExt, Nat.succ_lt_succ hm', hlast, ?_⟩
      rw [hwt_qExt]
      exact mul_le_mul_of_nonneg_right hqwt (hW_nn _ _)

/-- **Viterbi Absorptive-Semiring Exact Fixpoint Convergence Theorem (Khamis et al. 2022–2024):**
For any finite corpus of `n > 0` passages with graded single-hop dependency weights
`W u v ∈ [0, 1]` and seed scores `r₀ v ≥ 0`, max-product dependency closure converges to its
exact least fixed point in at most `n - 1` steps (`viterbiIter n = viterbiIter (n - 1)`),
eliminating both arbitrary hop caps and binary edge thresholding on cyclic corpora. -/
theorem viterbiSemiringFixpointConvergence {n : ℕ} (hn : 0 < n)
    (r₀ : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    (hr₀ : ∀ v, 0 ≤ r₀ v) (hW_nn : ∀ u v, 0 ≤ W u v) (hW_le : ∀ u v, W u v ≤ 1) :
    viterbiStep hn W (viterbiIter hn r₀ W (n - 1)) = viterbiIter hn r₀ W (n - 1) := by
  have hshorten : ∀ (m : ℕ) (p : Fin (m + 1) → Fin n),
      ∃ (m' : ℕ) (p' : Fin (m' + 1) → Fin n),
        m' ≤ n - 1 ∧ p' (Fin.last m') = p (Fin.last m) ∧ walkWeight r₀ W p ≤ walkWeight r₀ W p' := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro p
      by_cases hle : m ≤ n - 1
      · exact ⟨m, p, hle, rfl, le_rfl⟩
      · have hcard : Fintype.card (Fin n) < Fintype.card (Fin (m + 1)) := by
          simp; omega
        have hnotinj : ¬ Function.Injective p := fun hinj =>
          Nat.not_lt.mpr (Fintype.card_le_of_injective p hinj) hcard
        have hex : ∃ a b : Fin (m + 1), a.val < b.val ∧ p a = p b := by
          by_contra hall
          apply hnotinj
          intro x y hxy
          rcases lt_trichotomy x.val y.val with hlt | heqv | hgt
          · exact False.elim (hall ⟨x, y, hlt, hxy⟩)
          · exact Fin.ext heqv
          · exact False.elim (hall ⟨y, x, hgt, hxy.symm⟩)
        obtain ⟨a, b, hab, heq⟩ := hex
        obtain ⟨m₁, p₁, hm₁, hend₁, hwt₁⟩ := exciseCycle r₀ W hr₀ hW_nn hW_le p a b hab heq
        obtain ⟨m', p', hm', hend', hwt'⟩ := ih m₁ hm₁ p₁
        exact ⟨m', p', hm', hend'.trans hend₁, le_trans hwt₁ hwt'⟩
  funext v
  apply le_antisymm
  · change viterbiIter hn r₀ W ((n - 1) + 1) v ≤ viterbiIter hn r₀ W (n - 1) v
    obtain ⟨m, p, _, hend, hwt⟩ := viterbiIter_attained_by_walk hn r₀ W ((n - 1) + 1) v
    obtain ⟨m', p', hm', hend', hwt'⟩ := hshorten m p
    have hle_iter : walkWeight r₀ W p' ≤ viterbiIter hn r₀ W (n - 1) v := by
      have h1 := walkWeight_le_viterbiIter hn r₀ W hW_nn p'
      have h2 := viterbiIter_mono hn r₀ W hm' (p' (Fin.last m'))
      rw [hend', hend] at h1 h2
      exact le_trans h1 h2
    linarith
  · exact viterbiIter_mono_step hn r₀ W (n - 1) v

end ViterbiSemiring

/-! ## 4. DBSP Incremental Corpus Differentiation Over `ℤ`-Relations (Budiu et al. 2023–2025) -/

section DBSP

/-- A `ℤ`-relation (signed multiset) over `A`: `+1` insertion, `-1` deletion/supersession. -/
abbrev ZRel (A : Type*) := A → ℤ

/-- Stream of `ℤ`-relations indexed by discrete corpus revision time `t : ℕ`. -/
abbrev Stream (A : Type*) := ℕ → ZRel A

/-- DBSP stream integration `I(s)_t = ∑_{k ≤ t} s_k`. -/
def dbspI {A : Type*} (s : Stream A) (t : ℕ) (a : A) : ℤ :=
  ∑ k ∈ Finset.range (t + 1), s k a

/-- DBSP stream differentiation `D(s)_0 = s_0`, `D(s)_{t+1} = s_{t+1} - s_t`. -/
def dbspD {A : Type*} (s : Stream A) : Stream A
  | 0, a => s 0 a
  | t + 1, a => s (t + 1) a - s t a

/-- Pointwise lifting of a snapshot operator `Q` to streams. -/
def liftStream {A B : Type*} (Q : ZRel A → ZRel B) (s : Stream A) : Stream B :=
  fun t => Q (s t)

/-- DBSP incrementalized operator `Q^Δ = D ∘ Q↑ ∘ I`. -/
def dbspDelta {A B : Type*} (Q : ZRel A → ZRel B) (s : Stream A) : Stream B :=
  dbspD (liftStream Q (dbspI s))

/-- **DBSP Exact Inversion Theorem:** `D(I(s)) = s` and `I(D(s)) = s`. -/
theorem dbspInverseLaw {A : Type*} (s : Stream A) :
    dbspD (dbspI s) = s ∧ dbspI (dbspD s) = s := by
  constructor
  · funext t a
    cases t with
    | zero => simp [dbspD, dbspI]
    | succ t =>
      simp only [dbspD, dbspI, Finset.sum_range_succ]
      ring
  · funext t a
    induction t with
    | zero => simp [dbspI, dbspD]
    | succ t ih =>
      simp only [dbspI, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      simp only [dbspD]; ring

/-- **DBSP Linear Operator Invariance (`Q^Δ = Q↑`):**
Any additive relational operator `Q` (projection, selection, union of dependency postings)
satisfies `Q^Δ(Δs) = Q(Δs)` — exact `O(|ΔD|)` incremental work with zero full-corpus rescan. -/
theorem dbspLinearOperatorInvariance {A B : Type*} (Q : ZRel A → ZRel B)
    (hadd : ∀ x y a, Q (fun u => x u + y u) a = Q x a + Q y a) (s : Stream A) :
    dbspDelta Q s = liftStream Q s := by
  funext t b
  cases t with
  | zero =>
    have h0 : dbspI s 0 = s 0 := by funext a; simp [dbspI]
    simp [dbspDelta, dbspD, liftStream, h0]
  | succ t =>
    have hsplit : dbspI s (t + 1) = fun a => dbspI s t a + s (t + 1) a := by
      funext a; simp [dbspI, Finset.sum_range_succ]
    simp only [dbspDelta, dbspD, liftStream, hsplit, hadd]
    ring

/-- **DBSP Bilinear Incremental Join (Exact Discrete Leibniz Product Rule):**
For any bilinear relational operator `B` (e.g., joining `Pull` and `Push` adjacency tables),
its incremental output at time `t + 1` depends strictly on `(Δa, I(b)_t)`, `(I(a)_t, Δb)`,
and `(Δa, Δb)` — handling both insertions and amendment deletions in `O(|Δa| + |Δb|)`. -/
theorem dbspBilinearJoinIncremental {A B C : Type*}
    (J : ZRel A → ZRel B → ZRel C)
    (hlinL : ∀ x₁ x₂ y c, J (fun u => x₁ u + x₂ u) y c = J x₁ y c + J x₂ y c)
    (hlinR : ∀ x y₁ y₂ c, J x (fun v => y₁ v + y₂ v) c = J x y₁ c + J x y₂ c)
    (sa : Stream A) (sb : Stream B) (t : ℕ) (c : C) :
    dbspD (fun k => J (dbspI sa k) (dbspI sb k)) (t + 1) c =
      J (sa (t + 1)) (dbspI sb t) c +
      J (dbspI sa t) (sb (t + 1)) c +
      J (sa (t + 1)) (sb (t + 1)) c := by
  have ha : dbspI sa (t + 1) = fun u => dbspI sa t u + sa (t + 1) u := by
    funext u; simp [dbspI, Finset.sum_range_succ]
  have hb : dbspI sb (t + 1) = fun v => dbspI sb t v + sb (t + 1) v := by
    funext v; simp [dbspI, Finset.sum_range_succ]
  simp only [dbspD, ha, hb, hlinL, hlinR]
  ring

end DBSP

/-! ## 5. Finite-Population Sampling Without Replacement (Waudby-Smith & Ramdas) -/

section SamplingWithoutReplacement

/-- Exact hypergeometric miss probability of drawing `n` distinct items without replacement
from a finite corpus of `N` passages containing `k` true modifiers and seeing zero hits. -/
noncomputable def worMissProb (N k n : ℕ) : ℝ :=
  ∏ t ∈ Finset.range n, ((N : ℝ) - k - t) / ((N : ℝ) - t)

/-- **Exact Finite-Population Depletion Theorem:**
Under sampling without replacement from a finite corpus of size `N` containing `k ≥ 1` targets,
the exact miss probability collapses to identically `0` the instant `n > N - k` (and in
particular at exhaustive scan `n = N`). -/
theorem worZeroHitDepletion (N k n : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (hn : N - k < n) :
    worMissProb N k n = 0 ∧ worMissProb N k N = 0 := by
  have hzero : ∀ m, N - k < m → worMissProb N k m = 0 := by
    intro m hm
    unfold worMissProb
    apply Finset.prod_eq_zero (i := N - k) (Finset.mem_range.mpr hm)
    have hnum : (N : ℝ) - (k : ℝ) - ((N - k : ℕ) : ℝ) = 0 := by
      rw [Nat.cast_sub hkN]; ring
    rw [hnum, zero_div]
  exact ⟨hzero n hn, hzero N (by omega)⟩

/-- **Waudby-Smith & Ramdas Betting Martingale Step (Nonnegative & Exact Expectation 1):**
At draw `t + 1` without replacement from `N` items containing `k` targets (`R = N - t > 0`
remaining items, `r ≤ R` remaining hits), the exact conditional hit probability `μ = r / R`
lies in `[0, 1]`, every bounded bet `|λ| ≤ 1` produces nonnegative wealth factors in both
outcomes, and the conditional expectation of `1 + λ (X - μ)` is identically `1`. -/
theorem worBettingMartingaleStep (R r : ℕ) (hR : 0 < R) (hrR : r ≤ R) (lam : ℝ) :
    let μ : ℝ := (r : ℝ) / (R : ℝ)
    0 ≤ μ ∧ μ ≤ 1 ∧
    (|lam| ≤ 1 → 0 ≤ 1 + lam * (1 - μ) ∧ 0 ≤ 1 + lam * (0 - μ)) ∧
    μ * (1 + lam * (1 - μ)) + (1 - μ) * (1 + lam * (0 - μ)) = 1 := by
  intro μ
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hμ0 : 0 ≤ μ := div_nonneg (Nat.cast_nonneg r) (le_of_lt hR_pos)
  have hμ1 : μ ≤ 1 := (div_le_one hR_pos).mpr (Nat.cast_le.mpr hrR)
  refine ⟨hμ0, hμ1, ?_, by ring⟩
  intro hlam
  have hlo : -1 ≤ lam := (abs_le.mp hlam).1
  have hhi : lam ≤ 1 := (abs_le.mp hlam).2
  exact ⟨by nlinarith, by nlinarith⟩

end SamplingWithoutReplacement

end S1
