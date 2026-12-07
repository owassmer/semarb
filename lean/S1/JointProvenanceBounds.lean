import S1.QuantitativeCredal
import Mathlib.Data.Matrix.Mul

/-!
# Joint Provenance, Sensitivity-Weighted Hybrid Bounds, Wasserstein Metric Propagation, Observable Algebras, and Revision Decomposition

This module unifies Gaps #1, #2, and #3 over a single shared typed completion space
`Γ ⊆ Σ p : Prog, Val p`, formalizing and machine-verifying:

1. **Dependent-Sum Typed Completions & Joint Interpretation-Observation Coupling:**
   - `dependentCompletionJointVsIndependent`: on `Σ p : Bool, Val p` with coupled
     `(threshold, observation) ∈ {(10, 9), (20, 19)}` (`1/2` each), joint evaluation gives
     `P(obs ≤ thresh) = 1`, whereas independent marginals drop certainty to `3/4`.

2. **Boolean Provenance Closure on Shared Completions vs. Viterbi Max-Product:**
   - `boolProvConvergence`: exact `≤ N - 1` simple-path fixpoint convergence of Boolean
     provenance `ρ_v^{(k+1)} = ρ_v^{(k)} ∨ ∃ u, ρ_u^{(k)} ∧ e_{uv}` pointwise on completions,
     preserving arbitrary edge dependence.
   - `boolProvVsViterbiSeparation`: exact two-case separation showing true reachability probability
     (`3/4` parallel, `1/2` shared serial) strictly diverges from Viterbi max-product (`1/2`, `1/4`).

3. **Structural Omitted-Source Certificate `M_S = ⋁_{v ∉ S} ρ_v` (Eq. 4):**
   - `semanticLocalityTVBound`: derives `TV(F_# Q, (F_S)_# Q) ≤ Q(M_S)` structurally from
     semantic locality `M_S γ = false → F γ = F_S γ`.
   - `jointAcquisitionBoundEq4`: `TV(F_# P, (F_S)_# Q) ≤ min 1 (TV(P, Q) + Q(M_S))`.
   - `provenanceEventStrictlyTighterThanUnionBound`: `Q(M_S) ≤ min 1 (∑_{v ∉ S} Q(ρ_v))` with
     exact `n`-passage shared-event witness (`1/n` vs union bound `1`).

4. **Dobrushin Contraction & Sensitivity-Weighted Hybrid Chain Bounds (Eqs. 5 & 6):**
   - `dobrushinContraction`: exact finite Dobrushin contraction `TV(K_# p, K_# q) ≤ η · TV(p, q)`.
   - `dobrushinHybridChainTVBound` (Eq. 5) & `dobrushinSensitivityBrierBound` (Eq. 6):
     sharpens `endToEndBrierProportionalityBound` by `E_{P_{<i}}[η_i²]`.
   - `dobrushinAndOrUncertainProgramExample`: `AND`/`OR` compiler uncertainty on two fair bits
     (`η_C = 1/2`, answer TV `1/4` vs compiler TV `1/2`, collapsing to `0` when `a = b`).
   - `structuralAcquisitionPlusDobrushinBound`: unifies structural `Q(M_S)` with Eq. (6).

5. **Wasserstein `W₁` Metric Propagation, Consequence-Weighted Omission, & Threshold Boundary Mass (Eqs. 7–9):**
   - `w1KR_le_coupling` & `w1DiscreteMetricEqTV`: Kantorovich–Rubinstein `W₁` weak duality and
     exact recovery `W₁ = TV` on the discrete metric.
   - `w1HybridChainBoundEq7` & `w1ConsequenceWeightedOmissionEq8`: Lipschitz chain propagation
     and consequence-weighted omission bound `E_Q[d(F, F_S) · 1_{M_S}] + ∑ E[L_i W₁(p_i, q_i)]`.
   - `unboundedConsequenceNecessityWitness`: probability `ε` with jump `1/ε` gives expected error `1`.
   - `clippedGradeAndW1GradedSeparation`: `1/10`-Lipschitz attainment on `clip((x-10)/10, 0, 1)`
     and exact `W₁(δ_{1/2}, (1/2)δ₀ + (1/2)δ₁) = 1/2`.
   - `thresholdBoundaryMassInequalityEq9`: exact boundary-mass inequality
     `|P(val ≥ t) - Q(val ≥ t)| ≤ P(|val - t| ≤ r) + E_γ[|val X - val Y|] / r`.

6. **Observable-Algebra Partition Theorem (Eq. 10) & Cramér–Rao Reparametrization Invariance:**
   - `observableAlgebraPartitionTheorem`: every unital subalgebra `A ⊆ (Γ → ℝ)` contains every
     equivalence-class indicator `1_C`, equals the algebra of `~_A`-invariant functions, and
     derives a primitive-idempotent MECE partition.
   - `observableAlgebraStrongLumpability` & `observableAlgebraConditioningClosure`: adjoint-update
     closure forces strong lumpability `T̄_a(C, D)` and closes exact conditioning `E[f | ℓ]`.
   - `cramerRaoReparametrizationInvariance`: exact `n × n` invariance of `(∇ψ)ᵀ G⁻¹ (∇ψ)` under
     invertible reparametrization `θ = θ(η)` (correcting earlier Fisher-Schur framing).

7. **Revision Decomposition (Eq. 11) & Reevaluation Without Recompilation:**
   - `revisionDecompositionEq11`: signed-measure identity and `TV(F'_# P', F_# P) ≤ TV(P', P) + P(F' ≠ F)`.
   - `reevaluationWithoutRecompilation`: shared-source conditioning shifts answer TV by `1/2`
     with `F' = F` (zero recompilation).
-/

namespace S1

/-! ## 1. Dependent-Sum Typed Completions & Joint Interpretation-Observation Coupling -/

section DependentCompletions

/-- **Dependent-Sum Coupled Interpretation vs. Independent Marginals:**
On the dependent sum `Σ p : Bool, Val p` where interpretation `false` pairs `(threshold=10, obs=9)`
and interpretation `true` pairs `(threshold=20, obs=19)` (each with probability `1/2`):
1. Under the joint law over typed completions, `obs ≤ threshold` holds with probability `1`.
2. Under independent marginals (preserving both marginal laws `{10, 20}` and `{9, 19}` exactly),
   the spurious pair `(10, 19)` enters with probability `1/4`, dropping `P(obs ≤ threshold)` to `3/4`. -/
theorem dependentCompletionJointVsIndependent :
    let Val : Bool → Type := fun _ => ℝ × ℝ
    let comp : Bool → Σ p : Bool, Val p := fun p =>
      if p then ⟨true, (20, 19)⟩ else ⟨false, (10, 9)⟩
    let evalComp : (Σ p : Bool, Val p) → Bool := fun ⟨_, (thresh, obs)⟩ => decide (obs ≤ thresh)
    let pJoint : Bool → ℝ := fun _ => 1 / 2
    let threshVal : Bool → ℝ := fun p => if p then 20 else 10
    let obsVal : Bool → ℝ := fun p => if p then 19 else 9
    let pIndep : Bool × Bool → ℝ := fun _ => 1 / 4
    (eventProb pJoint (fun p => evalComp (comp p) = true) = 1) ∧
    (∀ b, margLeft pIndep b = 1 / 2 ∧ margRight pIndep b = 1 / 2) ∧
    (eventProb pIndep (fun pq => obsVal pq.2 ≤ threshVal pq.1) = 3 / 4) := by
  intro Val comp evalComp pJoint threshVal obsVal pIndep
  refine ⟨?_, ?_, ?_⟩
  · unfold eventProb
    simp [comp, evalComp, pJoint, Fintype.sum_bool]
    norm_num
  · intro b; cases b <;> simp [margLeft, margRight, pIndep, Fintype.sum_bool] <;> norm_num
  · unfold eventProb
    simp [pIndep, obsVal, threshVal, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

end DependentCompletions

/-! ## 2. Boolean Provenance Closure on Shared Completions vs. Viterbi Max-Product -/

section BooleanProvenance

variable {V Γ : Type} [Fintype V] [DecidableEq V]

/-- `k`-step Boolean provenance closure on shared completions `γ : Γ`:
`ρ_v^{(0)}(γ) = r_v(γ)`, `ρ_v^{(k+1)}(γ) = ρ_v^{(k)}(γ) ∨ ∃ u, ρ_u^{(k)}(γ) ∧ e_{uv}(γ)`. -/
def boolProvIter (r : V → Γ → Bool) (e : V → V → Γ → Bool) : ℕ → V → Γ → Bool
  | 0, v, γ => r v γ
  | k + 1, v, γ =>
    boolProvIter r e k v γ || decide (∃ u : V, boolProvIter r e k u γ = true ∧ e u v γ = true)

omit [DecidableEq V] in
/-- Monotonicity of Boolean provenance iteration in step count `k`. -/
lemma boolProvIter_mono (r : V → Γ → Bool) (e : V → V → Γ → Bool) :
    ∀ k m v γ, k ≤ m → boolProvIter r e k v γ = true → boolProvIter r e m v γ = true := by
  intro k m v γ hkm
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk; exact id
  | succ m ih =>
    by_cases hle : k ≤ m
    · intro h; simp only [boolProvIter, Bool.or_eq_true]; exact Or.inl (ih hle h)
    · have hk : k = m + 1 := by omega
      subst hk; exact id

/-- Walk characterization of Boolean provenance: `boolProvIter r e k v γ = true` iff there exists
a walk of length `m ≤ k` from a root `u` (`r u γ = true`) to `v` along active edges `e _ _ γ = true`. -/
def HasActiveWalk (r : V → Γ → Bool) (e : V → V → Γ → Bool) (γ : Γ) :
    ℕ → V → Prop
  | 0, v => r v γ = true
  | k + 1, v => HasActiveWalk r e γ k v ∨ ∃ u, HasActiveWalk r e γ k u ∧ e u v γ = true

omit [DecidableEq V] in
lemma boolProvIter_iff_hasActiveWalk (r : V → Γ → Bool) (e : V → V → Γ → Bool) (γ : Γ) :
    ∀ k v, boolProvIter r e k v γ = true ↔ HasActiveWalk r e γ k v := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    simp only [boolProvIter, HasActiveWalk, Bool.or_eq_true, decide_eq_true_eq, ih]

/-- Explicit walk list representation to excise cycles cleanly. -/
def IsValidWalk (r : V → Γ → Bool) (e : V → V → Γ → Bool) (γ : Γ) :
    List V → V → Prop
  | [], v => r v γ = true
  | u :: rest, v => e u v γ = true ∧ IsValidWalk r e γ rest u

omit [Fintype V] [DecidableEq V] in
lemma hasActiveWalk_iff_exists_list (r : V → Γ → Bool) (e : V → V → Γ → Bool) (γ : Γ) :
    ∀ k v, HasActiveWalk r e γ k v ↔ ∃ w : List V, w.length ≤ k ∧ IsValidWalk r e γ w v := by
  intro k
  induction k with
  | zero =>
    intro v; constructor
    · intro h; exact ⟨[], le_rfl, h⟩
    · rintro ⟨w, hlen, hw⟩
      cases w with
      | nil => exact hw
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro v; constructor
    · rintro (h | ⟨u, hu, huv⟩)
      · obtain ⟨w, hlen, hw⟩ := (ih v).mp h
        exact ⟨w, Nat.le_succ_of_le hlen, hw⟩
      · obtain ⟨w, hlen, hw⟩ := (ih u).mp hu
        exact ⟨u :: w, by simp; omega, huv, hw⟩
    · rintro ⟨w, hlen, hw⟩
      cases w with
      | nil => exact Or.inl ((ih v).mpr ⟨[], Nat.zero_le k, hw⟩)
      | cons u rest =>
        simp only [List.length_cons] at hlen
        exact Or.inr ⟨u, (ih u).mpr ⟨rest, by omega, hw.2⟩, hw.1⟩

omit [Fintype V] in
/-- If `v` is reachable by a valid walk list `w`, then there is a valid walk list `w'` with
`(v :: w').Nodup` (no repeated vertices), hence `w'.length ≤ Fintype.card V - 1`. -/
lemma shortenValidWalk (r : V → Γ → Bool) (e : V → V → Γ → Bool) (γ : Γ) :
    ∀ n (w : List V) (v : V), w.length = n → IsValidWalk r e γ w v →
      ∃ w' : List V, (v :: w').Nodup ∧ IsValidWalk r e γ w' v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w v hlen hw
    cases w with
    | nil => exact ⟨[], by simp, hw⟩
    | cons u rest =>
      have hlen_r : rest.length < n := by simp at hlen; omega
      obtain ⟨w1, hnd1, hw1⟩ := ih rest.length hlen_r rest u rfl hw.2
      by_cases hmem : v ∈ u :: w1
      · -- Excise the cycle back to the suffix starting at `v`
        have hex : ∀ (l : List V) (x : V), (x :: l).Nodup → IsValidWalk r e γ l x →
            v ∈ x :: l → ∃ w' : List V, (v :: w').Nodup ∧ IsValidWalk r e γ w' v := by
          intro l
          induction l with
          | nil =>
            intro x _ hwalk hv
            simp only [List.mem_singleton] at hv
            subst hv; exact ⟨[], by simp, hwalk⟩
          | cons y ys ihl =>
            intro x hnd hwalk hv
            rw [List.mem_cons] at hv
            rcases hv with rfl | hvy
            · exact ⟨y :: ys, hnd, hwalk⟩
            · exact ihl y (List.nodup_cons.mp hnd).2 hwalk.2 hvy
        exact hex w1 u hnd1 hw1 hmem
      · exact ⟨u :: w1, List.nodup_cons.mpr ⟨hmem, hnd1⟩, hw.1, hw1⟩

/-- **Exact `≤ N - 1` Convergence of Boolean Provenance on Shared Completions (Eq. 2):**
For any finite graph on `N = Fintype.card V` vertices, pointwise in every completion `γ : Γ`:
`boolProvIter r e (N - 1) v γ = true ↔ ∃ k, boolProvIter r e k v γ = true`.
Because the fixpoint is computed pointwise in `γ`, arbitrary dependence among edges is
preserved without error. -/
theorem boolProvConvergence (r : V → Γ → Bool) (e : V → V → Γ → Bool) (v : V) (γ : Γ) :
    boolProvIter r e (Fintype.card V - 1) v γ = true ↔
      ∃ k : ℕ, boolProvIter r e k v γ = true := by
  constructor
  · intro h; exact ⟨Fintype.card V - 1, h⟩
  · rintro ⟨k, hk⟩
    rw [boolProvIter_iff_hasActiveWalk, hasActiveWalk_iff_exists_list] at hk ⊢
    obtain ⟨w, _, hw⟩ := hk
    obtain ⟨w', hnd, hw'⟩ := shortenValidWalk r e γ w.length w v rfl hw
    have hcard : (v :: w').length ≤ Fintype.card V := by
      have hsub : (v :: w').toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      rwa [List.toFinset_card_of_nodup hnd] at hsub
    simp only [List.length_cons] at hcard
    exact ⟨w', by omega, hw'⟩

/-- **Exact Separation Between Boolean Provenance Reachability and Viterbi Max-Product:**
1. Two independent alternative paths (`p = 1/2` each): true reachability probability `P(X ∨ Y)`
   is `3/4`, whereas Viterbi max-product `max(1/2, 1/2)` gives `1/2`.
2. Two serial edges governed by one shared event `X` (`P(X) = 1/2`): true reachability
   `P(X ∧ X) = P(X)` is `1/2`, whereas multiplying marginal edge probabilities gives `1/4`. -/
theorem boolProvVsViterbiSeparation :
    let pIndep : Bool × Bool → ℝ := fun _ => 1 / 4
    let pSingle : Bool → ℝ := fun _ => 1 / 2
    -- Parallel independent paths: 3/4 vs 1/2
    (eventProb pIndep (fun xy => xy.1 = true ∨ xy.2 = true) = 3 / 4 ∧
     max (1 / 2 : ℝ) (1 / 2) = 1 / 2) ∧
    -- Shared serial edges: 1/2 vs 1/4
    (eventProb pSingle (fun x => x = true ∧ x = true) = 1 / 2 ∧
     (1 / 2 : ℝ) * (1 / 2) = 1 / 4) := by
  intro pIndep pSingle
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · unfold eventProb; simp [pIndep, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  · unfold eventProb; simp [pSingle, Fintype.sum_bool]

end BooleanProvenance

/-! ## 3. Structural Omitted-Source Certificate `M_S` & Joint Acquisition Bound (Eq. 4) -/

section StructuralAcquisition

variable {Γ O : Type} [Fintype Γ] [Fintype O] [DecidableEq O]

/-- **Semantic Locality TV Bound (Deriving the Acquisition Term Structurally):**
If `M_S γ = false → F γ = F_S γ` (unread provenance absent implies full and admitted-source
evaluation agree identically on completion `γ`), then under ANY joint law `Q`:
`TV(F_# Q, (F_S)_# Q) ≤ Q(M_S = true)`. -/
theorem semanticLocalityTVBound (Q : Γ → ℝ) (hQ_nn : ∀ γ, 0 ≤ Q γ)
    (F F_S : Γ → O) (M_S : Γ → Bool)
    (hloc : ∀ γ, M_S γ = false → F γ = F_S γ) :
    tvDist (push F Q) (push F_S Q) ≤ eventProb Q (fun γ => M_S γ = true) := by
  classical
  unfold tvDist push eventProb
  have hdiff : ∀ o : O,
      |(∑ γ : Γ, if F γ = o then Q γ else 0) - (∑ γ : Γ, if F_S γ = o then Q γ else 0)| ≤
      ∑ γ : Γ, |(if F γ = o then Q γ else 0) - (if F_S γ = o then Q γ else 0)| := by
    intro o; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun o _ => hdiff o)
  rw [Finset.sum_comm] at hsum
  have hinner : ∀ γ : Γ,
      (∑ o : O, |(if F γ = o then Q γ else 0) - (if F_S γ = o then Q γ else 0)|) ≤
      if M_S γ = true then 2 * Q γ else 0 := by
    intro γ
    by_cases hM : M_S γ = true
    · simp only [hM, ↓reduceIte]
      by_cases hEq : F γ = F_S γ
      · simp [hEq]; linarith [hQ_nn γ]
      · have hterm : ∀ o : O,
            |(if F γ = o then Q γ else 0) - (if F_S γ = o then Q γ else 0)| =
            (if o = F γ then Q γ else 0) + (if o = F_S γ then Q γ else 0) := by
          intro o
          by_cases h1 : F γ = o <;> by_cases h2 : F_S γ = o
          · exact absurd (h1.trans h2.symm) hEq
          · rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2)]
            simp [abs_of_nonneg (hQ_nn γ)]
          · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2.symm]
            simp [abs_of_nonneg (hQ_nn γ)]
          · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
            simp
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte]; linarith
    · have hMf : M_S γ = false := Bool.eq_false_iff.mpr hM
      simp [hM, hloc γ hMf]
  have htot :
      (∑ γ : Γ, ∑ o : O, |(if F γ = o then Q γ else 0) - (if F_S γ = o then Q γ else 0)|) ≤
      2 * ∑ γ : Γ, if M_S γ = true then Q γ else 0 := by
    calc (∑ γ : Γ, ∑ o : O, |(if F γ = o then Q γ else 0) - (if F_S γ = o then Q γ else 0)|)
        ≤ ∑ γ : Γ, if M_S γ = true then 2 * Q γ else 0 :=
          Finset.sum_le_sum fun γ _ => hinner γ
      _ = 2 * ∑ γ : Γ, if M_S γ = true then Q γ else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _; split_ifs <;> ring
  have hfinal :
      (∑ o : O, |(∑ γ : Γ, if F γ = o then Q γ else 0) - (∑ γ : Γ, if F_S γ = o then Q γ else 0)|) ≤
      2 * ∑ γ : Γ, if M_S γ = true then Q γ else 0 := hsum.trans htot
  have hdec : (∑ γ : Γ, if M_S γ = true then Q γ else 0) =
      ∑ x : Γ, @ite ℝ ((fun γ => M_S γ = true) x) (Classical.propDecidable _) (Q x) 0 := by
    apply Finset.sum_congr rfl; intro γ _
    by_cases h : M_S γ = true <;> simp [h]
  rw [hdec] at hfinal
  linarith

/-- **Joint Acquisition Bound (Eq. 4):**
For any true joint law `P` and model joint law `Q` on shared completions `Γ`, with semantic
locality `M_S γ = false → F γ = F_S γ`:
`TV(F_# P, (F_S)_# Q) ≤ min 1 (TV(P, Q) + Q(M_S = true))`. -/
theorem jointAcquisitionBoundEq4 (P Q : Γ → ℝ)
    (hP_nn : ∀ γ, 0 ≤ P γ) (hP_sum : ∑ γ, P γ = 1)
    (hQ_nn : ∀ γ, 0 ≤ Q γ) (hQ_sum : ∑ γ, Q γ = 1)
    (F F_S : Γ → O) (M_S : Γ → Bool)
    (hloc : ∀ γ, M_S γ = false → F γ = F_S γ) :
    tvDist (push F P) (push F_S Q) ≤
      min 1 (tvDist P Q + eventProb Q (fun γ => M_S γ = true)) := by
  have hpush_nn : ∀ (g : Γ → O) (R : Γ → ℝ), (∀ γ, 0 ≤ R γ) → ∀ o, 0 ≤ push g R o := by
    intro g R hR o; unfold push
    exact Finset.sum_nonneg fun γ _ => by split_ifs <;> [exact hR γ; exact le_rfl]
  have hpush_sum : ∀ (g : Γ → O) (R : Γ → ℝ), (∑ γ, R γ = 1) → ∑ o, push g R o = 1 := by
    intro g R hR; unfold push; rw [Finset.sum_comm]
    have hpt : ∀ γ, (∑ o : O, if g γ = o then R γ else 0) = R γ := fun γ => by
      have hswap : ∀ o : O, (if g γ = o then R γ else 0) = if o = g γ then R γ else 0 :=
        fun o => by simp [eq_comm]
      simp_rw [hswap, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]
    simp_rw [hpt]; exact hR
  have hle1 : tvDist (push F P) (push F_S Q) ≤ 1 := by
    unfold tvDist
    have hpt : ∀ o, |push F P o - push F_S Q o| ≤ push F P o + push F_S Q o := fun o => by
      have ha := hpush_nn F P hP_nn o
      have hb := hpush_nn F_S Q hQ_nn o
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun o _ => hpt o)
    rw [Finset.sum_add_distrib, hpush_sum F P hP_sum, hpush_sum F_S Q hQ_sum] at hsum
    linarith
  have htri := tvDist_triangle (push F P) (push F Q) (push F_S Q)
  have h1 := pushforwardTVContraction F P Q
  have h2 := semanticLocalityTVBound Q hQ_nn F F_S M_S hloc
  exact le_min hle1 (by linarith)

/-- **Joint Provenance Event Strictly Tighter Than Marginal Union Bound:**
1. Always `Q(⋁_{v ∉ S} ρ_v) ≤ min 1 (∑_{v ∉ S} Q(ρ_v))`.
2. When `n ≥ 2` omitted passages are all governed by one shared uncertain event of probability `1/n`,
   the joint provenance event has exact probability `1/n`, whereas summing marginal probabilities
   explodes to `n · (1/n) = 1`. -/
theorem provenanceEventStrictlyTighterThanUnionBound {V : Type} [Fintype V]
    (Q : Γ → ℝ) (hQ_nn : ∀ γ, 0 ≤ Q γ) (hQ_sum : ∑ γ, Q γ = 1)
    (ρ : V → Γ → Bool) (S : V → Prop) [DecidablePred S] :
    eventProb Q (fun γ => ∃ v, ¬ S v ∧ ρ v γ = true) ≤
      min 1 (∑ v : V, if ¬ S v then eventProb Q (fun γ => ρ v γ = true) else 0) := by
  classical
  apply le_min
  · rw [← hQ_sum]; unfold eventProb
    apply Finset.sum_le_sum; intro γ _
    split_ifs <;> [exact le_rfl; exact hQ_nn γ]
  · have hswap :
        (∑ v : V, if ¬ S v then eventProb Q (fun γ => ρ v γ = true) else 0) =
        ∑ γ : Γ, ∑ v : V, if ¬ S v ∧ ρ v γ = true then Q γ else 0 := by
      unfold eventProb
      trans (∑ v : V, ∑ γ : Γ, if ¬ S v ∧ ρ v γ = true then Q γ else 0)
      · apply Finset.sum_congr rfl; intro v _
        by_cases hv : ¬ S v
        · rw [if_pos hv]; apply Finset.sum_congr rfl; intro γ _
          by_cases hρ : ρ v γ = true <;> simp [hv, hρ]
        · rw [if_neg hv]; symm; apply Finset.sum_eq_zero; intro γ _
          rw [if_neg (fun h => hv h.1)]
      · exact Finset.sum_comm
    rw [hswap]; unfold eventProb
    apply Finset.sum_le_sum; intro γ _
    by_cases hex : ∃ v, ¬ S v ∧ ρ v γ = true
    · obtain ⟨v₀, hv₀⟩ := hex
      rw [if_pos ⟨v₀, hv₀⟩]
      calc Q γ = (if ¬ S v₀ ∧ ρ v₀ γ = true then Q γ else 0) := by simp [hv₀]
        _ ≤ ∑ v : V, if ¬ S v ∧ ρ v γ = true then Q γ else 0 :=
            Finset.single_le_sum
              (f := fun v => if ¬ S v ∧ ρ v γ = true then Q γ else 0)
              (fun v _ => by by_cases h : ¬ S v ∧ ρ v γ = true <;> simp [h, hQ_nn γ])
              (Finset.mem_univ v₀)
    · rw [if_neg hex]
      exact Finset.sum_nonneg fun v _ => by by_cases h : ¬ S v ∧ ρ v γ = true <;> simp [h, hQ_nn γ]

/-- Explicit `n`-passage shared-event witness (`n ≥ 2`): `Q(⋁ ρ_v) = 1/n` vs union bound `1`. -/
theorem sharedEventUnionBoundInflation (n : ℕ) (hn : 2 ≤ n) :
    let Q : Bool → ℝ := fun b => if b then (1 : ℝ) / n else 1 - (1 : ℝ) / n
    let ρ : Fin n → Bool → Bool := fun _ b => b
    eventProb Q (fun b => ∃ v : Fin n, ρ v b = true) = (1 : ℝ) / n ∧
    (∑ v : Fin n, eventProb Q (fun b => ρ v b = true)) = 1 ∧
    (1 : ℝ) / n < 1 := by
  intro Q ρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold eventProb
    simp [ρ, Q, Fintype.sum_bool]
  · have hterm : ∀ v : Fin n, eventProb Q (fun b => ρ v b = true) = (1 : ℝ) / n := fun v => by
      unfold eventProb; simp [ρ, Q, Fintype.sum_bool]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  · rw [div_lt_one hn_pos]; exact hn_gt1

end StructuralAcquisition

/-! ## 4. Dobrushin Contraction & Sensitivity-Weighted Hybrid Chain Bounds (Eqs. 5 & 6) -/

section DobrushinSensitivity

/-- Pushforward of a distribution `p : X → ℝ` through a finite Markov kernel `K : X → O → ℝ`. -/
def kernelPush {X O : Type} [Fintype X] (K : X → O → ℝ) (p : X → ℝ) (o : O) : ℝ :=
  ∑ x : X, p x * K x o

/-- **Exact Finite Dobrushin Contraction Theorem:**
For any Markov kernel `K : X → O → ℝ` whose pairwise row distances satisfy
`∀ x x', TV(K x, K x') ≤ η`, and any two distributions `p, q` on `X` (`∑ p = ∑ q = 1`):
`TV(K_# p, K_# q) ≤ η · TV(p, q)`. -/
theorem dobrushinContraction {X O : Type} [Fintype X] [Fintype O]
    (K : X → O → ℝ) (p q : X → ℝ) (η : ℝ)
    (hp_sum : ∑ x, p x = 1) (hq_sum : ∑ x, q x = 1)
    (hη : ∀ x x', tvDist (K x) (K x') ≤ η) :
    tvDist (kernelPush K p) (kernelPush K q) ≤ η * tvDist p q := by
  let pos : X → ℝ := fun x => max (p x - q x) 0
  let neg : X → ℝ := fun x => max (q x - p x) 0
  have hpos_nn : ∀ x, 0 ≤ pos x := fun x => le_max_right _ _
  have hneg_nn : ∀ x, 0 ≤ neg x := fun x => le_max_right _ _
  have hsub : ∀ x, p x - q x = pos x - neg x := fun x => by
    dsimp only [pos, neg]
    by_cases h : p x ≤ q x
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have habs : ∀ x, |p x - q x| = pos x + neg x := fun x => by
    dsimp only [pos, neg]
    by_cases h : p x ≤ q x
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hdiff0 : ∑ x, (pos x - neg x) = 0 := by
    have h1 : ∑ x, (pos x - neg x) = ∑ x, (p x - q x) :=
      Finset.sum_congr rfl fun x _ => (hsub x).symm
    rw [h1, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  have hsum_eq : ∑ x, pos x = ∑ x, neg x := by
    rw [Finset.sum_sub_distrib] at hdiff0; linarith
  have hT_eq : ∑ x, pos x = tvDist p q := by
    unfold tvDist
    have h1 : (∑ x, |p x - q x|) = ∑ x, (pos x + neg x) :=
      Finset.sum_congr rfl fun x _ => habs x
    rw [h1, Finset.sum_add_distrib, ← hsum_eq]; ring
  have hT_neg : ∑ x, neg x = tvDist p q := by linarith
  set T := tvDist p q
  have hT_nn : 0 ≤ T := by
    rw [← hT_eq]; exact Finset.sum_nonneg fun x _ => hpos_nn x
  by_cases hT0 : T = 0
  · have hpos0 : ∀ x, pos x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hpos_nn y)).mp (by linarith) x (Finset.mem_univ x)
    have hneg0 : ∀ x, neg x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hneg_nn y)).mp (by linarith) x (Finset.mem_univ x)
    have hpq : p = q := funext fun x => by
      have := hsub x; rw [hpos0 x, hneg0 x] at this; linarith
    rw [hpq, hT0, mul_zero]
    unfold tvDist; simp
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
    have hker_diff : ∀ o : O,
        kernelPush K p o - kernelPush K q o =
        (1 / T) * ∑ x, ∑ x', pos x * neg x' * (K x o - K x' o) := by
      intro o
      unfold kernelPush
      rw [← Finset.sum_sub_distrib]
      have h1 : (∑ x, (p x * K x o - q x * K x o)) =
          (∑ x, pos x * K x o) - (∑ x', neg x' * K x' o) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _
        have := hsub x
        calc p x * K x o - q x * K x o = (p x - q x) * K x o := by ring
          _ = (pos x - neg x) * K x o := by rw [this]
          _ = pos x * K x o - neg x * K x o := by ring
      have h2 : (∑ x, ∑ x', pos x * neg x' * (K x o - K x' o)) =
          T * ((∑ x, pos x * K x o) - (∑ x', neg x' * K x' o)) := by
        have hsplit : ∀ x x', pos x * neg x' * (K x o - K x' o) =
            (pos x * K x o) * neg x' - pos x * (neg x' * K x' o) := fun x x' => by ring
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hT_neg, hT_eq]
        ring
      rw [h1, h2]
      field_simp [hT0]
    have habs_o : ∀ o : O,
        |kernelPush K p o - kernelPush K q o| ≤
        (1 / T) * ∑ x, ∑ x', pos x * neg x' * |K x o - K x' o| := by
      intro o
      rw [hker_diff o, abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc |∑ x, ∑ x', pos x * neg x' * (K x o - K x' o)|
          ≤ ∑ x, |∑ x', pos x * neg x' * (K x o - K x' o)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, ∑ x', |pos x * neg x' * (K x o - K x' o)| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x, ∑ x', pos x * neg x' * |K x o - K x' o| := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro x' _
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hpos_nn x) (hneg_nn x'))]
    unfold tvDist
    calc (1 / 2 : ℝ) * ∑ o, |kernelPush K p o - kernelPush K q o|
        ≤ (1 / 2 : ℝ) * ∑ o, ((1 / T) * ∑ x, ∑ x', pos x * neg x' * |K x o - K x' o|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => habs_o o) (by norm_num)
      _ = (1 / T) * ∑ x, ∑ x', pos x * neg x' * tvDist (K x) (K x') := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hswap2 : (∑ x, ∑ o, ∑ x', pos x * neg x' * |K x o - K x' o|) =
              ∑ x, ∑ x', pos x * neg x' * ∑ o, |K x o - K x' o| := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x' _
            rw [Finset.mul_sum]
          rw [hswap2]
          unfold tvDist
          rw [← mul_assoc, mul_comm (1 / 2 : ℝ) (1 / T), mul_assoc, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x' _; ring
      _ ≤ (1 / T) * ∑ x, ∑ x', pos x * neg x' * η := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro x _
          apply Finset.sum_le_sum; intro x' _
          exact mul_le_mul_of_nonneg_left (hη x x') (mul_nonneg (hpos_nn x) (hneg_nn x'))
      _ = η * T := by
          have hsum_prod : (∑ x, ∑ x', pos x * neg x' * η) = T * T * η := by
            have hinner : ∀ x, (∑ x', pos x * neg x' * η) = pos x * T * η := fun x => by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hT_neg]
            simp_rw [hinner, ← Finset.sum_mul, hT_eq]
          rw [hsum_prod]
          field_simp [hT0]

/-- Projection from `ChainPrefix M (k + r)` down to `ChainPrefix M k` (zero casts). -/
def prefixProj {M : ℕ → Type} (k : ℕ) : ∀ r, ChainPrefix M (k + r) → ChainPrefix M k
  | 0, h => h
  | r + 1, (h, _) => prefixProj k r h

/-- Conditional suffix weight `∏_{j=0}^{r-1} q(k + j)` on `ChainPrefix M (k + r)` (zero casts). -/
def tailWeight {M : ℕ → Type} (q : ∀ i, ChainPrefix M i → M i → ℝ) (k : ℕ) :
    ∀ r, ChainPrefix M (k + r) → ℝ
  | 0, _ => 1
  | r + 1, (h, x) => tailWeight q k r h * q (k + r) h x

/-- Hybrid conditional kernel: uses `p` on steps `< k` and `q` on steps `≥ k`. -/
def hybridKernel (M : ℕ → Type) (p q : ∀ i, ChainPrefix M i → M i → ℝ) (k : ℕ) :
    ∀ i, ChainPrefix M i → M i → ℝ :=
  fun i => if i < k then p i else q i

/-- Downstream answer kernel at step `k` with `r` remaining steps (`n = k + 1 + r`):
`K_k^hist(x, o) = Law_{q_{>k}}(F(hist, x, X_{>k}) = o)`. -/
noncomputable def downstreamKernel (M : ℕ → Type) [∀ i, Fintype (M i)]
    (q : ∀ i, ChainPrefix M i → M i → ℝ)
    {O : Type} [DecidableEq O]
    (k r : ℕ) (F : ChainPrefix M (k + 1 + r) → O)
    [∀ j, DecidableEq (M j)] :
    ChainPrefix M k → M k → O → ℝ := by
  classical
  exact fun hist x o =>
    ∑ full : ChainPrefix M (k + 1 + r),
      if prefixProj (k + 1) r full = (hist, x) ∧ F full = o then
        tailWeight q (k + 1) r full
      else 0

/-- Exact factorization of `chainLaw M (hybridKernel M p q k) (k + r)`. -/
lemma chainLaw_hybrid_factor (M : ℕ → Type) (p q : ∀ i, ChainPrefix M i → M i → ℝ) (k : ℕ) :
    ∀ r (full : ChainPrefix M (k + r)),
      chainLaw M (hybridKernel M p q k) (k + r) full =
      chainLaw M p k (prefixProj k r full) * tailWeight q k r full := by
  intro r
  induction r with
  | zero =>
    intro full
    change chainLaw M (hybridKernel M p q k) k full = chainLaw M p k full * 1
    rw [mul_one]
    have hpref : ∀ m (hm : m ≤ k) (h : ChainPrefix M m),
        chainLaw M (hybridKernel M p q k) m h = chainLaw M p m h := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro hm ⟨hist, x⟩
        simp only [chainLaw]
        rw [ihm (by omega) hist]
        have hlt : m < k := by omega
        simp [hybridKernel, hlt]
    exact hpref k le_rfl full
  | succ r ih =>
    intro ⟨h, x⟩
    change chainLaw M (hybridKernel M p q k) (k + r) h *
        hybridKernel M p q k (k + r) h x =
      chainLaw M p k (prefixProj k r h) * (tailWeight q k r h * q (k + r) h x)
    rw [ih h]
    have hnot : ¬ k + r < k := by omega
    simp only [hybridKernel, hnot, ↓reduceIte]
    ring

/-- Factorization of `hybridKernel M p q k` at step `k + 1 + r` separating step `k` (`q k`). -/
lemma chainLaw_hybrid_step_factor (M : ℕ → Type) (p q : ∀ i, ChainPrefix M i → M i → ℝ) (k : ℕ) :
    ∀ r (full : ChainPrefix M (k + 1 + r)),
      chainLaw M (hybridKernel M p q k) (k + 1 + r) full =
      chainLaw M p k (prefixProj (k + 1) r full).1 *
      q k (prefixProj (k + 1) r full).1 (prefixProj (k + 1) r full).2 *
      tailWeight q (k + 1) r full := by
  intro r
  induction r with
  | zero =>
    intro ⟨h₀, x₀⟩
    change chainLaw M (hybridKernel M p q k) k h₀ * hybridKernel M p q k k h₀ x₀ =
      chainLaw M p k h₀ * q k h₀ x₀ * 1
    have hbase : chainLaw M (hybridKernel M p q k) k h₀ = chainLaw M p k h₀ := by
      have h := chainLaw_hybrid_factor M p q k 0 h₀
      simpa [prefixProj, tailWeight] using h
    rw [hbase, mul_one]
    simp [hybridKernel]
  | succ r' ihr =>
    intro ⟨h', x'⟩
    change chainLaw M (hybridKernel M p q k) (k + 1 + r') h' *
        hybridKernel M p q k (k + 1 + r') h' x' =
      chainLaw M p k (prefixProj (k + 1) r' h').1 *
      q k (prefixProj (k + 1) r' h').1 (prefixProj (k + 1) r' h').2 *
      (tailWeight q (k + 1) r' h' * q (k + 1 + r') h' x')
    rw [ihr h']
    have hnot : ¬ k + 1 + r' < k := by omega
    simp only [hybridKernel, hnot, ↓reduceIte]; ring

/-- Adjacent-hybrid pushforward identity via `downstreamKernel`. -/
lemma push_hybrid_eq_downstream (M : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (p q : ∀ i, ChainPrefix M i → M i → ℝ)
    {O : Type} [Fintype O] [DecidableEq O]
    (k r : ℕ) (F : ChainPrefix M (k + 1 + r) → O) (o : O) :
    push F (chainLaw M (hybridKernel M p q (k + 1)) (k + 1 + r)) o =
      ∑ hist : ChainPrefix M k, chainLaw M p k hist *
        kernelPush (downstreamKernel M q k r F hist) (p k hist) o ∧
    push F (chainLaw M (hybridKernel M p q k) (k + 1 + r)) o =
      ∑ hist : ChainPrefix M k, chainLaw M p k hist *
        kernelPush (downstreamKernel M q k r F hist) (q k hist) o := by
  classical
  have hgen : ∀ (stepK : ChainPrefix M k → M k → ℝ) (W : ChainPrefix M (k + 1 + r) → ℝ),
      (∀ full, W full =
        chainLaw M p k (prefixProj (k + 1) r full).1 *
        stepK (prefixProj (k + 1) r full).1 (prefixProj (k + 1) r full).2 *
        tailWeight q (k + 1) r full) →
      push F W o =
        ∑ hist : ChainPrefix M k, chainLaw M p k hist *
          kernelPush (downstreamKernel M q k r F hist) (stepK hist) o := by
    intro stepK W hW
    unfold push kernelPush downstreamKernel
    have hRHS :
        (∑ hist : ChainPrefix M k, chainLaw M p k hist *
          ∑ x : M k, stepK hist x * ∑ full : ChainPrefix M (k + 1 + r),
            if prefixProj (k + 1) r full = (hist, x) ∧ F full = o then
              tailWeight q (k + 1) r full else 0) =
        ∑ full : ChainPrefix M (k + 1 + r), ∑ hist : ChainPrefix M k, ∑ x : M k,
          if prefixProj (k + 1) r full = (hist, x) ∧ F full = o then
            chainLaw M p k hist * stepK hist x * tailWeight q (k + 1) r full else 0 := by
      have h1 : ∀ hist : ChainPrefix M k,
          (chainLaw M p k hist * ∑ x : M k, stepK hist x *
            ∑ full : ChainPrefix M (k + 1 + r),
              if prefixProj (k + 1) r full = (hist, x) ∧ F full = o then
                tailWeight q (k + 1) r full else 0) =
          ∑ full : ChainPrefix M (k + 1 + r), ∑ x : M k,
            if prefixProj (k + 1) r full = (hist, x) ∧ F full = o then
              chainLaw M p k hist * stepK hist x * tailWeight q (k + 1) r full else 0 := by
        intro hist
        rw [Finset.mul_sum]
        have h2 : ∀ x : M k,
            chainLaw M p k hist * (stepK hist x *
              ∑ full : ChainPrefix M (k + 1 + r),
                if prefixProj (k + 1) r full = (hist, x) ∧ F full = o then
                  tailWeight q (k + 1) r full else 0) =
            ∑ full : ChainPrefix M (k + 1 + r),
              if prefixProj (k + 1) r full = (hist, x) ∧ F full = o then
                chainLaw M p k hist * stepK hist x * tailWeight q (k + 1) r full else 0 := by
          intro x; rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro full _; split_ifs <;> ring
        simp_rw [h2]; exact Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [hRHS]
    apply Finset.sum_congr rfl; intro full _
    rw [hW full]
    by_cases hFo : F full = o
    · simp only [hFo, and_true, ↓reduceIte]
      have hpair : ∀ hist : ChainPrefix M k, ∀ x : M k,
          (if prefixProj (k + 1) r full = (hist, x) then
            chainLaw M p k hist * stepK hist x * tailWeight q (k + 1) r full else 0) =
          if hist = (prefixProj (k + 1) r full).1 then
            (if x = (prefixProj (k + 1) r full).2 then
              chainLaw M p k (prefixProj (k + 1) r full).1 *
              stepK (prefixProj (k + 1) r full).1 (prefixProj (k + 1) r full).2 *
              tailWeight q (k + 1) r full else 0)
          else 0 := by
        intro hist x
        rcases hpr : prefixProj (k + 1) r full with ⟨h₀, x₀⟩
        by_cases hh : hist = h₀ <;> by_cases hx : x = x₀
        · subst hh; subst hx; simp
          exact fun h => absurd rfl h
        · subst hh
          have hne : (hist, x₀) ≠ (hist, x) := fun h => hx (Prod.mk.inj h).2.symm
          simp [hx, hne]
          exact fun h => absurd h hne
        · subst hx
          have hne : (h₀, x) ≠ (hist, x) := fun h => hh (Prod.mk.inj h).1.symm
          simp [hh, hne]
          exact fun h => absurd h hne
        · have hne : (h₀, x₀) ≠ (hist, x) := fun h => hh (Prod.mk.inj h).1.symm
          simp [hh, hne]
          exact fun h => absurd h hne
      simp_rw [hpair]
      symm
      calc (∑ hist : ChainPrefix M k,
              ∑ x : M k,
                if hist = (prefixProj (k + 1) r full).1 then
                  if x = (prefixProj (k + 1) r full).2 then
                    chainLaw M p k (prefixProj (k + 1) r full).1 *
                      stepK (prefixProj (k + 1) r full).1 (prefixProj (k + 1) r full).2 *
                      tailWeight q (k + 1) r full
                  else 0
                else 0)
          = ∑ hist : ChainPrefix M k,
              if hist = (prefixProj (k + 1) r full).1 then
                chainLaw M p k (prefixProj (k + 1) r full).1 *
                  stepK (prefixProj (k + 1) r full).1 (prefixProj (k + 1) r full).2 *
                  tailWeight q (k + 1) r full
              else 0 := by
            apply Finset.sum_congr rfl; intro hist _
            by_cases hh : hist = (prefixProj (k + 1) r full).1
            · simp [hh]
            · simp [hh]
        _ = chainLaw M p k (prefixProj (k + 1) r full).1 *
              stepK (prefixProj (k + 1) r full).1 (prefixProj (k + 1) r full).2 *
              tailWeight q (k + 1) r full := by simp
    · simp [hFo]
  constructor
  · apply hgen (p k)
    intro full
    rw [chainLaw_hybrid_factor M p q (k + 1) r full]
    rcases hpr : prefixProj (k + 1) r full with ⟨h₀, x₀⟩
    simp [chainLaw]
  · apply hgen (q k) (chainLaw M (hybridKernel M p q k) (k + 1 + r))
    exact chainLaw_hybrid_step_factor M p q k r

/-- Helper casting `ChainPrefix M (k + 1 + r)` to `ChainPrefix M n` when `k + 1 + r = n`. -/
def castChainPrefix {M : ℕ → Type} {a b : ℕ} (h : a = b) : ChainPrefix M a → ChainPrefix M b :=
  h ▸ id

/-- **Dobrushin Sensitivity-Weighted Hybrid Chain Bound (Eq. 5):**
For any dependent chain of length `n` with true kernels `p`, model kernels `q`, evaluator `F`,
and any per-step history-dependent Dobrushin sensitivity bounds `η i hist` bounding
`TV(K_i^hist(x), K_i^hist(x'))` across all `x, x' : M i`:
`TV(F_# P, F_# Q) ≤ ∑_{i < n} E_{P_{<i}}[η_i(H_i) · TV(p_i(·|H_i), q_i(·|H_i))]`. -/
theorem dobrushinHybridChainTVBound
    (M : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (p q : ∀ i, ChainPrefix M i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hq_sum : ∀ i hist, ∑ x, q i hist x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O] (F : ChainPrefix M n → O)
    (η : ∀ i, ChainPrefix M i → ℝ)
    (hη : ∀ (k r : ℕ) (hkr : k + 1 + r = n) (hist : ChainPrefix M k) (x x' : M k),
      tvDist (downstreamKernel M q k r (fun full => F (castChainPrefix hkr full)) hist x)
             (downstreamKernel M q k r (fun full => F (castChainPrefix hkr full)) hist x') ≤
        η k hist) :
    tvDist (push F (chainLaw M p n)) (push F (chainLaw M q n)) ≤
      ∑ i ∈ Finset.range n, ∑ hist : ChainPrefix M i,
        chainLaw M p i hist * η i hist * tvDist (p i hist) (q i hist) := by
  have hstep_gen : ∀ (k r : ℕ) (hkr : k + 1 + r = n),
      tvDist (push F (chainLaw M (hybridKernel M p q (k + 1)) n))
             (push F (chainLaw M (hybridKernel M p q k) n)) ≤
      ∑ hist : ChainPrefix M k,
        chainLaw M p k hist * η k hist * tvDist (p k hist) (q k hist) := by
    intro k r hkr
    subst hkr
    have hid := push_hybrid_eq_downstream M p q k r F
    have htv_eq :
        tvDist (push F (chainLaw M (hybridKernel M p q (k + 1)) (k + 1 + r)))
               (push F (chainLaw M (hybridKernel M p q k) (k + 1 + r))) ≤
        ∑ hist : ChainPrefix M k, chainLaw M p k hist *
          tvDist (kernelPush (downstreamKernel M q k r F hist) (p k hist))
                 (kernelPush (downstreamKernel M q k r F hist) (q k hist)) := by
      unfold tvDist
      have hdiff : ∀ o : O,
          |push F (chainLaw M (hybridKernel M p q (k + 1)) (k + 1 + r)) o -
           push F (chainLaw M (hybridKernel M p q k) (k + 1 + r)) o| ≤
          ∑ hist : ChainPrefix M k, chainLaw M p k hist *
            |kernelPush (downstreamKernel M q k r F hist) (p k hist) o -
             kernelPush (downstreamKernel M q k r F hist) (q k hist) o| := by
        intro o
        rw [(hid o).1, (hid o).2, ← Finset.sum_sub_distrib]
        calc |∑ hist : ChainPrefix M k,
                (chainLaw M p k hist * kernelPush (downstreamKernel M q k r F hist) (p k hist) o -
                 chainLaw M p k hist * kernelPush (downstreamKernel M q k r F hist) (q k hist) o)|
            ≤ ∑ hist : ChainPrefix M k,
                |chainLaw M p k hist * kernelPush (downstreamKernel M q k r F hist) (p k hist) o -
                 chainLaw M p k hist * kernelPush (downstreamKernel M q k r F hist) (q k hist) o| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ hist : ChainPrefix M k, chainLaw M p k hist *
                |kernelPush (downstreamKernel M q k r F hist) (p k hist) o -
                 kernelPush (downstreamKernel M q k r F hist) (q k hist) o| := by
              apply Finset.sum_congr rfl; intro hist _
              rw [← mul_sub, abs_mul, abs_of_nonneg (chainLaw_nonneg M p hp_nn k hist)]
      calc (1 / 2 : ℝ) * ∑ o : O,
              |push F (chainLaw M (hybridKernel M p q (k + 1)) (k + 1 + r)) o -
               push F (chainLaw M (hybridKernel M p q k) (k + 1 + r)) o|
          ≤ (1 / 2 : ℝ) * ∑ o : O, ∑ hist : ChainPrefix M k, chainLaw M p k hist *
              |kernelPush (downstreamKernel M q k r F hist) (p k hist) o -
               kernelPush (downstreamKernel M q k r F hist) (q k hist) o| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => hdiff o) (by norm_num)
        _ = ∑ hist : ChainPrefix M k, chainLaw M p k hist *
              ((1 / 2 : ℝ) * ∑ o : O,
                |kernelPush (downstreamKernel M q k r F hist) (p k hist) o -
                 kernelPush (downstreamKernel M q k r F hist) (q k hist) o|) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro hist _
            rw [← Finset.mul_sum]; ring
    calc tvDist (push F (chainLaw M (hybridKernel M p q (k + 1)) (k + 1 + r)))
                (push F (chainLaw M (hybridKernel M p q k) (k + 1 + r)))
        ≤ ∑ hist : ChainPrefix M k, chainLaw M p k hist *
            tvDist (kernelPush (downstreamKernel M q k r F hist) (p k hist))
                   (kernelPush (downstreamKernel M q k r F hist) (q k hist)) := htv_eq
      _ ≤ ∑ hist : ChainPrefix M k, chainLaw M p k hist *
            (η k hist * tvDist (p k hist) (q k hist)) := by
          apply Finset.sum_le_sum; intro hist _
          apply mul_le_mul_of_nonneg_left _ (chainLaw_nonneg M p hp_nn k hist)
          exact dobrushinContraction (downstreamKernel M q k r F hist) (p k hist) (q k hist)
            (η k hist) (hp_sum k hist) (hq_sum k hist) (hη k r rfl hist)
      _ = ∑ hist : ChainPrefix M k, chainLaw M p k hist * η k hist * tvDist (p k hist) (q k hist) := by
          apply Finset.sum_congr rfl; intro hist _; ring
  -- Telescope from `0` to `n`
  have htelesc : ∀ m, m ≤ n →
      tvDist (push F (chainLaw M (hybridKernel M p q m) n))
             (push F (chainLaw M (hybridKernel M p q 0) n)) ≤
      ∑ i ∈ Finset.range m, ∑ hist : ChainPrefix M i,
        chainLaw M p i hist * η i hist * tvDist (p i hist) (q i hist) := by
    intro m
    induction m with
    | zero => intro _; simp [tvDist]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have htri := tvDist_triangle
        (push F (chainLaw M (hybridKernel M p q (m + 1)) n))
        (push F (chainLaw M (hybridKernel M p q m) n))
        (push F (chainLaw M (hybridKernel M p q 0) n))
      have h1 := hstep_gen m (n - (m + 1)) (by omega)
      have h2 := ih (by omega)
      linarith
  have h0 : chainLaw M (hybridKernel M p q 0) n = chainLaw M q n := by
    funext h
    have hgen0 : ∀ m (h' : ChainPrefix M m),
        chainLaw M (hybridKernel M p q 0) m h' = chainLaw M q m h' := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm => intro ⟨hist, x⟩; simp [chainLaw, ihm hist, hybridKernel]
    exact hgen0 n h
  have hn_eq : chainLaw M (hybridKernel M p q n) n = chainLaw M p n := by
    funext h
    have hfac := chainLaw_hybrid_factor M p q n 0 h
    simpa [prefixProj, tailWeight] using hfac
  have hres := htelesc n le_rfl
  rwa [hn_eq, h0] at hres

/-- **Dobrushin Sensitivity-Weighted Brier Proportionality Bound (Eq. 6):**
Strict sharpening of `endToEndBrierProportionalityBound` weighting every step `i` by its
mean-squared Dobrushin sensitivity `E_{P_{<i}}[η_i²]`:
`TV(F_# P, F_# P̂) ≤ min 1 ((1/2) ∑ √(k_i · E_{P_{<i}}[η_i²] · (E_{env,i} + E_{model,i})))`. -/
theorem dobrushinSensitivityBrierBound
    (M Z : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (p : ∀ i, ChainPrefix M i → M i → ℝ)
    (α : ∀ i, ChainPrefix M i → Z i)
    (h : ∀ i, Z i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hh_nn : ∀ i z x, 0 ≤ h i z x) (hh_sum : ∀ i z, ∑ x, h i z x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O] (F : ChainPrefix M n → O)
    (η : ∀ i, ChainPrefix M i → ℝ) (hη_nn : ∀ i hist, 0 ≤ η i hist)
    (hη : ∀ (k r : ℕ) (hkr : k + 1 + r = n) (hist : ChainPrefix M k) (x x' : M k),
      tvDist (downstreamKernel M (fun i hist => h i (α i hist)) k r
                (fun full => F (castChainPrefix hkr full)) hist x)
             (downstreamKernel M (fun i hist => h i (α i hist)) k r
                (fun full => F (castChainPrefix hkr full)) hist x') ≤
        η k hist) :
    let phat : ∀ i, ChainPrefix M i → M i → ℝ := fun i hist => h i (α i hist)
    tvDist (push F (chainLaw M p n)) (push F (chainLaw M phat n)) ≤
      min 1 ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        Real.sqrt ((Fintype.card (M i) : ℝ) *
          (∑ hist : ChainPrefix M i, chainLaw M p i hist * (η i hist) ^ 2) *
          (envFloor (chainLaw M p i) (α i) (p i) +
           modelError (chainLaw M p i) (α i) (p i) (h i)))) := by
  intro phat
  have hle1 : tvDist (push F (chainLaw M p n)) (push F (chainLaw M phat n)) ≤ 1 := by
    have hP_nn : ∀ x, 0 ≤ chainLaw M p n x := chainLaw_nonneg M p hp_nn n
    have hQ_nn : ∀ x, 0 ≤ chainLaw M phat n x := chainLaw_nonneg M phat (fun i hist => hh_nn i (α i hist)) n
    have hP_sum := chainLaw_sum M p hp_sum n
    have hQ_sum := chainLaw_sum M phat (fun i hist => hh_sum i (α i hist)) n
    have htr := pushforwardTVContraction F (chainLaw M p n) (chainLaw M phat n)
    have h1 : tvDist (chainLaw M p n) (chainLaw M phat n) ≤ 1 := by
      unfold tvDist
      have hpt : ∀ x, |chainLaw M p n x - chainLaw M phat n x| ≤
          chainLaw M p n x + chainLaw M phat n x := fun x =>
        abs_le.mpr ⟨by linarith [hP_nn x, hQ_nn x], by linarith [hP_nn x, hQ_nn x]⟩
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
      rw [Finset.sum_add_distrib, hP_sum, hQ_sum] at hs; linarith
    exact htr.trans h1
  apply le_min hle1
  have hbase := dobrushinHybridChainTVBound M p phat hp_nn hp_sum
    (fun i hist => hh_sum i (α i hist)) n F η hη
  refine hbase.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  -- Weighted Cauchy–Schwarz: ∑ P_i * η_i * TV_i ≤ (1/2) √(k_i * E[η_i²] * E[brierDiv])
  set PA := chainLaw M p i
  have hPA_nn : ∀ hist, 0 ≤ PA hist := chainLaw_nonneg M p hp_nn i
  let l1 : ChainPrefix M i → ℝ := fun hist => ∑ x : M i, |p i hist x - phat i hist x|
  have hl1_sq : ∀ hist, (l1 hist) ^ 2 ≤ (Fintype.card (M i) : ℝ) * brierDiv (p i hist) (phat i hist) := by
    intro hist
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (M i))
      (fun x => |p i hist x - phat i hist x|) (fun _ => (1 : ℝ))
    have h1 : (∑ x : M i, |p i hist x - phat i hist x| * (1 : ℝ)) = l1 hist := by simp [l1]
    have h2 : (∑ x : M i, |p i hist x - phat i hist x| ^ 2) = brierDiv (p i hist) (phat i hist) := by
      unfold brierDiv; apply Finset.sum_congr rfl; intro x _; exact sq_abs _
    have h3 : (∑ _ : M i, (1 : ℝ) ^ 2) = (Fintype.card (M i) : ℝ) := by simp
    rw [h1, h2, h3] at hcs; linarith
  have hcs_outer := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ChainPrefix M i))
    (fun hist => Real.sqrt (PA hist) * η i hist)
    (fun hist => Real.sqrt (PA hist) * l1 hist)
  have hL : (∑ hist, (Real.sqrt (PA hist) * η i hist) * (Real.sqrt (PA hist) * l1 hist)) =
      ∑ hist, PA hist * η i hist * l1 hist := by
    apply Finset.sum_congr rfl; intro hist _
    have hsq : Real.sqrt (PA hist) * Real.sqrt (PA hist) = PA hist := Real.mul_self_sqrt (hPA_nn hist)
    calc (Real.sqrt (PA hist) * η i hist) * (Real.sqrt (PA hist) * l1 hist)
        = (Real.sqrt (PA hist) * Real.sqrt (PA hist)) * η i hist * l1 hist := by ring
      _ = PA hist * η i hist * l1 hist := by rw [hsq]
  have hR1 : (∑ hist, (Real.sqrt (PA hist) * η i hist) ^ 2) =
      ∑ hist, PA hist * (η i hist) ^ 2 := by
    apply Finset.sum_congr rfl; intro hist _
    rw [mul_pow, Real.sq_sqrt (hPA_nn hist)]
  have hR2 : (∑ hist, (Real.sqrt (PA hist) * l1 hist) ^ 2) ≤
      (Fintype.card (M i) : ℝ) * ∑ hist, PA hist * brierDiv (p i hist) (phat i hist) := by
    calc (∑ hist, (Real.sqrt (PA hist) * l1 hist) ^ 2)
        = ∑ hist, PA hist * (l1 hist) ^ 2 := by
            apply Finset.sum_congr rfl; intro hist _
            rw [mul_pow, Real.sq_sqrt (hPA_nn hist)]
      _ ≤ ∑ hist, PA hist * ((Fintype.card (M i) : ℝ) * brierDiv (p i hist) (phat i hist)) :=
          Finset.sum_le_sum fun hist _ => mul_le_mul_of_nonneg_left (hl1_sq hist) (hPA_nn hist)
      _ = (Fintype.card (M i) : ℝ) * ∑ hist, PA hist * brierDiv (p i hist) (phat i hist) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro hist _; ring
  have hpyth := (environmentFloorTheorem PA hPA_nn (α i) (p i)).1 (h i)
  have hR1_nn : 0 ≤ ∑ hist, PA hist * (η i hist) ^ 2 :=
    Finset.sum_nonneg fun hist _ => mul_nonneg (hPA_nn hist) (sq_nonneg _)
  have hsq_bound :
      (∑ hist, PA hist * η i hist * l1 hist) ^ 2 ≤
      (Fintype.card (M i) : ℝ) * (∑ hist, PA hist * (η i hist) ^ 2) *
        (envFloor PA (α i) (p i) + modelError PA (α i) (p i) (h i)) := by
    rw [hL, hR1] at hcs_outer
    calc (∑ hist, PA hist * η i hist * l1 hist) ^ 2
        ≤ (∑ hist, PA hist * (η i hist) ^ 2) *
          ((Fintype.card (M i) : ℝ) * ∑ hist, PA hist * brierDiv (p i hist) (phat i hist)) :=
          hcs_outer.trans (mul_le_mul_of_nonneg_left hR2 hR1_nn)
      _ = (Fintype.card (M i) : ℝ) * (∑ hist, PA hist * (η i hist) ^ 2) *
          (envFloor PA (α i) (p i) + modelError PA (α i) (p i) (h i)) := by
          unfold totalBrierRisk at hpyth
          rw [← hpyth]; ring
  have hsum_nn : 0 ≤ ∑ hist, PA hist * η i hist * l1 hist :=
    Finset.sum_nonneg fun hist _ => mul_nonneg (mul_nonneg (hPA_nn hist) (hη_nn i hist))
      (Finset.sum_nonneg fun x _ => abs_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq hsum_nn] at hsqrt
  have htv_eq : (∑ hist, PA hist * η i hist * tvDist (p i hist) (phat i hist)) =
      (1 / 2 : ℝ) * ∑ hist, PA hist * η i hist * l1 hist := by
    unfold tvDist l1; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro hist _; ring
  rw [htv_eq]; linarith

/-- **Concrete Uncertain-Program Dobrushin Example (`AND` vs `OR`):**
Compilation choice `C : Bool` selects `false ↦ a && b` (`AND`) or `true ↦ a || b` (`OR`):
1. Under independent fair bits `(a, b)`, `AND` answers `true` with prob `1/4` and `OR` with `3/4`,
   giving exact Dobrushin coefficient `η_C = 1/2`.
2. Moving `P(OR)` from `1/4` to `3/4` has compiler TV error `1/2` yet exact answer TV error
   `1/4 = η_C · (1/2)` (exact attainment of Eq. 5).
3. On evidence `a = b`, `AND` and `OR` agree identically (`η_C = 0`). -/
theorem dobrushinAndOrUncertainProgramExample :
    let evalProg : Bool → Bool × Bool → Bool := fun c ab => if c then ab.1 || ab.2 else ab.1 && ab.2
    let fairAB : Bool × Bool → ℝ := fun _ => 1 / 4
    let K : Bool → Bool → ℝ := fun c o => push (evalProg c) fairAB o
    let pC : Bool → ℝ := fun c => if c then 3 / 4 else 1 / 4
    let qC : Bool → ℝ := fun c => if c then 1 / 4 else 3 / 4
    tvDist (K false) (K true) = 1 / 2 ∧
    tvDist pC qC = 1 / 2 ∧
    tvDist (kernelPush K pC) (kernelPush K qC) = 1 / 4 ∧
    (∀ a : Bool, evalProg false (a, a) = evalProg true (a, a)) := by
  intro evalProg fairAB K pC qC
  have hKF_T : K false true = 1 / 4 := by
    simp [K, push, evalProg, fairAB, Fintype.sum_prod_type, Fintype.sum_bool]
  have hKF_F : K false false = 3 / 4 := by
    simp [K, push, evalProg, fairAB, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  have hKT_T : K true true = 3 / 4 := by
    simp [K, push, evalProg, fairAB, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  have hKT_F : K true false = 1 / 4 := by
    simp [K, push, evalProg, fairAB, Fintype.sum_prod_type, Fintype.sum_bool]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold tvDist; rw [Fintype.sum_bool, hKF_F, hKT_F, hKF_T, hKT_T]; norm_num [abs_of_nonneg]
  · unfold tvDist; simp [pC, qC, Fintype.sum_bool]; norm_num [abs_of_nonneg]
  · unfold tvDist kernelPush
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [pC, qC, hKF_F, hKT_F, hKF_T, hKT_T]
    norm_num [abs_of_nonneg]
  · intro a; cases a <;> rfl

/-- **Structural Acquisition + Dobrushin Unified Bound:**
Eliminates the external `hGap2` hypothesis completely by deriving `TV(F_# Q, (F_S)_# Q) ≤ Q(M_S)`
from semantic locality `M_S γ = false → F γ = F_S γ` and combining with Eq. (6). -/
theorem structuralAcquisitionPlusDobrushinBound
    (M Z : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (p : ∀ i, ChainPrefix M i → M i → ℝ)
    (α : ∀ i, ChainPrefix M i → Z i)
    (h : ∀ i, Z i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hh_nn : ∀ i z x, 0 ≤ h i z x) (hh_sum : ∀ i z, ∑ x, h i z x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O]
    (F F_S : ChainPrefix M n → O) (M_S : ChainPrefix M n → Bool)
    (hloc : ∀ γ, M_S γ = false → F γ = F_S γ)
    (η : ∀ i, ChainPrefix M i → ℝ) (hη_nn : ∀ i hist, 0 ≤ η i hist)
    (hη : ∀ (k r : ℕ) (hkr : k + 1 + r = n) (hist : ChainPrefix M k) (x x' : M k),
      tvDist (downstreamKernel M (fun i hist => h i (α i hist)) k r
                (fun full => F (castChainPrefix hkr full)) hist x)
             (downstreamKernel M (fun i hist => h i (α i hist)) k r
                (fun full => F (castChainPrefix hkr full)) hist x') ≤
        η k hist) :
    let phat : ∀ i, ChainPrefix M i → M i → ℝ := fun i hist => h i (α i hist)
    let P := chainLaw M p n
    let Q := chainLaw M phat n
    tvDist (push F P) (push F_S Q) ≤
      min 1 (eventProb Q (fun γ => M_S γ = true) +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
          Real.sqrt ((Fintype.card (M i) : ℝ) *
            (∑ hist : ChainPrefix M i, chainLaw M p i hist * (η i hist) ^ 2) *
            (envFloor (chainLaw M p i) (α i) (p i) +
             modelError (chainLaw M p i) (α i) (p i) (h i)))) := by
  intro phat P Q
  have hQ_nn : ∀ γ, 0 ≤ Q γ := chainLaw_nonneg M phat (fun i hist => hh_nn i (α i hist)) n
  have hP_nn : ∀ γ, 0 ≤ P γ := chainLaw_nonneg M p hp_nn n
  have hP_sum : ∑ γ, P γ = 1 := chainLaw_sum M p hp_sum n
  have hQ_sum : ∑ γ, Q γ = 1 := chainLaw_sum M phat (fun i hist => hh_sum i (α i hist)) n
  have hle1 : tvDist (push F P) (push F_S Q) ≤ 1 := by
    have hpush_nn : ∀ (g : ChainPrefix M n → O) (R : ChainPrefix M n → ℝ),
        (∀ γ, 0 ≤ R γ) → ∀ o, 0 ≤ push g R o := fun g R hR o =>
      Finset.sum_nonneg fun γ _ => by split_ifs <;> [exact hR γ; exact le_rfl]
    have hpush_sum : ∀ (g : ChainPrefix M n → O) (R : ChainPrefix M n → ℝ),
        (∑ γ, R γ = 1) → ∑ o, push g R o = 1 := by
      intro g R hR; unfold push; rw [Finset.sum_comm]
      have hpt : ∀ γ, (∑ o : O, if g γ = o then R γ else 0) = R γ := fun γ => by
        have hswap : ∀ o : O, (if g γ = o then R γ else 0) = if o = g γ then R γ else 0 :=
          fun o => by simp [eq_comm]
        simp_rw [hswap, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]
      simp_rw [hpt]; exact hR
    unfold tvDist
    have hpt : ∀ o, |push F P o - push F_S Q o| ≤ push F P o + push F_S Q o := fun o =>
      abs_le.mpr ⟨by linarith [hpush_nn F P hP_nn o, hpush_nn F_S Q hQ_nn o],
                  by linarith [hpush_nn F P hP_nn o, hpush_nn F_S Q hQ_nn o]⟩
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun o _ => hpt o)
    rw [Finset.sum_add_distrib, hpush_sum F P hP_sum, hpush_sum F_S Q hQ_sum] at hs
    linarith
  have htri := tvDist_triangle (push F P) (push F Q) (push F_S Q)
  have hloc_tv := semanticLocalityTVBound Q hQ_nn F F_S M_S hloc
  have hdob := (dobrushinSensitivityBrierBound M Z p α h hp_nn hp_sum hh_nn hh_sum n F η hη_nn hη).trans
    (min_le_right _ _)
  exact le_min hle1 (by linarith)

end DobrushinSensitivity

/-! ## 5. Wasserstein `W₁` Metric Propagation, Consequence-Weighted Omission, & Threshold Mass (Eqs. 7–9) -/

section WassersteinPropagation

/-- `L`-Lipschitz predicate with respect to a metric/distance function `d : X → X → ℝ`. -/
def IsLip {X : Type} (L : ℝ) (d : X → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ x y, |g x - g y| ≤ L * d x y

/-- Kantorovich–Rubinstein `W₁` distance between finite distributions `p, q` under distance `d`:
`W₁(p, q) = sup { E_p[g] - E_q[g] | IsLip 1 d g }`. -/
noncomputable def w1KR {X : Type} [Fintype X] (d : X → X → ℝ) (p q : X → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ g : X → ℝ, IsLip 1 d g ∧ linExp p g - linExp q g = v}

/-- Kantorovich–Rubinstein weak duality: for EVERY nonnegative metric `d`, EVERY coupling `γ`
of `(p, q)`, and EVERY `1`-Lipschitz test function `g`:
`E_p[g] - E_q[g] ≤ E_γ[d]`, hence `W₁(p, q) ≤ E_γ[d]`. -/
theorem w1KR_le_coupling {X : Type} [Fintype X] (d : X → X → ℝ)
    (hd_nn : ∀ x y, 0 ≤ d x y) (p q : X → ℝ)
    (γ : X × X → ℝ) (hγ_nn : ∀ xy, 0 ≤ γ xy)
    (hmL : ∀ x, margLeft γ x = p x) (hmR : ∀ y, margRight γ y = q y) :
    (∀ g : X → ℝ, IsLip 1 d g →
      linExp p g - linExp q g ≤ ∑ xy : X × X, γ xy * d xy.1 xy.2) ∧
    w1KR d p q ≤ ∑ xy : X × X, γ xy * d xy.1 xy.2 := by
  have htest : ∀ g : X → ℝ, IsLip 1 d g →
      linExp p g - linExp q g ≤ ∑ xy : X × X, γ xy * d xy.1 xy.2 := by
    intro g hg
    have hL : linExp p g = ∑ xy : X × X, γ xy * g xy.1 := by
      unfold linExp; rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [← hmL x, margLeft, Finset.sum_mul]
    have hR : linExp q g = ∑ xy : X × X, γ xy * g xy.2 := by
      unfold linExp; rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [← hmR y, margRight, Finset.sum_mul]
    rw [hL, hR, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro xy _
    have hlip := (abs_le.mp (hg xy.1 xy.2)).2
    have h1 : g xy.1 - g xy.2 ≤ d xy.1 xy.2 := by linarith
    calc γ xy * g xy.1 - γ xy * g xy.2 = γ xy * (g xy.1 - g xy.2) := by ring
      _ ≤ γ xy * d xy.1 xy.2 := mul_le_mul_of_nonneg_left h1 (hγ_nn xy)
  refine ⟨htest, ?_⟩
  unfold w1KR
  apply csSup_le
  · refine ⟨0, fun _ => 0, fun x y => by simp [hd_nn x y], by simp [linExp]⟩
  · rintro _ ⟨g, hg, rfl⟩; exact htest g hg

/-- Any `1`-Lipschitz test function gives a lower bound on `w1KR d p q` when `p, q` are
probability distributions (using the product coupling to certify `BddAbove`). -/
lemma test_le_w1KR {X : Type} [Fintype X] (d : X → X → ℝ) (hd_nn : ∀ x y, 0 ≤ d x y)
    (p q : X → ℝ) (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1)
    (g : X → ℝ) (hg : IsLip 1 d g) :
    linExp p g - linExp q g ≤ w1KR d p q := by
  let γProd : X × X → ℝ := fun xy => p xy.1 * q xy.2
  have hγ_nn : ∀ xy, 0 ≤ γProd xy := fun xy => mul_nonneg (hp_nn xy.1) (hq_nn xy.2)
  have hmL : ∀ x, margLeft γProd x = p x := fun x => by
    simp only [margLeft, γProd]; rw [← Finset.mul_sum, hq_sum, mul_one]
  have hmR : ∀ y, margRight γProd y = q y := fun y => by
    simp only [margRight, γProd]; rw [← Finset.sum_mul, hp_sum, one_mul]
  have hbdd : BddAbove {v : ℝ | ∃ g' : X → ℝ, IsLip 1 d g' ∧ linExp p g' - linExp q g' = v} :=
    ⟨∑ xy : X × X, γProd xy * d xy.1 xy.2, by
      rintro _ ⟨g', hg', rfl⟩
      exact (w1KR_le_coupling d hd_nn p q γProd hγ_nn hmL hmR).1 g' hg'⟩
  exact le_csSup hbdd ⟨g, hg, rfl⟩

/-- **Exact Recovery of Total Variation from `W₁` on the Discrete Metric:**
When `d(x, y) = 1[x ≠ y]`, `W₁(p, q) = TV(p, q)` identically for all distributions `p, q`. -/
theorem w1DiscreteMetricEqTV {X : Type} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1) :
    let dDisc : X → X → ℝ := fun x y => if x = y then 0 else 1
    w1KR dDisc p q = tvDist p q := by
  intro dDisc
  have hd_nn : ∀ x y, 0 ≤ dDisc x y := fun x y => by dsimp only [dDisc]; split_ifs <;> norm_num
  apply le_antisymm
  · unfold w1KR
    apply csSup_le
    · exact ⟨0, fun _ => 0, fun x y => by simp [hd_nn x y], by simp [linExp]⟩
    · rintro _ ⟨g, hg, rfl⟩
      -- Shift g by midpoint c = (min + max)/2? Even simpler: pick any x₀ if X nonempty,
      -- or notice |g x - g y| ≤ 1 for all x, y, so g(x) - g(x₀) ∈ [-1, 1]; better yet,
      -- split p - q = pos - neg with ∑ pos = ∑ neg = tvDist p q!
      let pos : X → ℝ := fun x => max (p x - q x) 0
      let neg : X → ℝ := fun x => max (q x - p x) 0
      have hpos_nn : ∀ x, 0 ≤ pos x := fun x => le_max_right _ _
      have hneg_nn : ∀ x, 0 ≤ neg x := fun x => le_max_right _ _
      have hsub : ∀ x, p x - q x = pos x - neg x := fun x => by
        dsimp only [pos, neg]; by_cases h : p x ≤ q x
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have habs : ∀ x, |p x - q x| = pos x + neg x := fun x => by
        dsimp only [pos, neg]; by_cases h : p x ≤ q x
        · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have hsum_eq : ∑ x, pos x = ∑ x, neg x := by
        have h0 : ∑ x, (pos x - neg x) = 0 := by
          have h1 : ∑ x, (pos x - neg x) = ∑ x, (p x - q x) :=
            Finset.sum_congr rfl fun x _ => (hsub x).symm
          rw [h1, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
        rw [Finset.sum_sub_distrib] at h0; linarith
      have hT_eq : ∑ x, pos x = tvDist p q := by
        unfold tvDist
        have h1 : (∑ x, |p x - q x|) = ∑ x, (pos x + neg x) :=
          Finset.sum_congr rfl fun x _ => habs x
        rw [h1, Finset.sum_add_distrib, ← hsum_eq]; ring
      have hT_neg : ∑ x, neg x = tvDist p q := by linarith
      set T := tvDist p q
      by_cases hT0 : T = 0
      · have hpos0 : ∀ x, pos x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hpos_nn y)).mp (by linarith) x (Finset.mem_univ x)
        have hneg0 : ∀ x, neg x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hneg_nn y)).mp (by linarith) x (Finset.mem_univ x)
        have hpq : p = q := funext fun x => by
          have := hsub x; rw [hpos0 x, hneg0 x] at this; linarith
        rw [hpq, hT0]; linarith
      · have hT_nn : 0 ≤ T := by rw [← hT_eq]; exact Finset.sum_nonneg fun x _ => hpos_nn x
        have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
        have hdiff : linExp p g - linExp q g =
            (1 / T) * ∑ x, ∑ y, pos x * neg y * (g x - g y) := by
          unfold linExp; rw [← Finset.sum_sub_distrib]
          have h1 : (∑ x, (p x * g x - q x * g x)) = (∑ x, pos x * g x) - ∑ y, neg y * g y := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro x _
            have := hsub x
            calc p x * g x - q x * g x = (p x - q x) * g x := by ring
              _ = (pos x - neg x) * g x := by rw [this]
              _ = pos x * g x - neg x * g x := by ring
          have h2 : (∑ x, ∑ y, pos x * neg y * (g x - g y)) =
              T * ((∑ x, pos x * g x) - ∑ y, neg y * g y) := by
            have hsp : ∀ x y, pos x * neg y * (g x - g y) =
                (pos x * g x) * neg y - pos x * (neg y * g y) := fun x y => by ring
            simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hT_neg, hT_eq]
            ring
          rw [h1, h2]; field_simp [hT0]
        rw [hdiff]
        calc (1 / T) * ∑ x, ∑ y, pos x * neg y * (g x - g y)
            ≤ (1 / T) * ∑ x, ∑ y, pos x * neg y * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum; intro x _
              apply Finset.sum_le_sum; intro y _
              have hgxy : g x - g y ≤ 1 := by
                have h := (abs_le.mp (hg x y)).2
                have hd1 : dDisc x y ≤ 1 := by dsimp only [dDisc]; split_ifs <;> norm_num
                linarith
              exact mul_le_mul_of_nonneg_left hgxy (mul_nonneg (hpos_nn x) (hneg_nn y))
          _ = T := by
              simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hT_neg, hT_eq]
              field_simp [hT0]
  · -- Lower bound: indicator `g(x) = 1[p x ≥ q x]` is 1-Lipschitz on `dDisc` and attains `TV(p, q)`!
    let gStar : X → ℝ := fun x => if q x ≤ p x then 1 else 0
    have hg_lip : IsLip 1 dDisc gStar := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp [dDisc]
      · dsimp only [dDisc, gStar]
        rw [if_neg hxy, mul_one]
        split_ifs <;> norm_num
    have hval : linExp p gStar - linExp q gStar = tvDist p q := by
      have hpos_sum : ∑ x, max (p x - q x) 0 = tvDist p q := by
        let pos : X → ℝ := fun x => max (p x - q x) 0
        let neg : X → ℝ := fun x => max (q x - p x) 0
        have hsub : ∀ x, p x - q x = pos x - neg x := fun x => by
          dsimp only [pos, neg]; by_cases h : p x ≤ q x
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        have habs : ∀ x, |p x - q x| = pos x + neg x := fun x => by
          dsimp only [pos, neg]; by_cases h : p x ≤ q x
          · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        have hsum_eq : ∑ x, pos x = ∑ x, neg x := by
          have h0 : ∑ x, (pos x - neg x) = 0 := by
            have h1 : ∑ x, (pos x - neg x) = ∑ x, (p x - q x) :=
              Finset.sum_congr rfl fun x _ => (hsub x).symm
            rw [h1, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
          rw [Finset.sum_sub_distrib] at h0; linarith
        unfold tvDist
        have h1 : (∑ x, |p x - q x|) = ∑ x, (pos x + neg x) :=
          Finset.sum_congr rfl fun x _ => habs x
        rw [h1, Finset.sum_add_distrib, ← hsum_eq]; ring
      rw [← hpos_sum]
      unfold linExp; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      dsimp only [gStar]
      by_cases h : q x ≤ p x
      · rw [if_pos h, mul_one, mul_one, max_eq_left (by linarith)]
      · rw [if_neg h, mul_zero, mul_zero, sub_self, max_eq_right (by linarith)]
    rw [← hval]
    exact test_le_w1KR dDisc hd_nn p q hp_nn hp_sum hq_nn hq_sum gStar hg_lip

/-- Helper: expectation of a test function under a pushforward equals expectation of composition. -/
lemma linExp_push {A O : Type} [Fintype A] [Fintype O] [DecidableEq O]
    (f : A → O) (P : A → ℝ) (g : O → ℝ) :
    linExp (push f P) g = linExp P (fun a => g (f a)) := by
  unfold linExp push
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  have hpt : ∀ o : O, (if f a = o then P a else 0) * g o =
      if o = f a then P a * g (f a) else 0 := fun o => by
    by_cases h : o = f a
    · subst h; simp
    · have hne : f a ≠ o := Ne.symm h; simp [h, hne]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]

/-- **Wasserstein `W₁` Hybrid Chain Propagation Bound (Eq. 7):**
If each downstream kernel `K_i^hist` is `L_i(hist)`-Lipschitz in `W₁`
(i.e. for every `1`-Lipschitz `g : O → ℝ`, `x ↦ E_{K_i^hist(x)}[g]` is `L_i(hist)`-Lipschitz
in `d_i`), then:
`W₁(F_# P, F_# Q) ≤ ∑_{i < n} E_{P_{<i}}[L_i(H_i) · W₁(p_i(·|H_i), q_i(·|H_i))]`. -/
theorem w1HybridChainBoundEq7
    (M : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (dM : ∀ i, M i → M i → ℝ) (hdM_nn : ∀ i x y, 0 ≤ dM i x y)
    (p q : ∀ i, ChainPrefix M i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hq_nn : ∀ i hist x, 0 ≤ q i hist x) (hq_sum : ∀ i hist, ∑ x, q i hist x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O]
    (dO : O → O → ℝ) (hdO_nn : ∀ o₁ o₂, 0 ≤ dO o₁ o₂)
    (F : ChainPrefix M n → O)
    (L : ∀ i, ChainPrefix M i → ℝ) (hL_nn : ∀ i hist, 0 ≤ L i hist)
    (hLip : ∀ (k r : ℕ) (hkr : k + 1 + r = n) (hist : ChainPrefix M k)
      (g : O → ℝ), IsLip 1 dO g →
      IsLip (L k hist) (dM k)
        (fun x => linExp (downstreamKernel M q k r (fun full => F (castChainPrefix hkr full)) hist x) g)) :
    w1KR dO (push F (chainLaw M p n)) (push F (chainLaw M q n)) ≤
      ∑ i ∈ Finset.range n, ∑ hist : ChainPrefix M i,
        chainLaw M p i hist * L i hist * w1KR (dM i) (p i hist) (q i hist) := by
  unfold w1KR
  apply csSup_le
  · exact ⟨0, fun _ => 0, fun o₁ o₂ => by simp [hdO_nn o₁ o₂], by simp [linExp]⟩
  · rintro _ ⟨g, hg, rfl⟩
    have hstep_gen : ∀ (k r : ℕ) (hkr : k + 1 + r = n),
        linExp (push F (chainLaw M (hybridKernel M p q (k + 1)) n)) g -
        linExp (push F (chainLaw M (hybridKernel M p q k) n)) g ≤
        ∑ hist : ChainPrefix M k,
          chainLaw M p k hist * L k hist * w1KR (dM k) (p k hist) (q k hist) := by
      intro k r hkr
      subst hkr
      have hid := push_hybrid_eq_downstream M p q k r F
      have hE_ker : ∀ (stepK : ChainPrefix M k → M k → ℝ) (W : ChainPrefix M (k + 1 + r) → ℝ),
          (∀ o, push F W o = ∑ hist, chainLaw M p k hist *
            kernelPush (downstreamKernel M q k r F hist) (stepK hist) o) →
          linExp (push F W) g =
            ∑ hist : ChainPrefix M k, chainLaw M p k hist *
              linExp (stepK hist) (fun x => linExp (downstreamKernel M q k r F hist x) g) := by
        intro stepK W hW
        unfold linExp
        simp_rw [hW]
        unfold kernelPush
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro hist _
        rw [Finset.mul_sum]
        have hinner :
            (∑ o : O, chainLaw M p k hist * (∑ x : M k, stepK hist x *
              downstreamKernel M q k r F hist x o) * g o) =
            ∑ x : M k, chainLaw M p k hist * (stepK hist x *
              ∑ o : O, downstreamKernel M q k r F hist x o * g o) := by
          have h1 : ∀ o : O,
              chainLaw M p k hist * (∑ x : M k, stepK hist x *
                downstreamKernel M q k r F hist x o) * g o =
              ∑ x : M k, chainLaw M p k hist * (stepK hist x *
                (downstreamKernel M q k r F hist x o * g o)) := fun o => by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _; ring
          simp_rw [h1]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum, Finset.mul_sum]
        exact hinner
      rw [hE_ker (p k) _ (fun o => (hid o).1), hE_ker (q k) _ (fun o => (hid o).2),
          ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro hist _
      rw [← mul_sub, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (chainLaw_nonneg M p hp_nn k hist)
      let f_down : M k → ℝ := fun x => linExp (downstreamKernel M q k r F hist x) g
      have hf_lip : IsLip (L k hist) (dM k) f_down := hLip k r rfl hist g hg
      by_cases hL0 : L k hist = 0
      · have hconst : ∀ x y, f_down x = f_down y := fun x y => by
          have h := hf_lip x y; rw [hL0, zero_mul] at h
          exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
        by_cases hne : Nonempty (M k)
        · obtain ⟨x₀⟩ := hne
          have h1 : linExp (p k hist) f_down = f_down x₀ := by
            unfold linExp; simp_rw [hconst _ x₀, ← Finset.sum_mul, hp_sum k hist, one_mul]
          have h2 : linExp (q k hist) f_down = f_down x₀ := by
            unfold linExp; simp_rw [hconst _ x₀, ← Finset.sum_mul, hq_sum k hist, one_mul]
          rw [h1, h2, sub_self, hL0, zero_mul]
        · have hempty : IsEmpty (M k) := not_nonempty_iff.mp hne
          simp [linExp, hL0]
      · have hL_pos : 0 < L k hist := lt_of_le_of_ne (hL_nn k hist) (Ne.symm hL0)
        let f_scaled : M k → ℝ := fun x => (1 / L k hist) * f_down x
        have hfs_lip : IsLip 1 (dM k) f_scaled := by
          intro x y
          dsimp only [f_scaled]
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), one_mul]
          have h := hf_lip x y
          calc (1 / L k hist) * |f_down x - f_down y|
              ≤ (1 / L k hist) * (L k hist * dM k x y) :=
                mul_le_mul_of_nonneg_left h (by positivity)
            _ = dM k x y := by field_simp [hL0]
        have hle := test_le_w1KR (dM k) (hdM_nn k) (p k hist) (q k hist)
          (hp_nn k hist) (hp_sum k hist) (hq_nn k hist) (hq_sum k hist) f_scaled hfs_lip
        have hscale : linExp (p k hist) f_scaled - linExp (q k hist) f_scaled =
            (1 / L k hist) * (linExp (p k hist) f_down - linExp (q k hist) f_down) := by
          unfold linExp f_scaled
          simp_rw [← mul_assoc, mul_comm _ (1 / L k hist), mul_assoc, ← Finset.mul_sum]
          ring
        rw [hscale] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hL_pos)
        have hcancel : L k hist * ((1 / L k hist) * (linExp (p k hist) f_down - linExp (q k hist) f_down)) =
            linExp (p k hist) f_down - linExp (q k hist) f_down := by field_simp [hL0]
        linarith
    have htelesc : ∀ m, m ≤ n →
        linExp (push F (chainLaw M (hybridKernel M p q m) n)) g -
        linExp (push F (chainLaw M (hybridKernel M p q 0) n)) g ≤
        ∑ i ∈ Finset.range m, ∑ hist : ChainPrefix M i,
          chainLaw M p i hist * L i hist * w1KR (dM i) (p i hist) (q i hist) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have h1 := hstep_gen m (n - (m + 1)) (by omega)
        have h2 := ih (by omega)
        linarith
    have h0 : chainLaw M (hybridKernel M p q 0) n = chainLaw M q n := by
      funext h
      have hgen0 : ∀ m (h' : ChainPrefix M m),
          chainLaw M (hybridKernel M p q 0) m h' = chainLaw M q m h' := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro ⟨hist, x⟩; simp [chainLaw, ihm hist, hybridKernel]
      exact hgen0 n h
    have hn_eq : chainLaw M (hybridKernel M p q n) n = chainLaw M p n := by
      funext h
      have hfac := chainLaw_hybrid_factor M p q n 0 h
      simpa [prefixProj, tailWeight] using hfac
    have hres := htelesc n le_rfl
    rwa [hn_eq, h0] at hres

/-- **Consequence-Weighted Omission + Metric Propagation Bound (Eq. 8):**
Under semantic locality `M_S γ = false → F γ = F_S γ`, combines consequence-weighted
omission `E_Q[dO(F, F_S) · 1_{M_S}]` with Eq. (7):
`W₁(F_# P, (F_S)_# Q) ≤ E_Q[dO(F, F_S) · 1_{M_S}] + ∑ E_{P_{<i}}[L_i W₁(p_i, q_i)]`. -/
theorem w1ConsequenceWeightedOmissionEq8
    (M : ℕ → Type) [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (dM : ∀ i, M i → M i → ℝ) (hdM_nn : ∀ i x y, 0 ≤ dM i x y)
    (p q : ∀ i, ChainPrefix M i → M i → ℝ)
    (hp_nn : ∀ i hist x, 0 ≤ p i hist x) (hp_sum : ∀ i hist, ∑ x, p i hist x = 1)
    (hq_nn : ∀ i hist x, 0 ≤ q i hist x) (hq_sum : ∀ i hist, ∑ x, q i hist x = 1)
    (n : ℕ) {O : Type} [Fintype O] [DecidableEq O]
    (dO : O → O → ℝ) (hdO_nn : ∀ o₁ o₂, 0 ≤ dO o₁ o₂)
    (F F_S : ChainPrefix M n → O) (M_S : ChainPrefix M n → Bool)
    (hloc : ∀ γ, M_S γ = false → F γ = F_S γ)
    (L : ∀ i, ChainPrefix M i → ℝ) (hL_nn : ∀ i hist, 0 ≤ L i hist)
    (hLip : ∀ (k r : ℕ) (hkr : k + 1 + r = n) (hist : ChainPrefix M k)
      (g : O → ℝ), IsLip 1 dO g →
      IsLip (L k hist) (dM k)
        (fun x => linExp (downstreamKernel M q k r (fun full => F (castChainPrefix hkr full)) hist x) g)) :
    let P := chainLaw M p n
    let Q := chainLaw M q n
    w1KR dO (push F P) (push F_S Q) ≤
      (∑ γ : ChainPrefix M n, Q γ * (if M_S γ = true then dO (F γ) (F_S γ) else 0)) +
      ∑ i ∈ Finset.range n, ∑ hist : ChainPrefix M i,
        chainLaw M p i hist * L i hist * w1KR (dM i) (p i hist) (q i hist) := by
  intro P Q
  have hQ_nn : ∀ γ, 0 ≤ Q γ := chainLaw_nonneg M q hq_nn n
  have hP_nn : ∀ γ, 0 ≤ P γ := chainLaw_nonneg M p hp_nn n
  have hP_sum : ∑ γ, P γ = 1 := chainLaw_sum M p hp_sum n
  have hQ_sum : ∑ γ, Q γ = 1 := chainLaw_sum M q hq_sum n
  have hpush_nn : ∀ (f : ChainPrefix M n → O) (R : ChainPrefix M n → ℝ),
      (∀ γ, 0 ≤ R γ) → ∀ o, 0 ≤ push f R o := fun f R hR o =>
    Finset.sum_nonneg fun γ _ => by split_ifs <;> [exact hR γ; exact le_rfl]
  have hpush_sum : ∀ (f : ChainPrefix M n → O) (R : ChainPrefix M n → ℝ),
      (∑ γ, R γ = 1) → ∑ o, push f R o = 1 := by
    intro f R hR; unfold push; rw [Finset.sum_comm]
    have hpt : ∀ γ, (∑ o : O, if f γ = o then R γ else 0) = R γ := fun γ => by
      have hswap : ∀ o : O, (if f γ = o then R γ else 0) = if o = f γ then R γ else 0 :=
        fun o => by simp [eq_comm]
      simp_rw [hswap, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]
    simp_rw [hpt]; exact hR
  have h7 := w1HybridChainBoundEq7 M dM hdM_nn p q hp_nn hp_sum hq_nn hq_sum n dO hdO_nn F L hL_nn hLip
  change sSup _ ≤ _
  apply csSup_le
  · exact ⟨0, fun _ => 0, fun o₁ o₂ => by simp [hdO_nn o₁ o₂], by simp [linExp]⟩
  · rintro _ ⟨g, hg, rfl⟩
    have hpart1 : linExp (push F P) g - linExp (push F Q) g ≤
        w1KR dO (push F P) (push F Q) :=
      test_le_w1KR dO hdO_nn (push F P) (push F Q) (hpush_nn F P hP_nn) (hpush_sum F P hP_sum)
        (hpush_nn F Q hQ_nn) (hpush_sum F Q hQ_sum) g hg
    have hpart2 : linExp (push F Q) g - linExp (push F_S Q) g ≤
        ∑ γ : ChainPrefix M n, Q γ * (if M_S γ = true then dO (F γ) (F_S γ) else 0) := by
      rw [linExp_push F Q g, linExp_push F_S Q g]
      unfold linExp; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro γ _
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hQ_nn γ)
      by_cases hM : M_S γ = true
      · rw [if_pos hM]
        have h := (abs_le.mp (hg (F γ) (F_S γ))).2
        linarith
      · have hMf : M_S γ = false := Bool.eq_false_iff.mpr hM
        dsimp only
        rw [if_neg hM, hloc γ hMf, sub_self]
    linarith

/-- **Unbounded-Consequence Necessity Witness:**
For ANY omission probability `ε ∈ (0, 1]`, an omitted event of probability `ε` that shifts a
numeric answer by `1 / ε` contributes expected consequence error `1`, regardless of how tiny
`ε` is — proving probability alone cannot control unbounded numeric error. -/
theorem unboundedConsequenceNecessityWitness (ε : ℝ) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    let Q : Bool → ℝ := fun b => if b then ε else 1 - ε
    let F : Bool → ℝ := fun b => if b then 1 / ε else 0
    let F_S : Bool → ℝ := fun _ => 0
    (∀ b, 0 ≤ Q b) ∧ (∑ b, Q b = 1) ∧
    (∑ b : Bool, Q b * |F b - F_S b|) = 1 := by
  intro Q F F_S
  have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
  refine ⟨?_, ?_, ?_⟩
  · intro b; cases b <;> dsimp only [Q] <;> simp <;> linarith
  · simp [Q, Fintype.sum_bool]
  · simp only [Fintype.sum_bool, Q, F, F_S, ↓reduceIte, Bool.false_eq_true, sub_zero, abs_zero,
               mul_zero, add_zero]
    rw [abs_of_nonneg (by positivity)]
    field_simp [hε_ne]

/-- **Clipped-Grade `1/10`-Lipschitz Attainment & Exact `W₁(δ_{1/2}, (1/2)δ₀ + (1/2)δ₁) = 1/2`:**
1. `g(x) = max 0 (min 1 ((x - 10) / 10))` is `1/10`-Lipschitz on `ℝ` and attains `|g(15) - g(14)| = 1/10`.
2. On `{0, 1/2, 1}` with `|x - y|`, `W₁(δ_{1/2}, (1/2)δ₀ + (1/2)δ₁) = 1/2` (equal means do NOT
   collapse `W₁`!). -/
theorem clippedGradeAndW1GradedSeparation :
    let clipGrade : ℝ → ℝ := fun x => max 0 (min 1 ((x - 10) / 10))
    let v : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let dAbs : Fin 3 → Fin 3 → ℝ := fun i j => |v i - v j|
    let p₁ : Fin 3 → ℝ := ![0, 1, 0]
    let p₂ : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    (∀ x y : ℝ, |clipGrade x - clipGrade y| ≤ (1 / 10 : ℝ) * |x - y|) ∧
    clipGrade 14 = 2 / 5 ∧ clipGrade 15 = 1 / 2 ∧
    w1KR dAbs p₂ p₁ = 1 / 2 := by
  intro clipGrade v dAbs p₁ p₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
      rw [abs_le]; constructor <;>
      · cases le_total 1 a <;> cases le_total 1 b <;>
          simp [min_eq_left, min_eq_right, *] <;>
          cases le_total a b <;>
          simp [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
      rw [abs_le]; constructor <;>
      · cases le_total 0 a <;> cases le_total 0 b <;>
          simp [max_eq_left, max_eq_right, *] <;>
          cases le_total a b <;>
          simp [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
    calc |clipGrade x - clipGrade y|
        ≤ |min 1 ((x - 10) / 10) - min 1 ((y - 10) / 10)| := hmax _ _
      _ ≤ |(x - 10) / 10 - (y - 10) / 10| := hmin _ _
      _ = (1 / 10 : ℝ) * |x - y| := by
          have h1 : (x - 10) / 10 - (y - 10) / 10 = (1 / 10 : ℝ) * (x - y) := by ring
          rw [h1, abs_mul, abs_of_nonneg (by norm_num)]
  · dsimp only [clipGrade]; norm_num
  · dsimp only [clipGrade]; norm_num
  · apply le_antisymm
    · -- Upper bound via explicit coupling `γ` pairing `(0, 1)` and `(2, 1)` with mass `1/2` each
      let γ : Fin 3 × Fin 3 → ℝ := fun ij =>
        if (ij.1 = 0 ∧ ij.2 = 1) ∨ (ij.1 = 2 ∧ ij.2 = 1) then 1 / 2 else 0
      have hγ_nn : ∀ ij, 0 ≤ γ ij := fun ij => by dsimp only [γ]; split_ifs <;> norm_num
      have hmL : ∀ i, margLeft γ i = p₂ i := fun i => by
        fin_cases i <;> simp [margLeft, γ, p₂, Fin.sum_univ_three]
      have hmR : ∀ j, margRight γ j = p₁ j := fun j => by
        fin_cases j <;> (simp [margRight, γ, p₁, Fin.sum_univ_three]; try norm_num)
      have hup := (w1KR_le_coupling dAbs (fun _ _ => abs_nonneg _) p₂ p₁ γ hγ_nn hmL hmR).2
      have hval : (∑ ij : Fin 3 × Fin 3, γ ij * dAbs ij.1 ij.2) = 1 / 2 := by
        rw [Fintype.sum_prod_type]
        simp [γ, dAbs, v, Fin.sum_univ_three]
        norm_num [abs_of_nonneg]
      linarith
    · -- Lower bound via 1-Lipschitz witness `g(k) = |v k - 1/2|`
      let g : Fin 3 → ℝ := fun k => |v k - 1 / 2|
      have hg : IsLip 1 dAbs g := fun i j => by
        dsimp only [g, dAbs]; rw [one_mul]
        have h := abs_abs_sub_abs_le_abs_sub (v i - 1 / 2) (v j - 1 / 2)
        have heq : (v i - 1 / 2) - (v j - 1 / 2) = v i - v j := by ring
        rwa [heq] at h
      have hlo := test_le_w1KR dAbs (fun _ _ => abs_nonneg _) p₂ p₁
        (fun i => by fin_cases i <;> (simp [p₂]; try norm_num))
        (by simp [p₂, Fin.sum_univ_three]; norm_num)
        (fun i => by fin_cases i <;> simp [p₁])
        (by simp [p₁, Fin.sum_univ_three]) g hg
      have hval : linExp p₂ g - linExp p₁ g = 1 / 2 := by
        unfold linExp; simp [p₁, p₂, g, v, Fin.sum_univ_three]; norm_num [abs_of_nonneg]
      linarith

/-- **Boundary-Mass Threshold Inequality (Eq. 9):**
For ANY finite coupling `γ` of `(P, Q)` on `X × X`, ANY real observable `val : X → ℝ`,
ANY threshold `t : ℝ`, and ANY boundary radius `r > 0`:
`|P(val ≥ t) - Q(val ≥ t)| ≤ P(|val - t| ≤ r) + E_γ[|val X - val Y|] / r`.
Only the probability mass near the decision boundary `t` (plus `W₁ / r`) enters. -/
theorem thresholdBoundaryMassInequalityEq9 {X : Type} [Fintype X]
    (P Q : X → ℝ) (γ : X × X → ℝ) (hγ_nn : ∀ xy, 0 ≤ γ xy)
    (hmL : ∀ x, margLeft γ x = P x) (hmR : ∀ y, margRight γ y = Q y)
    (val : X → ℝ) (t r : ℝ) (hr : 0 < r) :
    |eventProb P (fun x => t ≤ val x) - eventProb Q (fun x => t ≤ val x)| ≤
      eventProb P (fun x => |val x - t| ≤ r) +
      (∑ xy : X × X, γ xy * |val xy.1 - val xy.2|) / r := by
  classical
  have hP_eq : ∀ (E : X → Prop), eventProb P E = eventProb γ (fun xy => E xy.1) := by
    intro E; unfold eventProb; rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    rw [← hmL x, margLeft]
    by_cases h : E x <;> simp [h]
  have hQ_eq : ∀ (E : X → Prop), eventProb Q E = eventProb γ (fun xy => E xy.2) := by
    intro E; unfold eventProb; rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← hmR y, margRight]
    by_cases h : E y <;> simp [h]
  rw [hP_eq, hQ_eq, hP_eq]
  have hdiff_le :
      |eventProb γ (fun xy => t ≤ val xy.1) - eventProb γ (fun xy => t ≤ val xy.2)| ≤
      ∑ xy : X × X, γ xy * |(if t ≤ val xy.1 then (1 : ℝ) else 0) -
                            (if t ≤ val xy.2 then (1 : ℝ) else 0)| := by
    unfold eventProb; rw [← Finset.sum_sub_distrib]
    calc |∑ xy : X × X, ((if t ≤ val xy.1 then γ xy else 0) -
                          (if t ≤ val xy.2 then γ xy else 0))|
        ≤ ∑ xy : X × X, |(if t ≤ val xy.1 then γ xy else 0) -
                          (if t ≤ val xy.2 then γ xy else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ xy : X × X, γ xy * |(if t ≤ val xy.1 then (1 : ℝ) else 0) -
                                 (if t ≤ val xy.2 then (1 : ℝ) else 0)| := by
          apply Finset.sum_congr rfl; intro xy _
          by_cases h1 : t ≤ val xy.1 <;> by_cases h2 : t ≤ val xy.2 <;>
            simp [h1, h2, abs_of_nonneg (hγ_nn xy)]
  have hpt : ∀ xy : X × X,
      |(if t ≤ val xy.1 then (1 : ℝ) else 0) - (if t ≤ val xy.2 then (1 : ℝ) else 0)| ≤
      (if |val xy.1 - t| ≤ r then (1 : ℝ) else 0) + |val xy.1 - val xy.2| / r := by
    intro xy
    by_cases h1 : t ≤ val xy.1 <;> by_cases h2 : t ≤ val xy.2
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
      have h1_nn : (0 : ℝ) ≤ if |val xy.1 - t| ≤ r then 1 else 0 := by split_ifs <;> norm_num
      have h2_nn : 0 ≤ |val xy.1 - val xy.2| / r := div_nonneg (abs_nonneg _) (le_of_lt hr)
      linarith
    · simp only [h1, h2, ↓reduceIte, sub_zero, abs_one]
      by_cases hnear : |val xy.1 - t| ≤ r
      · simp only [hnear, ↓reduceIte]
        have h2_nn : 0 ≤ |val xy.1 - val xy.2| / r := div_nonneg (abs_nonneg _) (le_of_lt hr)
        linarith
      · simp only [hnear, ↓reduceIte, zero_add]
        have hfar : r < val xy.1 - t := by
          rw [abs_of_nonneg (by linarith)] at hnear; linarith
        have hlt2 : val xy.2 < t := lt_of_not_ge h2
        have hsep : r < |val xy.1 - val xy.2| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        exact le_of_lt ((one_lt_div hr).mpr hsep)
    · simp only [h1, h2, ↓reduceIte, zero_sub, abs_neg, abs_one]
      by_cases hnear : |val xy.1 - t| ≤ r
      · simp only [hnear, ↓reduceIte]
        have h2_nn : 0 ≤ |val xy.1 - val xy.2| / r := div_nonneg (abs_nonneg _) (le_of_lt hr)
        linarith
      · simp only [hnear, ↓reduceIte, zero_add]
        have hlt1 : val xy.1 < t := lt_of_not_ge h1
        have hfar : r < t - val xy.1 := by
          rw [abs_of_neg (by linarith)] at hnear; linarith
        have hsep : r < |val xy.1 - val xy.2| := by
          rw [abs_of_neg (by linarith)]; linarith
        exact le_of_lt ((one_lt_div hr).mpr hsep)
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
      have h1_nn : (0 : ℝ) ≤ if |val xy.1 - t| ≤ r then 1 else 0 := by split_ifs <;> norm_num
      have h2_nn : 0 ≤ |val xy.1 - val xy.2| / r := div_nonneg (abs_nonneg _) (le_of_lt hr)
      linarith
  calc |eventProb γ (fun xy => t ≤ val xy.1) - eventProb γ (fun xy => t ≤ val xy.2)|
      ≤ ∑ xy : X × X, γ xy * |(if t ≤ val xy.1 then (1 : ℝ) else 0) -
                               (if t ≤ val xy.2 then (1 : ℝ) else 0)| := hdiff_le
    _ ≤ ∑ xy : X × X, γ xy * ((if |val xy.1 - t| ≤ r then (1 : ℝ) else 0) +
                               |val xy.1 - val xy.2| / r) :=
        Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hpt xy) (hγ_nn xy)
    _ = eventProb γ (fun xy => |val xy.1 - t| ≤ r) +
        (∑ xy : X × X, γ xy * |val xy.1 - val xy.2|) / r := by
        unfold eventProb
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_div]
        congr 1
        · apply Finset.sum_congr rfl; intro xy _; split_ifs <;> ring
        · apply Finset.sum_congr rfl; intro xy _; ring

end WassersteinPropagation

/-! ## 6. Observable-Algebra Partition Theorem (Eq. 10) & Cramér–Rao Invariance -/

section ObservableAlgebra

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- A finite unital subalgebra of real-valued observables on `Γ` (closed under `1`, `+`,
scalar multiplication, and pointwise product). -/
structure ObsAlgebra (Γ : Type) where
  carrier : Set (Γ → ℝ)
  one_mem : (fun _ => (1 : ℝ)) ∈ carrier
  add_mem : ∀ {f g}, f ∈ carrier → g ∈ carrier → (fun γ => f γ + g γ) ∈ carrier
  smul_mem : ∀ (c : ℝ) {f}, f ∈ carrier → (fun γ => c * f γ) ∈ carrier
  mul_mem : ∀ {f g}, f ∈ carrier → g ∈ carrier → (fun γ => f γ * g γ) ∈ carrier

omit [Fintype Γ] [DecidableEq Γ] in
/-- Finite sum closure for `ObsAlgebra`. -/
lemma ObsAlgebra.sum_mem {I : Type} (A : ObsAlgebra Γ) (s : Finset I) (f : I → Γ → ℝ)
    (hf : ∀ i ∈ s, f i ∈ A.carrier) :
    (fun γ => ∑ i ∈ s, f i γ) ∈ A.carrier := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : Γ => (0 : ℝ)) ∈ A.carrier := by
      simpa using A.smul_mem 0 A.one_mem
    simpa using h0
  | insert a s ha ih =>
    have hfa : f a ∈ A.carrier := hf a (Finset.mem_insert_self a s)
    have hfs : (fun γ => ∑ i ∈ s, f i γ) ∈ A.carrier :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum := A.add_mem hfa hfs
    have heq : (fun γ => ∑ i ∈ insert a s, f i γ) = (fun γ => f a γ + ∑ i ∈ s, f i γ) := by
      funext γ; exact Finset.sum_insert ha
    rwa [heq]

/-- Equivalence relation induced by an observable algebra: `γ ~_A γ' ↔ ∀ f ∈ A, f γ = f γ'`. -/
def obsEquiv (A : ObsAlgebra Γ) (x y : Γ) : Prop :=
  ∀ f ∈ A.carrier, f x = f y

/-- Indicator function `1_{[c]}` of the `obsEquiv A`-class containing `c`. -/
noncomputable def classInd (A : ObsAlgebra Γ) (c : Γ) : Γ → ℝ := by
  classical exact fun γ => if obsEquiv A c γ then 1 else 0

/-- Cardinality of the `obsEquiv A`-class containing `x`. -/
noncomputable def classCard (A : ObsAlgebra Γ) (x : Γ) : ℕ := by
  classical exact (Finset.univ.filter (fun y => obsEquiv A x y)).card

/-- **Observable-Algebra Partition Theorem (Eq. 10, Grigoletto–Ticozzi 2022):**
For any finite unital observable subalgebra `A ⊆ (Γ → ℝ)`:
1. Every equivalence-class indicator `1_{[c]}` belongs to `A`.
2. `A` equals `{f : Γ → ℝ | f is constant on every obsEquiv-class}` identically.
3. The primitive idempotents `{1_{[c]}}` form an exact MECE partition: idempotent
   (`1_C · 1_C = 1_C`), mutually exclusive (`¬ c ~ d → 1_C · 1_D = 0`), and collectively
   exhaustive (`∑_x (1 / |[x]|) · 1_{[x]} = 1`). -/
theorem observableAlgebraPartitionTheorem (A : ObsAlgebra Γ) :
    (∀ c : Γ, classInd A c ∈ A.carrier) ∧
    (∀ f : Γ → ℝ, f ∈ A.carrier ↔ ∀ x y, obsEquiv A x y → f x = f y) ∧
    (∀ c γ, classInd A c γ * classInd A c γ = classInd A c γ) ∧
    (∀ c d γ, ¬ obsEquiv A c d → classInd A c γ * classInd A d γ = 0) ∧
    (∀ γ, (∑ x : Γ, (1 / (classCard A x : ℝ)) * classInd A x γ) = 1) := by
  classical
  -- Step 1: Every class indicator `classInd A c` belongs to `A` by Finset induction
  have hind_mem : ∀ c : Γ, classInd A c ∈ A.carrier := by
    intro c
    have hfin : ∀ S : Finset Γ, ∃ g ∈ A.carrier,
        (∀ γ, obsEquiv A c γ → g γ = 1) ∧ (∀ γ ∈ S, ¬ obsEquiv A c γ → g γ = 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨fun _ => 1, A.one_mem, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | insert d S' _ ih =>
        obtain ⟨g, hgA, hg1, hg0⟩ := ih
        by_cases hcd : obsEquiv A c d
        · refine ⟨g, hgA, hg1, fun γ hγ hneq => ?_⟩
          rw [Finset.mem_insert] at hγ
          rcases hγ with rfl | hγS
          · exact absurd hcd hneq
          · exact hg0 γ hγS hneq
        · have hsep : ∃ f ∈ A.carrier, f c ≠ f d := by
            by_contra hno
            apply hcd
            intro f hf
            by_contra hne
            exact hno ⟨f, hf, hne⟩
          obtain ⟨f, hfA, hne⟩ := hsep
          have hsub_ne : f c - f d ≠ 0 := sub_ne_zero.mpr hne
          let hfun : Γ → ℝ := fun γ => (1 / (f c - f d)) * (f γ + (- f d) * (1 : ℝ))
          have hhA : hfun ∈ A.carrier :=
            A.smul_mem (1 / (f c - f d)) (A.add_mem hfA (A.smul_mem (- f d) A.one_mem))
          refine ⟨fun γ => g γ * hfun γ, A.mul_mem hgA hhA, ?_, ?_⟩
          · intro γ hcg
            dsimp only
            rw [hg1 γ hcg, one_mul]
            dsimp only [hfun]
            rw [← hcg f hfA]
            have hsimp : f c + (- f d) * 1 = f c - f d := by ring
            rw [hsimp]; field_simp [hsub_ne]
          · intro γ hγ hneq
            rw [Finset.mem_insert] at hγ
            rcases hγ with rfl | hγS
            · dsimp only [hfun]
              have h0 : f γ + (- f γ) * 1 = 0 := by ring
              rw [h0, mul_zero, mul_zero]
            · dsimp only
              rw [hg0 γ hγS hneq, zero_mul]
    obtain ⟨g, hgA, hg1, hg0⟩ := hfin Finset.univ
    have heq : g = classInd A c := by
      funext γ; unfold classInd
      by_cases h : obsEquiv A c γ
      · rw [if_pos h, hg1 γ h]
      · rw [if_neg h, hg0 γ (Finset.mem_univ γ) h]
    rwa [← heq]
  -- Helper: class size is equal on equivalent elements and positive
  have hequiv_symm : ∀ {x y}, obsEquiv A x y → obsEquiv A y x := fun h f hf => (h f hf).symm
  have hequiv_trans : ∀ {x y z}, obsEquiv A x y → obsEquiv A y z → obsEquiv A x z :=
    fun h1 h2 f hf => (h1 f hf).trans (h2 f hf)
  have hcard_eq : ∀ {x y}, obsEquiv A x y → classCard A x = classCard A y := by
    intro x y hxy
    unfold classCard
    congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hequiv_trans (hequiv_symm hxy) h, fun h => hequiv_trans hxy h⟩
  have hcard_pos : ∀ x : Γ, 0 < classCard A x := by
    intro x; unfold classCard
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun _ _ => rfl⟩⟩
  refine ⟨hind_mem, ?_, ?_, ?_, ?_⟩
  · -- Step 2: `f ∈ A ↔ f constant on obsEquiv classes`
    intro f; constructor
    · intro hf x y hxy; exact hxy f hf
    · intro hconst
      have hdecomp : f = fun γ => ∑ x : Γ,
          (f x / (classCard A x : ℝ)) * classInd A x γ := by
        funext γ
        have hterm : ∀ x : Γ,
            (f x / (classCard A x : ℝ)) * classInd A x γ =
            if obsEquiv A γ x then
              f γ / (classCard A γ : ℝ)
            else 0 := by
          intro x; unfold classInd
          by_cases h : obsEquiv A γ x
          · have h' : obsEquiv A x γ := hequiv_symm h
            rw [if_pos h', if_pos h, mul_one, hconst γ x h, hcard_eq h']
          · have h' : ¬ obsEquiv A x γ := fun hx => h (hequiv_symm hx)
            rw [if_neg h', if_neg h, mul_zero]
        simp_rw [hterm]
        have hsum_filt :
            (∑ x : Γ, if obsEquiv A γ x then f γ / (classCard A γ : ℝ) else 0) =
            ((Finset.univ.filter (fun x => obsEquiv A γ x)).card : ℝ) * (f γ / (classCard A γ : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_filt]
        have hcc : ((Finset.univ.filter (fun x => obsEquiv A γ x)).card : ℝ) = (classCard A γ : ℝ) := by
          unfold classCard; congr 1
        rw [hcc]
        have hc_ne : (classCard A γ : ℝ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt (hcard_pos γ)
        field_simp [hc_ne]
      rw [hdecomp]
      exact A.sum_mem Finset.univ
        (fun x γ => (f x / (classCard A x : ℝ)) * classInd A x γ)
        (fun x _ => A.smul_mem _ (hind_mem x))
  · -- Step 3a: idempotence
    intro c γ; unfold classInd; split_ifs <;> norm_num
  · -- Step 3b: mutual exclusivity
    intro c d γ hncd; unfold classInd
    by_cases hc : obsEquiv A c γ
    · have hnd : ¬ obsEquiv A d γ := fun hd => hncd (hequiv_trans hc (hequiv_symm hd))
      simp [hc, hnd]
    · simp [hc]
  · -- Step 3c: collective exhaustiveness (sums to 1)
    intro γ
    have hterm : ∀ x : Γ,
        (1 / (classCard A x : ℝ)) * classInd A x γ =
        if obsEquiv A γ x then 1 / (classCard A γ : ℝ) else 0 := by
      intro x; unfold classInd
      by_cases h : obsEquiv A γ x
      · have h' : obsEquiv A x γ := hequiv_symm h
        rw [if_pos h', if_pos h, mul_one, hcard_eq h']
      · have h' : ¬ obsEquiv A x γ := fun hx => h (hequiv_symm hx)
        rw [if_neg h', if_neg h, mul_zero]
    simp_rw [hterm]
    have hsum_filt :
        (∑ x : Γ, if obsEquiv A γ x then 1 / (classCard A γ : ℝ) else 0) =
        ((Finset.univ.filter (fun x => obsEquiv A γ x)).card : ℝ) * (1 / (classCard A γ : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_filt]
    have hcc : ((Finset.univ.filter (fun x => obsEquiv A γ x)).card : ℝ) = (classCard A γ : ℝ) := by
      unfold classCard; congr 1
    rw [hcc]
    have hc_ne : (classCard A γ : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (hcard_pos γ)
    field_simp [hc_ne]

/-- **Strong Lumpability Descent from Adjoint Update Closure:**
If `A` is closed under the Markov adjoint `T* f γ = ∑ γ', T γ γ' * f γ'`, then transition
probabilities into every equivalence class `D = [d]` are constant across every source class
`C` (`γ₁ ~_A γ₂ → T(γ₁, [d]) = T(γ₂, [d])`). -/
theorem observableAlgebraStrongLumpability (A : ObsAlgebra Γ)
    (T : Γ → Γ → ℝ)
    (hclosed : ∀ f ∈ A.carrier, (fun γ => ∑ γ', T γ γ' * f γ') ∈ A.carrier)
    (γ₁ γ₂ d : Γ) (heq : obsEquiv A γ₁ γ₂) :
    (∑ γ' : Γ, T γ₁ γ' * classInd A d γ') = ∑ γ' : Γ, T γ₂ γ' * classInd A d γ' := by
  have hind : classInd A d ∈ A.carrier := (observableAlgebraPartitionTheorem A).1 d
  have hadj := hclosed (classInd A d) hind
  exact heq _ hadj

omit [DecidableEq Γ] in
/-- **Exact Conditioning Closure in the Observable Algebra:**
For any observable `f ∈ A` and likelihood `ℓ ∈ A`, `ℓ * f ∈ A`. Consequently, any two laws
`P, Q` agreeing on every observable in `A` (same quotient distribution) produce identical
conditioned expectations `E[ℓ · f] / E[ℓ]`. -/
theorem observableAlgebraConditioningClosure (A : ObsAlgebra Γ)
    (f ℓ : Γ → ℝ) (hf : f ∈ A.carrier) (hℓ : ℓ ∈ A.carrier)
    (P Q : Γ → ℝ) (hagree : ∀ g ∈ A.carrier, linExp P g = linExp Q g) :
    linExp P (fun γ => ℓ γ * f γ) / linExp P ℓ =
      linExp Q (fun γ => ℓ γ * f γ) / linExp Q ℓ := by
  have hprod : (fun γ => ℓ γ * f γ) ∈ A.carrier := A.mul_mem hℓ hf
  rw [hagree _ hprod, hagree _ hℓ]

/-- **Cramér–Rao Reparametrization Invariance (Honest Correction of Fisher–Schur Framing):**
Under any invertible reparametrization `θ = θ(η)` with Jacobian `J` (`J * Jinv = 1`), the
transformed Fisher matrix `G_η = Jᵀ G J` has exact inverse `G_η⁻¹ = Jinv Ginv Jinvᵀ`, and
the Cramér–Rao lower bound `(∇_η ψ)ᵀ G_η⁻¹ (∇_η ψ)` for any fixed scalar estimand `ψ` equals
`(∇_θ ψ)ᵀ G_θ⁻¹ (∇_θ ψ)` identically. Thus the Schur-complement inequality measures
nuisance-parameter inflation (unknown vs. known other coordinates), NOT coordinate-basis loss. -/
theorem cramerRaoReparametrizationInvariance {n : ℕ}
    (J Jinv G Ginv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (hJJ : J * Jinv = 1) (hJJ' : Jinv * J = 1)
    (hGG : G * Ginv = 1) (hGG' : Ginv * G = 1) :
    let G_eta := J.transpose * G * J
    let G_eta_inv := Jinv * Ginv * Jinv.transpose
    let g_eta := J.transpose.mulVec g
    (G_eta * G_eta_inv = 1 ∧ G_eta_inv * G_eta = 1) ∧
    dotProduct g_eta (G_eta_inv.mulVec g_eta) = dotProduct g (Ginv.mulVec g) := by
  intro G_eta G_eta_inv g_eta
  have hJt : Jinv.transpose * J.transpose = 1 := by
    rw [← Matrix.transpose_mul, hJJ, Matrix.transpose_one]
  have hJt' : J.transpose * Jinv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hJJ', Matrix.transpose_one]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [G_eta, G_eta_inv]
    calc (J.transpose * G * J) * (Jinv * Ginv * Jinv.transpose)
        = J.transpose * G * (J * Jinv) * Ginv * Jinv.transpose := by simp only [Matrix.mul_assoc]
      _ = J.transpose * (G * Ginv) * Jinv.transpose := by rw [hJJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = J.transpose * Jinv.transpose := by rw [hGG, Matrix.mul_one]
      _ = 1 := hJt'
  · dsimp only [G_eta, G_eta_inv]
    calc (Jinv * Ginv * Jinv.transpose) * (J.transpose * G * J)
        = Jinv * Ginv * (Jinv.transpose * J.transpose) * G * J := by simp only [Matrix.mul_assoc]
      _ = Jinv * (Ginv * G) * J := by rw [hJt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Jinv * J := by rw [hGG', Matrix.mul_one]
      _ = 1 := hJJ'
  · dsimp only [G_eta_inv, g_eta]
    rw [Matrix.mulVec_mulVec]
    have hmid : Jinv * Ginv * Jinv.transpose * J.transpose = Jinv * Ginv := by
      calc Jinv * Ginv * Jinv.transpose * J.transpose
          = Jinv * Ginv * (Jinv.transpose * J.transpose) := by simp only [Matrix.mul_assoc]
        _ = Jinv * Ginv := by rw [hJt, Matrix.mul_one]
    rw [hmid]
    have hvt : J.transpose.mulVec g = Matrix.vecMul g J := by
      ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    rw [hvt, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hJJ,
        Matrix.one_mul]

end ObservableAlgebra

/-! ## 7. Revision Decomposition (Eq. 11) & Reevaluation Without Recompilation -/

section RevisionDecomposition

variable {Γ O : Type} [Fintype Γ] [Fintype O] [DecidableEq O]

/-- **Exact Revision Decomposition (Eq. 11):**
Separates belief revision (`P → P'`) from semantic/evaluator revision (`F → F'`):
1. Pointwise signed-measure identity:
   `(F'_# P' - F_# P)(o) = (F'_# P' - F'_# P)(o) + (F'_# P - F_# P)(o)`.
2. Exact TV bound:
   `TV(F'_# P', F_# P) ≤ TV(F'_# P', F'_# P) + P(F' ≠ F) ≤ TV(P', P) + P(F' ≠ F)`. -/
theorem revisionDecompositionEq11 (P P' : Γ → ℝ) (hP_nn : ∀ γ, 0 ≤ P γ) (F F' : Γ → O) :
    (∀ o : O, push F' P' o - push F P o =
      (push F' P' o - push F' P o) + (push F' P o - push F P o)) ∧
    tvDist (push F' P') (push F P) ≤
      tvDist (push F' P') (push F' P) + eventProb P (fun γ => F' γ ≠ F γ) ∧
    tvDist (push F' P') (push F P) ≤
      tvDist P' P + eventProb P (fun γ => F' γ ≠ F γ) := by
  classical
  have hdis : tvDist (push F' P) (push F P) ≤ eventProb P (fun γ => F' γ ≠ F γ) := by
    let M : Γ → Bool := fun γ => decide (F' γ ≠ F γ)
    have hloc : ∀ γ, M γ = false → F' γ = F γ := fun γ h => by
      by_contra hne
      have ht : M γ = true := by simp [M, hne]
      rw [h] at ht; exact Bool.noConfusion ht
    have h := semanticLocalityTVBound P hP_nn F' F M hloc
    have hM_eq : eventProb P (fun γ => M γ = true) = eventProb P (fun γ => F' γ ≠ F γ) := by
      unfold eventProb; apply Finset.sum_congr rfl; intro γ _
      dsimp only [M]; by_cases hne : F' γ ≠ F γ <;> simp [hne]
    rwa [hM_eq] at h
  have htri := tvDist_triangle (push F' P') (push F' P) (push F P)
  have hcon := pushforwardTVContraction F' P' P
  exact ⟨fun o => by ring, by linarith, by linarith⟩

/-- **Reevaluation Without Recompilation Witness:**
When `C₁ = C₂` under joint prior `P` (`1/2` on `(F, F)` and `(T, T)`) and evaluator
`F(C₁, C₂) = C₂` never syntactically reads `C₁`, observing `C₁ = true` updates `P` to
`P' = δ_{(T, T)}` while leaving the compiled evaluator completely unchanged (`F' = F`), yet
shifts the answer distribution by exact `TV = 1/2`. -/
theorem reevaluationWithoutRecompilation :
    let F : Bool × Bool → Bool := fun c => c.2
    let P : Bool × Bool → ℝ := fun c => if c.1 = c.2 then 1 / 2 else 0
    let P' : Bool × Bool → ℝ := fun c => if c = (true, true) then 1 else 0
    (∀ c₁ c₂, F (c₁, c₂) = F (false, c₂)) ∧
    eventProb P (fun c => F c ≠ F c) = 0 ∧
    tvDist (push F P') (push F P) = 1 / 2 := by
  intro F P P'
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · unfold eventProb; simp
  · unfold tvDist push
    simp only [F, P, P', Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
               Prod.mk.injEq, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]
    norm_num [abs_of_nonneg]

end RevisionDecomposition

end S1

