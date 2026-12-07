import S1.WorkspaceDynamics

/-!
# Cumulative Workspace Algebra: Graph Publication, Self-Adjusting Read Traces, Interaction Detection, Nonconvex Separator Stopping, and Unnormalized Posterior Certification (Eqs. 1–9)

This module closes the realization contract for cumulative, multi-question semantic workspaces
where Question 1 publishes reusable work for unseen Question 2 without promoting assumptions to
facts or collapsing joint laws:

1. **Graph Publication & Guarded Public Transfer (Eqs. 1–3) + Partial Domain Gluing:**
   - `graphPublicationPreservesLaws` (Eqs. 1 & 2): extending `(Γ, K)` by the graph
     `j_f(γ) = (γ, f(γ))` satisfies `π_# (j_f)_# P = P` and `g_# (j_f)_# P = (g ∘ j_f)_# P` for
     EVERY law `P ∈ K` (convex or nonconvex) and EVERY nonlinear consumer `g`.
   - `supportReconstructLosesCredalStructure`: sharp proof that reconstructing `Δ(Γ)` from
     support `Γ` alone collapses a fair bit `P_fair` and the nonconvex disjunction `{δ_F, δ_T}`
     into the same simplex, proving the workspace must retain `(Γ, K)` directly.
   - `guardedPublicTransferGalois` (Eq. 3): `C_y = {z ∈ range π_Z | π_Z⁻¹(z) ⊆ E_y}` is the
     exact largest public guard certifying `y` from a guarded derivation without leaking
     Question 1's private premise.
   - `partialDerivationsSheafGluing`: partial derivations `{f_i : U_i → Y}` glue into a single
     function on `⋃_i U_i` iff they agree on all pairwise overlaps `U_i ∩ U_j`.

2. **Self-Adjusting Read-Trace Certificates (Eq. 4), Incremental Signed-Measure Repair (Eqs. 5–6),
   & Rediscovery-Safe Catala Keying:**
   - `readTraceCertificateSound` (Eq. 4): for any terminating decision-tree evaluator `e` with
     data-dependent reads, if every `(accessor, reply)` pair in the recorded trace `τ` still holds
     in `c'`, then `runTrace e c' = (v, τ)` identically.
   - `emptyGovernanceReadDetectsNewRule`: recording the governance accessor `(gov, [])` detects
     newly applicable amendments that storing only returned rule IDs misses.
   - `incrementalSignedMeasureRepair` (Eqs. 5 & 6): exact distributional repair
     `(F₁)_# P = (F₀)_# P - (F₀)_# (P|_B) + (F₁)_# (P|_B)` and moving-belief decomposition
     `(F₁)_# P₁ - (F₀)_# P₀ = (F₀)_# (P₁ - P₀) + (F₁)_# (P₁|_B) - (F₀)_# (P₁|_B)`.
   - `catalaKeyedRediscoveryIdempotent`: deduplicating active exceptions by firing key
     `(ruleOcc, version, binding)` makes rediscovery idempotent while preserving `normMerge`
     conflict between distinct firing keys with equal values.

3. **Interaction Detection (Eq. 7), Nonconvex Separator Stopping (Eq. 8), & Dilation vs.
   Unnormalized Likelihood–Utility Certification (Eq. 9):**
   - `additiveReadoutIffInteractionFree` (Eq. 7): for positive-support local laws `(μ, ν)`,
     `E_κ[g]` is invariant across all couplings `κ ∈ Π(μ, ν)` iff `g(a, b) = u(a) + v(b)`
     (proved constructively via `2 × 2` rectangle mass shifts).
   - `sumDeterminedEqualityUndetermined`: on two fair bits, `E[a + b] = 1` is invariant across all
     couplings while `P(a = b)` ranges across `[0, 1]`.
   - `nonconvexSeparatorGluingAndStopping` (Eq. 8): admissible right-side laws are exactly
     `{ν ∈ K_R | ν↓S ∈ K_L↓S}` for arbitrary (possibly nonconvex) `K_L, K_R`; invariance of
     `K_L↓S` stops propagation across separator `S` identically.
   - `seidenfeldWassermanDilationWitness` & `unnormalizedLikelihoodUtilityCert` (Eq. 9): finite
     dilation on two fair bits (`{1/2}` dilating to `[0, 1]` upon conditioning on `X = true`),
     exact linear certification `E_{P^ℓ}[d_ab] ≥ m ↔ E_P[ℓ (d_ab - m)] ≥ 0`, and convex-hull
     invariance of that linear check.
-/

namespace S1

/-! ## 1. Graph Publication (Eqs. 1–2), Guarded Public Transfer (Eq. 3), & Sheaf Gluing -/

section GraphPublication

variable {Γ Y O Z : Type}

/-- Graph embedding `j_f(γ) = (γ, f(γ))` publishing a derived typed quantity `f : Γ → Y`
without mutating existing coordinates or turning the derivation into independent evidence. -/
def graphExtend (f : Γ → Y) (γ : Γ) : Γ × Y := (γ, f γ)

/-- **Graph Publication Preserves Joint Laws & Inline Consumer Semantics (Eqs. 1 & 2):**
For any finite `Γ, Y, O`, derived map `f : Γ → Y`, joint law `P : Γ → ℝ`, and consumer
`g : Γ × Y → O`:
1. `(Eq. 1)` Projecting `(j_f)_# P` back onto `Γ` recovers `P` identically (`π_# (j_f)_# P = P`).
2. `(Eq. 2)` Evaluating `g` on `(j_f)_# P` equals evaluating `γ ↦ g(γ, f(γ))` directly on `P`.
Holds pointwise for EVERY `P ∈ K` (convex or nonconvex, nonlinear consumers, correlated sources). -/
theorem graphPublicationPreservesLaws [Fintype Γ] [Fintype Y] [Fintype O]
    [DecidableEq Γ] [DecidableEq Y] [DecidableEq O]
    (f : Γ → Y) (P : Γ → ℝ) (g : Γ × Y → O) :
    push Prod.fst (push (graphExtend f) P) = P ∧
    push g (push (graphExtend f) P) = push (fun γ => g (γ, f γ)) P := by
  have hpush_comp : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq B] [DecidableEq C] (h₁ : A → B) (h₂ : B → C) (Q : A → ℝ),
      push h₂ (push h₁ Q) = push (h₂ ∘ h₁) Q := by
    intro A B C _ _ _ _ _ h₁ h₂ Q
    funext c
    unfold push
    have h1 : ∀ b : B,
        (if h₂ b = c then ∑ a : A, if h₁ a = b then Q a else 0 else 0) =
        ∑ a : A, if h₂ b = c ∧ h₁ a = b then Q a else 0 := fun b => by
      by_cases hb : h₂ b = c <;> simp [hb]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    have h2 : ∀ b : B, (if h₂ b = c ∧ h₁ a = b then Q a else 0) =
        if b = h₁ a then (if h₂ (h₁ a) = c then Q a else 0) else 0 := fun b => by
      by_cases hb : b = h₁ a
      · subst hb; simp
      · have hne : h₁ a ≠ b := Ne.symm hb; simp [hb, hne]
    simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte, Function.comp_apply]
  constructor
  · rw [hpush_comp (graphExtend f) Prod.fst P]
    funext γ
    unfold push graphExtend
    have hswap : ∀ γ' : Γ, (if γ' = γ then P γ' else 0) = if γ' = γ then P γ else 0 := fun γ' => by
      by_cases h : γ' = γ <;> simp [h]
    simp_rw [Function.comp_apply]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · exact hpush_comp (graphExtend f) g P

/-- **Support Reconstruction Loses Both Precise Probabilities and Nonconvex Disjunctions:**
On `Bool`, the fair bit `{P_fair}` and the nonconvex disjunction `{δ_false, δ_true}` both have
union of supports equal to `Set.univ`, so reconstructing `Δ(Γ)` from support `Γ` collapses both
distinct credal families into the same full simplex (losing `P_fair`'s exact probability and
`{δ_false, δ_true}`'s nonconvexity). The workspace must therefore retain `(Γ, K)` directly. -/
theorem supportReconstructLosesCredalStructure :
    let P_fair : Bool → ℝ := fun _ => 1 / 2
    let δ_F : Bool → ℝ := fun b => if b = false then 1 else 0
    let δ_T : Bool → ℝ := fun b => if b = true then 1 else 0
    let K_fair : Set (Bool → ℝ) := {P_fair}
    let K_disj : Set (Bool → ℝ) := {δ_F, δ_T}
    let unionSupp (K : Set (Bool → ℝ)) : Set Bool := {b | ∃ P ∈ K, 0 < P b}
    unionSupp K_fair = Set.univ ∧
    unionSupp K_disj = Set.univ ∧
    K_fair ≠ K_disj := by
  intro P_fair δ_F δ_T K_fair K_disj unionSupp
  refine ⟨?_, ?_, ?_⟩
  · ext b; simp [unionSupp, K_fair, P_fair]
  · ext b; cases b
    · simp only [unionSupp, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨δ_F, Or.inl rfl, by simp [δ_F]⟩
    · simp only [unionSupp, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨δ_T, Or.inr rfl, by simp [δ_T]⟩
  · intro heq
    have hmem : P_fair ∈ K_disj := heq ▸ Set.mem_singleton P_fair
    rcases hmem with h1 | h2
    · have := congrFun h1 false; simp [P_fair, δ_F] at this
    · have := congrFun h2 false; simp [P_fair, δ_T] at this

/-- **Guarded Public Transfer Galois Adjunction (Eq. 3):**
Given a guarded partial derivation `f : Γ → Option Y` (`some y` on its justified domain `U`,
`none` outside `U` without eliminating worlds outside `U`) and a public projection `πZ : Γ → Z`,
define the largest public certifying region:
`C_y = {z ∈ range πZ | ∀ γ, πZ γ = z → f γ = some y}`.
Then for EVERY proposed public guard `B ⊆ range πZ`:
`(∀ γ, πZ γ ∈ B → f γ = some y) ↔ B ⊆ C_y`. -/
theorem guardedPublicTransferGalois (f : Γ → Option Y) (πZ : Γ → Z) (y : Y)
    (B : Set Z) (hB : B ⊆ Set.range πZ) :
    let C_y : Set Z := {z | z ∈ Set.range πZ ∧ ∀ γ, πZ γ = z → f γ = some y}
    (∀ γ, πZ γ ∈ B → f γ = some y) ↔ B ⊆ C_y := by
  intro C_y
  constructor
  · intro hcert z hzB
    exact ⟨hB hzB, fun γ hγ => hcert γ (hγ.symm ▸ hzB)⟩
  · intro hsub γ hγB
    exact (hsub hγB).2 γ rfl

/-- **Sheaf Gluing Law for Cumulative Partial Derivations:**
A family of partial derivations `f : I → Γ → Option Y` combines into a single well-defined
function on the union domain `⋃_i dom(f_i)` **if and only if** all derivations agree on every
pairwise overlap `dom(f_i) ∩ dom(f_j)`. -/
theorem partialDerivationsSheafGluing {I : Type} (f : I → Γ → Option Y) :
    (∃ F : Γ → Option Y,
      (∀ γ, (F γ).isSome ↔ ∃ i, (f i γ).isSome) ∧
      (∀ i γ y, f i γ = some y → F γ = some y)) ↔
    (∀ i j γ y₁ y₂, f i γ = some y₁ → f j γ = some y₂ → y₁ = y₂) := by
  classical
  constructor
  · rintro ⟨F, _, hcompat⟩ i j γ y₁ y₂ h1 h2
    have e1 := hcompat i γ y₁ h1
    have e2 := hcompat j γ y₂ h2
    rw [e1] at e2
    exact Option.some.inj e2
  · intro hoverlap
    let F : Γ → Option Y := fun γ =>
      if h : ∃ i, (f i γ).isSome then f (Classical.choose h) γ else none
    refine ⟨F, ?_, ?_⟩
    · intro γ
      dsimp only [F]
      by_cases h : ∃ i, (f i γ).isSome
      · simp only [h, ↓reduceDIte, iff_true]
        exact Classical.choose_spec h
      · simp [h]
    · intro i γ y hfi
      have hex : ∃ k, (f k γ).isSome := ⟨i, by simp [hfi]⟩
      dsimp only [F]
      rw [dif_pos hex]
      have hspec : (f (Classical.choose hex) γ).isSome = true := Classical.choose_spec hex
      cases hch : f (Classical.choose hex) γ with
      | none => simp [hch] at hspec
      | some y' =>
        have heq := hoverlap (Classical.choose hex) i γ y' y hch hfi
        rw [heq]

end GraphPublication

/-! ## 2. Self-Adjusting Read-Trace Certificate (Eq. 4), Incremental Repair (Eqs. 5–6), & Keyed Catala -/

section ReadTraceAndRepair

/-- Terminating decision-tree evaluator with data-dependent workspace reads:
either returns a value `ret v`, or queries a typed accessor `a : Acc` and branches on the
reply `r : Resp` to choose the remaining computation. -/
inductive EvalTree (Acc Resp Val : Type) : Type
  | ret (v : Val)
  | read (a : Acc) (cont : Resp → EvalTree Acc Resp Val)

/-- Execute an `EvalTree` against context `c` using accessor interpreter `readAcc`, recording the
exact dynamic `(accessor, reply)` read trace `τ`. -/
def runTrace {Acc Resp Val Ctx : Type} (readAcc : Acc → Ctx → Resp) :
    EvalTree Acc Resp Val → Ctx → Val × List (Acc × Resp)
  | .ret v, _ => (v, [])
  | .read a cont, c =>
    let r := readAcc a c
    let res := runTrace readAcc (cont r) c
    (res.1, (a, r) :: res.2)

/-- **Self-Adjusting Read-Trace Certificate Theorem (Eq. 4):**
For EVERY terminating evaluator `e` (including arbitrary branching and data-dependent reads)
and EVERY pair of contexts `c, c'`:
if every `(accessor, reply)` recorded in `(runTrace readAcc e c).2` still returns the same
reply in `c'`, then `runTrace readAcc e c' = runTrace readAcc e c` identically. -/
theorem readTraceCertificateSound {Acc Resp Val Ctx : Type}
    (readAcc : Acc → Ctx → Resp) (e : EvalTree Acc Resp Val) (c c' : Ctx) :
    (∀ ar ∈ (runTrace readAcc e c).2, readAcc ar.1 c' = ar.2) →
    runTrace readAcc e c' = runTrace readAcc e c := by
  induction e with
  | ret v => intro _; rfl
  | read a cont ih =>
    intro hvalid
    have ha : readAcc a c' = readAcc a c := hvalid (a, readAcc a c) (List.mem_cons_self ..)
    have hrest : ∀ ar ∈ (runTrace readAcc (cont (readAcc a c)) c).2, readAcc ar.1 c' = ar.2 :=
      fun ar har => hvalid ar (List.mem_cons_of_mem _ har)
    have hrec := ih (readAcc a c) hrest
    simp only [runTrace, ha, hrec]

/-- **Why Empty Governance Lookups Must Be Recorded as Accessor Reads:**
Suppose `c` has no applicable exception (`gov c = []`, returning `true`) and an amendment `c'`
adds an applicable exception (`gov c' = [()]`, returning `false`):
1. Storing only the returned rule IDs (`[]`) vacuously validates `c'` while preserving the WRONG
   answer (`true ≠ false`).
2. Recording the governance accessor read `((), [])` in the trace strictly detects `gov c' ≠ []`. -/
theorem emptyGovernanceReadDetectsNewRule :
    let gov : Bool → List Unit := fun amended => if amended then [()] else []
    let evalGov : EvalTree Unit (List Unit) Bool :=
      .read () (fun rules => .ret rules.isEmpty)
    (runTrace (fun _ b => gov b) evalGov false = (true, [((), [])])) ∧
    (runTrace (fun _ b => gov b) evalGov true = (false, [((), [()])])) ∧
    (∀ r ∈ gov false, r ∈ gov true) ∧
    (gov true ≠ gov false) := by
  intro gov evalGov
  refine ⟨rfl, rfl, fun _ h => by simp [gov] at h, by simp [gov]⟩

/-- Unnormalized restriction `P|_B` of a law `P` to event `B : Γ → Prop`. -/
noncomputable def restrictLaw {Γ : Type} (P : Γ → ℝ) (B : Γ → Prop) (γ : Γ) : ℝ := by
  classical exact if B γ then P γ else 0

/-- **Exact Incremental Signed-Measure Revision Identities (Eqs. 5 & 6):**
Whenever event `B : Γ → Prop` covers every completion where `F₀` and `F₁` disagree
(`∀ γ, ¬ B γ → F₀ γ = F₁ γ`, e.g. from Eq. 4 the event that some read in the old trace changed):
1. `(Eq. 5)` Fixed belief `P`:
   `push F₁ P o = push F₀ P o - push F₀ (P|_B) o + push F₁ (P|_B) o`.
2. `(Eq. 6)` Moving belief `P₀ → P₁` and moving evaluator `F₀ → F₁`:
   `push F₁ P₁ o - push F₀ P₀ o = (push F₀ P₁ o - push F₀ P₀ o) + (push F₁ (P₁|_B) o - push F₀ (P₁|_B) o)`. -/
theorem incrementalSignedMeasureRepair {Γ O : Type} [Fintype Γ] [DecidableEq O]
    (P₀ P₁ : Γ → ℝ) (F₀ F₁ : Γ → O) (B : Γ → Prop)
    (hcover : ∀ γ, ¬ B γ → F₀ γ = F₁ γ) (o : O) :
    (push F₁ P₁ o =
      push F₀ P₁ o - push F₀ (restrictLaw P₁ B) o + push F₁ (restrictLaw P₁ B) o) ∧
    (push F₁ P₁ o - push F₀ P₀ o =
      (push F₀ P₁ o - push F₀ P₀ o) +
      (push F₁ (restrictLaw P₁ B) o - push F₀ (restrictLaw P₁ B) o)) := by
  classical
  have hEq5 : push F₁ P₁ o =
      push F₀ P₁ o - push F₀ (restrictLaw P₁ B) o + push F₁ (restrictLaw P₁ B) o := by
    unfold push restrictLaw
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro γ _
    by_cases hB : B γ
    · simp only [hB, ↓reduceIte]; ring
    · have hFeq : F₀ γ = F₁ γ := hcover γ hB
      simp only [hB, ↓reduceIte, hFeq, ite_self]; ring
  exact ⟨hEq5, by linarith⟩

/-- Deduplicate discovered exception firings by firing identity key `(Key)` before folding with
`normMerge`: repeated discoveries of the *same* key merge idempotently (keeping one firing),
while distinct active keys trigger `normMerge` conflict even on equal values. -/
def dedupByKey {Key V : Type} [DecidableEq Key] : List (Key × V) → List (Key × V)
  | [] => []
  | (k, v) :: rest =>
    let rest' := dedupByKey rest
    if rest'.any (fun p => decide (p.1 = k)) then rest' else (k, v) :: rest'

def keyedNormEval {Key V : Type} [DecidableEq Key] (firings : List (Key × V)) : FlatInfo V :=
  (dedupByKey firings).foldr (fun p acc => normMerge (.val p.2) acc) .unknown

/-- **Rediscovery Idempotence vs. Distinct-Firing Catala Conflict:**
1. Discovering the *same* exception key `k₁` twice via two acquisition paths evaluates to `.val v`
   (rediscovery is idempotent).
2. Discovering two *distinct* active exception keys `k₁ ≠ k₂` with the *same* value `v` evaluates
   to `.conflict` (preserving Catala's non-idempotent dual-exception conflict). -/
theorem catalaKeyedRediscoveryIdempotent {Key V : Type} [DecidableEq Key]
    (k₁ k₂ : Key) (hne : k₁ ≠ k₂) (v : V) :
    keyedNormEval [(k₁, v), (k₁, v)] = .val v ∧
    keyedNormEval [(k₁, v), (k₂, v)] = .conflict := by
  constructor
  · simp [keyedNormEval, dedupByKey, normMerge]
  · simp [keyedNormEval, dedupByKey, hne.symm, normMerge]

end ReadTraceAndRepair

/-! ## 3. Interaction Detection (Eq. 7), Nonconvex Separator Stopping (Eq. 8), & Dilation / Eq. (9) -/

section InteractionSeparatorDilation

/-- **Additive Separation / `2 × 2` Rectangle Interaction Criterion (Eq. 7):**
Given fixed strictly-positive local marginals `μ : A → ℝ` (`∑ μ = 1`) and `ν : B → ℝ` (`∑ ν = 1`),
the expectation `E_κ[g]` of a cross-scope readout `g : A × B → ℝ` is uniquely determined across
ALL compatible couplings `κ ∈ Π(μ, ν)` **if and only if** `g` decomposes additively as
`g(a, b) = u(a) + v(b)` (zero cross-scope interaction). -/
theorem additiveReadoutIffInteractionFree {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : A → ℝ) (ν : B → ℝ)
    (hμ_pos : ∀ a, 0 < μ a) (hμ_sum : ∑ a, μ a = 1)
    (hν_pos : ∀ b, 0 < ν b) (hν_sum : ∑ b, ν b = 1)
    (g : A × B → ℝ) :
    (∀ κ : A × B → ℝ, (∀ ab, 0 ≤ κ ab) →
      (∀ a, margLeft κ a = μ a) → (∀ b, margRight κ b = ν b) →
      (∑ ab : A × B, κ ab * g ab) = ∑ ab : A × B, (μ ab.1 * ν ab.2) * g ab) ↔
    (∃ (u : A → ℝ) (v : B → ℝ), ∀ a b, g (a, b) = u a + v b) := by
  constructor
  · intro hinv
    by_cases hA : Nonempty A
    · by_cases hB : Nonempty B
      · obtain ⟨a₀⟩ := hA
        obtain ⟨b₀⟩ := hB
        refine ⟨fun a => g (a, b₀), fun b => g (a₀, b) - g (a₀, b₀), fun a b => ?_⟩
        by_cases ha : a = a₀
        · subst ha; ring
        · by_cases hb : b = b₀
          · subst hb; ring
          · -- Construct 2×2 rectangle coupling perturbation around (a₀, b₀), (a, b)
            let ε : ℝ := min (μ a * ν b₀) (μ a₀ * ν b)
            have hε_pos : 0 < ε := lt_min (mul_pos (hμ_pos a) (hν_pos b₀))
              (mul_pos (hμ_pos a₀) (hν_pos b))
            let δ : A × B → ℝ := fun ab =>
              (if ab = (a, b) then ε else 0) +
              (if ab = (a₀, b₀) then ε else 0) -
              (if ab = (a, b₀) then ε else 0) -
              (if ab = (a₀, b) then ε else 0)
            let κ : A × B → ℝ := fun ab => μ ab.1 * ν ab.2 + δ ab
            have hκ_nn : ∀ ab, 0 ≤ κ ab := by
              intro ⟨x, y⟩
              dsimp only [κ, δ]
              have hprod : 0 < μ x * ν y := mul_pos (hμ_pos x) (hν_pos y)
              by_cases h1 : (x, y) = (a, b₀)
              · rcases Prod.mk.inj h1 with ⟨hx, hy⟩
                rw [hx, hy]
                have hne1 : (a, b₀) ≠ (a, b) := fun h => hb (Prod.mk.inj h).2.symm
                have hne2 : (a, b₀) ≠ (a₀, b₀) := fun h => ha (Prod.mk.inj h).1
                have hne3 : (a, b₀) ≠ (a₀, b) := fun h => ha (Prod.mk.inj h).1
                simp only [hne1, hne2, hne3, ↓reduceIte]
                have hle : ε ≤ μ a * ν b₀ := min_le_left _ _
                linarith
              · by_cases h2 : (x, y) = (a₀, b)
                · rcases Prod.mk.inj h2 with ⟨hx, hy⟩
                  rw [hx, hy]
                  have hne1 : (a₀, b) ≠ (a, b) := fun h => ha (Prod.mk.inj h).1.symm
                  have hne2 : (a₀, b) ≠ (a₀, b₀) := fun h => hb (Prod.mk.inj h).2
                  have hne3 : (a₀, b) ≠ (a, b₀) := fun h => ha (Prod.mk.inj h).1.symm
                  simp only [hne1, hne2, hne3, ↓reduceIte]
                  have hle : ε ≤ μ a₀ * ν b := min_le_right _ _
                  linarith
                · simp only [h1, h2, ↓reduceIte, sub_zero]
                  have ht1 : 0 ≤ if (x, y) = (a, b) then ε else 0 := by
                    split_ifs <;> linarith
                  have ht2 : 0 ≤ if (x, y) = (a₀, b₀) then ε else 0 := by
                    split_ifs <;> linarith
                  linarith
            have hmL : ∀ x, margLeft κ x = μ x := by
              intro x
              unfold margLeft; dsimp only [κ]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hν_sum, mul_one]
              have hδ0 : ∑ y : B, δ (x, y) = 0 := by
                dsimp only [δ]
                simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                have hpt : ∀ (p : A) (q : B),
                    (∑ y : B, if (x, y) = (p, q) then ε else 0) = if x = p then ε else 0 := by
                  intro p q
                  by_cases hxp : x = p
                  · subst hxp
                    have heq : ∀ y : B, (if (x, y) = (x, q) then ε else 0) = if y = q then ε else 0 :=
                      fun y => by by_cases hy : y = q <;> simp [hy]
                    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ]
                  · simp [hxp]
                rw [hpt a b, hpt a₀ b₀, hpt a b₀, hpt a₀ b]; ring
              linarith
            have hmR : ∀ y, margRight κ y = ν y := by
              intro y
              unfold margRight; dsimp only [κ]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
              have hδ0 : ∑ x : A, δ (x, y) = 0 := by
                dsimp only [δ]
                simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                have hpt : ∀ (p : A) (q : B),
                    (∑ x : A, if (x, y) = (p, q) then ε else 0) = if y = q then ε else 0 := by
                  intro p q
                  by_cases hyq : y = q
                  · subst hyq
                    have heq : ∀ x : A, (if (x, y) = (p, y) then ε else 0) = if x = p then ε else 0 :=
                      fun x => by by_cases hx : x = p <;> simp [hx]
                    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ]
                  · simp [hyq]
                rw [hpt a b, hpt a₀ b₀, hpt a b₀, hpt a₀ b]; ring
              linarith
            have heq_exp := hinv κ hκ_nn hmL hmR
            have hdiff : (∑ ab : A × B, δ ab * g ab) = 0 := by
              have hadd : (∑ ab : A × B, κ ab * g ab) =
                  (∑ ab : A × B, (μ ab.1 * ν ab.2) * g ab) + ∑ ab : A × B, δ ab * g ab := by
                dsimp only [κ]; simp_rw [add_mul, Finset.sum_add_distrib]
              linarith
            have hrect : (∑ ab : A × B, δ ab * g ab) =
                ε * (g (a, b) + g (a₀, b₀) - g (a, b₀) - g (a₀, b)) := by
              dsimp only [δ]
              have hsp : ∀ ab : A × B,
                  ((if ab = (a, b) then ε else 0) + (if ab = (a₀, b₀) then ε else 0) -
                   (if ab = (a, b₀) then ε else 0) - (if ab = (a₀, b) then ε else 0)) * g ab =
                  (if ab = (a, b) then ε * g (a, b) else 0) +
                  (if ab = (a₀, b₀) then ε * g (a₀, b₀) else 0) -
                  (if ab = (a, b₀) then ε * g (a, b₀) else 0) -
                  (if ab = (a₀, b) then ε * g (a₀, b) else 0) := by
                intro ab
                have hm : ∀ p : A × B, (if ab = p then ε else 0) * g ab =
                    if ab = p then ε * g p else 0 := fun p => by
                  split_ifs with hp
                  · rw [hp]
                  · ring
                rw [sub_mul, sub_mul, add_mul, hm, hm, hm, hm]
              simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                       Finset.sum_ite_eq', Finset.mem_univ]
              simp only [↓reduceIte]; ring
            rw [hrect] at hdiff
            have hzero : g (a, b) + g (a₀, b₀) - g (a, b₀) - g (a₀, b) = 0 :=
              (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hε_pos)
            dsimp only
            linarith
      · refine ⟨fun _ => 0, fun b => (hB ⟨b⟩).elim, fun _ b => (hB ⟨b⟩).elim⟩
    · refine ⟨fun a => (hA ⟨a⟩).elim, fun _ => 0, fun a _ => (hA ⟨a⟩).elim⟩
  · rintro ⟨u, v, hdecomp⟩ κ _ hmL hmR
    have hcalc : ∀ (Q : A × B → ℝ), (∀ a, margLeft Q a = μ a) → (∀ b, margRight Q b = ν b) →
        (∑ ab : A × B, Q ab * g ab) = (∑ a, μ a * u a) + ∑ b, ν b * v b := by
      intro Q hL hR
      have h1 : (∑ ab : A × B, Q ab * g ab) =
          (∑ ab : A × B, Q ab * u ab.1) + ∑ ab : A × B, Q ab * v ab.2 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ⟨a, b⟩ _
        rw [hdecomp a b, mul_add]
      rw [h1]
      have hA : (∑ ab : A × B, Q ab * u ab.1) = ∑ a, μ a * u a := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        dsimp only; rw [← Finset.sum_mul, ← hL a]; rfl
      have hB : (∑ ab : A × B, Q ab * v ab.2) = ∑ b, ν b * v b := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        dsimp only; rw [← Finset.sum_mul, ← hR b]; rfl
      rw [hA, hB]
    have hP_L : ∀ a, margLeft (fun ab => μ ab.1 * ν ab.2) a = μ a := fun a => by
      simp only [margLeft, ← Finset.mul_sum, hν_sum, mul_one]
    have hP_R : ∀ b, margRight (fun ab => μ ab.1 * ν ab.2) b = ν b := fun b => by
      simp only [margRight, ← Finset.sum_mul, hμ_sum, one_mul]
    rw [hcalc κ hmL hmR, hcalc (fun ab => μ ab.1 * ν ab.2) hP_L hP_R]

/-- **Concrete Sum-vs-Equality Separation:**
On two fair bits `(A, B)`, `E[a + b] = 1` is invariant across all couplings (additive readout),
whereas `P(a = b)` is non-additive and spans the entire interval `[0, 1]` (attained by
countermonotonic vs. comonotonic couplings). -/
theorem sumDeterminedEqualityUndetermined :
    let val : Bool → ℝ := fun b => if b then 1 else 0
    let Jco : Bool × Bool → ℝ := fun ab => if ab.1 = ab.2 then 1 / 2 else 0
    let Janti : Bool × Bool → ℝ := fun ab => if ab.1 ≠ ab.2 then 1 / 2 else 0
    (∀ κ : Bool × Bool → ℝ, (∀ ab, 0 ≤ κ ab) →
      (∀ a, margLeft κ a = 1 / 2) → (∀ b, margRight κ b = 1 / 2) →
      (∑ ab : Bool × Bool, κ ab * (val ab.1 + val ab.2)) = 1) ∧
    (eventProb Jco (fun ab => ab.1 = ab.2) = 1 ∧
     eventProb Janti (fun ab => ab.1 = ab.2) = 0) := by
  intro val Jco Janti
  refine ⟨?_, ?_, ?_⟩
  · intro κ hκ hmL hmR
    have h := (additiveReadoutIffInteractionFree (fun _ : Bool => (1 / 2 : ℝ))
      (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp [Fintype.sum_bool])
      (fun _ => by norm_num) (by simp [Fintype.sum_bool])
      (fun ab => val ab.1 + val ab.2)).mpr ⟨val, val, fun _ _ => rfl⟩ κ hκ hmL hmR
    rw [h, Fintype.sum_prod_type]
    simp [val, Fintype.sum_bool]; norm_num
  · unfold eventProb; simp [Jco, Fintype.sum_prod_type, Fintype.sum_bool]
  · unfold eventProb; simp [Janti, Fintype.sum_prod_type, Fintype.sum_bool]

/-- **Nonconvex Separator Gluing & Boundary Stopping Rule (Eq. 8):**
Given arbitrary (possibly nonconvex) families `K_L ⊆ Δ(A × S)` and `K_R ⊆ Δ(S × B)` of valid
nonnegative distributions sharing separator `S`:
1. A right-side law `ν ∈ K_R` admits a global nonnegative joint extension `P : A × S × B → ℝ`
   whose `(A, S)` marginal lies in `K_L` and whose `(S, B)` marginal equals `ν` **if and only if**
   its separator marginal lies in the left projection (`margLeft ν ∈ margRight '' K_L`).
2. **Exact Boundary Stopping Corollary:** If a left-side revision `K_L → K'_L` leaves the
   separator projection unchanged (`margRight '' K'_L = margRight '' K_L`), the set of admissible
   right-side laws is **identically unchanged**. -/
theorem nonconvexSeparatorGluingAndStopping {A S B : Type}
    [Fintype A] [Fintype S] [Fintype B]
    (K_L : Set (A × S → ℝ)) (K_R : Set (S × B → ℝ))
    (hL_nn : ∀ μ ∈ K_L, ∀ x, 0 ≤ μ x) (hR_nn : ∀ ν ∈ K_R, ∀ y, 0 ≤ ν y) :
    (∀ ν ∈ K_R,
      (∃ P : A × S × B → ℝ, (∀ x, 0 ≤ P x) ∧
        (fun as : A × S => ∑ b : B, P (as.1, as.2, b)) ∈ K_L ∧
        (fun sb : S × B => ∑ a : A, P (a, sb.1, sb.2)) = ν) ↔
      margLeft ν ∈ margRight '' K_L) ∧
    (∀ K'_L : Set (A × S → ℝ),
      margRight '' K'_L = margRight '' K_L →
      {ν ∈ K_R | margLeft ν ∈ margRight '' K'_L} = {ν ∈ K_R | margLeft ν ∈ margRight '' K_L}) := by
  refine ⟨fun ν hν => ⟨?_, ?_⟩, fun K'_L hproj => by rw [hproj]⟩
  · rintro ⟨P, _, hPL, hPR⟩
    refine ⟨fun as => ∑ b : B, P (as.1, as.2, b), hPL, ?_⟩
    funext s
    unfold margRight margLeft
    rw [← hPR]
    exact Finset.sum_comm
  · rintro ⟨μ, hμL, hsep⟩
    let m : S → ℝ := margLeft ν
    let P : A × S × B → ℝ := fun (a, s, b) =>
      if m s = 0 then 0 else μ (a, s) * ν (s, b) / m s
    have hμ_zero : ∀ a s, m s = 0 → μ (a, s) = 0 := by
      intro a s hms
      have hsum0 : ∑ a' : A, μ (a', s) = 0 := by
        have h := congrFun hsep s; change (∑ a' : A, μ (a', s)) = m s at h; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hL_nn μ hμL (a', s)).mp hsum0 a (Finset.mem_univ a)
    have hν_zero : ∀ s b, m s = 0 → ν (s, b) = 0 := by
      intro s b hms
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hR_nn ν hν (s, b')).mp hms b (Finset.mem_univ b)
    have hm_nn : ∀ s, 0 ≤ m s := fun s => Finset.sum_nonneg fun b _ => hR_nn ν hν (s, b)
    refine ⟨P, ?_, ?_, ?_⟩
    · intro ⟨a, s, b⟩; dsimp only [P]; split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hL_nn μ hμL (a, s)) (hR_nn ν hν (s, b))) (hm_nn s)
    · have hL_eq : (fun as : A × S => ∑ b : B, P (as.1, as.2, b)) = μ := by
        funext ⟨a, s⟩; dsimp only [P]
        by_cases hms : m s = 0
        · simp [hms, hμ_zero a s hms]
        · simp only [hms, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum]
          change μ (a, s) * m s / m s = μ (a, s)
          field_simp [hms]
      rwa [hL_eq]
    · funext ⟨s, b⟩; dsimp only [P]
      by_cases hms : m s = 0
      · simp [hms, hν_zero s b hms]
      · simp only [hms, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul]
        have hms' : ∑ a : A, μ (a, s) = m s := congrFun hsep s
        rw [hms']; field_simp [hms]

/-- **Seidenfeld–Wasserman Finite Dilation Witness:**
On two fair bits `(X, Y)` with unknown dependence:
1. Prior to observing `X`, EVERY compatible coupling gives exact `P(Y = true) = 1/2`.
2. After conditioning on `X = true`, compatible couplings attain BOTH `P(Y = true | X = true) = 0`
   and `P(Y = true | X = true) = 1` — strictly widening `{1/2}` to `[0, 1]`. -/
theorem seidenfeldWassermanDilationWitness :
    let Jco : Bool × Bool → ℝ := fun ab => if ab.1 = ab.2 then 1 / 2 else 0
    let Janti : Bool × Bool → ℝ := fun ab => if ab.1 ≠ ab.2 then 1 / 2 else 0
    (∀ J : Bool × Bool → ℝ, (∀ b, margRight J b = 1 / 2) →
      eventProb J (fun xy => xy.2 = true) = 1 / 2) ∧
    ((∀ b, margLeft Jco b = 1 / 2 ∧ margRight Jco b = 1 / 2) ∧
     eventProb Jco (fun xy => xy.1 = true ∧ xy.2 = true) /
       eventProb Jco (fun xy => xy.1 = true) = 1) ∧
    ((∀ b, margLeft Janti b = 1 / 2 ∧ margRight Janti b = 1 / 2) ∧
     eventProb Janti (fun xy => xy.1 = true ∧ xy.2 = true) /
       eventProb Janti (fun xy => xy.1 = true) = 0) := by
  intro Jco Janti
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro J hmR
    have h := hmR true
    unfold margRight at h
    rw [Fintype.sum_bool] at h
    unfold eventProb
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa [Fintype.sum_bool] using h
  · intro b; cases b <;> simp [margLeft, margRight, Jco, Fintype.sum_bool]
  · unfold eventProb; simp [Jco, Fintype.sum_prod_type, Fintype.sum_bool]
  · intro b; cases b <;> simp [margLeft, margRight, Janti, Fintype.sum_bool]
  · unfold eventProb; simp [Janti, Fintype.sum_prod_type, Fintype.sum_bool]

/-- **Unnormalized Likelihood–Utility Posterior Certification (Eq. 9):**
For any finite law `P`, likelihood `ℓ : W → ℝ` with positive evidence mass `E_P[ℓ] > 0`,
utility contrast `d_ab : W → ℝ`, and target margin `m : ℝ`:
1. Posterior expectation satisfies `E_{P^ℓ}[d_ab] ≥ m ↔ 0 ≤ E_P[ℓ · (d_ab - m)]` (linear in `P`,
   requiring zero posterior normalization!).
2. Universal validity of this linear check across a family `{P_i}` transfers identically to
   every convex combination `mixDist α P` (while leaving `{P_i}` nonconvex for E-admissibility). -/
theorem unnormalizedLikelihoodUtilityCert {W I : Type} [Fintype W] [Fintype I]
    (P : W → ℝ) (ℓ d_ab : W → ℝ) (m : ℝ)
    (hpos : 0 < linExp P ℓ) :
    (m ≤ linExp P (fun w => ℓ w * d_ab w) / linExp P ℓ ↔
     0 ≤ linExp P (fun w => ℓ w * (d_ab w - m))) ∧
    (∀ (α : I → ℝ) (Ps : I → W → ℝ),
      (∀ i, 0 ≤ α i) → (∑ i, α i = 1) →
      (∀ i, 0 ≤ linExp (Ps i) (fun w => ℓ w * (d_ab w - m))) →
      0 ≤ linExp (mixDist α Ps) (fun w => ℓ w * (d_ab w - m))) := by
  constructor
  · rw [le_div_iff₀ hpos]
    have hlin : linExp P (fun w => ℓ w * (d_ab w - m)) =
        linExp P (fun w => ℓ w * d_ab w) - m * linExp P ℓ := by
      unfold linExp
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro w _; ring
    rw [hlin]
    constructor <;> intro h <;> linarith
  · intro α Ps hα_nn hα_sum hall
    have hlin : linExp (mixDist α Ps) (fun w => ℓ w * (d_ab w - m)) =
        ∑ i : I, α i * linExp (Ps i) (fun w => ℓ w * (d_ab w - m)) := by
      unfold linExp mixDist
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _; ring
    rw [hlin]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hα_nn i) (hall i)

end InteractionSeparatorDilation

end S1
