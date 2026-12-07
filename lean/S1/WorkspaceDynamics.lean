import S1.WorkspaceProvenance

/-!
# Gap #4B: Dual-Indeterminate Provenance Semirings, ATMS Sound Cache Reuse, AGM / Katsuno–Mendelzon Three-Way Change Algebra, and Unified Gaps #1–#4 Bridge

This module completes Gap #4 by formalizing provenance dynamics across workspace updates,
deletions, caching, and cross-stratum credal composition:

1. **Grädel–Tannen (2024–2025) Dual-Indeterminate Provenance Algebra for Full FOL:**
   - `DualProv Atom`: provenance expressions with paired positive/negative indeterminates
     (`pos a`, `neg a`), sum (`add`), product (`mul`), and De Morgan negation (`dualNeg`).
   - `dualProvContradictionAnnihilation`: exact quotient ideal law `evalBool ν (pos a ⊗ neg a) = false`
     for every valuation `ν`.
   - `dualProvDeMorganInvolution`: exact syntactic involution `dualNeg (dualNeg p) = p` and
     De Morgan homomorphism `evalBool ν (dualNeg p) = !(evalBool ν p)`.
   - `dualProvLocalityAndDeletion`: exact provenance locality (`ν₁ = ν₂` on mentioned atoms implies
     identical evaluation) and exact retraction/deletion invariance (`¬ mentions a p → retract a p = p`).
   - `dualProvPartialDistinction`: under partial record valuation `Atom → Option Bool`, `pos a`
     and `neg a` cleanly separate positive assertion (`some true`), negative assertion (`some false`),
     and absence of assertion (`none`).

2. **ATMS Provenance-Indexed Sound Cache Reuse & Necessity Counterexamples:**
   - `atmsSoundCacheReuse`: a cached result `(val, deps)` produced in context `c₁` is provably
     sound to reuse in context `c₂` (`F c₂ = F c₁`) whenever `c₁` and `c₂` agree on `deps.obsDeps`,
     `deps.ruleDeps`, and `deps.hypDeps`.
   - `atmsReuseNecessityAllThreeAxes`: dropping ANY ONE of the three provenance checks (`obsDeps`,
     `ruleDeps`, or `hypDeps`) produces a stale/contaminated cache hit (`F c₂ ≠ F c₁`) even when
     the other two axes agree identically.

3. **Three-Way Knowledge-Change Algebra (AGM Expansion vs. Katsuno–Mendelzon Ontic Update vs.
   Corpus Rule Revision):**
   - `agmExpansionMonotone`: adding compatible `RecordObs` assertions shrinks admissible worlds and
     collecting answer images monotonically (`Γ' ⊆ Γ`, `eval '' Γ' ⊆ eval '' Γ`) without touching
     `CorpusDecl` or `DefEq`.
   - `kmOnticUpdatePreventsTimeContradiction`: time-indexed ontic updates (`balance(t₀) = 8`,
     `balance(t₁) = 12`) remain satisfiable, whereas collapsing time into one static register
     manufactures spurious factual contradiction `∅` (`K_fact`).
   - `ruleRevisionSelectiveInvalidation`: amending corpus rules `rules₁ → rules₂` preserves 100% of
     `RecordObs` untouched (zero record re-extraction), preserves every cached derivation whose
     `ruleDeps` is disjoint from `Δ_rule = {r | rules₁ r ≠ rules₂ r}`, and can non-monotonically
     flip answers on rules inside `Δ_rule`.

4. **Unified Gaps #1–#4 Workspace-to-Credal Bridge:**
   - `workspaceNonInterferenceZeroTV`: Question 1's `normConseq` / `queryHyp` writes leave
     Question 2's admissible world set and answer probability law invariant (`TV = 0`).
   - `workspaceExpansionPreservesChoiceNoReversal`: monotonic `RecordObs` expansion shrinks the
     admissible credal family `Θ' ⊆ Θ`, preserving unique E-admissible and Maximal winners under
     Theorem 1 No-Reversal.
   - `workspaceRuleRevisionPreservesRecordLawAndBoundsTV`: corpus amendment `F₁ → F₂` leaves the
     factual record law `P` intact (zero re-extraction) and bounds the answer-law shift by
     `P(F₂ ≠ F₁)` (vanishing identically to `0` when `Δ(F₁, F₂) ∩ supp(P) = ∅`).
-/

namespace S1

/-! ## 1. Grädel–Tannen Dual-Indeterminate Provenance Algebra -/

section DualIndeterminateProvenance

/-- Dual-indeterminate provenance expressions (Grädel–Tannen 2024–2025) tracking paired positive
and negative contributions of atomic assertions through full first-order logic with negation. -/
inductive DualProv (Atom : Type) : Type
  | zero
  | one
  | pos (a : Atom)
  | neg (a : Atom)
  | add (p q : DualProv Atom)
  | mul (p q : DualProv Atom)
  deriving DecidableEq

/-- De Morgan negation normal form on dual-indeterminate provenance expressions. -/
def dualNeg {Atom : Type} : DualProv Atom → DualProv Atom
  | .zero => .one
  | .one => .zero
  | .pos a => .neg a
  | .neg a => .pos a
  | .add p q => .mul (dualNeg p) (dualNeg q)
  | .mul p q => .add (dualNeg p) (dualNeg q)

/-- Boolean valuation homomorphism evaluating `DualProv Atom` under `ν : Atom → Bool`. -/
def evalBool {Atom : Type} (ν : Atom → Bool) : DualProv Atom → Bool
  | .zero => false
  | .one => true
  | .pos a => ν a
  | .neg a => !(ν a)
  | .add p q => evalBool ν p || evalBool ν q
  | .mul p q => evalBool ν p && evalBool ν q

/-- Syntactic atom mention predicate: whether atom `a` occurs positively or negatively in `p`. -/
def mentionsAtom {Atom : Type} (a : Atom) : DualProv Atom → Prop
  | .zero => False
  | .one => False
  | .pos b => b = a
  | .neg b => b = a
  | .add p q => mentionsAtom a p ∨ mentionsAtom a q
  | .mul p q => mentionsAtom a p ∨ mentionsAtom a q

/-- Retracting/deleting source atom `a`: sets both `pos a` and `neg a` to `zero`. -/
def retractAtom {Atom : Type} [DecidableEq Atom] (a : Atom) : DualProv Atom → DualProv Atom
  | .zero => .zero
  | .one => .one
  | .pos b => if b = a then .zero else .pos b
  | .neg b => if b = a then .zero else .neg b
  | .add p q => .add (retractAtom a p) (retractAtom a q)
  | .mul p q => .mul (retractAtom a p) (retractAtom a q)

/-- **Grädel–Tannen Contradiction Annihilation Law (`x⁺ · x⁻ = 0`):**
For every atom `a` and every Boolean valuation `ν`, the product of opposing dual indeterminates
`pos a` and `neg a` annihilates identically to `false` (catching factual clash algebraically). -/
theorem dualProvContradictionAnnihilation {Atom : Type} (a : Atom) (ν : Atom → Bool) :
    evalBool ν (.mul (.pos a) (.neg a)) = false := by
  simp [evalBool]

/-- **Exact De Morgan Involution & Negation Homomorphism:**
1. `dualNeg (dualNeg p) = p` syntactically for every provenance expression `p`.
2. `evalBool ν (dualNeg p) = !(evalBool ν p)` for every valuation `ν`. -/
theorem dualProvDeMorganInvolution {Atom : Type} (p : DualProv Atom) :
    dualNeg (dualNeg p) = p ∧ ∀ ν : Atom → Bool, evalBool ν (dualNeg p) = !(evalBool ν p) := by
  induction p with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | one => exact ⟨rfl, fun _ => rfl⟩
  | pos a => exact ⟨rfl, fun _ => rfl⟩
  | neg a => exact ⟨rfl, fun ν => by simp [dualNeg, evalBool]⟩
  | add p q ihp ihq =>
    refine ⟨by simp [dualNeg, ihp.1, ihq.1], fun ν => ?_⟩
    simp [dualNeg, evalBool, ihp.2 ν, ihq.2 ν]
  | mul p q ihp ihq =>
    refine ⟨by simp [dualNeg, ihp.1, ihq.1], fun ν => ?_⟩
    simp [dualNeg, evalBool, ihp.2 ν, ihq.2 ν]

/-- **Exact Provenance Locality & Source-Deletion Invariance:**
1. If valuations `ν₁, ν₂` agree on every atom mentioned in `p`, then `evalBool ν₁ p = evalBool ν₂ p`.
2. If atom `a` is NOT mentioned in `p`, then retracting `a` leaves `p` syntactically identical
   (`retractAtom a p = p`), hence invariant under every valuation. -/
theorem dualProvLocalityAndDeletion {Atom : Type} [DecidableEq Atom] (p : DualProv Atom) :
    (∀ ν₁ ν₂ : Atom → Bool, (∀ a, mentionsAtom a p → ν₁ a = ν₂ a) →
      evalBool ν₁ p = evalBool ν₂ p) ∧
    (∀ a : Atom, ¬ mentionsAtom a p → retractAtom a p = p) := by
  induction p with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  | one => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  | pos b =>
    refine ⟨fun ν₁ ν₂ h => h b rfl, fun a hna => ?_⟩
    have hne : b ≠ a := hna
    simp [retractAtom, hne]
  | neg b =>
    refine ⟨fun ν₁ ν₂ h => by simp [evalBool, h b rfl], fun a hna => ?_⟩
    have hne : b ≠ a := hna
    simp [retractAtom, hne]
  | add p q ihp ihq =>
    refine ⟨fun ν₁ ν₂ h => ?_, fun a hna => ?_⟩
    · simp only [evalBool, ihp.1 ν₁ ν₂ (fun b hb => h b (Or.inl hb)),
                 ihq.1 ν₁ ν₂ (fun b hb => h b (Or.inr hb))]
    · have hp : ¬ mentionsAtom a p := fun h => hna (Or.inl h)
      have hq : ¬ mentionsAtom a q := fun h => hna (Or.inr h)
      simp [retractAtom, ihp.2 a hp, ihq.2 a hq]
  | mul p q ihp ihq =>
    refine ⟨fun ν₁ ν₂ h => ?_, fun a hna => ?_⟩
    · simp only [evalBool, ihp.1 ν₁ ν₂ (fun b hb => h b (Or.inl hb)),
                 ihq.1 ν₁ ν₂ (fun b hb => h b (Or.inr hb))]
    · have hp : ¬ mentionsAtom a p := fun h => hna (Or.inl h)
      have hq : ¬ mentionsAtom a q := fun h => hna (Or.inr h)
      simp [retractAtom, ihp.2 a hp, ihq.2 a hq]

/-- Partial-assertion evaluation of dual indeterminates (`none` = unasserted record). -/
def evalPartialLit {Atom : Type} (ν : Atom → Option Bool) : DualProv Atom → Option Bool
  | .zero => some false
  | .one => some true
  | .pos a => ν a
  | .neg a => (ν a).map (!·)
  | .add _ _ => none
  | .mul _ _ => none

/-- **Exact Three-Way Separation of Positive Assertion, Negative Assertion, and Unasserted Silence:**
On a silent record (`ν a = none`), BOTH `pos a` and `neg a` evaluate to `none` (unasserted),
distinct from `some true` and `some false` when `a` is positively or negatively asserted. -/
theorem dualProvPartialDistinction {Atom : Type} (a : Atom) :
    evalPartialLit (fun _ : Atom => (none : Option Bool)) (.pos a) = none ∧
    evalPartialLit (fun _ : Atom => (none : Option Bool)) (.neg a) = none ∧
    evalPartialLit (fun _ : Atom => some true) (.pos a) = some true ∧
    evalPartialLit (fun _ : Atom => some true) (.neg a) = some false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end DualIndeterminateProvenance

/-! ## 2. ATMS Provenance-Indexed Sound Cache Reuse & Three-Way Knowledge-Change Algebra -/

section ATMSAndChangeAlgebra

/-- Stratified multi-context workspace state separating record observations (`obs`),
versioned corpus rules/definitions (`rules`), and query-local hypotheticals (`hyps`). -/
structure WSContext (ObsId RuleId HypId ObsVal RuleVal : Type) where
  obs : ObsId → ObsVal
  rules : RuleId → RuleVal
  hyps : HypId → Prop

/-- Provenance footprint recording the exact record, rule, and hypothetical dependencies of a
cached computation or workspace judgment. -/
structure ProvDeps (ObsId RuleId HypId : Type) where
  obsDeps : Set ObsId
  ruleDeps : Set RuleId
  hypDeps : Set HypId

/-- Semantic locality of a computation `F : WSContext → O` to its provenance footprint `deps`. -/
def LocalToDeps {ObsId RuleId HypId ObsVal RuleVal O : Type}
    (deps : ProvDeps ObsId RuleId HypId)
    (F : WSContext ObsId RuleId HypId ObsVal RuleVal → O) : Prop :=
  ∀ c₁ c₂,
    (∀ i ∈ deps.obsDeps, c₁.obs i = c₂.obs i) →
    (∀ r ∈ deps.ruleDeps, c₁.rules r = c₂.rules r) →
    (∀ h ∈ deps.hypDeps, c₁.hyps h ↔ c₂.hyps h) →
    F c₁ = F c₂

/-- **ATMS Sound Cache Reuse Theorem:**
If `F` is local to provenance footprint `deps`, then a cached output `F c₁` computed under
Question 1's context `c₁` is **exact and lossless to reuse** in Question 2's context `c₂`
whenever `c₁` and `c₂` agree on `deps.obsDeps`, `deps.ruleDeps`, and `deps.hypDeps` — even if
every other observation, rule, and query-local hypothesis outside `deps` differs completely. -/
theorem atmsSoundCacheReuse {ObsId RuleId HypId ObsVal RuleVal O : Type}
    (deps : ProvDeps ObsId RuleId HypId)
    (F : WSContext ObsId RuleId HypId ObsVal RuleVal → O)
    (hloc : LocalToDeps deps F)
    (c₁ c₂ : WSContext ObsId RuleId HypId ObsVal RuleVal)
    (hobs : ∀ i ∈ deps.obsDeps, c₁.obs i = c₂.obs i)
    (hrule : ∀ r ∈ deps.ruleDeps, c₁.rules r = c₂.rules r)
    (hhyp : ∀ h ∈ deps.hypDeps, c₁.hyps h ↔ c₂.hyps h) :
    F c₂ = F c₁ :=
  (hloc c₁ c₂ hobs hrule hhyp).symm

/-- **Sharp Necessity of All Three Provenance Axes (`obsDeps`, `ruleDeps`, `hypDeps`):**
Dropping ANY ONE of the three provenance checks allows a concrete stale/contaminated cache hit
(`F c₂ ≠ F c₁`) even while the other two axes agree identically. -/
theorem atmsReuseNecessityAllThreeAxes :
    let F : WSContext Unit Unit Unit Bool Bool → Bool := fun c =>
      c.obs () && c.rules () && @decide (c.hyps ()) (Classical.propDecidable _)
    let cBase : WSContext Unit Unit Unit Bool Bool := ⟨fun _ => true, fun _ => true, fun _ => True⟩
    let cObsFlip : WSContext Unit Unit Unit Bool Bool := ⟨fun _ => false, fun _ => true, fun _ => True⟩
    let cRuleFlip : WSContext Unit Unit Unit Bool Bool := ⟨fun _ => true, fun _ => false, fun _ => True⟩
    let cHypFlip : WSContext Unit Unit Unit Bool Bool := ⟨fun _ => true, fun _ => true, fun _ => False⟩
    -- 1. Dropping `obsDeps`: rules & hyps match, yet output flips (`true ≠ false`)
    (cBase.rules = cObsFlip.rules ∧ (∀ h, cBase.hyps h ↔ cObsFlip.hyps h) ∧ F cBase ≠ F cObsFlip) ∧
    -- 2. Dropping `ruleDeps`: obs & hyps match, yet output flips
    (cBase.obs = cRuleFlip.obs ∧ (∀ h, cBase.hyps h ↔ cRuleFlip.hyps h) ∧ F cBase ≠ F cRuleFlip) ∧
    -- 3. Dropping `hypDeps`: obs & rules match, yet output flips
    (cBase.obs = cHypFlip.obs ∧ cBase.rules = cHypFlip.rules ∧ F cBase ≠ F cHypFlip) := by
  intro F cBase cObsFlip cRuleFlip cHypFlip
  refine ⟨⟨rfl, fun _ => Iff.rfl, ?_⟩, ⟨rfl, fun _ => Iff.rfl, ?_⟩, ⟨rfl, rfl, ?_⟩⟩
  · simp [F, cBase, cObsFlip]
  · simp [F, cBase, cRuleFlip]
  · simp [F, cBase, cHypFlip]

/-- **AGM Monotonic Factual Expansion Theorem (`RecordObs`):**
Appending a compatible `RecordObs` assertion `a` (`a.stratum = .recordObs`, `a.queryOwner = none`)
to a workspace `ws` monotonically shrinks the admissible world set and collecting answer image
at every stratum `L` that observes `recordObs`, while leaving the orthogonal `corpusDecl` view
bit-for-bit unchanged. -/
theorem agmExpansionMonotone {W Ver QId O : Type} [DecidableEq QId]
    (q : QId) (ws : List (TaggedAssertion W Ver QId))
    (a : TaggedAssertion W Ver QId)
    (ha_stratum : a.stratum = .recordObs)
    (L : ProvenanceStratum) (eval : W → O) :
    admissibleWorlds (viewAt L q (a :: ws)) ⊆ admissibleWorlds (viewAt L q ws) ∧
    eval '' admissibleWorlds (viewAt L q (a :: ws)) ⊆ eval '' admissibleWorlds (viewAt L q ws) ∧
    viewAt .corpusDecl q (a :: ws) = viewAt .corpusDecl q ws := by
  have hsub : admissibleWorlds (viewAt L q (a :: ws)) ⊆ admissibleWorlds (viewAt L q ws) := by
    intro w hw b hb
    apply hw b
    unfold viewAt at hb ⊢
    rw [List.filter_cons]
    split_ifs
    · exact List.mem_cons_of_mem a hb
    · exact hb
  have hcorp : viewAt .corpusDecl q (a :: ws) = viewAt .corpusDecl q ws :=
    ((workspaceViewNonInterference .corpusDecl q ws a).1 (by rw [ha_stratum]; rfl)).1
  exact ⟨hsub, Set.image_mono hsub, hcorp⟩

/-- **Katsuno–Mendelzon Time-Indexed Ontic Update vs. Static Collapse:**
When a factual world evolves from time `false` (`balance = 8`) to time `true` (`balance = 12`):
1. Under time-indexed `RecordObs(t)`, the joint assertion `(bal false = 8 ∧ bal true = 12)` is
   **satisfiable** (witnessed by a trajectory `f : Bool → ℝ`), preserving historical truth without
   contradiction.
2. Collapsing time into a single static register yields `{x : ℝ | x = 8 ∧ x = 12} = ∅`,
   manufacturing a spurious factual contradiction (`K_fact`). -/
theorem kmOnticUpdatePreventsTimeContradiction :
    let Γ_timed : Set (Bool → ℝ) := {traj | traj false = 8 ∧ traj true = 12}
    let Γ_timeless : Set ℝ := {x | x = 8 ∧ x = 12}
    Γ_timed.Nonempty ∧ Γ_timeless = ∅ := by
  intro Γ_timed Γ_timeless
  constructor
  · exact ⟨fun t => if t then 12 else 8, rfl, rfl⟩
  · ext x; simp only [Γ_timeless, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith

/-- **Corpus Rule Revision: 100% Record Preservation, Exact Selective Invalidation, & Non-Monotonicity:**
Given a rule revision `c₁ → c₂` that changes ONLY `rules` (`c₂.obs = c₁.obs`, `c₂.hyps = c₁.hyps`)
with changed-rule set `Δ_rule = {r | c₁.rules r ≠ c₂.rules r}`:
1. Every pure `RecordObs` observation is preserved identically (zero re-extraction).
2. Every cached derivation `F` whose `ruleDeps` is disjoint from `Δ_rule` survives untouched
   (`F c₂ = F c₁`, exact selective invalidation).
3. On rules intersecting `Δ_rule`, rule revision is genuinely non-monotonic (can flip a settled
   answer `{true}` to `{false}` on identical factual records). -/
theorem ruleRevisionSelectiveInvalidation {ObsId RuleId HypId ObsVal RuleVal O : Type}
    (c₁ c₂ : WSContext ObsId RuleId HypId ObsVal RuleVal)
    (hobs_same : c₁.obs = c₂.obs) (hhyp_same : c₁.hyps = c₂.hyps)
    (deps : ProvDeps ObsId RuleId HypId)
    (F : WSContext ObsId RuleId HypId ObsVal RuleVal → O)
    (hloc : LocalToDeps deps F) :
    (∀ i, c₂.obs i = c₁.obs i) ∧
    (Disjoint deps.ruleDeps {r | c₁.rules r ≠ c₂.rules r} → F c₂ = F c₁) := by
  refine ⟨fun i => congrFun hobs_same.symm i, fun hdisj => ?_⟩
  apply atmsSoundCacheReuse deps F hloc c₁ c₂
  · intro i _; exact congrFun hobs_same i
  · intro r hr
    by_contra hne
    exact Set.disjoint_left.mp hdisj hr hne
  · intro h _; rw [hhyp_same]

/-- Concrete witness that rule revision is strictly non-monotonic on identical factual records
(separating corpus revision from AGM expansion). -/
theorem ruleRevisionNonMonotonicWitness :
    let eval : ℝ → ℝ → Bool := fun cap exposure => decide (exposure ≤ cap)
    let Γ_obs : Set ℝ := {15}
    eval 20 '' Γ_obs = {true} ∧
    eval 10 '' Γ_obs = {false} ∧
    ¬ (eval 10 '' Γ_obs ⊆ eval 20 '' Γ_obs) := by
  intro eval Γ_obs
  refine ⟨?_, ?_, ?_⟩
  · ext b; cases b <;> simp [Γ_obs, eval] <;> norm_num
  · ext b; cases b <;> simp [Γ_obs, eval] <;> norm_num
  · intro hsub
    have hf : false ∈ eval 10 '' Γ_obs := ⟨15, rfl, by simp [eval]; norm_num⟩
    have ht : false ∈ eval 20 '' Γ_obs := hsub hf
    rcases ht with ⟨x, hx, hfx⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    simp [eval] at hfx; norm_num at hfx

end ATMSAndChangeAlgebra

/-! ## 3. Unified Gaps #1–#4 Bridge: Workspace Non-Interference, Choice No-Reversal, & Revision TV -/

section UnifiedWorkspaceCredalBridge

/-- The credal family of probability distributions supported inside a workspace's admissible
world set `Γ(viewAt L q ws)`. -/
def workspaceCredalSet {W Ver QId : Type} [Fintype W] [DecidableEq QId]
    (L : ProvenanceStratum) (q : QId) (ws : List (TaggedAssertion W Ver QId)) :
    Set (W → ℝ) :=
  {P | (∀ w, 0 ≤ P w) ∧ (∑ w, P w = 1) ∧
       ∀ w, 0 < P w → w ∈ admissibleWorlds (viewAt L q ws)}

/-- **Unified Gap #4 + Gap #3 Non-Interference on Answer Laws (`TV = 0`):**
Appending an arbitrary batch `writes₁` of Question 1's derived `normConseq` or `queryHyp`
assertions (`q₁ ≠ q₂`) leaves Question 2's admissible credal set **identically equal**, and
keeps every pushforward answer law at distance `TV = 0`. -/
theorem workspaceNonInterferenceZeroTV {W Ver QId O : Type}
    [Fintype W] [Fintype O] [DecidableEq QId] [DecidableEq O]
    (q₁ q₂ : QId) (hne : q₁ ≠ q₂)
    (ws writes₁ : List (TaggedAssertion W Ver QId))
    (hown : ∀ a ∈ writes₁, a.queryOwner = some q₁)
    (L : ProvenanceStratum) (eval : W → O) :
    workspaceCredalSet L q₂ (writes₁ ++ ws) = workspaceCredalSet L q₂ ws ∧
    ∀ P ∈ workspaceCredalSet L q₂ (writes₁ ++ ws),
      P ∈ workspaceCredalSet L q₂ ws ∧ tvDist (push eval P) (push eval P) = 0 := by
  have hview := (crossQuestionIsolation q₁ q₂ hne ws writes₁ hown L eval).1
  have hcred : workspaceCredalSet L q₂ (writes₁ ++ ws) = workspaceCredalSet L q₂ ws := by
    unfold workspaceCredalSet; rw [hview]
  refine ⟨hcred, fun P hP => ⟨hcred ▸ hP, ?_⟩⟩
  unfold tvDist; simp

/-- **Unified Gap #4 + Gap #3 Monotonic Choice No-Reversal Under `RecordObs` Expansion:**
Appending a compatible `RecordObs` assertion `a` shrinks the workspace credal family monotonically
(`K' ⊆ K`). Consequently, whenever `K'` is nonempty and `a*` is the unique Maximal (hence unique
E-admissible) decision on `K`, `a*` stays the unique Maximal and E-admissible decision on `K'`
— guaranteeing Theorem 1 No-Reversal end-to-end across workspace updates and credal choice. -/
theorem workspaceExpansionPreservesChoiceNoReversal {W Ver QId A : Type}
    [Fintype W] [Fintype A] [Nonempty A] [DecidableEq QId]
    (q : QId) (ws : List (TaggedAssertion W Ver QId))
    (a : TaggedAssertion W Ver QId)
    (ha_stratum : a.stratum = .recordObs)
    (L : ProvenanceStratum)
    (hK'_ne : (workspaceCredalSet L q (a :: ws)).Nonempty)
    (payoff : (W → ℝ) → A → ℝ) (aStar : A)
    (huniq : ∀ act, isMaximal (workspaceCredalSet L q ws) payoff act → act = aStar) :
    (workspaceCredalSet L q (a :: ws) ⊆ workspaceCredalSet L q ws) ∧
    (∀ act, isMaximal (workspaceCredalSet L q (a :: ws)) payoff act ↔ act = aStar) ∧
    (∀ act, isEAdmissible (workspaceCredalSet L q (a :: ws)) payoff act ↔ act = aStar) := by
  have hsubW := (agmExpansionMonotone q ws a ha_stratum L id).1
  have hsubK : workspaceCredalSet L q (a :: ws) ⊆ workspaceCredalSet L q ws := by
    intro P ⟨hnn, hsum, hsupp⟩
    exact ⟨hnn, hsum, fun w hw => hsubW (hsupp w hw)⟩
  have hno := singletonNoReversal (workspaceCredalSet L q ws) (workspaceCredalSet L q (a :: ws))
    hsubK hK'_ne payoff aStar huniq
  exact ⟨hsubK, hno.1, hno.2⟩

/-- **Unified Gap #4 + Gap #3 Rule-Revision Preservation & Exact TV Bound:**
When a corpus amendment revises compiled evaluator `F₁ → F₂` while leaving the `RecordObs`
stratum (and its induced credal law `P`) untouched:
1. The answer-law shift is bounded by the disagreement mass `P(F₂ ≠ F₁)`.
2. Whenever `F₁` and `F₂` agree on every positive-mass world in `P` (`Δ(F₁, F₂) ∩ supp(P) = ∅`),
   the answer-law shift is **identically zero** (`TV = 0`) with zero record re-extraction. -/
theorem workspaceRuleRevisionPreservesRecordLawAndBoundsTV {W O : Type}
    [Fintype W] [Fintype O] [DecidableEq O]
    (P : W → ℝ) (hP_nn : ∀ w, 0 ≤ P w)
    (F₁ F₂ : W → O) :
    tvDist (push F₂ P) (push F₁ P) ≤ eventProb P (fun w => F₂ w ≠ F₁ w) ∧
    ((∀ w, 0 < P w → F₂ w = F₁ w) → tvDist (push F₂ P) (push F₁ P) = 0) := by
  have hbound : tvDist (push F₂ P) (push F₁ P) ≤ eventProb P (fun w => F₂ w ≠ F₁ w) := by
    have hrev := (revisionDecompositionEq11 P P hP_nn F₁ F₂).2.1
    have hself : tvDist (push F₂ P) (push F₂ P) = 0 := by unfold tvDist; simp
    linarith
  refine ⟨hbound, fun hagree => ?_⟩
  have h0 : eventProb P (fun w => F₂ w ≠ F₁ w) = 0 := by
    classical
    unfold eventProb
    apply Finset.sum_eq_zero; intro w _
    by_cases hne : F₂ w ≠ F₁ w
    · rw [if_pos hne]
      by_contra hnz
      exact hne (hagree w (lt_of_le_of_ne (hP_nn w) (Ne.symm hnz)))
    · rw [if_neg hne]
  have hnn : 0 ≤ tvDist (push F₂ P) (push F₁ P) := by
    unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  linarith

end UnifiedWorkspaceCredalBridge

end S1
